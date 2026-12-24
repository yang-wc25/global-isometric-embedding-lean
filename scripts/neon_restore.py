"""Restore only exact upstream matches from trusted Neon builds.

This is an optional layer over the existing main cache. Lake remains the
authority on every build. No action is taken on final, overlay or file jobs.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import time
import urllib.request
import zipfile

from neon_bundle import MAX_BYTES, PREFIX, ROOT, SUFFIX, module_files, plan, save_state

PILOT = "codex/neon-cache-pilot"
# Only the two reviewed, read-only seed workflows can prime the new layer.
SEEDS = {"1839b8c6ec9618a23addf1371c970b27269ad187",
         "dfdcb56d3cc618156de8abc77da390dc84da4856"}
VERIFY = ".github/workflows/lean-verify.yml"
BENCH = ".github/workflows/lean-cache-sync.yml"
MAX_DOWNLOAD = 384 * 1024 * 1024
MAX_ARCHIVES = 10


def trusted(run, ref):
    """Never consume PR artifacts or those built from other repositories."""
    repo = os.environ["GITHUB_REPOSITORY"]
    if (run["head_repository"]["full_name"] != repo
            or run["repository"]["full_name"] != repo
            or run["event"] not in ("workflow_dispatch", "issue_comment")
            or run.get("conclusion") != "success"):
        return False
    if run["path"] == BENCH and run["head_branch"] == PILOT:
        return run["head_sha"] in SEEDS and ref in {"main", "codex/neon-shared-cache", PILOT}
    return (run["path"] == VERIFY and run["head_branch"] == "main"
            and ref in {"main", "codex/neon-shared-cache"})


def request(path):
    url = "https://api.github.com/repos/" + os.environ["GITHUB_REPOSITORY"] + "/actions/" + path
    req = urllib.request.Request(url)
    # Only the initial api.github.com request receives the runner credential.
    req.add_unredirected_header("Authorization", "Bearer " + os.environ["GITHUB_TOKEN"])
    return urllib.request.urlopen(req, timeout=15)


def api(path):
    with request(path) as response:
        return json.load(response)


def artifact_pages():
    """Look past the short-lived build specs, tolerating a failed page."""
    def page(n):
        try:
            return api(f"artifacts?per_page=100&page={n}")["artifacts"]
        except Exception as exc:
            print("NEON skip page", n, type(exc).__name__, flush=True)
            return []

    with ThreadPoolExecutor(max_workers=3) as pool:
        pages = list(pool.map(page, (1, 2, 3)))
    # New uploads may shift a row onto another page between requests.
    return list({a["id"]: a for rows in pages for a in rows}.values())


def select(entries, keys):
    # Rank hints only. The manifest must still match the full transitive key.
    candidates = []
    for art in entries:
        if art.get("expired") or not art["name"].startswith(PREFIX):
            continue
        prefix = art["name"][len(PREFIX):].split("-")
        if len(prefix) < 2 or not all(x.isdecimal() for x in prefix[:2]):
            continue
        if int(prefix[0]) != art["workflow_run"]["id"]:
            continue
        hints = set(prefix[2:])
        if "all" in hints:
            hints.clear()
        candidates.append((art, hints))

    # restore() removes accepted keys from this dictionary between yields.
    while candidates and keys:
        wanted = {key[:10] for key in keys.values()}
        ranked = []
        for i, (art, hints) in enumerate(candidates):
            matches = len(hints & wanted)
            if hints and not matches:
                continue
            ranked.append((matches, art["id"], i))
        if not ranked:
            break
        _, _, i = max(ranked)
        yield candidates.pop(i)[0]


def validate(bundle, wanted):
    ids = bundle.namelist()
    if len(ids) > 10000 or len(ids) != len(set(ids)):
        raise ValueError("invalid member count")
    if bundle.getinfo("manifest.json").file_size > 4_000_000:
        raise ValueError("manifest too large")
    if sum(x.file_size for x in bundle.infolist()) > MAX_BYTES + 4_000_000:
        raise ValueError("oversized delta")
    manifest = json.loads(bundle.read("manifest.json"))
    if manifest.get("schema") != PREFIX or not re.fullmatch("[a-f0-9]{40}", manifest["source"]):
        raise ValueError("incorrect delta version")
    accepted = {}
    for m, (key, files) in manifest["modules"].items():
        if m not in wanted or wanted[m] != key:
            continue
        stem = m.replace(".", "/") + "."
        if len(set(files)) != len(files):
            raise ValueError("duplicate outputs")
        for rel in files:
            if not SUFFIX.fullmatch(rel) or not rel.startswith(("ir/" + stem, "lib/lean/" + stem)):
                raise ValueError("unexpected module member")
            if bundle.getinfo(rel).is_dir():
                raise ValueError("expected a module output")
        if not all("lib/lean/" + stem + f in files for f in ("olean", "olean.hash", "trace")):
            raise ValueError("incomplete module")
        accepted[m] = files
    return accepted


def install(bundle, wanted):
    accepted = validate(bundle, wanted)
    if not accepted:
        return []
    # Verify the CRC of every selected file before replacing any output.
    with tempfile.TemporaryDirectory(prefix="neon-", dir=ROOT) as tmp:
        stage = Path(tmp)
        outputs = [p for ps in accepted.values() for p in ps]
        for rel in outputs:
            if (ROOT / rel).resolve() != ROOT.resolve() / rel:
                raise ValueError("symlink in build tree")
            dst = stage / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            with bundle.open(rel) as src, dst.open("xb") as out:
                shutil.copyfileobj(src, out, length=1024*1024)
        # Preserve the prior local module if a filesystem operation fails.
        prior = {}
        moved = []
        try:
            for module in accepted:
                for rel, old in module_files(module):
                    backup = stage / "previous" / rel
                    backup.parent.mkdir(parents=True, exist_ok=True)
                    old.replace(backup)
                    prior[rel] = backup
            for rel in sorted(outputs, key=lambda x: x.endswith(".trace")):
                dst = ROOT / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                (stage / rel).replace(dst)
                moved.append(dst)
        except BaseException:
            for dst in moved:
                dst.unlink(missing_ok=True)
            for rel, backup in prior.items():
                backup.replace(ROOT / rel)
            raise
    return sorted(accepted)


def fetch_delta(item):
    """Only transfer and check in worker threads. Never mutate the build tree."""
    art, path, ref, limit = item
    try:
        run = api("runs/" + str(art["workflow_run"]["id"]))
        if run["head_sha"] != art["workflow_run"]["head_sha"] or not trusted(run, ref):
            return False
        if time.monotonic() >= limit:
            return False
        size = art["size_in_bytes"]
        digest = hashlib.sha256()
        with path.open("xb") as tmp, request(f"artifacts/{art['id']}/zip") as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                if time.monotonic() >= limit or tmp.tell() + len(chunk) > size:
                    raise TimeoutError("delta budget")
                tmp.write(chunk)
                digest.update(chunk)
            if tmp.tell() != size or art.get("digest") != "sha256:" + digest.hexdigest():
                raise ValueError("artifact integrity check")
        return True
    except Exception as exc:
        print("NEON skip", art["id"], type(exc).__name__, flush=True)
        return False


def restore(keys, target):
    wanted = {m:k for m,k in keys.items() if m != target}
    if not wanted:
        return
    limit = time.monotonic() + 90
    entries = artifact_pages()
    print("NEON indexed", len(entries), "artifacts", flush=True)
    candidates = select(entries, wanted)
    used = downloaded = total = 0
    ref = os.environ["GITHUB_REF_NAME"]
    with tempfile.TemporaryDirectory(prefix="neon-zips-") as folder, ThreadPoolExecutor(max_workers=3) as pool:
        while wanted and used < MAX_ARCHIVES and time.monotonic() < limit:
            batch = []
            for art in candidates:
                size = art["size_in_bytes"]
                if size <= 0 or downloaded + size > MAX_DOWNLOAD:
                    continue
                used += 1
                downloaded += size
                batch.append((art, Path(folder) / str(used), ref, limit))
                if len(batch) == 3 or used >= MAX_ARCHIVES:
                    break
            if not batch:
                break
            # Install serially in priority order, rechecking the remaining keys.
            for (art, path, _, _), ok in zip(batch, pool.map(fetch_delta, batch)):
                if not ok or time.monotonic() >= limit:
                    continue
                try:
                    with zipfile.ZipFile(path) as bundle:
                        hit = install(bundle, wanted)
                    for module in hit:
                        del wanted[module]
                    total += len(hit)
                    print(f"NEON run={art['workflow_run']['id']} hit={len(hit)}", *hit, flush=True)
                except Exception as exc:
                    print("NEON skip", art["id"], type(exc).__name__, flush=True)
    print(f"NEON reused={total} archives={used} download_budget={downloaded} target_excluded={target}")


def main():
    spec = json.loads(Path("/tmp/spec.json").read_text())
    keys = plan(spec)
    if not keys:
        print("NEON disabled by build policy")
        return
    start = time.monotonic()
    try:
        restore(keys, spec["req"]["targets"][0])
    except Exception as exc:
        print("NEON cold fallback", type(exc).__name__)
    save_state(spec, keys)
    print(f"NEON inputs={len(keys)} elapsed={time.monotonic()-start:.2f}s")


if __name__ == "__main__":
    main()
