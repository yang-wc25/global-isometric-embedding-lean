"""Restore only exact upstream matches from trusted Neon builds.

This is an optional layer over the existing main cache. Lake remains the
authority on every build. No action is taken on final, overlay or file jobs.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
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
# Once ten bundles have been tried, only fetch further archives with
# a matching dependency hint. Keep the same total byte and time limits.
BASE_ARCHIVES = 10
MAX_ARCHIVES = 20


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


def request(path, byte_range=None):
    url = "https://api.github.com/repos/" + os.environ["GITHUB_REPOSITORY"] + "/actions/" + path
    req = urllib.request.Request(url)
    # Only the initial api.github.com request receives the runner credential.
    req.add_unredirected_header("Authorization", "Bearer " + os.environ["GITHUB_TOKEN"])
    if byte_range is not None:
        req.add_header("Range", "bytes=%d-%d" % byte_range)
        req.add_header("Accept-Encoding", "identity")
    return urllib.request.urlopen(req, timeout=5 if byte_range else 15)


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


# Large bundles use the name suffix "all". The small ZIP directory and
# manifest at the end of the object can rank them without a full download.
# This data is advisory. Only fetch_delta and install may restore a file.
TAIL_BYTES = 128 * 1024
TAIL_COUNT = 15


def tail_keys(art):
    size = art["size_in_bytes"]
    first = max(0, size - TAIL_BYTES)
    with request(f"artifacts/{art['id']}/zip", (first, size-1)) as res:
        if (res.status != 206 or res.headers.get("Content-Range") != f"bytes {first}-{size-1}/{size}"):
            raise ValueError("no exact byte range")
        raw = res.read(size-first+1)
    if len(raw) != size-first:
        raise ValueError("short ZIP tail")
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        info = z.getinfo("manifest.json")
        if (info.header_offset < 0 or info.file_size > 4_000_000
                or info.compress_type not in (zipfile.ZIP_DEFLATED, zipfile.ZIP_STORED)
                or len(z.infolist()) > 10000):
            raise ValueError("manifest outside index limits")
        manifest = json.loads(z.read(info))
    if manifest.get("schema") != PREFIX or not re.fullmatch("[0-9a-f]{40}", manifest["source"]):
        raise ValueError("unknown schema")
    modules = manifest["modules"]
    if not isinstance(modules,dict) or len(modules) > 10000:
        raise ValueError("invalid module list")
    answer = set()
    for name, (key, _files) in modules.items():
        if not re.fullmatch(r"CriticalEmbedding(?:\.\w+)+", name) or not re.fullmatch("[0-9a-f]{40}", key):
            raise ValueError("unexpected hint")
        answer.add(key[:10])
    return answer


def index_large(entries, ref, deadline):
    """Return advisory hints and reserved traffic. Fall back on any metadata miss."""
    selected = []
    for a in entries:
        source = a.get("workflow_run") or {}
        if (not a.get("expired") and source.get("head_branch") == "main"
                and a["name"].startswith(PREFIX+str(source.get("id"))+"-")
                and a["name"].endswith("-all")
                and TAIL_BYTES < a["size_in_bytes"] <= MAX_DOWNLOAD):
            selected.append(a)
    selected = selected[:min(TAIL_COUNT, MAX_DOWNLOAD // TAIL_BYTES)]
    def read(art):
        if time.monotonic() >= deadline:
            return None
        try:
            run = api("runs/" + str(art["workflow_run"]["id"]))
            if (run["head_sha"] == art["workflow_run"]["head_sha"] and trusted(run, ref)
                    and time.monotonic() < deadline):
                return tail_keys(art)
        except Exception as exc:
            print("NEON index miss", art["id"], type(exc).__name__, flush=True)
        return None
    with ThreadPoolExecutor(max_workers=5) as pool:
        hints = {a["id"]:keys for a,keys in zip(selected,pool.map(read,selected)) if keys is not None}
    print(f"NEON ranked large={len(hints)}/{len(selected)}",flush=True)
    return hints,len(selected)*TAIL_BYTES


def keys_for(art, index):
    if art["id"] in index:
        return index[art["id"]]
    hints = set(art["name"][len(PREFIX):].split("-")[2:])
    return set() if "all" in hints else hints


def select(entries, keys, *, index=None, reserved=None):
    # Rank hints only. The manifest must still match the full transitive key.
    candidates = []
    index = index or {}
    for art in entries:
        if art.get("expired") or not art["name"].startswith(PREFIX):
            continue
        prefix = art["name"][len(PREFIX):].split("-")
        if len(prefix) < 2 or not all(x.isdecimal() for x in prefix[:2]):
            continue
        if int(prefix[0]) != art["workflow_run"]["id"]:
            continue
        hints = keys_for(art, index)
        if hints or art["id"] not in index:
            candidates.append((art, hints))

    # restore() removes accepted keys from this dictionary between yields.
    while candidates and keys:
        wanted = {key[:10] for key in keys.values()} - (reserved or set())
        ranked = []
        for i, (art, hints) in enumerate(candidates):
            matches = len(hints & wanted)
            if hints and not matches:
                continue
            ranked.append((matches, -art.get("size_in_bytes", 0) if matches else 0, art["id"], i))
        if not ranked:
            break
        *_, i = max(ranked)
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
    ref = os.environ["GITHUB_REF_NAME"]
    index, downloaded = index_large(entries, ref, min(limit,time.monotonic()+12))
    used = total = 0
    attempted = set()
    with tempfile.TemporaryDirectory(prefix="neon-zips-") as folder, ThreadPoolExecutor(max_workers=3) as pool:
        while wanted and used < MAX_ARCHIVES and time.monotonic() < limit:
            # Reserve hints inside each batch. Failed downloads free their
            # keys for a different artifact on the following pass.
            batch = []
            reserved = set()
            remaining = [a for a in entries if a["id"] not in attempted]
            for art in select(remaining, wanted, index=index, reserved=reserved):
                size = art["size_in_bytes"]
                if size <= 0 or downloaded + size > MAX_DOWNLOAD:
                    continue
                hints = keys_for(art, index)
                if used >= BASE_ARCHIVES and not hints:
                    continue
                attempted.add(art["id"])
                reserved.update(hints)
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
