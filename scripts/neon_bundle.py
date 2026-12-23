"""Bounded per-module Lean build deltas. This code never issues a receipt."""
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

import strict_cones as cones
from gh_lean_worker import blob_sha, check_build_policy

ROOT = Path(".lake/build")
WORK = Path(os.environ.get("RUNNER_TEMP", "/tmp")) / "neon-v1"
PACK = WORK / "publish"
STATE = WORK / "before.json"
PREFIX = "neon-lean435-v1-"
MAX_BYTES = 768 * 1024 * 1024
SUFFIX = re.compile(r"(?:lib/lean|ir)/CriticalEmbedding/(?:[\w-]+/)*[\w-]+\."
                    r"(?:olean(?:\.private|\.server)?|ilean|ir|trace|c|bc|cpp)(?:\.hash)?\Z")


def plan(spec):
    req = spec["req"]
    targets = req.get("targets") or []
    if (os.getenv("GITHUB_EVENT_NAME") not in ("workflow_dispatch", "issue_comment")
            or req.get("files") or req.get("overlays") or req.get("allow_top")
            or len(targets) != 1 or check_build_policy(req)
            or not re.fullmatch(r"CriticalEmbedding(?:\.\w+)+", targets[0])
            or not re.fullmatch("[0-9a-f]{40}", spec["commit_sha"])):
        return {}
    with subprocess.Popen(["git", "--no-replace-objects", "cat-file", "--batch"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        db = cones.Objects(proc)
        root = db.root(spec["commit_sha"])
        config = [root[p] for p in cones.CONFIG]
        if any(blob_sha(Path(p).read_bytes()) != root[p] for p in cones.CONFIG):
            return {}
        # Include non-Lean declaration data used while elaborating the project.
        extra = subprocess.check_output(["git", "ls-tree", "-r", spec["commit_sha"],
                                          "--", "CriticalEmbedding/NewBatch07/Sublevel/Verification"])
        base = [PREFIX, *config, blob_sha(b"\n".join(
            row for row in extra.splitlines() if row.endswith(b"/declarations.json")))]
        keys = {}
        def visit(m):
            if m in keys:
                if keys[m] is None:
                    raise ValueError("cyclic imports")
                return keys[m]
            keys[m] = None
            oid = db.lookup(root, m)
            deps = db.imports(oid) if oid else None
            if deps is None:
                raise ValueError("unknown import header: " + m)
            data = [*base, m, oid, *[visit(d) for d in deps]]
            keys[m] = blob_sha("\0".join(data).encode())
            return keys[m]
        visit(targets[0])
        return keys


def stamp(m):
    f = ROOT / "lib/lean" / (m.replace(".", "/") + ".olean")
    if f.is_file():
        stat = f.stat()
        return [stat.st_ino, stat.st_size, stat.st_mtime_ns]
    return None


def save_state(spec, keys):
    WORK.mkdir(parents=True, exist_ok=True)
    STATE.write_text(json.dumps(dict(sha=spec["commit_sha"], keys=keys,
                                     stamps={m:stamp(m) for m in keys})))


def module_files(m):
    stem = m.replace(".", "/")
    for area in ("lib/lean", "ir"):
        path = ROOT / area / stem
        for f in path.parent.glob(path.name + ".*"):
            rel = f.relative_to(ROOT).as_posix()
            if (SUFFIX.fullmatch(rel) and not f.is_symlink() and f.is_file()
                    and f.resolve() == ROOT.resolve() / rel):
                yield rel, f


def pack():
    if not STATE.is_file():
        return
    data = json.loads(STATE.read_text())
    # Dependencies first. Do not include files from older, unrelated builds.
    changed = {}
    total = 0
    for m, key in reversed(list(data["keys"].items())):
        current = stamp(m)
        if not current or current == data["stamps"][m]:
            continue
        files = dict(module_files(m))
        stem = "lib/lean/" + m.replace(".", "/")
        if not all(stem + suffix in files for suffix in (".olean", ".olean.hash", ".trace")):
            continue
        size = sum(f.stat().st_size for f in files.values())
        if size + total > MAX_BYTES:
            continue
        for rel, f in files.items():
            dst = PACK / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(f, dst)
        changed[m] = [key, sorted(files)]
        total += size
    print(f"NEON pack modules={len(changed)} bytes={total}", flush=True)
    if changed:
        (PACK / "manifest.json").write_text(json.dumps(
            dict(schema=PREFIX, source=data["sha"], modules=changed), sort_keys=True))
        # A short hint lets readers skip unrelated ZIP downloads. Correctness
        # depends on the full module keys in the validated manifest.
        hints = "-".join(v[0][:10] for v in changed.values()) if len(changed) <= 16 else "all"
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            print("hints=" + hints, file=out)
            print("packed=true", file=out)


if __name__ == "__main__":
    pack()
