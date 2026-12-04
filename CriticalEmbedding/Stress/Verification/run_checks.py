"""Run actual Stress builds, retaining raw output and exact source identities.

Example (from the repository root, with the pinned Lean on PATH):
  python CriticalEmbedding/Stress/Verification/run_checks.py --base-sha SHA \
    --tag review --modules KernelPersistence KernelPersistenceLocal
Use --direct for Lean with warningAsError after Lake has built the imports.
This script schedules nothing and exits after its requested commands.
"""

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-sha", required=True)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--modules", nargs="+", required=True)
    parser.add_argument("--lake", default=shutil.which("lake"))
    parser.add_argument("--direct", action="store_true")
    args = parser.parse_args()
    if args.lake is None:
        parser.error("lake is not on PATH; supply the pinned toolchain with --lake")
    root = Path(__file__).resolve().parents[3]
    logdir = Path(__file__).resolve().parent
    env = os.environ.copy()
    env["PATH"] = str(Path(args.lake).resolve().parent) + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = "1"
    failed = False
    for name in args.modules:
        if not all(c.isalnum() or c in "_." for c in name) or ".." in name:
            parser.error("module names must stay inside CriticalEmbedding.Stress")
        path = Path("CriticalEmbedding/Stress") / (name.replace(".", "/") + ".lean")
        source = root / path
        raw = source.read_bytes()
        stamp = name.replace(".", "_") + "." + args.tag
        log = logdir / (stamp + ".log")
        receipt = logdir / (stamp + ".json")
        if log.exists() or receipt.exists():
            parser.error("refusing to overwrite an existing verification attempt: " + stamp)
        command = [args.lake, "env", "lean", "-j", "1", "-DwarningAsError=true", str(path)] \
            if args.direct else [args.lake, "build", "CriticalEmbedding.Stress." + name]
        start = time.monotonic()
        # Persist output while Lean runs, so an interrupted command still leaves
        # its real partial log. A receipt is written only after the process exits.
        with log.open("xb") as output:
            run = subprocess.run(command, cwd=root, env=env,
                                 stdout=output, stderr=subprocess.STDOUT)
        raw_log = log.read_bytes()
        unchanged = source.read_bytes() == raw
        data = {
            "checked_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "base_sha": args.base_sha, "argv": command, "cwd": str(root),
            "LEAN_NUM_THREADS": "1", "source_path": str(path),
            "source_sha256": hashlib.sha256(raw).hexdigest(), "source_git_blob": git_blob(raw),
            "source_unchanged": unchanged, "exit_status": run.returncode,
            "elapsed_seconds": round(time.monotonic() - start, 3),
            "log_sha256": hashlib.sha256(raw_log).hexdigest(),
        }
        receipt.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
        print(json.dumps(data), flush=True)
        lines = raw_log.decode(errors="replace").splitlines()
        keep = set()
        for index, line in enumerate(lines):
            if ("error:" in line or "depends on axioms" in line or "sorryAx" in line) \
                    and (str(path) in line or args.direct or "error:" in line):
                keep.update(range(index, min(index + 6, len(lines))))
        for index in sorted(keep):
            print(lines[index], flush=True)
        failed = failed or run.returncode != 0 or not unchanged
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
