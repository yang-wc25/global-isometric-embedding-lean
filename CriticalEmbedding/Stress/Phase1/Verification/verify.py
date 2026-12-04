"""Compile named phase-one files, preserving commands, hashes and kernel output.

Dependencies are read from the supplied existing build directories. This script
does not download packages, change Lake configuration, or write dependency caches.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", required=True)
    parser.add_argument("--packages", type=Path, required=True)
    parser.add_argument("--base-sha", required=True)
    parser.add_argument("--timeout", type=int, default=120)
    parser.add_argument("files", nargs="+")
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[4]
    logs = Path(__file__).resolve().parent
    libs = sorted(p / ".lake/build/lib/lean" for p in args.packages.iterdir()
                  if (p / ".lake/build/lib/lean").is_dir())
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(map(str, libs))
    env["LEAN_NUM_THREADS"] = "1"
    version = subprocess.run([args.lean, "--version"], check=True, text=True,
                             stdout=subprocess.PIPE).stdout.strip()
    overall = 0
    for filename in args.files:
        source = repo / filename
        data = source.read_bytes()
        command = [args.lean, "-j", "1", filename]
        print(f"Checking {filename}", flush=True)
        started = time.monotonic()
        process = subprocess.Popen(command, cwd=repo, env=env, text=True,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        timed_out = False
        try:
            output, _ = process.communicate(timeout=args.timeout)
            status = process.returncode
        except subprocess.TimeoutExpired:
            timed_out = True
            process.terminate()
            try:
                output, _ = process.communicate(timeout=5)
            except subprocess.TimeoutExpired:
                process.kill()
                output, _ = process.communicate()
            status = 124
        receipt = {
            "checked_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "source_base_sha": args.base_sha,
            "file": filename,
            "file_sha256": hashlib.sha256(data).hexdigest(),
            "file_git_blob_sha": hashlib.sha1(
                b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
            "argv": command,
            "cwd": str(repo),
            "lean_version": version,
            "LEAN_PATH": env["LEAN_PATH"],
            "LEAN_NUM_THREADS": env["LEAN_NUM_THREADS"],
            "exit_status": status,
            "timed_out": timed_out,
            "elapsed_seconds": round(time.monotonic() - started, 3),
            "output": output,
            "scope": "Phase-one isolated check only. This is not the global theorem or a whole-project Lake build.",
        }
        name = Path(filename).stem
        (logs / f"{name}.json").write_text(json.dumps(receipt, indent=2) + "\n")
        (logs / f"{name}.log").write_text(output)
        print(output, end="" if output.endswith("\n") else "\n", flush=True)
        print(f"Exit {status}; {receipt['elapsed_seconds']} seconds", flush=True)
        if status:
            overall = status
            break
    return overall


if __name__ == "__main__":
    sys.exit(main())
