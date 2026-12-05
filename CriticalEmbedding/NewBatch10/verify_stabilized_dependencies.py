#!/usr/bin/env python3
"""Build the published prerequisites of the registered T8 bridge."""

from datetime import datetime, timezone
import fcntl
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from verify_restriction import ROOT, hashes, without_comments


def now():
    return datetime.now(timezone.utc).isoformat()


def main():
    modules = [
        "CriticalEmbedding.Foundations.Phase1.NormalBundle",
        "CriticalEmbedding.Reference.GraphSeed",
    ]
    pending, paths = modules[:], set()
    while pending:
        name = pending.pop()
        path = Path(name.replace(".", "/") + ".lean")
        if path in paths:
            continue
        paths.add(path)
        for line in without_comments((ROOT / path).read_text()).splitlines():
            line = line.strip()
            if not line or line in {"module", "prelude"}:
                continue
            found = re.fullmatch(r"(?:(?:public|private)\s+)?import\s+(.+)", line)
            if not found:
                break
            pending.extend(n for n in found.group(1).split()
                           if n.startswith("CriticalEmbedding."))
    paths.update(map(Path, ["lakefile.lean", "lake-manifest.json", "lean-toolchain"]))
    paths = sorted(paths)
    out = Path(sys.argv[1]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    command = ["lake", "build", *modules]
    receipt = {"queued_at": now(), "command": command, "input_hashes": hashes(paths),
               "source_main": "551883148319e1b8760d36deb85f3b2c50b9b72f",
               "claim": 7443222651,
               "scope": "Published prerequisites only; no T8 candidate proof is checked."}

    def save():
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    save()
    with open("/workspace/shared/critical-lean-build.lock", "a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        receipt["lock_acquired_at"] = now()
        save()
        with (out / "lake-build.log").open("w") as log:
            log.write("COMMAND: " + repr(command) + "\n")
            log.flush()
            result = subprocess.run(command, cwd=ROOT,
                env={**os.environ, "LEAN_NUM_THREADS": "1"}, stdout=log, stderr=subprocess.STDOUT)
        receipt.update(exit_code=result.returncode, finished_at=now(),
                       inputs_unchanged=receipt["input_hashes"] == hashes(paths))
        receipt["result"] = "built" if result.returncode == 0 and receipt["inputs_unchanged"] else "failed"
        save()
    print(f"Published T8 prerequisites: exit {result.returncode}; {receipt['result']}", flush=True)
    return 0 if receipt["result"] == "built" else (result.returncode or 1)


if __name__ == "__main__":
    raise SystemExit(main())
