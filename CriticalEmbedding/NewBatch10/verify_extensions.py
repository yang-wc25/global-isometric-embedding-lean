#!/usr/bin/env python3
"""Check the finite B10 extension batch in one shared, non-nested lock."""

from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
PREFIX = Path("CriticalEmbedding/NewBatch10")
MODULES = ["TwoProjectedStableEquiv", "CancellationChecks", "SmoothBundleTrivialization",
           "StableBundleCancellation", "ExtensionChecks"]
SOURCES = ["TransverseComplement", "TwoNormalProjection", "SmoothTwoFrame",
           "StableSplitAlgebra", "ObliqueTangentProjection", "StableTrivializationInput",
           "ProjectedStableInverse", "StableBundleRestriction", "All", "Checks",
           "ObliqueTangentCancellation", *MODULES]


def now():
    return datetime.now(timezone.utc).isoformat()


def hashes():
    result = {}
    for name in SOURCES:
        path = PREFIX / (name + ".lean")
        data = (ROOT / path).read_bytes()
        result[str(path)] = {
            "git_blob_sha1": hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest(),
            "sha256": hashlib.sha256(data).hexdigest(),
        }
    return result


def main():
    out = Path(sys.argv[1]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    receipt = {"queued_at": now(), "source_hashes": hashes(), "commands": [],
               "core_commit": "fd305bfd033c7263af928a9a93cc68c01304e10d",
               "b02_producer_commit": "39fa74c5c73065ee001b42b4e853d0925110895f",
               "start_module_index": start,
               "scope": "conditional stable-bundle cancellation; Theorem 1 remains open"}
    verified_modules = []
    if start:
        if len(sys.argv) < 4:
            raise SystemExit("A resumed run requires the previous receipt path.")
        previous_path = Path(sys.argv[3]).resolve()
        previous = json.loads(previous_path.read_text())
        prefix = previous.get("verified_modules", [
            c["log"].removesuffix("-strict.log") for c in previous["commands"]
            if c["exit_code"] == 0 and c["log"].endswith("-strict.log")])
        if prefix[:start] != MODULES[:start] or not previous.get("source_unchanged"):
            raise SystemExit("The previous run does not verify the requested prefix.")
        remaining = {str(PREFIX / (name + ".lean")) for name in MODULES[start:]}
        for path, current in receipt["source_hashes"].items():
            if path not in remaining and previous["source_hashes"].get(path) != current:
                raise SystemExit("A previously checked input changed: " + path)
        verified_modules = MODULES[:start].copy()
        receipt["prefix_receipt"] = str(previous_path)
    receipt["verified_modules"] = verified_modules

    def save():
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    save()
    commands = []
    for name in MODULES[start:]:
        commands.append((name + "-strict.log", ["lake", "env", "lean", "-j", "1",
            "-DwarningAsError=true", "-o", f".lake/build/lib/lean/{PREFIX}/{name}.olean",
            str(PREFIX / (name + ".lean"))]))
    commands.append(("lake-build.log", ["lake", "build",
        "CriticalEmbedding.NewBatch10.ExtensionChecks", "CriticalEmbedding"]))
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    # A single outer lock, no lock inside the child commands. This is a finite
    # sequential verification batch; no scheduler or background wakeup is created.
    with open("/workspace/shared/critical-lean-build.lock", "a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        receipt["lock_acquired_at"] = now()
        save()
        for filename, command in commands:
            record = {"command": command, "started_at": now(), "log": filename}
            with (out / filename).open("w") as log:
                log.write("COMMAND: " + repr(command) + "\n")
                log.flush()
                proc = subprocess.run(command, cwd=ROOT, env=env,
                                      stdout=log, stderr=subprocess.STDOUT)
            record.update(exit_code=proc.returncode, finished_at=now())
            receipt["commands"].append(record)
            receipt["source_unchanged"] = receipt["source_hashes"] == hashes()
            if proc.returncode == 0 and filename.endswith("-strict.log"):
                verified_modules.append(filename.removesuffix("-strict.log"))
            save()
            print(f"{filename}: exit {proc.returncode}", flush=True)
            if proc.returncode != 0 or not receipt["source_unchanged"]:
                receipt["result"] = "failed"
                save()
                return proc.returncode or 1

    output = (out / "ExtensionChecks-strict.log").read_text()
    axioms = {name: [s.strip() for s in body.split(",") if s.strip()]
              for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)}
    expected = len(re.findall(r"^#print axioms ", (ROOT / PREFIX / "ExtensionChecks.lean").read_text(), re.M))
    unexpected = {name: deps for name, deps in axioms.items()
                  if set(deps) - {"propext", "Classical.choice", "Quot.sound"}}
    receipt.update(axiom_checks=axioms, expected_axiom_queries=expected,
                   actual_axiom_queries=len(axioms), nonstandard_axioms=unexpected,
                   finished_at=now())
    ok = (len(axioms) == expected and not unexpected and receipt["source_unchanged"]
          and verified_modules == MODULES)
    receipt["result"] = "verified" if ok else "audit-failed"
    save()
    print(f"Axiom queries: {len(axioms)}/{expected}; {receipt['result']}", flush=True)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
