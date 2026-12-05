#!/usr/bin/env python3
"""Check the registered T8 sources and their exact eight axiom closures."""

from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from verify_restriction import ROOT, hashes, without_comments

PREFIX = "CriticalEmbedding.NewBatch10."
NAMES = [
    "stabilizedNormalFiberMap",
    "stabilizedNormalFiberMap_apply",
    "mem_normalSpace_graphLeft_iff",
    "stabilizedNormalFiberMap_injective",
    "stabilizedNormalFiberMap_range",
    "contMDiff_stabilizedNormalFiberMap_eval",
    "continuous_stabilizedNormalColumns",
    "contMDiff_stabilizedNormalSection",
]
SOURCES = [
    "StabilizedNormalColumns",
    "StabilizedNormalSections",
    "StabilizedNormalChecks",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def now():
    return datetime.now(timezone.utc).isoformat()


def inputs():
    pending, paths = [PREFIX + SOURCES[-1], "CriticalEmbedding"], set()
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
                           if n == "CriticalEmbedding" or n.startswith("CriticalEmbedding."))
    paths.update(map(Path, ["lakefile.lean", "lake-manifest.json", "lean-toolchain"]))
    return sorted(paths)


def main():
    out = Path(sys.argv[1]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    paths = inputs()
    expected = {PREFIX + n for n in NAMES}
    commands = [("published-dependencies.log", ["lake", "build",
        "CriticalEmbedding.Foundations.Phase1.KernelSubbundle",
        "CriticalEmbedding.Reference.CriticalSeed"])]
    for name in SOURCES:
        path = "CriticalEmbedding/NewBatch10/" + name + ".lean"
        commands.append((name + "-strict.log", ["lake", "env", "lean", "-j", "1",
            "-DwarningAsError=true", "-o",
            ".lake/build/lib/lean/" + path.removesuffix(".lean") + ".olean", path]))
    commands.append(("lake-build.log", ["lake", "build", PREFIX + SOURCES[-1], "CriticalEmbedding"]))
    receipt = {
        "queued_at": now(), "claim": 7443222651,
        "scope": "T8 actual stabilized normal fibers and the same given sections; no section existence theorem.",
        "commands": [], "input_hashes": hashes(paths),
        "expected_axiom_names": sorted(expected),
        "previous_tangent_release": "7bc329d760d57ccbd41e2f7ea2b3a3688fbacb55",
    }
    receipt["candidate_source_snapshots"] = []
    for name in SOURCES:
        path = "CriticalEmbedding/NewBatch10/" + name + ".lean"
        data = (ROOT / path).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if blob != receipt["input_hashes"][path]["git_blob_sha1"]:
            raise RuntimeError("Candidate changed while taking its source snapshot: " + path)
        snapshot = name + ".lean.txt"
        (out / snapshot).write_bytes(data)
        receipt["candidate_source_snapshots"].append({
            "source": path, "snapshot": snapshot, "git_blob_sha1": blob})

    def save():
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    save()
    with open("/workspace/shared/critical-lean-build.lock", "a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        receipt["lock_acquired_at"] = now()
        save()
        for filename, command in commands:
            record = {"command": command, "started_at": now(), "log": filename}
            with (out / filename).open("w") as log:
                log.write("COMMAND: " + repr(command) + "\n")
                log.flush()
                result = subprocess.run(command, cwd=ROOT,
                    env={**os.environ, "LEAN_NUM_THREADS": "1"}, stdout=log, stderr=subprocess.STDOUT)
            record.update(exit_code=result.returncode, finished_at=now())
            receipt["commands"].append(record)
            receipt["inputs_unchanged"] = receipt["input_hashes"] == hashes(paths)
            save()
            print(f"{filename}: exit {result.returncode}", flush=True)
            if result.returncode != 0 or not receipt["inputs_unchanged"]:
                receipt["result"] = "failed"
                save()
                return result.returncode or 1

    output = (out / (SOURCES[-1] + "-strict.log")).read_text()
    pairs = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    axioms = {name: [part.strip() for part in body.split(",") if part.strip()]
              for name, body in pairs}
    unexpected = {name: deps for name, deps in axioms.items() if set(deps) - ALLOWED_AXIOMS}
    complete = len(pairs) == 8 and set(axioms) == expected and not unexpected and receipt["inputs_unchanged"]
    receipt.update(axiom_checks=axioms, nonstandard_axioms=unexpected,
                   result="verified" if complete else "audit-failed", finished_at=now())
    save()
    print(f"Axiom queries: {len(pairs)}/8; {receipt['result']}", flush=True)
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
