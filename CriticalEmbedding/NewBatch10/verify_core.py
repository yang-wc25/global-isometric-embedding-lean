#!/usr/bin/env python3
"""Reproduce B10's explicit core checks without changing the public Lake target."""

from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]
PREFIX = Path("CriticalEmbedding/NewBatch10")
MODULES = [
    "TransverseComplement", "TwoNormalProjection", "SmoothTwoFrame",
    "StableSplitAlgebra", "ObliqueTangentProjection", "StableTrivializationInput",
    "ProjectedStableInverse", "StableBundleRestriction", "All", "Checks",
]
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def utc_now():
    return datetime.now(timezone.utc).isoformat()


def source_hashes():
    result = {}
    for name in MODULES:
        rel = PREFIX / (name + ".lean")
        data = (ROOT / rel).read_bytes()
        header = f"blob {len(data)}\0".encode()
        result[str(rel)] = {
            "bytes": len(data),
            "git_blob_sha1": hashlib.sha1(header + data).hexdigest(),
            "sha256": hashlib.sha256(data).hexdigest(),
        }
    return result


def main():
    output = Path(sys.argv[1]).resolve()
    output.mkdir(parents=True, exist_ok=True)
    lock = os.environ.get("CRITICAL_LEAN_BUILD_LOCK", "/workspace/shared/critical-lean-build.lock")
    initial = source_hashes()
    receipt = {
        "started_at": utc_now(),
        "baseline_main": "a862fc21c96dc7041e485a5c4f620df6d0a19391",
        "source_hashes": initial,
        "lean_version": subprocess.check_output(["lean", "--version"], text=True).strip(),
        "manifest_sha256": hashlib.sha256((ROOT / "lake-manifest.json").read_bytes()).hexdigest(),
        "commands": [],
        "scope": "B10 core; stable-splitting existence and Theorem 1 remain unproved",
    }

    def save():
        (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    save()
    commands = [
        ("checks-strict.log", ["lake", "env", "lean", "-j", "1", "-DwarningAsError=true",
         "-o", ".lake/build/lib/lean/CriticalEmbedding/NewBatch10/Checks.olean",
         "CriticalEmbedding/NewBatch10/Checks.lean"]),
        ("all-strict.log", ["lake", "env", "lean", "-j", "1", "-DwarningAsError=true",
         "-o", ".lake/build/lib/lean/CriticalEmbedding/NewBatch10/All.olean",
         "CriticalEmbedding/NewBatch10/All.lean"]),
        ("lake-build.log", ["lake", "build", "CriticalEmbedding.NewBatch10.All",
         "CriticalEmbedding.NewBatch10.Checks", "CriticalEmbedding"]),
    ]
    for filename, command in commands:
        record = {"command": command, "lock": lock, "started_at": utc_now(), "log": filename}
        with (output / filename).open("w") as stream:
            proc = subprocess.run(["flock", "-x", lock, *command], cwd=ROOT,
                                  stdout=stream, stderr=subprocess.STDOUT,
                                  env={**os.environ, "LEAN_NUM_THREADS": "1"})
        record.update(exit_code=proc.returncode, finished_at=utc_now())
        receipt["commands"].append(record)
        save()
        print(f"{filename}: exit {proc.returncode}", flush=True)
        if proc.returncode != 0:
            return proc.returncode

    check_text = (output / "checks-strict.log").read_text()
    axioms = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", check_text):
        axioms[name] = [s.strip() for s in body.split(",") if s.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", check_text):
        axioms[name] = []
    expected = len(re.findall(r"^#print axioms ", (ROOT / PREFIX / "Checks.lean").read_text(), re.M))
    nonstandard = {name: deps for name, deps in axioms.items() if set(deps) - STANDARD_AXIOMS}
    forbidden = {}
    for name in MODULES:
        path = PREFIX / (name + ".lean")
        hits = re.findall(r"\b(?:sorry|admit|sorryAx)\b|^\s*(?:axiom|opaque)\s+", (ROOT / path).read_text(), re.M)
        if hits:
            forbidden[str(path)] = hits
    receipt.update(
        axiom_checks=axioms,
        expected_axiom_queries=expected,
        actual_axiom_queries=len(axioms),
        nonstandard_axioms=nonstandard,
        forbidden_source_markers=forbidden,
        source_unchanged=(initial == source_hashes()),
        finished_at=utc_now(),
    )
    ok = len(axioms) == expected and not nonstandard and not forbidden and receipt["source_unchanged"]
    receipt["result"] = "verified" if ok else "audit-failed"
    save()
    print(f"Axiom queries: {len(axioms)}/{expected}; result: {receipt['result']}", flush=True)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
