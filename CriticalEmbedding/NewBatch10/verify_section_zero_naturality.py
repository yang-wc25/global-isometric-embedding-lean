#!/usr/bin/env python3
"""Verify the registered ambient derivative of a section at a zero."""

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
NAMES = ["mvfderiv_bundleMap_apply_at_section_zero"]
SOURCES = ["SectionZeroNaturality", "SectionZeroNaturalityChecks"]
BASE = Path("CriticalEmbedding/NewBatch10")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PLAN_PREFIX_BYTES = 13351
PLAN_PREFIX_BLOB = "6951388d89efc3181a9b1a7edd6c0efeaa52e5fe"
EXTERNAL = Path(".lake/packages/mathlib/Mathlib/Geometry/Manifold/VectorBundle/MDifferentiable.lean")
EXTERNAL_BLOB = "6ebd345b1c7c178610256fda863ec6448dead6cf"


def now():
    return datetime.now(timezone.utc).isoformat()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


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
    if any(out.iterdir()):
        raise RuntimeError("Use a fresh directory; previous attempts must not be overwritten")
    plan = (ROOT / BASE / "SectionZeroNaturalityPlan.md").read_bytes()
    if blob(plan[:PLAN_PREFIX_BYTES]) != PLAN_PREFIX_BLOB:
        raise RuntimeError("Registered plan prefix changed")
    if blob((ROOT / EXTERNAL).read_bytes()) != EXTERNAL_BLOB:
        raise RuntimeError("Pinned Mathlib entry source changed")
    paths = inputs()
    if len(paths) != 7:
        raise RuntimeError("Review the changed project import closure before verification")
    expected = [PREFIX + name for name in NAMES]
    for name in SOURCES:
        code = without_comments((ROOT / BASE / (name + ".lean")).read_text())
        holes = re.findall(r"\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by|native_decide)\b", code)
        if holes:
            raise RuntimeError("Forbidden candidate proof token: " + repr(holes))
    checks = without_comments((ROOT / BASE / (SOURCES[-1] + ".lean")).read_text())
    if re.findall(r"^#print axioms (\S+)\s*$", checks, re.M) != expected:
        raise RuntimeError("Observer axiom queries changed")
    if re.findall(r"^#check @(\S+)\s*$", checks, re.M) != expected:
        raise RuntimeError("Observer complete-type queries changed")
    implementation = [BASE / "verify_section_zero_naturality.py",
                      BASE / "verify_restriction.py", BASE / "SectionZeroNaturalityPlan.md"]
    commands = [("published-dependencies.log", ["lake", "build",
                 "Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable"])]
    for name in SOURCES:
        path = str(BASE / (name + ".lean"))
        commands.append((name + "-strict.log", ["lake", "env", "lean", "-j", "1",
            "-DwarningAsError=true", "-o",
            ".lake/build/lib/lean/" + path.removesuffix(".lean") + ".olean", path]))
    commands.append(("lake-build.log", ["lake", "build", PREFIX + SOURCES[-1], "CriticalEmbedding"]))
    receipt = {
        "queued_at": now(), "claim": 7447131745,
        "registration_main": "6c92a8c6bca8fa898948870f2af19b1ed4dad5ed",
        "scope": "At a zero of the same section, differentiability of the actual total fiberwise-linear evaluation identifies the ambient derivative with the fiber map applied to the intrinsic coordinate derivative; no transverse-section, tube or index producer.",
        "commands": [], "input_hashes": hashes(paths),
        "verification_implementation_hashes": hashes(implementation),
        "pinned_external_entry": hashes([EXTERNAL]),
        "expected_axiom_names": expected, "expected_complete_types": expected,
        "anonymous_consumers": 1, "candidate_source_snapshots": [],
        "full_theorem_one": "open",
    }
    for name in SOURCES:
        path = str(BASE / (name + ".lean"))
        data = (ROOT / path).read_bytes()
        if blob(data) != receipt["input_hashes"][path]["git_blob_sha1"]:
            raise RuntimeError("Candidate changed during snapshot")
        snapshot = name + ".lean.txt"
        (out / snapshot).write_bytes(data)
        receipt["candidate_source_snapshots"].append({
            "source": path, "snapshot": snapshot, "git_blob_sha1": blob(data)})
    (out / "runner.py.txt").write_bytes((ROOT / implementation[0]).read_bytes())

    def unchanged():
        return (receipt["input_hashes"] == hashes(paths)
                and receipt["verification_implementation_hashes"] == hashes(implementation)
                and receipt["pinned_external_entry"] == hashes([EXTERNAL]))

    def save():
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    save()
    with open("/workspace/shared/critical-lean-build.lock", "a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        receipt["lock_acquired_at"] = now()
        receipt["inputs_unchanged"] = unchanged()
        save()
        if not receipt["inputs_unchanged"]:
            receipt.update(result="input-changed-before-commands", finished_at=now())
            save()
            return 1
        for filename, command in commands:
            record = {"command": command, "started_at": now(), "log": filename}
            with (out / filename).open("w") as log:
                log.write("COMMAND: " + repr(command) + "\n")
                log.flush()
                result = subprocess.run(command, cwd=ROOT,
                    env={**os.environ, "LEAN_NUM_THREADS": "1"}, stdout=log, stderr=subprocess.STDOUT)
            record.update(exit_code=result.returncode, finished_at=now())
            receipt["commands"].append(record)
            receipt["inputs_unchanged"] = unchanged()
            save()
            print(f"{filename}: exit {result.returncode}", flush=True)
            if result.returncode != 0 or not receipt["inputs_unchanged"]:
                receipt.update(result="failed", finished_at=now())
                save()
                return result.returncode or 1

    output = (out / (SOURCES[-1] + "-strict.log")).read_text()
    reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))", output)
    axioms = {name: [part.strip() for part in body.split(",") if part.strip()]
              for name, body, _ in reports}
    unexpected = {name: deps for name, deps in axioms.items() if set(deps) - ALLOWED_AXIOMS}
    native_types = re.findall(r"^@?(CriticalEmbedding\.NewBatch10\.\w+)(?=\s|:)", output, re.M)
    complete = ([name for name, _, _ in reports] == expected and native_types == expected
                and not unexpected and receipt["inputs_unchanged"])
    receipt.update(axiom_checks=axioms, nonstandard_axioms=unexpected,
                   actual_complete_type_headers=native_types,
                   result="verified" if complete else "audit-failed", finished_at=now())
    save()
    print(f"Native axiom and type queries: {len(reports)}/{len(NAMES)}; {receipt['result']}", flush=True)
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
