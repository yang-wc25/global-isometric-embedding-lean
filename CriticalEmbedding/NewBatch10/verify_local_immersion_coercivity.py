#!/usr/bin/env python3
"""Verify the registered local chord and endpoint-derivative lower bound."""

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
NAMES = ["exists_local_chord_tangent_coercivity"]
SOURCES = ["LocalImmersionCoercivity", "LocalImmersionCoercivityChecks"]
BASE = Path("CriticalEmbedding/NewBatch10")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PLAN_PREFIX_BYTES = 10790
PLAN_PREFIX_BLOB = "18ad1ff9208d19c10e8a88e815778b97e8a4a5be"
EXTERNAL = {
    Path('.lake/packages/mathlib/Mathlib/Analysis/Calculus/ContDiff/RCLike.lean'): '3d28085d3bc1ee2b54d19cb0f956f67985aed896',
    Path('.lake/packages/mathlib/Mathlib/Analysis/Calculus/ContDiff/Comp.lean'): 'e6c0c59e63096669d9f85c48ec8e52c43624d987',
    Path('.lake/packages/mathlib/Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean'): '71e98c3155fb5d88695caa53e59bf526432e74a8',
    Path('.lake/packages/mathlib/Mathlib/Analysis/Normed/Module/FiniteDimension.lean'): '2621b1116ba3fe77f7c9b9be75282a880e893b87',
    Path('.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Basic.lean'): '09d06e9147bd79a1edd6ee7cfc2b8a6ef9a68770',
    Path('.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Orthogonal.lean'): '9c0e1935f7d2c3b11bec0ecee72e3624a61841ea',
    Path('.lake/packages/mathlib/Mathlib/Analysis/Normed/Group/Uniform.lean'): '7cca05b8f90673823ed037a15a42de365ec3d124',
    Path('.lake/packages/mathlib/Mathlib/Analysis/Calculus/InverseFunctionTheorem/ApproximatesLinearOn.lean'): 'c0a9f8fbb7d3f42bf8e54bd9e80b72ec5a489ba2',
}
ENTRY_MODULES = ['Mathlib.Analysis.Calculus.ContDiff.RCLike', 'Mathlib.Analysis.Calculus.ContDiff.Comp', 'Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv', 'Mathlib.Analysis.Normed.Module.FiniteDimension', 'Mathlib.Analysis.InnerProductSpace.Basic', 'Mathlib.Analysis.InnerProductSpace.Orthogonal']
EXISTING_PROJECT = {'CriticalEmbedding.lean': 'd7b2493ce2fe760d1fb1ff320162a4323aa50853', 'CriticalEmbedding/Foundations/Target.lean': 'ed0881b479ad7be23df395174b1b3fe962363e71', 'lakefile.lean': '2828c4903efb104bdf07630ebc7ebe733de92d07', 'lake-manifest.json': 'a6c3c72629c4c9cf5736e04bae9707f7ec47f9b0', 'lean-toolchain': 'a6aff065db2882c535684f8c5bcd4f16e9a23915'}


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


def validate_candidate_sources(plan):
    fence = chr(96) * 3
    blocks = re.findall(fence + r"lean\n(.*?)\n" + fence,
                        plan[:PLAN_PREFIX_BYTES].decode(), re.S)
    if len(blocks) != 2:
        raise RuntimeError("The two registered Lean headers changed")
    for index, name in enumerate(SOURCES):
        code = without_comments((ROOT / BASE / (name + ".lean")).read_text())
        head = blocks[index].strip()
        if code.count(head + " := by") != 1:
            raise RuntimeError("A complete registered candidate header changed")
        imports = re.findall(r"^(?:(?:public|private)\s+)?import .+$", code, re.M)
        expected_imports = (["public import " + n for n in ENTRY_MODULES[:5]]
                            if index == 0 else ["import " + PREFIX + SOURCES[0],
                                                "import " + ENTRY_MODULES[5]])
        if imports != expected_imports:
            raise RuntimeError("A candidate's registered import list changed")
        declarations = re.findall(r"^(?:(?:private|protected|noncomputable)\s+)*"
            r"(?:def|abbrev|theorem|lemma|instance|axiom|opaque|constant|structure|class|inductive)\s+(\S+)",
            code, re.M)
        if declarations != ([NAMES[0]] if index == 0 else []):
            raise RuntimeError("The candidate named-declaration inventory changed")
        if len(re.findall(r"^example\b", code, re.M)) != index:
            raise RuntimeError("The single anonymous consumer inventory changed")
        options = re.findall(r"^set_option .+$", code, re.M)
        if options != ([] if index == 0 else ["set_option pp.deepTerms true"]):
            raise RuntimeError("An unregistered option was added")


def main():
    out = Path(sys.argv[1]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise RuntimeError("Use a fresh directory; previous attempts must not be overwritten")
    plan = (ROOT / BASE / "LocalImmersionCoercivityPlan.md").read_bytes()
    if blob(plan[:PLAN_PREFIX_BYTES]) != PLAN_PREFIX_BLOB:
        raise RuntimeError("Registered plan prefix changed")
    for path, expected_blob in EXTERNAL.items():
        if blob((ROOT / path).read_bytes()) != expected_blob:
            raise RuntimeError("Pinned Mathlib entry source changed: " + str(path))
    paths = inputs()
    if len(paths) != 7:
        raise RuntimeError("Review the changed project import closure before verification")
    fixed = hashes(map(Path, EXISTING_PROJECT))
    if any(fixed[p]["git_blob_sha1"] != h for p, h in EXISTING_PROJECT.items()):
        raise RuntimeError("An existing project source/control differs from registration")
    validate_candidate_sources(plan)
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
    implementation = [BASE / "verify_local_immersion_coercivity.py",
                      BASE / "verify_restriction.py", BASE / "LocalImmersionCoercivityPlan.md"]
    commands = [("published-dependencies.log", ["lake", "build",
                 *ENTRY_MODULES])]
    for name in SOURCES:
        path = str(BASE / (name + ".lean"))
        commands.append((name + "-strict.log", ["lake", "env", "lean", "-j", "1",
            "-DwarningAsError=true", "-o",
            ".lake/build/lib/lean/" + path.removesuffix(".lean") + ".olean", path]))
    commands.append(("lake-build.log", ["lake", "build", PREFIX + SOURCES[-1], "CriticalEmbedding"]))
    receipt = {
        "queued_at": now(), "claim": 7447871540,
        "registration_main": "72434fcd59c7bdb2bf80658d04a458e937236d13",
        "scope": "A finite-dimensional real normed source and a C1 map with injective center derivative admit one neighborhood and a positive quadratic lower bound for the chord paired with its actual endpoint derivative; one actual normal-chord consumer, no manifold assembly.",
        "commands": [], "input_hashes": hashes(paths),
        "verification_implementation_hashes": hashes(implementation),
        "pinned_external_entries": hashes(EXTERNAL),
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
                and receipt["pinned_external_entries"] == hashes(EXTERNAL))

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
            if not unchanged():
                receipt.update(result="input-changed-before-command", finished_at=now(),
                               inputs_unchanged=False)
                save()
                return 1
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
    native_types = re.findall(r"^@?(CriticalEmbedding\.NewBatch10\.[\w.]+)(?=\s|:)", output, re.M)
    source_output = (out / (SOURCES[0] + "-strict.log")).read_text()
    source_reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))", source_output)
    source_axioms = {name: [part.strip() for part in body.split(",") if part.strip()]
                     for name, body, _ in source_reports}
    unexpected_source = {name: deps for name, deps in source_axioms.items()
                         if set(deps) - ALLOWED_AXIOMS}
    complete = ([name for name, _, _ in reports] == expected and native_types == expected
                and [name for name, _, _ in source_reports] == expected
                and not unexpected and not unexpected_source and receipt["inputs_unchanged"])
    receipt.update(producer_axiom_checks=source_axioms,
                   producer_nonstandard_axioms=unexpected_source)
    receipt.update(axiom_checks=axioms, nonstandard_axioms=unexpected,
                   actual_complete_type_headers=native_types,
                   result="verified" if complete else "audit-failed", finished_at=now())
    save()
    print(f"Native axiom and type queries: {len(reports)}/{len(NAMES)}; {receipt['result']}", flush=True)
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
