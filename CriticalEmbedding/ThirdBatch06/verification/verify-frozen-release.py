#!/usr/bin/env python3
"""Replay the FrozenWitness source, command and kernel-output checks."""

import argparse
import importlib.util
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

root = Path(__file__).resolve().parents[3]
group = root / "CriticalEmbedding/ThirdBatch06"
spec = importlib.util.spec_from_file_location(
    "first_release_verification", group / "verification/verify-first-release.py")
first = importlib.util.module_from_spec(spec)
spec.loader.exec_module(first)
require = first.require
source_hashes = first.check_sources()
frozen_source = group / "FrozenWitness.lean"
tests = group / "FrozenChecks.lean"
source_hashes[str(frozen_source.relative_to(root))] = first.digest(frozen_source)
source_hashes[str(tests.relative_to(root))] = first.digest(tests)
require(first.digest(frozen_source) == "c12fea5e628f45a836b317002f1a35be010ddc63ce98b47127aa7850ba12c6df",
        "unexpected production source")
require(first.digest(tests) == "6c5d0234ddd8c2cc83cc15775f67e437bef2a08a3cea4ddfeafbd2923d7749ca", "unexpected regression source")
ns = "CriticalEmbedding.ThirdBatch06."
names = [ns + n for n in ("frozenWeightedWitness", "frozenWitnessDirection",
                          "frozenWitnessJointFiber", "frozenWitnessJointFiber_finrank")]
prod = frozen_source.read_text()
suite = tests.read_text()
require(not re.search(r"\b(?:sorry|admit|axiom|unsafe)\b", prod + suite), "source scan")
require([ns + n for n in re.findall(r"^(?:def|theorem|lemma) ([^\s({:]+)", prod, re.M)] == names,
        "production name inventory")
require(not re.search(r"^(?:def|theorem|lemma) ", suite, re.M), "named test declarations")
require(len(re.findall(r"^example\b", suite, re.M)) == 3, "regressions")
for query in ("check", "print axioms"):
    require(re.findall(r"^#" + query + r" (\S+)$", suite, re.M) == names, "source queries")

commands = [
    ["lake", "build", "CriticalEmbedding.ThirdBatch06.Checks", "CriticalEmbedding.ThirdBatch06.FrozenChecks"],
    ["lake", "build"],
    ["lake", "env", "lean", "-j1", "-DwarningAsError=true", "CriticalEmbedding/ThirdBatch06/FrozenChecks.lean"],
]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("records", nargs="*", type=Path,
                    help="three JSON records in explicit, default, strict order")
args = parser.parse_args()
if len(args.records) not in (0, 3):
    parser.error("provide either no records or all three records")
defaults = [group / "verification/attempts" / filename for filename in (
    "20261206T164834.777367Z-frozen-explicit-01.json",
    "20261206T165355.264782Z-default-release-02.json",
    "20261206T165200.193768Z-frozen-strict-01.json",
)]
reports = []
logs = []
for path, command in zip(args.records or defaults, commands):
    raw, report = first.check_record(Path(path), command, source_hashes)
    logs.append(raw)
    reports.append(report)
for raw, report in zip(logs[:2], reports[:2]):
    match = re.search(r"^Build completed successfully \((\d+) jobs\)\.$", raw, re.M)
    require(match is not None, "build completion")
    report["reported_build_jobs"] = int(match[1])

strict = logs[2]
require(not re.search(r"\berror:|declaration uses .sorry.|sorryAx", strict), "strict diagnostics")
stem = re.escape(ns) + r"\w+"
signatures = re.findall("^(" + stem + r")(?=\.\{|[\s:({]|$)", strict, re.M)
axioms = re.findall("^'(" + stem + r")' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                    strict, re.M)
require(signatures == names and [n for n, _ in axioms] == names, "type or axiom inventory")
deps = {n: sorted(x.strip() for x in body.split(",") if x.strip()) for n, body in axioms}
for n, items in deps.items():
    expected = {"propext", "Quot.sound"}
    if n in names[2:]:
        expected.add("Classical.choice")
    require(set(items) == expected, f"axioms: {n}: {items}")
print(json.dumps({
    "status": "Independent review of native prepublication records",
    "commands": reports, "source_sha256": source_hashes, "types": signatures,
    "axioms_per_name": deps, "axiom_union": sorted(set().union(*map(set, deps.values()))),
    "new_anonymous_examples": 3, "native_lean_commands_in_independent_review": 0,
    "scope": "Four FrozenWitness names and all five frozen Lean source hashes. The earlier seven names have a separate strict audit.",
}, indent=2))
