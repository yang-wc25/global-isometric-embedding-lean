#!/usr/bin/env python3
"""Replay the first release's source, command and kernel-output checks."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[3]
GROUP = ROOT / "CriticalEmbedding/ThirdBatch06"
NAMESPACE = "CriticalEmbedding.ThirdBatch06."
NAMES = [NAMESPACE + name for name in (
    "weightedReadings", "weightedReadings_surjective", "weightedReadings_rank_fibers",
    "contractionReadings", "prescribedContractionTables", "contractionReadings_prescribed",
    "contractionReadings_physical",
)]
SOURCE_HASHES = {
    "CubicWitness.lean": "0702cee6d4c88b38023e6c8a71c0d137fea5f1a3aa97bcb1a11aee24d2654607",
    "ContractionCoordinates.lean": "1e66f7d48374637fd41cdfaeb629b1204509a4c4bd2752e19173ac16aa63a112",
    "Checks.lean": "a4ea1b96f46c494ded1683b850f481475756a8cf7e7411fe8d5b82584ea5237f",
}
DEFAULT_RECORDS = [
    GROUP / "verification/attempts" / name for name in (
        "20261206T163026.252607Z-explicit-checks-01.json",
        "20261206T163658.542315Z-default-release-01.json",
        "20261206T163502.683675Z-strict-checks-01.json",
    )
]
COMMANDS = [
    ["lake", "build", "CriticalEmbedding.ThirdBatch06.Checks"],
    ["lake", "build"],
    ["lake", "env", "lean", "-j1", "-DwarningAsError=true",
     "CriticalEmbedding/ThirdBatch06/Checks.lean"],
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_sources():
    inventory = (GROUP / "declarations.txt").read_text().splitlines()
    require([name for name in inventory if name in NAMES] == NAMES, "declaration inventory")
    hashes = {}
    public = []
    for filename, expected in SOURCE_HASHES.items():
        path = GROUP / filename
        hashes[str(path.relative_to(ROOT))] = digest(path)
        require(hashes[str(path.relative_to(ROOT))] == expected, f"source hash: {path}")
        source = path.read_text()
        require(not re.search(r"\b(?:sorry|admit|axiom|unsafe)\b", source), f"source scan: {path}")
        public.extend(NAMESPACE + name for name in re.findall(
            r"^(?:noncomputable )?(?:def|theorem|lemma) ([^\s{(]+)", source, re.M))
    require(Counter(public) == Counter(NAMES), "first-group source declarations")
    tests = (GROUP / "Checks.lean").read_text()
    require(len(re.findall(r"^example\b", tests, re.M)) == 3, "anonymous source examples")
    for query in ("check", "print axioms"):
        require(re.findall("^#" + query + r" (\S+)$", tests, re.M) == NAMES, query)
    return hashes


def check_record(path, command, hashes):
    record = json.loads(path.read_text())
    require(record["exit_code"] == 0 and record["command"] == command, f"command or exit: {path}")
    for key in ("source_sha256_before", "source_sha256_after"):
        require(all(record[key].get(p) == s for p, s in hashes.items()), f"{key}: {path}")
    raw_path = ROOT / record["raw_log"]
    return raw_path.read_text(), {
        "command": command, "exit_code": 0, "elapsed_seconds": record["elapsed_seconds"],
        "record_sha256": digest(path), "raw_log": record["raw_log"], "raw_sha256": digest(raw_path),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path, nargs="*",
                        help="three JSON records in explicit, default, strict order")
    args = parser.parse_args()
    if len(args.records) not in (0, 3):
        parser.error("provide either no records or all three records")
    hashes = check_sources()
    logs = []
    reports = []
    for path, command in zip(args.records or DEFAULT_RECORDS, COMMANDS):
        raw, report = check_record(path, command, hashes)
        logs.append(raw)
        reports.append(report)
    for raw, report in zip(logs[:2], reports[:2]):
        jobs = re.search(r"^Build completed successfully \((\d+) jobs\)\.$", raw, re.M)
        require(jobs is not None, "Lake build completion line")
        report["reported_build_jobs"] = int(jobs[1])

    strict = logs[2]
    require(not re.search(r"\berror:|declaration uses .sorry.|sorryAx", strict), "strict diagnostics")
    stem = re.escape(NAMESPACE) + r"[a-zA-Z0-9_]+"
    names = re.findall(r"^(" + stem + r")(?=\.\{|[\s:({]|$)", strict, re.M)
    require(names == NAMES, f"strict signatures: {names}")
    axioms = re.findall(r"^'(" + stem + r")' (?:depends on axioms:\s*\[([^\]]*)\]|"
                        r"does not depend on any axioms)", strict, re.M)
    require([name for name, _ in axioms] == NAMES, "strict axiom inventory")
    deps = {name: sorted(x.strip() for x in body.split(",") if x.strip()) for name, body in axioms}
    for name, items in deps.items():
        expected = {"propext", "Quot.sound"}
        if name != NAMESPACE + "weightedReadings":
            expected.add("Classical.choice")
        require(set(items) == expected, f"axiom list: {name}: {items}")
    print(json.dumps({
        "commands": reports, "source_sha256": hashes, "types": names, "axioms_per_name": deps,
        "independent_examples": 3, "axiom_union": sorted(set().union(*map(set, deps.values()))),
    }, indent=2))


if __name__ == "__main__":
    main()
