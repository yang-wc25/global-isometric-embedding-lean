#!/usr/bin/env python3
"""Replay the second Correction proof batch; retain actual stdout and source hashes."""

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

MODULES = [
    "OccupationDivisionChecks", "OccupationLadderChecks", "OccupationConjugation",
    "PolynomialCurl", "GaussianPolynomialRows", "HermitePolynomialChecks",
    "HermiteOccupationSynthesis", "HermiteTensorSpan", "HermiteTensorOperators",
    "HermiteFiniteCurlInverse", "NativeMetricBridge", "AffineMaterialJets",
    "NativeQuarticTail", "NativeFiniteReturnBounds", "QuarticLowDefectBounds",
    "PhysicalHistoryCross", "PhysicalDefectBounds",
]
PREFIX = "CriticalEmbedding/Correction/Phase1/"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--head", required=True)
    parser.add_argument("--log", required=True)
    parser.add_argument("--skip-targets", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    os.chdir(root)
    log_path = root / args.log
    log_path.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = "1"
    records = []
    all_ok = True
    with log_path.open("w", encoding="utf-8") as log:
        log.write("UTC " + datetime.datetime.now(datetime.timezone.utc).isoformat() + "\n")
        log.write("SOURCE_BASE_OR_PUBLISHED_COMMIT=" + args.head + "\n")
        commands = [("default", ["lake", "build"])]
        if not args.skip_targets:
            commands += [(name, ["lake", "build", "CriticalEmbedding.Correction.Phase1." + name])
                         for name in MODULES]
        commands += [(name, ["lake", "env", "lean", "-j", "1", "-DwarningAsError=true",
                            PREFIX + name + ".lean"]) for name in MODULES]
        for name, command in commands:
            direct = command[1:3] == ["env", "lean"]
            source = root / (PREFIX + name + ".lean") if name != "default" else None
            before = hashlib.sha256(source.read_bytes()).hexdigest() if source else None
            log.write("\nCOMMAND: " + " ".join(command) + "\n")
            if source:
                log.write("SOURCE_SHA256=" + before + "\n")
            log.flush()
            result = subprocess.run(command, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            log.write(result.stdout)
            log.write("\nPROCESS_EXIT=" + str(result.returncode) + "\n")
            after = hashlib.sha256(source.read_bytes()).hexdigest() if source else None
            axiom_records = []
            if direct:
                for theorem, raw_axioms in re.findall(
                        r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout, re.S):
                    axioms = [x.strip() for x in raw_axioms.split(",") if x.strip()]
                    axiom_records.append({"declaration": theorem, "axioms": axioms})
                expected = re.findall(r"^#print axioms (\S+)", source.read_text(), re.M)
                queries_ok = (len(axiom_records) == len(expected)
                              and all(set(x["axioms"]) <= STANDARD_AXIOMS for x in axiom_records)
                              and {x["declaration"].rsplit(".", 1)[-1] for x in axiom_records}
                              == set(expected))
            else:
                queries_ok = True
            ok = result.returncode == 0 and before == after and queries_ok
            records.append({"command": command, "source_sha256": before, "exit": result.returncode,
                            "source_unchanged": before == after, "axiom_queries": axiom_records,
                            "ok": ok})
            print(json.dumps({"module": name, "direct": direct, "exit": result.returncode,
                              "axiom_queries": len(axiom_records), "ok": ok}), flush=True)
            if not ok:
                print(result.stdout[-16000:], flush=True)
                all_ok = False
                break
        log.write("\nBATCH_OK=" + str(all_ok).lower() + "\n")
    receipt = {"head": args.head, "ok": all_ok, "commands": records,
               "log_sha256": hashlib.sha256(log_path.read_bytes()).hexdigest()}
    Path(str(log_path) + ".json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"ok": all_ok, "commands": len(records), "log_sha256": receipt["log_sha256"]}),
          flush=True)
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
