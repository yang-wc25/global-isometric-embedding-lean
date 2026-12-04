#!/usr/bin/env python3
"""Run the actual isolated Preparation Lake target and strict source/axiom checks.

Run from the repository root with the pinned dependencies installed.  This
script never edits Lake files, source files, or the public import root.
"""

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--packages", help="Existing package override file at the exact pinned revisions")
    parser.add_argument("--log-stem", default="preparation-verification")
    parser.add_argument("--source-only", action="store_true", help="Only recompile listed sources; do not repeat Lake targets")
    parser.add_argument("--only-source", action="append", help="Restrict an incremental check to an explicitly named manifest source; default checks all sources")
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[3]
    owned = repo / "CriticalEmbedding/Installation"
    manifest = json.loads((owned / "PreparationValidation.json").read_text())
    sources = [entry["path"] for entry in manifest["proof_sources"]]
    if any(not p.startswith("CriticalEmbedding/Installation/") for p in sources):
        raise RuntimeError("Manifest contains a source outside the owned path")
    if args.only_source:
        if not set(args.only_source).issubset(sources):
            raise RuntimeError("Incremental source selection is not in the manifest")
        sources = [p for p in sources if p in args.only_source]
    logs = owned / "logs"
    logs.mkdir(exist_ok=True)
    if Path(args.log_stem).name != args.log_stem:
        raise RuntimeError("Log stem must be a simple filename")
    raw = logs / (args.log_stem + ".log")
    receipt = logs / (args.log_stem + ".json")
    lake = [args.lake]
    if args.packages:
        lake.append("--packages=" + str(Path(args.packages).resolve()))
    lake.append("--no-cache")
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    if Path(args.lake).is_absolute():
        env["PATH"] = str(Path(args.lake).parent) + os.pathsep + env.get("PATH", "")
    commands = []
    if not args.source_only:
        commands.append((lake + ["build", "--fail-fast", "CriticalEmbedding.Installation.PreparationChecks"], None))
    commands += [(lake + ["env", "lean", "-j1", "-DwarningAsError=true", p], p) for p in sources]
    if not args.source_only:
        commands.append((lake + ["build", "--fail-fast"], None))
    records = []
    result = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "repo": str(repo), "source_base": manifest["source_base"],
              "main_theorem_proved": False,
              "selected_sources": sources,
              "scope": "Isolated Preparation proofs and unchanged public target definition", "records": records}
    with raw.open("a") as output:
        output.write("\nVERIFICATION_BEGIN " + result["utc"] + "\n")
        for command, source in commands:
            before = (repo / source).read_bytes() if source else None
            record = {"command": command, "source": source, "exit": None}
            if source:
                record["source_blob_before"] = git_blob(before)
                record["source_sha256"] = hashlib.sha256(before).hexdigest()
            records.append(record)
            receipt.write_text(json.dumps(result, indent=2) + "\n")
            output.write("COMMAND " + json.dumps(command) + "\n")
            output.flush()
            print("Running " + (source or " ".join(command[-3:])), flush=True)
            started = time.monotonic()
            completed = subprocess.run(command, cwd=repo, env=env, stdout=output, stderr=subprocess.STDOUT)
            record.update(exit=completed.returncode, seconds=round(time.monotonic() - started, 3))
            if source:
                after = (repo / source).read_bytes()
                record["source_unchanged"] = before == after
                record["source_blob_after"] = git_blob(after)
            output.write("COMMAND_END " + json.dumps(record) + "\n")
            output.flush()
            receipt.write_text(json.dumps(result, indent=2) + "\n")
            print("Exit " + str(completed.returncode), flush=True)
            if completed.returncode or (source and before != after):
                return completed.returncode or 1
    result["raw_log_sha256"] = hashlib.sha256(raw.read_bytes()).hexdigest()
    result["all_commands_exit_zero"] = True
    receipt.write_text(json.dumps(result, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
