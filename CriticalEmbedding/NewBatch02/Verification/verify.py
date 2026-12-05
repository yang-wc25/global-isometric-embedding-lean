#!/usr/bin/env python3
"""Recheck B02 sources using the repository's pinned Lake environment.

Run from any directory. Each command's unabridged output, exit code, elapsed
time and current source hashes are saved. The default target only checks the
unchanged target proposition definition; it does not prove Theorem 1.
"""
from pathlib import Path
import argparse
import fcntl
import hashlib
import json
import os
import re
import subprocess
import time


ROOT = Path(__file__).resolve().parents[3]
BASE = ROOT / "CriticalEmbedding/NewBatch02"
SOURCES = [
    "OmittedDirections.lean", "SmoothHyperplane.lean", "HyperplaneFrame.lean",
    "TwoColumnCancellation.lean", "TangentCancellation.lean",
    "NormalImmersionCancellation.lean", "Checks/Boundary.lean", "Checks/Axioms.lean",
]
GROUPS = {
    "cancellation": {
        "sources": SOURCES,
        "target": "CriticalEmbedding.NewBatch02.Checks.Axioms",
        "check_source": "Checks/Axioms.lean",
        "queries": 35,
    },
    "adapters": {
        "sources": ["TangentHomSection.lean", "FullImmersionRelation.lean",
                    "ImmersionAdapter.lean", "NormalImmersionAdapter.lean",
                    "CriticalSeedAdapter.lean", "Checks/ImmersionAdapterAxioms.lean"],
        "target": "CriticalEmbedding.NewBatch02.Checks.ImmersionAdapterAxioms",
        "check_source": "Checks/ImmersionAdapterAxioms.lean",
        "queries": 12,
    },
}
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def fingerprint(path):
    data = path.read_bytes()
    return {
        "path": str(path.relative_to(ROOT)),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", choices=GROUPS, default="cancellation")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--lock", type=Path, default=Path("/workspace/shared/critical-lean-build.lock"))
    parser.add_argument("--timeout", type=float, default=300,
                        help="Per-command timeout in seconds; increase for cold dependencies")
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    group = GROUPS[args.group]
    sources = group["sources"]
    dest = args.output or BASE / "Logs" / ("verify-" + args.group + "-" + str(time.time_ns()))
    dest.mkdir(parents=True, exist_ok=True)
    args.lock.parent.mkdir(parents=True, exist_ok=True)
    commands = [
        ["lake", "build", group["target"]],
        ["lake", "build"],
    ] + [["lake", "env", "lean", "-j1", "-DwarningAsError=true",
          str((BASE / name).relative_to(ROOT))] for name in sources]
    result = {"group": args.group, "timeout_seconds": args.timeout,
              "sources": [fingerprint(BASE / n) for n in sources], "commands": []}
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    with args.lock.open("a") as lock:
        print("Waiting for the shared Lean build slot", flush=True)
        fcntl.flock(lock, fcntl.LOCK_EX)
        for index, command in enumerate(commands):
            print("RUN", command, flush=True)
            started = time.monotonic()
            output = dest / f"{index:02d}.log"
            with output.open("wb") as stream:
                stream.write(("COMMAND " + json.dumps(command) + "\n").encode())
                stream.flush()
                try:
                    proc = subprocess.run(command, cwd=ROOT, env=env, stdout=stream,
                                          stderr=subprocess.STDOUT, timeout=args.timeout)
                    code = proc.returncode
                except subprocess.TimeoutExpired:
                    code = 124
                stream.write((f"\nEXIT {code}\n").encode())
            receipt = {"command": command, "exit": code,
                       "seconds": time.monotonic() - started,
                       "log": str(output), "sha256": hashlib.sha256(output.read_bytes()).hexdigest()}
            result["commands"].append(receipt)
            (dest / "manifest.json").write_text(json.dumps(result, indent=2) + "\n")
            print("EXIT", code, "LOG", output, flush=True)
            if code != 0:
                raise SystemExit(code if code > 0 else 1)
    final = (dest / f"{len(commands)-1:02d}.log").read_text()
    queries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", final)
    names = re.findall(r"^#print axioms (\S+)", (BASE / group["check_source"]).read_text(), re.M)
    if len(queries) != len(names) or len(queries) != group["queries"]:
        raise SystemExit("Missing or unexpected axiom-query output")
    expected = ["CriticalEmbedding.NewBatch02." + name for name in names]
    if [name for name, _ in queries] != expected:
        raise SystemExit("Axiom-query declaration identities or order differ from the source")
    for name, axioms in queries:
        found = {a.strip() for a in axioms.split(",") if a.strip()}
        if not found <= STANDARD_AXIOMS:
            raise SystemExit(f"Unexpected axioms for {name}: {found}")
    result["axioms"] = [{"declaration": n, "axioms": [a.strip() for a in x.split(",") if a.strip()]}
                         for n, x in queries]
    result["source_hashes_unchanged"] = result["sources"] == [fingerprint(BASE / n) for n in sources]
    if not result["source_hashes_unchanged"]:
        raise SystemExit("A source changed during verification")
    (dest / "manifest.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"PASS: all commands exited 0; {len(queries)} standard-axiom queries; "
          "source hashes unchanged", flush=True)


if __name__ == "__main__":
    main()
