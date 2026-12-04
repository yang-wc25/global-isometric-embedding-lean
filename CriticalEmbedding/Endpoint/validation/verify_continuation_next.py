"""Reproduce the explicit endpoint checkpoint, without changing the public entry."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
TARGET = "CriticalEmbedding.Endpoint.ContinuationChecks"
SOURCE = ROOT / "CriticalEmbedding/Endpoint/ContinuationChecks.lean"
LOG = HERE / "continuation-next-build.log"
RECEIPT = HERE / "continuation-next-build-receipt.json"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    value = path.read_bytes()
    return {
        "path": str(path.relative_to(ROOT)),
        "bytes": len(value),
        "git_blob": hashlib.sha1(b"blob " + str(len(value)).encode() + b"\0" + value).hexdigest(),
        "sha256": hashlib.sha256(value).hexdigest(),
    }


def endpoint_closure(path, result):
    if path in result:
        return
    result.add(path)
    for name in re.findall(r"^import\s+(CriticalEmbedding\.Endpoint\.[\w.]+)", path.read_text(), re.M):
        endpoint_closure(ROOT / (name.replace(".", "/") + ".lean"), result)


def main():
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    closure = set()
    endpoint_closure(SOURCE, closure)
    checked = [digest(path) for path in sorted(closure)]
    declarations = re.findall(r"^#print axioms (\S+)", SOURCE.read_text(), re.M)
    assert len(declarations) == len(set(declarations)) == 103
    theorem_names, data_names = declarations[:95], declarations[95:]
    outcomes = []
    queries = {}
    commands = [
        ["lake", "build"],
        ["lake", "build", TARGET],
        ["lake", "env", "lean", "-j1", "-DwarningAsError=true", str(SOURCE.relative_to(ROOT))],
    ]
    with LOG.open("a", buffering=1) as out:
        out.write("\nUTC " + datetime.datetime.now(datetime.timezone.utc).isoformat() + "\n")
        for index, command in enumerate(commands):
            out.write("\nCOMMAND " + " ".join(command) + "\n")
            print("RUN", " ".join(command), flush=True)
            start = time.monotonic()
            run = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True)
            elapsed = round(time.monotonic() - start, 3)
            out.write(run.stdout)
            out.write("\nEXIT " + str(run.returncode) + "\nELAPSED_SECONDS " + str(elapsed) + "\n")
            outcomes.append({"command": command, "exit_code": run.returncode, "elapsed_seconds": elapsed})
            print("EXIT", run.returncode, "SECONDS", elapsed, flush=True)
            if run.returncode:
                print(run.stdout[-14000:], flush=True)
                raise SystemExit(run.returncode)
            if index == 2:
                for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", run.stdout):
                    found = [item.strip() for item in axioms.split(",") if item.strip()]
                    assert set(found) <= ALLOWED, (name, found)
                    assert name not in queries, name
                    queries[name] = found
                for name in re.findall(r"'([^']+)' does not depend on any axioms", run.stdout):
                    assert name not in queries, name
                    queries[name] = []
                assert set(queries) == set(declarations), (set(declarations) - set(queries), set(queries) - set(declarations))
    assert checked == [digest(path) for path in sorted(closure)], "checked sources changed"
    receipt = {
        "time": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "scope": "95 proved conditional endpoint theorems and 8 separately counted data/predicates; not Theorem 1",
        "public_entry_changed": False,
        "checked_sources": checked,
        "commands": outcomes,
        "theorems": {name: queries[name] for name in theorem_names},
        "data_and_predicates": {name: queries[name] for name in data_names},
        "raw_log": digest(LOG),
    }
    RECEIPT.write_text(json.dumps(receipt, indent=2) + "\n")
    print("VERIFIED", len(theorem_names), "theorems", len(data_names), "data/predicates", len(checked), "Lean sources", flush=True)


if __name__ == "__main__":
    main()
