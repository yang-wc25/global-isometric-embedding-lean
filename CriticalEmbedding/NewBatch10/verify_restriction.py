#!/usr/bin/env python3
"""Verify the fixed-choice tangent restriction in one finite serial batch."""

from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
SOURCE = Path("CriticalEmbedding/NewBatch10/TangentStableCompatibility.lean")
MODULE = "CriticalEmbedding.NewBatch10.TangentStableCompatibility"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def now():
    return datetime.now(timezone.utc).isoformat()


def without_comments(text):
    result, position, depth = [], 0, 0
    while position < len(text):
        if text.startswith("/-", position):
            depth += 1
            position += 2
        elif depth and text.startswith("-/", position):
            depth -= 1
            position += 2
        elif not depth and text.startswith("--", position):
            end = text.find("\n", position)
            position = len(text) if end < 0 else end
        else:
            if not depth or text[position] == "\n":
                result.append(text[position])
            position += 1
    return "".join(result)


def project_inputs():
    pending, seen = [MODULE, "CriticalEmbedding"], set()
    while pending:
        name = pending.pop()
        path = Path(name.replace(".", "/") + ".lean")
        if path in seen:
            continue
        seen.add(path)
        for line in without_comments((ROOT / path).read_text()).splitlines():
            line = line.strip()
            if not line or line in {"module", "prelude"}:
                continue
            found = re.fullmatch(r"(?:(?:public|private)\s+)?import\s+(.+)", line)
            if not found:
                break
            pending.extend(name for name in found.group(1).split()
                           if name == "CriticalEmbedding" or name.startswith("CriticalEmbedding."))
    return sorted(seen | {Path("lakefile.lean"), Path("lake-manifest.json"), Path("lean-toolchain")})


def hashes(paths):
    result = {}
    for path in paths:
        data = (ROOT / path).read_bytes()
        result[str(path)] = {
            "git_blob_sha1": hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest(),
            "sha256": hashlib.sha256(data).hexdigest(),
        }
    return result


def main():
    out = Path(sys.argv[1]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    paths = project_inputs()
    queries = re.findall(r"^#print axioms (\S+)\s*$", (ROOT / SOURCE).read_text(), re.M)
    expected = {"CriticalEmbedding.NewBatch10." + name for name in queries}
    if len(queries) != 5 or len(expected) != 5:
        raise SystemExit("The fixed five-declaration audit changed; review the batch first.")
    receipt = {
        "queued_at": now(), "commands": [], "input_hashes": hashes(paths),
        "expected_axiom_names": sorted(expected),
        "core_release": "fd305bfd033c7263af928a9a93cc68c01304e10d",
        "tangent_release": "7181940ad1f671f73dd4bacb3622b8fb40455a5b",
        "scope": "The same supplied stable splitting, coordinate witnesses and tangent restriction.",
    }

    def save():
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    save()
    commands = [
        ("restriction-strict.log", ["lake", "env", "lean", "-j", "1", "-DwarningAsError=true",
            "-o", ".lake/build/lib/lean/" + str(SOURCE.with_suffix(".olean")), str(SOURCE)]),
        ("lake-build.log", ["lake", "build", MODULE, "CriticalEmbedding"]),
    ]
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

    output = (out / "restriction-strict.log").read_text()
    axioms = {name: [part.strip() for part in body.split(",") if part.strip()]
              for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)}
    unexpected = {name: deps for name, deps in axioms.items() if set(deps) - ALLOWED_AXIOMS}
    complete = set(axioms) == expected and not unexpected and receipt["inputs_unchanged"]
    receipt.update(axiom_checks=axioms, nonstandard_axioms=unexpected,
                   result="verified" if complete else "audit-failed", finished_at=now())
    save()
    print(f"Axiom queries: {len(axioms)}/5; {receipt['result']}", flush=True)
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
