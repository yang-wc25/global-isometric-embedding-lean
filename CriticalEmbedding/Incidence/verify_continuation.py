#!/usr/bin/env python3
"""Replay the proved incidence import closure and retain unfiltered Lean output.

Run with the repository's pinned Lean/Lake on PATH. This checks the real proof
files listed by StandaloneAudit, not the existence statement in the root target.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


def lean_code_tokens(source):
    """Remove comments and string contents, respecting nested Lean comments."""
    result = []
    pos = depth = 0
    quoted = False
    while pos < len(source):
        if depth:
            if source.startswith("/-", pos):
                depth += 1
                pos += 2
            elif source.startswith("-/", pos):
                depth -= 1
                pos += 2
            else:
                result.append("\n" if source[pos] == "\n" else " ")
                pos += 1
        elif quoted:
            if source[pos] == "\\":
                pos += 2
            elif source[pos] == '"':
                quoted = False
                result.append('"')
                pos += 1
            else:
                result.append("\n" if source[pos] == "\n" else " ")
                pos += 1
        elif source.startswith("/-", pos):
            depth = 1
            pos += 2
        elif source.startswith("--", pos):
            end = source.find("\n", pos)
            pos = len(source) if end < 0 else end
        else:
            quoted = source[pos] == '"'
            result.append(source[pos])
            pos += 1
    return "".join(result)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--label", default="replay")
    args = parser.parse_args()
    if not re.fullmatch(r"[a-z0-9-]+", args.label):
        parser.error("label must contain only lowercase letters, digits and hyphens")
    root = Path(__file__).resolve().parents[2]
    audit = "CriticalEmbedding.Incidence.StandaloneAudit"
    prefix = "CriticalEmbedding.Incidence."
    files = []
    seen = set()

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        path = root / (module.replace(".", "/") + ".lean")
        source = path.read_text()
        for imported in re.findall(r"^import\s+(\S+)", source, re.M):
            if imported.startswith(prefix):
                visit(imported)
        if re.search(r"\b(?:sorry|admit)\b|^\s*axiom\s", lean_code_tokens(source), re.M):
            raise RuntimeError("forbidden proof placeholder/declaration in " + str(path))
        files.append(path.relative_to(root))

    visit(audit)
    hashes = {str(path): hashlib.sha256((root / path).read_bytes()).hexdigest() for path in files}
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    runs = []
    logdir = root / "CriticalEmbedding/Incidence/logs"
    logdir.mkdir(parents=True, exist_ok=True)
    receipt = logdir / (args.label + ".json")

    def save():
        receipt.write_text(json.dumps({"cwd": str(root), "sources_sha256": hashes,
                                      "runs": runs}, indent=2) + "\n")

    commands = [["lean", "--version"], ["lake", "--version"],
                ["lake", "build"], ["lake", "build", audit]]
    commands.extend(["lake", "env", "lean", "-j1", str(path)] for path in files)
    for command in commands:
        start = time.monotonic()
        print("RUN " + json.dumps(command), flush=True)
        try:
            result = subprocess.run(command, cwd=root, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    timeout=240)
        except subprocess.TimeoutExpired as error:
            output = error.stdout or ""
            if isinstance(output, bytes):
                output = output.decode(errors="replace")
            runs.append({"command": command, "exit": "timeout", "output": output,
                         "seconds": round(time.monotonic() - start, 3)})
            save()
            return 124
        runs.append({"command": command, "exit": result.returncode,
                     "output": result.stdout,
                     "seconds": round(time.monotonic() - start, 3)})
        save()
        print("EXIT " + str(result.returncode), flush=True)
        if result.returncode:
            print(result.stdout, flush=True)
            return result.returncode
    final_hashes = {str(path): hashlib.sha256((root / path).read_bytes()).hexdigest() for path in files}
    if hashes != final_hashes:
        raise RuntimeError("proof source changed during replay; repeat on a stable snapshot")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    printed = re.findall(r"depends on axioms:\s*\[([^]]*)\]", runs[-1]["output"])
    if not printed:
        raise RuntimeError("the final audit printed no theorem axiom lists")
    for axiom_list in printed:
        actual = {entry.strip() for entry in axiom_list.split(",") if entry.strip()}
        if not actual <= allowed:
            raise RuntimeError("unexpected axiom dependency: " + repr(actual - allowed))
    print(json.dumps({"files_recompiled": len(files), "axiom_lists": len(printed),
                      "all_exits_zero": True, "sources_unchanged": True,
                      "receipt": str(receipt)}), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
