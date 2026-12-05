#!/usr/bin/env python3
"""Reproduce the explicit Lake, strict Lean and kernel-axiom checks for this packet."""
import argparse
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
ROOT = PACKET.parents[2]
MODULE_PREFIX = "CriticalEmbedding.NewBatch07.Sublevel."
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def executable_text(text):
    """Remove nested Lean comments and string literals for a supplemental token scan."""
    result, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                result.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            result.append(" ")
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        else:
            result.append(text[i])
            i += 1
    if depth:
        raise RuntimeError("Unterminated Lean block comment")
    return "".join(result)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--out", default=str(HERE / "run"))
    parser.add_argument("--lock", default="/workspace/shared/critical-lean-build.lock")
    parser.add_argument("--timeout", type=float, default=300)
    parser.add_argument("--modules-manifest", default=str(HERE / "modules.json"))
    parser.add_argument("--declarations-manifest", default=str(HERE / "declarations.json"))
    parser.add_argument("--check-module", default="Checks")
    args = parser.parse_args()
    out = Path(args.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    modules = json.loads(Path(args.modules_manifest).read_text())
    declarations = json.loads(Path(args.declarations_manifest).read_text())
    check_module = args.check_module
    sources = [PACKET / (name + ".lean") for name in modules + [check_module]]
    hashes = {str(p.relative_to(ROOT)): digest(p) for p in sources}
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    records = []
    started = datetime.now(timezone.utc).isoformat()

    def save_summary(passed=False, **more):
        summary = {"passed": passed, "started_utc": started,
                   "finished_utc": datetime.now(timezone.utc).isoformat(),
                   "source_sha256": hashes, "records": records, **more}
        (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")

    def run(label, command, locked=True):
        lock = None
        queued = time.monotonic()
        print(json.dumps({"step": label, "waiting_for_lock": locked}), flush=True)
        if locked and args.lock:
            path = Path(args.lock)
            path.parent.mkdir(parents=True, exist_ok=True)
            lock = path.open("a")
            fcntl.flock(lock, fcntl.LOCK_EX)
        wait = time.monotonic() - queued
        start = time.monotonic()
        try:
            proc = subprocess.run(command, cwd=ROOT, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  timeout=args.timeout)
            output, code = proc.stdout, proc.returncode
        except subprocess.TimeoutExpired as err:
            output, code = err.stdout or "", 124
            if isinstance(output, bytes):
                output = output.decode()
        finally:
            if lock is not None:
                fcntl.flock(lock, fcntl.LOCK_UN)
                lock.close()
        elapsed = time.monotonic() - start
        (out / (label + ".log")).write_text(output)
        record = {"label": label, "command": command, "exit_code": code,
                  "seconds": elapsed, "queue_seconds": wait,
                  "log": label + ".log", "environment": {"LEAN_NUM_THREADS": "1"}}
        records.append(record)
        save_summary()
        print(json.dumps(record), flush=True)
        if code:
            print(output[-12000:], flush=True)
            raise RuntimeError(f"{label} failed with exit {code}")
        return output

    try:
        for source in sources:
            code = executable_text(source.read_text())
            if re.search(r"\b(sorry|admit)\b|^\s*(?:unsafe\s+)?axiom\b", code, re.M):
                raise RuntimeError(f"Unproved token or custom axiom in {source}")
        actual = []
        for name in modules:
            ns = MODULE_PREFIX.rstrip(".") + (".Audit" if name == "Audit" else "")
            for kind, decl in re.findall(r"^(theorem|def|noncomputable def) ([\w]+)",
                                         (PACKET / (name + ".lean")).read_text(), re.M):
                actual.append({"module": name, "kind": kind, "name": ns + "." + decl})
        if actual != declarations:
            raise RuntimeError("Public declaration manifest differs from source")
        requested = re.findall(r"^#print axioms (\S+)", (PACKET / (check_module + ".lean")).read_text(), re.M)
        expected = [d["name"] for d in declarations]
        if requested != expected or len(set(requested)) != len(expected):
            raise RuntimeError("Checks does not query each public declaration exactly once")
        version = run("lean-version", [args.lake, "env", "lean", "--version"], False)
        manifest = json.loads((ROOT / "lake-manifest.json").read_text())
        dependencies = []
        for package in manifest["packages"]:
            if package.get("type") != "git":
                continue
            path = ROOT / ".lake/packages" / package["name"]
            proc = subprocess.run(["git", "-C", str(path), "rev-parse", "HEAD"],
                                  text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            found = proc.stdout.strip()
            if proc.returncode or found != package["rev"]:
                raise RuntimeError(f"Dependency pin mismatch: {package['name']}")
            dependencies.append({"name": package["name"], "expected": package["rev"], "actual": found})
        (out / "provenance.json").write_text(json.dumps({"lean_version": version.strip(),
            "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
            "dependencies": dependencies}, indent=2) + "\n")
        # Separate targets are intentional: this also limits simultaneous local rebuilds.
        for name in modules + [check_module]:
            run("lake-" + name, [args.lake, "build", "+" + MODULE_PREFIX + name])
        run("lake-root", [args.lake, "build"])
        check_output = ""
        for name in modules + [check_module]:
            source = PACKET / (name + ".lean")
            target = ROOT / ".lake/build/lib/lean" / source.relative_to(ROOT).with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            output = run("strict-" + name, [args.lake, "env", "lean", "-j1",
                "-DwarningAsError=true", "-o", str(target), str(source.relative_to(ROOT))])
            if name == check_module:
                check_output = output
        closures = {}
        for name, body in re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]", check_output, re.S):
            closures[name] = sorted({x.strip() for x in body.split(",") if x.strip()})
        for name in re.findall(r"'([^']+)' does not depend on any axioms", check_output):
            closures[name] = []
        if set(closures) != set(expected):
            raise RuntimeError("Kernel axiom output is missing or has extra public declarations")
        for name, axioms in closures.items():
            if not set(axioms) <= STANDARD_AXIOMS:
                raise RuntimeError(f"Nonstandard axiom closure for {name}: {axioms}")
        unchanged = all(digest(ROOT / p) == sha for p, sha in hashes.items())
        if not unchanged:
            raise RuntimeError("A source changed while verification ran")
        (out / "axioms.json").write_text(json.dumps(closures, indent=2) + "\n")
        save_summary(True, unchanged=True, public_declarations=len(expected),
                     allowed_axioms=sorted(STANDARD_AXIOMS),
                     root_build_scope="Current public target proposition; not a proof of Theorem 1")
        print(json.dumps({"passed": True, "public_declarations": len(expected),
                          "unchanged": True, "summary": str(out / "summary.json")}), flush=True)
    except Exception as error:
        save_summary(False, error=str(error))
        print(str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
