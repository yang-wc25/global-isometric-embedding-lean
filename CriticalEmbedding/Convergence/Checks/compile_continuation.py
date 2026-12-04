#!/usr/bin/env python3
"""Serial, narrow Lean compilation against the pinned shared packages.

This does not change Lake configuration or compile uncached Mathlib modules.
All generated output and logs stay in the caller's checkout. Missing cache
entries are reported explicitly. A per-checkout lock serializes agent builds.
"""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("modules", nargs="+")
    parser.add_argument("--shared", required=True, type=Path)
    parser.add_argument("--log-tag", required=True)
    parser.add_argument("--fresh", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    shared = args.shared.resolve()
    packages = shared / "repo/.lake/packages"
    upstream = shared / "vendor/global-embedding-lean"
    lean = shared / "toolchain/lean-4.35.0-linux/bin/lean"
    output = root / ".lake/build/lib/lean"
    output.mkdir(parents=True, exist_ok=True)
    logs = root / "CriticalEmbedding/Convergence/Logs/Continuation"
    logs.mkdir(parents=True, exist_ok=True)
    cache_paths = sorted(p / ".lake/build/lib/lean" for p in packages.iterdir())
    cache_paths.append(lean.parent.parent / "lib/lean")
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_PATH"] = ":".join(map(str, [output, *cache_paths]))
    targets = [m.removesuffix(".lean").replace("/", ".") for m in args.modules]
    visited = set()
    ordered = []
    fingerprints = {}

    def visit(module):
        if module in visited:
            return fingerprints[module]
        visited.add(module)
        relative = Path(*module.split(".")).with_suffix(".lean")
        if module.startswith("CriticalEmbedding"):
            source_root = root
        elif module.startswith("GlobalEmbedding"):
            source_root = upstream / "src/Foundations"
        elif module.startswith("Initialization."):
            source_root = upstream / "src/Initialization"
        else:
            artifact = relative.with_suffix(".olean")
            if not any((p / artifact).exists() for p in cache_paths):
                raise RuntimeError(f"MISSING_CACHE {module}")
            fingerprints[module] = "pinned:" + module
            return fingerprints[module]
        source = source_root / relative
        content = source.read_text()
        imports = []
        for line in re.findall(r"^\s*(?:public\s+|private\s+)?import\s+([^\n]+)", content, re.M):
            for imported in line.split():
                if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", imported):
                    imports.append(visit(imported))
                else:
                    break
        ordered.append((module, source_root, relative))
        fingerprints[module] = hashlib.sha256(
            (content + "\nIMPORT_FINGERPRINTS\n" + "\n".join(imports)).encode()).hexdigest()
        return fingerprints[module]

    lock_path = root / ".lake/convergence-compile.lock"
    with lock_path.open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        # File symlinks keep a single complete GlobalEmbedding import namespace
        # without directing newly compiled output into another window's checkout.
        shared_export = upstream / ".lake/build/lib/lean"
        if shared_export.exists():
            for path in shared_export.rglob("*"):
                if path.is_file():
                    dest = output / path.relative_to(shared_export)
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    if not dest.exists() and not dest.is_symlink():
                        dest.symlink_to(path)
        for module in targets:
            visit(module)
        combined = logs / f"{args.log_tag}.log"
        with combined.open("w") as receipt:
            def report(text):
                print(text, flush=True)
                receipt.write(text + "\n")
                receipt.flush()
            report("LEAN_PATH=" + env["LEAN_PATH"])
            report(subprocess.check_output([str(lean), "--version"], text=True).strip())
            for module, source_root, relative in ordered:
                source = source_root / relative
                digest = hashlib.sha256(source.read_bytes()).hexdigest()
                artifact = output / relative.with_suffix(".olean")
                stamp = artifact.with_suffix(".closure-sha256")
                if artifact.is_symlink():
                    # Its source comes from the same pinned shared checkout.
                    if module not in targets and not args.fresh:
                        report("SHARED_PINNED_ARTIFACT " + module)
                        continue
                    artifact.unlink()
                if (artifact.exists() and stamp.exists() and stamp.read_text() == fingerprints[module]
                        and not args.fresh and module not in targets):
                    report("UNCHANGED_SOURCE_ARTIFACT " + module + " " + digest)
                    continue
                artifact.parent.mkdir(parents=True, exist_ok=True)
                # Lean may emit companion files beside the .olean. Never
                # follow a shared artifact symlink while compiling locally.
                for companion in artifact.parent.glob(artifact.stem + ".*"):
                    if companion.is_symlink():
                        companion.unlink()
                # The pinned dependency is compiled without rewriting its
                # source or upgrading its existing style warnings to errors.
                # Every owned module remains strict; all proof closures are
                # audited independently with #print axioms.
                warning_option = ("-DwarningAsError=true" if source_root == root
                                  else "-DwarningAsError=false")
                command = [str(lean), "-j1", warning_option, "-R", str(source_root),
                           "-o", str(artifact), str(relative)]
                report("SOURCE_SHA256=" + digest + " " + str(source))
                report("COMMAND=" + json.dumps(command))
                start = time.monotonic()
                result = subprocess.run(command, cwd=source_root, env=env,
                                        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                report(result.stdout.rstrip())
                report(f"EXIT_STATUS={result.returncode} ELAPSED_SECONDS={time.monotonic()-start:.3f}")
                if result.returncode:
                    artifact.unlink(missing_ok=True)
                    stamp.unlink(missing_ok=True)
                    return result.returncode
                stamp.write_text(fingerprints[module])
        return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except RuntimeError as error:
        print(error, file=sys.stderr)
        sys.exit(2)
