#!/usr/bin/env python3
"""Run one actual Lean check, serially, with source and command provenance."""
from pathlib import Path
import argparse, datetime, fcntl, hashlib, json, os, shlex, signal, subprocess, sys, time

packet = Path(__file__).resolve().parent
repo = packet.parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("module", help="Module basename within this packet, root-build, or public-build")
parser.add_argument("tag")
parser.add_argument("--build", action="store_true")
args = parser.parse_args()
for item in (args.module, args.tag):
    if not item or any(ch not in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-_." for ch in item):
        raise SystemExit("Invalid module/tag")
lean_bin = os.environ.get("CRITICAL_LEAN_BIN", "/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin")
env = os.environ.copy()
env["PATH"] = lean_bin + os.pathsep + env.get("PATH", "")
env["LEAN_NUM_THREADS"] = "1"
env.pop("LEAN_PATH", None)
manifest = json.loads((repo / "lake-manifest.json").read_text())
pinned_search_paths = [str(repo / ".lake/build/lib/lean")]
pinned_search_paths += [str((repo / ".lake/packages" / package["name"] / ".lake/build/lib/lean").resolve())
                        for package in manifest["packages"]]
lake = str(Path(lean_bin) / "lake")
source = packet / (args.module + ".lean")
if args.module == "public-build":
    cmd = [lake, "build", "--fail-fast", "+CriticalEmbedding.CompactParametrix.CoreChecks:olean",
           "+CriticalEmbedding.CompactParametrix.ProjectedChecks:olean", "CriticalEmbedding"]
    before = None
elif args.module == "root-build":
    cmd = [lake, "build"]
    before = None
elif args.build:
    cmd = [lake, "build", "--fail-fast", "+CriticalEmbedding.CompactParametrix." + args.module + ":olean"]
    before = hashlib.sha256(source.read_bytes()).hexdigest()
else:
    rel = source.relative_to(repo)
    out = repo / ".lake/build/lib/lean" / rel.with_suffix(".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    env["LEAN_PATH"] = os.pathsep.join(pinned_search_paths)
    cmd = [str(Path(lean_bin) / "lean"), "-j1", "-DwarningAsError=true", "-o", str(out), str(rel)]
    before = hashlib.sha256(source.read_bytes()).hexdigest()
logs = packet / "Logs"
logs.mkdir(exist_ok=True)
log = logs / (args.module + "-" + args.tag + ".log")
with (logs / "compile.lock").open("a") as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    shared_lock_path = Path(os.environ.get("CRITICAL_SHARED_LOCK", "/workspace/shared/critical-lean-build.lock"))
    shared_lock = shared_lock_path.open("r") if shared_lock_path.exists() else None
    if shared_lock is not None:
        fcntl.flock(shared_lock, fcntl.LOCK_EX)
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    t = time.monotonic()
    with log.open("w", buffering=1) as stream:
        stream.write("COMMAND: " + shlex.join(cmd) + "\nCWD: " + str(repo) + "\n")
        stream.write("LEAN_NUM_THREADS=1\nSOURCE_SHA256=" + str(before) + "\n")
        if "LEAN_PATH" in env:
            stream.write("LEAN_PATH=" + env["LEAN_PATH"] + "\n")
        process = subprocess.Popen(cmd, cwd=repo, env=env, stdout=stream,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = process.wait(timeout=600 if args.module in ("root-build", "public-build") or args.build else 90)
        except (subprocess.TimeoutExpired, KeyboardInterrupt) as reason:
            code = 124 if isinstance(reason, subprocess.TimeoutExpired) else 130
            stream.write("\nRUNNER_TERMINATION=" + str(code) + "\n")
            os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=3)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait(timeout=3)
        seconds = time.monotonic() - t
        stream.write(f"\nEXIT_STATUS={code}\nELAPSED_SECONDS={seconds:.3f}\n")
    after = hashlib.sha256(source.read_bytes()).hexdigest() if before else None
    receipt = {"command": cmd, "cwd": str(repo), "source": str(source) if before else None,
               "source_sha256_before": before, "source_sha256_after": after,
               "exit_code": code, "seconds": seconds,
               "host_started_at": started, "log_sha256": hashlib.sha256(log.read_bytes()).hexdigest(),
               "toolchain": "leanprover/lean4:v4.35.0",
               "lean_path": pinned_search_paths if "LEAN_PATH" in env else None,
               "mathlib_rev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
               "shared_lock": str(shared_lock_path) if shared_lock is not None else None,
               "scope": "auxiliary packet; root build alone does not prove Theorem 1"}
    log.with_suffix(".json").write_text(json.dumps(receipt, indent=2) + "\n")
    if shared_lock is not None:
        shared_lock.close()
print(log.read_text()[-18000:])
if before != after:
    print("SOURCE_CHANGED_DURING_CHECK")
    raise SystemExit(2)
raise SystemExit(code)

