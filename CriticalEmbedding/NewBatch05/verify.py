#!/usr/bin/env python3
"""Run one explicit validation command and preserve its actual receipt."""
import datetime, hashlib, json, os, pathlib, subprocess, sys, time

root = pathlib.Path(__file__).resolve().parents[2]
owned = root / "CriticalEmbedding/NewBatch05"
tag, *command = sys.argv[1:]
if not command or not tag.replace("-", "").replace("_", "").isalnum():
    raise SystemExit("usage: verify.py TAG COMMAND [ARG ...]")
outdir = owned / "verification"
outdir.mkdir(exist_ok=True)
log = outdir / (tag + ".log")
receipt = outdir / (tag + ".json")
if log.exists() or receipt.exists():
    raise SystemExit("refusing to overwrite a validation receipt")
def sources():
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(owned.glob("*.lean"))}
before = sources()
env = os.environ.copy()
env["LEAN_NUM_THREADS"] = "1"
runtime = pathlib.Path("/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin")
if runtime.is_dir():
    env["PATH"] = str(runtime) + os.pathsep + env.get("PATH", "")
if pathlib.Path(command[0]).name == "lean":
    env["LEAN_PATH"] = os.pathsep.join(
        [str(root / ".lake/build/lib/lean")] +
        [str(p / ".lake/build/lib/lean") for p in sorted((root / ".lake/packages").iterdir())
         if p.is_dir()])
start = time.monotonic()
record = {"command": command, "cwd": str(root), "started_host_utc":
          datetime.datetime.now(datetime.timezone.utc).isoformat(), "sources_before": before}
with log.open("w") as output:
    process = subprocess.Popen(command, cwd=root, env=env, stdout=output, stderr=subprocess.STDOUT)
    try:
        status = process.wait()
    except KeyboardInterrupt:
        process.send_signal(2)
        status = process.wait()
        record["interrupted"] = True
record.update(exit_code=status, elapsed_seconds=time.monotonic()-start,
              sources_after=sources(), log_sha256=hashlib.sha256(log.read_bytes()).hexdigest())
receipt.write_text(json.dumps(record, indent=2, ensure_ascii=False)+"\n")
print(json.dumps({k: record[k] for k in ("command", "exit_code", "elapsed_seconds", "log_sha256")}))
print(log.read_text()[-5000:])
raise SystemExit(status)

