#!/usr/bin/env python3
"""Run a real Lean or Lake command and retain exact source hashes and outcomes.

The default mode compiles source into this checkout only. Dependencies are
read from the existing pinned package paths. No network or cache fetch occurs.
"""
from pathlib import Path
import datetime
import fcntl
import hashlib
import json
import os
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
OWNED = ROOT / 'CriticalEmbedding/NewBatch08'
TOOLCHAIN = Path(os.environ.get('B08_LEAN_BIN',
    '/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin'))
env = os.environ.copy()
env['PATH'] = str(TOOLCHAIN) + ':' + env.get('PATH', '')
env['LEAN_NUM_THREADS'] = '1'
env['GIT_TERMINAL_PROMPT'] = '0'
env['LEAN_PATH'] = ':'.join([str(ROOT / '.lake/build/lib/lean')] +
    [str(p / '.lake/build/lib/lean') for p in sorted((ROOT / '.lake/packages').iterdir())])
mode, *args = sys.argv[1:]
lock_path = Path(os.environ.get('B08_LEAN_LOCK', '/workspace/shared/critical-lean-build.lock'))
lock_path.parent.mkdir(parents=True, exist_ok=True)
if mode == 'lean':
    path = Path(args[0])
    if path.is_absolute():
        path = path.relative_to(ROOT)
    if path.suffix != '.lean' or '..' in path.parts:
        raise SystemExit('A local Lean source is required')
    out = ROOT / '.lake/build/lib/lean' / path.with_suffix('.olean')
    out.parent.mkdir(parents=True, exist_ok=True)
    cmd = [str(TOOLCHAIN / 'lean'), '-j1', '-DwarningAsError=true',
           '-o', str(out.relative_to(ROOT)), str(path)]
    tag = path.stem
elif mode == 'build':
    cmd = ['lake', 'build', *args]
    tag = 'lake-build'
else:
    raise SystemExit('Usage: run.py lean SOURCE | build [TARGET...]')

def hashes():
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(OWNED.rglob('*.lean'))}

logs = OWNED / 'Validation/attempts'
logs.mkdir(parents=True, exist_ok=True)
stamp = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S.%fZ')
log = logs / (stamp + '-' + tag + '.log')
receipt = log.with_suffix('.json')
before = hashes()
data = {'utc': stamp, 'cwd': str(ROOT), 'command': cmd,
        'LEAN_PATH': env['LEAN_PATH'], 'lock_path': str(lock_path),
        'queued_source_sha256': before, 'runner_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
receipt.write_text(json.dumps(data, indent=2) + '\n')
with lock_path.open('a') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    data.update(started_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                source_sha256_before=hashes())
    receipt.write_text(json.dumps(data, indent=2) + '\n')
    start = time.monotonic()
    with log.open('w') as stream:
        stream.write('COMMAND: ' + ' '.join(cmd) + '\nCWD: ' + str(ROOT) + '\n\n')
        stream.flush()
        result = subprocess.run(cmd, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT)
        stream.write('\nPROCESS_EXIT=' + str(result.returncode) + '\n')
    data.update(exit_code=result.returncode, seconds=round(time.monotonic()-start, 3),
                source_sha256_after=hashes(), log_sha256=hashlib.sha256(log.read_bytes()).hexdigest())
    receipt.write_text(json.dumps(data, indent=2) + '\n')
print(str(log))
print(log.read_text())
raise SystemExit(result.returncode)
