#!/usr/bin/env python3
"""Run one explicit native validation command under the existing shared build lock."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

p = argparse.ArgumentParser()
p.add_argument('--tag', required=True)
p.add_argument('--base-sha', required=True)
p.add_argument('--source', action='append', default=[])
p.add_argument('command', nargs=argparse.REMAINDER)
a = p.parse_args()
if not a.tag or any(c not in 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-_' for c in a.tag):
    raise ValueError('invalid verification tag')
cmd = a.command[1:] if a.command[:1] == ['--'] else a.command
if not cmd:
    raise ValueError('missing command')
repo = Path(__file__).resolve().parents[2]
out = repo / 'CriticalEmbedding/ThirdBatch05/verification' / a.tag
out.mkdir(parents=True, exist_ok=False)
env = os.environ.copy()
env['PATH'] = str(repo.parent / 'toolchain/lean-4.35.0-linux/bin') + os.pathsep + env['PATH']
env['MATHLIB_CACHE_DIR'] = '/tmp/critical-tb05-mathlib-cache'
env['XDG_CACHE_HOME'] = '/tmp/critical-tb05-xdg-cache'
sources = {s: (repo / s).read_bytes() for s in a.source}
lock = open('/workspace/shared/critical-lean-build.lock', 'r+')
print('WAITING_FOR_SHARED_LOCK; native_started=false', flush=True)
fcntl.flock(lock, fcntl.LOCK_EX)
print('ACQUIRED_SHARED_LOCK', flush=True)
started = time.time()
with (out / 'process.log').open('wb') as log:
    proc = subprocess.run(cmd, cwd=repo, env=env, stdout=log, stderr=subprocess.STDOUT)
raw = (out / 'process.log').read_bytes()
record = {
    'base_sha': a.base_sha,
    'command': cmd,
    'cwd': str(repo),
    'exit_code': proc.returncode,
    'elapsed_seconds': time.time() - started,
    'lock_device': os.fstat(lock.fileno()).st_dev,
    'lock_inode': os.fstat(lock.fileno()).st_ino,
    'log_bytes': len(raw),
    'log_sha256': hashlib.sha256(raw).hexdigest(),
    'sources': {s: {
        'sha256': hashlib.sha256(b).hexdigest(),
        'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
        'unchanged': (repo / s).read_bytes() == b,
    } for s, b in sources.items()},
}
(out / 'process.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record), flush=True)
raise SystemExit(proc.returncode if proc.returncode else (0 if all(v['unchanged'] for v in record['sources'].values()) else 1))
