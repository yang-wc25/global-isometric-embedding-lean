#!/usr/bin/env python3
"""Serial native checks for the owned third-batch-05 modules; no success inference."""
import argparse
import fcntl
import hashlib
import json
import os
import signal
from pathlib import Path
import subprocess
import time

p = argparse.ArgumentParser()
p.add_argument('--tag', required=True)
p.add_argument('--base-sha', required=True)
p.add_argument('--lock-timeout', type=int, default=0)
p.add_argument('--queued-lock', action='store_true')
p.add_argument('--stop-on-failure', action='store_true')
p.add_argument('--lake-owned', action='store_true')
p.add_argument('--lake-u1', action='store_true')
p.add_argument('--lake-default', action='store_true')
p.add_argument('modules', nargs='+')
a = p.parse_args()
repo = Path(__file__).resolve().parents[2]
scope = repo / 'CriticalEmbedding/ThirdBatch05'
out = scope / 'verification' / a.tag
out.mkdir(parents=True, exist_ok=False)
runtime = repo.parent / 'toolchain/lean-4.35.0-linux/bin'
env = os.environ.copy()
env['PATH'] = str(runtime) + os.pathsep + env['PATH']
env['MATHLIB_CACHE_DIR'] = str(repo.parent / 'mathlib-cache')
env['XDG_CACHE_HOME'] = str(repo.parent / 'cache')
lock = open('/workspace/shared/critical-lean-build.lock', 'r+')
try:
    if a.queued_lock:
        print('WAITING_FOR_SHARED_LOCK; native_started=false', flush=True)
        fcntl.flock(lock, fcntl.LOCK_EX)
        print('ACQUIRED_SHARED_LOCK', flush=True)
    elif a.lock_timeout:
        if not 1 <= a.lock_timeout <= 60:
            raise ValueError('lock timeout must be at most 60 seconds')
        def lock_timeout(signum, frame):
            raise TimeoutError('shared lock wait timed out')
        signal.signal(signal.SIGALRM, lock_timeout)
        signal.alarm(a.lock_timeout)
        fcntl.flock(lock, fcntl.LOCK_EX)
        signal.alarm(0)
    else:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
except (BlockingIOError, TimeoutError):
    (out / 'not-started.json').write_text(json.dumps({'reason': 'shared lock busy', 'native_started': False}) + '\n')
    raise SystemExit(75)
records = []
for name in a.modules:
    if not name.isidentifier():
        raise ValueError(name)
    src = scope / (name + '.lean')
    srcbytes = src.read_bytes()
    target = repo / '.lake/build/lib/lean/CriticalEmbedding/ThirdBatch05' / (name + '.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    cmd = [str(runtime / 'lake'), 'env', 'lean', '-j', '1', '-DwarningAsError=true', '-o', str(target), str(src.relative_to(repo))]
    started = time.time()
    with (out / (name + '.log')).open('wb') as log:
        proc = subprocess.run(cmd, cwd=repo, env=env, stdout=log, stderr=subprocess.STDOUT)
    record = {'module': name, 'base_sha': a.base_sha, 'command': cmd, 'cwd': str(repo), 'exit_code': proc.returncode, 'elapsed_seconds': time.time() - started, 'source_sha256': hashlib.sha256(srcbytes).hexdigest(), 'source_git_blob': hashlib.sha1(b'blob ' + str(len(srcbytes)).encode() + b'\0' + srcbytes).hexdigest(), 'source_unchanged': src.read_bytes() == srcbytes, 'lock_device': os.fstat(lock.fileno()).st_dev, 'lock_inode': os.fstat(lock.fileno()).st_ino}
    raw = (out / (name + '.log')).read_bytes()
    record['log_bytes'] = len(raw)
    record['log_sha256'] = hashlib.sha256(raw).hexdigest()
    if proc.returncode == 0:
        record['olean_sha256'] = hashlib.sha256(target.read_bytes()).hexdigest()
    (out / (name + '.json')).write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps(record), flush=True)
    records.append(record)
    if a.stop_on_failure and (proc.returncode != 0 or not record['source_unchanged']):
        break
lean_complete = len(records) == len(a.modules) and all(x['exit_code'] == 0 and x['source_unchanged'] for x in records)
extra = []
if a.lake_owned and a.lake_u1:
    raise ValueError('choose one explicit library gate')
if a.lake_u1:
    extra.append(('lake-u1', [str(runtime / 'lake'), '--wfail', 'build', '+CriticalEmbedding.ThirdBatch05.UniformMarkSeparation', '+CriticalEmbedding.ThirdBatch05.U1OnlyChecks']))
if a.lake_owned:
    extra.append(('lake-owned', [str(runtime / 'lake'), '--wfail', 'build', '+CriticalEmbedding.ThirdBatch05.All', '+CriticalEmbedding.ThirdBatch05.Checks']))
if a.lake_default:
    extra.append(('lake-default', [str(runtime / 'lake'), 'build']))
if lean_complete:
    for label, cmd in extra:
        tracked = list(scope.glob('*.lean')) + [repo / p for p in ['CriticalEmbedding.lean', 'CriticalEmbedding/Foundations/Target.lean', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']]
        before = {str(p.relative_to(repo)): p.read_bytes() for p in tracked}
        started = time.time()
        with (out / (label + '.log')).open('wb') as log:
            proc = subprocess.run(cmd, cwd=repo, env=env, stdout=log, stderr=subprocess.STDOUT)
        raw = (out / (label + '.log')).read_bytes()
        record = {'module': label, 'base_sha': a.base_sha, 'command': cmd, 'cwd': str(repo), 'exit_code': proc.returncode, 'elapsed_seconds': time.time() - started, 'source_unchanged': all((repo / p).read_bytes() == b for p, b in before.items()), 'source_sha256': {p: hashlib.sha256(b).hexdigest() for p, b in before.items()}, 'log_bytes': len(raw), 'log_sha256': hashlib.sha256(raw).hexdigest(), 'lock_device': os.fstat(lock.fileno()).st_dev, 'lock_inode': os.fstat(lock.fileno()).st_ino}
        (out / (label + '.json')).write_text(json.dumps(record, indent=2) + '\n')
        print(json.dumps(record), flush=True)
        records.append(record)
        if proc.returncode != 0 or not record['source_unchanged']:
            break
(out / 'summary.json').write_text(json.dumps(records, indent=2) + '\n')
raise SystemExit(0 if len(records) == len(a.modules) + len(extra) and all(x['exit_code'] == 0 and x['source_unchanged'] for x in records) else 1)
