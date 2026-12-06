#!/usr/bin/env python3
"""Recompile the owned public entry without access to its authored olean directory."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

p = argparse.ArgumentParser()
p.add_argument('--tag', required=True)
p.add_argument('--base-sha', required=True)
a = p.parse_args()
if not re.fullmatch(r'[A-Za-z0-9_-]+', a.tag):
    raise ValueError('invalid tag')
repo = Path(__file__).resolve().parents[2]
scope = repo / 'CriticalEmbedding/ThirdBatch05'
out = scope / 'verification' / a.tag
out.mkdir(parents=True, exist_ok=False)
fresh = out / 'compiled'
fresh.mkdir()
runtime = repo.parent / 'toolchain/lean-4.35.0-linux/bin'
env = os.environ.copy()
env['PATH'] = str(runtime) + os.pathsep + env['PATH']
lock = open('/workspace/shared/critical-lean-build.lock', 'r+')
print('WAITING_FOR_SHARED_LOCK; native_started=false', flush=True)
fcntl.flock(lock, fcntl.LOCK_EX)
print('ACQUIRED_SHARED_LOCK', flush=True)
envcmd = [str(runtime / 'lake'), 'env', 'python3', '-c',
          "import os,json;print(json.dumps({k:os.getenv(k) for k in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LD_LIBRARY_PATH']}))"]
envproc = subprocess.run(envcmd, cwd=repo, env=env, capture_output=True)
(out / 'environment.log').write_bytes(envproc.stdout + envproc.stderr)
if envproc.returncode:
    (out / 'environment.json').write_text(json.dumps({'command': envcmd, 'exit_code': envproc.returncode}) + '\n')
    raise SystemExit(envproc.returncode)
lakeenv = json.loads(envproc.stdout)
for k, v in lakeenv.items():
    if v is not None:
        env[k] = v
authored = (repo / '.lake/build/lib/lean').resolve()
oldpaths = env['LEAN_PATH'].split(os.pathsep)
paths = [x for x in oldpaths if (repo / x).resolve() != authored]
env['LEAN_PATH'] = os.pathsep.join([str(fresh)] + paths)
(out / 'environment.json').write_text(json.dumps({
    'command': envcmd, 'exit_code': 0, 'authored_output_excluded': str(authored),
    'fresh_prefix': str(fresh), 'LEAN_PATH': env['LEAN_PATH'],
    'lock_device': os.fstat(lock.fileno()).st_dev,
    'lock_inode': os.fstat(lock.fileno()).st_ino,
}, indent=2) + '\n')
names = ['UniformMarkSeparation', 'CompactRootExceptions', 'EquatorialRetraction',
         'EquatorialHomotopy', 'EquatorialNaturality', 'All', 'Checks']
modules = ['CriticalEmbedding/ThirdBatch05/' + x for x in names]
modules += ['CriticalEmbedding/Foundations/Target', 'CriticalEmbedding']
records = []
for name in modules:
    src = repo / (name + '.lean')
    before = src.read_bytes()
    target = fresh / (name + '.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    cmd = [str(runtime / 'lean'), '-j', '1', '-DwarningAsError=true',
           '-o', str(target), str(src.relative_to(repo))]
    logpath = out / (name.replace('/', '__') + '.log')
    started = time.time()
    with logpath.open('wb') as log:
        proc = subprocess.run(cmd, cwd=repo, env=env, stdout=log, stderr=subprocess.STDOUT)
    raw = logpath.read_bytes()
    record = {
        'module': name.replace('/', '.'), 'base_sha': a.base_sha,
        'command': cmd, 'cwd': str(repo), 'exit_code': proc.returncode,
        'elapsed_seconds': time.time() - started,
        'source_sha256': hashlib.sha256(before).hexdigest(),
        'source_git_blob': hashlib.sha1(b'blob ' + str(len(before)).encode() + b'\0' + before).hexdigest(),
        'source_unchanged': src.read_bytes() == before,
        'log_bytes': len(raw), 'log_sha256': hashlib.sha256(raw).hexdigest(),
        'olean_sha256': hashlib.sha256(target.read_bytes()).hexdigest() if proc.returncode == 0 else None,
        'lock_device': os.fstat(lock.fileno()).st_dev,
        'lock_inode': os.fstat(lock.fileno()).st_ino,
    }
    (out / (name.replace('/', '__') + '.json')).write_text(json.dumps(record, indent=2) + '\n')
    records.append(record)
    print(json.dumps(record), flush=True)
    if proc.returncode or not record['source_unchanged']:
        break
complete = len(records) == len(modules) and all(x['exit_code'] == 0 and x['source_unchanged'] for x in records)
(out / 'summary.json').write_text(json.dumps({'complete': complete, 'expected_modules': len(modules), 'records': records}, indent=2) + '\n')
raise SystemExit(0 if complete else 1)
