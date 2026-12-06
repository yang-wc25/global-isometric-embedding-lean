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
p.add_argument('--modules', nargs='+')
p.add_argument('--lake-targets', nargs='+', default=[])
p.add_argument('--prepare-mathlib-modules', nargs='+', default=[])
p.add_argument('--verification-scope', choices=['published-inputs', 'upstream-candidate',
                                               'published-upstream-local-candidates'],
               default='published-inputs')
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
# Keep every writable build artifact local to this checkout.
env['LAKE_ARTIFACT_CACHE'] = 'false'
env['PATH'] = str(runtime) + os.pathsep + env['PATH']
names = ['UniformMarkSeparation', 'CompactRootExceptions', 'EquatorialRetraction',
         'EquatorialHomotopy', 'EquatorialNaturality', 'All', 'Checks']
modules = ['CriticalEmbedding/ThirdBatch05/' + x for x in names]
modules += ['CriticalEmbedding/Foundations/Target', 'CriticalEmbedding']
if a.modules:
    if any(not re.fullmatch(r'CriticalEmbedding(?:/[A-Za-z0-9_]+)*', x) for x in a.modules):
        raise ValueError('invalid module path')
    modules = a.modules
if any(not re.fullmatch(r'CriticalEmbedding(?:\.[A-Za-z0-9_]+)*', x) for x in a.lake_targets):
    raise ValueError('invalid Lake target')
if any(not re.fullmatch(r'Mathlib(?:\.[A-Za-z0-9_]+)+', x)
       for x in a.prepare_mathlib_modules):
    raise ValueError('invalid Mathlib preparation target')
tracked = [name + '.lean' for name in modules]
tracked += ['.lake/packages/mathlib/' + name.replace('.', '/') + '.lean'
            for name in a.prepare_mathlib_modules]
tracked += ['lakefile.lean', 'lake-manifest.json', 'lean-toolchain']
frozen = {name: (repo / name).read_bytes() for name in tracked}
snapshots = out / 'sources'
snapshots.mkdir()
input_hashes = {}
for name, raw in frozen.items():
    snapshot_name = name.replace('/', '__').removeprefix('.') + '.txt'
    (snapshots / snapshot_name).write_bytes(raw)
    input_hashes[name] = {
        'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
        'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
    }
(out / 'input-freeze.json').write_text(json.dumps(input_hashes, indent=2) + '\n')
(out / 'runner.py.txt').write_bytes(Path(__file__).read_bytes())
def inputs_unchanged():
    return all((repo / name).read_bytes() == raw for name, raw in frozen.items())

lock = open('/workspace/shared/critical-lean-build.lock', 'r+')
print('WAITING_FOR_SHARED_LOCK; native_started=false', flush=True)
fcntl.flock(lock, fcntl.LOCK_EX)
print('ACQUIRED_SHARED_LOCK', flush=True)
if not inputs_unchanged():
    (out / 'input-mismatch.json').write_text(json.dumps({
        'native_started': False, 'reason': 'frozen input changed while waiting',
    }) + '\n')
    raise SystemExit(1)
envcmd = [str(runtime / 'lake'), 'env', 'python3', '-c',
          "import os,json;print(json.dumps({k:os.getenv(k) for k in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LD_LIBRARY_PATH','LAKE_ARTIFACT_CACHE']}))"]
envproc = subprocess.run(envcmd, cwd=repo, env=env, capture_output=True)
(out / 'environment.log').write_bytes(envproc.stdout + envproc.stderr)
if envproc.returncode:
    (out / 'environment.json').write_text(json.dumps({'command': envcmd, 'exit_code': envproc.returncode}) + '\n')
    raise SystemExit(envproc.returncode)
lakeenv = json.loads(envproc.stdout)
for k, v in lakeenv.items():
    if v is not None:
        env[k] = v
lakebuildenv = env.copy()
authored = (repo / '.lake/build/lib/lean').resolve()
oldpaths = env['LEAN_PATH'].split(os.pathsep)
paths = [x for x in oldpaths if (repo / x).resolve() != authored]
env['LEAN_PATH'] = os.pathsep.join([str(fresh)] + paths)
(out / 'environment.json').write_text(json.dumps({
    'command': envcmd, 'exit_code': 0, 'authored_output_excluded': str(authored),
    'fresh_prefix': str(fresh), 'LEAN_PATH': env['LEAN_PATH'],
    'LAKE_ARTIFACT_CACHE': env['LAKE_ARTIFACT_CACHE'],
    'lock_device': os.fstat(lock.fileno()).st_dev,
    'lock_inode': os.fstat(lock.fileno()).st_ino,
}, indent=2) + '\n')
prepare_record = None
if a.prepare_mathlib_modules:
    cmd = [str(runtime / 'lake'), '--no-cache', '--wfail', 'build'] + [
        '+' + x for x in a.prepare_mathlib_modules]
    logpath = out / 'prepare-mathlib.log'
    started = time.time()
    with logpath.open('wb') as log:
        proc = subprocess.run(cmd, cwd=repo, env=lakebuildenv,
                              stdout=log, stderr=subprocess.STDOUT)
    raw = logpath.read_bytes()
    prepare_record = {
        'module': 'prepare-mathlib', 'base_sha': a.base_sha,
        'verification_scope': a.verification_scope, 'command': cmd, 'cwd': str(repo),
        'exit_code': proc.returncode, 'elapsed_seconds': time.time() - started,
        'all_frozen_inputs_unchanged': inputs_unchanged(), 'input_hashes': input_hashes,
        'log_bytes': len(raw), 'log_sha256': hashlib.sha256(raw).hexdigest(),
        'LEAN_PATH': lakebuildenv['LEAN_PATH'],
        'LAKE_ARTIFACT_CACHE': lakebuildenv['LAKE_ARTIFACT_CACHE'],
        'lock_device': os.fstat(lock.fileno()).st_dev,
        'lock_inode': os.fstat(lock.fileno()).st_ino,
    }
    (out / 'prepare-mathlib.json').write_text(json.dumps(prepare_record, indent=2) + '\n')
    print(json.dumps(prepare_record), flush=True)
    if proc.returncode or not prepare_record['all_frozen_inputs_unchanged']:
        (out / 'summary.json').write_text(json.dumps({
            'complete': False, 'verification_scope': a.verification_scope,
            'expected_modules': len(modules), 'records': [],
            'prepare_mathlib_modules': a.prepare_mathlib_modules,
            'prepare_record': prepare_record,
            'lake_targets': a.lake_targets, 'lake_record': None,
        }, indent=2) + '\n')
        raise SystemExit(proc.returncode if proc.returncode else 1)
records = []
for name in modules:
    src = repo / (name + '.lean')
    before = frozen[name + '.lean']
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
        'verification_scope': a.verification_scope,
        'command': cmd, 'cwd': str(repo), 'exit_code': proc.returncode,
        'elapsed_seconds': time.time() - started,
        'source_sha256': hashlib.sha256(before).hexdigest(),
        'source_git_blob': hashlib.sha1(b'blob ' + str(len(before)).encode() + b'\0' + before).hexdigest(),
        'source_unchanged': src.read_bytes() == before,
        'all_frozen_inputs_unchanged': inputs_unchanged(),
        'log_bytes': len(raw), 'log_sha256': hashlib.sha256(raw).hexdigest(),
        'olean_sha256': hashlib.sha256(target.read_bytes()).hexdigest() if proc.returncode == 0 else None,
        'lock_device': os.fstat(lock.fileno()).st_dev,
        'lock_inode': os.fstat(lock.fileno()).st_ino,
    }
    (out / (name.replace('/', '__') + '.json')).write_text(json.dumps(record, indent=2) + '\n')
    records.append(record)
    print(json.dumps(record), flush=True)
    if proc.returncode or not record['source_unchanged'] or not record['all_frozen_inputs_unchanged']:
        break
strict_complete = len(records) == len(modules) and all(
    x['exit_code'] == 0 and x['source_unchanged'] and x['all_frozen_inputs_unchanged']
    for x in records)
lake_record = None
if strict_complete and a.lake_targets:
    cmd = [str(runtime / 'lake'), '--no-cache', '--wfail', 'build'] + ['+' + x for x in a.lake_targets]
    logpath = out / 'lake-explicit.log'
    started = time.time()
    with logpath.open('wb') as log:
        proc = subprocess.run(cmd, cwd=repo, env=lakebuildenv,
                              stdout=log, stderr=subprocess.STDOUT)
    raw = logpath.read_bytes()
    lake_record = {
        'module': 'lake-explicit', 'base_sha': a.base_sha,
        'verification_scope': a.verification_scope, 'command': cmd, 'cwd': str(repo),
        'exit_code': proc.returncode, 'elapsed_seconds': time.time() - started,
        'all_frozen_inputs_unchanged': inputs_unchanged(), 'input_hashes': input_hashes,
        'log_bytes': len(raw), 'log_sha256': hashlib.sha256(raw).hexdigest(),
        'LEAN_PATH': lakebuildenv['LEAN_PATH'],
        'LAKE_ARTIFACT_CACHE': lakebuildenv['LAKE_ARTIFACT_CACHE'],
        'lock_device': os.fstat(lock.fileno()).st_dev,
        'lock_inode': os.fstat(lock.fileno()).st_ino,
    }
    (out / 'lake-explicit.json').write_text(json.dumps(lake_record, indent=2) + '\n')
    print(json.dumps(lake_record), flush=True)
complete = strict_complete and (not a.lake_targets or (
    lake_record['exit_code'] == 0 and lake_record['all_frozen_inputs_unchanged']))
(out / 'summary.json').write_text(json.dumps({'complete': complete,
    'verification_scope': a.verification_scope,
    'expected_modules': len(modules), 'records': records,
    'prepare_mathlib_modules': a.prepare_mathlib_modules, 'prepare_record': prepare_record,
    'lake_targets': a.lake_targets, 'lake_record': lake_record}, indent=2) + '\n')
raise SystemExit(0 if complete else 1)
