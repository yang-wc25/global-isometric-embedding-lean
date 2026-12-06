#!/usr/bin/env python3
"""One native command for C02-VI or C02-DK under the existing shared lock."""
import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[3]
topic = 'dictionary' if sys.argv[1].startswith('dk-') else 'velocity'
out = Path(__file__).resolve().parent / topic / sys.argv[1]
out.mkdir(parents=True, exist_ok=False)
runtime = Path('/workspace/shared/critical-lean-runtime-v4.35.0/lean-4.35.0-linux')
lock = Path('/workspace/shared/critical-lean-build.lock')
cmd = [str(runtime / 'bin/lake')] + sys.argv[2:]
utc = lambda: dt.datetime.now(dt.timezone.utc).isoformat()
sha = lambda b: hashlib.sha256(b).hexdigest()
names = ['lakefile.lean', 'lake-manifest.json', 'lean-toolchain',
         'CriticalEmbedding/NewBatch10/EqualDimRegularZeros.lean']
names += [str(p.relative_to(root)) for p in sorted(
    (root / 'CriticalEmbedding/ThirdBatch02/ProjectedImmersion').glob('*.lean'))]
if topic == 'dictionary':
    names += [str(p.relative_to(root)) for p in sorted(
        (root / 'CriticalEmbedding/ThirdBatch02/MetricDictionary').glob('*.lean'))]
before = {n: sha((root / n).read_bytes()) for n in names}
for n in names:
    dest = out / 'inputs' / n
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(root / n, dest)
receipt = {'argv': cmd, 'cwd': str(root), 'created_at': utc(),
           'inputs_before': before, 'runtime': str(runtime), 'lock': str(lock),
           'runner_sha256': sha(Path(__file__).read_bytes())}
receipt_file = out / 'receipt.json'
save = lambda: receipt_file.write_text(json.dumps(receipt, indent=2) + '\n')
save()
env = dict(os.environ)
env['PATH'] = str(runtime / 'bin') + os.pathsep + env.get('PATH', '')
env['LEAN_NUM_THREADS'] = '1'
env['GIT_OPTIONAL_LOCKS'] = '0'
print('WAITING_FOR_SHARED_LOCK ' + str(out), flush=True)
fd = os.open(lock, os.O_RDWR)
try:
    fcntl.flock(fd, fcntl.LOCK_EX)
    receipt['lock_acquired_at'] = utc()
    receipt['lock_inode'] = os.fstat(fd).st_ino
    print('LOCK_ACQUIRED ' + receipt['lock_acquired_at'], flush=True)
    start = time.monotonic()
    with (out / 'native.log').open('wb') as log:
        result = subprocess.run(cmd, cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT)
    receipt.update(exit_code=result.returncode, seconds=time.monotonic() - start,
                   completed_at=utc(), log_sha256=sha((out / 'native.log').read_bytes()))
finally:
    fcntl.flock(fd, fcntl.LOCK_UN)
    os.close(fd)
receipt['inputs_after'] = {n: sha((root / n).read_bytes()) for n in names}
receipt['input_bytes_unchanged'] = before == receipt['inputs_after']
save()
print(json.dumps({k: receipt[k] for k in ['exit_code', 'seconds', 'input_bytes_unchanged']}), flush=True)
print(str(out / 'native.log'), flush=True)
sys.exit(receipt['exit_code'])
