#!/usr/bin/env python3
"""Freshly compile the one-declaration AH26 source and run exact kernel queries."""
from pathlib import Path
import datetime as dt
import fcntl
import hashlib
import json
import os
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[4]
lake = '/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin/lake'
label = sys.argv[1]
scope = root / 'CriticalEmbedding/NewBatch01/ReferenceImmersion'
out = scope / 'Logs' / label
out.mkdir(parents=True, exist_ok=True)
sources = set()

def visit(name):
    path = root / Path(*name.split('.')).with_suffix('.lean')
    if path in sources or not path.is_file():
        return
    sources.add(path)
    for line in path.read_text().splitlines():
        tokens = line.removeprefix('public ').split()
        if tokens and tokens[0] == 'import':
            for module in tokens[1:]:
                if module.startswith('CriticalEmbedding'):
                    visit(module)

def hashes(path):
    data = path.read_bytes()
    return {'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

visit('CriticalEmbedding.NewBatch01.ReferenceImmersion.ChecksChart')
sources.update(root / p for p in ['lean-toolchain', 'lakefile.lean', 'lake-manifest.json'])
snapshot = lambda: {str(p.relative_to(root)): hashes(p) for p in sorted(sources)}
before = snapshot()
env = os.environ.copy()
env.pop('LEAN_PATH', None)
env['PATH'] = str(Path(lake).parent) + os.pathsep + env.get('PATH', '')
env['LEAN_NUM_THREADS'] = '1'
receipt = {'scope': 'AH26 only; not the embedding theorem', 'source_before': before,
           'toolchain': subprocess.check_output([str(Path(lake).parent / 'lean'), '--version'],
                                                env=env, text=True).strip(), 'entries': []}
relative = Path('CriticalEmbedding/NewBatch01/ReferenceImmersion/Chart.lean')
olean = root / '.lake/build/lib/lean' / relative.with_suffix('.olean')
olean.parent.mkdir(parents=True, exist_ok=True)
(out / 'Source.lean').write_bytes((root / relative).read_bytes())
(out / 'Checks.lean').write_bytes((scope / 'ChecksChart.lean').read_bytes())
jobs = [('Chart', [lake, 'env', 'lean', '-j1', '-DwarningAsError=true',
                     '-o', str(olean), str(relative)]),
        ('ChecksChart', [lake, 'env', 'lean', '-j1', '-DwarningAsError=true',
                            'CriticalEmbedding/NewBatch01/ReferenceImmersion/ChecksChart.lean'])]
index = 0
while index < len(jobs):
    queued = dt.datetime.now(dt.timezone.utc).isoformat()
    wait_clock = time.monotonic()
    print(json.dumps({'waiting_for_shared_lock': jobs[index][0]}), flush=True)
    with Path('/workspace/shared/critical-lean-build.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        acquired = dt.datetime.now(dt.timezone.utc).isoformat()
        wait_seconds = time.monotonic() - wait_clock
        batch = time.monotonic()
        calls = 0
        while index < len(jobs):
            if calls and time.monotonic() - batch >= 35:
                break
            if snapshot() != before:
                raise RuntimeError('Frozen input changed before strict command')
            name, command = jobs[index]
            logfile = out / (name + '.log')
            tick = time.monotonic()
            print(json.dumps({'running': name}), flush=True)
            with logfile.open('w') as stream:
                result = subprocess.run(command, cwd=root, env=env,
                                        stdout=stream, stderr=subprocess.STDOUT)
            receipt['entries'].append({'name': name, 'command': command,
                'queued_utc': queued, 'lock_acquired_utc': acquired,
                'queue_seconds': wait_seconds, 'seconds': time.monotonic() - tick,
                'exit_code': result.returncode, 'log': str(logfile.relative_to(root)),
                'log_sha256': hashes(logfile)['sha256']})
            receipt['source_after'] = snapshot()
            receipt['source_unchanged'] = receipt['source_after'] == before
            if olean.is_file():
                receipt['output_olean'] = {'path': str(olean), **hashes(olean)}
            (out / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
            print(json.dumps(receipt['entries'][-1]), flush=True)
            if result.returncode or not receipt['source_unchanged']:
                print(logfile.read_text(), flush=True)
                sys.exit(result.returncode or 2)
            index += 1
            calls += 1
