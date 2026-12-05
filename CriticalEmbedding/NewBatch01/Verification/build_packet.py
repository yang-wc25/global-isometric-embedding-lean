#!/usr/bin/env python3
"""Run actual Lake gates and preserve raw receipts for the isolated B01 packet.

The public target is a proposition definition, not a proved Theorem 1.
The independent strict source and axiom audit is separate.
"""
from __future__ import annotations
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

def digest(path: Path) -> dict[str, str]:
    data = path.read_bytes()
    return {'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument('--lake', required=True)
    parser.add_argument('--label', required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    packet = root / 'CriticalEmbedding/NewBatch01'
    logdir = packet / 'Logs' / args.label
    logdir.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env['PATH'] = str(Path(args.lake).resolve().parent) + os.pathsep + env.get('PATH', '')
    env['LEAN_NUM_THREADS'] = '1'
    included = [root / 'CriticalEmbedding.lean', root / 'CriticalEmbedding/Foundations/Target.lean',
                root / 'lean-toolchain', root / 'lakefile.lean', root / 'lake-manifest.json',
                packet / 'All.lean', packet / 'Checks.lean']
    for line in (packet / 'All.lean').read_text().splitlines():
        if line.startswith('public import CriticalEmbedding.NewBatch01.'):
            included.append(root / Path(*line.split()[-1].split('.')).with_suffix('.lean'))
    snapshot = {str(p.relative_to(root)): digest(p) for p in included}
    receipt = {'scope': 'Isolated B01 packet and public target definition; NOT a Theorem 1 proof',
               'toolchain': subprocess.check_output([str(Path(args.lake).parent / 'lean'), '--version'],
                                                     env=env, text=True).strip(),
               'source_before': snapshot, 'entries': []}
    lock = ['flock', '-x', '/workspace/shared/critical-lean-build.lock']
    jobs = [
        ('packet', [args.lake, 'build', 'CriticalEmbedding.NewBatch01.All',
                    'CriticalEmbedding.NewBatch01.Checks']),
        ('default', [args.lake, 'build']),
        ('public-entry', [args.lake, 'env', 'lean', '-j1', '-DwarningAsError=true',
                          'CriticalEmbedding.lean']),
        ('target-definition', [args.lake, 'env', 'lean', '-j1', '-DwarningAsError=true',
                               'CriticalEmbedding/Foundations/Target.lean']),
    ]
    for name, command in jobs:
        command = lock + command
        started = dt.datetime.now(dt.timezone.utc).isoformat()
        tick = time.monotonic()
        log = logdir / (name + '.log')
        with log.open('w') as stream:
            result = subprocess.run(command, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT)
        entry = {'name': name, 'command': command, 'started_utc': started,
                 'seconds': time.monotonic() - tick, 'exit_code': result.returncode,
                 'log': str(log.relative_to(root)), 'log_sha256': digest(log)['sha256']}
        receipt['entries'].append(entry)
        receipt['source_after'] = {str(p.relative_to(root)): digest(p) for p in included}
        receipt['source_unchanged'] = snapshot == receipt['source_after']
        (logdir / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
        print(json.dumps(entry), flush=True)
        if result.returncode or not receipt['source_unchanged']:
            print(log.read_text(), flush=True)
            return result.returncode or 2
    return 0

if __name__ == '__main__':
    sys.exit(main())
