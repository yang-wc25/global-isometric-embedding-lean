#!/usr/bin/env python3
"""Compile an explicit list of B01 source files, preserving exact raw receipts.

This does not certify the project's main theorem. The compiler and dependencies
come from the unchanged pinned Lake environment; generated objects are local.
"""
from __future__ import annotations

import argparse
import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time


def digest(path: Path) -> dict[str, str]:
    data = path.read_bytes()
    return {
        'sha256': hashlib.sha256(data).hexdigest(),
        'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean', required=True)
    parser.add_argument('--label', required=True)
    parser.add_argument('--batch-size', type=int, choices=range(1, 5), default=1,
                        help='At most four sequential Lean calls under one shared lock')
    parser.add_argument('modules', nargs='+')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    packet = root / 'CriticalEmbedding/NewBatch01'
    output = root / '.b01-verified-olean'
    output.mkdir(exist_ok=True)
    logdir = packet / 'Logs' / args.label
    logdir.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((root / 'lake-manifest.json').read_text())
    env = os.environ.copy()
    env['LEAN_NUM_THREADS'] = '1'
    env['PATH'] = str(Path(args.lean).resolve().parent) + os.pathsep + env.get('PATH', '')
    paths = [output, root / '.lake/build/lib/lean']
    for package in manifest['packages']:
        paths.append(root / '.lake/packages' / package['name'] / '.lake/build/lib/lean')
    env['LEAN_PATH'] = os.pathsep.join(str(path) for path in paths)
    receipt = {
        'scope': 'B01 named sources only; not an end-to-end Theorem 1 proof',
        'toolchain': subprocess.check_output([args.lean, '--version'], env=env, text=True).strip(),
        'manifest_sha256': digest(root / 'lake-manifest.json')['sha256'],
        'entries': [],
    }
    for name in args.modules:
        if not name.startswith('CriticalEmbedding.NewBatch01.') or '/' in name:
            raise ValueError('Source must lie in the B01 namespace: ' + name)
    index = 0
    while index < len(args.modules):
        batch = args.modules[index:index + args.batch_size]
        lockpath = Path('/workspace/shared/critical-lean-build.lock')
        queued = dt.datetime.now(dt.timezone.utc).isoformat()
        queue_clock = time.monotonic()
        print(json.dumps({'waiting_for_shared_lock': batch}), flush=True)
        with lockpath.open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            queue_seconds = time.monotonic() - queue_clock
            batch_clock = time.monotonic()
            acquired = dt.datetime.now(dt.timezone.utc).isoformat()
            for offset, name in enumerate(batch):
                # Let an already-running Lean call finish, but start no further
                # call once this short shared-lock interval exceeds 35 seconds.
                if offset and time.monotonic() - batch_clock >= 35:
                    break
                relative = Path(*name.split('.')).with_suffix('.lean')
                source = root / relative
                olean = output / relative.with_suffix('.olean')
                olean.parent.mkdir(parents=True, exist_ok=True)
                command = [args.lean, '-j1', '-DwarningAsError=true', '-o', str(olean), str(relative)]
                log = logdir / (name.rsplit('.', 1)[-1] + '.log')
                before = digest(source)
                started = dt.datetime.now(dt.timezone.utc).isoformat()
                clock = time.monotonic()
                print(json.dumps({'checking_source': name, 'source': before}), flush=True)
                with log.open('w') as stream:
                    result = subprocess.run(command, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT)
                after = digest(source)
                seconds = time.monotonic() - clock
                entry = {
                    'source': str(relative), 'command': command, 'started_utc': started,
                    'queued_utc': queued, 'queue_seconds': queue_seconds,
                    'lock_acquired_utc': acquired, 'batch_index': offset,
                    'batch_max_calls': args.batch_size, 'batch_next_call_budget_seconds': 35,
                    'lock': str(lockpath), 'lock_method': 'fcntl.flock LOCK_EX; same shared lock inode',
                    'seconds': seconds, 'exit_code': result.returncode,
                    'source_before': before, 'source_after': after,
                    'log': str(log.relative_to(root)), 'log_sha256': digest(log)['sha256'],
                }
                receipt['entries'].append(entry)
                (logdir / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
                print(json.dumps({'source': str(relative), 'exit_code': result.returncode,
                                  'seconds': seconds, 'source_unchanged': before == after}), flush=True)
                if result.returncode != 0 or before != after:
                    print(log.read_text(), flush=True)
                    return result.returncode or 2
                index += 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
