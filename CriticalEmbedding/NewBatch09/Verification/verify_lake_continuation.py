#!/usr/bin/env python3
"""Finite explicit Lake verification of the second B09 package; no scheduling."""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument('--tag', default='continuation-lake-first')
    parser.add_argument('--base', default='a249026dce380858371e56fe2700fc467569c6f2')
    parser.add_argument('--toolchain', type=Path,
                        default=Path('/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin'))
    parser.add_argument('--lock', type=Path, default=Path('/workspace/shared/critical-lean-build.lock'))
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[3]
    package = repo / 'CriticalEmbedding/NewBatch09'
    logdir = package / 'Logs' / args.tag
    logdir.mkdir(parents=True, exist_ok=True)
    sources = {str(p.relative_to(repo)): digest(p) for p in sorted(package.glob('*.lean'))}
    env = dict(os.environ)
    env['PATH'] = str(args.toolchain) + ':' + env.get('PATH', '')
    env['LEAN_NUM_THREADS'] = '1'
    report = dict(queued_unix=time.time(), base_main=args.base, build_lock=str(args.lock),
                  source_sha256=sources, records=[],
                  scope='Actual explicit B09 package and unchanged default target; not Theorem 1')

    def save() -> None:
        (logdir / 'receipts.json').write_text(json.dumps(report, indent=2) + '\n')

    save()
    print('Queued one finite explicit/default Lake batch', flush=True)
    tasks = [
        ('explicit', [str(args.toolchain / 'lake'), 'build',
                      'CriticalEmbedding.NewBatch09.IndependentChecks',
                      'CriticalEmbedding.NewBatch09.ContinuationChecks',
                      'CriticalEmbedding.NewBatch09.AtlasLimitChecks', 'CriticalEmbedding']),
        ('default', [str(args.toolchain / 'lake'), 'build']),
    ]
    with args.lock.open('a') as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        report['lock_acquired_unix'] = time.time()
        save()
        print('Acquired shared lock for finite Lake batch', flush=True)
        for name, command in tasks:
            assert all(digest(repo / p) == value for p, value in sources.items()), 'Frozen source changed'
            log = logdir / (name + '.log')
            started = time.time()
            with log.open('w') as stream:
                result = subprocess.run(command, cwd=repo, env=env, stdout=stream, stderr=subprocess.STDOUT)
            unchanged = all(digest(repo / p) == value for p, value in sources.items())
            record = dict(name=name, command=command, cwd=str(repo), started_unix=started,
                          finished_unix=time.time(), exit_code=result.returncode,
                          source_unchanged=unchanged, environment={'LEAN_NUM_THREADS': '1'},
                          log=str(log.relative_to(repo)), log_sha256=digest(log))
            report['records'].append(record)
            save()
            print(f'{name}: exit {result.returncode}, {record["finished_unix"] - started:.2f}s', flush=True)
            print(log.read_text()[-4000:], flush=True)
            if result.returncode != 0 or not unchanged:
                break
    report['finished_unix'] = time.time()
    report['passed'] = len(report['records']) == len(tasks) and all(
        r['exit_code'] == 0 and r['source_unchanged'] for r in report['records'])
    save()
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
