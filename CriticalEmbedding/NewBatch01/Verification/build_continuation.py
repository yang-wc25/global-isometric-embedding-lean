#!/usr/bin/env python3
"""Build one isolated B01 packet and query its canonical Lake artifacts.

The public default target still defines the requested proposition; these gates
do not constitute a proof of the prescribed-metric embedding theorem.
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


def fingerprint(path: Path) -> dict[str, str]:
    data = path.read_bytes()
    return {'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument('--lake', required=True)
    parser.add_argument('--label', required=True)
    parser.add_argument('--namespace', default='CriticalEmbedding.NewBatch01.Continuation',
                        choices=['CriticalEmbedding.NewBatch01.Continuation',
                                 'CriticalEmbedding.NewBatch01.ActualHosts',
                                 'CriticalEmbedding.NewBatch01.HostRefinements',
                                 'CriticalEmbedding.NewBatch01.PencilGeometry',
                                 'CriticalEmbedding.NewBatch01.UnitImmersion',
                                 'CriticalEmbedding.NewBatch01.UnitMeasure',
                                 'CriticalEmbedding.NewBatch01.GramFamily',
                                 'CriticalEmbedding.NewBatch01.FamilySublevel',
                                 'CriticalEmbedding.NewBatch01.ReferenceFamily',
                                 'CriticalEmbedding.NewBatch01.ReferenceSublevel',
                                 'CriticalEmbedding.NewBatch01.RadialImmersion',
                                 'CriticalEmbedding.NewBatch01.GramCoefficients',
                                 'CriticalEmbedding.NewBatch01.RadialMeasure',
                                 'CriticalEmbedding.NewBatch01.NativeGram',
                                 'CriticalEmbedding.NewBatch01.ReferenceImmersion',
                                 'CriticalEmbedding.NewBatch01.NativeSublevel',
                                 'CriticalEmbedding.NewBatch01.RadialSublevel',
                                 'CriticalEmbedding.NewBatch01.RadialFamilySublevel',
                                 'CriticalEmbedding.NewBatch01.NativeRadialSublevel',
                                 'CriticalEmbedding.NewBatch01.MovingPencil',
                                 'CriticalEmbedding.NewBatch01.RadialFamilyImmersion',
                                 'CriticalEmbedding.NewBatch01.MovingSchur',
                                 'CriticalEmbedding.NewBatch01.MovingGram',
                                 'CriticalEmbedding.NewBatch01.NativeRadialImmersion',
                                 'CriticalEmbedding.NewBatch01.SchurScaling',
                                 'CriticalEmbedding.NewBatch01.SchurNormalTransport',
                                 'CriticalEmbedding.NewBatch01.RecenteredSchur',
                                 'CriticalEmbedding.NewBatch01.NativeOrdinaryFamily'])
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    packet = root / 'CriticalEmbedding/NewBatch01'
    logdir = packet / 'Logs' / args.label
    logdir.mkdir(parents=True, exist_ok=True)
    sources: set[Path] = set()

    def visit(name: str) -> None:
        path = root / Path(*name.split('.')).with_suffix('.lean')
        if path in sources or not path.is_file():
            return
        sources.add(path)
        for line in path.read_text().splitlines():
            tokens = line.removeprefix('public ').split()
            if tokens and tokens[0] == 'import':
                for dependency in tokens[1:]:
                    if dependency.startswith('CriticalEmbedding'):
                        visit(dependency)

    for module in [args.namespace + '.All', args.namespace + '.Checks', 'CriticalEmbedding']:
        visit(module)
    sources.update(root / name for name in ['lean-toolchain', 'lakefile.lean', 'lake-manifest.json'])
    paths = sorted(sources)
    snapshot = lambda: {str(path.relative_to(root)): fingerprint(path) for path in paths}
    frozen = snapshot()
    env = os.environ.copy()
    env.pop('LEAN_PATH', None)
    env['PATH'] = str(Path(args.lake).resolve().parent) + os.pathsep + env.get('PATH', '')
    env['LEAN_NUM_THREADS'] = '1'
    receipt = {
        'scope': args.namespace + ' plus the public target definition; not Theorem 1',
        'toolchain': subprocess.check_output([str(Path(args.lake).parent / 'lean'), '--version'],
                                             env=env, text=True).strip(),
        'source_before': frozen, 'entries': [],
    }
    gate_label = {'Continuation': 'continuation', 'ActualHosts': 'actual-hosts',
                  'HostRefinements': 'host-refinements',
                  'PencilGeometry': 'pencil-geometry',
                  'UnitImmersion': 'unit-immersion',
                  'UnitMeasure': 'unit-measure',
                  'GramFamily': 'gram-family',
                  'FamilySublevel': 'family-sublevel',
                  'ReferenceFamily': 'reference-family',
                  'ReferenceSublevel': 'reference-sublevel',
                  'RadialImmersion': 'radial-immersion',
                  'GramCoefficients': 'gram-coefficients',
                  'RadialMeasure': 'radial-measure',
                  'NativeGram': 'native-gram',
                  'ReferenceImmersion': 'reference-immersion',
                  'NativeSublevel': 'native-sublevel',
                  'RadialSublevel': 'radial-sublevel',
                  'RadialFamilySublevel': 'radial-family-sublevel',
                  'NativeRadialSublevel': 'native-radial-sublevel',
                  'MovingPencil': 'moving-pencil',
                  'RadialFamilyImmersion': 'radial-family-immersion',
                  'MovingSchur': 'moving-schur',
                  'MovingGram': 'moving-gram',
                  'NativeRadialImmersion': 'native-radial-immersion',
                  'SchurScaling': 'schur-scaling',
                  'SchurNormalTransport': 'schur-normal-transport',
                  'RecenteredSchur': 'recentered-schur',
                  'NativeOrdinaryFamily': 'native-ordinary-family'}[args.namespace.rsplit('.', 1)[1]]
    jobs = [
        (gate_label,
         [args.lake, 'build', args.namespace + '.All', args.namespace + '.Checks']),
        ('default', [args.lake, 'build']),
        ('canonical-axioms', [args.lake, 'env', 'lean', '-j1', '-DwarningAsError=true',
                              args.namespace.replace('.', '/') + '/Checks.lean']),
    ]
    index = 0
    while index < len(jobs):
        lockpath = Path('/workspace/shared/critical-lean-build.lock')
        queued = dt.datetime.now(dt.timezone.utc).isoformat()
        queue_clock = time.monotonic()
        print(json.dumps({'waiting_for_shared_lock': jobs[index][0]}), flush=True)
        with lockpath.open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            acquired = dt.datetime.now(dt.timezone.utc).isoformat()
            queue_seconds = time.monotonic() - queue_clock
            batch_clock = time.monotonic()
            batch_count = 0
            while index < len(jobs):
                if batch_count and time.monotonic() - batch_clock >= 35:
                    break
                if snapshot() != frozen:
                    raise RuntimeError('Frozen source changed before a build command')
                name, command = jobs[index]
                log = logdir / (name + '.log')
                started = dt.datetime.now(dt.timezone.utc).isoformat()
                tick = time.monotonic()
                print(json.dumps({'running': name, 'command': command}), flush=True)
                with log.open('w') as stream:
                    result = subprocess.run(command, cwd=root, env=env,
                                            stdout=stream, stderr=subprocess.STDOUT)
                after = snapshot()
                entry = {
                    'name': name, 'command': command, 'queued_utc': queued,
                    'lock_acquired_utc': acquired, 'queue_seconds': queue_seconds,
                    'started_utc': started, 'seconds': time.monotonic() - tick,
                    'exit_code': result.returncode, 'batch_index': batch_count,
                    'lock': str(lockpath), 'lock_method': 'fcntl.flock LOCK_EX',
                    'log': str(log.relative_to(root)), 'log_sha256': fingerprint(log)['sha256'],
                }
                receipt['entries'].append(entry)
                receipt['source_after'] = after
                receipt['source_unchanged'] = after == frozen
                (logdir / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
                print(json.dumps(entry), flush=True)
                if result.returncode or after != frozen:
                    print(log.read_text(), flush=True)
                    return result.returncode or 2
                index += 1
                batch_count += 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
