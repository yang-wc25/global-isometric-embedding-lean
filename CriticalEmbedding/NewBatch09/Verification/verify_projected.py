#!/usr/bin/env python3
"""One finite Lake/dependency/strict batch for projected normal strain and the actual initial radius."""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time


NAMES = ['ProjectedHessianPair', 'ProjectedNormalStrain', 'InitialShapeStrain', 'ProjectedChecks']


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument('--tag', default='projected-first')
    parser.add_argument('--base', default='503412ca3a8185d22246ae2d2cffee9ab0a7abe5')
    parser.add_argument('--include-normal', action='store_true')
    parser.add_argument('--toolchain', type=Path,
                        default=Path('/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux'))
    args = parser.parse_args()
    names = (['HessianPair', 'NormalStrainJets', 'ChartNormalStrain', 'Checks']
             if args.include_normal else []) + NAMES
    repo = Path(__file__).resolve().parents[3]
    package = repo / 'CriticalEmbedding/NewBatch09'
    out = repo / '.lake/build/lib/lean'
    logdir = package / 'Logs' / args.tag
    logdir.mkdir(parents=True, exist_ok=True)
    frozen = {name: digest(package / 'Normal' / (name + '.lean')) for name in names}
    lockpath = Path('/workspace/shared/critical-lean-build.lock')
    env = dict(os.environ)
    env['PATH'] = str(args.toolchain / 'bin') + ':' + env.get('PATH', '')
    env['LEAN_NUM_THREADS'] = '1'
    caches = [p / '.lake/build/lib/lean' for p in (repo / '.lake/packages').iterdir() if p.is_dir()]
    env['LEAN_PATH'] = ':'.join(map(str, [out, *caches, args.toolchain / 'lib/lean']))
    report = dict(queued_unix=time.time(), base_main=args.base, build_lock=str(lockpath),
                  source_sha256=frozen, records=[],
                  scope=('NS1–4 and PN1–4 full normal strain' if args.include_normal
                         else 'PN1–4 projected normal strain and actual initial radius'),
                  remaining='Actual Q04 estimate producers remain upstream', runner_sha256=digest(Path(__file__)))

    def save() -> None:
        (logdir / 'receipts.json').write_text(json.dumps(report, indent=2) + '\n')

    def unchanged() -> bool:
        return all(digest(package / 'Normal' / (name + '.lean')) == value for name, value in frozen.items())

    def run(name: str, command: list[str]) -> bool:
        assert unchanged(), 'Frozen source changed before command'
        log = logdir / (name + '.log')
        started = time.time()
        with log.open('w') as stream:
            result = subprocess.run(command, cwd=repo, env=env, stdout=stream, stderr=subprocess.STDOUT)
        record = dict(name=name, command=command, started_unix=started, finished_unix=time.time(),
                      exit_code=result.returncode, source_unchanged=unchanged(),
                      log=str(log.relative_to(repo)), log_sha256=digest(log))
        report['records'].append(record)
        save()
        print(f'{name}: exit {result.returncode}, {record["finished_unix"] - started:.2f}s', flush=True)
        if result.returncode != 0:
            print(log.read_text()[-14000:], flush=True)
        return result.returncode == 0 and record['source_unchanged']

    save()
    print('Queued one finite Projected Normal Lake/strict batch', flush=True)
    passed = True
    with lockpath.open('a') as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        report['lock_acquired_unix'] = time.time()
        save()
        print('Acquired shared lock for Projected Normal batch', flush=True)
        targets = ['CriticalEmbedding.NewBatch09.Normal.ProjectedChecks', 'CriticalEmbedding']
        if args.include_normal:
            targets.insert(0, 'CriticalEmbedding.NewBatch09.Normal.Checks')
        passed = run('lake', [str(args.toolchain / 'bin/lake'), 'build', *targets])
        if passed:
            # Preserve existing local objects; fill only absent namespace entries.
            # Lean searches a top-level namespace at one root, not per file.
            for cache in caches:
                if not cache.is_dir():
                    continue
                for artifact in cache.rglob('*'):
                    if not artifact.is_file():
                        continue
                    destination = out / artifact.relative_to(cache)
                    if destination.exists() or destination.is_symlink():
                        continue
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    destination.symlink_to(artifact.resolve())
            for name in names:
                artifact = out / 'CriticalEmbedding/NewBatch09/Normal' / (name + '.olean')
                for suffix in ('.olean', '.ilean', '.olean.private', '.olean.server'):
                    path = artifact.with_suffix(suffix)
                    if path.is_symlink():
                        path.unlink()
                command = [str(args.toolchain / 'bin/lean'), '-j', '1', '-DwarningAsError=true',
                           '--root=' + str(repo), '-o', str(artifact), '-i', str(artifact.with_suffix('.ilean')),
                           str(package / 'Normal' / (name + '.lean'))]
                if not run('strict-' + name, command):
                    passed = False
                    break
    report['finished_unix'] = time.time()
    report['passed'] = passed
    save()
    print(json.dumps(dict(passed=passed)), flush=True)
    return 0 if passed else 1


if __name__ == '__main__':
    raise SystemExit(main())
