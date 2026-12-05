#!/usr/bin/env python3
"""Verify two finite scopes sequentially under one shared compiler lock.

Each scope keeps its own original source, command and raw-log receipts.
The second scope runs only after the first scope completely succeeds.
"""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument('--base', required=True)
    parser.add_argument('--inimage-tag', default='inimage-third')
    parser.add_argument('--coefficient-tag', default='coefficient-first')
    parser.add_argument('--toolchain', type=Path,
                        default=Path('/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux'))
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[3]
    package = repo / 'CriticalEmbedding/NewBatch09'
    output = repo / '.lake/build/lib/lean'
    lockpath = Path('/workspace/shared/critical-lean-build.lock')
    groups = [
        (args.inimage_tag,
         ['BilinearEntries', 'ShapeRowSynthesis', 'InImageCoefficients',
          'InImageNormalStrain', 'InImageChecks'], 'InImageChecks',
         'IL1–5 actual image reconstruction and the same generated normal field'),
        (args.coefficient_tag,
         ['ShapeRowJetBudgets', 'HalfCoefficientJets',
          'InImageCoefficientBudgets', 'CoefficientBudgetChecks'], 'CoefficientBudgetChecks',
         'CB1–4 actual row-input tables and generated half-coefficient budgets'),
    ]
    frozen = {str(p.relative_to(repo)): sha(p) for p in sorted(package.rglob('*.lean'))}
    env = dict(os.environ)
    env['PATH'] = str(args.toolchain / 'bin') + ':' + env.get('PATH', '')
    env['LEAN_NUM_THREADS'] = '1'
    caches = [p / '.lake/build/lib/lean' for p in (repo / '.lake/packages').iterdir() if p.is_dir()]
    env['LEAN_PATH'] = ':'.join(map(str, [output, *caches, args.toolchain / 'lib/lean']))
    reports = []
    for tag, names, check, scope in groups:
        directory = package / 'Logs' / tag
        directory.mkdir(parents=True, exist_ok=True)
        receipt = directory / 'receipts.json'
        if receipt.exists():
            raise SystemExit(f'Refusing to overwrite an existing run: {receipt}')
        report = dict(queued_unix=time.time(), base_main=args.base, build_lock=str(lockpath),
                      scope=scope, source_sha256={n: sha(package / 'Normal' / (n + '.lean')) for n in names},
                      frozen_package_lean_sha256=frozen, runner_sha256=sha(Path(__file__)),
                      records=[], state='queued',
                      remaining='Actual geometric image/reserve producers and Q04 remain upstream')
        reports.append((directory, report))

    def save(directory: Path, report: dict) -> None:
        (directory / 'receipts.json').write_text(json.dumps(report, indent=2) + '\n')

    def unchanged() -> bool:
        return all(sha(repo / name) == digest for name, digest in frozen.items())

    def run(directory: Path, report: dict, name: str, command: list[str]) -> bool:
        assert unchanged(), 'A frozen package input changed before a command'
        path = directory / (name + '.log')
        started = time.time()
        with path.open('w') as stream:
            result = subprocess.run(command, cwd=repo, env=env, stdout=stream, stderr=subprocess.STDOUT)
        record = dict(name=name, command=command, started_unix=started, finished_unix=time.time(),
                      exit_code=result.returncode, source_unchanged=unchanged(),
                      log=str(path.relative_to(repo)), log_sha256=sha(path))
        report['records'].append(record)
        save(directory, report)
        print(f'{directory.name}/{name}: exit {result.returncode}, '
              f'{record["finished_unix"] - started:.2f}s', flush=True)
        if result.returncode != 0:
            print(path.read_text()[-7000:], flush=True)
        return result.returncode == 0 and record['source_unchanged']

    def merge_missing_artifacts() -> None:
        # Lean selects a single root for a top-level namespace. Fill only
        # absent entries; existing local output and shared caches stay intact.
        for cache in caches:
            if not cache.is_dir():
                continue
            for artifact in cache.rglob('*'):
                if not artifact.is_file():
                    continue
                target = output / artifact.relative_to(cache)
                if target.exists() or target.is_symlink():
                    continue
                target.parent.mkdir(parents=True, exist_ok=True)
                target.symlink_to(artifact.resolve())

    for directory, report in reports:
        save(directory, report)
    print('Queued one finite sequential IL/CB batch with separate receipts', flush=True)
    succeeded = True
    with lockpath.open('a') as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        acquired = time.time()
        print('Acquired shared lock for the finite IL/CB batch', flush=True)
        for (_, names, check, _), (directory, report) in zip(groups, reports):
            report['lock_acquired_unix'] = acquired
            if not succeeded:
                report.update(state='skipped', passed=False, finished_unix=time.time(),
                              reason='The preceding scope did not complete successfully; no command ran here.')
                save(directory, report)
                continue
            report['state'] = 'running'
            save(directory, report)
            succeeded = run(directory, report, 'lake', [str(args.toolchain / 'bin/lake'), 'build',
                'CriticalEmbedding.NewBatch09.Normal.' + check, 'CriticalEmbedding'])
            if succeeded:
                merge_missing_artifacts()
                for name in names:
                    target = output / 'CriticalEmbedding/NewBatch09/Normal' / (name + '.olean')
                    target.parent.mkdir(parents=True, exist_ok=True)
                    for suffix in ('.olean', '.ilean', '.olean.private', '.olean.server'):
                        artifact = target.with_suffix(suffix)
                        if artifact.is_symlink():
                            artifact.unlink()
                    command = [str(args.toolchain / 'bin/lean'), '-j', '1', '-DwarningAsError=true',
                               '--root=' + str(repo), '-o', str(target), '-i', str(target.with_suffix('.ilean')),
                               str(package / 'Normal' / (name + '.lean'))]
                    if not run(directory, report, 'strict-' + name, command):
                        succeeded = False
                        break
            report.update(state='complete', passed=succeeded, finished_unix=time.time())
            save(directory, report)
            print(json.dumps(dict(scope=directory.name, passed=succeeded)), flush=True)
    print(json.dumps(dict(all_scopes_passed=succeeded)), flush=True)
    return 0 if succeeded else 1


if __name__ == '__main__':
    raise SystemExit(main())
