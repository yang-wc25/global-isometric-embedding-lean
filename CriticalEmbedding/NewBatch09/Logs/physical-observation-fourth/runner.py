#!/usr/bin/env python3
"""One finite consumer repair batch; reuse the exact previous strict producers after hash validation."""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


NAMES = ['PhysicalOverlapBudget', 'SupportedObservationBudget', 'PhysicalObservationChecks']


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument('--tag', default='physical-observation-fourth')
    parser.add_argument('--base', default='840273db0a38a5a8555462d01ed97ef893b70495')
    parser.add_argument('--toolchain', type=Path,
                        default=Path('/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux'))
    args = parser.parse_args()
    names = NAMES
    repo = Path(__file__).resolve().parents[3]
    package = repo / 'CriticalEmbedding/NewBatch09'
    out = repo / '.lake/build/lib/lean'
    logdir = package / 'Logs' / args.tag
    logdir.mkdir(parents=True, exist_ok=True)
    frozen = {name: digest(package / 'Normal' / (name + '.lean')) for name in names}
    project_frozen: dict[str, str] = {}
    todo = ['CriticalEmbedding.NewBatch09.Normal.PhysicalObservationChecks', 'CriticalEmbedding']
    while todo:
        module = todo.pop()
        path = module.replace('.', '/') + '.lean'
        if path in project_frozen:
            continue
        source = repo / path
        assert source.is_file(), 'Missing actual project import: ' + path
        project_frozen[path] = digest(source)
        for line in source.read_text().splitlines():
            match = re.match(r'^\s*(?:public\s+)?import\s+(.*)', line)
            if match:
                todo.extend(name for name in match.group(1).split('--')[0].split()
                            if name.startswith('CriticalEmbedding'))
    control_frozen = {name: digest(repo / name) for name in
                      ['lakefile.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain']
                      if (repo / name).is_file()}
    lockpath = Path('/workspace/shared/critical-lean-build.lock')
    env = dict(os.environ)
    env['PATH'] = str(args.toolchain / 'bin') + ':' + env.get('PATH', '')
    env['LEAN_NUM_THREADS'] = '1'
    caches = [p / '.lake/build/lib/lean' for p in (repo / '.lake/packages').iterdir() if p.is_dir()]
    env['LEAN_PATH'] = ':'.join(map(str, [out, *caches, args.toolchain / 'lib/lean']))
    report = dict(queued_unix=time.time(), base_main=args.base, build_lock=str(lockpath),
                  source_sha256=frozen, project_source_sha256=project_frozen,
                  control_sha256=control_frozen, records=[],
                  scope='TO1–3 full tensor prices in fixed physical observing charts',
                  remaining='Actual Q04 estimate producers remain upstream', runner_sha256=digest(Path(__file__)))

    # Only the independent consumer changed after the two successful strict producers.
    prior_path = package / 'Logs/physical-observation-second/receipts.json'
    prior = json.loads(prior_path.read_text())
    consumer_path = 'CriticalEmbedding/NewBatch09/Normal/PhysicalObservationChecks.lean'
    original_consumer = (package / 'Logs/physical-observation-second/sources/PhysicalObservationChecks.lean.txt').read_bytes()
    current_consumer = (repo / consumer_path).read_bytes()
    assert original_consumer.count(b'using 1 <;> norm_num') == 1
    assert current_consumer == original_consumer.replace(b'using 1 <;> norm_num', b'using 1; norm_num')
    assert {k:v for k,v in prior['project_source_sha256'].items() if k != consumer_path} == {k:v for k,v in project_frozen.items() if k != consumer_path}
    assert prior['control_sha256'] == control_frozen
    reused = []
    for producer in ['PhysicalOverlapBudget', 'SupportedObservationBudget']:
        record = next(x for x in prior['records'] if x['name'] == 'strict-' + producer)
        assert record['exit_code'] == 0 and record['source_unchanged']
        assert digest(repo / record['log']) == record['log_sha256']
        assert prior['source_sha256'][producer] == frozen[producer]
        reused.append(record)
    report['reused_strict_producer_records'] = reused
    report['reused_receipt'] = str(prior_path.relative_to(repo))
    report['reused_receipt_sha256'] = digest(prior_path)
    report['consumer_repair'] = 'One diagnosed lint repair only: using 1 <;> norm_num becomes using 1; norm_num; every other source and control stays byte-identical.'

    def save() -> None:
        (logdir / 'receipts.json').write_text(json.dumps(report, indent=2) + '\n')

    def unchanged() -> bool:
        return (all(digest(package / 'Normal' / (name + '.lean')) == value
                    for name, value in frozen.items()) and
                all(digest(repo / path) == value for path, value in project_frozen.items()) and
                all(digest(repo / path) == value for path, value in control_frozen.items()))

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
    print('Queued one finite Physical Observation Lake/strict batch', flush=True)
    passed = True
    with lockpath.open('a') as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        report['lock_acquired_unix'] = time.time()
        save()
        print('Acquired shared lock for Physical Observation batch', flush=True)
        targets = ['CriticalEmbedding.NewBatch09.Normal.PhysicalObservationChecks', 'CriticalEmbedding']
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
            for name in ['PhysicalObservationChecks']:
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
