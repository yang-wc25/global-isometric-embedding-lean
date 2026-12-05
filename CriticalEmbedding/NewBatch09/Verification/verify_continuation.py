#!/usr/bin/env python3
"""One finite, serial, shared-lock verification batch for the B09 continuation.

Every source gets a fresh Lean process and its own complete log. A failed node
blocks only its descendants. No polling, scheduling, or automatic restart is
installed. Source hashes are checked before and after each real invocation.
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


PREREQUISITES = {
    'TargetRestrictedGram': 'f9173fcd149f2bf3650d85f00da7ba0a5b06608674c79d2d1cfa9e734a81ad97',
    'OriginalMetricGramTail': 'c99f44f3fb64c8218f13f93146a6f9b018b36835e4ec2ce07c43f30b13256af3',
    'CompactObservationAtlas': '7c43adaae043dae0ec5b7fbdfa3c1dcb1ddfdb7e2531957981173c2841935c3e',
    'FiniteAtlasJetLimit': 'acc1bc6808f9fadc11a3584ccd5610d272450b087ced8776a007fe5c032783f1',
}
NODES = [
    ('TensorGramTails', [], 'b8f96e08189015deddc266af8ccc1a5cc67ef409f8db6296e142aa0e720a5799'),
    ('PhysicalTensorJetTails', ['TensorGramTails'],
     'e6d214527d62576b41287350d98628a96e796a22971be37ce63c95f001b0b33e'),
    ('OriginalMetricJetTails', ['PhysicalTensorJetTails'],
     '93918fde472a536b4f50e15a1773bdf332ea0d2c3f5703f6528d19a5f901734d'),
    ('CompactMetricJetLimit', ['OriginalMetricJetTails'],
     'dff75a2c1d125460c70ea18d7b14cd3772f396c3b114ad09f997392161be834d'),
    ('ContinuationChecks', ['TensorGramTails', 'PhysicalTensorJetTails', 'OriginalMetricJetTails'],
     'd77fc316afb9fb1bded691f575c26420f3c7f93c5e9f7d921bf2a20914cbc05c'),
    ('AtlasLimitChecks', ['CompactMetricJetLimit'],
     'fd79fee6dba9f349dd1b3fbc82dc5fb04420fd9da517b36bacd98070a515820c'),
]


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument('--tag', default='continuation-dag-first')
    parser.add_argument('--lean', default='/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin/lean')
    parser.add_argument('--lock', type=Path, default=Path('/workspace/shared/critical-lean-build.lock'))
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[3]
    package = repo / 'CriticalEmbedding/NewBatch09'
    output = repo / '.lake/build/lib/lean/CriticalEmbedding/NewBatch09'
    logdir = package / 'Logs' / args.tag
    logdir.mkdir(parents=True, exist_ok=True)
    for name, expected in PREREQUISITES.items():
        assert digest(package / (name + '.lean')) == expected, 'Prerequisite source changed: ' + name
        assert (output / (name + '.olean')).is_file(), 'Missing verified prerequisite: ' + name
    for name, _, expected in NODES:
        assert digest(package / (name + '.lean')) == expected, 'Source changed before queue: ' + name
    env = dict(os.environ)
    env['LEAN_PATH'] = str(repo / '.lake/build/lib/lean') + ':' + env.get('LEAN_PATH', '')
    queued = time.time()
    results: dict[str, bool] = {}
    report = dict(queued_unix=queued, build_lock=str(args.lock),
                  prerequisite_source_sha256=PREREQUISITES, records=[])

    def save() -> None:
        (logdir / 'receipts.json').write_text(json.dumps(report, indent=2) + '\n')

    save()
    print('Queued one finite B09 continuation DAG; no nested lock', flush=True)
    with args.lock.open('a') as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        report['lock_acquired_unix'] = time.time()
        print('Acquired shared lock for the finite continuation DAG', flush=True)
        for name, dependencies, expected in NODES:
            source = package / (name + '.lean')
            unavailable = [dep for dep in dependencies if not results.get(dep, False)]
            if unavailable:
                report['records'].append(dict(module=name, status='skipped',
                                              failed_dependencies=unavailable,
                                              source_sha256=expected))
                results[name] = False
                save()
                print(name + ': skipped after failed dependency', flush=True)
                continue
            if digest(source) != expected:
                report['records'].append(dict(module=name, status='source_changed',
                                              expected_sha256=expected, observed_sha256=digest(source)))
                results[name] = False
                save()
                print(name + ': source changed; no command run', flush=True)
                continue
            artifact = output / (name + '.olean')
            for suffix in ('.olean', '.ilean', '.olean.private', '.olean.server'):
                path = artifact.with_suffix(suffix)
                if path.is_symlink():
                    path.unlink()
            command = [args.lean, '-j', '1', '-DwarningAsError=true', '--root=' + str(repo),
                       '-o', str(artifact), '-i', str(artifact.with_suffix('.ilean')), str(source)]
            log = logdir / (name + '.log')
            started = time.time()
            with log.open('w') as stream:
                result = subprocess.run(command, cwd=repo, env=env, stdout=stream,
                                        stderr=subprocess.STDOUT)
            unchanged = digest(source) == expected
            record = dict(module=name, status='executed', command=command,
                          source_sha256=expected, source_unchanged=unchanged,
                          started_unix=started, finished_unix=time.time(), exit_code=result.returncode,
                          log=str(log.relative_to(repo)), log_sha256=digest(log))
            report['records'].append(record)
            results[name] = result.returncode == 0 and unchanged
            save()
            print(f'{name}: exit {result.returncode}, {record["finished_unix"] - started:.2f}s', flush=True)
            if not results[name]:
                print(log.read_text()[-14000:], flush=True)
    report['finished_unix'] = time.time()
    report['passed'] = all(results.values())
    save()
    print(json.dumps(dict(passed=report['passed'], results=results)), flush=True)
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
