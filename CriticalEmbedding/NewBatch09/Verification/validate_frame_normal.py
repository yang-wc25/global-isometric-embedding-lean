#!/usr/bin/env python3
"""Recheck archived finite-frame compiler evidence and write both audit reports."""
from __future__ import annotations

import json
import re
from pathlib import Path

from validate_normal_consumers import (
    DECLARATION, FORBIDDEN, RESULT, STANDARD, axiom_set, qualify, sha, uncomment,
)


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / 'CriticalEmbedding/NewBatch09'
MODULES = ('FrameShapeRows', 'StrengthenedFrameShape', 'FrameNormalStrain',
           'WeightedFrameStrain', 'FrameChecks')
REUSED = {'CriticalEmbedding.Installation.DonorJets.dividedRowError',
          'CriticalEmbedding.NewBatch08.weighted_finset_sum_jet_le'}


def verify(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def read_json(path: Path) -> dict:
    return json.loads(path.read_text())


def write_json(path: Path, content: dict) -> None:
    path.write_text(json.dumps(content, indent=2) + '\n')


def verify_first_run() -> dict:
    directory = PACKAGE / 'Logs/frame-first'
    receipt = read_json(directory / 'receipts.json')
    snapshots = read_json(directory / 'source-snapshots.json')
    verify(not receipt['passed'] and len(receipt['records']) == 1, 'first-run status')
    run = receipt['records'][0]
    raw = directory / 'lake.log'
    verify(run['name'] == 'lake' and run['exit_code'] == 1 and run['source_unchanged']
           and ROOT / run['log'] == raw and sha(raw) == run['log_sha256'], 'first-run raw log')
    verify('FrameChecks.lean:20:2: failed to synthesize' in raw.read_text()
           and 'sorryAx' in raw.read_text(), 'first-run diagnostic')
    verify(set(snapshots['sources']) == set(receipt['source_sha256']) == set(MODULES), 'archived inventory')
    for module, snapshot in snapshots['sources'].items():
        verify(sha(ROOT / snapshot['snapshot']) == snapshot['sha256'] == receipt['source_sha256'][module],
               'archived ' + module)
    verify(sha(directory / 'runner.py') == snapshots['runner_sha256'] == receipt['runner_sha256'],
           'archived runner')
    return {'receipt_sha256': sha(directory / 'receipts.json'), 'raw_lake_sha256': sha(raw),
            'exit_code': run['exit_code'], 'snapshot_manifest_sha256': sha(directory / 'source-snapshots.json'),
            'recovery_output_excluded': True}


def main() -> None:
    directory = PACKAGE / 'Logs/frame-second'
    receipt = read_json(directory / 'receipts.json')
    verify(receipt.get('passed') and set(receipt['source_sha256']) == set(MODULES), 'final source inventory')
    runner = PACKAGE / 'Verification/verify_frame_normal.py'
    verify(sha(runner) == receipt['runner_sha256'], 'runner checksum')
    names = ['lake', *('strict-' + name for name in MODULES)]
    verify([r['name'] for r in receipt['records']] == names, 'final process inventory')
    processes = {}
    for run in receipt['records']:
        name = run['name']
        path = directory / (name + '.log')
        verify(ROOT / run['log'] == path and sha(path) == run['log_sha256'] and run['exit_code'] == 0
               and run['source_unchanged'], 'process or checksum for ' + name)
        verify(not re.search(r'\bsorryAx\b|^error:', path.read_text(), re.M), 'recovered diagnostic for ' + name)
        if name.startswith('strict-'):
            source = PACKAGE / 'Normal' / (name.removeprefix('strict-') + '.lean')
            verify('-DwarningAsError=true' in run['command'] and Path(run['command'][-1]) == source,
                   'fresh strict input for ' + name)
        processes[name] = {'sha256': sha(path), 'seconds': round(run['finished_unix'] - run['started_unix'], 2),
                           'exit_code': run['exit_code'], 'source_unchanged': run['source_unchanged']}

    lake = (directory / 'lake.log').read_text()
    jobs = re.findall(r'^Build completed successfully \((\d+) jobs\)\.', lake, re.M)
    verify(len(jobs) == 1, 'Lake completion')
    readings = re.findall(r'^info: CriticalEmbedding/NewBatch09/Normal/FrameChecks\.lean:(\d+):0: '
                          + RESULT, lake, re.M)
    by_line = {int(line): (name, axiom_set(group)) for line, name, group in readings}
    verify(len(by_line) == len(readings), 'duplicate Lake source location')

    sources, checked, public = {}, [], []
    for module in MODULES:
        source = PACKAGE / 'Normal' / (module + '.lean')
        code = uncomment(source.read_text())
        declared = [qualify(name) for name in DECLARATION.findall(code)]
        forbidden = FORBIDDEN.findall(code)
        verify(sha(source) == receipt['source_sha256'][module] and not forbidden, 'source ' + module)
        public.extend(declared)
        sources[module] = {'sha256': sha(source), 'public': declared, 'forbidden': forbidden}
        expected = [(lineno, qualify(match[1])) for lineno, line in enumerate(code.splitlines(), 1)
                    if (match := re.fullmatch(r'\s*#print axioms\s+([\w.]+)\s*', line))]
        log = (directory / ('strict-' + module + '.log')).read_text()
        results = [(name, axiom_set(group)) for name, group in re.findall('^' + RESULT, log, re.M)]
        verify([name for name, _ in results] == [name for _, name in expected], 'strict outputs ' + module)
        for (lineno, name), result in zip(expected, results):
            verify(module == 'FrameChecks' and by_line.get(lineno) == result and result[1] <= STANDARD,
                   'Lake source location or unsupported axiom for ' + name)
            checked.append({'line': lineno, 'name': name, 'axioms': sorted(result[1])})
    queried = {item['name'] for item in checked}
    verify(len(public) == len(set(public)) == 11 and len(queried) == len(checked) == len(by_line) == 13
           and set(public) <= queried and queried - set(public) == REUSED, 'public and query coverage')
    audit = {'scope': 'FR1–4', 'base_main': receipt['base_main'], 'receipt_sha256': sha(directory / 'receipts.json'),
             'runner_sha256': sha(runner), 'sources': receipt['source_sha256'], 'processes': processes,
             'lake_jobs': int(jobs[0]), 'public_producers': len(public) - 1, 'regressions': 1,
             'query_count': len(checked), 'external_queries': sorted(REUSED),
             'every_query_reports_all_three': all(set(q['axioms']) == STANDARD for q in checked),
             'first_failure': verify_first_run(), 'passed': True}
    scan = {'scope': audit['scope'], 'receipt_sha256': audit['receipt_sha256'], 'sources': sources,
            'processes': processes, 'strict_and_lake_queries': checked, 'public_declaration_count': len(public),
            'query_count': len(checked), 'external_queries': sorted(REUSED), 'passed': True}
    write_json(PACKAGE / 'Logs/frame-source-scan.json', scan)
    write_json(PACKAGE / 'Logs/frame-audit.json', audit)
    print(json.dumps({key: audit[key] for key in ('lake_jobs', 'public_producers', 'regressions', 'query_count',
                                                  'every_query_reports_all_three', 'passed')}))


if __name__ == '__main__':
    main()
