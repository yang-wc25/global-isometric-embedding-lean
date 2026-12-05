#!/usr/bin/env python3
"""Validate the archived coefficient-budget runs and all sixteen kernel queries."""
from __future__ import annotations

import json
import re
from pathlib import Path

from validate_frame_normal import read_json, verify, write_json
from validate_normal_consumers import DECLARATION, FORBIDDEN, RESULT, STANDARD, axiom_set, qualify, sha, uncomment


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / 'CriticalEmbedding/NewBatch09'
MODULES = ('ShapeRowJetBudgets', 'HalfCoefficientJets', 'InImageCoefficientBudgets', 'CoefficientBudgetChecks')
CONSUMER = 'CriticalEmbedding/NewBatch09/Normal/CoefficientBudgetChecks.lean'
REUSED = {'CriticalEmbedding.Installation.WeightedJetBound', 'CriticalEmbedding.Installation.FirstJetClass.firstJets',
          'GlobalEmbedding.Continuation.actual_freeGramRightInverse_slow_jets',
          'GlobalEmbedding.Continuation.actual_adjoint_slow_jets', 'GlobalEmbedding.Paper.freeGramRightInverse_adjoint',
          'GlobalEmbedding.Paper.scaled_clm_apply'}


def check_run(tag: str, expected: list[tuple[str, int]]) -> tuple[dict, dict]:
    directory = PACKAGE / 'Logs' / tag
    receipt = read_json(directory / 'receipts.json')
    snapshots = read_json(directory / 'source-snapshots.json')
    archived = snapshots['sources']
    if isinstance(archived, list):
        verify(len(archived) == len(MODULES), tag + ' source count')
        archived = {Path(entry['source']).stem: entry for entry in archived}
    verify(set(archived) == set(receipt['source_sha256']) == set(MODULES), tag + ' modules')
    for name, snapshot in archived.items():
        verify(sha(ROOT / snapshot['snapshot']) == snapshot['sha256'] == receipt['source_sha256'][name],
               tag + ' snapshot ' + name)
    runner_hash = snapshots['runner']['sha256'] if 'runner' in snapshots else snapshots['runner_sha256']
    verify(sha(directory / 'runner.py') == runner_hash == receipt['runner_sha256'], tag + ' runner')
    verify(receipt['passed'] == all(code == 0 for _, code in expected), tag + ' success flag')
    verify([(r['name'], r['exit_code']) for r in receipt['records']] == expected, tag + ' process inventory')
    processes = {}
    for run in receipt['records']:
        name = run['name']
        log = directory / (name + '.log')
        verify(ROOT / run['log'] == log and run['log_sha256'] == sha(log) and run['source_unchanged'],
               tag + '/' + name)
        if name.startswith('strict-'):
            source = 'CriticalEmbedding/NewBatch09/Normal/' + name.removeprefix('strict-') + '.lean'
            verify('-DwarningAsError=true' in run['command'] and run['command'][-1].endswith('/' + source),
                   tag + ' strict input ' + name)
        if receipt['passed']:
            verify(not re.search(r'\bsorryAx\b|^error:', log.read_text(), re.M), 'unexpected recovery ' + name)
        processes[name] = {'sha256': sha(log), 'exit_code': run['exit_code'], 'source_unchanged': run['source_unchanged'],
                           'seconds': round(run['finished_unix'] - run['started_unix'], 2)}
    return receipt, {'receipt_sha256': sha(directory / 'receipts.json'), 'runner_sha256': receipt['runner_sha256'],
                     'snapshot_sha256': sha(directory / 'source-snapshots.json'), 'processes': processes}


def main() -> None:
    first, failure = check_run('coefficient-first', [('lake', 1)])
    receipt, success = check_run('coefficient-second', [('lake', 0), *(('strict-' + n, 0) for n in MODULES)])
    differences = [n for n in MODULES if first['source_sha256'][n] != receipt['source_sha256'][n]]
    verify(differences == ['ShapeRowJetBudgets'], 'retry source changes')
    verify('ShapeRowJetBudgets.lean:74:4: Type mismatch' in (PACKAGE / 'Logs/coefficient-first/lake.log').read_text(),
           'archived first failure')
    directory = PACKAGE / 'Logs/coefficient-second'
    lake = (directory / 'lake.log').read_text()
    jobs = re.findall(r'^Build completed successfully \((\d+) jobs\)\.', lake, re.M)
    verify(len(jobs) == 1, 'Lake completion')
    readings = re.findall(r'^info: ' + re.escape(CONSUMER) + r':(\d+):0: ' + RESULT, lake, re.M)
    locations = {int(i): (name, axiom_set(group)) for i, name, group in readings}
    verify(len(locations) == len(readings) == 16, 'Lake source locations')
    sources, public, checks, signatures = {}, [], [], []
    for name in MODULES:
        path = PACKAGE / 'Normal' / (name + '.lean')
        code = uncomment(path.read_text())
        declared = list(map(qualify, DECLARATION.findall(code)))
        verify(sha(path) == receipt['source_sha256'][name] and not FORBIDDEN.search(code), 'source ' + name)
        sources[name] = {'sha256': sha(path), 'public': declared, 'forbidden': []}
        public.extend(declared)
        queries = [(i, qualify(m[1])) for i, line in enumerate(code.splitlines(), 1)
                   if (m := re.fullmatch(r'\s*#print axioms\s+([\w.]+)\s*', line))]
        strict = (directory / ('strict-' + name + '.log')).read_text()
        outputs = [(nm, axiom_set(group)) for nm, group in re.findall('^' + RESULT, strict, re.M)]
        verify([nm for _, nm in queries] == [nm for nm, _ in outputs], 'strict query order ' + name)
        for (line, nm), result in zip(queries, outputs):
            verify(name == 'CoefficientBudgetChecks' and locations.get(line) == result and result[1] <= STANDARD, nm)
            checks.append({'line': line, 'name': nm, 'axioms': sorted(result[1])})
        expected = re.findall(r'^#check @([\w.]+)\s*$', code, re.M)
        verify(expected == re.findall(r'^@?([\w.]+) : ', strict, re.M), 'explicit types ' + name)
        signatures.extend(qualify(nm) for nm in expected)
    queried = {item['name'] for item in checks}
    verify(len(checks) == len(queried) == 16 and len(public) == len(set(public)) == 10 and set(public) <= queried
           and queried - set(public) == REUSED, 'complete public coverage')
    verify(len(signatures) == len(set(signatures)) == 8 and
           set(signatures) == set(public) - set(sources['CoefficientBudgetChecks']['public']), 'producer type coverage')
    audit = {'scope': 'CB1–4', 'base_main': receipt['base_main'], 'source_sha256': receipt['source_sha256'],
             'failed_attempt': failure, 'success': success, 'changed_on_retry': differences, 'lake_jobs': int(jobs[0]),
             'public_producers': len(signatures), 'regressions': 2, 'reused': sorted(REUSED), 'query_count': len(checks),
             'every_query_reports_all_three': all(set(item['axioms']) == STANDARD for item in checks), 'passed': True}
    scan = {'scope': audit['scope'], 'base_main': audit['base_main'], 'sources': sources, 'signature_checks': signatures,
            'strict_and_lake_queries': checks, 'public_declaration_count': len(public), 'query_count': len(checks),
            'reused': sorted(REUSED), 'success': success, 'passed': True}
    write_json(PACKAGE / 'Logs/coefficient-audit.json', audit)
    write_json(PACKAGE / 'Logs/coefficient-source-scan.json', scan)
    print(json.dumps({key: audit[key] for key in ('lake_jobs', 'public_producers', 'regressions', 'query_count',
                                                 'every_query_reports_all_three', 'passed')}))


if __name__ == '__main__':
    main()
