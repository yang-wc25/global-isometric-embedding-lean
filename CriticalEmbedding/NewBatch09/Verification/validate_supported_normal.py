#!/usr/bin/env python3
"""Reconcile the support consumer, its frozen inputs and the archived Lean processes."""
from __future__ import annotations

import json
import re
from pathlib import Path

from validate_frame_normal import read_json, verify, write_json
from validate_normal_consumers import DECLARATION, FORBIDDEN, RESULT, STANDARD, axiom_set, qualify, sha, uncomment


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / 'CriticalEmbedding/NewBatch09'
MODULES = tuple('SupportedNormal' + suffix for suffix in ('Field', 'Regularity', 'Strain', 'Jets', 'Checks'))
REUSED = {'contMDiff_of_tsupport', 'fderiv_of_notMem_tsupport', 'support_iteratedFDeriv_subset',
          'CriticalEmbedding.Installation.WeightedJetBound'}


def full_name(name: str) -> str:
    return name.removeprefix('_root_.') if name.startswith('_root_.') else qualify(name)


def check_archive(tag: str, modules: tuple[str, ...], expected: list[tuple[str, int]]) -> tuple[dict, dict]:
    directory = PACKAGE / 'Logs' / tag
    receipt = read_json(directory / 'receipts.json')
    snapshots = read_json(directory / 'source-snapshots.json')
    archived = snapshots['sources']
    if isinstance(archived, list):
        verify(len(archived) == len(modules), tag + ' snapshot count')
        archived = {Path(entry['source']).stem: entry for entry in archived}
    verify(set(archived) == set(receipt['source_sha256']) == set(modules), tag + ' source inventory')
    for module, item in archived.items():
        verify(sha(ROOT / item['snapshot']) == item['sha256'] == receipt['source_sha256'][module], tag + '/' + module)
    runner = snapshots['runner']['sha256'] if 'runner' in snapshots else snapshots['runner_sha256']
    verify(sha(directory / 'runner.py') == runner == receipt['runner_sha256'], tag + ' archived runner')
    verify([(r['name'], r['exit_code']) for r in receipt['records']] == expected, tag + ' process sequence')
    verify(receipt['passed'] == all(code == 0 for _, code in expected), tag + ' completion status')
    processes = {}
    for run in receipt['records']:
        name = run['name']
        log = directory / (name + '.log')
        verify(ROOT / run['log'] == log and sha(log) == run['log_sha256'] and run['source_unchanged'], tag + '/' + name)
        if name.startswith('strict-'):
            source = 'CriticalEmbedding/NewBatch09/Normal/' + name.removeprefix('strict-') + '.lean'
            verify('-DwarningAsError=true' in run['command'] and run['command'][-1].endswith('/' + source), source)
        if receipt['passed']:
            verify(not re.search(r'\bsorryAx\b|^error:', log.read_text(), re.M), 'unexpected recovery ' + name)
        processes[name] = {'sha256': sha(log), 'exit_code': run['exit_code'], 'source_unchanged': run['source_unchanged'],
                           'seconds': round(run['finished_unix'] - run['started_unix'], 2)}
    return receipt, {'receipt_sha256': sha(directory / 'receipts.json'), 'runner_sha256': runner,
                     'snapshot_manifest_sha256': sha(directory / 'source-snapshots.json'), 'processes': processes}


def check_kernel(tag: str, modules: tuple[str, ...], reused: set[str], producer_count: int,
                 regression_count: int, hashes: dict[str, str]) -> dict:
    directory = PACKAGE / 'Logs' / tag
    consumer = modules[-1]
    relative = 'CriticalEmbedding/NewBatch09/Normal/' + consumer + '.lean'
    lake = (directory / 'lake.log').read_text()
    jobs = re.findall(r'^Build completed successfully \((\d+) jobs\)\.', lake, re.M)
    verify(len(jobs) == 1, 'Lake completion')
    expected_count = producer_count + regression_count + len(reused)
    reports = re.findall(r'^info: ' + re.escape(relative) + r':(\d+):0: ' + RESULT, lake, re.M)
    locations = {int(i): (name, axiom_set(group)) for i, name, group in reports}
    verify(len(locations) == len(reports) == expected_count, 'Lake axiom locations')
    sources, public, signatures, queries = {}, [], [], []
    for module in modules:
        path = PACKAGE / 'Normal' / (module + '.lean')
        code = uncomment(path.read_text())
        names = [full_name(n) for n in DECLARATION.findall(code)]
        verify(sha(path) == hashes[module] and not FORBIDDEN.search(code), 'source ' + module)
        sources[module] = {'sha256': sha(path), 'public': names, 'forbidden': []}
        public.extend(names)
        commands = [(i, full_name(m[1])) for i, line in enumerate(code.splitlines(), 1)
                    if (m := re.fullmatch(r'\s*#print axioms\s+([\w.]+)\s*', line))]
        strict = (directory / ('strict-' + module + '.log')).read_text()
        results = [(name, axiom_set(group)) for name, group in re.findall('^' + RESULT, strict, re.M)]
        verify([n for _, n in commands] == [n for n, _ in results], 'strict query order ' + module)
        for (i, name), result in zip(commands, results):
            verify(module == consumer and locations.get(i) == result and result[1] <= STANDARD, name)
            queries.append({'line': i, 'name': name, 'axioms': sorted(result[1])})
        expected_types = re.findall(r'^#check @([\w.]+)\s*$', code, re.M)
        verify(expected_types == re.findall(r'^@?([\w.]+) : ', strict, re.M), 'explicit signatures ' + module)
        signatures.extend(full_name(n) for n in expected_types)
    checked = {q['name'] for q in queries}
    verify(len(checked) == len(queries) == expected_count and len(public) == len(set(public)) ==
           producer_count + regression_count and set(public) <= checked and checked - set(public) == reused,
           'public and reused axiom coverage')
    verify(len(signatures) == len(set(signatures)) == producer_count and set(signatures) ==
           set(public) - set(sources[consumer]['public']), 'producer signature coverage')
    return {'sources': sources, 'signature_checks': signatures, 'strict_and_lake_queries': queries,
            'public_declaration_count': len(public), 'query_count': len(queries), 'reused': sorted(reused),
            'lake_jobs': int(jobs[0]), 'every_query_reports_all_three': all(set(q['axioms']) == STANDARD for q in queries)}


def main() -> None:
    first, failure = check_archive('supported-first', MODULES, [('lake', 1)])
    receipt, success = check_archive('supported-second', MODULES, [('lake', 0), *(('strict-' + n, 0) for n in MODULES)])
    differences = [n for n in MODULES if first['source_sha256'][n] != receipt['source_sha256'][n]]
    verify(differences == ['SupportedNormalJets'], 'retry source changes')
    verify('SupportedNormalJets.lean:32:39: Application type mismatch' in
           (PACKAGE / 'Logs/supported-first/lake.log').read_text(), 'first failure diagnostic')
    result = check_kernel('supported-second', MODULES, REUSED, 10, 2, receipt['source_sha256'])
    base = {'scope': 'SP1–5', 'base_main': receipt['base_main'], 'success': success, 'passed': True}
    audit = dict(base, failed_attempt=failure, source_sha256=receipt['source_sha256'], changed_on_retry=differences,
                 public_producers=10, regressions=2, query_count=result['query_count'], lake_jobs=result['lake_jobs'],
                 every_query_reports_all_three=result['every_query_reports_all_three'], reused=sorted(REUSED))
    write_json(PACKAGE / 'Logs/supported-audit.json', audit)
    write_json(PACKAGE / 'Logs/supported-source-scan.json', dict(base, **result))
    print(json.dumps({k: audit[k] for k in ('lake_jobs', 'public_producers', 'regressions', 'query_count', 'passed')}))


if __name__ == '__main__':
    main()
