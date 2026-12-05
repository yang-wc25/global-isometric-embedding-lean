#!/usr/bin/env python3
"""Check the independent five-source IL receipt. No Lean process is launched.

Pass --record-frozen-workspace to additionally attest the original 51-input
working tree using matching live files or the later group's archived inputs.
Normal replay of the IL-only source scan does not require that later group.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path

from validate_frame_normal import read_json, verify, write_json
from validate_normal_consumers import DECLARATION, FORBIDDEN, RESULT, STANDARD, axiom_set, qualify, sha, uncomment


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / 'CriticalEmbedding/NewBatch09'
MODULES = ('BilinearEntries', 'ShapeRowSynthesis', 'InImageCoefficients', 'InImageNormalStrain', 'InImageChecks')
REUSED = {'GlobalEmbedding.Paper.frame_gram_inverse_identities', 'GlobalEmbedding.Paper.smooth_frame_gram_coefficients'}
CONSUMER = 'CriticalEmbedding/NewBatch09/Normal/InImageChecks.lean'


def archived_run(tag: str, expected: list[tuple[str, int]]) -> tuple[dict, dict]:
    directory = PACKAGE / 'Logs' / tag
    receipt = read_json(directory / 'receipts.json')
    manifest = read_json(directory / 'source-snapshots.json')
    verify(set(receipt['source_sha256']) == set(manifest['sources']) == set(MODULES), tag + ' snapshots')
    for name, snapshot in manifest['sources'].items():
        verify(sha(ROOT / snapshot['snapshot']) == snapshot['sha256'] == receipt['source_sha256'][name],
               tag + ' snapshot ' + name)
    verify(sha(directory / 'runner.py') == receipt['runner_sha256'] == manifest['runner_sha256'], tag + ' runner')
    verify([(r['name'], r['exit_code']) for r in receipt['records']] == expected, tag + ' process inventory')
    verify(receipt['passed'] == all(code == 0 for _, code in expected), tag + ' status')
    processes = {}
    for r in receipt['records']:
        name = r['name']
        path = directory / (name + '.log')
        verify(ROOT / r['log'] == path and sha(path) == r['log_sha256'] and r['source_unchanged'], tag + '/' + name)
        if name.startswith('strict-'):
            relative_input = 'CriticalEmbedding/NewBatch09/Normal/' + name.removeprefix('strict-') + '.lean'
            verify('-DwarningAsError=true' in r['command'] and r['command'][-1].endswith('/' + relative_input),
                   tag + ' strict input ' + name)
        if receipt['passed']:
            verify(not re.search(r'\bsorryAx\b|^error:', path.read_text(), re.M), 'unexpected recovered ' + name)
        processes[name] = {'sha256': sha(path), 'exit_code': r['exit_code'], 'source_unchanged': r['source_unchanged'],
                           'seconds': round(r['finished_unix'] - r['started_unix'], 2)}
    return receipt, {'receipt_sha256': sha(directory / 'receipts.json'), 'runner_sha256': receipt['runner_sha256'],
                     'snapshot_manifest_sha256': sha(directory / 'source-snapshots.json'), 'processes': processes}


def attest_workspace(frozen: dict) -> dict:
    locations = {}
    for filename, digest in sorted(frozen.items()):
        live = ROOT / filename
        original = PACKAGE / 'Logs/coefficient-first/sources' / (live.stem + '.lean.txt')
        actual = next((p for p in (live, original) if p.is_file() and sha(p) == digest), None)
        verify(actual is not None, 'historical full-workspace input: ' + filename)
        locations[filename] = str(actual.relative_to(ROOT))
    verify(len(locations) == 51, 'historical 51-input count')
    return {'count': len(locations), 'manifest_sha256': hashlib.sha256(
        json.dumps(frozen, sort_keys=True, separators=(',', ':')).encode()).hexdigest(), 'evidence_paths': locations}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record-frozen-workspace', action='store_true')
    options = parser.parse_args()
    failures = {}
    for tag, results in [('inimage-first', [('lake', 0), ('strict-BilinearEntries', 0), ('strict-ShapeRowSynthesis', 1)]),
                         ('inimage-second', [('lake', 1)])]:
        _, failures[tag] = archived_run(tag, results)
    receipt, final = archived_run('inimage-third', [('lake', 0), *(('strict-' + name, 0) for name in MODULES)])
    verify(receipt['state'] == 'complete', 'final scope completion')
    directory = PACKAGE / 'Logs/inimage-third'
    lake = (directory / 'lake.log').read_text()
    jobs = re.findall(r'^Build completed successfully \((\d+) jobs\)\.', lake, re.M)
    verify(len(jobs) == 1, 'Lake completion')
    readings = re.findall(r'^info: ' + re.escape(CONSUMER) + r':(\d+):0: ' + RESULT, lake, re.M)
    by_line = {int(line): (name, axiom_set(group)) for line, name, group in readings}
    verify(len(by_line) == len(readings) == 20, 'Lake source locations')
    sources, public, checks, signatures = {}, [], [], []
    for name in MODULES:
        path = PACKAGE / 'Normal' / (name + '.lean')
        code = uncomment(path.read_text())
        declared = [qualify(n) for n in DECLARATION.findall(code)]
        verify(sha(path) == receipt['source_sha256'][name] and not FORBIDDEN.search(code), 'source ' + name)
        sources[name] = {'sha256': sha(path), 'public': declared, 'forbidden': []}
        public.extend(declared)
        queries = [(i, qualify(m[1])) for i, line in enumerate(code.splitlines(), 1)
                   if (m := re.fullmatch(r'\s*#print axioms\s+([\w.]+)\s*', line))]
        strict = (directory / ('strict-' + name + '.log')).read_text()
        outputs = [(n, axiom_set(group)) for n, group in re.findall('^' + RESULT, strict, re.M)]
        verify([n for _, n in queries] == [n for n, _ in outputs], 'strict query order ' + name)
        for (line, n), actual in zip(queries, outputs):
            verify(name == 'InImageChecks' and by_line.get(line) == actual and actual[1] <= STANDARD, n)
            checks.append({'line': line, 'name': n, 'axioms': sorted(actual[1])})
        explicit = re.findall(r'^#check @([\w.]+)\s*$', code, re.M)
        signature_output = re.findall(r'^@?([\w.]+) : ', strict, re.M)
        verify(explicit == signature_output, name + ' explicit types')
        signatures.extend(qualify(n) for n in explicit)
    queried = {item['name'] for item in checks}
    verify(len(checks) == len(queried) == 20 and len(public) == len(set(public)) == 18 and
           set(public) <= queried and queried - set(public) == REUSED, 'public query coverage')
    verify(len(signatures) == len(set(signatures)) == 16 and
           set(signatures) == set(public) - set(sources['InImageChecks']['public']), 'producer signatures')
    scan = {'scope': 'IL1–5', 'base_main': receipt['base_main'], 'sources': sources, 'signature_checks': signatures,
            'strict_and_lake_queries': checks, 'public_declaration_count': len(public), 'query_count': len(checks),
            'reused': sorted(REUSED), 'success': final, 'failed_attempts': failures, 'passed': True}
    write_json(PACKAGE / 'Logs/inimage-source-scan.json', scan)
    if options.record_frozen_workspace:
        audit = {'scope': scan['scope'], 'base_main': receipt['base_main'], 'source_sha256': receipt['source_sha256'],
                 'success': final, 'failed_attempts': failures, 'lake_jobs': int(jobs[0]), 'public_producers': 16,
                 'regressions': 2, 'reused': sorted(REUSED), 'query_count': len(checks),
                 'every_query_reports_all_three': all(set(q['axioms']) == STANDARD for q in checks),
                 'historical_working_tree': attest_workspace(receipt['frozen_package_lean_sha256']), 'passed': True}
        write_json(PACKAGE / 'Logs/inimage-audit.json', audit)
    print(json.dumps({'public': len(public), 'explicit_producer_types': len(signatures),
                      'axiom_queries': len(checks), 'lake_jobs': int(jobs[0]), 'passed': True}))


if __name__ == '__main__':
    main()
