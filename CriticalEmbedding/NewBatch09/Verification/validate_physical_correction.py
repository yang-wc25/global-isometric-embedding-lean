#!/usr/bin/env python3
"""Reconcile the registered physical correction with its three actual Lean attempts."""
from __future__ import annotations

import difflib
import hashlib
import json
import re
from pathlib import Path

from validate_frame_normal import read_json, verify, write_json
from validate_normal_consumers import sha, uncomment
from validate_smoothing_history import CONTROLS
from validate_supported_normal import PACKAGE, ROOT, check_archive, check_kernel

MODULES = ('PhysicalErrorReadout', 'PhysicalTargetBudget', 'RawPhysicalChange',
           'PlacedPhysicalCorrection', 'PhysicalCorrectionChecks')
REUSED = {'CriticalEmbedding.Convergence.Smoothing.chartTensorField_sub',
          'ContinuousLinearEquiv.iteratedFDeriv_comp_left',
          'CriticalEmbedding.NewBatch09.chartHistoryTensor_update_jets_off_tsupport',
          'CriticalEmbedding.NewBatch09.chartSourceTensor_contMDiff_of_support_buffer',
          'CriticalEmbedding.NewBatch09.chartSourceIndicator_originalMetricChange_weightedJetBound'}
TAGS = ('first', 'second', 'third')


def check_inputs(directory: Path, receipt: dict) -> None:
    snapshot = read_json(directory / 'source-snapshots.json')
    verify(snapshot['snapshotted_before_first_command'] and snapshot['project_input_count'] == 38,
           'pre-command snapshots for ' + directory.name)
    saved = {v['source']: ROOT / v['snapshot'] for v in snapshot['sources']}
    todo = ['CriticalEmbedding', 'CriticalEmbedding.NewBatch09.Normal.' + MODULES[-1]]
    inputs = {}
    while todo:
        name = todo.pop().replace('.', '/') + '.lean'
        if name in inputs:
            continue
        path = saved.get(name, ROOT / name)
        inputs[name] = sha(path)
        for line in uncomment(path.read_text()).splitlines():
            found = re.match(r'^\s*(?:(?:public|private)\s+)?import\s+(.*)', line)
            if found:
                todo.extend(n for n in found[1].split() if n == 'CriticalEmbedding' or n.startswith('CriticalEmbedding.'))
    verify(len(inputs) == 38 and inputs == receipt['project_source_sha256'], 'full project source closure')
    verify(set(receipt['control_sha256']) == CONTROLS and
           all(sha(ROOT / n) == v for n, v in receipt['control_sha256'].items()), 'three frozen controls')


def plan_headers() -> dict[str, str]:
    plan = PACKAGE / 'PHYSICAL_CORRECTION_PLAN.md'
    registration = read_json(PACKAGE / 'Logs/physical-correction-registration.json')
    phase = read_json(PACKAGE / 'Logs/physical-correction-phase1.json')
    verify(registration['comment_id'] == 7447354075 and registration['production_authorized_after_comment'] and
           registration['plan_sha256'] == phase['plan_sha256'] == sha(plan), 'original registered plan')
    expected_paths = {f'CriticalEmbedding/NewBatch09/Normal/{m}.lean' for m in MODULES}
    verify(set(phase['production_paths_absent']) == expected_paths and all(phase['production_paths_absent'].values())
           and phase['compilation_attempts'] == 0, 'all five original paths were recorded absent')
    heads = {}
    for block in re.findall(r'```lean\n(.*?)\n```', plan.read_text(), re.S):
        for m in re.finditer(r'^(theorem\s+(\w+)\b.*?)(?=^theorem\s|^end CriticalEmbedding)',
                             uncomment(block), re.M | re.S):
            heads[m[2]] = ' '.join(m[1].split())
    verify(len(heads) == 5, 'five registered public heads')
    return heads


def main() -> None:
    logs = PACKAGE / 'Logs'
    heads = plan_headers()
    attempts, receipts, contents, module_warnings = {}, {}, {}, {}
    for tag in TAGS:
        directory = logs / ('physical-correction-' + tag)
        expected = [('lake', 0), *(('strict-' + n, 0) for n in MODULES)] if tag == 'third' else [('lake', 1)]
        receipt, attempts[tag] = check_archive(directory.name, MODULES, expected)
        receipts[tag] = receipt
        check_inputs(directory, receipt)
        source = {n: (directory / 'sources' / (n + '.lean.txt')).read_text() for n in MODULES}
        contents[tag] = source
        found = {m[2]: ' '.join(m[1].split()) for n in MODULES[:-1]
                 for m in re.finditer(r'^(theorem\s+(\w+)\b.*?)\s*:= by', uncomment(source[n]), re.M | re.S)}
        verify(found == heads, 'all five registered types in ' + tag)
        lake = (directory / 'lake.log').read_text()
        warnings = [l for l in lake.splitlines() if l.startswith('warning: CriticalEmbedding/NewBatch09/Normal/')]
        verify(len(warnings) == 4 and all('designed for use with the module system' in w and
               ('PhysicalChartSupport.lean' in w or 'PhysicalChartExtension.lean' in w) for w in warnings),
               'only existing physical-lift module-format notices in ' + tag)
        module_warnings[tag] = warnings
    verify(len({v['runner_sha256'] for v in receipts.values()}) == 1, 'one archived driver')
    # One-based inclusive lines of the two independent failed producer proofs and their exact retries.
    expected_edits = {('first', MODULES[0]): [(33, 33, 33, 38)],
                      ('first', MODULES[1]): [(76, 76, 76, 76)],
                      ('second', MODULES[3]): [(116, 116, 116, 120), (121, 121, 125, 129),
                                               (139, 140, 147, 148)]}
    edits = {}
    for old, new in zip(TAGS, TAGS[1:]):
        for name in MODULES:
            diff = difflib.SequenceMatcher(a=contents[old][name].splitlines(),
                    b=contents[new][name].splitlines(), autojunk=False)
            changes = [(i+1, j, k+1, l) for action, i, j, k, l in diff.get_opcodes() if action != 'equal']
            verify(changes == expected_edits.get((old, name), []), f'{old} → {new} source change in {name}')
            if changes:
                edits.setdefault(f'{old}-to-{new}', {})[name] = changes
    for tag, expected in [('first', [('PhysicalErrorReadout', 33), ('PhysicalTargetBudget', 76)]),
                          ('second', [('PlacedPhysicalCorrection', n) for n in (116, 121, 139, 140)])]:
        raw = (logs / ('physical-correction-' + tag) / 'lake.log').read_text()
        found = re.findall(r'^error: CriticalEmbedding/NewBatch09/Normal/(\w+)\.lean:(\d+):', raw, re.M)
        verify([(m, int(n)) for m, n in found] == expected, 'actual failure sites in ' + tag)
    final = receipts['third']
    result = check_kernel('physical-correction-third', MODULES, REUSED, 5, 0, final['source_sha256'])
    directory = logs / 'physical-correction-third'
    strict = (directory / ('strict-' + MODULES[-1] + '.log')).read_text()
    lake = (directory / 'lake.log').read_text()
    verify(len(re.findall(r'^example\b', uncomment(contents['third'][MODULES[-1]]), re.M)) == 2 and
           '⋯' not in strict and result['lake_jobs'] == 3238, 'two independent examples and deep signatures')
    for name in heads:
        strict_type = re.search(r'^@' + name + r' : .*?(?=^@|^\x27|\Z)', strict, re.M | re.S)
        lake_type = re.search(r'^info: CriticalEmbedding/NewBatch09/Normal/PhysicalCorrectionChecks.lean:\d+:0: (@'
                              + name + r' : .*?)(?=^info:|^⚠|^✔|^Build |\Z)', lake, re.M | re.S)
        verify(strict_type is not None and lake_type is not None and
               strict_type[0].split() == lake_type[1].split(), 'identical full printed type in both runs: ' + name)
    base = {'scope': 'PC1–5', 'base_main': final['base_main'], 'success': attempts['third'], 'passed': True}
    audit = dict(base, failed_attempts={t: attempts[t] for t in TAGS[:-1]}, source_sha256=final['source_sha256'],
                 exact_registered_headers={n: hashlib.sha256(v.encode()).hexdigest() for n, v in heads.items()},
                 project_inputs_each_attempt=38, control_sha256=final['control_sha256'],
                 archived_processes=8, pre_command_sources=15, public_producers=5, public_regressions=0,
                 anonymous_regressions=2, lake_jobs=result['lake_jobs'], query_count=result['query_count'],
                 reused=sorted(REUSED), changed_source_lines=edits, prior_module_warnings=module_warnings,
                 exact_axiom_sets={row['name']: row['axioms'] for row in result['strict_and_lake_queries']})
    write_json(logs / 'physical-correction-audit.json', audit)
    write_json(logs / 'physical-correction-source-scan.json', dict(base, anonymous_regressions=2, **result))
    print(json.dumps({k: audit[k] for k in ('archived_processes', 'public_producers', 'anonymous_regressions',
                                           'lake_jobs', 'query_count', 'passed')}))


if __name__ == '__main__':
    main()
