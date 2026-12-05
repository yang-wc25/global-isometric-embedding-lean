#!/usr/bin/env python3
"""Verify all five material metric attempts, both registered interfaces and native outputs."""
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


MODULES = ('CutoffMetricForm', 'MaterialChartMetric', 'PhysicalMetricHistory',
           'PhysicalMetricChangeBudget', 'MaterialMetricChecks')
REUSED = {'CriticalEmbedding.Convergence.Smoothing.maximalTensorCoordinates_contDiffOn',
          'CriticalEmbedding.Phase1.compactMetric_quadratic_bounds',
          'CriticalEmbedding.Convergence.Smoothing.maximalTensorCoordinates_reconstruct_self',
          'CriticalEmbedding.Convergence.Smoothing.chartTensorField_originalResidual_eqOn',
          'CriticalEmbedding.Convergence.Smoothing.nativeRealInner_apply'}
TAGS = ('first', 'second', 'third', 'fourth', 'fifth')
CHANGES = (set(MODULES), {'CutoffMetricForm', 'PhysicalMetricChangeBudget'}, {'MaterialChartMetric'},
           {'MaterialMetricChecks'})


def verified_inputs(directory: Path, receipt: dict) -> None:
    snapshots = read_json(directory / 'source-snapshots.json')
    verify(snapshots['snapshotted_before_first_command'] and snapshots['project_input_count'] == 30,
           'pre-command source archive ' + directory.name)
    saved = {v['source']: ROOT / v['snapshot'] for v in snapshots['sources']}
    observed: dict[str, str] = {}
    todo = ['CriticalEmbedding', 'CriticalEmbedding.NewBatch09.Normal.MaterialMetricChecks']
    while todo:
        name = todo.pop().replace('.', '/') + '.lean'
        if name in observed:
            continue
        source = saved.get(name, ROOT / name)
        observed[name] = sha(source)
        for line in uncomment(source.read_text()).splitlines():
            imports = re.match(r'^\s*(?:(?:private|public)\s+)?import\s+(.*)', line)
            if imports:
                todo.extend(m for m in imports[1].split() if m == 'CriticalEmbedding' or m.startswith('CriticalEmbedding.'))
    verify(len(observed) == 30 and observed == receipt['project_source_sha256'], directory.name + ' actual closure')
    verify(set(receipt['control_sha256']) == CONTROLS and
           all(sha(ROOT / name) == value for name, value in receipt['control_sha256'].items()),
           directory.name + ' control inventory')


def published_header(plan: str, name: str) -> str:
    match = re.search('^theorem ' + re.escape(name) + r'\b.*?(?=\n\s*-- MC|\n\s*end CriticalEmbedding)',
                      plan, re.M | re.S)
    verify(match is not None, 'missing registered head ' + name)
    return ' '.join(match[0].split())


def main() -> None:
    folder = PACKAGE / 'Logs'
    original = (PACKAGE / 'MATERIAL_METRIC_PLAN.md').read_text()
    corrected = (PACKAGE / 'MATERIAL_METRIC_TYPE_REPAIR.md').read_text()
    prior: dict = {}
    attempts: dict = {}
    interfaces: dict = {}
    changes: dict = {}
    retry_hunks: dict = {}
    for i, tag in enumerate(TAGS):
        full_tag = 'material-metric-' + tag
        expected = [('lake', 0), *(('strict-' + name, 0) for name in MODULES)] if tag == 'fifth' else [('lake', 1)]
        receipt, attempts[tag] = check_archive(full_tag, MODULES, expected)
        directory = folder / full_tag
        verified_inputs(directory, receipt)
        if prior:
            verify(prior['runner_sha256'] == receipt['runner_sha256'], 'one archived driver')
            changed = {n for n in MODULES if prior['source_sha256'][n] != receipt['source_sha256'][n]}
            verify(changed == CHANGES[i - 1], tag + ' exact retry source inventory')
            changes[tag] = sorted(changed)
            previous = folder / ('material-metric-' + TAGS[i - 1]) / 'sources'
            hunks = {}
            for module in sorted(changed):
                filename = module + '.lean.txt'
                old_lines = (previous / filename).read_text().splitlines(keepends=True)
                new_lines = (directory / 'sources' / filename).read_text().splitlines(keepends=True)
                delta = ''.join(difflib.unified_diff(old_lines, new_lines, n=0))
                hunks[module] = {'patch_sha256': hashlib.sha256(delta.encode()).hexdigest(),
                                 'changed_line_ranges': re.findall(r'^@@ ([^@]+) @@', delta, re.M)}
            retry_hunks[tag] = hunks
        for module in MODULES[:-1]:
            actual = uncomment((directory / 'sources' / (module + '.lean.txt')).read_text())
            match = re.search(r'^(theorem\s+(\w+)\b.*?)\s*:= by', actual, re.M | re.S)
            verify(match is not None, module + ' declaration')
            theorem = match[2]
            old = published_header(original, theorem)
            new = published_header(corrected, theorem)
            verify(old.count('(innerSL ℝ (E := D) : Form)') == 1 and
                   old.replace('(innerSL ℝ (E := D) : Form)', '(nativeRealInner D : Form)') == new,
                   theorem + ' registered representation correction')
            verify(' '.join(match[1].split()) == (old if i == 0 else new), theorem + ' implementation ' + tag)
            interfaces[theorem] = {'original': hashlib.sha256(old.encode()).hexdigest(),
                                   'corrected': hashlib.sha256(new.encode()).hexdigest()}
        prior = receipt
    failures = {'first': ('HAdd (ChartForm D)', 'PhysicalMetricHistory.lean:38:6'),
                'second': ('IsBoundedSMul ℝ (ChartForm D)', 'PhysicalMetricChangeBudget.lean:56:48'),
                'third': ('MaterialChartMetric.lean:13:39: unknown namespace `Installation`',),
                'fourth': ('MaterialMetricChecks.lean:31:43', '0 • maximalTensorCoordinates',
                           '0 • nativeRealInner')}
    for tag, witnesses in failures.items():
        raw = (folder / ('material-metric-' + tag) / 'lake.log').read_text()
        verify(all(m in raw for m in witnesses), tag + ' precise failed diagnostic')
    result = check_kernel('material-metric-fifth', MODULES, REUSED, 4, 0, prior['source_sha256'])
    consumer = uncomment((PACKAGE / 'Normal/MaterialMetricChecks.lean').read_text())
    strict = (folder / 'material-metric-fifth/strict-MaterialMetricChecks.log').read_text()
    verify(len(re.findall(r'^example\b', consumer, re.M)) == 4 and '⋯' not in strict and
           not result['sources'][MODULES[-1]]['public'], 'deep signatures and four anonymous checks')
    base = {'scope': 'MC1–5', 'base_main': prior['base_main'], 'success': attempts['fifth'], 'passed': True}
    audit = dict(base, failures={k: attempts[k] for k in TAGS[:-1]}, changed_on_each_retry=changes, exact_retry_diff_hunks=retry_hunks,
                 source_sha256=prior['source_sha256'], project_inputs_each_attempt=30,
                 control_sha256=prior['control_sha256'], registered_headers=interfaces,
                 archived_attempts=5, archived_processes=10, deep_signature_count=4,
                 public_producers=4, public_regressions=0, anonymous_regressions=4,
                 query_count=result['query_count'], lake_jobs=result['lake_jobs'],
                 every_query_reports_all_three=result['every_query_reports_all_three'], reused=sorted(REUSED))
    write_json(folder / 'material-metric-audit.json', audit)
    write_json(folder / 'material-metric-source-scan.json', dict(base, anonymous_regressions=4, **result))
    print(json.dumps({k: audit[k] for k in ('archived_attempts', 'archived_processes', 'lake_jobs', 'public_producers',
                                           'anonymous_regressions', 'query_count', 'every_query_reports_all_three', 'passed')}))


if __name__ == '__main__':
    main()
