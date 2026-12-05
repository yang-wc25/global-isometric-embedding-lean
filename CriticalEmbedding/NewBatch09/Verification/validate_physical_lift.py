#!/usr/bin/env python3
"""Verify the source-indicator lift, its genuine native queries and both archived runs."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from validate_frame_normal import read_json, verify, write_json
from validate_normal_consumers import sha, uncomment
from validate_smoothing_history import CONTROLS
from validate_supported_normal import PACKAGE, ROOT, check_archive, check_kernel


MODULES = ('PhysicalChartSupport', 'PhysicalChartExtension', 'CompactChartBuffer',
           'LiftedPhysicalMetricBudget', 'PhysicalChartExtensionChecks')
REUSED = {'contMDiff_of_tsupport', 'contMDiffAt_of_mem_maximalAtlas', 'IsCompact.image_of_continuousOn',
          'CriticalEmbedding.NewBatch09.chartHistoryChange_weightedJetBound_of_cutoffMetric'}


def check_inputs(directory: Path, receipt: dict) -> None:
    snapshot = read_json(directory / 'source-snapshots.json')
    verify(snapshot['snapshotted_before_first_command'] and snapshot['project_input_count'] == 30,
           'pre-command archive ' + directory.name)
    saved = {v['source']: ROOT / v['snapshot'] for v in snapshot['sources']}
    closure: dict[str, str] = {}
    todo = ['CriticalEmbedding', 'CriticalEmbedding.NewBatch09.Normal.PhysicalChartExtensionChecks']
    while todo:
        name = todo.pop().replace('.', '/') + '.lean'
        if name in closure:
            continue
        path = saved.get(name, ROOT / name)
        closure[name] = sha(path)
        for line in uncomment(path.read_text()).splitlines():
            imports = re.match(r'^\s*(?:(?:public|private)\s+)?import\s+(.*)', line)
            if imports:
                todo.extend(m for m in imports[1].split() if m == 'CriticalEmbedding' or m.startswith('CriticalEmbedding.'))
    verify(len(closure) == 30 and closure == receipt['project_source_sha256'], 'actual local import closure')
    verify(set(receipt['control_sha256']) == CONTROLS and
           all(sha(ROOT / n) == h for n, h in receipt['control_sha256'].items()), 'build controls')


def main() -> None:
    folder = PACKAGE / 'Logs'
    first, failure = check_archive('physical-lift-first', MODULES, [('lake', 1)])
    second, success = check_archive('physical-lift-second', MODULES, [('lake', 0), *(('strict-' + n, 0) for n in MODULES)])
    verify(first['runner_sha256'] == second['runner_sha256'], 'same archived driver')
    heads: dict[str, str] = {}
    warnings: dict[str, list[str]] = {}
    plan = (PACKAGE / 'PHYSICAL_LIFT_PLAN.md').read_text()
    reg = read_json(folder / 'physical-lift-registration.json')
    verify(reg['registration_precedes_production'] and reg['issue_comment'] == 7446886625 and
           hashlib.sha256(plan.encode()).hexdigest() == reg['plan_sha256'], 'registered preimplementation graph')
    for tag, receipt in [('first', first), ('second', second)]:
        directory = folder / ('physical-lift-' + tag)
        check_inputs(directory, receipt)
        raw = (directory / 'lake.log').read_text()
        warnings[tag] = [line for line in raw.splitlines() if line.startswith('warning: CriticalEmbedding/NewBatch09/Normal/')
                         and 'designed for use with the module system' in line]
        for n in MODULES[:-1]:
            source = uncomment((directory / 'sources' / (n + '.lean.txt')).read_text())
            head = re.search(r'^(theorem\s+(\w+)\b.*?)\s*:= by', source, re.M | re.S)
            verify(head is not None, n + ' source declaration')
            name = head[2]
            planned = re.search('^theorem ' + name + r'\b.*?(?=\n\s*-- PL|\n\s*end CriticalEmbedding)', plan, re.M | re.S)
            verify(planned is not None and planned[0].split() == head[1].split(), 'exact registered header ' + name)
            heads[name] = hashlib.sha256(' '.join(head[1].split()).encode()).hexdigest()
    changed = [n for n in MODULES if first['source_sha256'][n] != second['source_sha256'][n]]
    verify(changed == [MODULES[-1]], 'only the consumer changed')
    old = (folder / 'physical-lift-first/sources/PhysicalChartExtensionChecks.lean.txt').read_text()
    new = (folder / 'physical-lift-second/sources/PhysicalChartExtensionChecks.lean.txt').read_text()
    verify(old.count('from le_rfl') == 1 and old.replace('from le_rfl', 'from Set.self_mem_Ici') == new,
           'single corrected interval-membership proof')
    raw = (folder / 'physical-lift-first/lake.log').read_text()
    verify('PhysicalChartExtensionChecks.lean:36:55: Type mismatch' in raw and '0 ∈ Ici 0' in raw,
           'failed regression diagnostic')
    result = check_kernel('physical-lift-second', MODULES, REUSED, 4, 0, second['source_sha256'])
    checks = uncomment((PACKAGE / 'Normal/PhysicalChartExtensionChecks.lean').read_text())
    strict = (folder / 'physical-lift-second/strict-PhysicalChartExtensionChecks.log').read_text()
    verify(len(re.findall(r'^example\b', checks, re.M)) == 2 and '⋯' not in strict, 'anonymous boundary checks and deep types')
    base = {'scope': 'PL1–5', 'base_main': second['base_main'], 'success': success, 'passed': True}
    audit = dict(base, failed_attempt=failure, changed_on_retry=changed, exact_registered_headers=heads,
                 source_sha256=second['source_sha256'], project_inputs_each_attempt=30, control_sha256=second['control_sha256'],
                 archived_processes=7, public_producers=4, public_regressions=0, anonymous_regressions=2,
                 lake_jobs=result['lake_jobs'], query_count=result['query_count'], reused=sorted(REUSED),
                 exact_axiom_sets={row['name']: row['axioms'] for row in result['strict_and_lake_queries']},
                 lake_package_module_format_warnings=warnings)
    write_json(folder / 'physical-lift-audit.json', audit)
    write_json(folder / 'physical-lift-source-scan.json', dict(base, anonymous_regressions=2, **result))
    print(json.dumps({k: audit[k] for k in ('archived_processes', 'public_producers', 'anonymous_regressions',
                                           'lake_jobs', 'query_count', 'passed')}))


if __name__ == '__main__':
    main()
