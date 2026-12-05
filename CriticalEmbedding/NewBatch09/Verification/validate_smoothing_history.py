#!/usr/bin/env python3
"""Verify the frozen project inputs and the actual smoothing-history kernel reports."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from validate_frame_normal import read_json, verify, write_json
from validate_normal_consumers import sha, uncomment
from validate_supported_normal import PACKAGE, ROOT, check_archive, check_kernel


MODULES = ('SmoothingHistoryBudget', 'ChartHistoryGerms', 'SmoothedMetricChangeBudget', 'SmoothingHistoryChecks')
REUSED = {'CriticalEmbedding.Convergence.Smoothing.chartSmoothing_weighted_mom2',
          'CriticalEmbedding.Convergence.Smoothing.displacement_moment_cost_le_uniform',
          'CriticalEmbedding.Convergence.widthRatio_moment_le',
          'CriticalEmbedding.Correction.Phase1.smoothed_iterate_displacement_difference'}
CONTROLS = {'lakefile.lean', 'lake-manifest.json', 'lean-toolchain'}


def observed_project_hashes(directory: Path) -> dict[str, str]:
    snapshots = read_json(directory / 'source-snapshots.json')
    saved = {v['source']: ROOT / v['snapshot'] for v in snapshots['sources']}
    verify(snapshots['project_input_count'] == 105 and snapshots['all_project_and_control_inputs_unchanged'],
           'recorded input stability')
    hashes: dict[str, str] = {}
    todo = ['CriticalEmbedding', 'CriticalEmbedding.NewBatch09.Normal.SmoothingHistoryChecks']
    while todo:
        module = todo.pop()
        name = module.replace('.', '/') + '.lean'
        if name in hashes:
            continue
        content = saved.get(name, ROOT / name).read_bytes()
        hashes[name] = hashlib.sha256(content).hexdigest()
        for line in uncomment(content.decode()).splitlines():
            clause = re.match(r'^\s*(?:(?:public|private)\s+)?import\s+(.*)', line)
            if clause:
                todo.extend(m for m in clause[1].split() if m == 'CriticalEmbedding' or m.startswith('CriticalEmbedding.'))
    return hashes


def main() -> None:
    first, failure = check_archive('smoothing-history-first', MODULES, [('lake', 1)])
    receipt, success = check_archive('smoothing-history-second', MODULES,
                                     [('lake', 0), *(('strict-' + n, 0) for n in MODULES)])
    verify(first['runner_sha256'] == receipt['runner_sha256'], 'same archived driver')
    logs = PACKAGE / 'Logs'
    for tag, run in [('first', first), ('second', receipt)]:
        directory = logs / ('smoothing-history-' + tag)
        observed = observed_project_hashes(directory)
        verify(len(observed) == 105 and observed == run['project_source_sha256'], 'all project imports ' + tag)
        verify(set(run['control_sha256']) == CONTROLS and
               all(sha(ROOT / n) == h for n, h in run['control_sha256'].items()), 'all build controls ' + tag)
    changed = [n for n in MODULES if first['source_sha256'][n] != receipt['source_sha256'][n]]
    verify(changed == ['SmoothedMetricChangeBudget'], 'narrow source change')
    path = 'sources/SmoothedMetricChangeBudget.lean.txt'
    old = (logs / 'smoothing-history-first' / path).read_text()
    new = (logs / 'smoothing-history-second' / path).read_text()
    verify(old.replace('π', 'part') == new and new != old, 'only partition binder and corresponding names changed')
    verify("SmoothedMetricChangeBudget.lean:58:5: unexpected token 'π'" in
           (logs / 'smoothing-history-first/lake.log').read_text(), 'original token diagnostic')
    result = check_kernel('smoothing-history-second', MODULES, REUSED, 4, 0, receipt['source_sha256'])
    body = uncomment((PACKAGE / 'Normal/SmoothingHistoryChecks.lean').read_text())
    verify(len(re.findall(r'^example\b', body, re.M)) == 2 and not result['sources']['SmoothingHistoryChecks']['public'],
           'two anonymous regressions')
    base = {'scope': 'SM1–4', 'base_main': receipt['base_main'], 'success': success, 'passed': True}
    audit = dict(base, failed_attempt=failure, changed_on_retry=changed, source_sha256=receipt['source_sha256'],
                 project_import_files_verified_each_attempt=105, control_sha256=receipt['control_sha256'],
                 public_producers=4, public_regressions=0, anonymous_regressions=2,
                 lake_jobs=result['lake_jobs'], query_count=result['query_count'],
                 every_query_reports_all_three=result['every_query_reports_all_three'], reused=sorted(REUSED))
    write_json(logs / 'smoothing-history-audit.json', audit)
    write_json(logs / 'smoothing-history-source-scan.json', dict(base, anonymous_regressions=2, **result))
    print(json.dumps({k: audit[k] for k in ('lake_jobs', 'public_producers', 'anonymous_regressions',
                                           'query_count', 'every_query_reports_all_three', 'passed')}))


if __name__ == '__main__':
    main()
