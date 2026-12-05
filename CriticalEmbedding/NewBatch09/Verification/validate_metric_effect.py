#!/usr/bin/env python3
"""Audit the actual supported normal in the original divided metric update."""
from __future__ import annotations

import json
import re

from validate_frame_normal import verify, write_json
from validate_normal_consumers import uncomment
from validate_supported_normal import PACKAGE, check_archive, check_kernel


MODULES = ('OriginalMetricUpdate', 'OriginalMetricUpdateBudget', 'FrameMetricUpdateBudget',
           'OriginalMetricUpdateChecks')
REUSED = {'CriticalEmbedding.Correction.Phase1.normalized_actual_metric_transfer',
          'CriticalEmbedding.Convergence.chartHistoryTensor', 'CriticalEmbedding.NewBatch09.velocity_selfGram_jetBudget'}


def main() -> None:
    processes = [('lake', 0), *(('strict-' + name, 0) for name in MODULES)]
    attempts = [check_archive('metric-effect-first', MODULES, [('lake', 1)]),
                check_archive('metric-effect-second', MODULES, [('lake', 1)]),
                check_archive('metric-effect-third', MODULES, [*processes[:-1], (processes[-1][0], 1)]),
                check_archive('metric-effect-fourth', MODULES, processes)]
    changes = [[n for n in MODULES if a['source_sha256'][n] != b['source_sha256'][n]]
               for (a, _), (b, _) in zip(attempts, attempts[1:])]
    verify(changes == [['OriginalMetricUpdate', 'FrameMetricUpdateBudget'], ['OriginalMetricUpdateBudget'],
                       ['OriginalMetricUpdateChecks']], 'source changes across retries')
    verify(len({a['runner_sha256'] for a, _ in attempts}) == 1, 'same archived driver')
    logs = PACKAGE / 'Logs'
    first_log = (logs / 'metric-effect-first/lake.log').read_text()
    second_log = (logs / 'metric-effect-second/lake.log').read_text()
    third_check = (logs / 'metric-effect-third/strict-OriginalMetricUpdateChecks.log').read_text()
    verify('Unknown identifier `ContMDiffRiemannianMetric`' in first_log and
           'Unknown identifier `chart_mem_maximalAtlas`' in first_log, 'first diagnostics')
    verify('OriginalMetricUpdateBudget.lean:61:2: Type mismatch' in second_log and
           'After simplification, term\n  hneg' in second_log, 'second diagnostic')
    verify(third_check.count('error: This simp argument is unused:') == 3 and
           all(name in third_check for name in ('ContinuousLinearMap.toSpanSingleton_apply_one',
                                                'EuclideanSpace.inner_single_left', 'PiLp.single_apply')),
           'third strict diagnostics')
    receipt, success = attempts[-1]
    result = check_kernel('metric-effect-fourth', MODULES, REUSED, 3, 0, receipt['source_sha256'])
    body = uncomment((PACKAGE / 'Normal/OriginalMetricUpdateChecks.lean').read_text())
    verify(len(re.findall(r'^example\b', body, re.M)) == 1, 'anonymous geometric regression')
    base = {'scope': 'MU1–4', 'base_main': receipt['base_main'], 'success': success, 'passed': True}
    audit = dict(base, failed_attempts=[e for _, e in attempts[:-1]], source_sha256=receipt['source_sha256'],
                 changed_across_retries=changes, public_producers=3, public_regressions=0, anonymous_regressions=1,
                 lake_jobs=result['lake_jobs'], query_count=result['query_count'],
                 every_query_reports_all_three=result['every_query_reports_all_three'], reused=sorted(REUSED))
    write_json(logs / 'metric-effect-audit.json', audit)
    write_json(logs / 'metric-effect-source-scan.json', dict(base, anonymous_regressions=1, **result))
    print(json.dumps({k: audit[k] for k in ('lake_jobs', 'public_producers', 'anonymous_regressions',
                                           'query_count', 'every_query_reports_all_three', 'passed')}))


if __name__ == '__main__':
    main()
