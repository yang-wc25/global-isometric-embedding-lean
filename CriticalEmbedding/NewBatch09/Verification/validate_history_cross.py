#!/usr/bin/env python3
"""Reconcile the supported history price and the uncompensated residual checks."""
from __future__ import annotations

import json
import re

from validate_frame_normal import verify, write_json
from validate_normal_consumers import uncomment
from validate_supported_normal import PACKAGE, check_archive, check_kernel


MODULES = ('SupportedHistoryCross', 'OriginalMetricChangeBudget', 'FrameMetricChangeBudget', 'HistoryCrossChecks')
REUSED = {'CriticalEmbedding.Installation.NativeAccelerationJets.JetBudget.bilinear',
          'tsupport_fderiv_subset', 'support_iteratedFDeriv_subset'}


def main() -> None:
    first, failure = check_archive('history-cross-first', MODULES, [('lake', 1)])
    receipt, success = check_archive('history-cross-second', MODULES,
                                     [('lake', 0), *(('strict-' + n, 0) for n in MODULES)])
    changes = [n for n in MODULES if first['source_sha256'][n] != receipt['source_sha256'][n]]
    verify(changes == ['OriginalMetricChangeBudget'] and first['runner_sha256'] == receipt['runner_sha256'],
           'source and runner changes across retry')
    logs = PACKAGE / 'Logs'
    raw = (logs / 'history-cross-first/lake.log').read_text()
    verify('OriginalMetricChangeBudget.lean:78:23: Type mismatch' in raw and
           'OriginalMetricChangeBudget.lean:79:6: unexpected identifier; expected command' in raw,
           'first retry diagnostic')
    result = check_kernel('history-cross-second', MODULES, REUSED, 3, 0, receipt['source_sha256'])
    body = uncomment((PACKAGE / 'Normal/HistoryCrossChecks.lean').read_text())
    verify(len(re.findall(r'^example\b', body, re.M)) == 2 and not result['sources']['HistoryCrossChecks']['public'],
           'two anonymous supported-history tests')
    base = {'scope': 'HC1–4', 'base_main': receipt['base_main'], 'success': success, 'passed': True}
    audit = dict(base, failed_attempt=failure, changed_on_retry=changes, source_sha256=receipt['source_sha256'],
                 public_producers=3, public_regressions=0, anonymous_regressions=2,
                 lake_jobs=result['lake_jobs'], query_count=result['query_count'],
                 every_query_reports_all_three=result['every_query_reports_all_three'], reused=sorted(REUSED))
    write_json(logs / 'history-cross-audit.json', audit)
    write_json(logs / 'history-cross-source-scan.json', dict(base, anonymous_regressions=2, **result))
    print(json.dumps({k: audit[k] for k in ('lake_jobs', 'public_producers', 'anonymous_regressions',
                                           'query_count', 'every_query_reports_all_three', 'passed')}))


if __name__ == '__main__':
    main()
