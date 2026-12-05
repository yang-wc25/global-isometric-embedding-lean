#!/usr/bin/env python3
"""Recheck the archived position, velocity and self-Gram scope without compiling."""
from __future__ import annotations

import json
import re

from validate_frame_normal import verify, write_json
from validate_normal_consumers import uncomment
from validate_supported_normal import PACKAGE, check_archive, check_kernel


MODULES = ('FramePositionBudget', 'VelocitySelfGramBudget', 'InImagePositionBudgets',
           'InImageVelocityBudgets', 'PositionVelocityChecks')
REUSED = {'CriticalEmbedding.Installation.NativeAccelerationJets.JetBudget.bilinear',
          'norm_iteratedFDeriv_fderiv', 'CriticalEmbedding.NewBatch09.inImageNormalCoefficient_weightedJetBound',
          'CriticalEmbedding.NewBatch09.norm_orderedGram_le_one'}


def main() -> None:
    first, failure = check_archive('position-first', MODULES, [('lake', 1)])
    receipt, success = check_archive('position-second', MODULES,
                                     [('lake', 0), *(('strict-' + n, 0) for n in MODULES)])
    differences = [n for n in MODULES if first['source_sha256'][n] != receipt['source_sha256'][n]]
    verify(differences == ['FramePositionBudget'], 'retry source changes')
    verify('FramePositionBudget.lean:47:35: Application type mismatch' in
           (PACKAGE / 'Logs/position-first/lake.log').read_text(), 'original failure diagnostic')
    result = check_kernel('position-second', MODULES, REUSED, 5, 0, receipt['source_sha256'])
    code = uncomment((PACKAGE / 'Normal/PositionVelocityChecks.lean').read_text())
    verify(len(re.findall(r'^example\b', code, re.M)) == 2 and not result['sources']['PositionVelocityChecks']['public'],
           'two anonymous regressions')
    base = {'scope': 'PB1–5', 'base_main': receipt['base_main'], 'success': success, 'passed': True}
    audit = dict(base, failed_attempt=failure, source_sha256=receipt['source_sha256'], changed_on_retry=differences,
                 public_producers=5, public_regressions=0, anonymous_regressions=2, query_count=result['query_count'],
                 lake_jobs=result['lake_jobs'], every_query_reports_all_three=result['every_query_reports_all_three'],
                 reused=sorted(REUSED))
    write_json(PACKAGE / 'Logs/position-audit.json', audit)
    write_json(PACKAGE / 'Logs/position-source-scan.json', dict(base, anonymous_regressions=2, **result))
    print(json.dumps({k: audit[k] for k in ('lake_jobs', 'public_producers', 'anonymous_regressions',
                                           'query_count', 'every_query_reports_all_three', 'passed')}))


if __name__ == '__main__':
    main()
