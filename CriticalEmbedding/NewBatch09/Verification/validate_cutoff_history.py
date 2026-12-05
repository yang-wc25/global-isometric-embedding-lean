#!/usr/bin/env python3
"""Compare the cutoff theorem headers, imports, saved build inputs and native reports."""
from __future__ import annotations

import hashlib
import json
import re

from validate_frame_normal import read_json, verify, write_json
from validate_normal_consumers import sha, uncomment
from validate_smoothing_history import CONTROLS
from validate_supported_normal import PACKAGE, ROOT, check_archive, check_kernel


MODULES = ('ClosedObservationCutoff', 'CutoffHistoryEndpoints', 'CutoffSmoothingHistory',
           'ComparisonGermInvariance', 'CutoffHistoryChecks')
REUSED = {'exists_contMDiffMap_zero_one_nhds_of_isClosed',
          'CriticalEmbedding.Convergence.Smoothing.cutoffCoordinateInput_contDiff',
          'CriticalEmbedding.Convergence.Smoothing.chartSmoothing_contMDiff',
          'CriticalEmbedding.NewBatch09.inImageNormalCoefficient_eq_zero_of_forcing_eq_zero'}


def main() -> None:
    tag = 'cutoff-history-first'
    directory = PACKAGE / 'Logs' / tag
    receipt, success = check_archive(tag, MODULES, [('lake', 0), *(('strict-' + name, 0) for name in MODULES)])
    snapshot = read_json(directory / 'source-snapshots.json')
    verify(snapshot['snapshotted_before_first_command'] and snapshot['project_input_count'] == 65,
           'pre-command snapshot inventory')
    saved = {record['source']: ROOT / record['snapshot'] for record in snapshot['sources']}
    hashes: dict[str, str] = {}
    todo = ['CriticalEmbedding', 'CriticalEmbedding.NewBatch09.Normal.CutoffHistoryChecks']
    while todo:
        module = todo.pop()
        name = module.replace('.', '/') + '.lean'
        if name in hashes:
            continue
        source = saved.get(name, ROOT / name)
        hashes[name] = sha(source)
        for line in uncomment(source.read_text()).splitlines():
            clause = re.match(r'^\s*(?:(?:public|private)\s+)?import\s+(.*)', line)
            if clause:
                todo.extend(m for m in clause[1].split() if m == 'CriticalEmbedding' or m.startswith('CriticalEmbedding.'))
    verify(len(hashes) == 65 and hashes == receipt['project_source_sha256'], 'recursive project imports')
    verify(set(receipt['control_sha256']) == CONTROLS and
           all(sha(ROOT / n) == digest for n, digest in receipt['control_sha256'].items()), 'three build controls')
    registration = read_json(PACKAGE / 'Logs/cutoff-history-registration.json')
    plan = PACKAGE / 'CUTOFF_HISTORY_PLAN.md'
    verify(sha(plan) == registration['plan_sha256'] and registration['issue_comment'] == 7446351147 and
           registration['registration_precedes_production'], 'original registered graph')
    signatures: dict[str, str] = {}
    for module in MODULES[:-1]:
        code = uncomment((PACKAGE / 'Normal' / (module + '.lean')).read_text())
        head = re.search(r'^(theorem\s+(\w+)\b.*?)\s*:= by', code, re.M | re.S)
        verify(head is not None, 'producer source header ' + module)
        formal, theorem = head.groups()
        planned = re.search('^theorem ' + re.escape(theorem) + r'\b.*?(?=\n\s*end CriticalEmbedding|\n```)',
                            plan.read_text(), re.M | re.S)
        verify(planned is not None and formal.split() == planned[0].split(), 'full registered header ' + theorem)
        signatures[theorem] = hashlib.sha256(' '.join(formal.split()).encode()).hexdigest()
    result = check_kernel(tag, MODULES, REUSED, 4, 0, receipt['source_sha256'])
    consumer = uncomment((PACKAGE / 'Normal/CutoffHistoryChecks.lean').read_text())
    verify(len(re.findall(r'^example\b', consumer, re.M)) == 2 and not result['sources'][MODULES[-1]]['public'],
           'two anonymous regressions')
    base = {'scope': 'CF1–5', 'base_main': receipt['base_main'], 'success': success, 'passed': True}
    audit = dict(base, failed_attempts=[], project_import_files=65, control_sha256=receipt['control_sha256'],
                 source_sha256=receipt['source_sha256'], pre_command_snapshots=True,
                 exact_registered_headers=signatures, public_producers=4, public_regressions=0, anonymous_regressions=2,
                 lake_jobs=result['lake_jobs'], query_count=result['query_count'],
                 every_query_reports_all_three=result['every_query_reports_all_three'], reused=sorted(REUSED))
    write_json(PACKAGE / 'Logs/cutoff-history-audit.json', audit)
    write_json(PACKAGE / 'Logs/cutoff-history-source-scan.json', dict(base, anonymous_regressions=2, **result))
    print(json.dumps({k: audit[k] for k in ('lake_jobs', 'public_producers', 'anonymous_regressions',
                                           'query_count', 'every_query_reports_all_three', 'passed')}))


if __name__ == '__main__':
    main()
