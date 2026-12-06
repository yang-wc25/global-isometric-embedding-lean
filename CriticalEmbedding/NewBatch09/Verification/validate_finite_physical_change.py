#!/usr/bin/env python3
"""Check the finite-batch statement, its three source histories and the real Lean gates."""
import difflib
import hashlib
import json
import re

from validate_frame_normal import read_json, verify, write_json
from validate_normal_consumers import sha, uncomment
from validate_physical_observation import closure
from validate_smoothing_history import CONTROLS
from validate_supported_normal import PACKAGE, ROOT, check_archive, check_kernel

MODULES = ('FinitePhysicalChange', 'FinitePhysicalChangeChecks')
REUSED = {'GlobalEmbedding.Offline.inducedMetric_actual_update', 'GlobalEmbedding.Offline.metricCrossTerm_sub_left',
          'GlobalEmbedding.Offline.inducedMetric_const_rescale'}
TAGS = ('first', 'second', 'third')
SCOPE = 'finite-physical-change'
PUBLIC = 'originalResidual_range_update_eq_sum_sub_cross'


def changes(before, after):
    a, b = before.splitlines(), after.splitlines()
    return [(i + 1, j, k + 1, l) for op, i, j, k, l in
            difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes() if op != 'equal']


def main():
    logs = PACKAGE / 'Logs'
    plan = PACKAGE / 'FINITE_PHYSICAL_CHANGE_PLAN.md'
    phase = read_json(logs / (SCOPE + '-phase1.json'))
    reg = read_json(logs / (SCOPE + '-registration.json'))
    verify(sha(plan) == reg['plan_sha256'] == phase['plan_sha256'] and reg['comment_id'] == 7448018638 and
           reg['production_authorized_after_comment'] and phase['compilation_attempts'] == 0 and
           phase['production_paths_absent'] == {'CriticalEmbedding/NewBatch09/Normal/' + m + '.lean': True for m in MODULES},
           'complete preimplementation registration')
    plan_head = re.search(r'^(theorem ' + PUBLIC + r'\b.*?)(?=^end CriticalEmbedding)', uncomment(plan.read_text()), re.M | re.S)
    verify(plan_head is not None, 'registered source header')
    head = ' '.join(plan_head[1].split())
    receipts, attempts, source, warnings = {}, {}, {}, {}
    for tag in TAGS:
        directory = logs / (SCOPE + '-' + tag)
        expected = [('lake', 0), *(('strict-' + n, 0) for n in MODULES)] if tag == 'third' else [('lake', 1)]
        r, attempts[tag] = check_archive(directory.name, MODULES, expected)
        receipts[tag] = r
        snapshot = read_json(directory / 'source-snapshots.json')
        saved = {e['source']: ROOT / e['snapshot'] for e in snapshot['sources']}
        project = closure(saved, ['CriticalEmbedding', 'CriticalEmbedding.NewBatch09.Normal.' + MODULES[-1]])
        verify(snapshot['snapshotted_before_first_command'] and snapshot['project_input_count'] == len(project) == 5 and
               project == r['project_source_sha256'] and set(r['control_sha256']) == CONTROLS and
               all(sha(ROOT / p) == h for p, h in r['control_sha256'].items()), 'inputs ' + tag)
        source[tag] = [(directory / 'sources' / (n + '.lean.txt')).read_text() for n in MODULES]
        h = re.search(r'^(theorem ' + PUBLIC + r'\b.*?)\s*:= by', uncomment(source[tag][0]), re.M | re.S)
        verify(h and ' '.join(h[1].split()) == head, 'exact public head ' + tag)
        lake = (directory / 'lake.log').read_text()
        warnings[tag] = [line for line in lake.splitlines() if line.startswith('warning: CriticalEmbedding/NewBatch09/')]
        errors = re.findall(r'^error: CriticalEmbedding/NewBatch09/Normal/(\w+)\.lean:(\d+):(\d+):', lake, re.M)
        if tag == 'first':
            verify(errors == [(MODULES[0], i, j) for i, j in [('34','26'),('34','9'),('46','4'),('82','6'),('101','9')]],
                   'five diagnostics in four first producer proof locations')
        elif tag == 'second':
            verify(errors == [(MODULES[1],'51','8')] and 'TangentSpace 𝓘(ℝ, E 1) 0' in lake and
                   len(warnings[tag]) == 2 and all('section variable(s) unused' in w for w in warnings[tag]),
                   'second source mismatch and two private warnings')
    verify(not warnings['first'] and not warnings['third'] and
           len({rc['runner_sha256'] for rc in receipts.values()}) == 1 and
           receipts['third']['runner_sha256'] == sha(PACKAGE / 'Verification/verify_finite_physical_change.py'),
           'final warning status and archived driver')
    original, middle, final = (source[t] for t in TAGS)
    first_diff = [changes(original[i], middle[i]) for i in (0,1)]
    last_diff = [changes(middle[i], final[i]) for i in (0,1)]
    verify(first_diff[0] == [(34,34,34,41), (46,46,53,59), (82,83,95,103), (101,101,121,126)] and
           len(first_diff[1]) == 1 and 'exact sub_self _' in middle[1] and
           middle[1].split('/-- Both zero-amplitude')[0] == original[1].split('/-- Both zero-amplitude')[0],
           'exact producer proof repairs and preventive empty/zero regression')
    verify(middle[0] == final[0].replace('omit [IsManifold IM ∞ M] in\n','') and
           final[0].count('omit [IsManifold IM ∞ M] in\n') == 2 and
           middle[1].split('  have hunit')[0] == final[1].split('  have hunit')[0] and
           middle[1].split('  have hR (s : ℝ)')[1] == final[1].split('  have hR (s : ℝ)')[1] and
           'DFunLike.congr_fun hd vt' in final[1], 'only the two private binders and real tangent-slot calculation changed')
    r = receipts['third']
    scan = check_kernel(SCOPE + '-third', MODULES, REUSED, 1, 0, r['source_sha256'])
    cd = logs / (SCOPE + '-third')
    strict = (cd / ('strict-' + MODULES[-1] + '.log')).read_text()
    lake = (cd / 'lake.log').read_text()
    first = re.search(r'^@' + PUBLIC + r' : .*?(?=^\x27|\Z)', strict, re.M | re.S)
    other = re.search(r'^info: CriticalEmbedding/NewBatch09/Normal/FinitePhysicalChangeChecks.lean:\d+:0: (@' +
                      PUBLIC + r' : .*?)(?=^info:)', lake, re.M | re.S)
    verify(first and other and first[0].split() == other[1].split() and '⋯' not in first[0] and
           len(re.findall(r'^example\b', uncomment(final[1]), re.M)) == 3, 'identical complete native type and three consumers')
    base = dict(scope='FB1–2', base_main=r['base_main'], success=attempts['third'], passed=True)
    report = dict(base, failed_attempts={t:attempts[t] for t in TAGS[:-1]}, source_sha256=r['source_sha256'],
                  control_sha256=r['control_sha256'], local_project_inputs_each_attempt=5,
                  public_producers=1, anonymous_regressions=3, source_snapshots=6, archived_runners=3, actual_processes=5,
                  exact_registered_header_sha256=hashlib.sha256(head.encode()).hexdigest(), lake_jobs=scan['lake_jobs'],
                  query_count=scan['query_count'], exact_axiom_sets={v['name']:v['axioms'] for v in scan['strict_and_lake_queries']},
                  module_warnings=warnings, source_changes={'first_to_second':first_diff,'second_to_third':last_diff})
    write_json(logs / (SCOPE + '-audit.json'), report)
    write_json(logs / (SCOPE + '-source-scan.json'), dict(base, anonymous_regressions=3, **scan))
    print(json.dumps({k:report[k] for k in ('passed','public_producers','anonymous_regressions','query_count','actual_processes','lake_jobs')}))


if __name__ == '__main__':
    main()
