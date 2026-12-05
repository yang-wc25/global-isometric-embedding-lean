#!/usr/bin/env python3
"""Verify the physical tensor and residual-germ interfaces and three kernel attempts."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from validate_frame_normal import read_json, verify, write_json
from validate_normal_consumers import sha, uncomment
from validate_smoothing_history import CONTROLS
from validate_supported_normal import PACKAGE, ROOT, check_archive, check_kernel


MODULES = ('PhysicalTensorSupport', 'PhysicalTensorExtension', 'PhysicalResidualGerms',
           'SupportedPhysicalResidual', 'PhysicalTensorChecks')
REUSED = {'CriticalEmbedding.Convergence.Smoothing.maximalTensorCoordinates_reconstruct_self',
          'CriticalEmbedding.Convergence.Smoothing.chartTensorField_eq_maximalCoordinates',
          'CriticalEmbedding.Convergence.Smoothing.maximalTensorReconstruct_contMDiffOn',
          'Filter.EventuallyEq.mfderiv_eq', 'notMem_tsupport_iff_eventuallyEq'}
TAGS = ('first', 'second', 'third')


def check_inputs(directory: Path, receipt: dict) -> None:
    snapshots = read_json(directory / 'source-snapshots.json')
    saved = {v['source']: ROOT / v['snapshot'] for v in snapshots['sources']}
    verify(snapshots['project_input_count'] == 29 and snapshots['snapshotted_before_first_command'],
           'pre-command snapshot ' + directory.name)
    inputs: dict[str, str] = {}
    todo = ['CriticalEmbedding', 'CriticalEmbedding.NewBatch09.Normal.PhysicalTensorChecks']
    while todo:
        name = todo.pop().replace('.', '/') + '.lean'
        if name in inputs:
            continue
        path = saved.get(name, ROOT / name)
        inputs[name] = sha(path)
        for line in uncomment(path.read_text()).splitlines():
            imports = re.match(r'^\s*(?:(?:public|private)\s+)?import\s+(.*)', line)
            if imports:
                todo.extend(m for m in imports[1].split() if m == 'CriticalEmbedding' or m.startswith('CriticalEmbedding.'))
    verify(len(inputs) == 29 and inputs == receipt['project_source_sha256'], 'recursive project inputs ' + directory.name)
    verify(set(receipt['control_sha256']) == CONTROLS and
           all(sha(ROOT / n) == v for n, v in receipt['control_sha256'].items()), 'three controls')


def parse_plan_headers() -> dict[str, str]:
    plan = (PACKAGE / 'PHYSICAL_TENSOR_PLAN.md').read_text()
    registration = read_json(PACKAGE / 'Logs/physical-tensor-registration.json')
    verify(sha(PACKAGE / 'PHYSICAL_TENSOR_PLAN.md') == registration['plan_sha256'] and
           registration['comment_id'] == 7447131962 and registration['production_authorized_after_comment'],
           'original registration')
    heads: dict[str, str] = {}
    for block in re.findall(r'```lean\n(.*?)\n```', plan, re.S):
        for m in re.finditer(r'^(theorem\s+(\w+)\b.*?)(?=^theorem\s|^end CriticalEmbedding)', uncomment(block),
                             re.M | re.S):
            heads[m[2]] = ' '.join(m[1].split())
    verify(len(heads) == 5, 'five registered public heads')
    return heads


def main() -> None:
    logs = PACKAGE / 'Logs'
    plans = parse_plan_headers()
    head_digests: dict[str, dict[str, str]] = {}
    all_sources: dict[str, dict[str, str]] = {}
    outcomes: dict[str, dict] = {}
    receipts: dict[str, dict] = {}
    for tag in TAGS:
        directory = logs / ('physical-tensor-' + tag)
        expected = [('lake', 0), *(('strict-' + n, 0) for n in MODULES)] if tag == 'third' else [('lake', 1)]
        receipt, result = check_archive(directory.name, MODULES, expected)
        outcomes[tag], receipts[tag] = result, receipt
        check_inputs(directory, receipt)
        sources = {m: (directory / 'sources' / (m + '.lean.txt')).read_text() for m in MODULES}
        all_sources[tag] = sources
        found = set()
        for module, txt in sources.items():
            if module == MODULES[-1]:
                continue
            for m in re.finditer(r'^(theorem\s+(\w+)\b.*?)\s*:= by', uncomment(txt), re.M | re.S):
                old = plans[m[2]]
                new = old.replace('(IM.prod', '((IM).prod') if m[2] == 'chartSourceTensor_contMDiff_of_support_buffer' else old
                verify((old != new) == (m[2] == 'chartSourceTensor_contMDiff_of_support_buffer'),
                       'single registered model-product fix')
                verify(' '.join(m[1].split()) == (old if tag == 'first' else new), m[2] + ' full declaration ' + tag)
                head_digests[m[2]] = {k: hashlib.sha256(v.encode()).hexdigest() for k, v in [('original', old), ('current', new)]}
                found.add(m[2])
        verify(found == plans.keys(), 'all headers read ' + tag)
    verify(len({r['runner_sha256'] for r in receipts.values()}) == 1, 'same actual driver')
    first, second, third = (all_sources[t] for t in TAGS)
    for module in MODULES:
        expected_fix = first[module]
        if module in MODULES[:2]:
            expected_fix = expected_fix.replace('if_pos', 'ite_eq_left').replace('if_neg', 'ite_eq_right')
        if module == 'PhysicalTensorExtension':
            expected_fix = expected_fix.replace('IM.prod', '(IM).prod')
        verify(second[module] == expected_fix, 'exact first retry ' + module)
        checks_fix = second[module]
        if module == MODULES[-1]:
            checks_fix = checks_fix.replace('let p := PiLp.proj', 'let p : Fin 2 → E 2 →L[ℝ] ℝ := PiLp.proj')
            checks_fix = checks_fix.replace('simpa using hd', 'simp at hd').replace('simp [Real.inner_apply]', 'simp')
        verify(third[module] == checks_fix, 'exact second retry ' + module)
    first_log = (logs / 'physical-tensor-first/lake.log').read_text()
    second_log = (logs / 'physical-tensor-second/lake.log').read_text()
    verify(first_log.count("Unknown identifier `«IM».prod`") == 2, 'original syntax errors')
    verify('PhysicalTensorChecks.lean:23:37' in second_log and 'HSub' in second_log and
           'PhysicalTensorChecks.lean:48:4' in second_log and 'PhysicalTensorChecks.lean:50:12' in second_log,
           'actual operator error and linter locations')
    final = receipts['third']
    result = check_kernel('physical-tensor-third', MODULES, REUSED, 5, 0, final['source_sha256'])
    verify(len(re.findall(r'^example\b', uncomment(third[MODULES[-1]]), re.M)) == 2 and
           '⋯' not in (logs / 'physical-tensor-third/strict-PhysicalTensorChecks.log').read_text(),
           'two anonymous boundaries and deep types')
    base = {'scope': 'TL1–5', 'base_main': final['base_main'], 'success': outcomes['third'], 'passed': True}
    audit = dict(base, failed_attempts={k: outcomes[k] for k in TAGS[:-1]}, source_sha256=final['source_sha256'],
                 project_inputs_each_attempt=29, control_sha256=final['control_sha256'], registered_headers=head_digests,
                 archived_processes=8, pre_command_sources=15, public_producers=5, public_regressions=0,
                 anonymous_regressions=2, lake_jobs=result['lake_jobs'], query_count=result['query_count'],
                 reused=sorted(REUSED), exact_axiom_sets={r['name']: r['axioms'] for r in result['strict_and_lake_queries']})
    write_json(logs / 'physical-tensor-audit.json', audit)
    write_json(logs / 'physical-tensor-source-scan.json', dict(base, anonymous_regressions=2, **result))
    print(json.dumps({k: audit[k] for k in ('archived_processes', 'public_producers', 'anonymous_regressions',
                                           'lake_jobs', 'query_count', 'passed')}))


if __name__ == '__main__':
    main()
