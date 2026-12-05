#!/usr/bin/env python3
"""Verify the two real attempts for the smooth and symmetric physical errors."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from validate_frame_normal import read_json, verify, write_json
from validate_normal_consumers import sha, uncomment
from validate_smoothing_history import CONTROLS
from validate_supported_normal import PACKAGE, ROOT, check_archive, check_kernel

MODULES = ('SmoothPhysicalErrors', 'PhysicalErrorSymmetry', 'NormalForcingSymmetry', 'SmoothPhysicalErrorChecks')
REUSED = {'CriticalEmbedding.Reference.exists_smooth_height_gram', 'ContMDiff.sub_section',
          'ContMDiff.const_smul_section', 'CriticalEmbedding.NewBatch09.inImage_normal_strain_eq_of_tsupport',
          'CriticalEmbedding.NewBatch09.symmetricGram_swap_slots'}
TAGS = ('first', 'second')


def check_inputs(directory: Path, receipt: dict) -> None:
    snapshot = read_json(directory / 'source-snapshots.json')
    verify(snapshot['snapshotted_before_first_command'] and snapshot['project_input_count'] == 53,
           'pre-command archive ' + directory.name)
    saved = {v['source']: ROOT / v['snapshot'] for v in snapshot['sources']}
    todo = ['CriticalEmbedding', 'CriticalEmbedding.NewBatch09.Normal.' + MODULES[-1]]
    actual = {}
    while todo:
        name = todo.pop().replace('.', '/') + '.lean'
        if name in actual:
            continue
        path = saved.get(name, ROOT / name)
        actual[name] = sha(path)
        for line in uncomment(path.read_text()).splitlines():
            match = re.match(r'^\s*(?:(?:public|private)\s+)?import\s+(.*)', line)
            if match:
                todo.extend(m for m in match[1].split() if m == 'CriticalEmbedding' or m.startswith('CriticalEmbedding.'))
    verify(actual == receipt['project_source_sha256'] and len(actual) == 53, 'complete project imports')
    verify(set(receipt['control_sha256']) == CONTROLS and
           all(sha(ROOT / p) == h for p, h in receipt['control_sha256'].items()), 'three controls')


def plan_headers() -> dict[str, str]:
    plan = PACKAGE / 'SMOOTH_PHYSICAL_ERROR_PLAN.md'
    reg = read_json(PACKAGE / 'Logs/smooth-physical-error-registration.json')
    phase = read_json(PACKAGE / 'Logs/smooth-physical-error-phase1.json')
    verify(reg['plan_sha256'] == phase['plan_sha256'] == sha(plan) and reg['comment_id'] == 7447636146 and
           reg['production_authorized_after_comment'], 'registered original plan')
    expected = {f'CriticalEmbedding/NewBatch09/Normal/{m}.lean' for m in MODULES}
    verify(set(phase['production_paths_absent']) == expected and all(phase['production_paths_absent'].values())
           and phase['compilation_attempts'] == 0, 'all four paths absent before authorization')
    heads = {}
    for block in re.findall(r'```lean\n(.*?)\n```', plan.read_text(), re.S):
        for match in re.finditer(r'^(theorem\s+(\w+)\b.*?)(?=^theorem\s|^end CriticalEmbedding)',
                                 uncomment(block), re.M | re.S):
            heads[match[2]] = ' '.join(match[1].split())
    verify(len(heads) == 3, 'three registered declarations')
    return heads


def main() -> None:
    logs = PACKAGE / 'Logs'
    heads = plan_headers()
    receipts, attempts, sources, warnings = {}, {}, {}, {}
    for tag in TAGS:
        directory = logs / ('smooth-physical-error-' + tag)
        expected = [('lake', 0), *(('strict-' + n, 0) for n in MODULES)] if tag == 'second' else [('lake', 1)]
        receipt, attempts[tag] = check_archive(directory.name, MODULES, expected)
        receipts[tag] = receipt
        check_inputs(directory, receipt)
        sources[tag] = {n: (directory / 'sources' / (n + '.lean.txt')).read_text() for n in MODULES}
        matches = {m[2]: ' '.join(m[1].split()) for n in MODULES[:-1] for m in
                   re.finditer(r'^(theorem\s+(\w+)\b.*?)\s*:= by', uncomment(sources[tag][n]), re.M | re.S)}
        verify(matches == heads, 'original heads ' + tag)
        lake = (directory / 'lake.log').read_text()
        lines = [l for l in lake.splitlines() if l.startswith('warning: CriticalEmbedding/NewBatch09/')]
        verify(len(lines) == 11 and all('designed for use with the module system' in l for l in lines) and
               not any('/' + n + '.lean:' in l for n in MODULES for l in lines), 'previous module-format notices')
        warnings[tag] = lines
    first, second = (sources[t] for t in TAGS)
    for name in MODULES:
        expected = first[name]
        if name == 'PhysicalErrorSymmetry':
            expected = expected.replace('change (T x).toLinearMap₁₂.IsSymm',
                       'change LinearMap.BilinForm.IsSymm (T x).toLinearMap₁₂').replace(
                       '(show (g.inner x).toLinearMap₁₂.IsSymm from',
                       '(show LinearMap.BilinForm.IsSymm (g.inner x).toLinearMap₁₂ from')
        if name == MODULES[-1]:
            expected = expected.replace('⟨⟨hTs, hT⟩, ⟨fun x => ⟨fun v w => (hEs x).eq v w⟩, hErr⟩,',
                       '⟨⟨fun x => ⟨fun v w => (hTs x).eq v w⟩, hT⟩,\n    ⟨fun x => ⟨fun v w => (hEs x).eq v w⟩, hErr⟩,')
        verify(expected == second[name], 'exact retry in ' + name)
    failed = (logs / 'smooth-physical-error-first/lake.log').read_text()
    verify(re.findall(r'^error: CriticalEmbedding/NewBatch09/Normal/(\w+)\.lean:(\d+):', failed, re.M) ==
           [('PhysicalErrorSymmetry', '41'), ('PhysicalErrorSymmetry', '49')] and 'LinearMap.IsSymm.sub' in failed,
           'two real first-round errors confined to the producer')
    final = receipts['second']
    verify(receipts['first']['runner_sha256'] == final['runner_sha256'], 'same driver')
    result = check_kernel('smooth-physical-error-second', MODULES, REUSED, 3, 0, final['source_sha256'])
    directory = logs / 'smooth-physical-error-second'
    strict = (directory / ('strict-' + MODULES[-1] + '.log')).read_text()
    lake = (directory / 'lake.log').read_text()
    verify(len(re.findall(r'^example\b', uncomment(second[MODULES[-1]]), re.M)) == 3 and '⋯' not in strict
           and result['lake_jobs'] == 3895, 'three anonymous checks and complete printed types')
    for name in heads:
        first_type = re.search(r'^@' + name + r' : .*?(?=^@|^\x27|\Z)', strict, re.M | re.S)
        other = re.search(r'^info: CriticalEmbedding/NewBatch09/Normal/SmoothPhysicalErrorChecks.lean:\d+:0: (@'
                          + name + r' : .*?)(?=^info:|^⚠|^✔|^Build |\Z)', lake, re.M | re.S)
        verify(first_type and other and first_type[0].split() == other[1].split(), 'exact emitted type ' + name)
    base = {'scope': 'SE1–4', 'base_main': final['base_main'], 'success': attempts['second'], 'passed': True}
    audit = dict(base, failed_attempt=attempts['first'], source_sha256=final['source_sha256'],
                 exact_registered_headers={n: hashlib.sha256(h.encode()).hexdigest() for n, h in heads.items()},
                 project_inputs_each_attempt=53, control_sha256=final['control_sha256'], archived_processes=6,
                 pre_command_sources=8, public_producers=3, public_regressions=0, anonymous_regressions=3,
                 lake_jobs=result['lake_jobs'], query_count=result['query_count'], reused=sorted(REUSED),
                 prior_module_warnings=warnings,
                 exact_axiom_sets={row['name']: row['axioms'] for row in result['strict_and_lake_queries']})
    write_json(logs / 'smooth-physical-error-audit.json', audit)
    write_json(logs / 'smooth-physical-error-source-scan.json', dict(base, anonymous_regressions=3, **result))
    print(json.dumps({k: audit[k] for k in ('archived_processes', 'public_producers', 'anonymous_regressions',
                                           'lake_jobs', 'query_count', 'passed')}))


if __name__ == '__main__':
    main()
