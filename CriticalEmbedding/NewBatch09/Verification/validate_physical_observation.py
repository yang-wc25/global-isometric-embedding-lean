#!/usr/bin/env python3
"""Reconcile all three attempts, including the two earlier successful producer gates."""
import hashlib
import json
import re

from validate_frame_normal import read_json, verify, write_json
from validate_normal_consumers import DECLARATION, FORBIDDEN, RESULT, STANDARD, axiom_set, sha, uncomment
from validate_smoothing_history import CONTROLS
from validate_supported_normal import PACKAGE, ROOT, check_archive, full_name

MODULES = ('PhysicalOverlapBudget', 'SupportedObservationBudget', 'PhysicalObservationChecks')
REUSED = {'CriticalEmbedding.Convergence.Smoothing.maximalTensorCoordinates_transition',
          'CriticalEmbedding.Convergence.Smoothing.bilinearPullback_jet_le',
          'CriticalEmbedding.Convergence.Smoothing.tensorAtlasSum_le',
          'CriticalEmbedding.NewBatch09.chartTensorField_eventuallyEq_zero_off_carrier'}
TAGS = ('first', 'second', 'fourth')
LOGS = PACKAGE / 'Logs'
PREFIX = 'CriticalEmbedding/NewBatch09/Normal/'


def archive_path(tag):
    return LOGS / ('physical-observation-' + tag)


def closure(saved, modules):
    pending = list(modules)
    files = {}
    while pending:
        path = pending.pop().replace('.', '/') + '.lean'
        if path in files:
            continue
        source = saved.get(path, ROOT / path)
        files[path] = sha(source)
        for imports in re.findall(r'^\s*(?:(?:public|private)\s+)?import\s+([^\n]+)',
                                  uncomment(source.read_text()), re.M):
            pending.extend(n for n in imports.split() if n == 'CriticalEmbedding' or n.startswith('CriticalEmbedding.'))
    return files


def plan_headers():
    reg = read_json(LOGS / 'physical-observation-registration.json')
    phase = read_json(LOGS / 'physical-observation-phase1.json')
    plan = PACKAGE / 'PHYSICAL_OBSERVATION_PLAN.md'
    verify(reg['comment_id'] == 7447789408 and reg['production_authorized_after_comment'] and
           reg['plan_sha256'] == phase['plan_sha256'] == sha(plan), 'plan and Issue registration')
    verify(phase['compilation_attempts'] == 0 and
           phase['production_paths_absent'] == {PREFIX + m + '.lean': True for m in MODULES},
           'three paths absent before registration')
    heads = {}
    fence = chr(96) * 3
    for block in re.findall(fence + r'lean\n(.*?)\n' + fence, plan.read_text(), re.S):
        match = re.search(r'^(theorem\s+(\w+)\b.*?)(?=^end CriticalEmbedding)', uncomment(block), re.M | re.S)
        if match:
            heads[match[2]] = ' '.join(match[1].split())
    verify(len(heads) == 2, 'two original heads')
    return heads


def read_archive(tag, expected, heads):
    d = archive_path(tag)
    r, summary = check_archive(d.name, MODULES, expected)
    snap = read_json(d / 'source-snapshots.json')
    saved = {v['source']: ROOT / v['snapshot'] for v in snap['sources']}
    verify(snap['snapshotted_before_first_command'] and snap['project_input_count'] == 43,
           'sources and runner saved before first command')
    combined = closure(saved, ['CriticalEmbedding', 'CriticalEmbedding.NewBatch09.Normal.' + MODULES[-1]])
    verify(len(combined) == 43 and combined == r['project_source_sha256'] and set(r['control_sha256']) == CONTROLS and
           all(sha(ROOT / p) == h for p, h in r['control_sha256'].items()), 'all actual imports and controls ' + tag)
    code = {n: saved[PREFIX + n + '.lean'].read_text() for n in MODULES}
    real_heads = {m[2]: ' '.join(m[1].split()) for n in MODULES[:-1] for m in
                  re.finditer(r'^(theorem\s+(\w+)\b.*?)\s*:= by', uncomment(code[n]), re.M | re.S)}
    verify(heads == real_heads, 'both exact heads in ' + tag)
    return r, summary, saved, code


def verify_printouts(heads, final, producer_gate):
    consumer = MODULES[-1]
    strict = (archive_path('fourth') / ('strict-' + consumer + '.log')).read_text()
    lake = (archive_path('fourth') / 'lake.log').read_text()
    jobs = re.findall(r'^Build completed successfully \((\d+) jobs\)\.', lake, re.M)
    verify(len(jobs) == 1 and '⋯' not in strict, 'final Lake and full types')
    loc = re.escape(PREFIX + consumer + '.lean')
    native = [(name, sorted(axiom_set(items))) for name, items in re.findall('^' + RESULT, strict, re.M)]
    lake_queries = [(int(line), name, sorted(axiom_set(items)))
                    for line, name, items in re.findall(r'^info: ' + loc + r':(\d+):0: ' + RESULT, lake, re.M)]
    rows = {}
    public = []
    for module in MODULES:
        file = PACKAGE / 'Normal' / (module + '.lean')
        src = uncomment(file.read_text())
        dec = [full_name(name) for name in DECLARATION.findall(src)]
        verify(sha(file) == final['source_sha256'][module] and not FORBIDDEN.search(src), 'final clean source ' + module)
        rows[module] = dict(public=dec, forbidden=[], sha256=sha(file))
        public.extend(dec)
        if module != consumer:
            raw = (archive_path('second') / ('strict-' + module + '.log')).read_text()
            verify(not re.search(r'\bsorryAx\b|(?:^|: )(?:warning|error):', raw, re.M) and
                   not re.search(r'^\s*#(?:check|print)\b', src, re.M), 'successful strict producer ' + module)
            rows[module]['strict_process'] = producer_gate[module]
    src = uncomment((PACKAGE / 'Normal' / (consumer + '.lean')).read_text())
    queries = [(i, full_name(m[1])) for i, line in enumerate(src.splitlines(), 1)
               if (m := re.fullmatch(r'\s*#print axioms\s+([\w.]+)\s*', line))]
    verify(len(queries) == len(native) == len(lake_queries) == 6 and len(set(public)) == len(public) == 2 and
           {(i, n) for i, n, _ in lake_queries} == set(queries) and
           [n for _, n in queries] == [n for n, _ in native] and [(n, a) for _, n, a in lake_queries] == native and
           {v for _, v in queries} == set(public) | REUSED and all(set(a) <= STANDARD for _, a in native),
           'six exact source, strict and Lake axiom queries')
    names = re.findall(r'^#check @([\w.]+)\s*$', src, re.M)
    verify(names == list(heads) and len(names) == 2 and len(re.findall(r'^example\b', src, re.M)) == 2,
           'both complete native heads and both anonymous examples')
    for name in names:
        a = re.search(r'^@' + name + r' : .*?(?=^@|^\x27|\Z)', strict, re.M | re.S)
        b = re.search(r'^info: ' + loc + r':\d+:0: (@' + name + r' : .*?)(?=^info:|^⚠|^✔|^Build |\Z)',
                      lake, re.M | re.S)
        verify(a and b and a[0].split() == b[1].split(), 'identical native full printout ' + name)
    return dict(sources=rows, signature_checks=[full_name(n) for n in names],
                strict_and_lake_queries=[dict(line=i, name=n, axioms=a) for i, n, a in lake_queries],
                public_declaration_count=len(public), query_count=len(native), reused=sorted(REUSED),
                lake_jobs=int(jobs[0]), every_query_reports_all_three=all(set(a) == STANDARD for _, a in native))


def main():
    heads = plan_headers()
    exp = [[('lake', 1)], [('lake', 0), *(('strict-' + n, 0) for n in MODULES[:-1]),
                           ('strict-' + MODULES[-1], 1)], [('lake', 0), ('strict-' + MODULES[-1], 0)]]
    receipts, attempts, saved, sources = {}, {}, {}, {}
    for tag, expected in zip(TAGS, exp):
        receipts[tag], attempts[tag], saved[tag], sources[tag] = read_archive(tag, expected, heads)
    first, second, fourth = (sources[t] for t in TAGS)
    check = MODULES[-1]
    orig = ('    have h := ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 3).const_add 1\n'
            '    norm_num at h\n    exact h')
    new = '    convert ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 3).const_add 1 using 1 <;> norm_num'
    verify(first[check].count(orig) == 1 and first[check].replace(orig, new) == second[check] and
           second[check].count(new) == 1 and second[check].replace(new, new.replace(' <;>', ';')) == fourth[check],
           'exact first and second consumer repairs')
    old_lake = (archive_path('first') / 'lake.log').read_text()
    bad_strict = (archive_path('second') / ('strict-' + check + '.log')).read_text()
    verify(re.findall(r'^error: ' + re.escape(PREFIX) + r'(\w+\.lean:\d+:\d+):', old_lake, re.M) ==
           [check + '.lean:66:4'] and 'HasDerivAt (fun x => 3 * x ^ 2) 6 1' in old_lake and
           'HasDerivAt (fun z => 1 + 3 * z ^ 2) 6 1' in old_lake, 'first source mismatch')
    verify('PhysicalObservationChecks.lean:64:73: error: Unused tactic linter' in bad_strict,
           'second strict actual linter failure')
    final = receipts['fourth']
    previous = receipts['second']
    d = archive_path('third')
    guard = read_json(d / 'preflight-failure.json')
    snaps = read_json(d / 'source-snapshots.json')
    verify(guard['exit_code'] == 1 and guard['actual_lean_processes'] == 0 and not guard['lock_acquired']
           and not guard['compiler_receipt_written'] and not (d / 'receipts.json').exists()
           and not list(d.glob('*.log')), 'precommand guard recorded before compilation')
    verify(guard['old_consumer_sha256'] == previous['source_sha256'][check] and
           guard['new_consumer_sha256'] == final['source_sha256'][check] and
           guard['exact_old_fragment'] == 'using 1 <;> norm_num' and guard['exact_new_fragment'] == 'using 1; norm_num',
           'diagnosed byte-transform spacing')
    verify(snaps['snapshotted_before_first_command'] and snaps['project_input_count'] == 43 and
           snaps['runner_sha256'] == sha(d / 'runner.py') and len(snaps['sources']) == 3 and
           all(sha(ROOT / x['snapshot']) == final['project_source_sha256'][x['source']] == x['sha256']
               for x in snaps['sources']), 'precommand guard source and runner snapshots')
    guard = dict(guard, raw_sha256=sha(d / 'preflight-failure.json'),
                 runner_sha256=sha(d / 'runner.py'), snapshot_sha256=sha(d / 'source-snapshots.json'))
    verify(final['reused_strict_producer_records'] == [v for v in previous['records']
           if v['name'] in {'strict-' + m for m in MODULES[:-1]}] and
           final['reused_receipt_sha256'] == sha(archive_path('second') / 'receipts.json') and
           ROOT / final['reused_receipt'] == archive_path('second') / 'receipts.json', 'exact earlier strict receipts')
    verify(final['control_sha256'] == previous['control_sha256'] and
           {k for k, v in final['project_source_sha256'].items() if previous['project_source_sha256'].get(k) != v} ==
           {PREFIX + check + '.lean'}, 'only the consumer changes between final two attempts')
    producer_gate = {}
    for module in MODULES[:-1]:
        verify(first[module] == second[module] == fourth[module], 'unchanged producer ' + module)
        subset = closure(saved['second'], ['CriticalEmbedding.NewBatch09.Normal.' + module])
        verify(subset == closure(saved['fourth'], ['CriticalEmbedding.NewBatch09.Normal.' + module]) and
               all(final['project_source_sha256'][k] == v for k, v in subset.items()), 'reused producer closure')
        producer_gate[module] = dict(attempt='second', dependencies=len(subset), source_sha256=final['source_sha256'][module],
                                     **attempts['second']['processes']['strict-' + module])
    verify(receipts['first']['runner_sha256'] == previous['runner_sha256'] and
           previous['runner_sha256'] == sha(PACKAGE / 'Verification/verify_physical_observation.py') and
           final['runner_sha256'] == sha(PACKAGE / 'Verification/verify_physical_observation_consumer.py'),
           'actual complete and consumer-only drivers')
    result = verify_printouts(heads, final, producer_gate)
    warnings = {tag: [l for l in (archive_path(tag) / 'lake.log').read_text().splitlines()
                      if l.startswith('warning: CriticalEmbedding/NewBatch09/')] for tag in TAGS}
    verify(not warnings['first'] and not warnings['fourth'] and len(warnings['second']) == 2 and
           all('PhysicalObservationChecks.lean:64:73:' in l for l in warnings['second']), 'recorded consumer warnings')
    audit = dict(scope='TO1–3', base_main=final['base_main'], passed=True, attempts=attempts,
                 successful_producer_gates=producer_gate, successful_lake_and_consumer=attempts['fourth'],
                 exact_registered_headers={n: hashlib.sha256(h.encode()).hexdigest() for n, h in heads.items()},
                 project_inputs_each_attempt=43, control_sha256=final['control_sha256'], archived_processes=7,
                 pre_command_sources=12, archived_runners=4, precommand_failure=guard, public_producers=2, anonymous_regressions=2, source_sha256=final['source_sha256'],
                 query_count=result['query_count'], exact_axiom_sets={v['name']: v['axioms'] for v in result['strict_and_lake_queries']},
                 lake_jobs=result['lake_jobs'], prior_module_warnings=warnings)
    write_json(LOGS / 'physical-observation-audit.json', audit)
    write_json(LOGS / 'physical-observation-source-scan.json', dict(scope='TO1–3', passed=True, **result))
    print(json.dumps({k: audit[k] for k in ('passed', 'archived_processes', 'public_producers', 'anonymous_regressions', 'query_count', 'lake_jobs')}))


if __name__ == '__main__':
    main()
