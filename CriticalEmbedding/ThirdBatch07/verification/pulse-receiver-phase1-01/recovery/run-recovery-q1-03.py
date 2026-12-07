"""One explicit Q1 serial retry; original four requests remain UNKNOWN and unmodified.

This program never waits for a busy lock, replaces a lock, invokes an old driver,
or infers that old waiters are dead. A former waiter could execute sequentially
after this retry releases the shared lock. The requested work permits a new
verification attempt, not a fabricated terminal result for the original one.
"""

from pathlib import Path
import fcntl
import hashlib
import json
import os
import re
import runpy
import subprocess
import sys

ROOT = Path('/workspace/scratch/d347d43f4c1d')
BASE = ROOT / 'build-logs'
REPO = ROOT / 'repo'
AUDIT = BASE / 'same-environment-recovery-02/inspection.json'
AUDIT_SHA256 = 'fc81fe169383f0f905346c9647efc80e16a8fbba90c3ae5cef543841f79233c9'
LOGS = BASE / 'recovery-q1-attempt03'
PAIRED = BASE / 'run-producer-consumer.py'
PAIRED_GIT = '98630a74c346410fbc10bd4f3835b6cca4f5e362'
RUNTIME_CHECK = BASE / 'verify-runtime-recovery.py'
RUNTIME_CHECK_SHA256 = '215bf466c58aa534edda84d43366190e381e974e57c4da81c49522121e0ea4de'
QUERY_SOURCE = ROOT / 'intake/c07-q1-public-full-type-and-axioms-recovery.lean.source.txt'
QUERY_SHA256 = 'fc4d4f68174fdc9de4044e8aeeba8bae172735e32b38e686177ac8852d817ab7'


def digest(data):
    return {'bytes': len(data),
            'git': hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest(),
            'sha256': hashlib.sha256(data).hexdigest()}


def demand(test, message):
    if not test:
        raise ValueError(message)


def verified_type_output(raw, theorem):
    # Only these exact two-line Lake repository-status prefixes are recognized.
    # Every byte remains in the raw log, and unknown/duplicate messages fail.
    packages = {'mathlib', 'plausible', 'LeanSearchClient', 'importGraph',
                'proofwidgets', 'aesop', 'Qq', 'batteries', 'Cli'}
    lines = raw.splitlines()
    removed = []
    seen = set()
    while lines and lines[0].startswith('warning: '):
        first = lines[0]
        match = re.fullmatch(r'warning: ([A-Za-z0-9]+): repository has local changes:', first)
        demand(match is not None, 'Unknown leading warning in complete query output.')
        package = match.group(1)
        demand(package in packages and package not in seen, 'Unknown or duplicate Lake package warning.')
        demand(len(lines) >= 2 and lines[1] == '  ' + str(REPO / '.lake/packages' / package),
               'Lake package-warning path differs from its literal frozen prefix.')
        removed.append({'package': package, 'lines': lines[:2]})
        seen.add(package)
        lines = lines[2:]
    output = '\n'.join(lines).strip()
    demand(not any(marker in output for marker in ('⋯', '…', '...', 'error:', 'warning:')),
           'Complete query output contains an omission or unrecognized diagnostic.')
    pattern = re.compile(r"(?m)^'" + re.escape(theorem) +
                         r"' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)\s*\Z")
    matches = list(pattern.finditer(output))
    demand(len(matches) == 1, 'Expected exactly one terminal named axiom record.')
    type_text = output[:matches[0].start()].strip()
    start = re.match(r'^@?' + re.escape(theorem) + r'(?:\.\{[^{}]*\})?\s*:', type_text)
    demand(start is not None and bool(type_text[start.end():].strip()),
           'Expected a separate nonempty full #check type for the actual public name.')
    return {'recognized_lake_status_prefixes': removed,
            'type_text': type_text, 'type_digest': digest(type_text.encode())}


def main():
    demand(len(sys.argv) == 1, 'This fixed retry takes no arguments.')
    audit_bytes = AUDIT.read_bytes()
    demand(hashlib.sha256(audit_bytes).hexdigest() == AUDIT_SHA256, 'Recovery inspection changed.')
    audit = json.loads(audit_bytes)
    demand(audit['state'] == 'INSPECTED_NO_NATIVE', 'Recovery inspection did not complete.')
    for name, expected in audit['runners'].items():
        demand(digest((BASE / name).read_bytes()) == expected,
               'Original helper changed before importing it: ' + name)
    demand(digest(PAIRED.read_bytes())['git'] == PAIRED_GIT, 'Frozen paired helper changed.')
    runtime_check_bytes = RUNTIME_CHECK.read_bytes()
    demand(hashlib.sha256(runtime_check_bytes).hexdigest() == RUNTIME_CHECK_SHA256,
           'Runtime verification helper changed.')
    query_bytes = QUERY_SOURCE.read_bytes()
    demand(hashlib.sha256(query_bytes).hexdigest() == QUERY_SHA256, 'Full type query changed.')
    verify_runtime = runpy.run_path(str(RUNTIME_CHECK))['verify']
    paired = runpy.run_path(str(PAIRED))
    common = paired['common']
    now, source_path = common['now'], common['source_path']
    lock_path, lake = paired['LOCK'], paired['LAKE']
    original_bytes = (BASE / 'q1-attempt03/receipt.json').read_bytes()
    original = json.loads(original_bytes)
    q1_audit = next(item for item in audit['attempts'] if item['label'] == 'q1-attempt03')
    demand(digest(original_bytes) == q1_audit['receipt'], 'Original Q1 request advanced or changed.')
    demand(original['state'] == 'WAITING_FOR_LOCK' and not original['commands'],
           'Original Q1 request no longer has the frozen waiting state.')
    demand(len(original['plan']) == 3, 'Q1 requires exactly the three frozen gates.')
    helpers = [runpy.run_path(str(BASE / name)) for name in
               ('run-consumer-successor.py', 'run-q2-q3-successor.py', 'run-r6-r11-successor.py')]
    plan = original['plan'] + [{'log': 'public-type-and-axioms.log', 'argv':
        [str(lake), 'env', 'lean', '-j1', '-DwarningAsError=true',
         str(LOGS / 'Q1PublicTypeAndAxioms.lean')]}]
    LOGS.mkdir(exist_ok=False)
    receipt = {'kind': 'Explicit serial recovery retry; not the original request outcome',
               'state': 'PREPARING', 'created': now(), 'cwd': str(REPO),
               'original_final_states': 'UNKNOWN (four original requests)',
               'sequential_old_waiter_execution_excluded': False,
               'inspection': digest(audit_bytes), 'runner': digest(Path(__file__).read_bytes()),
               'runtime_verifier': digest(runtime_check_bytes),
               'original_receipt': digest(original_bytes), 'before': original['before'],
               'plan': plan, 'commands': [], 'checks': [],
               'full_type_query': digest(query_bytes),
               'original_three_commands_preserved': plan[:3] == original['plan'],
               'runtime_files': {name: digest((lake.parent / name).read_bytes()) for name in ('lean', 'lake')},
               'build_link': os.readlink(REPO / '.lake/build'), 'axioms': {}}

    def save():
        pending = LOGS / 'receipt.tmp'
        pending.write_text(json.dumps(receipt, indent=2) + '\n')
        pending.replace(LOGS / 'receipt.json')

    def check(stage, lock):
        paired['verify_lock'](lock)
        demand(AUDIT.read_bytes() == audit_bytes, 'Inspection evidence changed.')
        demand(digest(Path(__file__).read_bytes()) == receipt['runner'], 'Retry runner changed.')
        demand(RUNTIME_CHECK.read_bytes() == runtime_check_bytes, 'Runtime verification helper changed.')
        demand(QUERY_SOURCE.read_bytes() == query_bytes, 'Full type query original changed.')
        demand((LOGS / 'Q1PublicTypeAndAxioms.lean').read_bytes() == query_bytes,
               'Full type query execution copy changed.')
        demand(os.readlink(REPO / '.lake/build') == receipt['build_link'], 'Build link changed.')
        for name, expected in receipt['runtime_files'].items():
            demand(digest((lake.parent / name).read_bytes()) == expected, 'Runtime file changed: ' + name)
        for name, expected in audit['runners'].items():
            demand(digest((BASE / name).read_bytes()) == expected, 'Original runner changed: ' + name)
        rows = []
        for index, item in enumerate(audit['attempts']):
            old = BASE / item['label']
            old_bytes = (old / 'receipt.json').read_bytes()
            demand(digest(old_bytes) == item['receipt'], 'Original request advanced: ' + item['label'])
            old_receipt = json.loads(old_bytes)
            actual_files = {str(path.relative_to(old)): digest(path.read_bytes())
                            for path in old.rglob('*') if path.is_file()}
            expected_files = {row['path']: {k: row[k] for k in ('bytes', 'git', 'sha256')}
                              for row in item['copies']}
            demand(actual_files == expected_files, 'Original logs or copies changed: ' + item['label'])
            fresh = paired['snapshot'](old_receipt['consumer']) if index == 0 else helpers[index - 1]['union_inputs']()
            demand(fresh == item['before'], 'Frozen source/configuration closure changed: ' + item['label'])
            if index:
                prior = helpers[index - 1]['verified_prior'](fresh)
                demand({name: digest(data) for name, data in prior.items()} == item['prior_verified'],
                       'Original successful producer evidence changed: ' + item['label'])
            rows.append({'label': item['label'], 'receipt': digest(old_bytes),
                         'inputs': digest(json.dumps(fresh, sort_keys=True).encode()), 'equal': True})
        external_context = verify_runtime()
        receipt['checks'].append({'stage': stage, 'at': now(), 'originals_and_inputs': rows,
                                  'external_context': external_context})
        save()

    try:
        (LOGS / 'original-q1-receipt.json').write_bytes(original_bytes)
        (LOGS / 'Q1PublicTypeAndAxioms.lean').write_bytes(query_bytes)
        for kind in ('producer', 'consumer'):
            module = original[kind]
            data = (REPO / source_path(module)).read_bytes()
            demand(digest(data) == original['before']['sources'][module], 'Frozen Q1 source changed.')
            (LOGS / (kind + '.lean.txt')).write_bytes(data)
        save()
        with lock_path.open('r') as lock:
            paired['verify_lock'](lock)
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                receipt.update(state='LOCK_UNAVAILABLE_NO_NATIVE', ended=now())
                save()
                print(json.dumps({'state': receipt['state'], 'commands': []}))
                return 75
            receipt.update(state='RUNNING', lock_acquired=now(),
                           lock={'path': str(lock_path), 'dev': 65040, 'inode': 934756,
                                 'same_descriptor_held_through_all_commands': True,
                                 'direct_children_inherit_same_open_file_description': True})
            save()
            check('lock acquired', lock)
            env = dict(os.environ, PATH=f'{lake.parent}:/usr/local/bin:/usr/bin:/bin', LEAN_NUM_THREADS='1')
            for planned in plan:
                name, argv = planned['log'], planned['argv']
                check('before ' + name, lock)
                step = {'log': name, 'argv': argv, 'started': None, 'ended': None, 'exit_code': None}
                receipt['commands'].append(step)
                save()
                raw = LOGS / name
                try:
                    with raw.open('xb') as output:
                        requested = now()
                        with subprocess.Popen(argv, cwd=REPO, env=env, stdout=output,
                                              stderr=subprocess.STDOUT, pass_fds=(lock.fileno(),)) as process:
                            step.update(started=requested, pid=process.pid)
                            save()
                            step['exit_code'] = process.wait()
                finally:
                    step['ended'] = now()
                    if raw.exists():
                        step['log_digest'] = digest(raw.read_bytes())
                    save()
                    check('after ' + name, lock)
                demand(step['exit_code'] == 0, name + ' exited ' + str(step['exit_code']))
            answer = common['parse_axioms']((LOGS / 'consumer-strict.log').read_text(), original['theorem'])
            receipt['axioms'][original['theorem']] = answer
            demand(set(answer) <= common['STANDARD'], 'Nonstandard kernel axiom answer.')
            full_text = (LOGS / 'public-type-and-axioms.log').read_text()
            type_output = verified_type_output(full_text, original['theorem'])
            full_answer = common['parse_axioms'](full_text, original['theorem'])
            demand(set(full_answer) <= common['STANDARD'], 'Nonstandard full-query kernel axioms.')
            demand(set(full_answer) == set(answer), 'The two actual axiom answers differ.')
            receipt['full_type_query_result'] = {'axioms': full_answer,
                'log': digest(full_text.encode()), 'named_type_present': True,
                'printed_type': type_output['type_digest'],
                'recognized_lake_status_prefixes': type_output['recognized_lake_status_prefixes'],
                'omission_markers_absent': True,
                'interpretation': 'Actual full output retained for independent type review; no automated equivalence claim.'}
            receipt.update(state='PASSED_RETRY_GATES', ended=now())
            save()
    except (OSError, RuntimeError, ValueError, KeyError, TypeError) as error:
        receipt.update(state='FAILED_RETRY', ended=now(), diagnostic=str(error))
        save()
    print(json.dumps({key: receipt.get(key) for key in ('state', 'ended', 'axioms', 'diagnostic')}))
    if receipt['state'] == 'PASSED_RETRY_GATES':
        return 0
    return next((step['exit_code'] for step in receipt['commands'] if step['exit_code']), 1)


if __name__ == '__main__':
    sys.exit(main())
