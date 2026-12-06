"""Materialize the frozen C07 mathlib import closure in a private checkout. No Lean commands."""

import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import signal
import stat
import subprocess
import sys
from datetime import datetime, timezone

ROOT = Path('/workspace/scratch/d347d43f4c1d')
REPO = ROOT / 'repo'
PACKAGES = REPO / '.lake/packages'
LOGS = ROOT / 'build-logs'
OUT = LOGS / 'runtime-recovery-01'
NEW = Path('/tmp/c07-recovery-mathlib-56a00585')
PROJECT_BUILD = Path('/tmp/c07-d347d43f4c1d-native-objects')
CURRENT = Path('/workspace/shared/critical-mathlib-56a00585/packages')
RUNTIME = Path('/workspace/shared/critical-lean-runtime-v4.35.0/packages/mathlib')
GLOBAL = Path('/workspace/scratch/ec7446f7885e/repo/.lake/packages/globalEmbedding')
LOCK = Path('/workspace/shared/critical-lean-build.lock')
LOCK_ID = (65040, 934756)
PIN = '56a005855ea17e0b0958f73ec801ae140b0a1679'
ORIGIN = 'https://github.com/leanprover-community/mathlib4.git'
MAP = ROOT / 'intake/c07-reconnect-mathlib-materialization-map-01.json'
MAP_GIT = '2b873f2aacd977ad450f18b47b4c86b08b2325b9'
AUDIT = ROOT / 'intake/c07-four-queue-reconnect-source-audit-01.json'
AUDIT_GIT = '0fdbe1f6e08abdb452c213bf9954bbc547e03f6b'
LINKS = {k: CURRENT / k for k in
         ('Cli', 'LeanSearchClient', 'Qq', 'aesop', 'batteries', 'importGraph',
          'mathlib', 'plausible', 'proofwidgets')}
LINKS['globalEmbedding'] = GLOBAL
CONFIGS = ('lake-manifest.json', 'lakefile.lean', 'lean-toolchain')
OUTPUT_EXTENSIONS = {'olean', 'olean.private', 'olean.server', 'ir', 'ir.sig', 'ilean', 'c'}


def need(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def now():
    return datetime.now(timezone.utc).isoformat()


def identity(data):
    git = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    return {'bytes': len(data), 'git': git, 'sha256': hashlib.sha256(data).hexdigest()}


def sha_file(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def frozen_json(path, expected):
    raw = path.read_bytes()
    need(identity(raw)['git'] == expected, f'Changed frozen file: {path}')
    return json.loads(raw)


def save_report(record):
    tmp = OUT / 'receipt.json.tmp'
    tmp.write_text(json.dumps(record, indent=2) + '\n')
    os.replace(tmp, OUT / 'receipt.json')


def check_lock(lock):
    for s in (os.fstat(lock.fileno()), LOCK.stat()):
        need((s.st_dev, s.st_ino) == LOCK_ID, 'Wrong lock descriptor or path')


def links(mathlib):
    need(PACKAGES.is_dir() and not PACKAGES.is_symlink(), 'Package directory is not local')
    need({p.name for p in PACKAGES.iterdir()} == set(LINKS), 'Package name set changed')
    result = {}
    for name, orig in LINKS.items():
        path = PACKAGES / name
        expected = mathlib if name == 'mathlib' else orig
        info = path.lstat()
        need(stat.S_ISLNK(info.st_mode) and path.readlink() == expected and
             path.resolve(strict=True) == expected.resolve(strict=True), f'Package link changed: {name}')
        result[name] = {'raw': str(path.readlink()), 'device': info.st_dev, 'inode': info.st_ino}
    project = REPO / '.lake/build'
    need(project.is_symlink() and project.readlink() == PROJECT_BUILD, 'Project build link changed')
    return result


def check_original_inputs():
    audit = frozen_json(AUDIT, AUDIT_GIT)
    receipts = {}
    scripts = {}
    for label, prior in audit['runs'].items():
        path = LOGS / label / 'receipt.json'
        data = path.read_bytes()
        need(identity(data) == prior['receipt'], f'Original receipt changed: {label}')
        rec = json.loads(data)
        need(rec['state'] == 'WAITING_FOR_LOCK' and rec['commands'] == [], f'Old gate advanced: {label}')
        for name, expected in rec['runners'].items():
            need(identity((LOGS / name).read_bytes()) == expected, f'Runner changed: {name}')
            scripts[name] = expected
        receipts[label] = rec
    need(len(receipts) == 4 and len(scripts) == 5, 'Unexpected original gates/runners')
    # This pinned function reads Lean import headers and three configuration files. No runner main.
    snapshot = runpy.run_path(str(LOGS / 'run-producer-consumer.py'))['snapshot']
    for label, rec in receipts.items():
        b = rec['before']
        expected = b.get('closures') or {rec['consumer']: sorted(b['sources'])}
        union = {}
        for name, names in expected.items():
            actual = snapshot(name)
            need(sorted(actual['sources']) == names, f'Import closure changed: {name}')
            need(actual['configs'] == b['configs'], f'Configuration changed: {name}')
            union.update(actual['sources'])
        need(union == b['sources'] and set(b['configs']) == set(CONFIGS), f'Input digests changed: {label}')
    return {name: rec['receipt'] for name, rec in audit['runs'].items()}, scripts


def git(repo, *args):
    env = {k: v for k, v in os.environ.items() if not k.startswith('GIT_')}
    env.update(GIT_CONFIG_NOSYSTEM='1', GIT_CONFIG_GLOBAL='/dev/null', GIT_ALLOW_PROTOCOL='',
               GIT_NO_LAZY_FETCH='1', GIT_TERMINAL_PROMPT='0', GIT_CONFIG_SYSTEM='/dev/null')
    return subprocess.run(['git', '-c', 'core.hooksPath=/dev/null', '-c', 'protocol.allow=never',
                           '-C', str(repo), *args], env=env, check=True, stdout=subprocess.PIPE).stdout


def checkout():
    need(git(RUNTIME, 'rev-parse', 'HEAD').decode().strip() == PIN, 'Runtime checkout pin changed')
    NEW.mkdir(mode=0o700)
    git(NEW, 'init', '-q', '--template=')
    db = Path(git(RUNTIME, 'rev-parse', '--path-format=absolute', '--git-path', 'objects').decode().strip())
    need(db.is_dir(), 'Fixed runtime object database unavailable')
    (NEW / '.git/objects/info/alternates').write_text(str(db) + '\n')
    git(NEW, 'remote', 'add', 'origin', ORIGIN)
    git(NEW, '-c', 'advice.detachedHead=false', 'checkout', '-q', '--detach', PIN)
    need(git(NEW, 'rev-parse', 'HEAD').decode().strip() == PIN, 'Private checkout pin changed')
    need(git(NEW, 'for-each-ref', 'refs/heads') == b'', 'Unexpected private branches')
    need(git(NEW, 'remote', 'get-url', 'origin').decode().strip() == ORIGIN, 'Unexpected private origin')
    tree = {}
    for item in git(NEW, 'ls-tree', '-rz', PIN).split(b'\0'):
        if item:
            meta, path = item.split(b'\t', 1)
            tree[path.decode()] = meta.split()[-1].decode()
    return tree


def source_check(rel, tree, name):
    checkout_bytes = (NEW / rel).read_bytes()
    ident = identity(checkout_bytes)
    need(ident['git'] == tree[str(rel)] and (CURRENT / 'mathlib' / rel).read_bytes() == checkout_bytes
         and (RUNTIME / rel).read_bytes() == checkout_bytes, f'Package source differs: {rel}')
    return [name, str(rel), ident]


def trace_group(roots, key, module):
    modpath = Path(*module.split('.'))
    build = roots[key] / '.lake/build'
    tr = Path('lib/lean') / modpath.with_suffix('.trace')
    data = (build / tr).read_bytes()
    record = json.loads(data)['outputs']
    paths = {tr}
    suffixes = set()
    for value in record.values():
        if type(value) is bool:
            continue
        for description in [value] if isinstance(value, str) else value:
            digest, extension = description.split('.', 1)
            need(re.fullmatch('[0-9a-f]{16}', digest) and extension in OUTPUT_EXTENSIONS,
                 f'Unexpected trace output: {module} {description}')
            rel = Path('ir' if extension == 'c' else 'lib/lean') / modpath.with_suffix('.' + extension)
            side = rel.with_name(rel.name + '.hash')
            need((build / side).read_text().strip() == digest, f'Trace/sidecar mismatch: {module} {extension}')
            paths.update((rel, side))
            suffixes.add(extension)
    need(suffixes == OUTPUT_EXTENSIONS and len(paths) == 15, f'Incomplete trace: {module}')
    return data, sorted(paths)


def materialize(mapping, tree):
    roots = {'current': CURRENT / 'mathlib', 'persistent': RUNTIME}
    need(mapping['providers'] == {k: str(p) for k, p in roots.items()}, 'Provider roots changed')
    choices = {}
    for key, names in mapping['selected'].items():
        for name in names:
            need(name not in choices and re.fullmatch(r'Mathlib(?:\.[\w\']+)+', name), 'Duplicate/invalid module')
            choices[name] = key
    need(len(choices) == mapping['mathlib_needed'] == 3371, 'Required module set changed')
    module_names = '\n'.join(sorted(choices)) + '\n'
    need(hashlib.sha256(module_names.encode()).hexdigest() == mapping['mathlib_module_names_sha256'],
         'Module name stream differs')
    size = 0
    count = 0
    trace_stream = hashlib.sha256()
    artifacts = OUT / 'artifacts.jsonl'
    sources = OUT / 'mathlib-sources.jsonl'
    with artifacts.open('x') as records, sources.open('x') as source_records:
        for name in CONFIGS:
            source_records.write(json.dumps(source_check(Path(name), tree, name)) + '\n')
        for mod, key in sorted(choices.items()):
            src_rel = Path(*mod.split('.')).with_suffix('.lean')
            source_records.write(json.dumps(source_check(src_rel, tree, mod)) + '\n')
            data, files = trace_group(roots, key, mod)
            for rel in files:
                src = roots[key] / '.lake/build' / rel
                dst = NEW / '.lake/build' / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                src_sha = sha_file(src)
                shutil.copy2(src, dst)
                dest_sha = sha_file(dst)
                file_size = dst.stat().st_size
                need(dst.is_file() and not dst.is_symlink() and dst.stat().st_nlink == 1
                     and 0 < file_size == src.stat().st_size and src_sha == dest_sha,
                     f'Artifact mismatch: {mod} {rel}')
                records.write(json.dumps([mod, key, str(rel), file_size, src_sha, dest_sha],
                                         separators=(',', ':')) + '\n')
                size += file_size
                count += 1
            copied_trace, copied_files = trace_group({'private': NEW}, 'private', mod)
            need(copied_trace == data and copied_files == files, f'Private trace group differs: {mod}')
            trace_stream.update((mod + '\0' + key + '\0').encode() + copied_trace + b'\n')
    need(count == mapping['total_files'] == 50565 and size == mapping['total_payload_bytes'] == 3003468665,
         'Aggregate artifact size/count changed')
    need(trace_stream.hexdigest() == mapping['selected_traces_record_stream_sha256'],
         'Selected module traces differ from preflight')
    return {'modules': len(choices), 'files': count, 'bytes': size, 'source_config_entries': 3374,
            'artifacts_ordered_jsonl_sha256': sha_file(artifacts),
            'sources_ordered_jsonl_sha256': sha_file(sources), 'trace_stream_sha256': trace_stream.hexdigest()}


def main():
    need(len(sys.argv) == 1, 'This one-time recovery takes no arguments')
    with LOCK.open('rb') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print('Shared lock is busy. No recovery files were created.', flush=True)
            return 75
        check_lock(lock)
        OUT.mkdir(exist_ok=False)
        report = {'started': now(), 'state': 'PREPARING', 'lock_device_inode': LOCK_ID,
                  'native_commands': 0, 'source_pin': PIN, 'private_checkout': str(NEW)}
        switched = False
        pending = PACKAGES / 'mathlib.c07-recovery-next'
        def interrupted(signum, unused):
            raise RuntimeError(f'Stopped by signal {signum}')
        signal.signal(signal.SIGTERM, interrupted)
        try:
            save_report(report)
            before = links(CURRENT / 'mathlib')
            report['original_links'] = before
            report['old_receipts'], report['frozen_runners'] = check_original_inputs()
            mapping = frozen_json(MAP, MAP_GIT)
            need(not os.path.lexists(NEW) and not os.path.lexists(pending), 'Private path already exists')
            report['space_before'] = {'free_bytes': shutil.disk_usage(NEW.parent).free,
                                      'artifact_bytes': mapping['total_payload_bytes'],
                                      'fixed_tracked_checkout_bytes': 103826487,
                                      'excludes': 'filesystem metadata, rounding and future project objects'}
            tree = checkout()
            report['materialization'] = materialize(mapping, tree)
            need(links(CURRENT / 'mathlib') == before, 'Package links changed during materialization')
            need(check_original_inputs() == (report['old_receipts'], report['frozen_runners']),
                 'Frozen inputs drifted during materialization')
            check_lock(lock)
            if os.path.lexists(PROJECT_BUILD):
                need(not PROJECT_BUILD.is_symlink() and PROJECT_BUILD.is_dir()
                     and PROJECT_BUILD.stat().st_uid == os.getuid() and not any(PROJECT_BUILD.iterdir()),
                     'Preserving unexpected, nonempty or unowned project build target')
                report['project_target_initial_state'] = 'existing empty owned directory'
            else:
                PROJECT_BUILD.mkdir(mode=0o700)
                report['project_target_initial_state'] = 'created empty directory'
            (OUT / 'original-mathlib.link').symlink_to(CURRENT / 'mathlib')
            pending.symlink_to(NEW)
            report['state'] = 'READY_TO_SWITCH'
            report['interruption_check'] = 'If interrupted, inspect the actual package link under the original lock.'
            save_report(report)
            os.replace(pending, PACKAGES / 'mathlib')
            switched = True
            after = links(NEW)
            need(all(after[n] == info for n, info in before.items() if n != 'mathlib'),
                 'A sibling package link changed')
            check_lock(lock)
            report.update(state='MATERIALIZED', ended=now(), final_links=after,
                          project_build_target=str(PROJECT_BUILD), free_bytes_after=shutil.disk_usage(NEW.parent).free)
            save_report(report)
            print(json.dumps(report['materialization']), flush=True)
            return 0
        except BaseException as exc:
            link = PACKAGES / 'mathlib'
            observed = str(link.readlink()) if link.is_symlink() else None
            report.update(state='FAILED', ended=now(), error=repr(exc), link_before_recovery=observed,
                          ever_switched=(switched or observed == str(NEW)))
            try:
                if observed == str(NEW):
                    os.replace(OUT / 'original-mathlib.link', link)
                if pending.is_symlink() and pending.readlink() == NEW:
                    pending.unlink()
            except OSError as rollback_error:
                report['rollback_error'] = repr(rollback_error)
            report['link_after_recovery'] = str(link.readlink()) if link.is_symlink() else None
            save_report(report)
            raise


if __name__ == '__main__':
    sys.exit(main())
