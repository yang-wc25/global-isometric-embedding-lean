"""Check the declared import closure in a fresh prefix under the shared build lock."""
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path('/workspace/scratch/bba1b095a077')
REPO = ROOT / 'repo'
STRESS_REPO = Path('/workspace/scratch/b3e2c98215a8/repo')
STRESS_LIB = Path('/tmp/critical-b05-build-b3e2c98215a8/lib/lean')
LIB = REPO / '.lake/build/lib/lean'
PKGS = REPO / '.lake/packages'
LEAN = Path('/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin/lean')
SCOPE = Path('CriticalEmbedding/NewBatch01/RecenteredSchur')
SOURCE = SCOPE / 'Physical.lean'
LOGS = REPO / SCOPE / 'Logs/production'
CURRENT = 'CriticalEmbedding.NewBatch01.RecenteredSchur.Physical'
PREVIOUS = 'CriticalEmbedding.NewBatch01.SchurNormalTransport.Transport'
RECEIPT = REPO / 'CriticalEmbedding/NewBatch01/Logs/lake-schur-normal-transport-01/receipt.json'
LOCK = '/workspace/shared/critical-lean-build.lock'
IMPORT = re.compile(r'^\s*(?:(?:public|meta)\s+)*import\s+([\w.]+)', re.M)
STAGE = sys.argv[1]
OUT = Path(tempfile.mkdtemp(prefix='ah37-', dir=ROOT/'reuse_notes'))
PACKAGES = [PKGS/p['name']/'.lake/build/lib/lean'
            for p in json.loads((REPO/'lake-manifest.json').read_text())['packages']]


def fingerprint(path):
    data = path.read_bytes()
    return dict(path=str(path), realpath=str(path.resolve()), size=len(data),
                sha256=hashlib.sha256(data).hexdigest(),
                git_blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest())


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False)+'\n')


def timestamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def source_for_external(module, rel, pkg):
    if module.startswith('Upgrade.'):
        return pkg / 'src/Upgrade' / rel.with_suffix('.lean')
    if module.startswith('GlobalEmbedding.'):
        return pkg / 'src/Foundations' / rel.with_suffix('.lean')
    return pkg / rel.with_suffix('.lean')


def collect():
    todo = [CURRENT]
    seen = set()
    records = {}
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        rel = Path(*module.split('.'))
        project = module.startswith('CriticalEmbedding.')
        if project:
            src = REPO / rel.with_suffix('.lean')
            todo.extend(IMPORT.findall(src.read_text()))
            lib = STRESS_LIB if module.startswith('CriticalEmbedding.Stress.') else LIB
        else:
            lib = next(p for p in PACKAGES if (p/rel.with_suffix('.olean')).is_file())
            pkg = lib.parents[3]
            src = source_for_external(module, rel, pkg)
        rec = {'source': fingerprint(src)}
        if module != CURRENT:
            obj = lib / rel.with_suffix('.olean')
            files = [obj, *(p for p in obj.parent.glob(obj.name+'.*')
                            if not p.name.endswith('.hash'))]
            rec['objects'] = [fingerprint(p) for p in sorted(files)]
            trace = obj.with_suffix('.trace')
            if trace.exists():
                rec['producer_trace'] = fingerprint(trace)
            if lib == STRESS_LIB:
                foreign = fingerprint(STRESS_REPO/rel.with_suffix('.lean'))
                assert foreign['sha256'] == rec['source']['sha256']
                rec['producer_source'] = foreign
            if module == PREVIOUS:
                assert fingerprint(obj)['sha256'] == '50ed59accf3b86b57cea508ad02ec578a9adba0e393b18bd73213b758dc2cba5'
                rec['canonical_receipt'] = fingerprint(RECEIPT)
                assert rec['canonical_receipt']['sha256'] == '8b3a3786a5ee459923b415e551baa62099681b0ff00bbbf9fa8bde5361f76baf'
        records[module] = rec
    return dict(modules=records, manifest=fingerprint(REPO/'lake-manifest.json'),
                toolchain=fingerprint(REPO/'lean-toolchain'))


def run():
    queued = timestamp()
    with open(LOCK, 'a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        acquired = timestamp()
        before = collect()
        write_json(LOGS/(STAGE+'-input-intake.json'), before)
        for module, rec in before['modules'].items():
            if not module.startswith('CriticalEmbedding.') or module == CURRENT:
                continue
            parent = OUT / Path(*module.split('.')[:-1])
            parent.mkdir(parents=True, exist_ok=True)
            for obj in rec['objects']:
                file = Path(obj['path'])
                (parent/file.name).symlink_to(file)
        (OUT/SCOPE).mkdir(parents=True, exist_ok=True)
        env = dict(os.environ, LEAN_NUM_THREADS='1',
                   LEAN_PATH=os.pathsep.join(map(str, [OUT, *PACKAGES])))
        entries = []
        receipt = dict(prefix=str(OUT), lock=LOCK, queued_utc=queued,
                       acquired_utc=acquired, entries=entries,
                       intake=fingerprint(LOGS/(STAGE+'-input-intake.json')))
        for cwd, src in [(REPO, SOURCE), (LOGS, Path('Queries.lean'))]:
            source = cwd/src
            raw = source.read_bytes()
            (LOGS/(STAGE+'-'+src.stem+'.lean.txt')).write_bytes(raw)
            cmd = [str(LEAN), '-j1', '-DwarningAsError=true']
            obj = OUT/SOURCE.with_suffix('.olean')
            if cwd == REPO:
                cmd.extend(['-o', str(obj)])
            cmd.append(str(src))
            start = timestamp()
            result = subprocess.run(cmd, env=env, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            end = timestamp()
            log = LOGS/(STAGE+'-'+src.stem+'.log')
            log.write_bytes(result.stdout)
            row = dict(command=cmd, cwd=str(cwd), source=fingerprint(source),
                       start_utc=start, end_utc=end, exit_code=result.returncode,
                       log=fingerprint(log), source_unchanged=raw == source.read_bytes())
            if cwd == REPO and result.returncode == 0:
                row['object'] = fingerprint(obj)
            entries.append(row)
            after = collect()
            row['input_fingerprints_unchanged'] = before == after
            write_json(LOGS/(STAGE+'-receipt.json'), receipt)
            print(src, result.returncode, row['log']['sha256'], flush=True)
            if result.returncode:
                return result.returncode
            assert row['source_unchanged'] and row['input_fingerprints_unchanged']
        return 0


sys.exit(run())
