"""Check the actual private mathlib context created by runtime-recovery-01; no subprocess."""
from pathlib import Path
import hashlib
import json
import stat

ROOT = Path('/workspace/scratch/d347d43f4c1d')
OUT = ROOT / 'build-logs/runtime-recovery-01'
NEW = Path('/tmp/c07-recovery-mathlib-56a00585')
REPORT_SHA256 = '539250184abc001b58e42fb20810dca9f19b94cb5ee8953a6889ea8e65874d05'
PIN = '56a005855ea17e0b0958f73ec801ae140b0a1679'


def demand(ok, message):
    if not ok:
        raise ValueError(message)


def sha_file(path):
    with path.open('rb') as file:
        return hashlib.file_digest(file, 'sha256').hexdigest()


def digest(data):
    return {'bytes': len(data),
            'git': hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest(),
            'sha256': hashlib.sha256(data).hexdigest()}


def verify():
    raw = (OUT / 'receipt.json').read_bytes()
    demand(hashlib.sha256(raw).hexdigest() == REPORT_SHA256, 'Materialization receipt changed.')
    report = json.loads(raw)
    demand(report['state'] == 'MATERIALIZED' and report['source_pin'] == PIN,
           'No successful fixed-pin materialization.')
    demand(NEW.is_dir() and not NEW.is_symlink(), 'Private package root disappeared or became a link.')
    demand((NEW / '.git/HEAD').read_text().strip() == PIN, 'Private checkout is not at the detached pin.')
    for part in (NEW / '.lake', NEW / '.lake/build'):
        demand(part.is_dir() and not part.is_symlink(), 'Private build tree is not a real directory.')
    for name, expected in report['final_links'].items():
        path = ROOT / 'repo/.lake/packages' / name
        info = path.lstat()
        demand(path.is_symlink() and str(path.readlink()) == expected['raw']
               and [info.st_dev, info.st_ino] == [expected['device'], expected['inode']],
               'Actual package link changed: ' + name)
    artifacts, sources = OUT / 'artifacts.jsonl', OUT / 'mathlib-sources.jsonl'
    material = report['materialization']
    demand(sha_file(artifacts) == material['artifacts_ordered_jsonl_sha256']
           and sha_file(sources) == material['sources_ordered_jsonl_sha256'], 'Inventory stream changed.')
    count, total = 0, 0
    with artifacts.open() as records:
        for line in records:
            module, provider, relative, size, source_sha, target_sha = json.loads(line)
            rel = Path(relative)
            demand(not rel.is_absolute() and '..' not in rel.parts, 'Invalid artifact path.')
            path = NEW / '.lake/build' / rel
            info = path.lstat()
            demand(stat.S_ISREG(info.st_mode) and info.st_nlink == 1 and info.st_size == size
                   and source_sha == target_sha == sha_file(path), 'Actual artifact changed: ' + relative)
            count += 1
            total += size
    source_count = 0
    with sources.open() as records:
        for line in records:
            module, relative, expected = json.loads(line)
            rel = Path(relative)
            demand(not rel.is_absolute() and '..' not in rel.parts, 'Invalid source path.')
            path = NEW / rel
            demand(path.is_file() and not path.is_symlink() and digest(path.read_bytes()) == expected,
                   'Actual fixed source/configuration changed: ' + relative)
            source_count += 1
    demand(count == material['files'] == 50565 and total == material['bytes'] == 3003468665
           and source_count == material['source_config_entries'] == 3374, 'Incomplete context inventory.')
    return {'materialization_receipt': digest(raw), 'artifact_files_verified': count,
            'artifact_bytes_verified': total, 'source_config_files_verified': source_count,
            'artifacts_ordered_jsonl_sha256': material['artifacts_ordered_jsonl_sha256'],
            'sources_ordered_jsonl_sha256': material['sources_ordered_jsonl_sha256'],
            'detached_source_pin': PIN,
            'scope': 'New verification context; not a claim of byte recovery of the missing original cache.'}
