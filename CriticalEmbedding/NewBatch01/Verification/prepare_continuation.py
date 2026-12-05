#!/usr/bin/env python3
"""Prepare only the verified continuation sources and their exact evidence.

This validates completed gates, but neither writes a Git ref nor certifies the
prescribed-metric embedding theorem. Future ActualHosts work is excluded.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re


def digest(data: bytes) -> dict[str, str]:
    return {'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--baseline-tree', required=True,
                        help='JSON list of already-read remote blob entries')
    parser.add_argument('--output-dir', required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    packet = root / 'CriticalEmbedding/NewBatch01'
    exports = json.loads((packet / 'Continuation/Exports.json').read_text())
    production = exports['production_files']
    assert len(production) == 14
    names = ['CriticalEmbedding.NewBatch01.' + name
             for entry in production for name in entry['declarations']]
    assert len(names) == len(set(names)) == 70
    for entry in production + exports['entrypoints']:
        data = (root / entry['path']).read_bytes()
        assert digest(data) == {k: entry[k] for k in ['sha256', 'git_blob']}, entry['path']
        assert len(data) == entry['bytes']
        assert not re.search(r'\b(sorry|admit)\b|^\s*(?:(?:private|public|protected)\s+)?axiom\s+',
                             data.decode(), re.M), entry['path']
    checks = (packet / 'Continuation/Checks.lean').read_text()
    assert re.findall(r'^namespace (.+)$', checks, re.M) == ['CriticalEmbedding.NewBatch01']
    for pattern in [r'^#check @([\w.]+)', r'^#print axioms ([\w.]+)']:
        queries = [name if name.startswith('CriticalEmbedding.')
                   else 'CriticalEmbedding.NewBatch01.' + name
                   for name in re.findall(pattern, checks, re.M)]
        assert Counter(queries) == Counter(names)

    gate_path = packet / 'Logs/lake-continuation-01/receipt.json'
    gates = json.loads(gate_path.read_text())
    assert [x['name'] for x in gates['entries']] == ['continuation', 'default', 'canonical-axioms']
    assert gates['source_unchanged'] and gates['source_before'] == gates['source_after']
    for path, expected in gates['source_after'].items():
        assert digest((root / path).read_bytes()) == expected, path
    expected_axioms = {'propext', 'Classical.choice', 'Quot.sound'}
    for entry in gates['entries']:
        assert entry['exit_code'] == 0
        data = (root / entry['log']).read_bytes()
        assert digest(data)['sha256'] == entry['log_sha256']
        if entry['name'] in {'continuation', 'canonical-axioms'}:
            # Lake may also replay queries from original upstream modules.
            # Compare exact requested names and multiplicities, not total lines.
            matches = [(name, axioms) for name, axioms in re.findall(
                r"'([^']+)' depends on axioms: \[([^\]]*)\]", data.decode()) if name in names]
            assert Counter(name for name, _ in matches) == Counter(names), entry['name']
            for name, axioms in matches:
                assert {axiom.strip() for axiom in axioms.split(',')} == expected_axioms, name

    selected = {packet / name for name in [
        'FiniteJet.lean', 'QuadraticUnitSphere.lean', 'HostJetFloor.lean',
        'CLAIM.md', 'BUILD.md', 'REUSE.md',
        'Verification/verify_sources.py', 'Verification/build_continuation.py',
        'Verification/prepare_continuation.py', 'Verification/PencilHostChecks.lean',
        'Logs/publication-910747cf.json', 'Logs/actual-pencils-object-intake.json',
        'Logs/physical-dependency-object-intake.json', 'Logs/local-predicate-object-intake.json',
    ]}
    for path in (packet / 'Continuation').rglob('*'):
        if path.is_file() and path.suffix in {'.lean', '.md', '.json', '.log'}:
            selected.add(path)
    for child in (packet / 'Logs').iterdir():
        if child.name.startswith('continuation-') or child.name == 'lake-continuation-01':
            if child.is_file():
                selected.add(child)
            else:
                selected.update(path for path in child.rglob('*') if path.is_file()
                                and path.suffix in {'.lean', '.json', '.log'})
    baseline = {x['path']: x['sha'] for x in json.loads(Path(args.baseline_tree).read_text())
                if x.get('type', 'blob') == 'blob'}
    files = []
    for path in sorted(selected):
        relative = str(path.relative_to(root))
        assert relative.startswith('CriticalEmbedding/NewBatch01/')
        assert '/ActualHosts/' not in relative
        data = path.read_bytes()
        hashes = digest(data)
        if baseline.get(relative) == hashes['git_blob']:
            continue
        files.append({'path': relative, 'mode': '100644', 'type': 'blob',
                      'content': data.decode(), 'sha': hashes['git_blob'],
                      'sha256': hashes['sha256'], 'bytes': len(data)})
    result = Path(args.output_dir)
    result.mkdir(parents=True, exist_ok=True)
    (result / 'packet.json').write_text(json.dumps(files))
    (result / 'manifest.json').write_text(json.dumps([
        {key: value for key, value in entry.items() if key != 'content'} for entry in files
    ], indent=2) + '\n')
    review = {'production_sources': 14, 'exact_public_declarations': 70,
              'gates': [{key: entry[key] for key in ['name', 'exit_code', 'seconds', 'log_sha256']}
                        for entry in gates['entries']],
              'changed_files': len(files), 'bytes': sum(entry['bytes'] for entry in files),
              'actual_hosts_excluded': True, 'main_theorem_proved': False}
    (result / 'preparation-review.json').write_text(json.dumps(review, indent=2) + '\n')
    print(json.dumps(review))


if __name__ == '__main__':
    main()
