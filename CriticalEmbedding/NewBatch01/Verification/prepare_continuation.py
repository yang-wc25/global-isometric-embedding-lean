#!/usr/bin/env python3
"""Prepare one fixed verified B01 source scope and its exact evidence.

This validates completed gates, but neither writes a Git ref nor certifies the
prescribed-metric embedding theorem. Later scopes remain excluded.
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
    parser.add_argument('--gate-attempt', choices=['01', '02'], default='01')
    parser.add_argument('--scope', choices=['Continuation', 'ActualHosts', 'HostRefinements',
                                           'PencilGeometry', 'UnitImmersion', 'UnitMeasure',
                                           'GramFamily', 'FamilySublevel', 'ReferenceFamily',
                                           'ReferenceSublevel', 'RadialImmersion',
                                           'GramCoefficients', 'RadialMeasure', 'NativeGram',
                                           'NativeSublevel', 'ReferenceImmersion', 'RadialSublevel',
                                           'RadialFamilySublevel', 'NativeRadialSublevel',
                                           'MovingPencil', 'RadialFamilyImmersion', 'MovingSchur',
                                           'MovingGram', 'NativeRadialImmersion', 'SchurScaling',
                                           'SchurNormalTransport', 'RecenteredSchur',
                                           'NativeOrdinaryFamily'],
                        default='Continuation')
    args = parser.parse_args()
    assert args.gate_attempt == '01' or args.scope in {'GramCoefficients', 'NativeGram'}
    root = Path(__file__).resolve().parents[3]
    packet = root / 'CriticalEmbedding/NewBatch01'
    exports = json.loads((packet / args.scope / 'Exports.json').read_text())
    production = exports['production_files']
    source_count, declaration_count = {'Continuation': (14, 70), 'ActualHosts': (7, 12),
                                     'HostRefinements': (4, 8), 'PencilGeometry': (4, 7),
                                     'UnitImmersion': (2, 2), 'UnitMeasure': (1, 2),
                                     'GramFamily': (2, 2), 'FamilySublevel': (1, 1),
                                     'ReferenceFamily': (2, 2),
                                     'ReferenceSublevel': (1, 1),
                                     'RadialImmersion': (1, 1),
                                     'GramCoefficients': (1, 1),
                                     'RadialMeasure': (1, 1),
                                     'NativeGram': (1, 1),
                                     'NativeSublevel': (1, 1),
                                     'ReferenceImmersion': (1, 1),
                                     'RadialSublevel': (2, 2),
                                     'RadialFamilySublevel': (1, 1),
                                     'NativeRadialSublevel': (1, 1),
                                     'MovingPencil': (1, 1),
                                     'RadialFamilyImmersion': (1, 1),
                                     'MovingSchur': (1, 1),
                                     'MovingGram': (1, 1),
                                     'NativeRadialImmersion': (1, 1),
                                     'SchurScaling': (1, 1),
                                     'SchurNormalTransport': (1, 1),
                                     'RecenteredSchur': (1, 1),
                                     'NativeOrdinaryFamily': (1, 1)}[args.scope]
    gate_label = {'Continuation': 'continuation', 'ActualHosts': 'actual-hosts',
                  'HostRefinements': 'host-refinements', 'PencilGeometry': 'pencil-geometry',
                  'UnitImmersion': 'unit-immersion', 'UnitMeasure': 'unit-measure',
                  'GramFamily': 'gram-family', 'FamilySublevel': 'family-sublevel',
                  'ReferenceFamily': 'reference-family',
                  'ReferenceSublevel': 'reference-sublevel',
                  'RadialImmersion': 'radial-immersion',
                  'GramCoefficients': 'gram-coefficients',
                  'RadialMeasure': 'radial-measure',
                  'NativeGram': 'native-gram',
                  'NativeSublevel': 'native-sublevel',
                  'ReferenceImmersion': 'reference-immersion',
                  'RadialSublevel': 'radial-sublevel',
                  'RadialFamilySublevel': 'radial-family-sublevel',
                  'NativeRadialSublevel': 'native-radial-sublevel',
                  'MovingPencil': 'moving-pencil',
                  'RadialFamilyImmersion': 'radial-family-immersion',
                  'MovingSchur': 'moving-schur',
                  'MovingGram': 'moving-gram',
                  'NativeRadialImmersion': 'native-radial-immersion',
                  'SchurScaling': 'schur-scaling',
                  'SchurNormalTransport': 'schur-normal-transport',
                  'RecenteredSchur': 'recentered-schur',
                  'NativeOrdinaryFamily': 'native-ordinary-family'}[args.scope]
    assert len(production) == source_count
    names = ['CriticalEmbedding.NewBatch01.' + name
             for entry in production for name in entry['declarations']]
    assert len(names) == len(set(names)) == declaration_count
    for entry in production + exports['entrypoints']:
        data = (root / entry['path']).read_bytes()
        assert digest(data) == {k: entry[k] for k in ['sha256', 'git_blob']}, entry['path']
        assert len(data) == entry['bytes']
        assert not re.search(r'\b(sorry|admit)\b|^\s*(?:(?:private|public|protected)\s+)?axiom\s+',
                             data.decode(), re.M), entry['path']
    checks = (packet / args.scope / 'Checks.lean').read_text()
    assert re.findall(r'^namespace (.+)$', checks, re.M) == ['CriticalEmbedding.NewBatch01']
    for pattern in [r'^#check @([\w.]+)', r'^#print axioms ([\w.]+)']:
        queries = [name if name.startswith('CriticalEmbedding.')
                   else 'CriticalEmbedding.NewBatch01.' + name
                   for name in re.findall(pattern, checks, re.M)]
        assert Counter(queries) == Counter(names)

    gate_path = packet / 'Logs' / ('lake-' + gate_label + '-' + args.gate_attempt) / 'receipt.json'
    gates = json.loads(gate_path.read_text())
    assert [x['name'] for x in gates['entries']] == [gate_label, 'default', 'canonical-axioms']
    assert gates['source_unchanged'] and gates['source_before'] == gates['source_after']
    for path, expected in gates['source_after'].items():
        assert digest((root / path).read_bytes()) == expected, path
    expected_axioms = {'propext', 'Classical.choice', 'Quot.sound'}
    for entry in gates['entries']:
        assert entry['exit_code'] == 0
        data = (root / entry['log']).read_bytes()
        assert digest(data)['sha256'] == entry['log_sha256']
        if entry['name'] in {gate_label, 'canonical-axioms'}:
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
    if args.scope == 'ActualHosts':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-2a5ffede.json',
        ]}
    if args.scope == 'HostRefinements':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-76851e70.json',
        ]}
    if args.scope == 'PencilGeometry':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-f4314ecd.json',
        ]}
        for folder in ['RadialHosts', 'ImmersedPencils']:
            selected.update(path for path in (packet / folder).rglob('*') if path.is_file()
                            and path.suffix in {'.lean', '.md', '.json', '.log', '.py'})
    if args.scope == 'UnitImmersion':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-b07dac26.json',
        ]}
    if args.scope == 'UnitMeasure':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-239525aa.json',
        ]}
    if args.scope == 'GramFamily':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-f955d3cd.json',
        ]}
    if args.scope == 'FamilySublevel':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-fc1d8b4a.json',
        ]}
    if args.scope == 'ReferenceFamily':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-34a18f18.json',
        ]}
    if args.scope == 'ReferenceSublevel':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-a7892562.json',
        ]}
    if args.scope == 'RadialImmersion':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-dba769b2.json',
        ]}
    if args.scope == 'GramCoefficients':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-11083a2d.json',
        ]}
        if args.gate_attempt == '02':
            selected.discard(packet / 'Logs/publication-11083a2d.json')
            selected.add(packet / 'Logs/publication-799d5b71.json')
    if args.scope == 'RadialMeasure':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-8baf34cc.json',
        ]}
    if args.scope == 'NativeGram':
        assert args.gate_attempt == '02', 'NativeGram release requires the repaired joint entry'
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-37f3fca6.json',
        ]}
    if args.scope == 'NativeSublevel':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-eafd718a.json',
        ]}
    if args.scope == 'ReferenceImmersion':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-5f3ad6f8.json',
        ]}
    if args.scope == 'RadialSublevel':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-8a4c0b1a.json',
        ]}
    if args.scope == 'RadialFamilySublevel':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-0332d60c.json',
        ]}
    if args.scope == 'NativeRadialSublevel':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-7feced08.json',
        ]}
    if args.scope == 'MovingPencil':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-495cbbc7.json',
        ]}
    if args.scope == 'RadialFamilyImmersion':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-071b5eeb.json',
            'Logs/download-cache-reclamation.json',
            'Logs/proof-cache-reclamation-summary.json',
        ]}
    if args.scope == 'MovingSchur':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-6c92a8c6.json',
        ]}
    if args.scope == 'MovingGram':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-0b06e058.json',
        ]}
    if args.scope == 'NativeRadialImmersion':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-42e04f8d.json',
        ]}
    if args.scope == 'SchurScaling':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-789b3743.json',
        ]}
    if args.scope == 'SchurNormalTransport':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-88af3ffb.json',
        ]}
    if args.scope == 'RecenteredSchur':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-a994be8f.json',
        ]}
    if args.scope == 'NativeOrdinaryFamily':
        selected = {packet / name for name in [
            'CLAIM.md', 'BUILD.md', 'REUSE.md', 'Verification/build_continuation.py',
            'Verification/prepare_continuation.py', 'Logs/publication-8cd239c5.json',
        ]}
    for path in (packet / args.scope).rglob('*'):
        if path.is_file() and path.suffix in {'.lean', '.md', '.json', '.log', '.py', '.txt'}:
            selected.add(path)
    for child in (packet / 'Logs').iterdir():
        if ((args.scope == 'Continuation' and child.name.startswith('continuation-')) or
                child.name == 'lake-' + gate_label + '-' + args.gate_attempt or
                (args.scope == 'NativeGram' and child.name == 'lake-native-gram-01')):
            if child.is_file():
                selected.add(child)
            else:
                selected.update(path for path in child.rglob('*') if path.is_file()
                                and path.suffix in {'.lean', '.json', '.log', '.txt'})
    baseline = {x['path']: x['sha'] for x in json.loads(Path(args.baseline_tree).read_text())
                if x.get('type', 'blob') == 'blob'}
    files = []
    for path in sorted(selected):
        relative = str(path.relative_to(root))
        assert relative.startswith('CriticalEmbedding/NewBatch01/')
        if args.scope != 'UnitImmersion':
            assert '/UnitImmersion/' not in relative
        if args.scope != 'UnitMeasure':
            assert '/UnitMeasure/' not in relative
        if args.scope != 'GramFamily':
            assert '/GramFamily/' not in relative
        if args.scope != 'FamilySublevel':
            assert '/FamilySublevel/' not in relative
        if args.scope != 'ReferenceFamily':
            assert '/ReferenceFamily/' not in relative
        if args.scope != 'ReferenceSublevel':
            assert '/ReferenceSublevel/' not in relative
        if args.scope != 'RadialImmersion':
            assert '/RadialImmersion/' not in relative
        if args.scope != 'GramCoefficients':
            assert '/GramCoefficients/' not in relative
        if args.scope != 'RadialMeasure':
            assert '/RadialMeasure/' not in relative
        if args.scope != 'NativeGram':
            assert '/NativeGram/' not in relative
        if args.scope != 'RadialSublevel':
            assert '/RadialSublevel/' not in relative
        if args.scope != 'NativeSublevel':
            assert '/NativeSublevel/' not in relative
        if args.scope != 'ReferenceImmersion':
            assert '/ReferenceImmersion/' not in relative
        if args.scope != 'RadialFamilySublevel':
            assert '/RadialFamilySublevel/' not in relative
        if args.scope != 'NativeRadialSublevel':
            assert '/NativeRadialSublevel/' not in relative
        if args.scope != 'MovingPencil':
            assert '/MovingPencil/' not in relative
        if args.scope != 'RadialFamilyImmersion':
            assert '/RadialFamilyImmersion/' not in relative
        if args.scope != 'MovingSchur':
            assert '/MovingSchur/' not in relative
        if args.scope != 'MovingGram':
            assert '/MovingGram/' not in relative
        if args.scope != 'NativeRadialImmersion':
            assert '/NativeRadialImmersion/' not in relative
        if args.scope != 'SchurScaling':
            assert '/SchurScaling/' not in relative
        assert '/NativeRadialMeasure/' not in relative
        if args.scope != 'SchurNormalTransport':
            assert '/SchurNormalTransport/' not in relative
        if args.scope != 'RecenteredSchur':
            assert '/RecenteredSchur/' not in relative
        if args.scope != 'NativeOrdinaryFamily':
            assert '/NativeOrdinaryFamily/' not in relative
        if args.scope != 'PencilGeometry':
            assert '/RadialHosts/' not in relative
            assert '/ImmersedPencils/' not in relative
        if args.scope != 'HostRefinements':
            assert '/HostRefinements/' not in relative
        if args.scope == 'Continuation':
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
    review = {'scope': args.scope, 'gate_attempt': args.gate_attempt,
              'production_sources': source_count,
              'exact_public_declarations': declaration_count,
              'gates': [{key: entry[key] for key in ['name', 'exit_code', 'seconds', 'log_sha256']}
                        for entry in gates['entries']],
              'changed_files': len(files), 'bytes': sum(entry['bytes'] for entry in files),
              'actual_hosts_excluded': args.scope != 'ActualHosts',
              'host_refinements_excluded': args.scope != 'HostRefinements',
              'radial_hosts_excluded': args.scope != 'PencilGeometry',
              'immersed_pencils_excluded': args.scope != 'PencilGeometry',
              'unit_immersion_excluded': args.scope != 'UnitImmersion',
              'unit_measure_excluded': args.scope != 'UnitMeasure',
              'gram_family_excluded': args.scope != 'GramFamily',
              'family_sublevel_excluded': args.scope != 'FamilySublevel',
              'reference_family_excluded': args.scope != 'ReferenceFamily',
              'reference_sublevel_excluded': args.scope != 'ReferenceSublevel',
              'radial_immersion_excluded': args.scope != 'RadialImmersion',
              'gram_coefficients_excluded': args.scope != 'GramCoefficients',
              'radial_measure_excluded': args.scope != 'RadialMeasure',
              'native_gram_excluded': args.scope != 'NativeGram',
              'radial_sublevel_excluded': args.scope != 'RadialSublevel',
              'native_sublevel_excluded': args.scope != 'NativeSublevel',
              'reference_immersion_excluded': args.scope != 'ReferenceImmersion',
              'radial_family_sublevel_excluded': args.scope != 'RadialFamilySublevel',
              'native_radial_sublevel_excluded': args.scope != 'NativeRadialSublevel',
              'moving_pencil_excluded': args.scope != 'MovingPencil',
              'radial_family_immersion_excluded': args.scope != 'RadialFamilyImmersion',
              'moving_schur_excluded': args.scope != 'MovingSchur',
              'moving_gram_excluded': args.scope != 'MovingGram',
              'native_radial_immersion_excluded': args.scope != 'NativeRadialImmersion',
              'schur_scaling_excluded': args.scope != 'SchurScaling',
              'native_radial_measure_excluded': True,
              'schur_normal_transport_excluded': args.scope != 'SchurNormalTransport',
              'recentered_schur_excluded': args.scope != 'RecenteredSchur',
              'native_ordinary_family_excluded': args.scope != 'NativeOrdinaryFamily',
              'main_theorem_proved': False}
    (result / 'preparation-review.json').write_text(json.dumps(review, indent=2) + '\n')
    print(json.dumps(review))


if __name__ == '__main__':
    main()
