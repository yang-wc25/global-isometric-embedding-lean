"""Validate the unfrozen local graph and recorded source linkage; this proves no theorem."""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
graph = json.loads((root / 'dependencies.json').read_text())
nodes = {node['id']: node for node in graph['nodes']}
assert len(nodes) == len(graph['nodes']), 'duplicate node'
assert graph['phase'] == 1 and graph['frozen'] is False
assert graph['owned_path'] == 'CriticalEmbedding/SignedPencils/'
assert hashlib.sha256((root / 'PROOF_BLUEPRINT.md').read_bytes()).hexdigest() == graph['blueprint_sha256']
position = {node: i for i, node in enumerate(graph['topological_order'])}
assert set(position) == set(nodes) and len(position) == len(graph['topological_order'])
leaves = {name for name, node in nodes.items() if node['kind'] == 'proof_leaf'}
edge_count = 0
manifest_names = set()
for node in nodes.values():
    if node['status'] != 'not_proved_in_target_repository':
        manifest_names.update(node.get('evidence_manifests', [node.get('evidence_manifest')]))
declarations = {}
for name in sorted(manifest_names):
    assert name and Path(name).name == name
    checked = json.loads((root / name).read_text())
    declarations[name] = set(checked.get('public_declarations', checked['public_theorems']))
    for item in checked['files']:
        source = root.parents[1] / item['path']
        assert hashlib.sha256(source.read_bytes()).hexdigest() == item['sha256'], item['path']
for name, node in nodes.items():
    for dep in node['dependencies']:
        assert dep in nodes, (name, dep, 'missing dependency')
        assert position[dep] < position[name], (name, dep, 'not acyclic')
    if node['kind'] == 'summary_of_children':
        assert set(node['dependencies']) == {other for other in nodes if other.startswith(name + '.')}
    else:
        assert set(node['dependencies']) <= leaves
        edge_count += len(node['dependencies'])
    assert set(node['external_obligations']) <= set(graph['external_obligations'])
    assert 'E01' not in node['external_obligations'], 'Endpoint cannot feed its own prerequisites'
    assert node['status'] in {
        'not_proved_in_target_repository', 'partial_kernel_checked', 'locally_kernel_checked'}
    if node['status'] != 'not_proved_in_target_repository':
        evidence = node.get('evidence_manifests', [node.get('evidence_manifest')])
        assert evidence and set(evidence) <= manifest_names
        supported = set().union(*(declarations[item] for item in evidence))
        assert set(node['checked_declarations']) <= supported, (name, 'unrecorded declaration')
        assert node['continuation_note']
    if node['status'] == 'locally_kernel_checked':
        assert node['checked_declarations'], (name, 'missing kernel theorem')

print(json.dumps({
    'nodes': len(nodes), 'summary_nodes': len(nodes) - len(leaves),
    'proof_leaves': len(leaves), 'leaf_edges': edge_count,
    'acyclic': True, 'proof_of_global_theorem': False,
    'local_results_kernel_checked': sum(n['status'] == 'locally_kernel_checked' for n in nodes.values()),
    'partial_results_kernel_checked': sum(n['status'] == 'partial_kernel_checked' for n in nodes.values()),
    'blueprint_sha256': graph['blueprint_sha256'],
    'dependencies_sha256': hashlib.sha256((root / 'dependencies.json').read_bytes()).hexdigest(),
}, indent=2))
