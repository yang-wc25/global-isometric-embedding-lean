"""Check an explicit source snapshot and the kernel's printed axiom dependencies."""

import hashlib
import json
from pathlib import Path
import re
import sys


def lean_code(text):
    """Remove nested Lean comments and string contents before keyword inspection."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1
                i += 2
            elif text.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif text.startswith('/-', i):
            depth = 1
            i += 2
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            i += 1
            while i < len(text) and text[i] != '"':
                i += 2 if text[i] == '\\' else 1
            i += 1
            out.append(' ')
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


root = Path.cwd()
snapshot = json.loads(Path(sys.argv[1]).read_text())
for entry in snapshot['files']:
    data = (root / entry['path']).read_bytes()
    digest = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    assert digest == entry['blob_sha'], entry['path']
    code = lean_code(data.decode())
    assert not re.search(r'\b(sorry|admit|native_decide|unsafe)\b', code), entry['path']
    assert not re.search(r'^\s*(?:(?:private|public)\s+)?axiom\s', code, re.M), entry['path']

receipt = {'source_files': len(snapshot['files']), 'source_hashes_match': True,
           'forbidden_proof_tokens': 0}
if len(sys.argv) > 2:
    log = Path(sys.argv[2]).read_text()
    found = {name: [a.strip() for a in axioms.split(',') if a.strip()]
             for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)}
    found.update({name: [] for name in re.findall(
        r"'([^']+)' does not depend on any axioms", log)})
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    for name in snapshot['declarations']:
        assert name in found, name
        assert set(found[name]) <= allowed, (name, found[name])
    receipt.update({'printed_declarations': len(snapshot['declarations']),
                    'printed_theorems': len(snapshot.get('theorems', snapshot['declarations'])),
                    'printed_constructions': len(snapshot.get('constructions', [])),
                    'only_standard_axioms': True})
print(json.dumps(receipt, indent=2))
