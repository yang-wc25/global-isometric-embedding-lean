#!/usr/bin/env python3
"""Recompute the frozen material-chart source and kernel-transcript checks."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re

from build_local import uncomment


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / 'CriticalEmbedding/NewBatch09'
LOG = PACKAGE / 'Logs/transfer-third'
MODULES = ('FiniteMaterialCharts', 'BlockResidualBounds', 'Checks',
           'NormalizedMaterialBounds', 'NormalizedChecks')
LOCAL = 'CriticalEmbedding.NewBatch09.'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
RESULT = r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def qualify(name: str) -> str:
    if name.startswith(('CriticalEmbedding.', 'GlobalEmbedding.')):
        return name
    if name.startswith(('Convergence.', 'Endpoint.')):
        return 'CriticalEmbedding.' + name
    return LOCAL + name


def main() -> int:
    receipt = json.loads((LOG / 'receipts.json').read_text())
    sources = {}
    processes = {}
    results = []
    public = []
    errors = []
    lake = (LOG / 'lake.log').read_text()
    if not receipt['passed'] or set(receipt['source_sha256']) != set(MODULES):
        errors.append('unexpected receipt status or source inventory')

    for step in receipt['records']:
        name = step['name']
        path = ROOT / step['log']
        digest = sha(path)
        if (name in processes or path != LOG / (name + '.log') or
                digest != step['log_sha256'] or step['exit_code'] != 0 or
                not step['source_unchanged'] or
                re.search(r'\bsorryAx\b|^error:', path.read_text(), re.M)):
            errors.append('failed process or raw log check: ' + name)
        if name.startswith('strict-') and '-DwarningAsError=true' not in step['command']:
            errors.append('missing strict compiler option: ' + name)
        processes[name] = {'sha256': digest, 'exit_code': step['exit_code'],
                           'source_unchanged': step['source_unchanged']}
    if set(processes) != {'lake', *('strict-' + name for name in MODULES)}:
        errors.append('unexpected process inventory')

    for module in MODULES:
        path = PACKAGE / 'Transfer' / (module + '.lean')
        code = uncomment(path.read_text())
        names = [qualify(n) for n in re.findall(
            r'^\s*(?:@\[[^\n]*\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\s+([\w.]+)',
            code, re.M)]
        forbidden = re.findall(r'\b(?:sorry|admit|sorryAx)\b|'
                               r'\b(?:axiom|opaque|constant)\s+[\w.]+', code)
        digest = sha(path)
        if digest != receipt['source_sha256'].get(module) or forbidden:
            errors.append('changed source or forbidden token: ' + module)
        sources[module] = {'sha256': digest, 'public': names, 'forbidden': forbidden}
        public.extend(names)

        expected = [(line, qualify(m[1])) for line, text in enumerate(code.splitlines(), 1)
                    if (m := re.fullmatch(r'\s*#print axioms\s+([\w.]+)\s*', text))]
        strict = (LOG / ('strict-' + module + '.log')).read_text()
        actual = re.findall('^' + RESULT, strict, re.M)
        actual.extend((name, '') for name in re.findall(
            r"^'([^']+)' does not depend on any axioms", strict, re.M))
        if [name for name, _ in actual] != [name for _, name in expected]:
            errors.append('strict query names/order: ' + module)
        for (line, name), (_, group) in zip(expected, actual):
            axioms = sorted(a.strip() for a in group.split(','))
            location = f'info: {path.relative_to(ROOT)}:{line}:0: '
            found = re.search('^' + re.escape(location) + RESULT, lake, re.M)
            if (not found or found[1] != name or
                    sorted(a.strip() for a in found[2].split(',')) != axioms or
                    set(axioms) != STANDARD):
                errors.append('Lake or axiom mismatch: ' + name)
            results.append({'module': module, 'line': line, 'name': name, 'axioms': axioms})

    queried = {row['name'] for row in results}
    if (len(public) != 10 or len(set(public)) != len(public) or len(results) != 14 or
            len(queried) != len(results) or not set(public) <= queried):
        errors.append('public declaration or query coverage')
    report = {'scope': 'TR1–5', 'base_main': receipt['base_main'], 'sources': sources,
              'processes': processes, 'process_receipt_sha256': sha(LOG / 'receipts.json'),
              'public_declaration_count': len(public), 'query_count': len(results),
              'external_queries': sorted(queried - set(public)), 'results': results,
              'errors': errors, 'passed': not errors}
    (PACKAGE / 'Logs/transfer-source-scan.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: report[k] for k in ('public_declaration_count', 'query_count', 'errors', 'passed')}))
    return int(bool(errors))


if __name__ == '__main__':
    raise SystemExit(main())
