#!/usr/bin/env python3
"""Verify the NS, PN and LN sources against their archived Lake and strict Lean runs."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re

from build_local import uncomment


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / 'CriticalEmbedding/NewBatch09'
LOGS = PACKAGE / 'Logs/strain-third'
MODULES = ('HessianPair', 'NormalStrainJets', 'ChartNormalStrain', 'Checks',
           'ProjectedHessianPair', 'ProjectedNormalStrain', 'InitialShapeStrain', 'ProjectedChecks',
           'LocalShapeRegularity', 'LocalNormalStrain', 'InitialWeightedStrain', 'LocalChecks')
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
RESULT = r"'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
DECLARATION = re.compile(
    r'^\s*(?:@\[[^\n]*\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\s+([\w.]+)', re.M)
FORBIDDEN = re.compile(r'\b(?:sorry|admit|sorryAx)\b|\b(?:axiom|opaque|constant)\s+[\w.]+')


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def qualify(name: str) -> str:
    if name.startswith(('Nat.', 'GlobalEmbedding.', 'CriticalEmbedding.')):
        return name
    if name.startswith('Installation.'):
        return 'CriticalEmbedding.' + name
    return 'CriticalEmbedding.NewBatch09.' + name


def axiom_set(group: str | None) -> set[str]:
    return {entry.strip() for entry in (group or '').split(',') if entry.strip()}


def main() -> int:
    receipt = json.loads((LOGS / 'receipts.json').read_text())
    if not receipt.get('passed') or set(receipt['source_sha256']) != set(MODULES):
        raise SystemExit('A complete successful twelve-source receipt is required.')
    errors = []
    processes = {}
    for step in receipt['records']:
        name = step['name']
        path = ROOT / step['log']
        digest = sha(path)
        valid = (name not in processes and path == LOGS / (name + '.log') and
                 digest == step['log_sha256'] and step['exit_code'] == 0 and step['source_unchanged'] and
                 not re.search(r'\bsorryAx\b|^error:', path.read_text(), re.M))
        if name.startswith('strict-'):
            valid = valid and '-DwarningAsError=true' in step['command']
        if not valid:
            errors.append('process or raw log mismatch: ' + name)
        processes[name] = {'sha256': digest, 'exit_code': step['exit_code'],
                           'source_unchanged': step['source_unchanged']}
    if set(processes) != {'lake', *('strict-' + name for name in MODULES)}:
        errors.append('unexpected process inventory')

    lake = (LOGS / 'lake.log').read_text()
    lake_entries = re.findall(
        r'^info: (CriticalEmbedding/NewBatch09/Normal/\w+\.lean):(\d+):0: ' + RESULT, lake, re.M)
    locations = {(filename, int(line)): (name, axiom_set(group))
                 for filename, line, name, group in lake_entries}
    if len(locations) != len(lake_entries):
        errors.append('duplicate Lake source locations')
    all_public = []
    all_queries = []
    all_axioms = set()
    sources = {}
    for module in MODULES:
        path = PACKAGE / 'Normal' / (module + '.lean')
        code = uncomment(path.read_text())
        public = [qualify(name) for name in DECLARATION.findall(code)]
        all_public.extend(public)
        forbidden = FORBIDDEN.findall(code)
        digest = sha(path)
        if digest != receipt['source_sha256'][module] or forbidden:
            errors.append('source changed or contains forbidden token: ' + module)
        expected = [(line, qualify(m[1])) for line, text in enumerate(code.splitlines(), 1)
                    if (m := re.fullmatch(r'\s*#print axioms\s+([\w.]+)\s*', text))]
        strict = (LOGS / ('strict-' + module + '.log')).read_text()
        observed = [(name, axiom_set(group)) for name, group in re.findall('^' + RESULT, strict, re.M)]
        if [name for name, _ in observed] != [name for _, name in expected]:
            errors.append('strict names or query order: ' + module)
        checked = []
        for (line, name), actual in zip(expected, observed):
            if locations.get((str(path.relative_to(ROOT)), line)) != actual or not actual[1] <= STANDARD:
                errors.append('Lake source line, declaration or axioms: ' + name)
            checked.append({'line': line, 'name': name, 'axioms': sorted(actual[1])})
            all_axioms.update(actual[1])
            all_queries.append(name)
        sources[module] = {'sha256': digest, 'public': public, 'forbidden': forbidden, 'checks': checked}

    if (len(set(all_public)) != len(all_public) or len(set(all_queries)) != len(all_queries) or
            len(all_queries) != 34 or not set(all_public) <= set(all_queries) or len(locations) != len(all_queries)):
        errors.append('public declaration or query coverage')
    report = {'scope': 'B09 NS1–4, PN1–4, LN1–4', 'base_main': receipt['base_main'], 'sources': sources,
              'processes': processes, 'process_receipt_sha256': sha(LOGS / 'receipts.json'),
              'public_declaration_count': len(all_public), 'query_count': len(all_queries),
              'external_queries': sorted(set(all_queries) - set(all_public)), 'axioms': sorted(all_axioms),
              'errors': errors, 'passed': not errors}
    (PACKAGE / 'Logs/strain-source-scan.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: report[k] for k in ('public_declaration_count', 'query_count', 'errors', 'passed')}))
    return int(bool(errors))


if __name__ == '__main__':
    raise SystemExit(main())
