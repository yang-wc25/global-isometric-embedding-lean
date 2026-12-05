#!/usr/bin/env python3
"""Match the 20-source package against actual archived kernel-query outputs.

This is a source/receipt consistency check, not an alternative to Lean or Lake.
The independently registered Transfer continuation is outside this frozen scope.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re

from build_local import uncomment

ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / 'CriticalEmbedding/NewBatch09'
CHECKS = [
    ('IndependentChecks', 'Logs/b09-independent-full.log'),
    ('ContinuationChecks', 'Logs/continuation-dag-first/ContinuationChecks.log'),
    ('AtlasLimitChecks', 'Logs/continuation-dag-first/AtlasLimitChecks.log'),
]


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def qualify(name: str) -> str:
    return name if name.startswith(('CriticalEmbedding.', 'GlobalEmbedding.')) else 'CriticalEmbedding.NewBatch09.' + name


def main() -> int:
    first = json.loads((PACKAGE / 'Logs/source-scan.json').read_text())
    expected = {Path(r['path']).stem: r['sha256'] for r in first['sources']}
    audits = []
    for filename in ('continuation-audit-all.json', 'continuation-audit-atlas.json'):
        record = json.loads((PACKAGE / 'Logs' / filename).read_text())
        assert record['exit_code'] == 0
        expected.update(record['producer_sources_sha256'])
        expected[record['module']] = record['source_sha256']
        assert sha((ROOT / record['raw_log']).read_bytes()) == record['raw_log_sha256']
        audits.append(filename)
    public = []
    sources = []
    forbidden = []
    changed = []
    for module, frozen in sorted(expected.items()):
        path = PACKAGE / (module + '.lean')
        data = path.read_bytes()
        text = uncomment(data.decode())
        names = re.findall(r'^\s*(?:@\[[^\n]*\]\s*)?(?:theorem|def)\s+([\w.]+)', text, re.M)
        public.extend(qualify(n) for n in names)
        forbidden.extend((module, m.group(0)) for m in re.finditer(
            r'\b(?:sorry|admit|sorryAx)\b|^\s*(?:axiom|opaque|constant)\s', text, re.M))
        if sha(data) != frozen:
            changed.append(module)
        sources.append(dict(path=str(path.relative_to(ROOT)), bytes=len(data), sha256=sha(data),
                            git_blob_sha1=hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
                            public_declarations=[qualify(n) for n in names]))
    queries = []
    results = []
    logs = []
    for module, relative in CHECKS:
        requested = [qualify(n) for n in re.findall(r'^#print axioms\s+(\S+)',
                     (PACKAGE / (module + '.lean')).read_text(), re.M)]
        data = (PACKAGE / relative).read_bytes()
        log = data.decode()
        parsed = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
        parsed.extend((n, '') for n in re.findall(r"'([^']+)' does not depend on any axioms", log))
        logs.append(dict(module=module, path=str((PACKAGE / relative).relative_to(ROOT)),
                         sha256=sha(data), queries=len(requested), results=len(parsed),
                         missing=sorted(set(requested) - {n for n, _ in parsed}),
                         extra=sorted({n for n, _ in parsed} - set(requested))))
        queries.extend(requested)
        results.extend(parsed)
    axioms = sorted({a.strip() for _, group in results for a in group.split(',') if a.strip()})
    queried = set(queries)
    report = dict(scope='Twenty frozen Gram/finite-observing-atlas sources only; no Theorem 1 or Transfer claim',
                  sources=sources, source_count=len(sources), public_declaration_count=len(public),
                  query_count=len(queries), result_count=len(results), logs=logs,
                  reused_external_queries=sorted(queried - set(public)),
                  public_without_query=sorted(set(public) - queried),
                  public_duplicates=sorted(n for n in set(public) if public.count(n) != 1),
                  changed_since_strict_checks=changed, forbidden_tokens=forbidden, axioms=axioms,
                  independent_receipts=audits)
    report['passed'] = (not forbidden and not changed and not report['public_without_query'] and
                        not report['public_duplicates'] and len(queries) == len(results) and
                        all(not l['missing'] and not l['extra'] for l in logs) and
                        set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'})
    (PACKAGE / 'Logs/continuation-source-scan.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'sources'}, indent=2))
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
