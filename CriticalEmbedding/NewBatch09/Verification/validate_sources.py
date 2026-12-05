#!/usr/bin/env python3
"""Check the frozen B09 source manifest and independent axiom-query coverage.

This lexical check supplements the real Lean build and kernel axiom output.
It is not a replacement for either verification step.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re

from build_local import uncomment

ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / 'CriticalEmbedding/NewBatch09'
SOURCES = [
    'BilinearSeries.lean', 'GramOperators.lean', 'ChartGramSeries.lean',
    'PhysicalGramSeries.lean', 'RectangularLimits.lean', 'TensorGramSeries.lean',
    'FullPhysicalGramSeries.lean', 'NativePhysicalGramSeries.lean',
    'SymmetricGramSeries.lean', 'IndependentChecks.lean',
]


def main() -> None:
    records = []
    declarations = []
    forbidden = []
    for name in SOURCES:
        path = PACKAGE / name
        data = path.read_bytes()
        text = uncomment(data.decode())
        declarations.extend(re.findall(
            r'^\s*(?:@\[[^\n]*\]\s*)?(?:theorem|def)\s+([\w.]+)', text, re.M))
        forbidden.extend((name, match.group(0)) for match in re.finditer(
            r'\b(?:sorry|admit|sorryAx)\b|^\s*(?:axiom|opaque|constant)\s', text, re.M))
        records.append(dict(path=str(path.relative_to(ROOT)), bytes=len(data),
                            sha256=hashlib.sha256(data).hexdigest(),
                            git_blob_sha1=hashlib.sha1(
                                b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()))
    checks = (PACKAGE / 'IndependentChecks.lean').read_text()
    queries = re.findall(r'^#print axioms\s+(\S+)', checks, re.M)
    log = (PACKAGE / 'Logs/b09-independent-full.log').read_text()
    results = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    results.extend((name, '') for name in re.findall(
        r"'([^']+)' does not depend on any axioms", log))
    axioms = sorted({item.strip() for _, group in results for item in group.split(',') if item.strip()})
    requested = {q.rsplit('.', 1)[-1] for q in queries}
    observed = {q.rsplit('.', 1)[-1] for q, _ in results}
    report = dict(scope='Frozen first B09 package only; no assertion of Theorem 1',
                  sources=records, public_declarations=declarations,
                  public_declaration_count=len(declarations),
                  axiom_query_count=len(queries), axiom_result_count=len(results),
                  public_without_query=sorted(set(declarations) - requested),
                  missing_results=sorted(requested - observed),
                  extra_results=sorted(observed - requested),
                  forbidden_tokens=forbidden, axioms=axioms)
    report['passed'] = (not forbidden and not report['public_without_query'] and
                        not report['missing_results'] and not report['extra_results'] and
                        len(queries) == len(results) and
                        set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'})
    (PACKAGE / 'Logs/source-scan.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items()
                      if k not in {'sources', 'public_declarations'}}, indent=2))
    if not report['passed']:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
