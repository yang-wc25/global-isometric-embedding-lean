#!/usr/bin/env python3
"""Inventory owned source and declared imports; compilation is a separate gate.

The output makes no build-success claim. It keeps proof-token scanning separate
from actual compiler and axiom receipts. Historical failed logs are not sources.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[3]
OWNED = ROOT / 'CriticalEmbedding/NewBatch08'
SCOPES = {
    'packet': ['PacketWeights', 'PacketPairJets', 'PacketFamilyJets',
               'NativePacketFamily', 'PacketShellSum', 'PacketShellPairSum',
               'SchwartzPacketJets', 'ComplexNeutralPair', 'NeutralPacketJets',
               'FiniteSchwartzOverlap', 'Checks'],
    'shoulder': ['GuardedSqrt', 'GuardedSqrtChart', 'GuardedSqrtJets',
                 'GuardedSqrtLocalJets', 'FiniteCorrectionTail',
                 'FiniteCorrectionTailJets', 'FiniteGuardedSqrt',
                 'FiniteGuardedSqrtLocalJets', 'GuardedSqrtChecks'],
    'multiplier': ['SampledPacketPrices', 'SampledDiagonalJets',
                   'ObservationMultiplierJets', 'MultiplierChecks'],
    'sampling': ['SampledPacketPrices', 'SampledDiagonalJets',
                 'WeightedSampledDiagonalJets', 'FiniteGuardedIntensityBounds',
                 'FiniteGuardedSampledDiagonal'],
    'continuation': ['SampledPacketPrices', 'SampledDiagonalJets',
                     'WeightedSampledDiagonalJets', 'ObservationMultiplierJets',
                     'ObservationCutoffTail', 'ObservationMultiplierFamily',
                     'FiniteGuardedIntensityBounds', 'FiniteGuardedSampledDiagonal',
                     'MultiplierChecks', 'MultiplierFamilyChecks'],
    'covector': ['TangentCovectorCutoff', 'ProjectedCovectorCutoff', 'CovectorCutoffChecks'],
    'grid': ['NativeGridCounting', 'FiniteGuardedGridDiagonal', 'NativeGridCountingChecks'],
    'forcing': ['ForcingSupportedCutoff', 'ForcingSupportedCutoffChecks'],
    'kernel': ['ObservationKernelCutoff', 'ObservationKernelCutoffChecks'],
    'hermitian': ['HermitianKernelCutoff', 'HermitianKernelCutoffChecks'],
    'center': ['ContinuousCenterEnvelope', 'ContinuousCenterEnvelopeChecks'],
    'moving': ['ForcingSupportedCutoffJets', 'ForcingSupportedCutoffJetsChecks'],
    'centerkernel': ['HermitianCenterIntegral', 'HermitianCenterIntegralChecks'],
    'observer': ['ObserverCenterDerivative', 'ObserverCenterDerivativeChecks'],
    'annulus': ['ForcingSupportedCutoffAnnulus', 'ForcingSupportedCutoffAnnulusChecks'],
    'mapped': ['MappedGridCounting', 'MappedGridCountingChecks'],
}


def code_only(source):
    """Discard nested Lean comments and string literals, preserving newlines."""
    out = []
    i = 0
    depth = 0
    quoted = False
    while i < len(source):
        pair = source[i:i + 2]
        c = source[i]
        if depth:
            if pair == '/-':
                depth += 1
                i += 2
                continue
            if pair == '-/':
                depth -= 1
                i += 2
                continue
            out.append('\n' if c == '\n' else ' ')
            i += 1
            continue
        if quoted:
            if c == '\\':
                out.extend('  ')
                i += 2
                continue
            if c == '"':
                quoted = False
            out.append('\n' if c == '\n' else ' ')
            i += 1
            continue
        if pair == '/-':
            depth = 1
            out.extend('  ')
            i += 2
        elif pair == '--':
            j = source.find('\n', i)
            if j == -1:
                break
            out.extend(' ' * (j - i))
            i = j
        elif c == '"':
            quoted = True
            out.append(' ')
            i += 1
        else:
            out.append(c)
            i += 1
    if depth or quoted:
        raise ValueError('Unclosed comment or string in source inventory')
    return ''.join(out)


def resolve_module(name):
    relative = Path(*name.split('.')).with_suffix('.lean')
    candidates = [ROOT / relative,
                  ROOT / '.lake/packages/mathlib' / relative,
                  ROOT / '.lake/packages/globalEmbedding/src/Foundations' / relative]
    for candidate in candidates:
        if candidate.is_file():
            b = candidate.read_bytes()
            return {'source': str(candidate),
                    'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}
    return None


parser = argparse.ArgumentParser()
parser.add_argument('scope', choices=[*SCOPES, 'all'])
parser.add_argument('--output', required=True)
args = parser.parse_args()
names = SCOPES.get(args.scope)
if names is None:
    names = ['.'.join(p.relative_to(OWNED).with_suffix('').parts)
             for p in sorted(OWNED.rglob('*.lean'))]
rows = []
all_findings = []
for name in names:
    path = OWNED / Path(*name.split('.')).with_suffix('.lean')
    b = path.read_bytes()
    code = code_only(b.decode('utf-8'))
    imports = re.findall(r'^(?:public )?import\s+(\S+)', code, re.M)
    declarations = [{'kind': kind, 'name': decl} for kind, decl in
                    re.findall(r'^(?:(?:noncomputable|protected)\s+)?'
                               r'(theorem|lemma|def|abbrev|structure)\s+([\w\u0080-\uffff]+)',
                               code, re.M)]
    findings = []
    for lineno, line in enumerate(code.splitlines(), 1):
        for token in re.findall(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b', line):
            findings.append({'line': lineno, 'token': token})
    relative = str(path.relative_to(ROOT))
    all_findings.extend({'path': relative, **f} for f in findings)
    rows.append({'module': 'CriticalEmbedding.NewBatch08.' + name,
                 'path': relative, 'sha256': hashlib.sha256(b).hexdigest(),
                 'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
                 'imports': [{'module': n, 'resolved': resolve_module(n)} for n in imports],
                 'public_declarations': declarations,
                 'axiom_queries': re.findall(r'^#print axioms\s+(\S+)', code, re.M),
                 'findings': findings})
result = {'scope': args.scope, 'verification_scope':
          'Source inventory only; use actual strict compiler and axiom receipts for proof status.',
          'modules': rows, 'forbidden_source_tokens': all_findings}
Path(args.output).write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n')
print(json.dumps({'scope': args.scope, 'modules': len(rows),
                  'public_declarations': sum(len(r['public_declarations']) for r in rows),
                  'forbidden_source_tokens': all_findings}, ensure_ascii=False))
raise SystemExit(1 if all_findings else 0)
