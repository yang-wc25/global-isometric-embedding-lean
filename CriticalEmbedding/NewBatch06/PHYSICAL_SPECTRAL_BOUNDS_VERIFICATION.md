# Verification of uniform actual signed spectral bounds

The tenth source group contains exactly one public theorem in one production
source and one independent check. From the same prescribed U,V,H on a compact
time guard, it obtains one closed parameter ball and common positive lower
and finite upper bounds for both actual signed spectral magnitudes. The
pointwise physical Gram identity is proved internally; no continuity of H
or its square root, or preassigned spectral bound, is required.

## Actual complete gate

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.064 s |
| lake-explicit | 0 | 7.570 s |
| lake-default | 0 | 1.980 s |
| strict-axioms | 0 | 2.071 s |

All commands use the pinned Lean4.35.0 and packages under the original
shared compiler lock. The explicit target is PhysicalSpectralBoundsChecks.
The strict command is a new Lean process with -j1 -DwarningAsError=true.
Legacy Lake advice stays in the raw output; default target still only
defines the unrestricted theorem proposition and does not prove it.

## Immutable checked sources

| Source | SHA-256 before and after |
|---|---|
| PhysicalSpectralBounds.lean | `01e8a898deeb8e962988e46ce53a9c9db09f97aadfb04afb3434d25baa1a4098` |
| PhysicalSpectralBoundsChecks.lean | `f82050c27338d5feedb0644777fe40e452c9cc99191343571888bf647189b59c` |

Both hashes matched before and after. The exact single public name occurs
once as a full signature and once in the transitive axiom report. Only
propext, Classical.choice and Quot.sound occur. Independent review is
PHYSICAL_SPECTRAL_BOUNDS_AUDIT.md, SHA-256
`c33ebff9992f4a6b6c9843f761fce885bd6c76fec10f74eb0ae99365e7b06401`.
The result SHA-256 is
`68433e2def0b5205e9f0f6262fbc06d07641b0a6c7b18c0f7b0033696406e52f`;
the strict raw log SHA-256 is
`bf58d03da4cd4ba94387130f149a0d0f7a94209f859a700f90c2b03f65fe00c2`.
Full raw output: logs/20261205T195031.589203Z-physical-spectral-bounds-prepublication/.

## Preserved failure and precise scope

The first actual Lake invocation exited1 in12.847 seconds. It did build
the original compact reserve dependency, but the new source still had
local composition inference, reciprocal numerator and rewriting errors.
The whole raw log, result and exact failed source bytes are retained in
logs/attempts/20261205T192712.944742Z-PhysicalSpectralBounds-lake-strict/.
After local proof repairs the unchanged public statement passed strict
Lean in2.826 seconds, then the complete gate above. No failed invocation
is counted as a proof or used to infer success of a containing group.

The parameter space may be any pseudometric space and the compact time
set may be empty. One application of the original finiteWindowReserve
handles both signs and their reciprocal readings. The bound C=1+c+1/c
also ensures c<C for an empty guard. This is a numerical reserve for the
same actual weighted operator; it is not a Diophantine condition, a physical
family constructor or the unrestricted main theorem.

Run verify_physical_spectral_bounds.py with --toolchain-bin when needed.
Its publication CAS, full content readback and independent downloaded build
will be recorded when performed. H17 and all certificate, smooth-time and
arithmetic consumers retain separate exact-name verification scopes.

## Actual publication and downloaded rebuild

Commit `f0f965ac118b79ad2f1ed8d42d93ccee5dee058b` was CAS-published
with exact parent `65098f81cc11a8cfa7ca03aca12137fb846bb605` and force=false.
All28 changed paths passed complete content and Git blob readback; the
compare result contains exactly those28 paths. In the initially empty-build
downloaded snapshot, the downloaded verifier passed versions, explicit Lake,
default Lake and strict axioms in0.065/25.705/7.091/2.027 seconds. Both
sources stayed unchanged; exactly one signature and one axiom query matched
the expected theorem, using only the standard three axioms.

The complete result and raw output are preserved in
logs/20261205T200741.424872Z-postpublication-f0f965a/ and
tenth-publication-readback.json. Result SHA-256:
`ba0b963dbdf318fc0940da082b886f0578b4a96f23e75af99279fab3e092f06f`.
