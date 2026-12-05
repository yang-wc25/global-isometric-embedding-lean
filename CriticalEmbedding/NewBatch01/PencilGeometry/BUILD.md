# Gram readings and immersed pencil hosts: verification scope

The four production sources and seven exact public names are frozen in
[Exports.json](Exports.json). [All.lean](All.lean) imports only those four
sources; [Checks.lean](Checks.lean) queries exactly their seven names. The
requested prescribed-metric embedding theorem remains open.

## What has actually compiled

| Source | Public names | Actual source and query evidence |
|---|---:|---|
| RadialHosts/GramNormalization.lean | 3 | Second strict source run and exact three kernel queries exited 0. Source SHA256 aaf4e745bc2e0bac328b0e094aac1f3f0d77d39f9901fbf02f425d4d2dc39348; producer receipt in RadialHosts/Logs/gram-normalization-receipt.json. |
| ImmersedPencils/Ordinary.lean | 2 | Second strict source run exited 0 in 6.551996 seconds; exact two queries exited 0 in 3.036036 seconds. All 55 source/configuration inputs remained unchanged. Evidence in ImmersedPencils/Logs/strict-02/. |
| ImmersedPencils/Projective.lean | 1 | First strict source run exited 0 with an empty source log. Its exact query is in the shared two-name query below. |
| ImmersedPencils/MixedStress.lean | 1 | First strict source run exited 0 with an empty source log. The exact two-name query exited 0; all three producer commands preserved source hashes. Evidence in ImmersedPencils/Logs/production/. |

Every actual kernel query above returned precisely `propext`,
`Classical.choice` and `Quot.sound`. The Gram first attempt's unused-section
instances and coefficient-wrapper conversion errors, and the ordinary first
attempt's untyped eventual-equality composition error, remain archived as
failures. They were repaired by explicit instance omission and exact types;
no mathematical assumption was added. Failed or skipped commands do not
contribute to the successful count.

## Independent checks and canonical gates

An independent fresh-source batch for AH11 and AH12 has already compiled both
sources and run five exact declarations successfully in 13.678 seconds. Its
query SHA256 is
`145244711c81768cf562c0fb891a36985dae892bfc61d4c6475cc0598a225bdc`.
The two AH13 declarations have a separate fresh independent batch: both
sources and the exact two-name query exited 0 in a 15.153-second batch.
Its raw query SHA256 is
`f33b57f2957f813630c9fefcbea25aaa581ae587f01f26ecbcbac9b570059aa0`.
The independent final review and raw records are collected under this
scope's Audit.md and Logs/independent-*; the disjoint batches cover all seven
names, each with exactly the three standard axioms.

The shared-lock verification runner completed the following actual gates.

| Gate | Result | Elapsed seconds | Raw SHA256 |
|---|---|---:|---|
| Explicit All and Checks | exit 0; 2940 jobs | 36.251688 | `248caf4f9c8fdfb0251c070fd27c2636db370b08f401d4f7ddabfa11e03501ef` |
| Default lake build | exit 0; 2608 jobs | 2.161454 | `150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d` |
| Fresh strict seven-name query | exit 0; all seven exact queries | 2.840955 | `bb78b17e3d290288547055ff4fc92e7584fc94d66d58b8d137f5a56d367341ee` |

The receipt is `../Logs/lake-pencil-geometry-01/receipt.json`, SHA256
`b693a5852e20f81f7dabfc3d5c2994fafa1fe24b59c896c8844ecf4c122ca365`.
All 75 source/configuration inputs were unchanged across the complete run.
The subsequent main synchronization through
`b74fc0943d1597a7ea45ca996b894b68a3b8a6b0` consists of 245 then 29 changed blobs,
with no intersection with those 75 frozen inputs. Both exact-blob
synchronization receipts are retained under Logs/. No pending gate is
counted as a result.

## Same-witness and dimensional boundaries

AH11c takes its raw host once from AH8b. AH12 constructs an enriched original
operator host from the same actual Schur data and ambient inverse; AH13 passes
that very host through the projective and Riesz predicate identities. This
packet does not identify AH11c's existential host with AH13's separate one.
The later UnitImmersion packet performs the combined construction by taking
AH13 once and applying the pointwise AH11a/b operations to that same host.

The free-coordinate witness d is not the host dimension. The model is
RectPivotData(r-2,2,2) times Fin(d), whose full real dimension is derived as
ambient affine dimension minus four or original covector dimension minus
five. Model Haar is not identified with higher-dimensional ambient Haar,
intrinsic area, or the physical sampling law by these seven statements.

UnitImmersion and UnitMeasure source/query files are excluded. The predecessor
four-source, eight-name HostRefinements packet was published as
f4314ecd4a9bc2d461dcf3fb2d6040f71d27ec9a with full 48-file content and Git-blob
readback; its receipt is ../Logs/publication-f4314ecd.json. All publication
paths for the present scope remain under CriticalEmbedding/NewBatch01.
