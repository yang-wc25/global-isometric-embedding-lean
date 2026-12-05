# Joint import verification of the 91 published B10 declarations

This phase-one plan fixes a single import environment in which Lean can query the 91 declarations already published by B10. Eight successful receipts establish the results of their separate verification runs. The proposed joint strict elaboration has yet to run. No new mathematical declaration is planned. The complete inventory gives each qualified name, its kind, source path and line, source Git blob, earliest B10 release containing that blob and successful historical receipt. [Machine-readable inventory](published-integration-manifest.json)

## Published scope

| Successful receipt | Distinct declarations | Release containing the statement |
| --- | ---: | --- |
| [core](verification/core-2026-12-05/receipt.json) | 46 | [fd305bfd](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/fd305bfd033c7263af928a9a93cc68c01304e10d) |
| [extensions](verification/extensions-2026-12-05/round-5/receipt.json) | 24 | [a2126358](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/a2126358e256146e65a78694361cb055e4707511) includes 12 already present at [7181940a](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/7181940ad1f671f73dd4bacb3622b8fb40455a5b) |
| [T7g](verification/restriction-2026-12-05/round-3/receipt.json) | 5 | [7bc329d7](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/7bc329d760d57ccbd41e2f7ea2b3a3688fbacb55) |
| [T8](verification/stabilized-normal-2026-12-05/round-5/receipt.json) | 8 | [76c54a39](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/76c54a399448c57ae01f35382b5da9eb8a97722d) |
| [T9](verification/wick-2026-12-05/round-3/receipt.json) | 5 | [3e63b49e](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/3e63b49e978619294777fbfe4bb9a4aef6423f16) |
| [T10](verification/substitution-derivative-2026-12-05/round-2/receipt.json) | 1 | [72b57b61](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/72b57b61356d763029a4da446841def3339f924e) |
| [T11](verification/factorial-pairing-2026-12-05/round-3/receipt.json) | 1 | [5806c1e8](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/5806c1e8f4349fe4f8ccd2213a8f277131dedc2d) |
| [T12](verification/substitution-degree-2026-12-05/round-2/receipt.json) | 1 | [68fdb245](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/68fdb24509ff610194b2356d2b1e81c59b97f8b8) |

The native qualified-name sets of these eight receipts are disjoint. Their union has 74 theorems and 17 definitions. Four theorems have the namespace `CriticalEmbedding.NewBatch10.Checks`. Three are defined in `Checks.lean` and the fourth in `CancellationChecks.lean`. Anonymous consumer examples contribute no names. The source identification was checked against the immutable B10 directory at each of the nine release commits, including the earlier tangent subset. All 91 declarations have an existing source location and an earlier native report with exactly `propext`, `Classical.choice` and `Quot.sound`.

## Two proposed files

`PublishedAll.lean` contains the following seven imports in order, under the existing `CriticalEmbedding.NewBatch10` prefix. Each witness in the table becomes unreachable if its row is omitted. A scan of all 29 top-level B10 Lean modules in the fixed release finds none whose import closure contains two of the seven witnesses. Seven is therefore minimal among direct imports from those 29 modules.

| Direct import | Example declaration requiring it | Names lost on omission |
| --- | --- | ---: |
| [CancellationChecks](CancellationChecks.lean) | `Checks.critical_injection_gram_from_stable_trivialization` | 13 |
| [TangentStableCompatibility](TangentStableCompatibility.lean) | `exists_critical_stable_trivialization_with_tangent_restriction` | 25 |
| [StabilizedNormalSections](StabilizedNormalSections.lean) | `contMDiff_stabilizedNormalSection` | 8 |
| [HermiteWickOperators](HermiteWickOperators.lean) | `pderiv_hermiteWickEquiv` | 5 |
| [PolynomialSubstitutionDerivative](PolynomialSubstitutionDerivative.lean) | `pderiv_bind₁` | 1 |
| [PolynomialFactorialPairing](PolynomialFactorialPairing.lean) | `factorialCoeffPairing_X_mul` | 1 |
| [PolynomialSubstitutionDegree](PolynomialSubstitutionDegree.lean) | `totalDegree_bind₁_le` | 1 |

`PublishedChecks.lean` imports only `CriticalEmbedding.NewBatch10.PublishedAll`. Its executable contents are 91 fully qualified native `#print axioms` queries and 91 fully qualified `#check @…` queries, one of each for every name. The manifest fixes both lists and their order. They cover all 17 definitions and all 74 theorems, including the four historical named regressions. Both files have zero definitions, theorems, instances or aliases. The published core `All.lean` retains its historical two-import contract. The fixed four named regressions remain usable from the proposed joint root.

## Source and instance audit

Starting at the seven imports and following Lean source import headers yields **59 project modules**. They comprise 22 B10 modules, 11 Foundations, 10 Reference, six Correction, five B02 and five Installation. The manifest records all 59 paths, blobs, project import edges and immediate external imports. Its 83 distinct external entry modules resolve under the fixed Lean, Mathlib and GlobalEmbedding dependencies. The package pins come from the checked-in Lake manifest. This source graph was compared against the complete repository tree at `68fdb24509ff610194b2356d2b1e81c59b97f8b8`. Subsequent immutable trees `733bfa5bdec9e204b0dea2564f4fed6877e9a47b`, `af9f54d0abf6e2ab50731e6732bcd35d55bf808b` and `f7259096ee141996594fd06b59638a3c67a1639f` have identical blobs for every audit input. [Published T12 tree](https://github.com/yang-wc25/global-isometric-embedding-lean/tree/68fdb24509ff610194b2356d2b1e81c59b97f8b8) · [Dependency manifest](../../lake-manifest.json)

The four excluded B10 draft modules are `PuncturedSphereTransport`, `OmittedSpherePoint`, `ComplementFrame` and `StableCancellation`. Their names and historical attempt or verification paths are absent from the 59-module graph. The published external module `Reference.InterfaceDraft` **is** present through `StabilizedNormalSections → Reference.CriticalSeed → Reference.HeightExistence → Reference.InterfaceDraft`. It defines propositions including `horizontalStart` and `approximationContract`. The published `Reference.Checks.Inventory` is also transitive. The root target defines `PrescribedMetricTarget : Prop`. Importing these definitions supplies the propositions. A proof of Theorem 1 remains open. [External contract source](../Reference/InterfaceDraft.lean) · [Root target](../Foundations/Target.lean)

B01 reported that separately successful entries collided at joint import because two file-level anonymous local instances produced the same environment name. The colliding modules are outside this closure. The 59 source files contain 14 file-level instance commands, all explicitly named and marked `private local`. Two are B10's `cotangentNorm` and `cotangentSpace`. The other twelve occur in Foundations' `NormalBundle`, `StressBundleCore` and `StressMetric`. All 14 identifiers differ. The manifest lists their source lines. Other declaration elaboration and dependency-generated environment names still require Lean's joint import check. [B01 failure report](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7445566567)

A token scan over the 59 source files after stripping nested Lean comments found zero occurrences of `sorry`, `admit`, `sorryAx`, `axiom`, `unsafe`, `implemented_by` and `native_decide`. The individual native reports cover the specified set of 91 declarations. Other propositions imported through the project or its packages have their own proof status.

## Frozen controls and acceptance

| Existing control | Git blob at the reference commit |
| --- | --- |
| `lakefile.lean` | `2828c4903efb104bdf07630ebc7ebe733de92d07` |
| `lake-manifest.json` | `a6c3c72629c4c9cf5736e04bae9707f7ec47f9b0` |
| `lean-toolchain` | `a6aff065db2882c535684f8c5bcd4f16e9a23915` |
| `CriticalEmbedding.lean` | `d7b2493ce2fe760d1fb1ff320162a4323aa50853` |
| `CriticalEmbedding/Foundations/Target.lean` | `ed0881b479ad7be23df395174b1b3fe962363e71` |

The source graph and the five controls total 63 distinct paths, counting the shared target once. The manifest supplies SHA-256 as well as Git blobs for the controls. Before eventual compilation, check those 63 paths and both proposed source hashes. The planned four commands run in order in the project’s single build queue.

1. Run `lake build CriticalEmbedding.NewBatch10.PublishedAll CriticalEmbedding` to build the dependencies and jointly import the seven roots.
2. Strictly elaborate `PublishedAll.lean` with `lake env lean -j 1 -DwarningAsError=true`.
3. Strictly elaborate `PublishedChecks.lean` with the same flags. Its native output must contain exactly the 91 named axiom reports, each with the three named axioms, and the 91 complete types.
4. Run `lake build CriticalEmbedding.NewBatch10.PublishedChecks CriticalEmbedding`.

Record each raw command log, the exit code, exact snapshots of the two new sources and the final 65 input hashes. Earlier anonymous boundary examples retain their historical results. A failed import retains its diagnostic and stops the run. The integration result can be counted only after all those checks succeed. The count of published mathematical declarations remains 91.

## I1 registration

I1 was registered in Issue #1 at repository revision `6045657af4aab039070d9a3a529b09b1295f27f3`. The registration records the completed comparison of 1,757 published project files and the unchanged blobs of all 63 distinct existing integration inputs. The 9,579-byte plan prefix has Git blob `d723599f79357488337d3d5a06f6398452fc79e0`. Its 105,767-byte manifest has Git blob `37d9a3af655edab379e5776a7d19835ef2e9bdd9`. Registration authorizes the two candidate files and the four verification commands above. At registration the joint entry points had no compiler result. [I1 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7445791165)

## Actual I1 result

Round 1 completed the four registered commands with exit code zero on 5 December 2026, from shared-lock acquisition at 21:42:18.138447 UTC through completion at 21:43:06.107607 UTC. The two Lake invocations reported 3281 and 3282 jobs. The strict observer emitted the 91 registered native axiom reports and 91 fully qualified types in their registered order; all closures were exactly the three standard axioms. All 65 input hashes and the two source snapshots matched. The earlier plan prefix and manifest are preserved. The run adds zero declarations and does not replay the earlier anonymous examples. See [release](PUBLISHED_INTEGRATION_RELEASE.md), [independent audit](PublishedIntegrationAudit.md) and [raw receipt](verification/published-integration-2026-12-05/round-1/receipt.json).
