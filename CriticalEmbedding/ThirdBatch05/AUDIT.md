# Independent review of the marked-root and equator proofs

Five producer sources, their common import, and their reader passed native Lean 4.35.0 checks. A fresh output directory then supplied every locally authored import for nine successful compilations, including the unchanged public target and root entry. The final reader reported exactly `propext`, `Classical.choice`, and `Quot.sound` for all eighteen public names. These comprise thirteen theorems, four definitions and one abbreviation. The prescribed-metric embedding theorem remains open.

The lead ran the native checks. The independent reviewer matched the sources and public types against the phase-one interfaces, parsed the ordered axiom output, and recomputed hashes from the original sources, compiler output and fresh objects. The first eleven-name reader provided four universe-explicit type displays. The later reader also displayed the homotopy and isometry types. The runs used the pinned Lean and Mathlib identities in the committed phase-one plan.

## Earlier eleven-name compiler evidence

Every row below has exit code 0. The command was `lake env lean -j 1 -DwarningAsError=true -o <object> <source>`. The per-file JSON receipts under the named verification directories give the absolute runtime path, working directory, exact command, exit code, and object hash.

| Module | Verification directory | Source SHA-256 |
| --- | --- | --- |
| UniformMarkSeparation | `first-06` | `35e646adcea0fae6ea714948d827be9053dbb6cff9763589f75f853bbced656e` |
| CompactRootExceptions | `first-06` | `8e42b81a32445c6b76cb75a9157e5b70d5585e986106fe1eaa12b213e48ab46b` |
| EquatorialRetraction | `equator-repair-01` | `dce0199dbed69cccba34a1a2943af7c9e582379ce8b134d8c79a5fc43e30d85c` |
| All | `exports-01` | `7890d4f46333d1ac3a466713fc2e6e5030769cf6b52961cdade2380cba4bdb1a` |
| Checks | `exports-01` | `e8f6c3175f16438fbbc4bc6c54dfecc2321aee614d7e7c45f4fa2019f8889f42` |

Attempts `first-01` through `first-05` ended at the shared lock before Lean started. In `first-06`, the earlier EquatorialRetraction source `c8e609d02095073257cbcaa5705047d22f6941c1e6d9eb39f7b86169e4a78ca5` returned exit 1. Strict checking flagged six unused-tactic or unused-simplification-argument diagnostics. The repair removed the redundant continuations following `simp` and `field_simp` and two occurrences of the redundant simplification argument `real_inner_self_eq_norm_sq`. The repaired source passed with the same strict flags and the same public statements. [First attempt](verification/first-06/EquatorialRetraction.log) · [Successful rerun](verification/equator-repair-01/EquatorialRetraction.json)

## Declaration and hypothesis checks

The actual 5,590-byte reader output has SHA-256 `023f9dacbd9ab5330124618588ed8c66a4a3aefeeb2487c53c63c38b0198e456`. The reviewer recomputed this hash and verified the exact ordered list of eleven declarations against the source and the reader. Each name below has the namespace prefix `CriticalEmbedding.ThirdBatch05` and the exact three-axiom closure reported above. [Actual reader output](verification/exports-01/Checks.log) · [Reader receipt](verification/exports-01/Checks.json)

| Declaration | Checked content |
| --- | --- |
| `exists_uniform_mark_chord_lower_of_bound` | Joint strict differentiability at one point and a positive vertical derivative lower bound μ give a μ/2 chord bound on one pair of neighborhoods. Both marks use the same parameter. The source and target spaces have unrestricted dimensions. |
| `isClosed_root_exception_parameters` | For closed relations R and S and compact mark space K, a common open rectangle of fiberwise root uniqueness at each point of R outside S suffices for closedness of the stated exception set. Empty K and points of S outside R are allowed. |
| `equatorialRetraction` | Explicit real inner-product-space formula for the height-scaled point. This entry constructs a function. |
| `equatorialRetraction_one` | Time one returns the original coefficient. |
| `equatorialRetraction_of_inner_eq_zero` | A height-zero coefficient is fixed at every time. |
| `equatorialRetraction_neg_axis` | Reversing the chosen axis yields the same point. |
| `equatorialRetraction_inner` | The height along a unit axis is multiplied by the specified time. |
| `equatorialRetraction_norm` | On the closed unit time interval the same nonpolar coefficient retains its original norm. |
| `equatorialRetraction_nonpolar` | Its perpendicular component stays nonzero throughout this interval. |
| `equatorialRetraction_zero_inner` | At time zero the image is on the equator. |
| `continuousAt_equatorialRetraction` | The actual formula is jointly continuous in time, axis and coefficient at each point with nonzero perpendicular component. |

The closedness proof projects the closed roots outside a neighborhood of a unique root, and separately projects S. Without compactness, the closed real relation `(p*z)^2 = 1` has locally unique branches but double-root parameters equal to the punctured real line. With compact marks, the relation `z^2 = p` on `[0,1] × [-1,1]` still has double-root parameters `(0,1]`. Including its singular root at zero accounts for the collision. The paper must supply the actual closed marked relations and their local uniqueness in bundle charts. The changing-frame identity for a vertical derivative is intrinsic at a zero because the derivative of the frame change is multiplied by the vanishing section.

For a unit axis and `‖a‖ = R > 0`, the perpendicular component vanishes exactly when `a = R • u` or `a = -R • u`. Thus the nonpolar premise agrees with the coefficient-sphere premise in manuscript line 1525. The common deformation belongs to the incidence before deleting its exceptional set. The moving incidence, the normal orientation system, the relative Thom comparison and the final coefficient election remain geometric obligations of the original owners.

## Typed relative homotopy

For the nonpolar sphere X of radius R and its equator S, the projection goes from X to S, its restriction to S is the identity, and the relative homotopy goes from inclusion after projection to the identity of X while fixing S. The pointwise formula uses the same time, axis and coefficient as the scalar formula. Negative and zero radii yield an empty X.

The first two EquatorialHomotopy compilations failed while elaborating composition of the continuity proofs. Supplying the actual input map and evaluation point resolved that error. In `packet-03`, EquatorialHomotopy and the seventeen-name reader passed direct strict Lean compilation. Its warning-as-error Lake build failed on legacy-module imports. After conversion to the module system, `packet-04` exposed a definitional-equality export error in the formula for the homotopy value. The final source proves that equality with `by rfl`. The failures and the corresponding compiler messages remain available. [First continuity error](verification/packet-01/EquatorialHomotopy.log) · [Second continuity error](verification/packet-02/EquatorialHomotopy.log) · [Lake failure](verification/packet-03/lake-owned.log) · [Export error](verification/packet-04/EquatorialHomotopy.log)

## Final eighteen-name verification

The repaired producer sources, joint import and reader in `packet-05` passed their requested direct checks. The explicit owned-target Lake build with `--wfail` returned 0 and reported 2,114 jobs. A separate `lake build` earlier returned 0 for the default project target and reported 2,608 jobs. The public entry imports the proposition-valued target in Foundations. [Final owned-target receipt](verification/packet-05/lake-owned.json) · [Default-build receipt](verification/u1-release-01/lake-default.json)

The fresh-prefix run compiled the following nine sources with warnings treated as errors. Its recorded search path begins with the newly created output prefix and excludes the authored project build directory. Dependency packages keep their pinned compiled libraries. The reviewer resolved the paths, checked all nine exit codes, and verified all nine source hashes, log lengths, log hashes and freshly generated object hashes. The fresh reader output has 8,724 bytes and SHA-256 `d7e6db3bc0159adfb8fdf9c5bf9ee1464199eb00aa14d60cf4512d3110495c6c`, matching the direct reader in `packet-05`. The independent reviewer also matched all eighteen ordered names and their exact three-axiom sets in the explicit Lake log. [Search path](verification/independent-18-01/environment.json) · [Nine process receipts](verification/independent-18-01/summary.json) · [Fresh axiom and type output](verification/independent-18-01/CriticalEmbedding__ThirdBatch05__Checks.log)

| Source | SHA-256 of bytes compiled in the fresh prefix |
| --- | --- |
| UniformMarkSeparation | `35e646adcea0fae6ea714948d827be9053dbb6cff9763589f75f853bbced656e` |
| CompactRootExceptions | `8e42b81a32445c6b76cb75a9157e5b70d5585e986106fe1eaa12b213e48ab46b` |
| EquatorialRetraction | `7a4009c0210f9e8b28d6ef32126490500eb4b7427f21ac7f1a7366cdaa59ae63` |
| EquatorialHomotopy | `e2f4781565c4827a52bd56c3c80c5de31d427cb686a708637956a51a8a025e86` |
| EquatorialNaturality | `b6b9a7a13ed97708c0d03c28f86f106ed9abb0b7a89e1b3e6c706d8c8b2d0d27` |
| ThirdBatch05.All | `1630a9abca0e8d136a7b242a36932673ac6f75e1ccfd908f0db39d6700b659b1` |
| ThirdBatch05.Checks | `b26ff117d196a51d117cc413296bf68a80c417f9a9eb9d2ae2522e41a5914634` |
| Foundations.Target | `1790d60c10ae72d97276c01fcc7a0d9768ab989485b2b6862de667efa40119a8` |
| CriticalEmbedding | `578ac60bb4d36cb83636ba667e388bce3e38106798ca3fa97bc81a97e69e2b56` |

The seven declarations added to the first reader were `NonpolarSphere`, `nonpolarEquator`, `equatorProjection`, `equatorProjection_comp_subtypeVal`, `nonpolarEquatorialHomotopy`, `nonpolarEquatorialHomotopy_apply`, and `equatorialRetraction_map_linearIsometry`. The last identity applies to every real linear isometric embedding, every axis and coefficient, and every real time. The map preserves the scalar height and the norm of the perpendicular component, including when that component vanishes. Combining these formulas over all moving marks in the actual geometric incidence remains an obligation for the original Stress proof.

U1 was separately published at `7793831c64ea1a9e96f47eb5c00ccff357395841`. The reviewer fetched each of the sixteen listed release files at that immutable commit, compared their full contents with the prepared local texts, and matched all sixteen Git blobs. Its single-name reader and warning-as-error Lake target both reported the same U1 closure. The separate proposed compact differential-root theorem remains outside the eighteen-name reader. [U1 publication record](verification/u1-publication.json) · [U1 reader](verification/u1-release-01/U1OnlyChecks.log)
