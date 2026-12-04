# Actual numerical layouts, rank charts and common score margins

Window **#4/10** continues inside `CriticalEmbedding/Coefficients/`. This is an increment to the prior published work, not a replacement of the original claim or reuse ledger. The preceding release is `b600df275dbe66f9e226c9624fccff4a675da652`. Its **259 files** were individually fetched at that commit and matched in text and Git blob SHA. Its **47 Lean files** were subsequently compiled one by one, followed by a default `lake build`: all **48 commands exited zero**. [PublicationB600.json](PublicationB600.json) and `Logs/second-postpublish-*` contain the actual receipts and raw output. The 129 independent printed declarations were 128 theorems and one coordinate construction; the distinction is retained.

The third snapshot is specified by [Validation3.json](Validation3.json): **23 proof modules, 73 theorems, no constructions counted as theorems**, plus the isolated import and axiom-query modules. No public root entry, Lake configuration or common dependency graph is changed. The full prescribed-metric theorem is still unproved. In particular, the default root build currently checks its target proposition rather than a proof of that proposition.

All TeX references below are to commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, file `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The runtime remains Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.

## One actual finite plane and one physical numerical election

`FiniteOldPlane` constructs the finite field plane itself. For `n > 0`, it chooses the least power of two `Q` satisfying `4*n ≤ Q^2+Q+1`, proves that its exponent is positive, obtains the actual field of cardinality `Q`, and proves that Mathlib's projective configuration has order `Q`. It then chooses **one** embedding of `Fin (2*n) ⊕ Fin (2*n)` into its line type. The same embedding is used throughout the subsequent statements. These are the objects required at TeX349–354 and 877–883, not abstract assumed degree counts.

`OldPlaneInventory` proves the actual degrees and counts: every retained line contains exactly `Q+1` points; each point lies on at most `Q+1` retained lines; distinct retained lines have at most one common point; the existing `Incidence.OldRows.Edge` subtype has exactly `4*n*(Q+1)` members. Minimality gives `Q^2 < 16*n`, and hence explicit bounds of `36*n` vertices and `1024*n^3` for the squared edge count. These estimates have absolute coefficients and are independent of a material manifold.

`OldIncidenceShifts` identifies the two actual flags at the unique common point of every ordered pair of distinct retained lines. Its finite hyperplane election excludes both zero shifts and every one of the sixteen signed harmonic denominator walls with weights in `{-2,-1,1,2}`. `OldPlanePayments.electPaidOldPlane` then returns a single numerical tuple containing the integer old array, both old scales, all master scales and entries, and the restored physical shifts. For that **same** tuple it proves the sparse synthesis injectivity/range statement and the actual donor payment identity, using the two flags, the same material sampling and the same donor value.

The input `HasNumericalSeed n T W` is still essential. The result supplies the finite field, graph, flags and arithmetic election; it does not prove that the numerical window required by the full sparse mixed-incidence argument meets its actual rational template graph. See [ThirdPlaneReview.md](ThirdPlaneReview.md) for exact reuse statements, source SHAs and first build attempts.

## Actual normal equations and genuine independent scalar firsts

The rectangular rank argument now has local equations and a covering theorem.

| Module | Actual proved output | Scope |
|---|---|---|
| `RectangularPivot` | Reconstruction from any invertible row/column minor at the rank bound; `rank ≤ r` iff `D-C*(A⁻¹*B)=0` on that pivot chart. | Arbitrary rectangular matrices over a field; row and column selections need not coincide. |
| `RectangularMinorCover` | Every finite matrix of rank `r` has an actual invertible `r` by `r` row/column minor. | Includes rank zero and its empty minor. |
| `RectangularSchurNormal` | The pivot domain is open; its actual Schur residual is smooth; its derivative on the free `D` block is the identity; the normal rank is exactly `m*n`. | The pivot and off-diagonal blocks may vary. |
| `IndependentFirstBlocks` | The actual first derivatives of the same affine global scalar family map onto a full rectangular array when the named slots are distinct. | Uses the material basis and genuine scalar derivatives. |
| `RectangularRankIncidence` | A rank bad set defined directly by the actual matrix, pivot and host has null parameter projection when `dim(host) < m*n`. | The supplied parameter derivative must be onto the whole independent block array. |

The last theorem constructs its normal-chart certificate from the actual residual and rank-nullity. Its caller does not have to supply an abstract normal equation or its codimension. This reduces a real portion of TeX634, 1011–1017 and 1102–1111. It does **not** grant freedom to a block in the shared-primary or permitted sparse-template matrix. Such freedom must be proved from those actual names and relations.

`ActualJetIncidence` proves that fixed-mark surjectivity of the actual jet parameter supplies variations that hold all mark-dependent ancillary coefficients fixed. `AffineJetElection.commonAffineAtlasJetElection` then uses one atlas, one base scalar tuple and one parameter array for a countable cover whose host and normal target types may vary. The covering inclusion of the actual bad set remains explicit. A witness can be chosen in any subsequently specified nonempty open raw region.

`JointCoordinateElection` identifies product Lebesgue measure on the raw/detector coordinates with Lebesgue measure on their actual concatenated `Fin (r+d)` coordinates, including zero-dimensional blocks. `DependentJointCoordinates` performs this separately for each `d k`, then chooses one raw tuple before all fitting menu entries and their later positive-measure detector regions. No regularity of the predicate saying that a menu fits is assumed. This is the choice order needed at TeX1232–1248; the detector spaces are never silently replaced by one fixed space.

## Common masked floors before physical label choices

`AllMaskedListFloors.compactAllMaskedListFloors` starts from the baseline exclusion and simultaneous zero-mask budget on the actual held kernels. It produces **one positive κ for every fixed list of the prescribed size**, across the entire compact marked set. The minimum is taken before any later physical active set is chosen. Empty finite indexing families and varying kernel ranks are allowed.

`StrongPhysicalDetection` counts the actual derivatives of the character lifts of `Ψ/s`. For a direction with `dΨ(w) ≠ 0`, the same full-spark integer array activates at least `4*n - n/20 + 1` labels and supplies a subset of size `k₁ = (31*n+9)/10`. `PhysicalMaskedScores` combines this literal active set with the previous common floor. The resulting κ precedes all marks, positive scales and directions. It proves both the masked quadratic lower bound on the actual held kernel and spanning of that kernel's algebraic dual by the active masked rows. The baseline exclusion and zero-mask budget are retained as geometric prerequisites.

`CompletedMaskedScores` completes a smaller fixed list to a list of size `k₁` and constructs the actual common kernel of all added masked readings. On that subspace, the small and completed square sums are exactly equal and retain the **same κ**. Its dimension is bounded below by `(w + l₀) - k₁`, with the natural subtraction in that order. The smaller row-span bound directly reuses `Stress.second_mark_rank_of_named_gram`. A count of ordered Gram eigenvalues is a further spectral consequence and is not claimed by this completion theorem alone.

`CoupledMaskedFloors.coupledMaskedListFloors` uses the same complete compact mark, actual held operator, masks and rows. Joint continuity near zero coupling, together with the baseline exclusion, gives one positive floor and one **closed** positive coupling interval for all fixed lists at once. It reuses the established Stress kernel-persistence result and allows kernel ranks to vary. No individual mask is inverted. This supplies an actual strict-window producer for the score portion of TeX1465–1471; the earlier all-finite-order smooth solution remains in `SmoothSelectorAvailability`.

`AbsoluteScoreBudgets` provides explicit arithmetic tails. If the upstream loss satisfies `D^2 ≤ C*n`, the threshold `max 100 (6400*(C+1))` ensures `k₀+D ≤ k₁`, the distinguishing-list dimension exceeds `2*p+8`, and the tangent count exceeds `k₁`, using exactly `k₀=(123*n+39)/40`, `k₁=(31*n+9)/10` and `p=n/20`. The constant `C` is fixed before the dimension and the manifold. The actual geometric bound on `D` is not inferred from this arithmetic theorem.

## The precise variable-image audit and repair obligation

`MovingBilinearCompression` identifies the counterexample's true bilinear restriction with `AᵀQA`, not merely a one-sided restriction of a linear map. `MovingRatioNonopen` gives a jointly continuous two-parameter diagonal family on the fixed compact interval `[0,1]`: at the base parameter the rank of the restricted form is strictly above 90% of the current image dimension at every point, but every parameter neighborhood contains an actual failure point. Consequently the set of parameters satisfying all these ratio conditions is not a neighborhood of zero.

`PaddedMovingRatio` embeds this example into a 400-dimensional ambient space with an identity block outside the changing image. The ambient form rank is at least 398 and thus also exceeds `floor(.97*400)`. This additional check does not construct the manuscript's full stress family `W`, its required dimension, its measured inventory, or its actual coupling. It disproves the **generic implication** from the stated moving-image rank ratio to uniform neighborhood persistence; it is not a counterexample to Theorem 1.

The gap under review is the passage from the branchwise ratio tests at TeX1322–1335 to the corresponding common-neighborhood consequences invoked at 1465–1471. `CompactPrincipalMinorMargin` proves a usable alternative: a **fixed absolute rank threshold** on a compact baseline family of symmetric matrices yields one parameter radius and one positive determinant margin for a possibly changing principal minor of order at least that threshold. No constant-rank assumption is needed. To use this repair in the manuscript, the stronger fixed threshold must first be paid for and proved on every actual rank branch. It cannot be added as an assumption to bypass the original incidence argument.

## First remaining producer and replay

The first unresolved upstream statement for the common numerical election remains TeX1051–1085: produce the actual permitted named template `T`, a common numerical open set `W` meeting its intrinsic template graph, and the required real/complex fiber-codimension bounds for all allowed sparse/deletion patterns. Schematically the required proved output is

```text
∃ W, IsOpen W ∧ HasNumericalSeed n T W ∧
  ∀ η ∈ W, all_required_actual_fiber_bounds η
```

This is a recorded missing output, not a new axiom. The rectangular normal equations now handle the fully independent rectangular part. The shared-template specialization, complex moving-plane fees, and actual normal-chart covers for the remaining bad incidences are still open. Earlier genuine good hosts, compact cores and support multiplicity, and later installation/correction/convergence producers also remain global dependencies.

Replay from a checkout with the pinned dependencies:

```sh
lake build
lake build CriticalEmbedding.Coefficients.Continuation.ThirdAll
lake env lean -j 1 CriticalEmbedding/Coefficients/Continuation/ThirdAxioms.lean
python3 CriticalEmbedding/Coefficients/Continuation/verify_sources.py CriticalEmbedding/Coefficients/Continuation/Validation3.json CriticalEmbedding/Coefficients/Continuation/Logs/third-prepublish-axioms.log
```

All failed attempts are retained as failures in `Logs/third01-*` onward. Kernel output from an unfinished or failed elaboration is never counted as a proved theorem. Subsequent successful logs and the explicit final source snapshot determine what is actually verified. Work continues in isolated owned leaves while the shared interfaces and DAG await their coordinating freeze.
