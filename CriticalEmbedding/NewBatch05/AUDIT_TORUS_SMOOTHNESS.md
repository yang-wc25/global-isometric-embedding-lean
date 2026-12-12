# Independent audit of torus sampling and joint smoothness

The registered eleventh reader checked three declarations with Lean 4.35.0. Both public consumer headers match the registered plan byte for byte. This is a local independent check. It brings the eleven local reader scopes to 185 queries. Aggregate builds, publication and readback have separate records. The main embedding theorem remains open. [Registered plan](TORUS_SMOOTHNESS_PACKET_PLAN.md) · [Registration 7447652770](verification/torus-smoothness-packet-registration-01.json) · [Consumer source](ChecksTorusSmoothness.lean)

## Contracts and witnesses

**Analytic sampling weights.** With `ε > 0`, `δ > 0` and `M ≥ 0`, the proof takes one triple `m, τ, p` from `exists_torusPolynomial_sampling`. UT34 at order `ω` proves analyticity of each of these very same `torusPolynomial (p j)` on the physical radian-angle torus with the registered finite-product charts. The triple precedes every normed target, angle, sample vector and comparison vector. Its strict error bound uses the original hypotheses on sample norms and on samples at distance strictly less than `δ`. Polynomial sign and exact normalization are immaterial to the statement.

**Smooth coefficients and reconstruction.** The second theorem accepts any supplied finite sample table `τ, p`, any finite spectrum `S`, and an actual vector bundle `V` over the slow base `Y`. It requires smoothness of each sampled section `y ↦ ⟨y, F y (τ j)⟩`. The literal real cosine and sine coefficients of `p j` multiply those same samples inside each fiber. The resulting finite sums `a k` and `b k` are smooth sections for every integer row `k`. The assumptions give the individual fibers their original topology, additive group and real module, and use a normed model `W`. The public header imposes no fiber norm, finite dimensionality, completeness, or separate smooth-vector-bundle class.

The reconstruction at `(y, θ)` is the finite sum over `S` of the physical character’s cosine times `a k y` plus its sine times `b k y`. Its section over the entire product is jointly `C∞` in the atlas of the literal pullback along the smooth first projection. The proof pulls each slow section back with `contMDiff_into_pullback_iff`: the two required maps are the identity on the full product base and the original section composed with its first projection. The scalar factors come from UT34 at order `∞`, composed with the second projection. Fiber addition and scalar multiplication take place in this one pullback. Only the pure angular weights in the first consumer assert `Cω`. The types admit empty finite coordinate sets and empty slow bases. The second theorem also admits a zero sample count, an empty spectrum and zero fibers.

**One application across the two reader scopes.** The anonymous example obtains `m, τ, p, S` once from the tenth reader’s `sampled_family_frequency_coefficients`. It applies the eleventh reader to this tuple and retains the tenth reader’s numerical conclusion on the same tuple. Thus, for the same `Q`, sampled-section smoothness gives joint smoothness of the pullback section, each value equals the weighted sum exactly, and the two stated numerical hypotheses give strict error below `ε`. The normed fibers in this example support its error clause. Arbitrary spectral truncation in the public smoothness theorem alone supplies no reconstruction identity. An application to a physical field still has to establish its sampled-section regularity, uniform sample bound and variation estimate. The example adds no public declaration or axiom query.

## Native axiom closures

- `CriticalEmbedding.NewBatch05.contMDiff_integerRowCharacter_and_torusPolynomial` — `propext`, `Classical.choice`, `Quot.sound`.
- `CriticalEmbedding.NewBatch05.ChecksTorusSmoothness.exists_analytic_torus_sampling_weights` — `propext`, `Classical.choice`, `Quot.sound`.
- `CriticalEmbedding.NewBatch05.ChecksTorusSmoothness.contMDiff_sampled_frequency_sections` — `propext`, `Classical.choice`, `Quot.sound`.

## Actual compiler attempts

Both full-file checks used one exclusive shared build lock, one Lean job, and warnings as errors. The archived snapshots and raw logs below correspond to actual compiler invocations. In each invocation, all nine inputs had identical pre- and post-run digests.

| Attempt | Whole-file exit | Seconds | Source snapshot and SHA-256 | Raw log and SHA-256 | Receipt and SHA-256 |
| --- | ---: | ---: | --- | --- | --- |
| 01 | 1 | 36.705867 | [ChecksTorusSmoothness-01.lean](verification/attempt-sources/ChecksTorusSmoothness-01.lean.snapshot) `2611b53e91593bffe17ffa586532c8231cea40f9bd2ddb02082e74a275720791` | [checks-torus-smoothness-independent-01.log](verification/checks-torus-smoothness-independent-01.log) `a75176c30f574555013732db6fd6ad412aa5c6d3bb211cd5bfd8e1618ff4e740` | [checks-torus-smoothness-independent-01.json](verification/checks-torus-smoothness-independent-01.json) `04c400574e8715094319a0f4caec92883bd359ee5d74ec0c2d442927826b4973` |
| 02 | 0 | 33.809971 | [ChecksTorusSmoothness-02.lean](verification/attempt-sources/ChecksTorusSmoothness-02.lean.snapshot) `8c667d67c2c01b0cb3c9e8030fad803b3bb66f618a970a2041edcb19620b90a7` | [checks-torus-smoothness-independent-02.log](verification/checks-torus-smoothness-independent-02.log) `a0ad79845da97099b4af77e08f7a9bac2e1eac20811baea33c2f3e43e6b0eb6a` | [checks-torus-smoothness-independent-02.json](verification/checks-torus-smoothness-independent-02.json) `0c202161460c893a0cf2e49ad16e01591bd1485d49317f71b5f89b28452c1659` |

Attempt 01 lost the identity of the pullback when typeclass inference reduced its family to `fun z => V z.1` at the final sum of sections. The failed elaboration reported `sorryAx` for that declaration. Attempt 02 supplied the exact pullback family to `sum_section`, `smul_section` and `add_section`, and supplied the base and fiber models for the sum. Both statement headers and all three query names stayed fixed. Only attempt 02 supplies the verified closures above.

## Inputs of the successful check

| Source or object | SHA-256 |
| --- | --- |
| `CriticalEmbedding/NewBatch05/ChecksTorusSmoothness.lean` | `8c667d67c2c01b0cb3c9e8030fad803b3bb66f618a970a2041edcb19620b90a7` |
| `CriticalEmbedding/NewBatch05/TorusSmoothness.lean` | `b55d5a1cfbc24c89158b3a7baba27d11ffdb275af084211341e315d7e36f7448` |
| `CriticalEmbedding/NewBatch05/TorusSmoothness.olean` | `bf10f3d22478d09be73741e14fdc5279a0df53acd351a9f44745ab0f8fbdf74d` |
| `CriticalEmbedding/NewBatch05/ChecksTorusApproximation.lean` | `fa641a8f27c5b6f4f0d48796594a815243962337926e36cd2f37df41f07b9d0c` |
| `CriticalEmbedding/NewBatch05/ChecksTorusApproximation.olean` | `f035c5485e150466ffabe95cf859b45dbcaa63fda3344182c75c1362ba469ca9` |
| `CriticalEmbedding/NewBatch05/PullbackKernelAtlas.lean` | `1d2bbded657696edc23f8015b4efb417f670d9c6b7a42c1930a2d3d701085321` |
| `CriticalEmbedding/NewBatch05/PullbackKernelAtlas.olean` | `8b8cca522e19edc7979659f48c35fad1b635d322ce31e0ac57e0448e97b5c336` |
| `Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean` | `38dbc0e533de0143f706920f672a4fa859c6cb05317aeb436fd4cedd5a9051bd` |
| `Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.olean` | `72f7d1b7df6a5d34123f66b3a5bdc14e411653463069723dc144d5a37dbd756c` |

The successful check produced independent reader object `01454f2f8a1555c7de335c4bf257362a7b17f6d08c43747a105305dc9499bbd4`. Its tenth-reader import is the canonical object actually present during this check. The tenth independent run had produced its own object `7b358cfabff3b9fd673a559da37426b2a068398fd46011eaf2e7727f32286889` from the same tenth-reader source. The UT34 source and object in the table are the successful producer inputs.
