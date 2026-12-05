# Reuse for equal-width packet estimates

The source is the prescribed-metric manuscript at commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. Lines 3137–3148 use a common positive width for the two centers, reserve decay at both observations, and repeat the estimate when changing anchors. The proof operates in one material coordinate space. Transport between different charts also requires bounds on the actual chart change. [Pinned manuscript](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3129-L3153)

| Source and revision | Declarations and conditions | Use in this batch |
|---|---|---|
| Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, Apache-2.0 | `dist_triangle_left`, `dist_eq_norm`, `pow_le_pow_left₀`, `Finset.prod_le_prod₀`, `Finset.prod_fiberwise`, and `Finset.prod_pow_eq_pow_sum`. The power and product inequalities require nonnegative factors. | W1 proves positivity from the width and derives the constant-one comparison. The fiberwise product collects every edge exponent at each incident vertex. The local Git revision matches the Lake manifest. |
| Existing critical-dimension project at intake `a862fc21c96dc7041e485a5c4f620df6d0a19391` | `CriticalEmbedding.Correction.Phase1.weighted_inner_jet_le` and `weighted_nativeMetricPairOn_jet_le`, in `CriticalEmbedding/Correction/Phase1/NativeDerivativeBounds.lean`, lines 23 and 76, blob `fe61fe37738f8cba097be203bc3d8fd817b5cf47`. The former takes all input grades up to k on a unique-differentiability domain. The latter takes maps of class k+1, an open domain, and directions u and v. | W2 can apply the existing derivative estimates to actual fields after W1 redistributes their pointwise decay factors. W1 imports three existing Mathlib modules. |
| `yang-wc25/global-embedding-lean@3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` | `GlobalEmbedding.Initialization.exists_initializationMap_reference_norm_bounds` in `Initialization/Assembly/RescaledNorms.lean` uses prepared charts, a full tangent frame, and a selected initialization map. `GlobalEmbedding.Paper.increments_gram_linearized_metric` in `GlobalEmbedding/Paper/IncrementsGramLinearizedMetric.lean` gives a first variation for a smooth immersion on an open Euclidean chart and a differentiable normal field along it. | These apply to different stages. A generic pair of centers already has the W1 comparison in its model norm. The older main theorem assumes parallelizability and has target dimension `n*(n+1)/2+1`. Its Git root has no license file. Its `THIRD_PARTY` notices cover the named subtrees. The pinned local Git revision was checked. |
| `ivwumupy/JanetCartan@bfbed1e1b5b191c0932f05b597406dc6e9374db1` | `JanetCartan.exists_local_isometric_embedding` and `exists_local_isometric_embedding_on` at lines 40–71 give a metric-preserving smooth embedding on a neighborhood of a specified point in dimension at least five. Source blob `65a7122bbd18075a81f8c292bb2e9ef627206822` and its pinned Mathlib manifest were read. The project's existing license audit reports no tracked license file. | The output supplies a local map. The global finite packet population, separated centers, physical comparison immersion and the prescribed quartic response remain separate obligations. No JanetCartan sources or dependency are added here. |
| `leanprover-community/sphere-eversion@33ab3d626854a0f0f04ed5772e3102d652e96475`, Apache-2.0 | The pinned upstream license and Mathlib manifest agree with the existing audit. The adapted `GlobalEmbedding.External.SphereEversion.ToMathlib.Geometry.Manifold.IsManifold.ExtChartAt` defines `ChartedSpace.ball` and proves `ChartedSpace.nhds_hasBasis_balls_of_open_cov` for boundaryless models and an open cover. | A chart-neighborhood basis supplies no quantitative count of lattice sites or bounds on transition derivatives. W1 needs only the model norm. The existing export already contains the namespaced subtree. |

The private development archive at `e81c8183cb1d6c7ccd6ef7643fa292ec31afe991` is covered by the original correction owner's source comparison with the public export. This batch introduces no archive dependency. [Original reuse audit](../Correction/Phase1/REUSE_AUDIT.md)

The revisions above expose their own theorem statements and dependency manifests. [Local JanetCartan theorem](https://github.com/ivwumupy/JanetCartan/blob/bfbed1e1b5b191c0932f05b597406dc6e9374db1/JanetCartan/Geometry/IsometricEmbedding/Main.lean#L40-L71) · [Parallelizable theorem](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/MainTheorem.lean#L20-L45) · [Sphere Eversion manifest](https://github.com/leanprover-community/sphere-eversion/blob/33ab3d626854a0f0f04ed5772e3102d652e96475/lake-manifest.json) · [Sphere Eversion license](https://github.com/leanprover-community/sphere-eversion/blob/33ab3d626854a0f0f04ed5772e3102d652e96475/LICENSE)

The common toolchain is Lean 4.35.0, compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The W1 strict source compilation, its nine public declaration axiom queries, and the tests for empty and repeated endpoints are recorded with the exact arguments, environment path and source digest. [Command record](Validation/packet-weights-commands.json) · [Raw compiler output](Validation/packet-weights.log)

For the shell estimate, Mathlib supplies `Finset.sum_fiberwise_of_maps_to`, `summable_geometric_of_lt_one`, `Summable.sum_le_tsum` and `tsum_geometric_of_lt_one`. A finite site set is grouped by its occupied dyadic shell labels. If each site in shell j has weight at least $2^j$ and that shell's mass is at most $M(2^n)^j$, the resulting geometric ratio is $2^n/2^L$ for exponent $L>n$. This places the quantitative count needed from the translated grid at a precise upstream interface.

`packetWeight_shell_pair_sum_le` applies `packetWeight_shell_sum_le_twice` first to the second family about each selected first center and then to the first family about the observation point. It charges the two independently normalized bounds $M_A,M_B$ to obtain $4M_AM_B$ for the full ordered pair sum. Positive width and nonnegative masses suffice, including zero masses and empty site sets. [Single-population estimate](PacketShellSum.lean) · [Two-population estimate](PacketShellPairSum.lean)

For that upstream input, `ZLattice.summable_norm_sub_rpow` deals with a fixed translate of a discrete lattice in a finite-dimensional real space when the exponent is less than minus its integer rank. A mesh-uniform estimate at spacing `h^δ` still needs a uniform constant after multiplication by `h^(nδ)`. [Pinned lattice estimates](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Module/ZLattice/Summable.lean#L214-L246)

## Scalar shoulders and finite intensity assembly

W5 imports
`GlobalEmbedding.Paper.increments_sqrt_reserve_scaled_jets` from the same
pinned public export, file `IncrementsPositiveReserveAmplitude.lean`, blob
`106110bd86a6dc4f21eafe158e45ab0c2d6a7d12`. This already chooses a positive
square-root derivative constant before the domain, scale and actual input
function. The six required existing export modules were compiled into the
private package output with actual exit zero; the source-pinned command
record is `Validation/attempts/20261205T162754.056342Z-positive-reserve-overlay.json`.
W5 does not reprove the positive-reserve theorem.

`GuardedSqrtJets` combines that producer with the actual guard through the
existing scalar product estimate. `GuardedSqrtLocalJets` restricts the input
data to an open broad patch and uses the true zero germ elsewhere.
`FiniteCorrectionTailJets` consumes the already-published B08
`weighted_finset_sum_jet_le` and Mathlib's constant-scalar derivative rule;
the desired derivative bound on the assembled tail is an output.
`FiniteGuardedSqrt` and its local wrapper then use the same smallness budget
for both the positive reserve and the assembled correction's derivative
price. The final constant is independent of the selected finite menu.

The qualitative chart wrapper directly uses `Function.extend Subtype.val`
and `contMDiffAt_subtype_iff`. It imposes no smooth positive extension away
from the actual broad patch. Existing native selector/mask producers remain
the upstream source of the guards; no new mask construction is introduced.

The mathematical main file was rechecked at its live `main` on
2026-12-05 at 18:07:48 UTC; its full Git blob is still the pinned
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The current executable hash and
all ten unchanged package pins are recorded in
`Validation/shoulder-provenance.json`. The local source inventory records
the precise imported source blobs; it does not serve as compilation evidence.
