# Flat jets and null images

## Proposed contract

Use one public theorem for the quadratic and cubic branches of the smooth Sard argument. Here `k` is the largest order required to vanish. The gain in the image estimate is `k + 1`. The target is the ordinary finite function space with its sup norm and canonical product Lebesgue measure. The source carries no measure.

```lean
import GlobalEmbedding.Offline.TaylorAlongLine
import Mathlib.Topology.MetricSpace.HausdorffDimension

open scoped ContDiff

namespace CriticalEmbedding.NewBatch10

theorem volume_image_eq_zero_of_iteratedFDeriv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m k : ℕ} {s : Set E} {f : E → (Fin m → ℝ)}
    (hf : ∀ x ∈ s, ContDiffAt ℝ (k + 1) f x)
    (hflat : ∀ x ∈ s, ∀ j : ℕ, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0)
    (hdim : Module.finrank ℝ E < (k + 1) * m) :
    MeasureTheory.volume (f '' s) = 0

end CriticalEmbedding.NewBatch10
```

This is a proposed signature without a proof body. The two direct imports are the legacy global-embedding segment remainder and Mathlib's Hausdorff-dimension API. The former uses ordinary imports and the latter publicly imports `Mathlib.MeasureTheory.Measure.Hausdorff`. The same `ContDiffAt ℝ (n + 1)` spelling with `n : ℕ` occurs in the upstream remainder. No existing B10 theorem or proposed Sard theorem is needed for this statement.

## The local estimate and the order of the quantifiers

1. Fix **one** `a ∈ s`. Put `q = k+1` and `B = ‖iteratedFDeriv ℝ q f a‖ + 1`. Finite-order `ContDiffAt.eventually` gives an ambient neighborhood of `a` in which `f` is `C^q` at every point. `ContDiffAt.continuousAt_iteratedFDeriv` at order `q` gives a second neighborhood where the same derivative norm is bounded by `B`. Choose one `δ > 0` whose open ball `V = Metric.ball a δ` lies in their intersection. Both bounds now hold throughout `V`. In particular the choice of `δ,B` precedes **both** Taylor endpoints. This use of finite-order ambient regularity is why the header can take an arbitrary set `s` without an additional open-domain argument. An application with `ContDiffOn ℝ ∞ f U`, `U` open, pays this premise using membership in `U` and lowering to the finite order.
2. For **every** `y ∈ s ∩ V` and **every** `z ∈ V`, set `v=z-y`. For each `t ∈ Set.Icc (0:ℝ) 1`, `y+t•v ∈ V` by `Convex.add_smul_mem` applied to `convex_ball` with endpoints `y` and `y+v=z`. The segment may leave `s`. Apply `GlobalEmbedding.Offline.norm_sub_frechetTaylor_le_of_contDiffAt` with the same `B` and Taylor order `k`. Its target-completeness instance is available for `Fin m → ℝ`. Its denominator is `k!`. In `GlobalEmbedding.Offline.frechetTaylor f k y v` the coefficient for order zero evaluates to `f y` by `iteratedFDeriv_zero_apply`. Every summand indexed by `1 ≤ j ≤ k` vanishes by `hflat y hy`. It follows that
   \[
       \|f(z)-f(y)\|\le (B/k!)\,\|z-y\|^{k+1}.
   \]
   The vanishing is required at the moving left endpoint `y`. A bound comparing only the center `a` with nearby points would not give the two-point input used next.
3. Restrict both endpoints to `s ∩ V`, a member of `𝓝[s] a`. Choose the nonnegative coefficient `C = B / (k.factorial : ℝ)` and the fixed NNReal exponent `r = (k+1 : ℕ)` by coercion. `HolderOnWith C r f (s ∩ V)` takes two memberships and an `edist` inequality. Convert real distances with `dist_eq_norm`, `edist_nndist`, and finite nonnegative coercions. `ENNReal.rpow_natCast` converts its real exponent to ordinary integer power. Symmetry puts the Taylor estimate in either distance orientation. The proof only needs the Hölder claim on this relative neighborhood, so `r > 1` causes no constancy requirement on the entire ball.
4. `dimH_image_le_of_locally_holder_on` now uses second countability of the finite-dimensional real source and yields `dimH (f '' s) ≤ dimH s / r`. `dimH_mono` and `Real.dimH_univ_eq_finrank E` give the numerator bound. In `ℝ≥0∞` all the natural numbers here are finite, `r > 0`, and `hdim` gives `(finrank ℝ E : ℝ≥0∞) / r < m` (commute the product as needed). Apply `hausdorffMeasure_of_dimH_lt` at the NNReal dimension `m`, then `MeasureTheory.hausdorffMeasure_pi_real` with `ι = Fin m` and `Fintype.card_fin`. The concluding measure equality applies to the set itself; no measurability of `s` or of its image is required.

## Two consumers and the strict boundary

- **Rank zero in target dimension `m ≥ 2`.** Set `k=1` on the zero-differential subset of the original open chart. `norm_iteratedFDeriv_one` turns `fderiv ℝ f y = 0` into the required equality of order-one multilinear maps. If `finrank ℝ E=m+1`, then `m+1<2*m`. The theorem only reads derivatives on the selected subset and uses the same original chart map.
- **Twice-flat scalar locus in dimension two.** Set `k=2,m=1`. The premises are exactly vanishing of the order-one and order-two actual derivatives and ambient `C³` at the points in the chosen subset. One has `2<3`. Scalar coordinate maps can be used as maps into `Fin 1 → ℝ` from the start. For a map originally typed `E → ℝ`, the constant-function linear embedding identifies the derivatives in the one-slot model; `MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ` transports the measure via the genuine measurable equivalence. The two types are not definitionally equal. The gradient-zero branch with nonzero Hessian still needs its local curve and its one-dimensional critical-value argument.
- If `s` is empty the conclusion follows directly. For `m=0` the strict dimension premise is impossible, in accord with unit mass for the singleton parameter space. For `k=0` this reduces to the familiar strictly lower-dimensional `C¹` image case. A vanishing gradient in the scalar plane at only `C²` regularity gives the borderline numerical estimate `2/2=1`. The sharp `C²` argument there needs a vanishing-small coefficient/measure argument. No extra endpoint hypothesis or extra public corollary is proposed.
- This contract alone gives no conclusion on the positive-rank critical locus. It remains compatible with the earlier positive-rank slicing and compact-image Fubini audit. For the graph projection of a regular family the ambient parameter coordinates must still agree across the charts. The Reference L15/L16 construction and all relative and geometric conditions stay with their owners.

## Source and duplication checks

Source pin for GlobalEmbedding is `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`; the Mathlib pin is `56a005855ea17e0b0958f73ec801ae140b0a1679`. Line numbers below refer to those sources.

| Fixed source | Relevant declaration and boundary |
|---|---|
| `src/Foundations/GlobalEmbedding/Offline/TaylorAlongLine.lean`, blob `a13419280b739291081d41fdb9da871755be3496` | Lines 35 and 102–108 define the actual Taylor sum and bound it along a specified segment. They do not supply simultaneous bounds for varying endpoints or a measure conclusion. |
| `Mathlib/Analysis/Calculus/ContDiff/Defs.lean` and `Comp.lean` | `ContDiffAt.eventually` at 1035 requires `n ≠ ∞`. `ContDiffAt.continuousAt_iteratedFDeriv` at 830 requires `(q : ℕ∞ω) ≤ n`. Both conditions are met at the finite order `q=k+1`. |
| `Mathlib/Analysis/Calculus/ContDiff/FTaylorSeries.lean` and `Mathlib/Analysis/Convex/Basic.lean` | `iteratedFDeriv_zero_apply` at 815, `norm_iteratedFDeriv_one` at 944, `Convex.add_smul_mem` at 473. |
| `Mathlib/Topology/MetricSpace/Holder.lean` and `HausdorffDimension.lean`, dimension-file blob `62def6b04b30b264d42db0308d791a63983670f8` | `HolderOnWith` at 57 and `dimH_image_le_of_locally_holder_on` at 315 supply the precise two-point input and dimension estimate. `hausdorffMeasure_of_dimH_lt` is at 131, `Real.dimH_univ_eq_finrank` at 493. `DifferentiableOn.dimH_image_le` at 580 is the exponent-one image bound. |
| `Mathlib/MeasureTheory/Measure/Hausdorff.lean` and `Mathlib/MeasureTheory/Constructions/Pi.lean` | `MeasureTheory.hausdorffMeasure_pi_real` at 889 identifies the top-dimensional measure **in the sup-norm coordinate model**. `volume_preserving_funUnique` appears at 846 in the second file. |
| `CriticalEmbedding/Convergence/Smoothing/MomentCancellation.lean`; B01 `RadialSublevel/MixedStress.lean` and `UnitMeasure/GramHost.lean`; B07 `Sublevel/HausdorffEmbedding.lean` | The first calls the segment remainder in a smoothing integral. The B01 results bound sublevels or transfer measure on particular mixed-stress charts. B07 compares Haar/Hausdorff measures on prescribed Lipschitz images. Their conclusions do not assemble the flat-set two-point estimate. |
| `CriticalEmbedding/NewBatch10/{FirstJetRegularZeros,EqualDimRegularZeros}.lean` | T25 assumes a parameter derivative onto the full first-jet target at bad zeros. T26 assumes total submersivity at bad zeros and equality of material-source and output dimensions. Higher-order vanishing and a strict dimension inequality are different inputs. |

I checked all 106 historically accepted B10 names in the native inventory (89 theorems, including four named checks, and 17 definitions across 56 canonical modules); T28 and the S1 consumer concern polynomial evaluation and Schwartz multiplication. A targeted source scan used all 1,558 baseline Lean paths matched by Git blob to `b0fb25551ead05068de15a6cdd2fde23c59c9a05` and 35 additional canonical paths at `c281e23db6acb0985268a3250a8a39ba2f5d9d44`. It also compared 1,652 distinct local project source bodies across project snapshots, 8,624 Mathlib source files and 3,782 pinned GlobalEmbedding source files. Searches covered the candidate name, actual calls of both nearby APIs, and co-occurrence of `iteratedFDeriv` with Hausdorff dimension, Hausdorff measure or `HolderOnWith`. The corresponding Mathlib pointwise-Hölder file and upstream Hölder seminorm file concern regularity of derivatives or norms. No matching published flat-image contract surfaced. The locally retained Issue #1 pages gave 803 distinct comments through `7463714527` for a supplementary targeted text search. This is a source-level comparison bounded by those snapshots. Current registration state still requires the coordinator's fresh ledger read.

No Lean source, proof body, native run or claim accompanies this proposal.
