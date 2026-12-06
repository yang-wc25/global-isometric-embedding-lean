# Continuity of the operator norm on the material Hom total space

The candidate source is `CriticalEmbedding/NewBatch05/OperatorNormContinuity.lean`. Its sole proposed public name is `CriticalEmbedding.NewBatch05.continuous_hom_bundle_opNorm`. The result asserts continuity of the actual fiberwise real operator norm on the original Hom total space. The source and target bundles can both be nontrivial. Their continuous Riemannian structures control the norms used at nearby base points. This phase-one plan records the declaration and the proof dependencies before registration or Lean elaboration.

## Complete public header

```lean
import Mathlib.Topology.VectorBundle.Riemannian

noncomputable section

open Bundle Filter
open scoped Topology

namespace CriticalEmbedding.NewBatch05

theorem continuous_hom_bundle_opNorm
    {B F G : Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V E : B → Type*}
    [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
    [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℝ G E]
    [IsContinuousRiemannianBundle F V] [IsContinuousRiemannianBundle G E] :
    Continuous (fun t : TotalSpace (F →L[ℝ] G) (fun b => V b →L[ℝ] E b) => ‖t.2‖)

end CriticalEmbedding.NewBatch05
```

The Hom total-space topology is the pinned vector-bundle construction. The norm of `t.2` comes from `V t.proj` and `E t.proj`. Only the fibers require real inner products. The models `F,G` can be arbitrary real normed spaces. The assumptions permit an empty base and zero fibers. There are no finite-dimensionality, completeness, compactness, manifold, frame, separability or nonvanishing hypotheses.

## Existing interfaces and the missing conclusion

A source search of the pinned Mathlib and globalEmbedding trees and synchronized Lean sources found no `NormedSpaceBundle`, `NormedVectorBundle`, `BanachBundle` or matching bundled total-space norm continuity theorem that supplies this instance or conclusion. The Mathlib topological vector-bundle modules contain `Basic`, `Constructions`, `ContinuousAlternatingMap`, `FiniteDimensional`, `Hom` and `Riemannian`. The Riemannian module imports the Hom bundle and its operator coordinate machinery. The native declaration tables of these two modules confirm the global names below. A fixed normed space has `continuous_norm`, and a pair of continuous maps with values in the same Riemannian fibers has `Continuous.inner_bundle`. A general space of operators with its operator norm carries no canonical compatible inner product. Neither of those facts alone gives continuity of the operator norm as both underlying fibers vary. [Pinned Riemannian bundle](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Riemannian.lean#L53) · [Pinned native topology on Hom](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Hom.lean#L214)

The four local norm estimates used below follow directly from the two pinned Riemannian chart comparison lemmas. Their hypotheses require no finite dimension. They bound the distortions between **two physical fibers** using an arbitrary number greater than one. The nearby, weaker pair of lemmas only bounding `continuousLinearMapAt` and `symmL` by a chart-dependent constant suffice for local boundedness of matrix representatives, but do not by themselves identify the limit of the physical norm. [First direction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Riemannian.lean#L139) · [Second direction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Riemannian.lean#L243)

## Chart and norm argument

1. **Read the actual matrix in the chart at an arbitrary point.** Write `T := TotalSpace (F →L[ℝ] G) (fun b => V b →L[ℝ] E b)`. For `t₀ : T` let `b₀ := t₀.proj`, `L₀ := t₀.2`, `e := trivializationAt F V b₀`, and `d := trivializationAt G E b₀`. At `t : T` let `b := t.proj`, `L := t.2`, and define the globally meaningful expression
   ```lean
   C t := ContinuousLinearMap.inCoordinates F V G E b₀ t.proj b₀ t.proj t.2
   ```
   Apply `(continuousAt_hom_bundle (fun t : T => t) (x₀ := t₀)).mp continuousAt_id`. Its first conclusion gives continuity of `t ↦ t.proj` at `t₀`, and its second gives continuity of `C : T → (F →L[ℝ] G)` there. [Exact criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Hom.lean#L296)

2. **Use one fixed Hom space to take a scalar limit.** Put `s b := e.continuousLinearMapAt ℝ b`, `s' b := e.symmL ℝ b`, and likewise `u b := d.continuousLinearMapAt ℝ b`, `u' b := d.symmL ℝ b`. These CLMs are defined even outside the chart domains. The expression
   ```lean
   R t := (u' b₀).comp ((C t).comp (s b₀))
   ```
   takes values in the fixed space `V b₀ →L[ℝ] E b₀`. Compose with the two constant CLMs using `ContinuousAt.clm_comp`, then apply `ContinuousAt.norm`. By definition, `C t = (u b).comp (L.comp (s' b))`. Both anchor base-set conditions are `FiberBundle.mem_baseSet_trivializationAt' b₀`. The identities `Trivialization.symmL_continuousLinearMapAt` at the anchor, applied after `ContinuousLinearMap.ext`, give `R t₀ = L₀`. Thus `X(t) := ‖R t‖` tends to `a₀ := ‖L₀‖`. Define the scalar in the theorem as `Y(t) := ‖L‖`. [Coordinate definition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Basic.lean#L978) · [Fixed-space continuous composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Operator/BoundedLinearMaps.lean#L459)

3. **Pull four bounds back to the neighborhood of the same operator.** For each `r : ℝ` with `hr : 1 < r`, apply
   ```lean
   eventually_norm_symmL_trivializationAt_self_comp_lt F V b₀ hr
   eventually_norm_symmL_trivializationAt_comp_self_lt F V b₀ hr
   eventually_norm_symmL_trivializationAt_self_comp_lt G E b₀ hr
   eventually_norm_symmL_trivializationAt_comp_self_lt G E b₀ hr
   ```
   to bound, respectively, the CLMs `s' b₀ ∘L s b`, `s' b ∘L s b₀`, `u' b₀ ∘L u b` and `u' b ∘L u b₀`. Each is eventually bounded in norm by `< r` for `b → b₀`. Use the continuity of the projection from step 1 to pull each eventual statement back along `t.proj`. Intersect with the preimages of `e.baseSet` and `d.baseSet`, which are neighborhoods of `t₀` by openness and the anchor membership.

4. **Factor and bound in both directions.** Denote these four operators by `DV`, `IV`, `DE`, `IE`, in the order listed. Then `R t = DE.comp (L.comp IV)` follows from the chart formula, and `L = IE.comp ((R t).comp DV)` holds on the two chart domains. To verify the second equality, evaluate both sides on a vector. Use the two exact chart laws `e.symmL_continuousLinearMapAt hb v` and `e.continuousLinearMapAt_symmL hb v` at the relevant base point, and the corresponding laws for `d`. Thus all reductions are fiberwise CLM identities. There is no pointwise subtraction across different fibers. Twice applying `ContinuousLinearMap.opNorm_comp_le` in each direction, using the nonnegativity of all norms, gives the local fact
   ```lean
   ∀ r : ℝ, 1 < r → ∀ᶠ t in 𝓝 t₀,
     X t ≤ r ^ 2 * Y t ∧ Y t ≤ r ^ 2 * X t
   ```
   These are weak inequalities, including when either operator has zero norm. For example, the intermediate upper bound for `X t` is `‖DE‖ * (Y t * ‖IV‖)`. Bound both factors by `r` and commute the real factors. [Inverse chart laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Basic.lean#L436) · [Composition inequality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Operator/Basic.lean#L408)

## Numerical limit with the existing order filter

Use `tendsto_order.2` at `𝓝 t₀`. For a **fixed** `r > 1` the two norm comparisons have different limiting factors. The ordinary squeeze theorem would require two comparison functions already converging to the same value. The order criterion directly permits a separate fixed `r` for each strict lower or upper threshold. One local elementary fact suffices for both cutoffs:

```lean
∀ a b : ℝ, a < b → ∃ r : ℝ, 1 < r ∧ r ^ 2 * a < b
```

To see this, `fun r : ℝ => r ^ 2 * a` tends to `a` as `r → 1` by continuity of the real polynomial. Restrict this limit to `𝓝[>] (1 : ℝ)` using `tendsto_inf_left` on the neighborhood filter or `ContinuousAt.continuousWithinAt`. Its eventual strict upper bound by `b` follows from `(tendsto_order.1 hpoly).2 b hab`. Combine this with `self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (1 : ℝ), 1 < r` and take `Filter.Eventually.exists`. This is the existing `(h₁.and h₂).exists` pattern in the pinned Riemannian proof. It works for arbitrary real `a<b`; it introduces no positivity restriction on a threshold. [Order criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Order/Basic.lean#L139) · [Existing one-sided selection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Riemannian.lean#L157)

- For the lower cutoff `ℓ < a₀`, select `r` for `a := ℓ`, `b := a₀`. As `X → a₀`, eventually `r ^ 2 * ℓ < X t`. Then `r ^ 2 * ℓ < X t ≤ r ^ 2 * Y t`. Since `0 < r ^ 2`, `(mul_lt_mul_iff_right₀ hr₂).mp` gives `ℓ < Y t`. This version of the pinned lemma cancels the factor on the **left** of both products.
- For the upper cutoff `a₀ < u`, select `r` for `a := a₀`, `b := u`. The fixed-scalar function `fun t => r ^ 2 * X t` tends to `r ^ 2 * a₀`, hence is eventually below `u`. Use `Y t ≤ r ^ 2 * X t < u`. Together the two cutoffs give continuity at `t₀`, and `continuous_iff_continuousAt` gives the header. [Positive factor cancellation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Order/GroupWithZero/Defs.lean#L285)

The estimates never divide by an operator norm. There is no special rank-zero or zero-fiber proof branch, and the order argument can remain local to the one declaration.

## Relationship to the physical readings and validation

For independent physical metrics, first install their official Riemannian fiber structures with the original topologies, as in `PrescribedMetricFloor`, and then instantiate this header. To use it for the two-angle difference, the actual operators must belong to the same full material Hom fiber with the chosen pair of metrics. A target metric depending on the query angle requires the crossed sample reading in that **query** metric. The previous note gives the separate two-nontrivial-endpoint pullback chart comparison, the varying-kernel restriction and the precise incidence hypotheses. None becomes a premise or conclusion of this proposed scalar norm lemma. [Metric adapter](PrescribedMetricFloor.lean#L57) · [Existing full reading and metric distinction](PHYSICAL_OPERATOR_NORM_REUSE.md)

If separately registered, verification would require a strict production compilation and a fresh import reading the complete header and its native `#print axioms`, retaining all attempts. An anonymous check on a trivial bundle can specialize this theorem to the ordinary operator norm, with zero-dimensional model fibers allowed. No physical uniform constant, angular radius, smooth epimorphism, minimum lift or manuscript endpoint is claimed here. The source inventory used Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.
