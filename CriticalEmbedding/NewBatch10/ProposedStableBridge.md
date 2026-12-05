# Two-column inverse for an oblique stable splitting

**Proposed interface.** The present one-column theorem is `projectedStableContinuousEquiv`. Its inverse evaluates to the first coordinate of the original stable trivialization. The proposed two-column version would provide this inverse when a later proof needs to reconstruct the *whole complementary summand*. The formal tangent injection in manuscript lines 162–174 already follows from projecting an injected summand and cancelling the two orthonormal columns. That step requires only injectivity, so it can use the existing two-column projection and B02 coordinate analysis directly.

## Fiber statement

Take a real normed space `W`, a real inner product space `V`, and a given bounded linear equivalence

```lean
e : (W × (ℝ × ℝ)) ≃L[ℝ] V
```

Set `s₁ := e (0, (1, 0))` and `s₂ := e (0, (0, 1))`. Suppose `a b : V` satisfy `‖a‖ = 1`, `‖b‖ = 1`, `inner ℝ a b = 0`, and `Submodule.span ℝ {s₁, s₂} = Submodule.span ℝ {a, b}`. The last equality is supplied by the two-column Gram–Schmidt result for the original columns. With `K := (ℝ ∙ a)ᗮ ⊓ (ℝ ∙ b)ᗮ`, the proposed output has type

```lean
L : W ≃L[ℝ] K
```

Its defining equations should be proved on the very same equivalence:

```lean
∀ w : W, (L w : V) = twoNormalProjection a b (e (w, (0, 0)))
∀ v : K, L.symm v = (e.symm (v : V)).1
```

Let `R := Submodule.span ℝ {a, b}` and `Q := twoNormalProjection a b`. The checked statements `twoNormalProjection_ker` and `twoNormalProjection_range` give the kernel and range after rewriting `Submodule.span_insert`. Each `e (0, (t₁, t₂)) = t₁ • s₁ + t₂ • s₂` lies in `R`, and the first coordinate of `e.symm` vanishes on `R` by the same identity. The explicit projection formula gives `v - Q v ∈ R`. This proves the left inverse identity. For the right inverse, write `e.symm v = (w,t)`. Applying `Q` to `v = e (w,0) + e (0,t)` eliminates its second term. For `v ∈ K`, the two single-line projections each fix `v`, giving the desired equality. The forward map is a composition of continuous linear maps. The inverse is the restriction of the continuous linear map `ContinuousLinearMap.fst ℝ W (ℝ × ℝ)` composed with `e.symm`.

## Existing Mathlib equivalences

At Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, `Submodule.quotientEquivOrthogonal` already gives `(V ⧸ R) ≃ₗᵢ[ℝ] Rᗮ` for a subspace admitting orthogonal projection. Here `R` is finite-dimensional and `Rᗮ = K`. This yields a second construction: identify `W` with `V ⧸ R` by `w ↦ [e (w,0)]`, then apply the existing quotient isometry. The inverse of the first identification must still be verified as the descended first coordinate of `e.symm`. [Mathlib source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/ProdL2.lean#L141-L164)

`Submodule.quotientEquivOfIsTopCompl` gives a bounded linear equivalence between the quotient by a subspace and an installed topological complement. Its inverse is the quotient class of the included vector. The source also supplies `prodEquivOfIsTopCompl` for the direct sum and `quotientEquivOfIsTopCompl_comp_mkQL` for the projected forward map. These statements can provide the abstract equivalence once the two complement identities have been supplied. Relating it to this specific `Q`, the supplied splitting `e`, and the varying fibers requires the two displayed evaluation equations. [Mathlib source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/Complement.lean#L437-L503)

## Parameter-dependent inverse

For fixed Banach `W` and fixed `V`, a smooth field `x ↦ (e x).toContinuousLinearMap` gives a smooth ambient inverse evaluation `(x,v) ↦ ((e x).symm v).1` on `M × V`. The proof would use `contDiffAt_map_inverse` on `(W × (ℝ × ℝ)) ≃L[ℝ] V`, followed by evaluation and the first-coordinate projection. Restricting that same function to `v ∈ K x` yields the stated fiberwise inverse. Endowing the moving subspaces with a smooth bundle structure and identifying this restriction as a smooth total-space map is a separate assertion for a downstream consumer. [Mathlib source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Operations.lean#L847-L855)

The displayed two-column extension has been checked against the pinned source interfaces. It is a proof proposal and has no Lean build receipt. Existence of the initial stable splitting for arbitrary closed manifolds, integration of the formal tangent injection, and the prescribed-metric iteration remain upstream or downstream proof obligations.
