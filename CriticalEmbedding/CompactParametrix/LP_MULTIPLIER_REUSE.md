# CP21 reuse for the adjoint of an L² multiplier

The CP21 baseline is project commit `76c54a399448c57ae01f35382b5da9eb8a97722d`, Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The frozen interface has one public theorem, `CriticalEmbedding.CompactParametrix.adjoint_holderL_mul`, and zero new definitions. [CP21 plan](LP_MULTIPLIER_PLAN.md) · [Issue 1 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7444330437)

## The operator in Mathlib

For a continuous bilinear map `B : E →L[𝕜] F →L[𝕜] G`, a Hölder triple `p q r`, and the three exponent bounds `1 ≤ p`, `1 ≤ q`, `1 ≤ r`, Mathlib provides

```lean
B.holderL μ p q r : Lp E p μ →L[𝕜] Lp F q μ →L[𝕜] Lp G r μ
```

Taking `B = ContinuousLinearMap.mul 𝕜 𝕜` and `(p, q, r) = (∞, 2, 2)` gives exactly the operator in the public statement. For any measurable space `α`, any measure `μ : Measure α`, any `[RCLike 𝕜]` and any `f : Lp 𝕜 ∞ μ`, the target is

```lean
(((ContinuousLinearMap.mul 𝕜 𝕜).holderL μ ∞ 2 2) f).adjoint =
  ((ContinuousLinearMap.mul 𝕜 𝕜).holderL μ ∞ 2 2) (star f)
```

| Role | Declarations at the pinned Mathlib revision |
| --- | --- |
| Scalar multiplication and its pointwise value | `ContinuousLinearMap.mul`, `ContinuousLinearMap.mul_apply'`. [Operator/Mul.lean, lines 39–44](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Operator/Mul.lean#L39-L44) |
| Actual Hölder operator and representatives | `ContinuousLinearMap.holderL`, generated `holderL_apply_apply`, and `ContinuousLinearMap.coeFn_holder`. The last identifies the output with pointwise multiplication almost everywhere. [Holder.lean, lines 72–78](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/Holder.lean#L72-L78) · [lines 127–135](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/Holder.lean#L127-L135) |
| Conjugation on equivalence classes | `MeasureTheory.Lp.coeFn_star` gives the pointwise star almost everywhere. `MeasureTheory.Lp.ext` converts almost-everywhere equality to equality in `Lp`. [LpSpace/Basic.lean, line 1056](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L1056) · [line 150](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L150) |
| Completeness for the adjoint | `MeasureTheory.Lp.instCompleteSpace` takes a complete coefficient space and `Fact (1 ≤ p)` for arbitrary `μ`. At `p = 2`, the exponent bound and completeness of the RCLike field supply its hypotheses. [LpSpace/Complete.lean, lines 387–388](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean#L387-L388) |
| Inner product and adjoint | `ContinuousLinearMap.eq_adjoint_iff` characterizes the adjoint by inner products. `MeasureTheory.L2.inner_def` expands each inner product into a Bochner integral. [Adjoint.lean, line 161](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L161) · [L2Space.lean, line 136](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/L2Space.lean#L136) |

Write $M_f$ for the displayed `holderL` application. Applying `eq_adjoint_iff` to $M_{\bar f}=M_f^\dagger$ asks for $\langle M_{\bar f}x,y\rangle=\langle x,M_fy\rangle$. Using the two multiplier representatives and the symbol's star representative, both integrands equal $\overline{x(a)}f(a)y(a)$ almost everywhere. `RCLike.inner_apply'` fixes the conjugation in the first argument and `MeasureTheory.integral_congr_ae` gives equality of the integrals. [InnerProductSpace/Basic.lean, line 927](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Basic.lean#L927) · [Bochner/Basic.lean, line 301](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L301)

## B04 continuous sphere symbols

At the project baseline above, B04's `CriticalEmbedding/NewBatch04/SphereMultipliers.lean` was a live, unpublished M5 source. For `hm : 0 < m` it defines `sphereSymbolMultiplier hm` by the following composition, where `σ = complexSphereProbability hm`. [B04 M5 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7443830079)

```lean
((ContinuousLinearMap.mul ℂ ℂ).holderL σ ∞ 2 2).comp
  (ContinuousMap.toLp ∞ σ ℂ)
```

For a continuous sphere symbol `g`, instantiate CP21 with `f = ContinuousMap.toLp ∞ σ ℂ g`. To identify `star f = ContinuousMap.toLp ∞ σ ℂ (star g)`, apply `MeasureTheory.Lp.ext`. Combine `Lp.coeFn_star f` with `ContinuousMap.coeFn_toLp` for both `g` and `star g`. The two representatives then agree almost everywhere with `fun u => star (g u)`. Substitution yields `(sphereSymbolMultiplier hm g).adjoint = sphereSymbolMultiplier hm (star g)` for B04's ambient operator. The Hardy compression and mixed-symbol product identity are separate steps in B04's M5 continuation. [LpSpace/ContinuousFunctions.lean, lines 159–163](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/LpSpace/ContinuousFunctions.lean#L159-L163)


## Publication update after the review

B04 published the actual continuous-symbol multiplier in
`50c28530118568bcde126f9ff333e96c4bf8db12`. `SphereMultipliers.lean`
was fully retrieved at that immutable commit, with Git blob
`45cfb5509eb4355fc32895ef24820af1ded539c2`. Its definition is exactly
the Holder/toLp composition reviewed above, so this interface is now
publicly available. The concrete multiplier-adjoint and continuous-symbol
compact product conclusions remain subsequent B04 consumers of CP21 and
its existing compression model.
[B04 fifth publication](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7444782173)
