# Projective normalization of a fixed cubic matrix witness

At a fixed mark, direction, right pair and row table `A`, the nonzero witness in line 1615 has a finite family of coordinate charts. Its normalization and parameter count can be assembled from existing Mathlib declarations and the existing CubicTensor identity. The only apparent integration gap is an anonymous check applying them to the very same matrix and label equations. No new definition of projective space or public normalization map is needed. [Fixed manuscript, lines 1605–1615](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1605) · [CubicTensor blueprint](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ad7f5142df31c6c5071157f4a104016d81b9b15c/CriticalEmbedding/ThirdBatch06/CubicTensorBlueprint.md)

## Coordinate and matrix inputs

Let `I := ρ × (ρ × ν)` and `v := Function.uncurry Λ : I → K` for the actual `Λ : Matrix ρ (ρ × ν) K`, over a field `K`. The checks below use the same `C := cubicOuterColumns F q e m A` throughout.

| Step | Pinned declarations | Consequence |
| --- | --- | --- |
| Select a pivot | `Equiv.curry ρ (ρ × ν) K`; `Function.ne_iff` | Uncurrying is bijective and takes zero to zero. From `Λ ≠ 0`, obtain `i₀ : I` with `v i₀ ≠ 0`. This also rules out the empty-coordinate case. [Logic/Equiv/Prod.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Prod.lean#L122) · [Logic/Function/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Function/Basic.lean#L129) |
| Normalize one whole witness | `inv_mul_cancel₀`; `Projectivization.mk_eq_mk_iff'` | Set `s := (v i₀)⁻¹` and take `Λ' := s • Λ`. Then `v' := Function.uncurry Λ' = s • v` pointwise and `v' i₀ = 1`. The primed projective theorem gives `mk K v' hv' = mk K v hv` since `v' = s • v`. Two proportional representatives both equal to one at this pivot have proportionality scalar one. [LinearAlgebra/Projectivization/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Projectivization/Basic.lean#L110) |
| Reconstruct the chart | `Equiv.funSplitAt i₀ K` (or its dependent version `Equiv.piSplitAt`) | This explicit equivalence sends `w : I → K` to `(w i₀, fun j : {j : I // j ≠ i₀} => w j)`. On the fixed-one slice its inverse takes `(1, y)` to the unique normalized tuple with remaining coordinates `y`. Thus exactly those remaining scalar coordinates are free **before** imposing the incidence equations. Local classical decidable equality suffices. [Logic/Equiv/Prod.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Prod.lean#L501) |
| Count free coordinates | `Fintype.card_subtype_compl`, `Fintype.card_subtype_eq`, `Fintype.card_prod`, `Module.finrank_fintype_fun_eq_card` | For finite `ρ, ν`, the free vector space `{j : I // j ≠ i₀} → K` has dimension `Fintype.card ρ ^ 2 * Fintype.card ν - 1`. Apply the complement formula to `(· = i₀)`. The singleton contributes one. A pivot gives `0 < Fintype.card I` by `Fintype.card_pos_iff.mpr ⟨i₀⟩`, so the dimension of the complement plus one is exactly `Fintype.card I`. For `ρ = Fin r` and `ν = Fin 2` this gives `2*r²−1` scalar parameters. When there is only one coordinate, the remaining vector space has dimension zero. [Data/Fintype/Card.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Fintype/Card.lean#L401) · [Data/Fintype/Prod.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Fintype/Prod.lean#L56) · [LinearAlgebra/Dimension/Constructions.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dimension/Constructions.lean#L322) |
| Preserve all zero equations | `cubicWitness_eq_transpose_mulVec`; `Matrix.mulVec_smul` or `map_smul` for `C.transpose.mulVecLin` | For the same `A`, CT2 gives `Ψ(A,Λ') = C.transpose.mulVec v' = s • Ψ(A,Λ)`. Since `s ≠ 0`, both zero tests are equivalent for the entire label vector. No finiteness of `J` is needed for this identity. There is one pivot and one scaling factor per witness, shared by all labels. [Data/Matrix/Mul.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Matrix/Mul.lean#L832) |

A direct consumer need only exhibit a pivot and its normalized tuple for each nonzero witness, identify the tuple with `(Equiv.funSplitAt i₀ K).symm (1, y)`, record this free coordinate count, and connect its zero test to CT2. Conversely every choice of the free tuple produces a normalized, hence nonzero, representative. Different pivot charts can overlap. At a fixed row table the additional zero conditions generally cut down the slice; the free count is an upper bound on witness parameters available to the incidence.

## Single anonymous consumer under consideration

The pinned signature of the existing chart equivalence is

```lean
Equiv.funSplitAt {α : Type*} [DecidableEq α] (i : α) (β : Type*) :
  (α → β) ≃ β × ({j : α // j ≠ i} → β)
```

The decidable equality is required by the inverse chart. It can be supplied classically for the product index; it imposes no condition on the field. With the existing CubicTensor module in scope, the proposed anonymous signature is

```lean
open CriticalEmbedding.ThirdBatch06

example {K S Y ρ ν J : Type*} [Field K]
    [AddCommGroup S] [Module K S] [AddCommGroup Y] [Module K Y]
    [Fintype ρ] [Fintype ν] [DecidableEq (ρ × (ρ × ν))]
    (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (e : J → ν → Module.Dual K Y) (m : J → K) (A : ρ → S)
    (Λ : Matrix ρ (ρ × ν) K) (hΛ : Λ ≠ 0) :
    let v := Function.uncurry Λ
    let C := cubicOuterColumns F q e m A
    ∃ (i₀ : ρ × (ρ × ν)) (y : {i : ρ × (ρ × ν) // i ≠ i₀} → K),
      let z := (Equiv.funSplitAt i₀ K).symm (1, y)
      v i₀ ≠ 0 ∧ z = (v i₀)⁻¹ • v ∧ z i₀ = 1 ∧
        (C.transpose.mulVec z = 0 ↔
          frozenWeightedWitness F q (cubicWitnessWeights e m Λ) A = 0) ∧
        Module.finrank K ({i : ρ × (ρ × ν) // i ≠ i₀} → K) + 1 =
          Fintype.card (ρ × (ρ × ν))
```

The chart equivalence works for every free tuple. The displayed existential records the one obtained by restricting the normalized *given* witness to the complement. The biconditional relates its ordinary transpose zero test to the original fixed-table witness, even for an infinite label type. The final equality counts scalar parameters in the ambient chart over the same field. It does not require finite-dimensional hypotheses on `S` or `Y`. The nonzero pivot supplies a point of the coordinate index even when zero dimensions are allowed in the inputs.

## Existing Yang interfaces and scope

The pinned directory inventories and local source copies were searched for witness normalization, coordinate pivots and affine projective charts in Incidence, Coefficients, SignedPencils, NewBatch01 and ThirdBatch06. `Incidence.FieldPlanePoint` and `Coefficients.Continuation.finiteFieldPlaneCard` concern finite-field projective planes. `P02.projectiveUnitSection_represents` supplies a real unit-sphere representative. `NewBatch01.projectiveQuadratic_expand` reads an already selected real chart, while `Coefficients.Continuation.rectangularRankBadProjectionNull` treats a rectangular rank-incidence under pivot hypotheses. None of these checked interfaces takes the actual row-first cubic `Λ` and simultaneously proves the normalization, complementary coordinates and invariance of the label equations. [Incidence/PlaneOrderTarget.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ad7f5142df31c6c5071157f4a104016d81b9b15c/CriticalEmbedding/Incidence/PlaneOrderTarget.lean) · [Coefficients/Continuation/FiniteOldPlane.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ad7f5142df31c6c5071157f4a104016d81b9b15c/CriticalEmbedding/Coefficients/Continuation/FiniteOldPlane.lean) · [SignedPencils/P02/ProjectiveUnitSection.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ad7f5142df31c6c5071157f4a104016d81b9b15c/CriticalEmbedding/SignedPencils/P02/ProjectiveUnitSection.lean) · [NewBatch01/ProjectiveQuadratic.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ad7f5142df31c6c5071157f4a104016d81b9b15c/CriticalEmbedding/NewBatch01/ProjectiveQuadratic.lean) · [Coefficients/Continuation/RectangularRankIncidence.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ad7f5142df31c6c5071157f4a104016d81b9b15c/CriticalEmbedding/Coefficients/Continuation/RectangularRankIncidence.lean)

Original P01.04.c retains the projective parameter payment in the four-direction incidence: selecting and varying pairs, conditions on the frozen readings, algebraic dimensions and projections, and the comparison of real and complex data all require that original argument. A type equivalence for one chart and the vector-space dimension of its free coordinates do not establish those claims. In particular this note claims no algebraic chart isomorphism or constructibility theorem. [Original SignedPencils planning](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ad7f5142df31c6c5071157f4a104016d81b9b15c/CriticalEmbedding/SignedPencils/PROOF_BLUEPRINT.md#L276)

**Coordination evidence.** The live Issue #1 audit covered pages 1–9, 758 comments through `7462795274`, including an empty page 9. The original P01.04.c retains the multi-direction dimension payment. The FrozenWitness registration explicitly reserves that owner’s projective and incidence steps. The published cubic handoff already identifies ordinary-transpose linearity for pure projective rescaling. T25 normalizes a different continuous dual covector against a missed basis vector of a derivative. The reviewed registrations contain no anonymous check combining the actual cubic matrix, pivot, inverse complement chart, zero equations and complementary dimension. [FrozenWitness registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460949045) · [Cubic handoff](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7462668219) · [T25 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7453733453)

**Source evidence.** Mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The live target inventory at `dc059d6c94df3949c7ae35cb725dbcf87a5aeb5d` covered the root scope directories, Incidence, Coefficients/Continuation, SignedPencils/P02, NewBatch01 and the direct inventories of all ten ThirdBatch scopes. The comparison to `ad7f5142df31c6c5071157f4a104016d81b9b15c` changed 14 ThirdBatch07 residual-packet planning and verification files. The registered CubicTensor blueprint and the local CT implementation agree on the row-first ordinary-transpose identity. This note is a source-level reuse recommendation. The proposed signature was not elaborated, no native command was run, and this review made no remote claim or production change.
