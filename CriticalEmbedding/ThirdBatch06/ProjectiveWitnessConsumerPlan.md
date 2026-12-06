# A coordinate chart for the given nonzero cubic witness

Proposed local path: `CriticalEmbedding/ThirdBatch06/ProjectiveWitnessChecks.lean`. One anonymous check, zero new public declarations. The input is the actual given nonzero matrix Λ. The conclusion chooses a scalar normalization of that same matrix at a specific pivot, preserves its complete table of zero equations at the original row data, and counts the remaining free coordinates. No span-failure version is proposed in parallel. The finite-label instance of `cubicWitness_kernel_finrank_and_span_iff` already supplies the equivalence between a deficient span and the existence of a nonzero witness if it is needed separately. [Fixed manuscript, TeX 1605–1615](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1605-L1615)

## Exact anonymous signature

```lean
import CriticalEmbedding.ThirdBatch06.CubicTensor
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Card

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

## Local dependency order

| Step | Inputs | Result for the given witness |
| --- | --- | --- |
| 1. Pick a pivot | Λ≠0, `Function.uncurry`, function extensionality or `Function.ne_iff` | With I=ρ×(ρ×ν), choose i₀∈I where v(i₀)≠0. If v were zero, evaluating at every pair would give Λ=0. |
| 2. Normalize and reconstruct | Step 1, `inv_mul_cancel₀`, `Equiv.funSplitAt i₀ K` | Put s=v(i₀)⁻¹ and z₀=s•v. Then z₀(i₀)=1. Take y to be the other coordinates of z₀. The inverse of the very same split map on (1,y) is z₀; hence z is both the required reconstruction and an exact scalar multiple of v. |
| 3. Retain every label equation | Step 2, `cubicWitness_eq_transpose_mulVec`, `C.transpose.mulVecLin.map_smul`, s≠0 | Cᵀz=s•Cᵀv, and Cᵀv is the complete original `frozenWeightedWitness` for Λ. Over a field, multiplication by s preserves and reflects zero. This gives the single table equality-to-zero iff in the header. A label set J of any cardinality is allowed. |
| 4. Count chart coordinates | `Module.finrank_fintype_fun_eq_card`, `Fintype.card_subtype_compl`, `Fintype.card_subtype_eq`, `Fintype.card_pos_iff` | The complement of i₀ has cardinality card(I)−1; the actual pivot gives card(I)>0, proving dim(K^(I∖{i₀}))+1=card(I). By `Fintype.card_prod`, card(I)=card(ρ)²·card(ν); for the paper this is 2r². |

The normalized matrix can be recovered as `Function.curry z`, whose uncurrying is z. The header records the stronger identity between normalized and original vectors, so the same projective class, all actual labels, the original mask and the original row table are retained. A projective quotient representation and an algebraic chart structure are unnecessary for this implication. The counted space is the available scalar-coordinate space before imposing Cᵀz=0. It does not give the dimension of the solution fiber or its projection. No result about the four directions, witness incidence, frame changes, smooth parameter selection or the independent-label election is asserted.

When I is empty the conditional signature is vacuously valid: the premise Λ≠0 is impossible, since every matrix with no entries is zero. There is no additional `Nonempty`, `Fintype J`, dimension or decidable equality assumption on S, Y or K. Decidable equality of I suffices for the defined split map and its complement subtype. The hypothesis hΛ refers to the witness matrix alone and makes no assumption about its measured values.

The source of the exact header is the existing [projective witness reuse audit](CubicProjectiveWitnessReuse.md), SHA256 `0d7cd8cd26ed545542915520214e97befb95d6bf1a27cdcf2285f3856e60d5a1`. It was checked against the pinned [split-map definition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Prod.lean#L496-L504), [complement-cardinality formula](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Fintype/Card.lean#L395-L409) and [registered CT source specification](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/c5cfc6dbc5e2a188d21c0bc52abc6ddec7a7ffe9/CriticalEmbedding/ThirdBatch06/CubicTensorBlueprint.md). The reuse audit inspected the ledger through comment 7462795274 at snapshot `ad7f5142df31c6c5071157f4a104016d81b9b15c`; registration still requires a fresh check by the coordinator. This is a statement proposal with no proof body, elaboration, native command, new claim or verified-incidence assertion.
