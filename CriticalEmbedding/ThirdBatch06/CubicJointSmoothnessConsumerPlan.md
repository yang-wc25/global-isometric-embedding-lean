# Joint complex smoothness of the fixed-data cubic witness

This prospective anonymous consumer applies the per-label polynomial evaluation identity to the whole label vector. The row table and the matrix witness vary together throughout their product space. The row-reading map, square scores, observations and mask are fixed.

## Exact candidate header

```lean
import CriticalEmbedding.ThirdBatch06.CubicPolynomial
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

open CriticalEmbedding.ThirdBatch06
open scoped ContDiff Matrix.Norms.Elementwise

example {S Y ρ ν J : Type*}
    [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    [AddCommGroup Y] [Module ℂ Y]
    [Fintype ρ] [Fintype ν] [Fintype J]
    (F : S →ₗ[ℂ] Y) (q : J → Module.Dual ℂ S)
    (e : J → ν → Module.Dual ℂ Y) (m : J → ℂ) :
    ContDiff ℂ ∞ (fun z : (ρ → S) × Matrix ρ (ρ × ν) ℂ =>
      frozenWeightedWitness F q (cubicWitnessWeights e m z.2) z.1)
```

## Existing declarations and dependency order

1. **Give the actual pair its normed-space structure.** Write `D = (ρ → S) × Matrix ρ (ρ × ν) ℂ`. The norm on the witness matrix is the elementwise supremum norm, selected by the local scope in the header. Mathlib provides the complex normed space on the matrix, its finite-dimensional instance, and those on a finite family of rows and on the product. This also covers empty index types. `Y` is used only for fixed scalar coefficients. [Matrix norm and scoped instances](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Matrix/Normed.lean#L198-L218) · [Finite-dimensional matrices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/FiniteDimensional.lean#L37-L43) · [Finite-dimensional row families](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/FiniteDimensional/Defs.lean#L94-L101)
2. **Match the polynomial variables to scalar linear coordinates on `D`.** Choose `b := Module.finBasis ℂ S` locally with basis index `β = Fin (Module.finrank ℂ S)`. The polynomial index is `σ = (ρ × β) ⊕ (ρ × (ρ × ν))`. Form the local family `c : σ → D →ₗ[ℂ] ℂ`. For `Sum.inl (a,k)` compose product-first projection, row projection at `a`, then `b.coord k`. For `Sum.inr (a,(d,t))` compose product-second projection with `Matrix.entryLinearMap ℂ ℂ a (d,t)`. Hence `c i z` is exactly `b.repr (z.1 a) k` or `z.2 a (d,t)`, respectively. The last expression is `Function.uncurry z.2 (a,(d,t))`. The scalar maps are continuous by finite dimensionality of `D`. [Chosen finite basis](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dimension/Free.lean#L330-L337) · [Basis coordinate](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Basis/Defs.lean#L658-L665) · [Matrix entry map and index order](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Matrix/Basic.lean#L332-L350)
3. **Use the fixed library’s multivariate evaluation theorem.** For each `j`, put `Pj := cubicWitnessPolynomial ρ b F q e m j`. The existing `AnalyticOnNhd.eval_linearMap' (𝕜 := ℂ) c Pj` proves analyticity on `Set.univ` of `fun z => MvPolynomial.eval (fun i => c i z) Pj`. It directly accepts the algebraic coordinate maps and supplies their continuity on the finite-dimensional domain. Its conclusion uses the same `MvPolynomial.eval` as the local polynomial identity. `AnalyticOnNhd.contDiff` gives `ContDiff ℂ ∞` for this scalar function. [Multivariate evaluation on linear coordinates](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Analytic/Polynomial.lean#L71-L89) · [Analyticity implies smoothness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Defs.lean#L1182-L1187)
4. **Recover the actual function and all its labels.** At `z`, split the coordinate index into its two summands. Apply `eval_cubicWitnessPolynomial b F q e m j z.1 z.2` with that same row table and witness. It identifies the preceding evaluation with `frozenWeightedWitness F q (cubicWitnessWeights e m z.2) z.1 j`. Pointwise equality for all `z` rewrites the per-label smoothness statement. Then `contDiff_pi.mpr` gives the vector-valued claim on the displayed product. The finite-label instance is used to assemble a normed Pi target. [Registered polynomial identity](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b3bac41089c463c89203b89e805d67d391adc85d/CriticalEmbedding/ThirdBatch06/CubicPolynomialBlueprint.md) · [Finite-product smoothness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Operations.lean#L106-L118)

The application works over the ordinary complex-bilinear cubic formula, with the same row table in the two scalar readings and one factor of the given mask. A zero mask and a zero witness are allowed. The proof uses no continuity or norm on `Y`, joint regularity of varying physical coefficients, selected labels, geometric pair, rank assumption or submersion. It gives a smooth function of `(A,Λ)` for each fixed set of coefficients. The original parameter-dependent geometric incidence, projection bounds and elections remain with SignedPencils. [Original geometric dependencies](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/808c645bc5e823720b2b890875630906ad3ab32d/CriticalEmbedding/SignedPencils/PROOF_BLUEPRINT.md#L274-L277)

The earlier frozen-slice handoff varies rows only along `ker F` at one fixed weight table and identifies an affine restriction. This proposal uses the specific recomputed cubic weights and also varies Λ. The local CP source (`CubicPolynomial.lean`, lines 21–41 and 62–68) gives the polynomial, its evaluation and the formal degree bound. This consumer uses the evaluation theorem; no degree estimate is needed to deduce smoothness. No existing joint statement using this witness was found in the local project sources reviewed. This phase-one consumer is registered as T306.SM1 in Issue #1 comment 7464241355, with reserved source CubicJointSmoothnessChecks.lean. Its complete declaration is published and fully read back before a proof body is written. The source inspection used Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. It produced one body-free anonymous header, zero public names, and no native or publication result.
