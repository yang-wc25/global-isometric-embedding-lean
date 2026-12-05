# H26. Central physical readings in the elected reference basis

Proposed file `FixedMaterialCentral.lean` exports one theorem. It takes the same material data and ordered frames as the fixed-material smoothness calculation. On the central slice, the angle, both right covectors and both lifted left rows have specified values. The theorem computes the two actual complex matrices from those values. The target basis is part of the data, so the order and normalization of its reference rows are explicit.

## Complete proposed Lean signature

```lean
import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading
import CriticalEmbedding.NewBatch06.PhysicalLeftRestriction
import Mathlib.LinearAlgebra.Dual.Basis

noncomputable section
open Filter Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Topology

namespace CriticalEmbedding.NewBatch06

theorem fixedMaterial_central_readings_eq_reference_pair
    {V S N T ι κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [Fintype κ] [DecidableEq κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (Hmetric : S ≃L[ℝ] StrongDual ℝ S)
    (Bhat : S →L[ℝ] N) (Dshape : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (target : Basis κ ℝ T) (red : Bhat.ker →L[ℝ] T)
    (ξ₀ : StrongDual ℝ V) (b : Fin 2 → StrongDual ℝ V)
    (a c₀ c₁ : κ → ℝ) (t₀ : ℝ)
    (ξ : ℝ → StrongDual ℝ V) (r : ℝ → Fin 2 → StrongDual ℝ V)
    (left : ℝ → Fin 2 → StrongDual ℝ Bhat.ker)
    (hcentral :
      let row (v : κ → ℝ) : StrongDual ℝ Bhat.ker :=
        (target.dualBasis.equivFun.symm v).toContinuousLinearMap.comp red
      ∀ᶠ s in 𝓝 t₀, ξ s = ξ₀ ∧ r s = b ∧
        left s = ![row a, row (c₀ + s • c₁)]) :
    let A := contractionKernelCovectorOperator j.toLinearMap
    let Q (u : StrongDual ℝ Bhat.ker) : S :=
      ((InnerProductSpace.toDual ℝ Bhat.ker).symm u : Bhat.ker)
    let pos (β : StrongDual ℝ V) (u : StrongDual ℝ Bhat.ker) (i : ι) : ℝ :=
      (e.coord i) (A β (Q u))
    let cov (angle β : StrongDual ℝ V) (u : StrongDual ℝ Bhat.ker) (i : ι) : ℝ :=
      metricRowCoefficient Hmetric Bhat (mixedStressCovector j angle β)
        (Dshape (e i) (Q u))
    let rowRef (k : κ) : StrongDual ℝ Bhat.ker := (target.coord k).toContinuousLinearMap.comp red
    let Xref (ν : Fin 2) : Matrix ι κ ℝ := fun i k => pos (b ν) (rowRef k) i
    let Fref (ν : Fin 2) : Matrix ι κ ℝ := fun i k => cov ξ₀ (b ν) (rowRef k) i
    let X (s : ℝ) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => pos (r s ν) (left s h) i
    let F (s : ℝ) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => cov (ξ s) (r s ν) (left s h) i
    ∀ᶠ s in 𝓝 t₀,
      columnsOfRealImag (X s 0) (X s 1) =
        columnsOfRealImag (Xref 0) (Xref 1) * realPairColumns a (c₀ + s • c₁) ∧
      columnsOfRealImag (F s 0) (F s 1) =
        columnsOfRealImag (Fref 0) (Fref 1) * realPairColumns a (c₀ + s • c₁)

end CriticalEmbedding.NewBatch06
```

## Proof and link to the opening

1. Expand `target.dualBasis.equivFun.symm v` by `Basis.sum_equivFun` in the dual basis. Its coefficients are exactly `v k`; its basis functionals are `target.coord k` by `Basis.dualBasis_apply`. Conversion to continuous linear maps and composition with the fixed reduction give `row v = ∑ k, v k • rowRef k`. Thus the row associated to `c₀ + s • c₁` uses the same reference basis as the row associated to `a`.
2. For fixed right vector, angle and material index, both displayed readings are real-linear in the lifted left row. Riesz inversion in the real kernel and inclusion into the stress space are real-linear. For the position reading, compose with the actual contraction and `e.coord i`. For the covector reading, compose with `Dshape (e i)` and the actual `metricRowCoefficient`. Apply this linearity to the finite sum. The two-by-two real table for each right vector is now the corresponding large real table multiplied by the two real coordinate columns.
3. Apply the existing R3 theorem `physicalRightColumns_restrictPhysicalLeftPair` to these tables. One can bundle the two reference matrices by `Fintype.linearCombination ℝ Xref` and `Fintype.linearCombination ℝ Fref`; evaluation at `Pi.single ν 1` recovers the specified right vector's matrix by `Fintype.linearCombination_apply_single`. This yields multiplication by the same `realPairColumns a (c₀ + s • c₁)` for both complex matrices. It handles the sign implicit in the already selected second right vector.
4. The original opening specializes `T` to the orthogonal complement of the reference angular operator's range, `target` to its chosen basis, and `red` to its orthogonal target projection. Its central evaluation and reference-lift identities must supply the three displayed source germs for the *same* opening. The smoothness of these evaluations away from the central slice is a separate geometric input. If an earlier election supplies externally named complex tables `X₀,F₀`, the integrator must establish in the same material and Schur bases that they equal `columnsOfRealImag (Xref 0) (Xref 1)` and its covector counterpart. The conclusion then rewrites to the central matching hypothesis of H15.

## Scope and dependencies

The equality uses only finite sums over the target basis and real linearity of the physical readings. It therefore holds for zero or dependent right and left vectors, for a zero-dimensional row model and for a general continuous-linear reduction. Positivity, surjectivity, kernel nullity, rank, linear independence and regularity become relevant when interpreting the row coefficient as the actual derivative, constructing the opening or applying the spectral theorems. H26 selects no frames, times, targets or physical tables. Its reference tables are computed entry by entry. The source names, dependence on the material derivative, and the upstream proof obligations are tracked in [the fixed-material handoff](PHYSICAL_FAMILY_REUSE_ADDENDUM.md). This is a plan for one public declaration; its compilation and any changes required by the pinned APIs will be recorded during implementation.
