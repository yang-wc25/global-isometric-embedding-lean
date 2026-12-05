import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading
import CriticalEmbedding.NewBatch06.PhysicalLeftRestriction
import Mathlib.LinearAlgebra.Dual.Basis

/-! Central readings in the same material and reference Schur bases. -/

noncomputable section
open Filter Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Topology

namespace CriticalEmbedding.NewBatch06

private theorem reference_row_expansion
    {K T κ : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [Fintype κ] [DecidableEq κ]
    (target : Basis κ ℝ T) (red : K →L[ℝ] T) (v : κ → ℝ) :
    (target.dualBasis.equivFun.symm v).toContinuousLinearMap.comp red =
      ∑ k, v k • (target.coord k).toContinuousLinearMap.comp red := by
  ext x
  change (target.dualBasis.equivFun.symm v) (red x) = _
  rw [Basis.equivFun_symm_apply, Basis.coe_dualBasis, LinearMap.sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

private theorem reading_pair_restriction
    {K ι κ : Type*} [AddCommGroup K] [Module ℝ K] [Fintype κ]
    (ref : κ → K) (row : (κ → ℝ) → K) (hrow : ∀ v, row v = ∑ k, v k • ref k)
    (B : Fin 2 → ι → K →ₗ[ℝ] ℝ) (a c : κ → ℝ) :
    let T (ν : Fin 2) : Matrix ι κ ℝ := fun i k => B ν i (ref k)
    let R (ν : Fin 2) : Matrix ι (Fin 2) ℝ := fun i h => B ν i (![row a, row c] h)
    columnsOfRealImag (R 0) (R 1) =
      columnsOfRealImag (T 0) (T 1) * realPairColumns a c := by
  let T (ν : Fin 2) : Matrix ι κ ℝ := fun i k => B ν i (ref k)
  let M := Fintype.linearCombination ℝ T
  let b (ν : Fin 2) : Fin 2 → ℝ := Pi.single ν 1
  let L : Matrix κ (Fin 2) ℝ := fun k h => ![a, c] h k
  have hM (ν : Fin 2) : M (b ν) = T ν := by simp [M, b]
  have hR (ν : Fin 2) : restrictPhysicalLeftPair M a c (b ν) =
      fun i h => B ν i (![row a, row c] h) := by
    change M (b ν) * L = _
    rw [hM]
    ext i h : 1
    change (∑ k, B ν i (ref k) * ![a, c] h k) = B ν i (![row a, row c] h)
    have hp : ![row a, row c] h = row (![a, c] h) := by fin_cases h <;> rfl
    rw [hp, hrow, map_sum]
    simp only [map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have H := physicalRightColumns_restrictPhysicalLeftPair M b a c
  simpa only [physicalRightColumns, hR, hM] using H

/-- In the chosen material and Schur bases, the two physical readings
on the central frame are the actual reference tables evaluated on the
same moving pair of left coordinates. -/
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
        columnsOfRealImag (Fref 0) (Fref 1) * realPairColumns a (c₀ + s • c₁) := by
  let row (v : κ → ℝ) := (target.dualBasis.equivFun.symm v).toContinuousLinearMap.comp red
  let ref (k : κ) := (target.coord k).toContinuousLinearMap.comp red
  have hrow (v : κ → ℝ) : row v = ∑ k, v k • ref k :=
    reference_row_expansion target red v
  let sharp : StrongDual ℝ Bhat.ker →L[ℝ] Bhat.ker :=
    (InnerProductSpace.toDual ℝ Bhat.ker).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Q : StrongDual ℝ Bhat.ker →ₗ[ℝ] S := Bhat.ker.subtype.comp sharp.toLinearMap
  let pos (ν : Fin 2) (i : ι) : StrongDual ℝ Bhat.ker →ₗ[ℝ] ℝ :=
    (e.coord i).comp (((contractionKernelCovectorOperator j.toLinearMap) (b ν)).toLinearMap.comp Q)
  let cov (ν : Fin 2) (i : ι) : StrongDual ℝ Bhat.ker →ₗ[ℝ] ℝ :=
    (metricRowCoefficient Hmetric Bhat (mixedStressCovector j ξ₀ (b ν))).toLinearMap.comp
      ((Dshape (e i)).toLinearMap.comp Q)
  filter_upwards [hcentral] with s hs
  obtain ⟨hξ, hr, hl⟩ := hs
  rw [hξ, hr, hl]
  exact ⟨reading_pair_restriction ref row hrow pos a (c₀ + s • c₁),
    reading_pair_restriction ref row hrow cov a (c₀ + s • c₁)⟩

end CriticalEmbedding.NewBatch06
