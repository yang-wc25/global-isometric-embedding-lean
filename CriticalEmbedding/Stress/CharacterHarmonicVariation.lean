import CriticalEmbedding.Stress.FourHarmonicReadings

/-! Along an angular tangent the integer character contributes its actual
real weight. Throughout one angular variation the label and its slow energy
coordinate change are fixed. -/

noncomputable section
open scoped BigOperators InnerProductSpace

namespace CriticalEmbedding.Stress

variable {J : Type*} [Fintype J]

def markedIntegerAngle (b : J → ℤ) (θ : J → Real.Angle) : Real.Angle := ∑ j, b j • θ j

def markedIntegerRate (b : J → ℤ) (ω : J → ℝ) : ℝ := ∑ j, (b j : ℝ) * ω j

/-- The original integer character on the moving torus mark is affine
with rate b·ω for the chosen angular lift. -/
theorem markedIntegerAngle_line (b : J → ℤ) (θ : J → Real.Angle) (ω : J → ℝ) (t : ℝ) :
    markedIntegerAngle b (fun j => θ j + ((t * ω j : ℝ) : Real.Angle)) =
      markedIntegerAngle b θ + ((t * markedIntegerRate b ω : ℝ) : Real.Angle) := by
  classical
  simp only [markedIntegerAngle, smul_add, Finset.sum_add_distrib]
  congr 1
  change ∑ j, b j • ((t * ω j : ℝ) : Real.Angle) =
    Real.Angle.coeHom (t * ∑ j, (b j : ℝ) * ω j)
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Real.Angle.intCast_mul_eq_zsmul]
  change (((b j : ℝ) * (t * ω j) : ℝ) : Real.Angle) = ((t * ((b j : ℝ) * ω j) : ℝ) : Real.Angle)
  congr 1
  ring

/-- The actual derivative in the four energy coordinates, at fixed slow
parameter, includes the exact real factor supplied by the integer character. -/
theorem character_fourHarmonic_hasDerivAt
    (T : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : J → ℤ) (θ : J → Real.Angle) (ω : J → ℝ) :
    HasDerivAt (fun t : ℝ => T (fourHarmonicColumn
      (markedIntegerAngle b (fun j => θ j + ((t * ω j : ℝ) : Real.Angle)))))
      ((markedIntegerRate b ω) • T (fourHarmonicVelocity (markedIntegerAngle b θ))) 0 := by
  let a := markedIntegerAngle b θ
  let c := markedIntegerRate b ω
  have hlin : HasDerivAt (fun t : ℝ => a.toReal + t * c) c 0 := by
    apply (hasDerivAt_const_add_iff a.toReal).mpr
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  have hd := (fourHarmonic_energy_coordinates T).2.1 a.toReal
  have hh := hd.scomp_of_eq 0 hlin (by simp)
  simpa only [markedIntegerAngle_line, Function.comp_def, Real.Angle.coe_add, Real.Angle.coe_toReal,
    a, c] using hh

/-- At a detected angular direction one genuine Frobenius-tangent
coefficient change can hold the entire first reading fixed and realize
any target derivative along the chosen curve of torus marks. -/
theorem exists_character_tangent_fixed_first {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : J → ℤ) (θ : J → Real.Angle) (ω : J → ℝ) (hn : markedIntegerRate b ω ≠ 0)
    (A : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (hrank : 3 ≤ Module.finrank ℝ A.range) (v : E) :
    ∃ H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) A H = 0 ∧
      H (T (fourHarmonicColumn (markedIntegerAngle b θ))) = 0 ∧
      HasDerivAt (fun t : ℝ => H (T (fourHarmonicColumn
        (markedIntegerAngle b (fun j => θ j + ((t * ω j : ℝ) : Real.Angle)))))) v 0 := by
  let a := markedIntegerAngle b θ
  let c := markedIntegerRate b ω
  let r : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
    ![T (fourHarmonicColumn a), T (fourHarmonicVelocity a)]
  have hlin : LinearIndependent ℝ r := (fourHarmonic_energy_coordinates T).2.2.1 a
  have hdim : Fintype.card (Fin 2) < Module.finrank ℝ A.range := by rw [Fintype.card_fin]; exact hrank
  obtain ⟨H, ht, hv⟩ := exists_tangent_evaluations (EuclideanSpace.basisFun (Fin 4) ℝ)
    A r hlin hdim ![0, c⁻¹ • v]
  refine ⟨H, ht, hv 0, ?_⟩
  have hvel : H (T (fourHarmonicVelocity a)) = c⁻¹ • v := hv 1
  have hd := H.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (character_fourHarmonic_hasDerivAt T b θ ω)
  have htarget : H (c • T (fourHarmonicVelocity a)) = v := by
    rw [map_smul, hvel, smul_smul, mul_inv_cancel₀ hn, one_smul]
  change HasDerivAt _ (H (c • T (fourHarmonicVelocity a))) 0 at hd
  rw [htarget] at hd
  exact hd

#print axioms markedIntegerAngle_line
#print axioms character_fourHarmonic_hasDerivAt
#print axioms exists_character_tangent_fixed_first

end CriticalEmbedding.Stress
