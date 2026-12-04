import CriticalEmbedding.Stress.CharacterHarmonicVariation
import CriticalEmbedding.Stress.TwoMarkIncidenceReadings
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The coefficient variation of the scalar marked equation and its angular
derivative, at fixed slow parameter and in a common local stress chart. The
row derivatives can therefore include the derivative of that stress chart. -/

noncomputable section
open scoped BigOperators InnerProductSpace

namespace CriticalEmbedding.Stress

variable {I J E W : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

def angularLine (θ : J → Real.Angle) (ω : J → ℝ) (t : ℝ) (j : J) :=
  θ j + ((t * ω j : ℝ) : Real.Angle)

def markedEnergyColumn (T : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : J → ℤ) (θ : J → Real.Angle) := T (fourHarmonicColumn (markedIntegerAngle b θ))

def markedEnergyDerivative (T : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : J → ℤ) (θ : J → Real.Angle) (ω : J → ℝ) :=
  markedIntegerRate b ω • T (fourHarmonicVelocity (markedIntegerAngle b θ))

/-- Product rule for the actual marked angle, the varying rows, and a
varying Riesz representative in the local chart. -/
theorem markedAngularJet_hasDerivAt
    (T : I → EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : I → J → ℤ) (θ : J → Real.Angle) (ω : J → ℝ)
    (row : ℝ → I → W →ₗ[ℝ] ℝ) (dr : I → W →ₗ[ℝ] ℝ)
    (hrow : ∀ i w, HasDerivAt (fun t => row t i w) (dr i w) 0)
    (l : ℝ → E) (dl : E) (hl : HasDerivAt l dl 0)
    (H : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (w : W) :
    HasDerivAt (fun t => ∑ i, row t i w *
      ⟪l t, H i (markedEnergyColumn (T i) (b i) (angularLine θ ω t))⟫_ℝ)
      (∑ i, (dr i w * ⟪l 0, H i (markedEnergyColumn (T i) (b i) θ)⟫_ℝ +
        row 0 i w * (⟪l 0, H i (markedEnergyDerivative (T i) (b i) θ ω)⟫_ℝ +
                     ⟪dl, H i (markedEnergyColumn (T i) (b i) θ)⟫_ℝ))) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  have h := (H i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (character_fourHarmonic_hasDerivAt (T i) (b i) θ ω)
  change HasDerivAt (fun t => H i (markedEnergyColumn (T i) (b i) (angularLine θ ω t)))
    (H i (markedEnergyDerivative (T i) (b i) θ ω)) 0 at h
  have hbase : angularLine θ ω 0 = θ := by funext j; simp [angularLine]
  simpa only [hbase] using! (hrow i w).fun_mul (hl.inner ℝ h)

/-- Hold *all* first vector readings fixed at zero. A nominated k-list
of nonzero integer rates with a Gram floor then realizes any second
functional, including the actual moving-row and moving-line derivative. -/
theorem exists_vertical_markedAngularJet
    (T : I → EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : I → J → ℤ) (θ : J → Real.Angle) (ω : J → ℝ)
    (row : ℝ → I → W →ₗ[ℝ] ℝ) (dr : I → W →ₗ[ℝ] ℝ)
    (hrow : ∀ i w, HasDerivAt (fun t => row t i w) (dr i w) 0)
    (l : ℝ → E) (dl : E) (hl : HasDerivAt l dl 0) (hn : l 0 ≠ 0)
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (s : Finset I)
    (hdet : ∀ i ∈ s, markedIntegerRate (b i) ω ≠ 0)
    (hrank : ∀ i ∈ s, 3 ≤ Module.finrank ℝ (A i).range)
    (κ : ℝ) (hκ : 0 < κ) (hfloor : ∀ w, κ * ‖w‖^2 ≤ ∑ i ∈ s, (row 0 i w)^2)
    (target : W →ₗ[ℝ] ℝ) :
    ∃ H ∈ sphereCoefficientTangents A,
      (∀ i, H i (markedEnergyColumn (T i) (b i) θ) = 0) ∧
      ∀ w, HasDerivAt (fun t => ∑ i, row t i w *
        ⟪l t, H i (markedEnergyColumn (T i) (b i) (angularLine θ ω t))⟫_ℝ) (target w) 0 := by
  classical
  let trow (i : I) : W →ₗ[ℝ] ℝ := if i ∈ s then row 0 i else 0
  have detect (w : W) (hw : ∀ i, trow i w = 0) : w = 0 := by
    have hz : ∑ i ∈ s, (row 0 i w)^2 = 0 := Finset.sum_eq_zero fun i hi => by
      have hi' : row 0 i w = 0 := by simpa [trow, hi] using hw i
      simp [hi']
    by_contra h
    exact (not_le_of_gt (mul_pos hκ (pow_pos (norm_pos_iff.mpr h) 2))) (hz ▸ hfloor w)
  obtain ⟨d, hd⟩ := exists_tensor_sum_of_detects trow detect target
  let v (i : I) := if i ∈ s then (d i / ‖l 0‖^2) • l 0 else 0
  have vary (i : I) : ∃ H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A i) H = 0 ∧
      H (markedEnergyColumn (T i) (b i) θ) = 0 ∧
      H (markedEnergyDerivative (T i) (b i) θ ω) = v i := by
    by_cases hi : i ∈ s
    · obtain ⟨H, ht, hf, hreal⟩ := exists_character_tangent_fixed_first (T i) (b i) θ ω
        (hdet i hi) (A i) (hrank i hi) (v i)
      have hcan := H.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
        (character_fourHarmonic_hasDerivAt (T i) (b i) θ ω)
      exact ⟨H, ht, hf, hcan.unique hreal⟩
    · exact ⟨0, by simp, by simp, by simp [v, hi]⟩
  choose H htan hfirst hvel using vary
  refine ⟨H, fun i _ => htan i, hfirst, ?_⟩
  intro w
  have hh := markedAngularJet_hasDerivAt T b θ ω row dr hrow l dl hl H w
  have he (i : I) : row 0 i w * ⟪l 0, v i⟫_ℝ = trow i w • d i := by
    by_cases hi : i ∈ s
    · simp [trow, v, hi, real_inner_smul_right, smul_eq_mul,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))]
    · simp [v, trow, hi]
  simpa only [hfirst, hvel, inner_zero_right, mul_zero, add_zero, zero_add, he, hd] using hh

/-- At a detected nonzero angular direction, independently prescribe both
the scalar equation and its directional derivative on the same marked
stress fiber by a single tangent coefficient family. -/
theorem exists_joint_markedAngularJet
    (T : I → EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : I → J → ℤ) (θ : J → Real.Angle) (ω : J → ℝ)
    (row : ℝ → I → W →ₗ[ℝ] ℝ) (dr : I → W →ₗ[ℝ] ℝ)
    (hrow : ∀ i w, HasDerivAt (fun t => row t i w) (dr i w) 0)
    (l : ℝ → E) (dl : E) (hl : HasDerivAt l dl 0) (hn : l 0 ≠ 0)
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (s : Finset I)
    (hdet : ∀ i ∈ s, markedIntegerRate (b i) ω ≠ 0) (hrank : ∀ i, 3 ≤ Module.finrank ℝ (A i).range)
    (κ : ℝ) (hκ : 0 < κ) (hfloor : ∀ w, κ * ‖w‖^2 ≤ ∑ i ∈ s, (row 0 i w)^2)
    (target₀ target₁ : W →ₗ[ℝ] ℝ) :
    ∃ H ∈ sphereCoefficientTangents A, (∀ w, ∑ i, row 0 i w *
      ⟪l 0, H i (markedEnergyColumn (T i) (b i) θ)⟫_ℝ = target₀ w) ∧
      ∀ w, HasDerivAt (fun t => ∑ i, row t i w *
        ⟪l t, H i (markedEnergyColumn (T i) (b i) (angularLine θ ω t))⟫_ℝ) (target₁ w) 0 := by
  classical
  let x (i : I) := markedEnergyColumn (T i) (b i) θ
  let dx (i : I) := markedEnergyDerivative (T i) (b i) θ ω
  have detect (w : W) (hw : ∀ i, row 0 i w = 0) : w = 0 := by
    by_contra h
    exact (not_le_of_gt (mul_pos hκ (pow_pos (norm_pos_iff.mpr h) 2))) (by simpa [hw] using hfloor w)
  obtain ⟨d, hd⟩ := exists_tensor_sum_of_detects (row 0) detect target₀
  have vary (i : I) : ∃ H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A i) H = 0 ∧ ⟪l 0, H (x i)⟫_ℝ = d i := by
    let a := markedIntegerAngle (b i) θ
    let u : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![x i, T i (fourHarmonicVelocity a)]
    have hu : LinearIndependent ℝ u := (fourHarmonic_energy_coordinates (T i)).2.2.1 a
    have hn' : Fintype.card (Fin 2) < Module.finrank ℝ (A i).range := by rw [Fintype.card_fin]; exact hrank i
    obtain ⟨H, ht, hv⟩ := exists_tangent_evaluations (EuclideanSpace.basisFun (Fin 4) ℝ) (A i) u hu hn'
      ![(d i / ‖l 0‖^2) • l 0, 0]
    have hread : H (x i) = (d i / ‖l 0‖^2) • l 0 := hv 0
    exact ⟨H, ht, by rw [hread, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))]⟩
  choose H₀ ht₀ hval using vary
  let D : W →ₗ[ℝ] ℝ := ∑ i, (⟪l 0, H₀ i (x i)⟫_ℝ • dr i +
    (⟪l 0, H₀ i (dx i)⟫_ℝ + ⟪dl, H₀ i (x i)⟫_ℝ) • row 0 i)
  obtain ⟨H₁, ht₁, hz, hv⟩ := exists_vertical_markedAngularJet T b θ ω row dr hrow l dl hl hn A s
    hdet (fun i _ => hrank i) κ hκ hfloor (target₁ - D)
  have ht : H₀ ∈ sphereCoefficientTangents A := fun i _ => ht₀ i
  refine ⟨H₀ + H₁, (sphereCoefficientTangents A).add_mem ht ht₁, ?_, ?_⟩
  · intro w
    change (∑ i, row 0 i w * ⟪l 0, H₀ i (x i) + H₁ i (x i)⟫_ℝ) = _
    simpa only [x, hz, add_zero, hval, smul_eq_mul] using hd w
  · intro w
    have hd₀ : HasDerivAt (fun t => ∑ i, row t i w *
        ⟪l t, H₀ i (markedEnergyColumn (T i) (b i) (angularLine θ ω t))⟫_ℝ) (D w) 0 := by
      simpa [D, x, dx, LinearMap.sum_apply, smul_eq_mul, mul_comm] using
        markedAngularJet_hasDerivAt T b θ ω row dr hrow l dl hl H₀ w
    have hh := hd₀.fun_add (hv w)
    have hsum : D w + (target₁ - D) w = target₁ w := by simp
    rw [hsum] at hh
    simpa only [Pi.add_apply, LinearMap.add_apply, inner_add_right, mul_add, Finset.sum_add_distrib] using! hh

#print axioms markedAngularJet_hasDerivAt
#print axioms exists_vertical_markedAngularJet
#print axioms exists_joint_markedAngularJet

end CriticalEmbedding.Stress
