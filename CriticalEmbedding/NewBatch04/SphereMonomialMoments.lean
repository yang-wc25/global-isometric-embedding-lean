module

public import CriticalEmbedding.NewBatch04.ComplexAmbientHaar
public import CriticalEmbedding.NewBatch04.HardyNormalization
public import CriticalEmbedding.NewBatch04.RadialGaussianMoments
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Tactic.LinearCombination

/-! Moments on the probability measure obtained by normalizing complex Haar surface measure. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric

namespace CriticalEmbedding.NewBatch04

abbrev ComplexUnitSphere (m : ℕ) := ↥(sphere (0 : EuclideanSpace ℂ (Fin m)) 1)

def complexSphereProbability {m : ℕ} (_hm : 0 < m) : Measure (ComplexUnitSphere m) :=
  (((complexAmbientHaar m).toSphere) univ)⁻¹ • (complexAmbientHaar m).toSphere

instance complexSphereProbability_isProbabilityMeasure {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (complexSphereProbability hm) := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let : NeZero (complexAmbientHaar m).toSphere := ⟨(complexAmbientHaar m).toSphere_ne_zero⟩
  unfold complexSphereProbability
  infer_instance

theorem complexSphereSurfaceMass_pos {m : ℕ} (hm : 0 < m) :
    0 < (complexAmbientHaar m).toSphere.real univ := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let : NeZero (complexAmbientHaar m).toSphere := ⟨(complexAmbientHaar m).toSphere_ne_zero⟩
  exact measureReal_univ_pos

/-- Polar change of variables for the actual complex product Haar measure. -/
theorem complexSpherePolarIntegral {m : ℕ} (hm : 0 < m) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : EuclideanSpace ℂ (Fin m) → G) :
    (∫ x, f x ∂complexAmbientHaar m) =
      ∫ u : ComplexUnitSphere m × Ioi (0 : ℝ), f (u.2.1 • u.1.1)
        ∂(complexAmbientHaar m).toSphere.prod (.volumeIoiPow (2 * m - 1)) := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let e := homeomorphUnitSphereProd (EuclideanSpace ℂ (Fin m))
  have hd : Module.finrank ℝ (EuclideanSpace ℂ (Fin m)) = 2 * m := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  calc
    _ = ∫ x : ({0}ᶜ : Set (EuclideanSpace ℂ (Fin m))), f x.1
        ∂(complexAmbientHaar m).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    _ = ∫ u, f (e.symm u).1 ∂(complexAmbientHaar m).toSphere.prod
        (.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℂ (Fin m)) - 1)) := by
      have hp : MeasurePreserving e ((complexAmbientHaar m).comap Subtype.val)
          ((complexAmbientHaar m).toSphere.prod
            (.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℂ (Fin m)) - 1))) :=
        (complexAmbientHaar m).measurePreserving_homeomorphUnitSphereProd
      simpa only [Homeomorph.symm_apply_apply] using
        hp.integral_comp e.measurableEmbedding (fun u => f (e.symm u).1)
    _ = _ := by simp only [e, homeomorphUnitSphereProd_symm_apply_coe, hd]

def complexMonomialSq {m : ℕ} (a : HardyIndex m) (x : EuclideanSpace ℂ (Fin m)) : ℝ :=
  ∏ i, ‖x i‖ ^ (2 * a i)

theorem complexMonomialSq_smul {m : ℕ} (a : HardyIndex m) (r : ℝ) (hr : 0 ≤ r)
    (x : EuclideanSpace ℂ (Fin m)) :
    complexMonomialSq a (r • x) = r ^ (2 * degree a) * complexMonomialSq a x := by
  simp only [complexMonomialSq, PiLp.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, degree, Finset.mul_sum]

theorem sphereGaussianMonomialFactorization {m : ℕ} (hm : 0 < m) (a : HardyIndex m) :
    (∫ x, complexMonomialSq a x * Real.exp (-‖x‖ ^ 2) ∂complexAmbientHaar m) =
      (∫ u : ComplexUnitSphere m, complexMonomialSq a u.1 ∂(complexAmbientHaar m).toSphere) *
      ∫ r : Ioi (0 : ℝ), r.1 ^ (2 * degree a) * Real.exp (-r.1 ^ 2)
        ∂Measure.volumeIoiPow (2 * m - 1) := by
  rw [complexSpherePolarIntegral hm]
  calc
    _ = ∫ u : ComplexUnitSphere m × Ioi (0 : ℝ),
        complexMonomialSq a u.1.1 * (u.2.1 ^ (2 * degree a) * Real.exp (-u.2.1 ^ 2))
          ∂(complexAmbientHaar m).toSphere.prod (.volumeIoiPow (2 * m - 1)) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      rintro ⟨u, r⟩
      have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      simp only [complexMonomialSq_smul a r.1 r.2.out.le, norm_smul, Real.norm_eq_abs,
        abs_of_pos r.2.out, hu, mul_one]
      ring
    _ = _ := integral_prod_mul (μ := (complexAmbientHaar m).toSphere)
      (ν := Measure.volumeIoiPow (2 * m - 1)) (L := ℝ)
      (fun u : ComplexUnitSphere m => complexMonomialSq a u.1)
      (fun r : Ioi (0 : ℝ) => r.1 ^ (2 * degree a) * Real.exp (-r.1 ^ 2))

theorem sphereSurfaceMonomialMoment_mul {m : ℕ} (hm : 0 < m) (a : HardyIndex m) :
    Real.pi ^ m * ((∏ i, (a i).factorial : ℕ) : ℝ) =
      (∫ u : ComplexUnitSphere m, complexMonomialSq a u.1 ∂(complexAmbientHaar m).toSphere) *
        (((degree a + (m - 1)).factorial : ℝ) / 2) := by
  rw [← complexAmbientGaussianMonomialMoment a, ← radialGaussianMoment hm (degree a)]
  exact sphereGaussianMonomialFactorization hm a

theorem complexSphereSurfaceMass_mul {m : ℕ} (hm : 0 < m) :
    Real.pi ^ m = (complexAmbientHaar m).toSphere.real univ * (((m - 1).factorial : ℝ) / 2) := by
  simpa [complexMonomialSq, degree] using sphereSurfaceMonomialMoment_mul hm (0 : HardyIndex m)

/-- The square of the Hardy coefficient is the sphere mean of the squared monomial. -/
theorem sphereProbabilityMonomialMoment {m : ℕ} (hm : 0 < m) (a : HardyIndex m) :
    (∫ u : ComplexUnitSphere m, complexMonomialSq a u.1 ∂complexSphereProbability hm) =
      hardyMonomialNorm a ^ 2 := by
  have hC : ((degree a + (m - 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hmass := (complexSphereSurfaceMass_pos hm).ne'
  have h := sphereSurfaceMonomialMoment_mul hm a
  rw [complexSphereSurfaceMass_mul hm] at h
  rw [complexSphereProbability, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    hardyMonomialNorm, Real.sq_sqrt (by positivity)]
  change ((complexAmbientHaar m).toSphere.real univ)⁻¹ * _ = _
  rw [← div_eq_inv_mul]
  apply (div_eq_div_iff hmass hC).mpr
  linear_combination -2 * h

end CriticalEmbedding.NewBatch04
