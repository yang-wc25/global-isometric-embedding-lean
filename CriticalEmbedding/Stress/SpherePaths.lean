import CriticalEmbedding.Stress.SphereEvaluation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-! # Exact smooth variations on the coefficient energy sphere

The normalization uses the sum of squared column norms at a single slow point.
Each coefficient along the path is a linear map on the same four energy
coordinates. Its derivative at zero on every input is the prescribed H.
-/

noncomputable section

namespace CriticalEmbedding.Stress
open scoped InnerProductSpace BigOperators

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def columnEnergy (A : ι → E) : ℝ := ∑ i, ‖A i‖ ^ 2

omit [InnerProductSpace ℝ E] in
theorem columnEnergy_nonneg (A : ι → E) : 0 ≤ columnEnergy A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem columnEnergy_smul (s : ℝ) (A : ι → E) :
    columnEnergy (fun i => s • A i) = s ^ 2 * columnEnergy A := by
  simp only [columnEnergy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

theorem columnEnergy_affine (A H : ι → E) (t : ℝ) :
    columnEnergy (fun i => A i + t • H i) =
      columnEnergy A + (2 * t) * (∑ i, ⟪A i, H i⟫_ℝ) + t ^ 2 * columnEnergy H := by
  calc
    _ = ∑ i, (‖A i‖ ^ 2 + (2 * t) * ⟪A i, H i⟫_ℝ + t ^ 2 * ‖H i‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    _ = _ := by simp only [columnEnergy, Finset.mul_sum, Finset.sum_add_distrib]

def energyRadiusFactor (R q t : ℝ) : ℝ := R / Real.sqrt (R ^ 2 + t ^ 2 * q)

private theorem radicand_pos {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q) (t : ℝ) :
    0 < R ^ 2 + t ^ 2 * q :=
  add_pos_of_pos_of_nonneg (pow_pos hR 2) (mul_nonneg (sq_nonneg t) hq)

theorem energyRadiusFactor_zero {R : ℝ} (hR : 0 < R) (q : ℝ) :
    energyRadiusFactor R q 0 = 1 := by simp [energyRadiusFactor, Real.sqrt_sq hR.le, hR.ne']

theorem energyRadiusFactor_normalizes {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q) (t : ℝ) :
    energyRadiusFactor R q t ^ 2 * (R ^ 2 + t ^ 2 * q) = R ^ 2 := by
  have h := radicand_pos hR hq t
  rw [energyRadiusFactor, div_pow, Real.sq_sqrt h.le, div_mul_cancel₀ _ h.ne']

theorem energyRadiusFactor_hasDerivAt_zero {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q) :
    HasDerivAt (energyRadiusFactor R q) 0 0 := by
  let p : ℝ → ℝ := fun t => R ^ 2 + t ^ 2 * q
  have hp : HasDerivAt p 0 0 := by
    apply (hasDerivAt_const_add_iff (R ^ 2)).mpr
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const q)
  have hp0 : 0 < p 0 := radicand_pos hR hq 0
  have hs : HasDerivAt (fun t => Real.sqrt (p t)) 0 0 := by
    simpa only [zero_div] using hp.sqrt hp0.ne'
  change HasDerivAt ((fun _ : ℝ => R) / (fun t : ℝ => Real.sqrt (p t))) 0 0
  simpa only [zero_mul, mul_zero, sub_zero, zero_div] using
    (hasDerivAt_const (0 : ℝ) R).div hs (Real.sqrt_pos.2 hp0).ne'

theorem energyRadiusFactor_contDiff {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q) (n : WithTop ℕ∞) :
    ContDiff ℝ n (energyRadiusFactor R q) := by
  have hp : ContDiff ℝ n (fun t : ℝ => R ^ 2 + t ^ 2 * q) := by fun_prop
  exact contDiff_const.div (hp.sqrt fun t => (radicand_pos hR hq t).ne')
    (fun t => (Real.sqrt_pos.2 (radicand_pos hR hq t)).ne')

/-- Evaluation of the normalized affine variation at a fixed input. -/
private theorem scaledAffine_hasDerivAt {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q) (x v : E) :
    HasDerivAt (fun t : ℝ => energyRadiusFactor R q t • (x + t • v)) v 0 := by
  have ha : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    apply (hasDerivAt_const_add_iff x).mpr
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v)
  change HasDerivAt (energyRadiusFactor R q • (fun t : ℝ => x + t • v)) v 0
  simpa only [energyRadiusFactor_zero hR, one_smul, zero_smul, add_zero] using
    (energyRadiusFactor_hasDerivAt_zero hR hq).smul ha

private theorem scaledAffine_contDiff {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q) (x v : E)
    (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t : ℝ => energyRadiusFactor R q t • (x + t • v)) :=
  (energyRadiusFactor_contDiff hR hq n).smul (contDiff_const.add (contDiff_id.smul contDiff_const))

def columnSpherePath (R : ℝ) (A H : ι → E) (t : ℝ) : ι → E :=
  fun i => energyRadiusFactor R (columnEnergy H) t • (A i + t • H i)

theorem columnSpherePath_energy {R : ℝ} (hR : 0 < R) (A H : ι → E)
    (hA : columnEnergy A = R ^ 2) (htan : ∑ i, ⟪A i, H i⟫_ℝ = 0) (t : ℝ) :
    columnEnergy (columnSpherePath R A H t) = R ^ 2 := by
  unfold columnSpherePath
  rw [columnEnergy_smul, columnEnergy_affine, hA, htan, mul_zero, add_zero]
  exact energyRadiusFactor_normalizes hR (columnEnergy_nonneg H) t

theorem columnSpherePath_contDiff {R : ℝ} (hR : 0 < R) (A H : ι → E) (n : WithTop ℕ∞) :
    ContDiff ℝ n (columnSpherePath R A H) :=
  contDiff_pi.mpr fun i => scaledAffine_contDiff hR (columnEnergy_nonneg H) (A i) (H i) n

/-- A path of actual four-column coefficient operators in the prescribed energy coordinates. -/
def coefficientSpherePath (R : ℝ) (A H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (t : ℝ) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E :=
  energyRadiusFactor R (columnEnergy (fun i : Fin 4 => H (EuclideanSpace.single i 1))) t •
    (A + t • H)

theorem coefficientSpherePath_zero {R : ℝ} (hR : 0 < R)
    (A H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) : coefficientSpherePath R A H 0 = A := by
  simp [coefficientSpherePath, energyRadiusFactor_zero hR]

theorem coefficientSpherePath_energy {R : ℝ} (hR : 0 < R)
    (A H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (hA : (∑ i : Fin 4, ‖A (EuclideanSpace.single i 1)‖ ^ 2) = R ^ 2)
    (htan : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) A H = 0) (t : ℝ) :
    (∑ i : Fin 4, ‖coefficientSpherePath R A H t (EuclideanSpace.single i 1)‖ ^ 2) = R ^ 2 := by
  let a := fun i : Fin 4 => A (EuclideanSpace.single i 1)
  let v := fun i : Fin 4 => H (EuclideanSpace.single i 1)
  have ht : ∑ i, ⟪a i, v i⟫_ℝ = 0 := by
    change (∑ i, ⟪A (EuclideanSpace.basisFun (Fin 4) ℝ i),
                   H (EuclideanSpace.basisFun (Fin 4) ℝ i)⟫_ℝ) = 0 at htan
    simpa only [a, v, EuclideanSpace.basisFun_apply] using htan
  exact columnSpherePath_energy hR a v hA ht t

theorem coefficientSpherePath_hasDerivAt {R : ℝ} (hR : 0 < R)
    (A H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (r : EuclideanSpace ℝ (Fin 4)) :
    HasDerivAt (fun t => coefficientSpherePath R A H t r) (H r) 0 :=
  scaledAffine_hasDerivAt hR
    (columnEnergy_nonneg (fun i : Fin 4 => H (EuclideanSpace.single i 1))) (A r) (H r)

theorem coefficientSpherePath_contDiff_apply {R : ℝ} (hR : 0 < R)
    (A H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (r : EuclideanSpace ℝ (Fin 4)) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t => coefficientSpherePath R A H t r) :=
  scaledAffine_contDiff hR
    (columnEnergy_nonneg (fun i : Fin 4 => H (EuclideanSpace.single i 1))) (A r) (H r) n

#print axioms columnEnergy_affine
#print axioms energyRadiusFactor_normalizes
#print axioms columnSpherePath_contDiff
#print axioms coefficientSpherePath_energy
#print axioms coefficientSpherePath_zero
#print axioms coefficientSpherePath_hasDerivAt
#print axioms coefficientSpherePath_contDiff_apply

end CriticalEmbedding.Stress
