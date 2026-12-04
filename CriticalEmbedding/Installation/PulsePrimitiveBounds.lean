import CriticalEmbedding.Installation.PulseCompanion

/-! # Direct uniform prices for the literal pulse integrals

These estimates start from the original acceleration on every angular
reading. The period and acceleration budget determine the constants
before the phase, material point, amplitude and defect scale. They hold
also for a signed or zero period; derivative identities still require a
nonzero period. No bound on the value of the material phase is used.
-/

noncomputable section
open MeasureTheory Set
open scoped Topology
open CriticalEmbedding.Installation.PulsePrimitive
open CriticalEmbedding.Installation.PulseCompanion

namespace CriticalEmbedding.Installation.PulsePrimitiveBounds

section Normed
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem periodMean_norm_le (T B : ℝ) (K : ℝ → V) (hK : ∀ t, ‖K t‖ ≤ B) :
    ‖periodMean T K‖ ≤ B := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (f := fun t => K (T*t)) (C := B)
    (fun t _ => hK (T*t))
  simpa only [periodMean,sub_zero,abs_one,mul_one] using h

theorem unitPrimitive_norm_le (B : ℝ) (hB : 0 ≤ B) (K : ℝ → V)
    (hK : ∀ t, ‖K t‖ ≤ B) (θ : ℝ) : ‖unitPrimitive K θ‖ ≤ B := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (f := fun t => t • K (t+θ)) (C := B) (by
      intro t ht
      simp only [uIoc_of_le zero_le_one,mem_Ioc] at ht
      rw [norm_smul,Real.norm_of_nonneg ht.1.le]
      exact ((mul_le_mul_of_nonneg_left (hK (t+θ)) ht.1.le).trans
        (mul_le_mul_of_nonneg_right ht.2 hB)).trans_eq (one_mul B))
  simpa only [unitPrimitive,sub_zero,abs_one,mul_one] using h

theorem periodicPrimitive_norm_le (T B : ℝ) (hB : 0 ≤ B) (K : ℝ → V)
    (hK : ∀ t, ‖K t‖ ≤ B) (θ : ℝ) : ‖periodicPrimitive T K θ‖ ≤ |T| * B := by
  unfold periodicPrimitive
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (unitPrimitive_norm_le B hB (fun t => K (T*t)) (fun t => hK (T*t)) (θ/T)) (abs_nonneg T)

theorem twicePrimitive_norm_le (T B : ℝ) (hB : 0 ≤ B) (K : ℝ → V)
    (hK : ∀ t, ‖K t‖ ≤ B) (θ : ℝ) : ‖twicePrimitive T K θ‖ ≤ |T|^2*B := by
  unfold twicePrimitive
  calc
    _ ≤ |T| * (|T| * B) := periodicPrimitive_norm_le T (|T| * B)
      (mul_nonneg (abs_nonneg T) hB) _ (periodicPrimitive_norm_le T B hB K hK) θ
    _ = _ := by ring

end Normed

section Inner
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem speedSquare_le (T B : ℝ) (hB : 0 ≤ B) (K : ℝ → V)
    (hK : ∀ t, ‖K t‖ ≤ B) (θ : ℝ) :
    speedSquare T K θ ≤ |T|^2*B^2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (periodicPrimitive_norm_le T B hB K hK θ) 2).trans_eq
    (mul_pow _ _ 2)

theorem energy_le (T B : ℝ) (hB : 0 ≤ B) (K : ℝ → V)
    (hK : ∀ t, ‖K t‖ ≤ B) : energy T K ≤ |T|^2*B^2 := by
  have h := periodMean_norm_le T (|T|^2*B^2) (speedSquare T K) (fun t => by
    have hzero : 0 ≤ speedSquare T K t := sq_nonneg _
    rw [Real.norm_of_nonneg hzero]
    exact speedSquare_le T B hB K hK t)
  exact (le_abs_self _).trans h

theorem centeredSpeed_norm_le (T B : ℝ) (hB : 0 ≤ B) (K : ℝ → V)
    (hK : ∀ t, ‖K t‖ ≤ B) (θ : ℝ) :
    ‖centered T (speedSquare T K) θ‖ ≤ 2*(|T|^2*B^2) := by
  have hs := speedSquare_le T B hB K hK θ
  have he := energy_le T B hB K hK
  change ‖speedSquare T K θ-energy T K‖ ≤ _
  apply (norm_sub_le _ _).trans
  have hzero : 0 ≤ speedSquare T K θ := sq_nonneg _
  rw [Real.norm_of_nonneg hzero,Real.norm_of_nonneg (energy_nonneg T K)]
  linarith

theorem tangentProfile_norm_le (T B : ℝ) (hB : 0 ≤ B) (K : ℝ → V)
    (hK : ∀ t, ‖K t‖ ≤ B) (a θ : ℝ) :
    ‖tangentProfile T K a θ‖ ≤ a^2*|T|^3*B^2 := by
  have hh := periodicPrimitive_norm_le T (2*(|T|^2*B^2)) (by positivity)
    (centered T (speedSquare T K)) (centeredSpeed_norm_le T B hB K hK) θ
  unfold tangentProfile
  rw [norm_mul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (sq_nonneg a),abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left hh (div_nonneg (sq_nonneg a) (by norm_num))).trans_eq
  ring

end Inner

#print axioms periodMean_norm_le
#print axioms unitPrimitive_norm_le
#print axioms periodicPrimitive_norm_le
#print axioms twicePrimitive_norm_le
#print axioms speedSquare_le
#print axioms energy_le
#print axioms centeredSpeed_norm_le
#print axioms tangentProfile_norm_le

end CriticalEmbedding.Installation.PulsePrimitiveBounds
