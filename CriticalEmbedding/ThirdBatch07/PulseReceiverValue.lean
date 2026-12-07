import CriticalEmbedding.Installation.PulseWindowReserve

open CriticalEmbedding.Installation

namespace CriticalEmbedding.ThirdBatch07.PulseReceiverValue

theorem exists_pulse_receiver_value_bound (m : ℕ) :
    ∃ B > (0 : ℝ), ∀ (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F],
      ∀ (p : F) (weight : Fin m → ℝ) (weak : Fin m → F),
        inner ℝ p p = 1 →
        (∀ i, |weight i| ≤ 1) →
        (∀ i, weight i ≠ 0 → inner ℝ p (weak i) = 0 ∧ inner ℝ (weak i) (weak i) = 1) →
        ∀ (θ h lam ε X χ part : ℝ), 0 < ε → 0 ≤ X → |χ| ≤ X →
          let K := PulseWindowAcceleration.acceleration p weight weak θ
          let q0 := -2 * h * χ * ‖K‖ * lam / ε^2
          (q0 ≠ 0 → 0 ≤ part ∧ part ≤ 1) →
          |part * q0| ≤ 2 * |h| * X * B * |lam| / ε^2
  := by
  obtain ⟨c, hc, B, hB, η, hη, reserve⟩ := PulseWindowReserve.exists_uniform_reserves m
  refine ⟨B, hB, ?_⟩
  intro F _ _ p weight weak hp hw hv θ h lam ε X χ part hε hX hχ K q0 hpart
  by_cases hzero : q0 = 0
  · rw [hzero, mul_zero, abs_zero]
    positivity
  obtain ⟨hpart0, hpart1⟩ := hpart hzero
  have hK : ‖K‖ ≤ B := (reserve F p weight weak hp hw hv θ).2.1
  have hχ' := mul_le_mul_of_nonneg_left hχ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg h))
  have hprice := mul_le_mul hχ' hK (norm_nonneg K)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg h)) hX)
  calc
    |part * q0| = |part| * |q0| := abs_mul _ _
    _ ≤ |q0| := mul_le_of_le_one_left (abs_nonneg _) (by simpa only [abs_of_nonneg hpart0] using hpart1)
    _ = 2 * |h| * |χ| * ‖K‖ * |lam| / ε^2 := by
      simp only [q0, abs_div, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        abs_of_nonneg (norm_nonneg K), abs_of_nonneg (sq_nonneg ε)]
    _ ≤ 2 * |h| * X * B * |lam| / ε^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprice (abs_nonneg lam)) (sq_nonneg ε)

end CriticalEmbedding.ThirdBatch07.PulseReceiverValue
