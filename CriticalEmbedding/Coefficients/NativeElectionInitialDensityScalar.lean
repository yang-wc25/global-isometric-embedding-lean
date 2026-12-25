import CriticalEmbedding.Coefficients.NativePurchasedTerminalWidthsCore
import CriticalEmbedding.Installation.FiniteStageMetricBudget

/-! The scalar stage-zero purchase is independent of the elected graph.
The order, wavelength and flight margin are the original paid ones. -/

noncomputable section
open scoped Classical BigOperators
open Set
open CriticalEmbedding.Installation.FiniteStageMetricBudget

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-- The terminal fraction of a held amplitude is positive and fits both
the unit room and its maximum physical amplitude. -/
theorem initial_density_ratio_cap {m : ℕ} {τ amplitude maxA amplitudeCap maxμ : ℝ}
    {t : Fin m → ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (ht : ∀ i, t i ∈ Ioc (0 : ℝ) 1)
    (ha : amplitude ∈ Ioo (0 : ℝ) maxA)
    (amax : maxA ≤ min amplitudeCap (min 1 maxμ)) :
    0 < amplitude * totalRatio τ t ∧ amplitude * totalRatio τ t ≤ 1 ∧
      amplitude * totalRatio τ t ≤ maxμ := by
  have ratioPos : 0 < totalRatio τ t :=
    mul_pos hτ.1 (Finset.prod_pos (fun i _ => (ht i).1))
  have ratioOne : totalRatio τ t ≤ 1 :=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _ => (ht j).1.le) (fun j _ => (ht j).2))).trans hτ.2
  have ampCap : amplitude ≤ min 1 maxμ :=
    ha.2.le.trans (amax.trans (min_le_right _ _))
  have μle := mul_le_of_le_one_right ha.1.le ratioOne
  exact ⟨mul_pos ha.1 ratioPos, μle.trans (ampCap.trans (min_le_left _ _)),
    μle.trans (ampCap.trans (min_le_right _ _))⟩

/-- A single physical Taylor entry is purchased before the amplitude, and
then works at every wavelength exponent at least the coarse one. The
requested cap is imposed at the purchase, not by changing a later history. -/
theorem initial_fixed_flight_taylor_envelope {e : ℝ}
    (ep : 0 < e) (es : e ≤ 1/4) (depth : ℕ)
    (returns : 4 < ((depth : ℝ)+1)*(32*e/10000))
    (K tolerance upperBound : ℝ) (cost : 0 ≤ K) (nonzero : 0 < tolerance)
    (upperPos : 0 < upperBound) :
    ∃ entry > (0 : ℝ), entry ≤ 1 ∧ entry ≤ upperBound ∧
      ∀ h : ℝ, 0 < h → h ≤ entry → ∀ x : ℝ, e ≤ x →
        let w := (1+32 : ℝ) * h^(e/2-e/640)/128
        K * (Real.sqrt (h^x)/w)^(depth-520+1) ≤ tolerance*h^(9/8 : ℝ) := by
  obtain ⟨rawEntry, rawPos, rawOne, remainder⟩ :=
    exists_fixed_flight_taylor_entry ep es depth returns K (128/33) tolerance cost
      (by norm_num) nonzero
  let entry := min rawEntry upperBound
  have entryOne : entry ≤ 1 := (min_le_left _ _).trans rawOne
  refine ⟨entry, lt_min rawPos upperPos, entryOne, min_le_right _ _, ?_⟩
  intro h hh used x lower w
  have positiveWidth : 0 < w := by dsimp only [w]; positivity
  have hz : Real.sqrt (h^x) = h^(x/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
    congr 1
    ring
  have ratio := (fixed_flight_scale_ratios (β := 0) hh (used.trans entryOne) lower).1
  rw [show (e-2*(e/640))/2 = e/2-e/640 by ring] at ratio
  apply remainder h hh (used.trans (min_le_left _ _)) (Real.sqrt (h^x)/w)
    (div_nonneg (Real.sqrt_nonneg _) positiveWidth.le)
  rw [hz]
  calc
    h^(x/2)/w = (128/33 : ℝ)*(h^(x/2)/h^(e/2-e/640)) := by
      dsimp only [w]
      field_simp [(Real.rpow_pos_of_pos hh (e/2-e/640)).ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ratio (by norm_num)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
