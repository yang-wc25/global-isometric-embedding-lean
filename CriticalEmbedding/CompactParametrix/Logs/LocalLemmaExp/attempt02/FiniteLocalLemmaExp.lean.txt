module

public import CriticalEmbedding.CompactParametrix.FiniteLocalLemma
public import Mathlib.Analysis.Complex.Exponential

/-! An explicit avoidance probability under the symmetric exponential local-lemma criterion. -/

public section

open MeasureTheory

namespace CriticalEmbedding.CompactParametrix

/-- The strict exponential criterion yields a lower bound on avoidance in the same law. -/
theorem finite_local_lemma_avoidance_of_exp_mul_lt_one
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset ι) (A : ι → Set Ω) (Γ : ι → Finset ι) (D : ℕ) (p : ℝ)
    (hA : ∀ i ∈ S, MeasurableSet (A i))
    (hdeg : ∀ i ∈ S, (Γ i).card ≤ D)
    (hsmall : ∀ i ∈ S, μ.real (A i) ≤ p)
    (hp : Real.exp 1 * p * ((D : ℝ) + 1) < 1)
    (hjoint : ∀ i ∈ S, ∀ T : Finset ι, T ⊆ S → i ∉ T →
      Disjoint (T : Set ι) (Γ i : Set ι) →
      μ.real (A i ∩ (⋂ j ∈ T, (A j)ᶜ)) =
        μ.real (A i) * μ.real (⋂ j ∈ T, (A j)ᶜ)) :
    Real.exp (-(S.card : ℝ) / ((D : ℝ) + 1)) ≤ μ.real (⋂ j ∈ S, (A j)ᶜ) := by
  let r : ℝ := 1 / ((D : ℝ) + 1)
  let x : ℝ := 1 - Real.exp (-r)
  have hd : 0 < (D : ℝ) + 1 := by positivity
  have hr : 0 < r := one_div_pos.mpr hd
  have hdr : ((D : ℝ) + 1) * r = 1 := mul_one_div_cancel hd.ne'
  have hx : 0 ≤ x := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.le))
  have hx1 : x < 1 := sub_lt_self 1 (Real.exp_pos _)
  have hsurv : 1 - x = Real.exp (-r) := by dsimp only [x]; ring
  have hexponent : 1 + (D : ℝ) * (-r) = r := by linarith only [hdr]
  have hpower : Real.exp 1 * (1 - x) ^ D = Real.exp r := by
    rw [hsurv, ← Real.exp_nat_mul, ← Real.exp_add, hexponent]
  have hunit : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hthreshold : p ≤ x * (1 - x) ^ D := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos 1)).mp
    have hp' : Real.exp 1 * p < r := (lt_div_iff₀ hd).mpr hp
    calc
      Real.exp 1 * p ≤ Real.exp r - 1 := by linarith only [hp', Real.add_one_le_exp r]
      _ = (Real.exp 1 * (1 - x) ^ D) * (1 - Real.exp (-r)) := by
        rw [hpower, mul_sub, mul_one, hunit]
      _ = Real.exp 1 * (x * (1 - x) ^ D) := by dsimp only [x]; ring
  have hmass := finite_local_lemma_avoidance μ S A Γ D x hx hx1 hA hdeg
    (fun i hi => (hsmall i hi).trans hthreshold) hjoint
  calc
    Real.exp (-(S.card : ℝ) / ((D : ℝ) + 1)) = Real.exp ((S.card : ℝ) * (-r)) := by
      congr 1
      simp only [r, div_eq_mul_inv, one_mul, neg_mul, mul_neg]
    _ = (1 - x) ^ S.card := by rw [hsurv, Real.exp_nat_mul]
    _ ≤ μ.real (⋂ j ∈ S, (A j)ᶜ) := hmass

end CriticalEmbedding.CompactParametrix
