import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

/-!
Independent arithmetic for the two families of physical bands.
The input exponent offsets can come from different schedules and different
numbers of levels. The lemmas do not select any nodes or assert a geometric
or probabilistic bound. Intended for Lean 4.35.0 with the project's mathlib.
-/
namespace CriticalEmbedding.TwoSchedule
open scoped BigOperators

/-- Covers a whole refinement schedule, including its two endpoints. -/
theorem level_offset {β B : ℝ} (positive : 0 ≤ β) (cap : β ≤ B)
    {levels i : ℕ} (depth : 0 < levels) (within : i ≤ levels) :
    0 ≤ 2 * (β / (levels : ℝ)) * (i : ℝ) ∧
      2 * (β / (levels : ℝ)) * (i : ℝ) ≤ 2 * B := by
  have hn : 0 < (levels : ℝ) := by exact_mod_cast depth
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 2 * (β / (levels : ℝ)) * (levels : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast within) (by positivity)
    _ = 2 * β := by rw [mul_assoc, div_mul_cancel₀ _ hn.ne']
    _ ≤ _ := by linarith

/-- Both schedules share the same reference. No equality between their
depths or between the two values of beta is required. -/
theorem band_coefficients {Key : Type*} [DecidableEq Key]
    {h e B : ℝ} (hp : 0 < h) (hs : h ≤ 1)
    (word : Key →₀ ℤ) (mass : (∑ a ∈ word.support, |(word a : ℝ)|) ≤ 4)
    (offset wave : Key → ℝ)
    (band : ∀ a ∈ word.support, 0 ≤ offset a ∧ offset a ≤ 2 * B)
    (same : ∀ a ∈ word.support, wave a = (Real.sqrt (h ^ (e + offset a))) ^ 2) :
    let ref := h ^ (e + 2 * B)
    let coeff := fun a => (word a : ℝ) * (ref / wave a)
    (∀ a ∈ word.support, 0 < ref ∧ ref ≤ wave a ∧
        h ^ (2 * B) ≤ |coeff a| ∧ |coeff a| ≤ 4) ∧
    (∑ a ∈ word.support, |coeff a|) ≤ 4 := by
  intro ref coeff
  have each (a) (ha : a ∈ word.support) :
      0 < ref ∧ ref ≤ wave a ∧ h ^ (2 * B) ≤ |coeff a| ∧ |coeff a| ≤ |(word a : ℝ)| := by
    have lower : 1 ≤ |(word a : ℝ)| := by
      have nz := Finsupp.mem_support_iff.mp ha
      rcases lt_or_gt_of_ne nz with neg|pos
      · rw [abs_of_neg (by exact_mod_cast neg)]
        exact_mod_cast (show 1 ≤ -(word a) by omega)
      · rw [abs_of_pos (by exact_mod_cast pos)]
        exact_mod_cast (show 1 ≤ word a by omega)
    have w : wave a = h ^ (e + offset a) := by
      rw [same a ha, Real.sq_sqrt (Real.rpow_nonneg hp.le _)]
    have wp : 0 < wave a := w.symm ▸ Real.rpow_pos_of_pos hp _
    have rp : 0 < ref := Real.rpow_pos_of_pos hp _
    have rwav : ref ≤ wave a := by
      rw [w]
      exact Real.rpow_le_rpow_of_exponent_ge hp hs (add_le_add_right (band a ha).2 e)
    have floor : h ^ (2 * B) ≤ ref / wave a := by
      rw [w, show ref = h ^ (e + 2 * B) from rfl, ← Real.rpow_sub hp]
      exact Real.rpow_le_rpow_of_exponent_ge hp hs (by linarith [(band a ha).1])
    refine ⟨rp, rwav, ?_⟩
    unfold coeff
    rw [abs_mul, abs_of_nonneg (div_pos rp wp).le]
    exact ⟨floor.trans (le_mul_of_one_le_left (div_pos rp wp).le lower),
      mul_le_of_le_one_right (abs_nonneg _) ((div_le_one wp).mpr rwav)⟩
  refine ⟨?_, (Finset.sum_le_sum fun a ha => (each a ha).2.2.2).trans mass⟩
  intro a ha
  obtain ⟨rp, wh, low, high⟩ := each a ha
  have bound : |(word a : ℝ)| ≤ ∑ b ∈ word.support, |(word b : ℝ)| :=
    Finset.single_le_sum (fun b _ => abs_nonneg (word b : ℝ)) ha
  exact ⟨rp, wh, low, high.trans (bound.trans mass)⟩

/-- Exact exponent which must be paid by the determinant estimate. -/
theorem det_exponent {h : ℝ} (hp : 0 < h) (n : ℕ) (B η gain : ℝ) :
    gain * (h ^ (2 * B)) ^ n * h ^ η = gain * h ^ (η + 2 * (n : ℝ) * B) := by
  rw [← Real.rpow_mul_natCast hp.le, mul_assoc, ← Real.rpow_add hp]
  ring_nf

/-- Zones may include neighbors on both sides, even for an anchor belonging
to only one side. Use each counting lemma at the same chart origin. -/
theorem sum_zone_card {L R : Type*} {l : Finset L} {r : Finset R} {m k : ℕ}
    (hl : l.card ≤ m) (hr : r.card ≤ k) :
    (l.disjSum r).card ≤ m + k := by
  rw [Finset.card_disjSum]
  exact Nat.add_le_add hl hr

#print axioms level_offset
#print axioms band_coefficients
#print axioms det_exponent
#print axioms sum_zone_card
end CriticalEmbedding.TwoSchedule
