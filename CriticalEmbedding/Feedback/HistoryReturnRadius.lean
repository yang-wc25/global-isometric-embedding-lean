import CriticalEmbedding.Feedback.HistoryPaletteRadius

/-! # Space for the two previous returns

At every actual layer, including the first, the width contains at
least one factor h^(β/levels). Use that factor to pay three receiving
diameters before testing visibility. Count still uses the unmodified
lattice spacing and its original exponent.
-/

noncomputable section
open Set Function
open scoped BigOperators Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation
variable {n stage levels : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_return_radius (par : PhysicalFeedbackParameters n stage)
    {δ A : ℝ} (dp : 0 < δ) (big : 1 ≤ A) (positive : 0 < levels) :
    ∃ limit : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (limit:ℝ) →
    let e := blockExponent stage
    let u := 33*h^(e/2-e/640)/128
    ∀ b : Pos, (b:ℝ) = Real.sqrt (h^e) →
    2*materialGridRadius n b ≤ δ ∧
    ∀ t : Fin levels,
      let d := bandWidth par levels h (t.val+1)
      let size := (3*A)*(2*materialGridRadius n b)+d*(2/h^par.β)
      size ≤ 4*u ∧ size ≤ d*h^par.β*(2*h^(-(2:ℝ)*(par.β+par.η))) ∧
      size ≤ (b:ℝ)*(2/h^par.β) := by
  obtain ⟨first,paid⟩ := history_palette_radius par dp
    (show 1 ≤ 3*A by linarith only [big])
  let span := 3*A*(2*(Real.sqrt (n:ℝ)+1))
  have nn : 0 ≤ A := zero_le_one.trans big
  have funded : 0 ≤ span := by unfold span; positivity
  have nonneg : 0 ≤ span+2 := by positivity
  obtain ⟨second,_,price⟩ := fixedSourceThreshold_spec nonneg
    (step_range par positive).1 (show (0:ℝ) < 2 by norm_num)
  refine ⟨⟨_,lt_min first.property second⟩,?_⟩
  intro h hp unit small e u b mesh
  obtain ⟨diameter,range⟩ := paid h hp unit (small.trans (min_le_left _ _)) b mesh
  have fits : h^stepExponent par levels*(span+2) ≤ 2 := by
    simpa only [pow_one,mul_one,one_mul] using
      price h 1 hp (small.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl
        (span+2) nonneg le_rfl
  refine ⟨diameter,?_⟩
  intro t d size
  obtain ⟨left,rate⟩ := range positive t
  refine ⟨left,rate,?_⟩
  have width := band_range par positive hp unit t.val (Nat.le_of_lt t.isLt)
  have narrow : d ≤ (b:ℝ)*h^stepExponent par levels := by
    rw [mesh]
    exact (band_step par positive hp unit t.val).2.2.2.2.2.trans_le
      (mul_le_mul_of_nonneg_right width.2.2.1 (Real.rpow_nonneg hp.le _))
  have reserve := mul_le_mul_of_nonneg_left fits b.property.le
  have bp := Real.rpow_pos_of_pos hp par.β
  have spanFee := mul_le_mul_of_nonneg_left width.2.2.2 (mul_nonneg b.property.le funded)
  rw [← mul_div_assoc (b:ℝ)]
  apply (le_div_iff₀ bp).mpr
  unfold size
  rw [add_mul,mul_assoc d,div_mul_cancel₀ _ bp.ne']
  have diameterEq : 3*A*(2*materialGridRadius n b) = (b:ℝ)*span := by
    unfold span materialGridRadius
    ring
  rw [diameterEq]
  linarith only [reserve,narrow,spanFee]

#print axioms history_return_radius

end CriticalEmbedding.Feedback.PhysicalBand
