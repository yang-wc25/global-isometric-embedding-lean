import CriticalEmbedding.Feedback.HistoryCenterSpan
import CriticalEmbedding.Feedback.HistoryMixedCoefficients

/-! # Uniform enlargement from an active body to its open palette

At the finest spacing the receiving mesh is still at most the
layer width divided by the angular radius. The count budget leaves
two positive powers of eta for the atlas comparison constant.
-/

noncomputable section
open Set Function
open scoped BigOperators Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation
variable {n stage : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_palette_radius (par : PhysicalFeedbackParameters n stage)
    {δ A : ℝ} (dp : 0 < δ) (big : 1 ≤ A) :
    ∃ limit : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (limit:ℝ) →
    let e := blockExponent stage
    let u := 33*h^(e/2-e/640)/128
    ∀ b : Pos, (b:ℝ) = Real.sqrt (h^e) →
    2*materialGridRadius n b ≤ δ ∧
    ∀ {levels : ℕ}, 0 < levels → ∀ t : Fin levels,
      let d := bandWidth par levels h (t.val+1)
      let size := A*(2*materialGridRadius n b)+d*(2/h^par.β)
      size ≤ 4*u ∧ size ≤ d*h^par.β*(2*h^(-(2:ℝ)*(par.β+par.η))) := by
  let S := historyCenterSpan n A
  obtain ⟨one,first,placement⟩ := history_center_span par dp big
  have sn : 0 ≤ S := zero_le_one.trans one
  have nn : 0 ≤ A := zero_le_one.trans big
  obtain ⟨second,_,price⟩ := fixedSourceThreshold_spec sn
    (show 0 < 2*par.η from mul_pos (by norm_num) par.eta_pos) (show (0:ℝ) < 2 by norm_num)
  refine ⟨⟨_,lt_min first.property second⟩,?_⟩
  intro h hp unit small e u b mesh
  obtain ⟨_,_,_,_,short,_,inside⟩ := placement h hp unit (small.trans (min_le_left _ _))
  obtain ⟨diameter,span⟩ := inside b mesh
  have paid : h^(2*par.η)*S ≤ 2 := by
    simpa only [pow_one,mul_one,one_mul] using
      price h 1 hp (small.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl S sn le_rfl
  refine ⟨diameter,?_⟩
  intro levels positive t d size
  have width := band_range par positive hp unit (t.val+1) t.isLt
  have dn : 0 < d := width.1
  refine ⟨(span ⟨d,dn⟩ (width.2.2.1.trans_eq mesh.symm)).trans short,?_⟩
  have wave := history_wave_ratio par positive hp unit (Nat.zero_le (t.val+1)) t.isLt
  have square : h^(2*par.β)*(bandWidth par levels h 0)^2 ≤ d^2 := (le_div_iff₀ wave.1).mp wave.2.2.1
  rw [(band_endpoints par positive).1,←mesh,two_mul,Real.rpow_add hp] at square
  have p := Real.rpow_pos_of_pos hp par.β
  have lower : (b:ℝ) ≤ d/h^par.β := by
    apply (le_div_iff₀ p).mpr
    by_contra! larger
    have increase := mul_lt_mul_of_pos_left larger (add_pos dn (mul_pos b.property p))
    nlinarith only [square,increase]
  have charge : S ≤ 2*h^(-(2*par.η)) := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr ((mul_comm _ _).trans_le paid)
  calc
    size ≤ S*(d/h^par.β) := by
      unfold size S historyCenterSpan materialGridRadius
      have change := mul_le_mul_of_nonneg_left lower
        (mul_nonneg nn (show 0 ≤ 2*(Real.sqrt (n:ℝ)+1) by positivity))
      simp only [div_eq_mul_inv] at change ⊢
      linarith only [change]
    _ ≤ 2*h^(-(2*par.η))*(d/h^par.β) :=
      mul_le_mul_of_nonneg_right charge (div_nonneg dn.le p.le)
    _ = d*h^par.β*(2*h^(-(2:ℝ)*(par.β+par.η))) := by
      rw [show -(2:ℝ)*(par.β+par.η) = -(2*par.η) + -(par.β+par.β) by ring,
        Real.rpow_add hp]
      simp only [Real.rpow_neg hp.le,Real.rpow_add hp]
      field_simp [p.ne'] <;> ring

#print axioms history_palette_radius

end CriticalEmbedding.Feedback.PhysicalBand
