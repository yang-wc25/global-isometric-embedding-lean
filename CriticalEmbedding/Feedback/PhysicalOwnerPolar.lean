import CriticalEmbedding.Installation.PolarGap
import CriticalEmbedding.Feedback.BandSchedule

/-! The original owner chart fixes one centre and one whole active ball.
Use the actual normal polar map to transport every vector at once.
Both its displacement and every pair of transported inner products are
controlled before selecting a frame or a list of columns. -/
noncomputable section
open Set Function Metric Filter GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped Classical Topology ContDiff
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Convergence CriticalEmbedding.Installation
open CriticalEmbedding.Installation.PolarGap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_polar_entry (stage : ℕ) (L α : ℝ) (floor : 0 < α) :
    let cost := 64*max L 1/α
    0 < cost ∧ ∃ entry : Pos, ∀ h : ℝ, 0 < h → h ≤ (entry:ℝ) →
      cost*h^(blockExponent stage/640) ≤ 1/2 := by
  intro cost
  have cp : 0 < cost :=
    div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_right ..))) floor
  let b := blockExponent stage/640
  have bp : 0 < b := div_pos (blockExponent_pos _) (by norm_num)
  have small : Tendsto (fun h : ℝ => h^b) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt,Real.zero_rpow bp.ne'] using
      (Real.continuous_rpow_const bp.le).continuousAt.continuousWithinAt
        (x:=(0:ℝ)) (s:=Ioi 0)
  have target : 0 < 1/2/cost := div_pos (by norm_num) cp
  obtain ⟨c,hc,hit⟩ := Metric.mem_nhdsWithin_iff.mp (small.eventually (ge_mem_nhds target))
  refine ⟨cp,⟨c/2,half_pos hc⟩,?_⟩
  intro h hp room
  have close : h ∈ ball (0:ℝ) c ∩ Ioi 0 := by
    refine ⟨?_,hp⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact room.trans_lt (half_lt_self hc)
  have fit : h^b ≤ 1/2/cost := hit close
  rw [mul_comm]
  exact (le_div_iff₀ cp).mp fit

#print axioms owner_polar_entry

theorem owner_polar_transport (stage : ℕ) (L α : ℝ) (floor : 0 < α)
    (h : ℝ) (hp : 0 < h) (room : h ≤ ((owner_polar_entry stage L α floor).2.choose:ℝ))
    (G : X → Y) (y : X) (u : Pos) :
    let O := ball y (32*(u:ℝ))
    let gain := h^(blockExponent stage/640)
    let cost := 64*max L 1/α
    let normal := fun z => firstJetNormal (fderiv ℝ G z)
    let proj := fun z => (normal z).starProjection
    (∀ z ∈ O, ∀ v : X, α^2*‖v‖^2 ≤ ‖fderiv ℝ G z v‖^2) →
    (∀ z ∈ O, ‖fderiv ℝ G z-fderiv ℝ G y‖ ≤ 32*(gain*max L 1)) →
    ∀ z ∈ O,
      ‖proj z - proj y‖ ≤ cost*gain ∧ cost*gain ≤ 1/2 ∧
      ∃ e : normal y ≃ₗᵢ[ℝ] normal z,
        (∀ v, (e v : Y) = actualAmbientPolar (proj z) (proj y) (v : Y)) ∧
        (∀ v, ‖(e v : Y) - (v : Y)‖ ≤ (7/3:ℝ)*(cost*gain)*‖v‖) ∧
        ∀ v w, inner ℝ (e v : Y) (e w : Y) = inner ℝ (v : Y) (w : Y) := by
  intro O gain cost normal proj gram motion z hz
  have here : y ∈ O := mem_ball_self (mul_pos (by norm_num) u.property)
  have lower (x : X) (hx : x ∈ O) (v : X) : α*‖v‖ ≤ ‖fderiv ℝ G x v‖ := by
    apply (sq_le_sq₀ (mul_nonneg floor.le (norm_nonneg v)) (norm_nonneg _)).mp
    rw [mul_pow]
    exact gram x hx v
  have gap : ‖proj z - proj y‖ ≤ cost*gain := by
    refine (frame_normal_projection_gap (fderiv ℝ G y) (fderiv ℝ G z) α α floor floor
      (lower y here) (lower z hz)).trans ?_
    rw [norm_sub_rev]
    refine (mul_le_mul_of_nonneg_right (motion z hz)
      (add_nonneg (one_div_nonneg.mpr floor.le) (one_div_nonneg.mpr floor.le))).trans_eq ?_
    unfold cost
    ring
  have close : cost*gain ≤ 1/2 := (owner_polar_entry stage L α floor).2.choose_spec h hp room
  have nearHalf : ‖(normal z).starProjection - (normal y).starProjection‖ ≤ 1/2 := gap.trans close
  have lt : ‖(normal z).starProjection - (normal y).starProjection‖ < 1 :=
    nearHalf.trans_lt (by norm_num)
  let e := actualNormalPolarEquiv (normal z) (normal y) lt
  refine ⟨gap,close,e,fun _ => rfl,?_,fun v w => e.inner_map_map v w⟩
  intro v
  have estimate : ‖actualPolarOperator (proj z) (proj y) - proj y‖ ≤ (7/3:ℝ)*(cost*gain) :=
    (forward_polar_gap (normal y) (normal z) nearHalf).trans
      (mul_le_mul_of_nonneg_left gap (by norm_num))
  have action : (actualPolarOperator (proj z) (proj y) - proj y) (v : Y) =
      (e v : Y) - (v : Y) := by
    unfold proj
    rw [← actualNormalPolarEquiv_operator (normal z) (normal y) lt]
    simp [e, ContinuousLinearMap.comp_apply]
  have bound := (actualPolarOperator (proj z) (proj y) - proj y).le_opNorm (v : Y)
  rw [action] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right estimate (norm_nonneg (v : Y)))

#print axioms owner_polar_transport
end CriticalEmbedding.Feedback.PhysicalBand
