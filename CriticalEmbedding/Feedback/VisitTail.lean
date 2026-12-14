import CriticalEmbedding.Feedback.VisitPlateau
import CriticalEmbedding.Convergence.PhysicalGridCutoffJets
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
Outside the common inner ball the tail is paid by Schwartz seminorms
of the same rescaled packet. No derivative of a supremum is used.
-/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace CriticalEmbedding.Feedback
open Convergence

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => E n
local notation "Pos" => {r : ℝ // 0 < r}
set_option maxHeartbeats 1000000

theorem visit_profile_exterior (J N : ℕ) (d : Pos) (c : X) (f : SchwartzMap X V)
    {R : ℝ} (hr : 0 < R) :
    ForcingJet J d univ (ball c ((d:ℝ) * R))ᶜ
      (fun x => f ((d:ℝ)⁻¹ • (x-c)))
      ((∑ k ∈ Finset.range (J+1), SchwartzMap.seminorm ℝ N k f) / R^N) := by
  have smooth : ContDiff ℝ ∞ (fun x : X => f ((d:ℝ)⁻¹ • (x-c))) :=
    f.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have price : 0 ≤ ∑ k ∈ Finset.range (J+1), SchwartzMap.seminorm ℝ N k f :=
    Finset.sum_nonneg fun k _ => apply_nonneg _ _
  refine ⟨smooth.contDiffOn, smooth.contDiffOn.of_le (by simp),
    div_nonneg price (pow_nonneg hr.le _), ?_⟩
  intro k hk x outside
  let y := (d:ℝ)⁻¹ • (x-c)
  have lower : R ≤ ‖y‖ := by
    have h : (d:ℝ)*R ≤ dist x c := le_of_not_gt outside
    rw [dist_eq_norm] at h
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr d.property)]
    exact (le_inv_mul_iff₀ d.property).mpr h
  have affine (z : X) : (d:ℝ)⁻¹ • (z-c) = -((d:ℝ)⁻¹ • c) + (d:ℝ)⁻¹ • z := by
    rw [smul_sub, sub_eq_add_neg, add_comm]
  have scale :
      (d:ℝ)^k * ‖iteratedFDeriv ℝ k (fun z : X => f ((d:ℝ)⁻¹ • (z-c))) x‖ =
        ‖iteratedFDeriv ℝ k (f : X → V) y‖ := by
    simp only [y, affine]
    rw [GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
      (f : X → V) _ d.property.ne' k x, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr d.property.le) _), ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ d.property.ne', one_pow, one_mul]
  rw [scale, le_div_iff₀ (pow_pos hr N), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le lower N) (norm_nonneg _)).trans
    ((SchwartzMap.le_seminorm ℝ N k f y).trans (Finset.single_le_sum
      (f := fun i => SchwartzMap.seminorm ℝ N i f) (fun _ _ => apply_nonneg _ _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))))

/-- A cutoff selected by the room at its own centre. The observation
width is the actual profile width. The source bound uses the coarser mesh. -/
theorem visit_centered_tail (J N : ℕ) (d mesh : Pos) (small : (d:ℝ) ≤ mesh)
    (c : X) (f : SchwartzMap X V) (χ : X → ℝ) {C R : ℝ} (hr : 0 < R)
    (cut : ForcingJet J mesh univ univ χ C) (center : χ c = 1)
    (plateau : ∀ y : X, c + (d:ℝ) • y ∈ tsupport χ → ‖y‖ < R →
      χ =ᶠ[𝓝 (c + (d:ℝ) • y)] fun _ => 1) :
    ForcingJet J d univ univ (fun x => (χ x - 1) • f ((d:ℝ)⁻¹ • (x-c)))
      ((2:ℝ)^J * (C+1) * ((∑ k ∈ Finset.range (J+1), SchwartzMap.seminorm ℝ N k f) / R^N)) := by
  let Z := (ball c ((d:ℝ)*R))ᶜ
  have sub : Z ⊆ univ := subset_univ _
  have scaled : ForcingJet J d univ Z χ C := by
    simpa only [max_eq_left ((div_le_one mesh.property).mpr small), one_pow, one_mul] using
      cut.change_width (v := d) le_rfl Subset.rfl sub
  have one : ForcingJet J d univ Z (fun _ : X => (1 : ℝ)) 1 := by
    simpa only [norm_one] using (ForcingJet.const (N:=J) (ell:=d) (U:=univ) (Z:=Z) (1:ℝ))
  have bound := ForcingJet.product isOpen_univ sub
    (ForcingJet.sub isOpen_univ sub scaled one) (visit_profile_exterior J N d c f hr)
  refine ⟨bound.smooth, bound.budget.1, bound.budget.2.1, ?_⟩
  intro k hk x _
  by_cases hx : x ∈ ball c ((d:ℝ)*R)
  · have continuous : Continuous χ := continuousOn_univ.mp cut.smooth.continuousOn
    have zero : (fun z : X => (χ z - 1) • f ((d:ℝ)⁻¹ • (z-c))) =ᶠ[𝓝 x] (0 : X → V) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      simp only [visitMask_eq_center d.property hr continuous plateau hz, center,
        sub_self, zero_smul, Pi.zero_apply]
    rw [(zero.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
    exact ((ForcingJet.zero (N:=J) (ell:=d) (U:=univ) (Z:=univ) (V:=V)).budget.2.2
      k hk x (mem_univ x)).trans bound.budget.2.1
  · exact bound.budget.2.2 k hk x hx

/-- Convert the exterior seminorm price to the power that was booked
before the mesh, the sample or the number of returns was known. -/
theorem visit_tail_power {a β ρ γ : ℝ} (ha : 0 < a) (small : a ≤ 1)
    (hp : 0 < ρ) {N : ℕ} (order : γ ≤ (N:ℝ) * β) {K : ℝ} (nn : 0 ≤ K) :
    K / (ρ * a ^ (-β)) ^ N ≤ (K / ρ^N) * a^γ := by
  have factor : (a ^ (-β)) ^ N = (a^((N:ℝ)*β))⁻¹ := by
    rw [← Real.rpow_mul_natCast ha.le, neg_mul, mul_comm β, Real.rpow_neg ha.le]
  rw [mul_pow, factor, div_mul_eq_div_div, div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ha small order)
    (div_nonneg nn (pow_nonneg hp.le _))

/-- The same centre, cutoff and selected seminorms pay the full loss
for a requested exponent, including order zero. -/
theorem visit_paid_tail (J N : ℕ) (d mesh : Pos) (thin : (d:ℝ) ≤ mesh)
    (c : X) (f : SchwartzMap X V) (χ : X → ℝ)
    {C a ρ β γ : ℝ} (ha : 0 < a) (small : a ≤ 1) (hp : 0 < ρ)
    (order : γ ≤ (N:ℝ)*β) (cut : ForcingJet J mesh univ univ χ C) (center : χ c = 1)
    (plateau : ∀ y : X, c + (d:ℝ) • y ∈ tsupport χ → ‖y‖ < ρ * a^(-β) →
      χ =ᶠ[𝓝 (c + (d:ℝ) • y)] fun _ => 1) :
    ForcingJet J d univ univ (fun x => (χ x - 1) • f ((d:ℝ)⁻¹ • (x-c)))
      ((2:ℝ)^J * (C+1) * ((∑ k ∈ Finset.range (J+1), SchwartzMap.seminorm ℝ N k f)
        / ρ^N) * a^γ) := by
  have jet := visit_centered_tail J N d mesh thin c f χ
    (mul_pos hp (Real.rpow_pos_of_pos ha _)) cut center plateau
  apply jet.increase
  rw [mul_assoc ((2:ℝ)^J * (C+1))]
  exact mul_le_mul_of_nonneg_left
    (visit_tail_power ha small hp order (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
    (mul_nonneg (by positivity) (add_nonneg cut.budget.2.1 zero_le_one))

#print axioms visit_tail_power
#print axioms visit_paid_tail
#print axioms visit_profile_exterior
#print axioms visit_centered_tail

end CriticalEmbedding.Feedback
