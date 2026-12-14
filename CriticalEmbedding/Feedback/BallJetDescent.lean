import CriticalEmbedding.Installation.Bridges
import CriticalEmbedding.Convergence.Smoothing.ChartTensorSmoothing
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Descent of supported chart jets on a physical ball

The signed difference of the two angular tables is supported in the
owner's open ball of radius eight flight widths. Its restriction to the
sphere vanishes on a neighborhood. Starting at any point on that sphere
pays one derivative at a time, at a cost depending only on the order.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Metric Filter Convergence.Smoothing Installation
open scoped Topology ContDiff
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem ball_jet_step
    (w : {a : ℝ // 0 < a}) (c : X) (O : Set X)
    (op : IsOpen O) (inside : closedBall c (8 * (w:ℝ)) ⊆ O)
    (f : X → V) (smooth : ContDiffOn ℝ ∞ f O)
    (gone : ∀ x ∈ O, x ∉ ball c (8 * (w:ℝ)) → f =ᶠ[𝓝 x] 0)
    (z : X) (anchor : dist z c = 8 * (w:ℝ)) (k : ℕ) {B : ℝ} (nn : 0 ≤ B)
    (next : ∀ x ∈ O, (w:ℝ)^(k+1) * ‖iteratedFDeriv ℝ (k+1) f x‖ ≤ B) :
    ∀ x ∈ O, (w:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ ≤ 16 * B := by
  intro x hx
  have hp := w.property
  by_cases live : x ∈ ball c (8 * (w:ℝ))
  · have hz : z ∈ closedBall c (8 * (w:ℝ)) := mem_closedBall.mpr anchor.le
    have off := gone z (inside hz) (fun hit => anchor.ge.not_gt (mem_ball.mp hit))
    have distBound : ‖x-z‖ ≤ 16 * (w:ℝ) := by
      rw [← dist_eq_norm]
      exact (dist_triangle x c z).trans (by
        rw [dist_comm c z,anchor]
        linarith only [mem_ball.mp live])
    have diff : ∀ y ∈ closedBall c (8 * (w:ℝ)),
        DifferentiableAt ℝ (iteratedFDeriv ℝ k f) y := fun y hy =>
      (smooth.contDiffAt (op.mem_nhds (inside hy))).differentiableAt_iteratedFDeriv (by simp)
    have bound : ∀ y ∈ closedBall c (8 * (w:ℝ)),
        ‖fderiv ℝ (iteratedFDeriv ℝ k f) y‖ ≤ B/(w:ℝ)^(k+1) := by
      intro y hy
      rw [norm_fderiv_iteratedFDeriv,le_div_iff₀ (pow_pos hp _),mul_comm]
      exact next y (inside hy)
    have segment := (convex_closedBall c (8 * (w:ℝ))).norm_image_sub_le_of_norm_fderiv_le
      diff bound hz (ball_subset_closedBall live)
    rw [(off.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,sub_zero] at segment
    refine (mul_le_mul_of_nonneg_left (segment.trans (mul_le_mul_of_nonneg_left distBound
      (div_nonneg nn (pow_nonneg hp.le _)))) (pow_nonneg hp.le k)).trans_eq ?_
    rw [pow_succ]
    field_simp [hp.ne']
    <;> ring
  · rw [((gone x hx live).iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,
      Pi.zero_apply,norm_zero,mul_zero]
    exact mul_nonneg (by norm_num) nn

/-- Top derivative bounds on the actual support suffice. For the zero
model space every bilinear form is identically zero. -/
theorem chart_jet_of_ball_top
    (J : ℕ) (w : {a : ℝ // 0 < a}) (c : X) (O : Set X)
    (op : IsOpen O) (inside : closedBall c (8 * (w:ℝ)) ⊆ O)
    (f : X → ChartForm X) (smooth : ContDiffOn ℝ ∞ f O)
    (gone : ∀ x ∈ O, x ∉ ball c (8 * (w:ℝ)) → f =ᶠ[𝓝 x] 0)
    {B : ℝ} (nn : 0 ≤ B)
    (top : ∀ x ∈ ball c (8 * (w:ℝ)), (w:ℝ)^J * ‖iteratedFDeriv ℝ J f x‖ ≤ B) :
    WeightedJetBound J w O f (16^J * B) := by
  have cost (k : ℕ) : 0 ≤ (16:ℝ)^k * B := mul_nonneg (by positivity) nn
  refine ⟨cost J,?_⟩
  by_cases nz : ∃ v : X, v ≠ 0
  · obtain ⟨v,hv⟩ := nz
    let z := c + (8 * (w:ℝ) / ‖v‖) • v
    have anchor : dist z c = 8 * (w:ℝ) := by
      have vp := norm_pos_iff.mpr hv
      have hp := w.property
      dsimp only [z]
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg
        (div_nonneg (by positivity) vp.le),div_mul_cancel₀ _ vp.ne']
    have descent (l : ℕ) : ∀ k, k+l = J → ∀ x ∈ O,
        (w:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ ≤ 16^l * B := by
      induction l with
      | zero =>
        intro k eq x hx
        rw [Nat.add_zero] at eq
        subst k
        rw [pow_zero,one_mul]
        by_cases live : x ∈ ball c (8 * (w:ℝ))
        · exact top x live
        rw [((gone x hx live).iteratedFDeriv ℝ J).eq_of_nhds,iteratedFDeriv_fun_zero,
          Pi.zero_apply,norm_zero,mul_zero]
        exact nn
      | succ l ih =>
        intro k eq x hx
        rw [pow_succ',mul_assoc]
        exact ball_jet_step w c O op inside f smooth gone z anchor k (cost l) (ih (k+1) (by omega)) x hx
    intro k hk x hx
    exact (descent (J-k) k (by omega) x hx).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) (Nat.sub_le J k)) nn)
  · have empty : f = 0 := by
      funext x
      apply ContinuousLinearMap.ext
      intro v
      rw [show v = 0 from Classical.byContradiction (fun h => nz ⟨v,h⟩),map_zero,map_zero]
    intro k hk x hx
    rw [empty,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact cost J

#print axioms chart_jet_of_ball_top
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
