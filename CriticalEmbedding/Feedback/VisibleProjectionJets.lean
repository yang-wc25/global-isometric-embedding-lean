import CriticalEmbedding.Feedback.JetInterpolation
import CriticalEmbedding.Installation.NativeResidualNorm

/-!
# From finitely many diagonal tests to the whole projection jet

Choose the directions once in the ambient chart. At a live point the
diagonal tests control the full symmetric operator by real polarization.
The true order-zero value and the prepaid higher derivatives then give
the intermediate jets at the original width. A smooth field supported on
the body vanishes on its boundary. This includes degenerate bodies.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Filter Metric Convergence Convergence.Smoothing Installation
open scoped ContDiff Topology
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- A quarter-net works for all widths, amplitudes, and orders. -/
def ProjectionDirections (test : Finset (CriticalEmbedding.E n)) : Prop :=
  (∀ w ∈ test, ‖w‖ = 1) ∧
  ∀ v : CriticalEmbedding.E n, ‖v‖ = 1 → ∃ w ∈ test, ‖v-w‖ ≤ (1:ℝ)/4

theorem exists_projection_directions (n : ℕ) :
    ∃ test : Finset (CriticalEmbedding.E n), ProjectionDirections test := by
  classical
  obtain ⟨net,sub,finite,cover⟩ := (isCompact_sphere (0 : CriticalEmbedding.E n) 1).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/4)
  refine ⟨finite.toFinset,?_,?_⟩
  · intro w hw
    have hit := mem_sphere.mp (sub (finite.mem_toFinset.mp hw))
    rwa [dist_zero_right] at hit
  intro v hv
  have inside : v ∈ sphere (0 : CriticalEmbedding.E n) 1 := by
    rw [mem_sphere,dist_zero_right,hv]
  obtain ⟨w,hw⟩ := mem_iUnion.mp (cover inside)
  obtain ⟨live,close⟩ := mem_iUnion.mp hw
  refine ⟨w,finite.mem_toFinset.mpr live,?_⟩
  rw [← dist_eq_norm]
  exact (mem_ball.mp close).le

private theorem diagonal_all_lengths
    (A : ChartForm (CriticalEmbedding.E n)) {b : ℝ}
    (unit : ∀ v, ‖v‖ = 1 → |A v v| ≤ b) (u : CriticalEmbedding.E n) :
    |A u u| ≤ b * ‖u‖^2 := by
  by_cases zero : u = 0
  · simp only [zero,map_zero,abs_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),
      mul_zero,le_refl]
  have pos := norm_pos_iff.mpr zero
  let v := ‖u‖⁻¹ • u
  have length : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,inv_mul_cancel₀ pos.ne']
  have scale : ‖u‖ • v = u := by
    dsimp only [v]
    rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  calc
    _ = |A (‖u‖ • v) (‖u‖ • v)| := by rw [scale]
    _ = |A v v| * ‖u‖^2 := by
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos pos]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (unit v length) (sq_nonneg _)

private theorem diagonal_from_net {test : Finset (CriticalEmbedding.E n)}
    (net : ProjectionDirections test) (A : ChartForm (CriticalEmbedding.E n))
    {b : ℝ} (samples : ∀ w ∈ test, |A w w| ≤ b/2)
    (v : CriticalEmbedding.E n) (hv : ‖v‖ = 1) :
    |A v v| ≤ b/2 + ‖A‖/2 := by
  obtain ⟨w,hw,close⟩ := net.2 v hv
  have one := net.1 w hw
  have first := A.le_opNorm₂ (v-w) v
  have second := A.le_opNorm₂ w (v-w)
  rw [hv,mul_one,Real.norm_eq_abs] at first
  rw [one,mul_one,Real.norm_eq_abs] at second
  have small := mul_le_mul_of_nonneg_left close (norm_nonneg A)
  have expand : A v v = A w w + (A (v-w) v + A w (v-w)) := by
    rw [map_sub,ContinuousLinearMap.sub_apply,map_sub]
    ring
  calc
    _ ≤ |A w w| + (|A (v-w) v| + |A w (v-w)|) := by
      rw [expand]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ _ := by linarith only [samples w hw,first,second,small]

theorem ProjectionDirections.norm_bound {test : Finset (CriticalEmbedding.E n)}
    (net : ProjectionDirections test) (A : ChartForm (CriticalEmbedding.E n))
    (symm : ∀ u v, A u v = A v u) {b : ℝ} (nn : 0 ≤ b)
    (samples : ∀ w ∈ test, |A w w| ≤ b/2) : ‖A‖ ≤ b := by
  have paid := norm_symmetric_bilinear_le_of_diagonal A symm
    (add_nonneg (div_nonneg nn (by norm_num : (0:ℝ) ≤ 2))
      (div_nonneg (norm_nonneg A) (by norm_num : (0:ℝ) ≤ 2)))
    (diagonal_all_lengths A (diagonal_from_net net A samples))
  linarith only [paid]

/-- The value level uses the excess order J-m, including the zero-price case. -/
def visibleProjectionLevel (m J : ℕ) (P ε : ℝ) : ℝ :=
  let ratio := (max 1 (P*(32^J)^m/ε))^(((J-m:ℕ):ℝ)⁻¹)
  ε/(ratio*32^J)^m

private theorem visible_projection_global
    {test : Finset (CriticalEmbedding.E n)} (net : ProjectionDirections test)
    (A : CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n))
    {body : Set (CriticalEmbedding.E n)} (smooth : ContDiff ℝ ∞ A)
    (off : ∀ x ∉ body, A =ᶠ[𝓝 x] 0)
    (symm : ∀ x u v, A x u v = A x v u) {b : ℝ} (nn : 0 ≤ b)
    (samples : ∀ x ∈ interior body, ∀ w ∈ test, |A x w w| ≤ b/2) :
    ∀ x, ‖A x‖ ≤ b := by
  intro x
  by_cases dead : A x = 0
  · apply net.norm_bound (A x) (symm x) nn
    intro w _
    rw [dead]
    change |(0:ℝ)| ≤ b/2
    rw [abs_zero]
    exact div_nonneg nn (by norm_num)
  have inside : x ∈ interior body := by
    apply mem_interior_iff_mem_nhds.mpr
    have live := smooth.continuous.continuousAt.eventually_ne dead
    filter_upwards [live] with y hy
    by_contra outside
    exact hy ((off y outside).eq_of_nhds)
  exact net.norm_bound (A x) (symm x) nn (samples x inside)

theorem ProjectionDirections.visible_jet
    {test : Finset (CriticalEmbedding.E n)} (net : ProjectionDirections test)
    {m J : ℕ} (higher : m < J) (δ : {t : ℝ // 0 < t})
    (A : CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n))
    {U body : Set (CriticalEmbedding.E n)} (smooth : ContDiff ℝ ∞ A)
    (off : ∀ x ∉ body, A =ᶠ[𝓝 x] 0)
    (symm : ∀ x u v, A x u v = A x v u) {P ε : ℝ} (nn : 0 ≤ ε)
    (direct : ForcingJet J δ U body A P)
    (samples : ∀ x ∈ interior body, ∀ w ∈ test, |A x w w| ≤ visibleProjectionLevel m J P ε / 2) :
    ForcingJet m δ U body A ε := by
  rcases nn.eq_or_lt with zero | positive
  · subst ε
    have low := visible_projection_global net A smooth off symm (b:=0) le_rfl
      (by simpa only [visibleProjectionLevel,zero_div] using samples)
    have nil : A = 0 := by
      funext x
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      change A x u v = (0:ℝ)
      apply norm_le_zero_iff.mp
      refine ((A x).le_opNorm₂ u v).trans ?_
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (low x)
        (norm_nonneg u)) (norm_nonneg v)).trans_eq (by rw [zero_mul,zero_mul])
    rw [nil]
    exact ForcingJet.zero
  obtain ⟨one,pos,top,fee⟩ := registered_projection_any_scale (P:=P) higher positive
  have low := visible_projection_global net A smooth off symm pos.le samples
  obtain ⟨mono,step⟩ := registered_projection_budget J one pos
  have high : ∀ j ≤ J, ∀ x, (δ:ℝ)^j * ‖iteratedFDeriv ℝ j A x‖ ≤ P := by
    intro j hj x
    by_cases inside : x ∈ body
    · exact direct.budget.2.2 j hj x inside
    rw [((off x inside).iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_fun_zero,
      Pi.zero_apply,norm_zero,mul_zero]
    exact direct.budget.2.1
  have whole := registered_projection_interpolation A smooth δ J (registeredProjectionBudget J _ _)
    pos mono step low
    (fun j hj x => (high j hj x).trans top)
  refine ⟨direct.smooth,direct.smooth.of_le (by simp),positive.le,?_⟩
  intro j hj x _
  exact (whole j (hj.trans higher.le) x).trans ((mono hj).trans fee)

#print axioms exists_projection_directions
#print axioms ProjectionDirections.norm_bound
#print axioms ProjectionDirections.visible_jet

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
