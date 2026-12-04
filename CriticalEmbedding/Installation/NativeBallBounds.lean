import CriticalEmbedding.Installation.NativeJets
import CriticalEmbedding.Installation.FirstJetClass
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Native position and raw jets on the entire unit ball

For a single actual map, the numerical first-jet ceiling on the observation
ball also controls the centered position. Its higher slow derivatives use
the already selected slope and tolerance.
-/

noncomputable section

open Bundle Manifold Set Metric
open scoped ContDiff

namespace CriticalEmbedding.Installation

open FirstJetClass

@[simp] theorem nativePosition_at_zero {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (c : X) (s : {r : ℝ // 0 < r}) :
    nativePosition f c s 0 = 0 := by simp [nativePosition]

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  {F : M → E N} {e : OpenPartialHomeomorph M (E n)} {c : E n} {s : {r : ℝ // 0 < r}} {B a : ℝ}

variable (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
  (hball : ∀ y ∈ closedBall (0 : E n) 1, c + (s : ℝ) • y ∈ e.target)
  (hclass : ∀ y ∈ closedBall (0 : E n) 1,
    fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s) y ∈ firstJets B a)

include hF he hball hclass in
/-- The actual centered chart representative is Lipschitz on the whole
closed unit ball with the earlier first-jet ceiling. -/
theorem nativePosition_lipschitzOn_closedBall :
    LipschitzOnWith B.toNNReal (nativePosition (F ∘ (e.symm : E n → M)) c s) (closedBall (0 : E n) 1) := by
  have hd (y : E n) (hy : y ∈ closedBall (0 : E n) 1) :
      DifferentiableAt ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s) y := by
    let z := c + (s : ℝ) • y
    have hInv := (contMDiffAt_symm_of_mem_maximalAtlas he (hball y hy)).mdifferentiableAt (by simp)
    have hMap := (hF (e.symm z)).mdifferentiableAt (by simp)
    have hchart : DifferentiableAt ℝ (F ∘ (e.symm : E n → M)) z :=
      mdifferentiableAt_iff_differentiableAt.mp (hMap.comp z hInv)
    have ha : DifferentiableAt ℝ (fun q : E n => c + (s : ℝ) • q) y :=
      (((hasFDerivAt_id y).const_smul (s : ℝ)).const_add c).differentiableAt
    exact ((hchart.comp y ha).sub_const (F (e.symm c))).const_smul (s : ℝ)⁻¹
  apply (convex_closedBall (0 : E n) (1 : ℝ)).lipschitzOnWith_of_nnnorm_fderiv_le hd
  intro y hy
  exact (hclass y hy).1.trans (Real.le_coe_toNNReal _)

include hF he hball hclass in
/-- At every point of the closed unit ball, the sharper radial bound
and the uniform bound both use the same first-jet ceiling B. -/
theorem nativePosition_norm_le_on_closedBall (y : E n) (hy : y ∈ closedBall (0 : E n) 1) :
    ‖nativePosition (F ∘ (e.symm : E n → M)) c s y‖ ≤ B * ‖y‖ ∧
      ‖nativePosition (F ∘ (e.symm : E n → M)) c s y‖ ≤ B := by
  have hB := (norm_nonneg _).trans (hclass y hy).1
  have h := (nativePosition_lipschitzOn_closedBall hF he hball hclass).dist_le_mul y hy 0
    (mem_closedBall_self zero_le_one)
  have hh : ‖nativePosition (F ∘ (e.symm : E n → M)) c s y‖ ≤ B * ‖y‖ := by
    simpa only [nativePosition_at_zero, dist_zero_right, Real.coe_toNNReal _ hB] using h
  have hy1 : ‖y‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  exact ⟨hh, hh.trans (mul_le_of_le_one_right hB hy1)⟩

include hF he hball hclass in
/-- Explicit size, differential floors and ceilings, and raw second and
third derivatives of the same map. The slow price is supplied on this
whole ball at a positive slope at most one. -/
theorem nativePosition_raw_C3_on_closedBall {J : ℕ} (hJ : 3 ≤ J)
    {μ ε : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hε : 0 ≤ ε)
    (hslow : ∀ y ∈ closedBall (0 : E n) 1, ∀ k, 2 ≤ k → k ≤ J →
      ‖iteratedFDeriv ℝ k (nativePosition (F ∘ (e.symm : E n → M)) c s) y‖ / μ ≤ ε)
    (y : E n) (hy : y ∈ closedBall (0 : E n) 1) :
    let p := nativePosition (F ∘ (e.symm : E n → M)) c s
    ‖p y‖ ≤ B ∧
    (∀ v : E n, a * ‖v‖ ≤ ‖fderiv ℝ p y v‖ ∧ ‖fderiv ℝ p y v‖ ≤ B * ‖v‖) ∧
    (∀ k, 2 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k p y‖ ≤ ε) := by
  intro p
  refine ⟨(nativePosition_norm_le_on_closedBall hF he hball hclass y hy).2, ?_, ?_⟩
  · intro v
    exact ⟨(hclass y hy).2 v, ((fderiv ℝ p y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hclass y hy).1 (norm_nonneg _))⟩
  · intro k hk hk3
    exact ((div_le_iff₀ hμ).mp (hslow y hy k hk (hk3.trans hJ))).trans
      (mul_le_of_le_one_right hε hμ1)

include hF he hball hclass in
/-- With unit native weight, all orders through three use the larger of
the given first-jet ceiling and the prescribed higher-derivative tolerance. -/
theorem weightedJetBound_three_nativePosition_closedBall {J : ℕ} (hJ : 3 ≤ J)
    {μ ε : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hε : 0 ≤ ε)
    (hslow : ∀ y ∈ closedBall (0 : E n) 1, ∀ k, 2 ≤ k → k ≤ J →
      ‖iteratedFDeriv ℝ k (nativePosition (F ∘ (e.symm : E n → M)) c s) y‖ / μ ≤ ε) :
    WeightedJetBound 3 ⟨1, zero_lt_one⟩ (closedBall (0 : E n) 1)
      (nativePosition (F ∘ (e.symm : E n → M)) c s) (max B ε) := by
  refine ⟨hε.trans (le_max_right _ _), ?_⟩
  intro j hj y hy
  simp only [one_pow, one_mul]
  obtain ⟨hpos, _, hhigh⟩ := nativePosition_raw_C3_on_closedBall hF he hball hclass
    hJ hμ hμ1 hε hslow y hy
  cases j with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hpos.trans (le_max_left _ _)
  | succ j =>
    cases j with
    | zero =>
      change ‖iteratedFDeriv ℝ 1 _ y‖ ≤ max B ε
      rw [norm_iteratedFDeriv_one]
      exact (hclass y hy).1.trans (le_max_left _ _)
    | succ j => exact (hhigh _ (by omega) hj).trans (le_max_right _ _)

#print axioms nativePosition_at_zero
#print axioms nativePosition_lipschitzOn_closedBall
#print axioms nativePosition_norm_le_on_closedBall
#print axioms nativePosition_raw_C3_on_closedBall
#print axioms weightedJetBound_three_nativePosition_closedBall

end CriticalEmbedding.Installation
