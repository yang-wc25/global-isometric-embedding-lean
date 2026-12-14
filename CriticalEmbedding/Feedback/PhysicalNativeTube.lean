import CriticalEmbedding.Feedback.PhysicalHistoryRadius
import CriticalEmbedding.Feedback.GroundParameterMenu

/-! A direct physical plan on the quarter ball. This gives the tube
and the scheduled inverse radius from the same geometric inclusion
used by the original chart. No cap from a later family is an input. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open SpatialGaussianFamily

namespace CenteredGaussianMenu
variable {n : ℕ} {«ι» M Ω : Type*} [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
local notation "Pos" => {s : ℝ // 0 < s}
variable (T : CenteredGaussianMenu Ω n) (cut : T.cutoff = physicalGroundCutoff n)
  {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»}
  (c : CriticalEmbedding.E n) (u : Pos) (V : Set (CriticalEmbedding.E n)) (sub : V ⊆ ball c (32*(u:ℝ)))
  (collar : closedBall c (64*(u:ℝ)) ⊆ sourceInterior site i)

/-- The collar holds the whole centre window and every cutoff offset.
Its width is independent of the label, all marks and the quadrature. -/
def physicalNativeTube :
    GaussianSourceTube (closure V) (tsupport T.cutoff ∪ closedBall (0:CriticalEmbedding.E n) 1)
      (sourceInterior site i) := by
  have pos : 0 < (u:ℝ) := u.property
  have support : tsupport T.cutoff = closedBall (0:CriticalEmbedding.E n) 2 := by
    rw [cut]
    let bump : ContDiffBump (0:CriticalEmbedding.E n) := ⟨1,2,one_pos,by norm_num⟩
    exact bump.tsupport_eq
  refine {
    cap := 4*(u:ℝ)
    positive := by positivity
    centerWindow := ball c (48*(u:ℝ))
    openCenters := isOpen_ball
    centers := (closure_minimal (sub.trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith only [pos]))
    inside := ?_
    flight := ?_ }
  · intro x hx
    exact collar (mem_closedBall.mpr ((mem_ball.mp hx).le.trans (by linarith only [pos])))
  · intro a ha x hx y hy
    have offset : ‖y‖ ≤ 2 := by
      rcases hy with hy|hy
      · rw [support] at hy
        simpa only [mem_closedBall,dist_zero_right] using hy
      · exact (show ‖y‖ ≤ 1 by simpa only [mem_closedBall,dist_zero_right] using hy).trans (by norm_num)
    have move : dist (x + a • y) x ≤ 4*(u:ℝ)*2 := by
      rw [dist_eq_norm,show x+a • y-x = a • y by abel,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul ha offset (norm_nonneg _) (by positivity)
    apply collar
    apply mem_closedBall.mpr
    apply (dist_triangle _ x _).trans
    linarith only [move,mem_ball.mp hx,pos]

variable (d : Pos) (R : ℝ) (hr : R ∈ Ioc (0:ℝ) 1) (short : (d:ℝ)/R ≤ u)

/-- The same width d is admissible for the cutoff and observation
parts of the plan. At smaller widths the physical shift only decreases. -/
def physicalNativePlan :
    GaussianSourcePlan T site i (closure V) (closedBall (0:CriticalEmbedding.E n) 1) (scheduledRadius d R) := by
  let U := T.physicalNativeTube cut c u V sub collar
  have small : (d:ℝ)/R ≤ U.cap := by
    change (d:ℝ)/R ≤ 4*(u:ℝ)
    linarith only [short,u.property]
  exact {
    tube := U
    cap := d
    positive := d.property
    cutoffScale := fun _ ht => ⟨(scheduled_radius_le d hr.1 ht).1,
      (scheduled_radius_le d hr.1 ht).2.trans small⟩
    observeScale := ((le_div_iff₀ hr.1).mpr (mul_le_of_le_one_right d.property.le hr.2)).trans small }

theorem physical_native_plan_data :
    let B := T.physicalNativePlan cut c u V sub collar d R hr short
    B.cap = (d:ℝ) ∧ B.tube.cap = 4*(u:ℝ) ∧
      B.tube.centerWindow = ball c (48*(u:ℝ)) ∧ scheduledRadius d R d = R ∧
      ∀ x ∈ V, ∀ y ∈ closedBall (0:CriticalEmbedding.E n) 1, x + (d:ℝ) • y ∈ (site.chart i).target := by
  intro B
  refine ⟨rfl,rfl,rfl,scheduled_radius_at d R,?_⟩
  intro x hx y hy
  exact B.observed (B.tube.centers (subset_closure hx)) hy ⟨d.property,le_rfl⟩

#print axioms physicalNativeTube
#print axioms physicalNativePlan
#print axioms physical_native_plan_data

end CenteredGaussianMenu
end CriticalEmbedding.Endpoint
