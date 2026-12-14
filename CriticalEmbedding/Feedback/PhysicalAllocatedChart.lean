import CriticalEmbedding.Feedback.HistoryNormalPlan
import CriticalEmbedding.Feedback.NormalPriceRows

/-! Allocate a material equation before building its product family.
The room equation agrees with the original one wherever the final
partition can be nonzero. The unchanged row and frame use the original
inverse estimates on the full active set. -/
noncomputable section
open Set Filter Function Metric Manifold MeasureTheory GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators Classical
namespace CriticalEmbedding.Endpoint.NormalMeanChart
open CriticalEmbedding.Phase1 Convergence Installation
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1200000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n k : ℕ} {M : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  (N : NormalMeanChart S k F e σ)
  (y : CriticalEmbedding.E n) (u : {s : ℝ // 0 < s})
  (inside : ball y (32*(u:ℝ)) ⊆ N.domain)

def assignedNormalChart : NormalMeanChart S k F e σ where
  domain := ball y (32*(u:ℝ))
  openDomain := isOpen_ball
  inside := inside.trans N.inside
  support := tsupport (historyRoomBump y u : CriticalEmbedding.E n → ℝ)
  compact := (history_room_bump y u).2.1
  buffered := (history_room_bump y u).2.2.2
  stress := N.stress
  metric := N.metric
  row := N.row
  frame := N.frame
  forcing := fun z => historyRoomBump y u z • N.forcing z
  metricSmooth := N.metricSmooth.mono inside
  rowSmooth := N.rowSmooth.mono inside
  frameSmooth := N.frameSmooth.mono inside
  forcingSmooth := (history_room_bump y u).1.contDiffOn.smul (N.forcingSmooth.mono inside)
  positive := fun z hz => N.positive z (inside hz)
  onto := fun z hz => N.onto z (inside hz)
  vanishes := by
    intro z _ off
    have zero : historyRoomBump y u z = 0 := by
      by_contra ne
      exact off (subset_tsupport (historyRoomBump y u : CriticalEmbedding.E n → ℝ) ne)
    rw [zero,zero_smul]
  normal := fun z hz => N.normal z (inside hz)
  shape := fun z hz => N.shape z (inside hz)

#print axioms assignedNormalChart

local notation "Dₐ" => N.assignedNormalChart y u inside

theorem assigned_core :
    (Dₐ).domain = ball y (32*(u:ℝ)) ∧
    (Dₐ).support = closedBall y (8*(u:ℝ)) ∧
    closedBall y (16*(u:ℝ)) ⊆ (Dₐ).domain ∧
    (Dₐ).stress = N.stress ∧ (Dₐ).metric = N.metric ∧
    (Dₐ).row = N.row ∧ (Dₐ).frame = N.frame ∧
    EqOn (Dₐ).forcing N.forcing (closedBall y (4*(u:ℝ))) ∧
    EqOn (Dₐ).position N.position (closedBall y (4*(u:ℝ))) := by
  have core : EqOn (Dₐ).forcing N.forcing (closedBall y (4*(u:ℝ))) := by
    intro z hz
    change historyRoomBump y u z • N.forcing z = N.forcing z
    rw [(historyRoomBump y u).one_of_mem_closedBall hz,one_smul]
  refine ⟨rfl,(history_room_bump y u).2.2.1,
    closedBall_subset_ball (by linarith only [u.property] : 16*(u:ℝ) < 32*(u:ℝ)),
    rfl,rfl,rfl,rfl,core,?_⟩
  intro z hz
  unfold position coefficient
  rw [core hz] <;> rfl

#print axioms assigned_core

theorem assigned_normal_rows (metric : S ≃L[ℝ] StrongDual ℝ S)
    (material J : ℕ) (rank : J ≤ material) (rowCost inverse : ℝ)
    (paid : ∀ j ≤ material, PurchasedNormalRowBounds N metric j (ball y (128*(u:ℝ)))
      (128*(u:ℝ)) rowCost inverse) :
    PurchasedNormalRowBounds Dₐ metric J (Dₐ).domain (128*(u:ℝ)) rowCost inverse := by
  have sub : (Dₐ).domain ⊆ ball y (128*(u:ℝ)) :=
    ball_subset_ball (by linarith only [u.property] : 32*(u:ℝ) ≤ 128*(u:ℝ))
  exact ⟨fun z hz => (paid J rank).1 z (sub hz),
    fun v small Z live => (paid J rank).2 v small Z (live.trans sub)⟩

#print axioms assigned_normal_rows
end CriticalEmbedding.Endpoint.NormalMeanChart
