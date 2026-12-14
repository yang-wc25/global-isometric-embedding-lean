import CriticalEmbedding.Feedback.DrawScale
import CriticalEmbedding.Feedback.HistorySolvedColumn
import CriticalEmbedding.Feedback.PhysicalNominalCompanion

/-! Recover the entire raw cutoff body, including its boundary, from
the actual closed centre support and width. The target inclusion
precedes passage to the physical image and holds on the original chart. -/

noncomputable section
open Set Function Metric Filter IsManifold Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint.GaussianPrimary Endpoint.SpatialGaussianFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n stage : ℕ} {M idx : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_physical_body (par : PhysicalFeedbackParameters n stage)
    (site : MixedPhysicalSite (ℕ⊕ℕ) idx n M) (i : idx)
    (center z : X) (u w : Pos) :
    let h := site.amplitude
    let τ := 33*h^(blockExponent stage/2-blockExponent stage/640)
    let ob := site.chart i
    let raw := primaryCutoffBody (fun y => physicalGroundCutoff n (h^par.β • y)) z w
    let body := ob.symm '' raw
    h ≤ ((draw_room_entry par 2).choose:ℝ) → (u:ℝ) = τ/128 →
    (w:ℝ) ≤ Real.sqrt (h^blockExponent stage) →
    ball center (τ/4) ⊆ site.obs i → z ∈ closedBall center (4*(u:ℝ)) →
    raw ⊆ ball center (8*(u:ℝ)) ∧ raw ⊆ ob.target ∧
    body ⊆ ob.source ∧ ob '' body = raw ∧
    (∀ x ∈ body, ‖ob x-z‖ ≤ (w:ℝ)*(2/h^par.β)) ∧
    ∀ (m : PolynomialMark (Fin 1) n (criticalDim n)) (coord : Fin n → StrongDual ℝ X)
      (f₀ g₀ f g : M → Y) (c value mass : ℝ),
    NominalCompanion ob (site.window i) z w (h^par.β) c value m coord f₀ g₀ f g →
    let scale := Real.sqrt mass
    IsClosed body ∧ body ⊆ site.window i ∧
    tsupport (scale • f₀) ⊆ body ∧ tsupport (scale • g₀) ⊆ body ∧
    tsupport (scale • f) ⊆ body ∧ tsupport (scale • g) ⊆ body := by
  intro h τ ob raw body small size width seen nearby
  have hp : 0 < h := site.positive
  obtain ⟨_,up,_,_,gs,run⟩ := (draw_room_entry par 2).choose_spec h hp small
  have flight : (w:ℝ)*(2/h^par.β) ≤ (u:ℝ) := by
    rw [size]
    exact (div_le_one up).mp (((run w width).2.2 _ le_rfl).1.trans gs)
  have target : ball center (8*(u:ℝ)) ⊆ ob.target := by
    have innerBall : ball center (8*(u:ℝ)) ⊆ ball center (τ/4) :=
      ball_subset_ball (by linarith only [size,u.property])
    exact fun _ hx => nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) _ _
      (seen (innerBall hx))
  obtain ⟨_,sub,_,distance⟩ := history_column_region ob z center w
    (Real.rpow_pos_of_pos hp par.β) u.property nearby flight target
  have full : raw ⊆ ob.target := sub.trans target
  have source : body ⊆ ob.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact ob.map_target (full hy)
  have same : ob '' body = raw := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
      rwa [ob.right_inv (full hy)]
    · exact fun y hy => ⟨ob.symm y,⟨y,hy,rfl⟩,ob.right_inv (full hy)⟩
  refine ⟨sub,full,source,same,fun x hx => distance (ob x) ⟨x,hx,rfl⟩,?_⟩
  intro m coord f₀ g₀ f g c value mass pair scale
  obtain ⟨_,_,closed,home,re₀,im₀,re,im,_,_⟩ := pair
  have charge (a : M → Y) (ha : tsupport a ⊆ body) : tsupport (scale • a) ⊆ body :=
    (tsupport_smul_subset_right (fun _ : M => scale) a).trans ha
  exact ⟨closed,home,charge _ re₀,charge _ im₀,charge _ re,charge _ im⟩

#print axioms owner_physical_body
end CriticalEmbedding.Feedback.PhysicalBand
