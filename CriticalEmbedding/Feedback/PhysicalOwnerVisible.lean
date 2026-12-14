import CriticalEmbedding.Feedback.PhysicalRegionMultiplicity
import CriticalEmbedding.Feedback.BandPacket

/-! The original support records recover every room that can be
seen at a point. The count is charged to the actual bump overlap,
and every excluded label contributes zero in both components. -/
noncomputable section
open Set Function Metric Filter IsManifold Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M idx Room : Type*} [Fintype idx] [DecidableEq idx] [Fintype Room]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_visible_labels (site : MixedPhysicalSite (ℕ⊕ℕ) idx n M)
    (owner : Room → idx) (center : Room → X) (u : Pos) (overlap : ℕ)
    (inside : ∀ i, ball (center i) (32*(u:ℝ)) ⊆ (site.chart (owner i)).target)
    (many : ∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap)
    (layer : PhysicalBand n M) (room : Fin layer.count → Room)
    (point : Fin layer.count → X) (body : Fin layer.count → Set M)
    {radius : ℝ} (flight : radius ≤ (u:ℝ))
    (records : ∀ p, body p ⊆ site.window (owner (room p)) ∧
      tsupport (layer.primary.realPosition p) ⊆ body p ∧
      tsupport (layer.primary.imagPosition p) ⊆ body p ∧
      point p ∈ closedBall (center (room p)) (4*(u:ℝ)) ∧
      ∀ x ∈ body p, ‖site.chart (owner (room p)) x-point p‖ ≤ radius)
    (o : idx) (z : X) (seen : z ∈ site.obs o) :
    let ob := site.chart o
    let x := ob.symm z
    ∃ live : Finset Room,
      live.card ≤ normalRegionCount n (Fintype.card idx) overlap ∧
      (∀ i ∈ live, x ∈ site.window (owner i) ∧ site.chart (owner i) x ∈ ball (center i) (8*(u:ℝ))) ∧
      ∀ p, room p ∉ live →
        fderiv ℝ (layer.primary.realPosition p ∘ (ob.symm : X → M)) z = 0 ∧
        fderiv ℝ (layer.primary.imagPosition p ∘ (ob.symm : X → M)) z = 0 := by
  intro ob x
  let bump := fun i => materialPhysicalBump (site.chart (owner i)) (center i) u
  have four (i : Room) : closedBall (center i) (4*(u:ℝ)) ⊆ (site.chart (owner i)).target :=
    (closedBall_subset_ball (by linarith only [u.property] : 4*(u:ℝ) < 32*(u:ℝ))).trans (inside i)
  have bound := history_chart_overlap site owner center u bump overlap four
    (fun i _ src close => materialPhysicalBump_one _ _ _ src close) many
  obtain ⟨kept,size,cover⟩ :=
    history_room_cover owner center u overlap bound (fun i => site.chart i x)
  let live := kept.filter (fun i =>
    x ∈ site.window (owner i) ∧ site.chart (owner i) x ∈ ball (center i) (8*(u:ℝ)))
  refine ⟨live,(Finset.card_filter_le _ _).trans size,
    fun i hi => (Finset.mem_filter.mp hi).2,?_⟩
  intro p off
  obtain ⟨owned,real,imag,nearby,close⟩ := records p
  have miss : x ∉ body p := by
    intro hit
    have a : dist (site.chart (owner (room p)) x) (point p) ≤ (u:ℝ) := by
      rw [dist_eq_norm]
      exact (close x hit).trans flight
    have b := mem_closedBall.mp nearby
    have c : dist (site.chart (owner (room p)) x) (center (room p)) ≤ 5*(u:ℝ) :=
      (dist_triangle _ (point p) _).trans (by linarith only [a,b])
    have retained : room p ∈ kept := cover _ (by rw [dist_comm]; linarith only [c,u.property])
    exact off (Finset.mem_filter.mpr ⟨retained,owned hit,mem_ball.mpr
      (c.trans_lt (by linarith only [u.property]))⟩)
  have hz : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
  have zero (v : M → Y) (part : tsupport v ⊆ body p) :
      fderiv ℝ (v ∘ (ob.symm : X → M)) z = 0 := by
    have raw : v =ᶠ[𝓝 x] (fun _ => 0) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => miss (part h))
    have localZero : v ∘ (ob.symm : X → M) =ᶠ[𝓝 z] (fun _ => 0) :=
      raw.comp_tendsto (ob.continuousAt_symm hz)
    rw [localZero.fderiv_eq]
    simp
  exact ⟨zero _ real,zero _ imag⟩

#print axioms owner_visible_labels
end CriticalEmbedding.Feedback.PhysicalBand
