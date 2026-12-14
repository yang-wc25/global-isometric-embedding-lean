import CriticalEmbedding.Feedback.HistoryLayerNeighbors
import CriticalEmbedding.Feedback.HistoryLayerVisibility
import CriticalEmbedding.Feedback.NormalPlan
import CriticalEmbedding.Coefficients.NativeQuantitativePhysicalBumps

/-! The receiver counts whole closed normal regions. Cover their
centres in each chart by the same fixed net used for the joint
spectral events. This costs only the original bump multiplicity and
does not require a bound on the number of rooms. -/

noncomputable section
open Set Function Metric IsManifold Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M idx Room : Type*} [Fintype idx] [DecidableEq idx] [Fintype Room]
  [TopologicalSpace M] [ChartedSpace (E n) M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,E n) M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- The count is fixed before the state, the partition and the indexing
bijection. It also works if the list of rooms is empty. -/
def normalRegionCount (n charts overlap : ℕ) : ℕ :=
  charts * (history_room_net n).choose.card * overlap

theorem installed_region_partition
    (site : MixedPhysicalSite (ℕ⊕ℕ) idx n M)
    (owner : Room → idx) (center : Room → X) (u : Pos)
    (mask : Room → M → ℝ) (overlap : ℕ)
    (inside : ∀ i, ball (center i) (32*(u:ℝ)) ⊆ (site.chart (owner i)).target)
    (partition : ∀ x, ∑ i, mask i x = 1)
    (many : ∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap)
    {cnt J : ℕ} {v d : Pos} {T : SymmetricTensorSection (I:=𝓘(ℝ,X)) (M:=M)}
    (label : Fin cnt ≃ Room) (P : Fin cnt → NormalPlan S site T J v d)
    (masks : ∀ i, (P i).mask = mask (label i))
    (regions : ∀ i, (P i).region = (site.chart (owner (label i))).symm ''
      closedBall (center (label i)) (8*(u:ℝ))) :
    (∀ x, ∑ i, (P i).mask x = 1) ∧
    ∀ x : M, (Finset.univ.filter fun i => x ∈ (P i).region).card ≤
      normalRegionCount n (Fintype.card idx) overlap := by
  refine ⟨?_,?_⟩
  · intro x
    calc
      ∑ i, (P i).mask x = ∑ i, mask (label i) x :=
        Finset.sum_congr rfl (fun i _ => congrFun (masks i) x)
      _ = ∑ j, mask j x := Equiv.sum_comp label (fun j => mask j x)
      _ = 1 := partition x
  intro x
  let bump := fun i => materialPhysicalBump (site.chart (owner i)) (center i) u
  have four (i : Room) : closedBall (center i) (4*(u:ℝ)) ⊆ (site.chart (owner i)).target :=
    (closedBall_subset_ball (by linarith only [u.property] : 4*(u:ℝ) < 32*(u:ℝ))).trans (inside i)
  have bound := history_chart_overlap site owner center u bump overlap four
    (fun i _ src close => materialPhysicalBump_one _ _ _ src close) many
  obtain ⟨kept,size,cover⟩ :=
    history_room_cover owner center u overlap bound (fun b => site.chart b x)
  have subset : (Finset.univ.filter fun i => x ∈ (P i).region) ⊆
      kept.map label.symm.toEmbedding := by
    intro i hi
    have here := (Finset.mem_filter.mp hi).2
    rw [regions i] at here
    obtain ⟨z,hz,hx⟩ := here
    have target := inside (label i) (closedBall_subset_ball
      (by linarith only [u.property] : 8*(u:ℝ) < 32*(u:ℝ)) hz)
    have back : site.chart (owner (label i)) x = z := by
      rw [←hx]
      exact (site.chart (owner (label i))).right_inv target
    refine Finset.mem_map.mpr ⟨label i,cover (label i) ?_,label.symm_apply_apply i⟩
    change dist (center (label i)) (site.chart (owner (label i)) x) ≤ 17*(u:ℝ)
    rw [back,dist_comm]
    exact (mem_closedBall.mp hz).trans (by linarith only [u.property])
  exact (Finset.card_le_card subset).trans (by rw [Finset.card_map]; exact size)

#print axioms normalRegionCount
#print axioms installed_region_partition
end CriticalEmbedding.Feedback.PhysicalBand
