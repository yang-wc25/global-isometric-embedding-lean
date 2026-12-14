import CriticalEmbedding.Feedback.PhysicalRegionMultiplicity
import CriticalEmbedding.Convergence.PhysicalMixedBlockPrices

/-! One entry gate covers all observers and both mixed Gram bounds.
The transition price belongs to the prescribed atlas and its windows,
and the overlap bound is independent of all lattice and rule labels. -/
noncomputable section
open Set Function Metric Filter IsManifold Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n : ℕ} {M idx : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_observation_entry (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas) (stage overlap : ℕ) :
    let T := atlas.integerPacketTransitionCost win.window win.closed win.inside 0
    let L := normalRegionCount n (Fintype.card idx) overlap
    ∃ gate : Pos, ∀ h : ℝ, 0 < h → h ≤ (gate:ℝ) →
      let bill := T^2*(4*(L:ℝ)^2*h^(blockExponent stage/4096))
      bill ≤ h^(blockExponent stage/8192) ∧ 2*bill ≤ h^(blockExponent stage/8192) := by
  intro T L
  let e := blockExponent stage
  let fee := 2*T^2*(4*(L:ℝ)^2)
  have ep : 0 < e := blockExponent_pos _
  have down : Tendsto (fun h : ℝ => fee * h^(e/8192)) (𝓝[>] 0) (𝓝 0) := by
    have pos : 0 < e/8192 := by positivity
    have rise : Tendsto (fun h : ℝ => h^(e/8192)) (𝓝[>] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt,Real.zero_rpow pos.ne'] using
        (Real.continuous_rpow_const pos.le).continuousAt.continuousWithinAt
          (x:=(0:ℝ)) (s:=Ioi 0)
    simpa using rise.const_mul fee
  obtain ⟨g,pg,hit⟩ := Metric.mem_nhdsWithin_iff.mp (down.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨⟨g/2,half_pos pg⟩,?_⟩
  intro h hp room bill
  have charge : fee*h^(e/8192) ≤ 1 := by
    apply hit
    refine ⟨?_,hp⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact room.trans_lt (half_lt_self pg)
  have paid : 2*bill ≤ h^(e/8192) := by
    calc
      _ = fee*h^(e/8192)*h^(e/8192) := by
        rw [mul_assoc fee,← Real.rpow_add hp,show e/8192+e/8192=e/4096 by ring]
        unfold fee bill e
        ring
      _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) charge
  exact ⟨(show bill ≤ 2*bill from le_mul_of_one_le_left (by unfold bill; positivity)
    (by norm_num)).trans paid,paid⟩

#print axioms owner_observation_entry
end CriticalEmbedding.Feedback.PhysicalBand
