import CriticalEmbedding.Coefficients.NativeQuantitativePhysicalBumps
import CriticalEmbedding.Convergence.PhysicalPrimaryPaletteCounts
import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry

/-! Bound all bump labels encountered in one receiver ball. The first
partition may have any finite number of centers, even at a reached
state. A separated subfamily controls its local multiplicity using the
actual pointwise overlap of the same physical bumps. -/

noncomputable section
open Set Metric Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology Classical BigOperators
namespace CriticalEmbedding.Convergence
open Endpoint Installation Smoothing Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false

universe u

local notation "Pos" => {v : ℝ // 0 < v}

variable {idx : Type*} {n : ℕ} [Fintype idx] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M]
  {ag : BufferedScalarAtlas idx n M} {window : idx → Set M}

/-- A ball containing an arbitrary cluster of bump centers can be
priced by a packing at one common scale. Every selected center is a
physical observation point where all its neighbors are counted. -/
theorem exists_bump_cluster_bound (n : ℕ) (idx : Type*) [Fintype idx] (ratio : ℝ) :
    ∃ K : ℕ, ∀ {M : Type u} [TopologicalSpace M]
      (chart : idx → OpenPartialHomeomorph M (CriticalEmbedding.E n))
      {Room : Type u} [Fintype Room] (owner : Room → idx)
      (point : Room → CriticalEmbedding.E n) (w : Pos)
      (buffer : ∀ a, closedBall (point a) (4*(w:ℝ)) ⊆ (chart (owner a)).target)
      (overlap : ℕ),
      let bump := fun a ↦ materialPhysicalBump (chart (owner a)) (point a) w
      (∀ p, (Finset.univ.filter (fun a ↦ p ∈ tsupport (bump a))).card ≤ overlap) →
      ∀ (centers : idx → CriticalEmbedding.E n) (active : Finset Room),
        (∀ a ∈ active, dist (point a) (centers (owner a)) ≤ ratio*(w:ℝ)) →
        active.card ≤ K*overlap := by
  obtain ⟨K,pack⟩ := uniform_material_chart_overlap (X₀:=CriticalEmbedding.E n) (L₀:=idx) ratio
  refine ⟨K,?_⟩
  intro M topology chart Room fin owner point w buffer overlap bump paid centers active inside
  obtain ⟨chosen,sub,apart,covers⟩ :=
    finite_material_separated_selection active owner point w w.2.le
  have small : chosen.card ≤ K := by
    have bound := pack chosen owner point centers w w.2 apart
    exact (Finset.card_le_card (show chosen ⊆ chosen.filter
      (fun a ↦ dist (point a) (centers (owner a)) ≤ ratio*(w:ℝ)) from
      fun a ha ↦ Finset.mem_filter.mpr ⟨ha,inside a (sub ha)⟩)).trans bound
  let observe := fun a ↦ (chart (owner a)).symm (point a)
  let touching := fun a ↦ Finset.univ.filter (fun i ↦ observe a ∈ tsupport (bump i))
  have union : active ⊆ chosen.biUnion touching := by
    intro a ha
    obtain ⟨j,hj,same,close⟩ := covers a ha
    have target : point j ∈ (chart (owner j)).target :=
      buffer j (mem_closedBall_self (mul_nonneg (by norm_num) w.2.le))
    have source : observe j ∈ (chart (owner a)).source := by
      rw [← same]
      exact (chart (owner j)).map_target target
    have nearby : dist (chart (owner a) (observe j)) (point a) ≤ 2*(w:ℝ) := by
      unfold observe
      rw [← same,(chart (owner j)).right_inv target,dist_comm]
      exact close.trans (le_mul_of_one_le_left w.2.le (by norm_num))
    have one : bump a (observe j) = 1 := by
      unfold bump materialPhysicalBump
      rw [indicator_of_mem source]
      exact materialScaledBump_one (point a) w nearby
    apply Finset.mem_biUnion.mpr
    refine ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact subset_tsupport _ (show bump a (observe j) ≠ 0 by rw [one]; exact one_ne_zero)
  calc
    _ ≤ (chosen.biUnion touching).card := Finset.card_le_card union
    _ ≤ ∑ j ∈ chosen, (touching j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ chosen, overlap := Finset.sum_le_sum (fun j _ ↦ paid (observe j))
    _ = chosen.card*overlap := by rw [Finset.sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right overlap small

#print axioms exists_bump_cluster_bound

/-- The constant is chosen before any chart centers, mask widths or
physical labels. A contact may occur on the boundary of either closed
support. The observation and the original center need not agree. -/
theorem MaterialPhaseCollar.exists_bump_tags (rim : MaterialPhaseCollar ag window) :
    ∃ K : ℕ, ∀ (c : idx → CriticalEmbedding.E n) (s : Pos), (s:ℝ) ≤ 1 →
      ∀ {Room : Type u} [Fintype Room] (owner : Room → idx)
        (point : Room → CriticalEmbedding.E n) (w : Pos)
        (buffer : ∀ a, closedBall (point a) (4*(w:ℝ)) ⊆ (ag.nativeCharts c s (owner a)).target)
        (overlap : ℕ),
      let chart := ag.nativeCharts c s
      let bump := fun a ↦ materialPhysicalBump (chart (owner a)) (point a) w
      (∀ p, (Finset.univ.filter (fun a ↦ p ∈ tsupport (bump a))).card ≤ overlap) →
      ∀ (b : Pos), (b:ℝ) ≤ w → 2*materialGridRadius n b ≤ rim.radius →
      ∀ (i : idx) (center : CriticalEmbedding.E n),
        let ball := closedBall center (materialGridRadius n b)
        ball ⊆ ag.observationSet c s i →
        ∀ active : Finset Room,
          (∀ a ∈ active, ∃ z ∈ ball, (chart i).symm z ∈ window (owner a) ∩ tsupport (bump a)) →
          active.card ≤ K*overlap := by
  obtain ⟨T,hT,travel⟩ := rim.exists_cell_transition_motion
  let ratio := 4+T*(Real.sqrt (n:ℝ)+1)
  obtain ⟨K,cluster⟩ := exists_bump_cluster_bound n idx ratio
  refine ⟨K,?_⟩
  intro c s hs Room fin owner point w buffer overlap chart bump paid b width fit i center ball obs active touched
  let centers := fun a ↦ chart a ((chart i).symm center)
  apply cluster chart owner point w buffer overlap paid centers active
  intro a ha
  obtain ⟨z,hz,home,hit⟩ := touched a ha
  let x := (chart i).symm z
  have nearPoint := (materialPhysicalBump_support_read _ _ _ (buffer a) hit).2
  have motion := travel c s hs (owner a) i center (materialGridRadius n b)
    (materialGridRadius_pos n b).le fit obs ⟨z,hz,home⟩ z hz
  have drift : dist (chart (owner a) x) (centers (owner a)) ≤ T*materialGridRadius n b := by
    rw [dist_eq_norm]
    exact motion
  have span : T*materialGridRadius n b ≤ T*(Real.sqrt (n:ℝ)+1)*(w:ℝ) := by
    rw [materialGridRadius,← mul_assoc]
    exact mul_le_mul_of_nonneg_left width
      (mul_nonneg (zero_le_one.trans hT) (add_nonneg (Real.sqrt_nonneg _) zero_le_one))
  refine (dist_triangle _ (chart (owner a) x) _).trans ?_
  rw [dist_comm (point a),show ratio*(w:ℝ) = 4*(w:ℝ)+T*(Real.sqrt (n:ℝ)+1)*(w:ℝ) from add_mul _ _ _]
  exact add_le_add nearPoint (drift.trans span)

#print axioms MaterialPhaseCollar.exists_bump_tags

end CriticalEmbedding.Convergence
end
