import CriticalEmbedding.Coefficients.NativeQuantitativePhysicalBumps

/-! The plateau used by the joint registration belongs to the original
bump. The mean-table weight on the same label is its normalized square.
It has a lower bound there and retains the exact open nonzero set and
closed support of the bump in the owner's chart. -/

noncomputable section
open Set Function Metric Manifold
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)

theorem registered_partition_regions {κ : Type*} [Fintype κ]
    (e : κ → OpenPartialHomeomorph M X) (center : κ → X) (u : {s : ℝ // 0 < s}) (K : ℕ)
    (buffer : ∀ j, closedBall (center j) (4*(u:ℝ)) ⊆ (e j).target) :
    let bump := fun j => materialPhysicalBump (e j) (center j) u
    (∀ x : M, ∃ j, bump j x = 1) →
    (∀ x : M, (Finset.univ.filter (fun j => x ∈ tsupport (bump j))).card ≤ K) →
    ∀ P : SmoothPartitionOfUnity κ IM M (univ : Set M),
    (∀ j x, materialSquareAmplitude P j x =
      bump j x * (Real.sqrt (∑ i, (bump i x)^2))⁻¹) →
    let mask := fun j => (materialSquarePartition P j : M → ℝ)
    (∀ j, tsupport (P j : M → ℝ) = tsupport (bump j)) ∧
    (∀ j, tsupport (mask j) = tsupport (bump j)) ∧
    (∀ j x, x ∈ (e j).source → dist (e j x) (center j) ≤ 2*(u:ℝ) → bump j x = 1) ∧
    (∀ j x, x ∈ (e j).source → dist (e j x) (center j) ≤ 2*(u:ℝ) →
      (K:ℝ)⁻¹ ≤ mask j x) ∧
    ∀ j, Function.support (materialChartPart (e j) (mask j)) = ball (center j) (4*(u:ℝ)) ∧
      tsupport (materialChartPart (e j) (mask j)) = closedBall (center j) (4*(u:ℝ)) := by
  intro bump cover overlap P normalized mask
  let amount := fun x : M => ∑ j, (bump j x)^2
  have pos (x : M) : 0 < amount x := by
    obtain ⟨j,hj⟩ := cover x
    have le : (bump j x)^2 ≤ amount x :=
      Finset.single_le_sum (fun i _ => sq_nonneg (bump i x)) (Finset.mem_univ j)
    rw [hj,one_pow] at le
    exact zero_lt_one.trans_le le
  have upper (x : M) : amount x ≤ (K:ℝ) := by
    let S := Finset.univ.filter (fun j => x ∈ tsupport (bump j))
    calc
      amount x = ∑ j ∈ S, (bump j x)^2 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j hj off
        have no : x ∉ tsupport (bump j) := fun h => off (Finset.mem_filter.mpr ⟨hj,h⟩)
        rw [image_eq_zero_of_notMem_tsupport no]
        norm_num
      _ ≤ ∑ _j ∈ S, (1:ℝ) := Finset.sum_le_sum (fun j _ =>
        pow_le_one₀ (materialPhysicalBump_range (e j) (center j) u x).1
          (materialPhysicalBump_range (e j) (center j) u x).2)
      _ = (S.card : ℝ) := by simp
      _ ≤ (K:ℝ) := Nat.cast_le.mpr (overlap x)
  have same (j : κ) (x : M) : mask j x ≠ 0 ↔ bump j x ≠ 0 := by
    change (materialSquareAmplitude P j x)^2 ≠ 0 ↔ _
    rw [normalized]
    exact ⟨fun h z => h (by rw [z]; simp),fun h =>
      pow_ne_zero _ (mul_ne_zero h (inv_ne_zero (Real.sqrt_pos.mpr (pos x)).ne'))⟩
  have sameBody (j : κ) : tsupport (mask j) = tsupport (bump j) :=
    congrArg closure (show Function.support (mask j) = Function.support (bump j) from
      Set.ext (same j))
  have one (j : κ) (x : M) (hx : x ∈ (e j).source)
      (hd : dist (e j x) (center j) ≤ 2*(u:ℝ)) : bump j x = 1 :=
    materialPhysicalBump_one (e j) (center j) u hx hd
  refine ⟨fun j => (materialSquarePartition_tsupport P j).symm.trans (sameBody j),
    sameBody,one,?_,?_⟩
  · intro j x hx hd
    change (K:ℝ)⁻¹ ≤ (materialSquareAmplitude P j x)^2
    rw [normalized,one j x hx hd,one_mul,inv_pow,Real.sq_sqrt (pos x).le]
    simpa only [one_div] using one_div_le_one_div_of_le (pos x) (upper x)
  intro j
  have body : Function.support (materialChartPart (e j) (mask j)) =
      ball (center j) (4*(u:ℝ)) := by
    rw [←materialScaledBump_support (center j) u,←materialPhysicalBump_chart (e j) (center j) u (buffer j)]
    ext z
    change materialChartPart (e j) (mask j) z ≠ 0 ↔ materialChartPart (e j) (bump j) z ≠ 0
    by_cases hz : z ∈ (e j).target
    · rw [materialChartPart_on_target _ _ hz,materialChartPart_on_target _ _ hz]
      exact same j ((e j).symm z)
    · simp [materialChartPart,hz]
  refine ⟨body,?_⟩
  rw [tsupport,body,closure_ball (center j) (mul_pos (by norm_num : (0:ℝ)<4) u.property).ne']

#print axioms registered_partition_regions
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
