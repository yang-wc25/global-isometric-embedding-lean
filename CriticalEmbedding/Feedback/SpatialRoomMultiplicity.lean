import CriticalEmbedding.Feedback.SpatialPrimarySplit
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalPrimaryGridCounts

/-! Count a return on its full mesh ball. Positions from different
patches can meet after leaving the respective partition supports. Each
patch is counted at its own chart and each label at its own palette. -/

noncomputable section
open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "SourceRow" => (Letter →₀ ℤ)
local notation "Pos" => {v : ℝ // 0 < v}

def expandedCellCount (n charts : ℕ) : ℕ :=
  ⌈(charts:ℝ)*(2*(Real.sqrt (n:ℝ)+1)+5)^n⌉₊

/-- Use the lattice and width of the actual new grid, including
its closed boundary. No placement on the old mesh is used. -/
theorem expandedCellCount_bound {n : ℕ} {idx Cut : Type*} [Fintype idx]
    (origin : Cut → idx) (index : Cut → Fin n → ℤ)
    (distinct : Injective (fun c ↦ (origin c,index c)))
    (o point : idx → CriticalEmbedding.E n) (mesh : Pos) (cuts : Finset Cut)
    (hit : ∀ c ∈ cuts, point (origin c) ∈ closedBall
      (nativeGridCenter (o (origin c)) mesh (index c)) (materialGridRadius n mesh)) :
    cuts.card ≤ expandedCellCount n (Fintype.card idx) := by
  let coord := fun t : idx ↦ fun j ↦ ((mesh:ℝ)⁻¹ • (point t - o t)) j
  have size : (cuts.card:ℝ) ≤ (Fintype.card idx:ℝ)*(2*(Real.sqrt (n:ℝ)+1)+5)^n := by
    apply primary_grid_card_of_real_coordinate_bounds cuts origin index distinct coord
      (show 0 ≤ Real.sqrt (n:ℝ)+1 by positivity)
    intro c hc
    apply primaryGrid_coordinate_bound (o (origin c)) (point (origin c)) mesh (index c)
    intro j
    have h := hit c hc
    rw [mem_closedBall,dist_eq_norm,materialGridRadius,mul_comm (Real.sqrt (n:ℝ)+1)] at h
    simpa only [Real.norm_eq_abs] using! (PiLp.norm_apply_le (point (origin c) - nativeGridCenter (o (origin c)) mesh (index c)) j).trans h
  exact Nat.cast_le.mp (size.trans (Nat.le_ceil _))

#print axioms expandedCellCount_bound

namespace RegisteredGridSpectrum

variable {idx M Cut : Type*} {n : ℕ} [Fintype Cut] [DecidableEq Cut]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  {L : MixedPhysicalSite Letter idx n M} {U : MixedPhysicalWeight Letter n M}
  (G : RegisteredGridSpectrum L U U U 0 Cut)

/-- Even a two-letter word on a common ray is a signed sum or
difference from this cell's own selected palette. -/
theorem quadratic_palette_card (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    (c : Cut) : (G.labels c).card ≤ 4*(G.palette c).card^2 := by
  let pairs := G.palette c ×ˢ G.palette c
  let unit := fun l : Letter ↦ (Finsupp.single l 1 : SourceRow)
  let pos := pairs.image (fun p ↦ unit p.1 - unit p.2) ∪ pairs.image (fun p ↦ unit p.1 + unit p.2)
  have size : pos.card ≤ pairs.card + pairs.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have contains : G.labels c ⊆ pos ∪ pos.image Neg.neg := by
    intro row selected
    change row ∈ selectedReturnWordSet (G.palette c) 2 (G.body c)
      (L.forcing U U U 0 (G.origin c)) at selected
    obtain ⟨ne,supp,_,z,_,u,v,read⟩ := selectedReturnWordSet_spec selected
    obtain ⟨s,t,_,_,sign,kind⟩ := sampled_quadratic_pair L U zero named (G.origin c) z u v row ne read
    have actual : (Sum.inl s.val,Sum.inl t.val) ∈ pairs := by
      apply Finset.mem_product.mpr
      rcases kind with ⟨same,eq,_⟩ | ⟨_,both,_⟩
      · subst t
        have one : (Sum.inl s.val : Letter) ∈ row.support := by
          rcases eq with eq | eq <;> rw [eq] <;>
            simp [sampledDoubleRow,Finsupp.mem_support_iff]
        exact ⟨supp one,supp one⟩
      · exact ⟨supp (by rw [both]; simp),supp (by rw [both]; simp)⟩
    rw [named] at sign
    have formed (r : SourceRow)
        (eq : r = sampledPrimaryLabel s - sampledPrimaryLabel t ∨
          r = sampledPrimaryLabel s + sampledPrimaryLabel t) : r ∈ pos := by
      rcases eq with eq | eq
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨_,actual,eq.symm⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_,actual,eq.symm⟩))
    apply Finset.mem_union.mpr
    rcases sign with eq | eq | eq | eq
    · exact Or.inl (formed row (Or.inl eq))
    · exact Or.inl (formed row (Or.inr eq))
    · exact Or.inr (Finset.mem_image.mpr ⟨-row,formed (-row) (Or.inl eq),neg_neg row⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨-row,formed (-row) (Or.inr eq),neg_neg row⟩)
  refine (Finset.card_le_card contains).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add size (Finset.card_image_le.trans size)).trans ?_))
  unfold pairs
  rw [Finset.card_product]
  exact le_of_eq (by ring)

#print axioms quadratic_palette_card

/-- A single integer bound, selected before the observation, counts
the charged words in all the closed balls meeting that observation.
The proof does not require the observer to lie in the original
partition support or in the unmasked source. -/
theorem expanded_quadratic_count (cover : MixedPrimaryCover L U)
    (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    (palettes : ∀ x : M, ∃ P : Finset Letter,
      (P.card:ℝ) ≤ cover.countRate*L.amplitude^(-(cover.loss:ℝ)) ∧
      ∀ t, x ∈ tsupport (G.partition t) → G.palette t ⊆ P)
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (distinct : Injective (fun c ↦ (G.origin c,index c)))
    (A : Finset (Fin G.count)) (x : M)
    (hit : ∀ a ∈ A, let c := mixedGridCell G.labels a
      (tsupport (G.partition c)).Nonempty ∧ L.chart (G.origin c) x ∈ closedBall
        (nativeGridCenter (o (G.origin c)) mesh (index c)) (materialGridRadius n mesh)) :
    let slots := ⌊(cover.countRate:ℝ)*L.amplitude^(-(cover.loss:ℝ))⌋₊
    A.card ≤ expandedCellCount n (Fintype.card idx)*(4*slots^2) := by
  classical
  intro slots
  let cells := A.image (mixedGridCell G.labels)
  have used (c) (hc : c ∈ cells) :
      (tsupport (G.partition c)).Nonempty ∧ L.chart (G.origin c) x ∈ closedBall
        (nativeGridCenter (o (G.origin c)) mesh (index c)) (materialGridRadius n mesh) := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    exact hit a ha
  have many := expandedCellCount_bound G.origin index distinct o (fun b ↦ L.chart b x)
    mesh cells (fun c hc ↦ (used c hc).2)
  let rows := fun c ↦ (G.labels c).image (Prod.mk c)
  let code := fun a ↦ (mixedGridCell G.labels a,mixedGridLabel G.labels a)
  have incl : A.image code ⊆ cells.biUnion rows := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_biUnion.mpr ⟨mixedGridCell G.labels a,Finset.mem_image_of_mem _ ha,
      Finset.mem_image.mpr ⟨mixedGridLabel G.labels a,(mixedGridIndex G.labels a).2.property,rfl⟩⟩
  have size (c) (hc : c ∈ cells) : (rows c).card ≤ 4*slots^2 := by
    obtain ⟨p,hp⟩ := (used c hc).1
    obtain ⟨P,price,sub⟩ := palettes p
    have small : (G.palette c).card ≤ slots := (Finset.card_le_card (sub c hp)).trans (Nat.le_floor price)
    exact Finset.card_image_le.trans ((G.quadratic_palette_card zero named c).trans
      (Nat.mul_le_mul_left _ (pow_le_pow_left₀ (Nat.zero_le _) small _)))
  calc
    A.card = (A.image code).card :=
      (Finset.card_image_of_injective A (mixedGridCell_label_injective G.labels)).symm
    _ ≤ (cells.biUnion rows).card := Finset.card_le_card incl
    _ ≤ ∑ c ∈ cells, (rows c).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ cells, 4*slots^2 := Finset.sum_le_sum size
    _ = cells.card*(4*slots^2) := by simp [Finset.sum_const]
    _ ≤ _ := Nat.mul_le_mul_right _ many

#print axioms expanded_quadratic_count
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
