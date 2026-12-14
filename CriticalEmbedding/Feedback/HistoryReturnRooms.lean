import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! # The three occupied spectra on one fixed physical grid

Each earlier field is allowed to fill the receiving ball of its own
slot. Read the letters of the current cell from the original sampled
modes after at most two such enlargements. This needs no locality of
the solve on the nonzero set of the folded forcing.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Endpoint Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Reg n M

theorem history_occupied_reach {C : Type*} (U V Z : Weight) (i : Fin 3)
    (room W : C → Set M)
    (second : 1 ≤ i.val → V.carriedByRooms W (fun c => U.occupiedLetters (room c)))
    (third : 2 ≤ i.val → Z.carriedByRooms W
      (fun c => U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)))
    (B : Set M) :
    occupiedFeedbackPalette U V Z i B ⊆
      U.occupiedLetters (returnSourceRegion room W (returnSourceRegion room W B)) := by
  by_cases ht : 2 ≤ i.val
  · exact occupiedFeedbackPalette_pullback U V Z room W W (second (by omega)) (third ht) B i
  have inc : B ⊆ returnSourceRegion room W B := Set.subset_union_left
  unfold occupiedFeedbackPalette
  rw [if_neg ht,Finset.union_empty]
  by_cases hs : 1 ≤ i.val
  · rw [if_pos hs]
    exact (Finset.union_subset_union (U.occupiedLetters_mono inc)
      (V.occupiedLetters_mono inc)).trans
        (occupiedThirdPalette_pullback U V room W (second hs) _)
  · rw [if_neg hs,Finset.union_empty]
    exact U.occupiedLetters_mono (fun _ h => Or.inl (inc h))

#print axioms history_occupied_reach

variable (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (origin : L → CriticalEmbedding.E n)
    (mesh : {s : ℝ // 0 < s})
    (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (site.atlas.part i) →
      gridCardinalStencil (nativeChart (site.chart i) (origin i) mesh x) ⊆ box)
    (U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin 3) (cover : MixedPrimaryCover site U)
    (second : 1 ≤ i.val → V.hasLetterOrder 2)
    (third : 2 ≤ i.val → Z.hasLetterOrder 3)

local notation "Cuts" => (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
local notation "owner" => (fun c : Cuts => c.val.1)
local notation "part" => physicalGridPartition site.atlas site.center site.scale origin mesh box enough
local notation "room" => (fun c : Cuts => tsupport (part c))

def historyReceiver (o : L) (m : Fin n → ℤ) : Set M :=
  (site.chart o).source ∩ (site.chart o) ⁻¹' closedBall
    (nativeGridCenter (origin o) mesh m) (materialGridRadius n mesh)

local notation "windows" => (fun c : Cuts => historyReceiver site origin mesh c.val.1 c.val.2)

theorem history_return_inside (c : Cuts) :
    room c ⊆ tsupport (site.atlas.part (owner c)) ∧
    room c ⊆ windows c := by
  have held := physicalGridMask_tsupport site.atlas site.center site.scale origin mesh (owner c) c.val.2
  refine ⟨held,?_⟩
  intro x hx
  exact ⟨site.atlas.subordinate _ (held hx),ball_subset_closedBall
    (physicalGridSourceBody_ball site origin mesh (owner c) c.val.2 ⟨x,hx,rfl⟩)⟩

def historyReturnSpectrum : RegisteredGridSpectrum site U V Z i Cuts :=
  RegisteredGridSpectrum.on_rooms site U V Z i cover.hasLetterOrder second third owner part
    (fun c x hx => ((history_return_inside site origin mesh box enough c).2 hx).1)

theorem history_return_rooms :
    let G := historyReturnSpectrum site origin mesh box enough U V Z i cover second third
    Injective (fun c : Cuts => (G.origin c,c.val.2)) ∧
    (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card L*2^n) ∧
    ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c) ∧
      G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) c.val.2 ∧
      (G.partition c : M → ℝ) =
        physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) c.val.2 ∧
      G.palette c = occupiedFeedbackPalette U V Z i (room c) := by
  intro G
  have spec := RegisteredGridSpectrum.on_rooms_spec site U V Z i cover.hasLetterOrder second third
    owner part (fun c x hx => ((history_return_inside site origin mesh box enough c).2 hx).1)
  exact ⟨fun _ _ h => Subtype.ext h,
    (physicalGridPartition_spec site.atlas site.center site.scale origin mesh box enough).2.2.1,
    fun c => ⟨rfl,rfl,rfl,(spec.2.2 c).2⟩⟩

theorem history_return_ancestry
    (Vheld : 1 ≤ i.val → V.carriedByRooms windows (fun c => U.occupiedLetters (room c)))
    (Zheld : 2 ≤ i.val → Z.carriedByRooms windows
      (fun c => U.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) :
    let G := historyReturnSpectrum site origin mesh box enough U V Z i cover second third
    ∀ c, ∀ l ∈ G.palette c, ∃ a, cover.primary a = l ∧
      ∃ y ∈ returnSourceRegion room windows (returnSourceRegion room windows (room c)),
        y ∈ (site.chart (cover.source a)).symm '' cover.body a := by
  intro G c l hl
  have palette : G.palette c = occupiedFeedbackPalette U V Z i (room c) :=
    ((history_return_rooms site origin mesh box enough U V Z i cover second third).2.2 c).2.2.2
  rw [palette] at hl
  have hit := history_occupied_reach U V Z i room windows Vheld Zheld (room c) hl
  obtain ⟨a,ha,letter⟩ := Finset.mem_biUnion.mp hit
  obtain ⟨_,y,hy,active⟩ := Finset.mem_filter.mp ha
  refine ⟨a,?_,y,hy,active.elim (fun h => cover.realBody a h) (fun h => cover.imagBody a h)⟩
  by_contra wrong
  have nz := Finsupp.mem_support_iff.mp letter
  rcases cover.label a with eq | eq <;> simp [eq,Finsupp.single_apply,wrong,Ne.symm wrong] at nz

#print axioms historyReceiver
#print axioms history_return_inside
#print axioms historyReturnSpectrum
#print axioms history_return_rooms
#print axioms history_return_ancestry

end CriticalEmbedding.Feedback.PhysicalBand
