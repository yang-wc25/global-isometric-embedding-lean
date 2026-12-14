import CriticalEmbedding.Feedback.SpatialRoomNeighbors
import CriticalEmbedding.Feedback.SpatialPaletteTariff

/-! A letter in a cubic or quartic forcing can come from one or two
expanded returns. Pull both enlargements back through their actual
mesh cells. The counting exponent stays the one paid on the primary
row. Only the multiplicity changes, by an atlas constant. -/

noncomputable section
open Set Metric Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology Classical NNReal BigOperators
namespace CriticalEmbedding.Convergence
open Endpoint Installation Smoothing Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M] [CompactSpace M] [Fintype Cut]

/-- Pull two closed-support contacts through the receiver. A direct
letter may also remain in its original cell in either step. -/
theorem double_room_count (U : MixedPhysicalWeight κ n M)
    (room outer : Cut → Set M) (neighbors : ℕ) (cost : ℝ) (pos : 0 ≤ cost)
    (adjacent : ∀ c, (touchingRooms room outer c).card ≤ neighbors)
    (paid : ∀ c, (room c).Nonempty → ((U.occupiedModes (room c)).card:ℝ) ≤ cost)
    (c : Cut) :
    let B := returnSourceRegion room outer (returnSourceRegion room outer (room c))
    ((U.occupiedModes B).card:ℝ) ≤ (((1+neighbors)^2:ℕ):ℝ)*cost := by
  intro B
  let nextRoom := fun t ↦ ({t} : Finset Cut) ∪ touchingRooms room outer t
  let nearby := (nextRoom c).biUnion nextRoom
  have one (t) : (nextRoom t).card ≤ 1+neighbors :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_singleton _).le (adjacent t))
  have size : nearby.card ≤ (1+neighbors)^2 := by
    calc
      _ ≤ ∑ t ∈ nextRoom c, (nextRoom t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ nextRoom c, (1+neighbors) := Finset.sum_le_sum (fun t _ ↦ one t)
      _ = (nextRoom c).card*(1+neighbors) := by simp
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ (one c)
  have layer (t) {x} (hx : x ∈ returnSourceRegion room outer (room t)) :
      ∃ d ∈ nextRoom t, x ∈ room d := by
    rcases hx with original | ⟨d,here,hit⟩
    · exact ⟨t,Finset.mem_union.mpr (Or.inl (Finset.mem_singleton_self t)),original⟩
    exact ⟨d,Finset.mem_union.mpr (Or.inr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,here⟩,hit⟩)),here⟩
  have both {x} (hx : x ∈ B) : ∃ d ∈ nearby, x ∈ room d := by
    rcases hx with original | ⟨d,here,z,hz,hit⟩
    · obtain ⟨t,ht,atRoom⟩ := layer c original
      exact ⟨t,Finset.mem_biUnion.mpr
        ⟨t,ht,Finset.mem_union.mpr (Or.inl (Finset.mem_singleton_self t))⟩,atRoom⟩
    obtain ⟨t,ht,atRoom⟩ := layer c hz
    obtain ⟨u,hu,inside⟩ := layer t (x:=x) (Or.inr ⟨d,here,z,atRoom,hit⟩)
    exact ⟨u,Finset.mem_biUnion.mpr ⟨t,ht,hu⟩,inside⟩
  let slots := fun d ↦ U.occupiedModes (room d)
  have every : U.occupiedModes B ⊆ nearby.biUnion slots := by
    intro a ha
    obtain ⟨_,x,hx,live⟩ := Finset.mem_filter.mp ha
    obtain ⟨d,hd,atRoom⟩ := both hx
    exact Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,atRoom,live⟩⟩
  have each (d) : ((slots d).card:ℝ) ≤ cost := by
    by_cases h : (room d).Nonempty
    · exact paid d h
    have zero : slots d = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨_,x,hx,_⟩ := Finset.mem_filter.mp ha
      exact h ⟨x,hx⟩
    simpa only [zero,Finset.card_empty,Nat.cast_zero] using pos
  calc
    _ ≤ ∑ d ∈ nearby, ((slots d).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr ((Finset.card_le_card every).trans Finset.card_biUnion_le)
    _ ≤ ∑ _d ∈ nearby, cost := Finset.sum_le_sum (fun d _ ↦ each d)
    _ = (nearby.card:ℝ)*cost := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) pos

#print axioms double_room_count

/-- The chosen forcing palette at every grade reads only primary
letters in the return region. The support assertions are used only
for grades in which the corresponding fields have already occurred. -/
theorem propagated_room_letters (U V Z : MixedPhysicalWeight κ n M) (i : Fin 3)
    (room outer : Cut → Set M)
    (second : 1 ≤ i.val → V.carriedByRooms outer (fun c ↦ U.occupiedLetters (room c)))
    (third : 2 ≤ i.val → Z.carriedByRooms outer (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)))
    (c : Cut) : occupiedFeedbackPalette U V Z i (room c) ⊆
      U.occupiedLetters (returnSourceRegion room outer (returnSourceRegion room outer (room c))) := by
  by_cases hi : 2 ≤ i.val
  · exact occupiedFeedbackPalette_pullback U V Z room outer outer
      (second (by omega)) (third hi) (room c) i
  unfold occupiedFeedbackPalette
  rw [if_neg hi,Finset.union_empty]
  by_cases hj : 1 ≤ i.val
  · rw [if_pos hj]
    intro l hl
    apply occupiedThirdPalette_pullback U V room outer (second hj) (returnSourceRegion room outer (room c))
    exact Finset.union_subset_union (U.occupiedLetters_mono Set.subset_union_left)
      (V.occupiedLetters_mono Set.subset_union_left) hl
  rw [if_neg hj,Finset.union_empty]
  exact U.occupiedLetters_mono (fun _ hx ↦ Or.inl (Or.inl hx))

#print axioms propagated_room_letters
end CriticalEmbedding.Convergence

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook

open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)

variable {Test M idx S F J : Type*} {n q : ℕ} [Fintype Test]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {price : ℕ → SamplingPrices Test}
  {minimum : ℕ → ℝ} {rawFee : ℕ → Pos} {metric : Pos} {r : ℕ} {plan : SpatialGridPriceBook}

/-- Use the prepaid atlas allowance and the recorded number of
primary slots per room to pay either higher-stage spectrum. Positions
at contact use the full closed balls, not just the original masks. -/
theorem SamplingEntry.propagated_room_bound
    (site : MixedPhysicalSite Key idx n M) (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ)
    {Cut : Type*} [Fintype Cut] {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (owner : Cut → idx) (index : Cut → Fin n → ℤ) (unique : Injective (fun c ↦ (owner c,index c)))
    (o : idx → CriticalEmbedding.E n) (tags : ℕ)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card idx*2^n)
    (funded : (Fintype.card idx*2^n)*((1+receiverNeighbors site.atlas)^2*tags) ≤
      (price r).multiplicity) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let P := samplingAt (q:=q) j dual basis site.atlas win plan r
    let count := (plan.seed r).primaryCount
    let b := site.nativeRadialMesh r
    let room := fun c ↦ tsupport (physicalGridMask site.atlas site.center site.scale o b (owner c) (index c))
    let outer := fun c ↦ (site.chart (owner c)).symm ''
      closedBall (nativeGridCenter (o (owner c)) b (index c)) (materialGridRadius n b)
    SamplingEntry (q:=q) j dual basis site.atlas win rim orders loss price minimum rawFee metric r plan →
    2*materialGridRadius n b ≤ site.atlas.radius → site.amplitude ≤ (receiverCap site.atlas r:ℝ) →
    cover.countRate = count.coefficient → (cover.loss:ℝ) = (count.loss:ℝ)*(P.β+P.η) →
    (∀ c, (room c).Nonempty →
      ((U.occupiedModes (room c)).card:ℝ) ≤
        ((tags*(price r).nodes:ℕ):ℝ)*(2*(2*site.amplitude^(-(P.β+P.β)))+5)^n) →
    (1 ≤ i.val → V.carriedByRooms outer (fun c ↦ U.occupiedLetters (room c))) →
    (2 ≤ i.val → Z.carriedByRooms outer (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
    (∀ c, G.palette c ⊆ occupiedFeedbackPalette U V Z i (room c)) →
    RegisteredGridSpectrum.roomPaletteBound site phase wave G cover ∧
    ((∀ c, tsupport (G.partition c) ⊆ room c) →
      ∀ x : M, ((occupiedFeedbackPalette U V Z i {x}).card:ℝ) ≤
        ((price r).multiplicity*(price r).nodes:ℕ)*(2*(2*site.amplitude^(-(P.β+P.β)))+5)^n) := by
  intro win P count b room outer entry fit small many size slots second third source
  let larger := fun c ↦ returnSourceRegion room outer (returnSourceRegion room outer (room c))
  have first (c) : G.palette c ⊆ U.occupiedLetters (larger c) :=
    (source c).trans (propagated_room_letters U V Z i room outer second third c)
  have radius := receiverCap_spec site.atlas r site.positive b rfl small
  have adjacent := touchingRooms_card site owner index unique o b fit radius
  let power := (2*(2*site.amplitude^(-(P.β+P.β)))+5)^n
  let cost := ((tags*(price r).nodes:ℕ):ℝ)*power
  have pos : 0 ≤ cost := by
    have hp := site.positive
    unfold cost power
    positivity
  let budget := (1+receiverNeighbors site.atlas)^2*tags
  have allowance (c) : ((U.occupiedModes (larger c)).card:ℝ) ≤
      ((budget*(price r).nodes:ℕ):ℝ)*power := by
    refine (double_room_count U room outer (receiverNeighbors site.atlas) cost pos adjacent slots c).trans_eq ?_
    unfold cost budget
    rw [← mul_assoc,← Nat.cast_mul,← Nat.mul_assoc]
  refine ⟨SamplingEntry.rooms_from_occupied (q:=q) j dual basis site.atlas win rim entry
    site phase wave G cover larger first overlap budget funded many size (fun c _ ↦ allowance c),?_⟩
  intro actual x
  have sum : ∑ c, G.partition c x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using G.partition.sum_eq_one (mem_univ x)
  have witness : ∃ c, x ∈ tsupport (G.partition c) := by
    by_contra! off
    have zero : ∑ c, G.partition c x = 0 := Finset.sum_eq_zero (fun c _ ↦
      image_eq_zero_of_notMem_tsupport (off c))
    exact zero_ne_one (zero.symm.trans sum)
  obtain ⟨c,hc⟩ := witness
  have present : 0 < (G.partition.fintsupport x).card :=
    Finset.card_pos.mpr ⟨c,(G.partition.mem_fintsupport_iff _ _).mpr hc⟩
  have height : 1 ≤ Fintype.card idx*2^n := Nat.succ_le_of_lt (present.trans_le (overlap x))
  have raw : budget ≤ (price r).multiplicity :=
    (le_mul_of_one_le_left (Nat.zero_le _) height).trans funded
  have incl : ({x} : Set M) ⊆ room c := singleton_subset_iff.mpr (actual c hc)
  have contained : occupiedFeedbackPalette U V Z i {x} ⊆ occupiedFeedbackPalette U V Z i (room c) := by
    unfold occupiedFeedbackPalette
    refine Finset.union_subset_union (Finset.union_subset_union (U.occupiedLetters_mono incl) ?_) ?_
    · split
      · exact V.occupiedLetters_mono incl
      · exact Finset.empty_subset _
    · split
      · exact Z.occupiedLetters_mono incl
      · exact Finset.empty_subset _
  have letters := U.occupiedLetters_bound cover.hasLetterOrder (larger c)
  rw [Nat.mul_one] at letters
  have countAt := Finset.card_le_card (contained.trans
    (propagated_room_letters U V Z i room outer second third c))
  have nonnegative : 0 ≤ power := by
    have hp := site.positive
    unfold power
    positivity
  exact (Nat.cast_le.mpr (countAt.trans letters)).trans ((allowance c).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ raw)) nonnegative))

#print axioms SamplingEntry.propagated_room_bound

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
