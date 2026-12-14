import CriticalEmbedding.Feedback.SpatialOccupiedPalette
import CriticalEmbedding.Feedback.SpatialRadialComponents

/-! Fund an entire material partition palette on the same calibrated
row used by the first fields. A finite union uses the physical overlap
once. The polar and angular factors enter through the original seed. -/

noncomputable section
open Set Metric Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal BigOperators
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

/-- This is the tag budget before electing the reserve and the kernel.
Only first fields touching one receiver need a tag. -/
def SamplingPrices.forOccupiedRooms (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas) (rim : MaterialPhaseCollar atlas win.window)
    (p : SamplingPrices Test) (tags : ℕ) :
    SamplingPrices Test :=
  { p with
    multiplicity := max p.multiplicity ((Fintype.card idx*2^n)*(rim.roomFactor*tags)) }

/-- Union of the real cell palettes at the physical point. This
includes letters only present elsewhere in a room whose partition
support touches the point. The coefficient is the one already in
the seed and the exponent is unchanged. -/
theorem SamplingEntry.rooms_from_occupied
    (entry : SamplingEntry (q:=q) j dual basis ag geometry collar orders loss price minimum rawFee metric r plan)
    (site : MixedPhysicalSite Key idx n M)
    (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3} {Cut : Type*} [Fintype Cut]
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (room : Cut → Set M)
    (first : ∀ c, G.palette c ⊆ U.occupiedLetters (room c))
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card idx*2^n)
    (tags : ℕ) (funded : (Fintype.card idx*2^n)*tags ≤ (price r).multiplicity) :
    let P := samplingAt (q:=q) j dual basis ag geometry plan r
    let count := (plan.seed r).primaryCount
    cover.countRate = count.coefficient →
    (cover.loss:ℝ) = (count.loss:ℝ)*(P.β+P.η) →
    (∀ c, (tsupport (G.partition c)).Nonempty →
      ((U.occupiedModes (room c)).card:ℝ) ≤
        ((tags*(price r).nodes:ℕ):ℝ)*(2*(2*site.amplitude^(-(P.β+P.β)))+5)^n) →
    RegisteredGridSpectrum.roomPaletteBound site phase wave G cover := by
  classical
  intro P count many size occupied x
  let cells := G.partition.fintsupport x
  let alphabet := cells.biUnion G.palette
  refine ⟨alphabet,?_,fun c hc ↦ Finset.subset_biUnion_of_mem G.palette
    ((G.partition.mem_fintsupport_iff _ _).mpr hc)⟩
  let rad := (2*(2*site.amplitude^(-(P.β+P.β)))+5)^n
  have amp := site.positive
  have nr : 0 ≤ rad := by unfold rad; positivity
  have each (c) (hc : c ∈ cells) :
      ((G.palette c).card:ℝ) ≤ ((tags*(price r).nodes:ℕ):ℝ)*rad := by
    have small := U.occupiedLetters_bound cover.hasLetterOrder (room c)
    rw [Nat.mul_one] at small
    exact (Nat.cast_le.mpr ((Finset.card_le_card (first c)).trans small)).trans
      (occupied c ⟨x,(G.partition.mem_fintsupport_iff _ _).mp hc⟩)
  have budget : cells.card*(tags*(price r).nodes) ≤ (price r).multiplicity*(price r).nodes := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right tags (overlap x)).trans funded)
  have cost : (alphabet.card:ℝ) ≤ (((price r).multiplicity*(price r).nodes:ℕ):ℝ)*rad := by
    calc
      _ ≤ ∑ c ∈ cells, ((G.palette c).card:ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ cells, ((tags*(price r).nodes:ℕ):ℝ)*rad := Finset.sum_le_sum each
      _ = ((cells.card*(tags*(price r).nodes):ℕ):ℝ)*rad := by
        simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr budget) nr
  obtain ⟨_,_,_,_,_,seed,_⟩ := entry
  have calibrated : count = samplingGridCountRate n ((price r).multiplicity*(price r).nodes)
      2 (loss r).dimension (loss r).exponent :=
    congrArg NativeGridSeedCosts.primaryCount seed
  have bought := samplingGridCountRate_original_count P ((price r).multiplicity*(price r).nodes)
    2 (loss r).dimension (loss r).exponent alphabet site.positive site.small
    (δ:=1) zero_le_one (by simp only [NNReal.coe_ofNat]; exact cost)
  rw [many,size,calibrated]
  simpa only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one,neg_mul] using! bought.bound

#print axioms SamplingPrices.forOccupiedRooms
#print axioms SamplingEntry.rooms_from_occupied

variable (site : MixedPhysicalSite Key idx n M)
  (rim : MaterialPhaseCollar site.atlas site.window)

/-- Inherit only numerical radius inequalities from the common
comparison mesh. Use the actual coarse Gaussian spacing in both. -/
theorem SamplingEntry.radial_room_radii
    {blocks : ℕ → TransferBlock}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
    {Fstar : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ}
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale blocks g Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (blocks r).ε = blockExponent r/2048) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let b := site.nativeRadialMesh r
    SamplingEntry (q:=q) j dual basis site.atlas win rim orders loss price minimum rawFee metric r plan →
    site.amplitude ≤ fundedCap (q:=q) j dual basis site.atlas win rim plan r →
    2*materialGridRadius n b ≤ site.atlas.radius ∧ 2*materialGridRadius n b ≤ rim.radius := by
  intro win b entry tiny
  obtain ⟨_,_,_,_,_,_,_,_,_,_,limits⟩ := entry
  have fit := (limits site.amplitude site.positive tiny).2.2.1
  rw [same] at fit tiny
  obtain ⟨wide,_,_,radius,collared,bands,_⟩ := exists_funded_mesh
    (q:=q) j dual basis site.atlas win rim plan std exp tiny fit
  have le : (b:ℝ) ≤ (wide:ℝ) := by
    change Real.sqrt (site.amplitude^blockExponent r) ≤ _
    rw [same]
    exact bands _ (Or.inl rfl)
  have span : 2*materialGridRadius n b ≤ 2*materialGridRadius n wide :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le
      (add_nonneg (Real.sqrt_nonneg _) zero_le_one)) (by norm_num)
  exact ⟨span.trans radius,span.trans collared⟩

#print axioms SamplingEntry.radial_room_radii

/-- Calibrate the genuine physical grid partition on its own freshly
truncated box. The alphabet at each cell is exactly the set of labels
of occupied primary modes. Each returned cell uses that same chart,
partition and index, also when it is empty. -/
theorem SamplingEntry.radial_primary_rooms
    (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U : MixedPhysicalWeight Key n M}
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (o : idx → CriticalEmbedding.E n) (box : Finset (Fin n → ℤ))
    (stencil : ∀ c z, z ∈ tsupport (site.atlas.part c) →
      gridCardinalStencil (nativeChart (site.chart c) (o c) (site.nativeRadialMesh r) z) ⊆ box)
    {Tag : Type*} {tags : ℕ} (tag : Fin U.weight.count → Tag)
    (slot : Fin U.weight.count → Fin (price r).nodes)
    (index : Fin U.weight.count → Fin n → ℤ)
    (unique : Injective (fun a ↦ ((tag a,slot a),index a)))
    (owner : Tag → idx) (home : ∀ a, cover.source a = owner (tag a))
    (origin : Tag → CriticalEmbedding.E n) (mesh : Tag → Pos)
    (width : Fin U.weight.count → Pos) (y : Fin U.weight.count → ℝ)
    (χ : Fin U.weight.count → CriticalEmbedding.E n → ℝ)
    (support : ∀ a, ∀ z ∈ tsupport (χ a), ∀ k, |z k| ≤ 2)
    (carried : ∀ a, (site.chart (cover.source a)).symm '' cover.body a ⊆ site.window (cover.source a))
    (target : ∀ a, cover.body a ⊆ (site.chart (cover.source a)).target)
    (funded : (Fintype.card idx*2^n)*(rim.roomFactor*tags) ≤ (price r).multiplicity) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let P := samplingAt (q:=q) j dual basis site.atlas win plan r
    let count := (plan.seed r).primaryCount
    let L := site.withMaterialPhases phase wave
    let b := site.nativeRadialMesh r
    let cuts := (Finset.univ ×ˢ box : Finset (idx × (Fin n → ℤ)))
    let part := physicalGridPartition site.atlas site.center site.scale o b box stencil
    let room := fun c : cuts ↦ tsupport (part c)
    let window := fun c : cuts ↦ (site.chart c.val.1).symm ''
      closedBall (nativeGridCenter (o c.val.1) b c.val.2) (materialGridRadius n b)
    SamplingEntry (q:=q) j dual basis site.atlas win rim orders loss price minimum rawFee metric r plan →
    2*materialGridRadius n b ≤ site.atlas.radius → 2*materialGridRadius n b ≤ rim.radius →
    cover.countRate = count.coefficient → (cover.loss:ℝ) = (count.loss:ℝ)*(P.β+P.η) →
    (∀ a, y a ≤ blockExponent r+2*P.β) →
    (∀ a, (width a:ℝ) = Real.sqrt (site.amplitude^(y a))) →
    (∀ a, (mesh (tag a):ℝ) = (width a:ℝ)*site.amplitude^P.β) →
    (∀ a, cover.body a ⊆ primaryCutoffBody (fun z ↦ χ a (site.amplitude^P.β • z))
      (nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) (width a)) →
    (∀ c : cuts, (room c).Nonempty → ∃ labels : Finset Tag, labels.card ≤ tags ∧
      ∀ a ∈ U.occupiedModes (room c), tag a ∈ labels) →
    ∃ G : RegisteredGridSpectrum L U U U 0 cuts,
      G.partition = part ∧ G.origin = (fun c ↦ c.val.1) ∧
      Injective (fun c : cuts ↦ (G.origin c,c.val.2)) ∧
      (∀ c, G.palette c = U.occupiedLetters (room c)) ∧
      (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o b c.val.1 c.val.2) ∧
      (∀ c, room c ⊆ window c) ∧
      (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card idx*2^n) ∧
      (∀ c, (room c).Nonempty →
        ((U.occupiedModes (room c)).card:ℝ) ≤
          ((rim.roomFactor*tags*(price r).nodes:ℕ):ℝ)*(2*(2*site.amplitude^(-(P.β+P.β)))+5)^n) ∧
      RegisteredGridSpectrum.roomPaletteBound site phase wave G cover := by
  classical
  intro win P count L b cuts part room window entry radius fit many size band atWidth grid placed groups
  have partition := physicalGridPartition_spec site.atlas site.center site.scale o b box stencil
  have inside (c : cuts) : room c ⊆ (L.chart c.val.1).source :=
    (partition.2.2.2 c).trans (site.atlas.subordinate _)
  let G := RegisteredGridSpectrum.on_rooms L U U U 0 cover.hasLetterOrder (fun h ↦ by omega)
    (fun h ↦ by omega) (fun c : cuts ↦ c.val.1) part inside
  have spec := RegisteredGridSpectrum.on_rooms_spec L U U U 0 cover.hasLetterOrder
    (fun h ↦ by omega) (fun h ↦ by omega) (fun c : cuts ↦ c.val.1) part inside
  have first (c : cuts) : G.palette c = U.occupiedLetters (room c) := by
    simpa [occupiedFeedbackPalette] using! (spec.2.2 c).2
  have sub (c : cuts) : room c ⊆ window c := by
    have inv := physicalGridSourceBody_inverse_image site o b c.val.1 c.val.2
    change tsupport (physicalGridMask site.atlas site.center site.scale o b c.val.1 c.val.2) ⊆ _
    rw [← inv]
    exact Set.image_mono ((physicalGridSourceBody_ball site o b c.val.1 c.val.2).trans ball_subset_closedBall)
  have occupied (c) (present : (room c).Nonempty) : ((U.occupiedModes (room c)).card:ℝ) ≤
      ((rim.roomFactor*tags*(price r).nodes:ℕ):ℝ)*(2*(2*site.amplitude^(-(P.β+P.β)))+5)^n := by
    obtain ⟨labels,amount,hit⟩ := groups c present
    have active : (physicalGridSourceBody site.atlas site.center site.scale o b c.val.1 c.val.2).Nonempty :=
      present.image (site.chart c.val.1)
    exact cover.radial_occupied rim P carried target tag slot index unique owner home origin mesh width y
      band atWidth grid χ support placed b rfl fit c.val.1 _ (physicalGrid_closedBall_observed site
        o b c.val.1 c.val.2 active radius) (room c) (sub c) labels amount hit
  refine ⟨G,rfl,rfl,?_,first,fun _ ↦ rfl,sub,partition.2.2.1,occupied,?_⟩
  · intro c d eq
    exact Subtype.ext (show c.val = d.val from eq)
  refine SamplingEntry.rooms_from_occupied (q:=q) j dual basis site.atlas win rim entry
    site phase wave G cover room (fun c ↦ by rw [first c]) partition.2.2.1
    (rim.roomFactor*tags) funded many size occupied


#print axioms SamplingEntry.radial_primary_rooms
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
