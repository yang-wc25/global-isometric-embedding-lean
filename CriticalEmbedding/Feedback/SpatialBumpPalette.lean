import CriticalEmbedding.Feedback.SpatialRoomNeighbors
import CriticalEmbedding.Feedback.SpatialBumpTags
import CriticalEmbedding.Feedback.SpatialPaletteTariff

/-! Pay the original square amplitudes on closed supports. Both the
direct count at an observation and the alphabet of its entire solving
room use one elected primary coefficient and the original two widths. -/

noncomputable section
open Set Metric Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology Classical NNReal BigOperators
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

universe u
local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)

variable {Test idx S F J : Type*} {M : Type u} {n q : ℕ} [Fintype Test]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {price : ℕ → SamplingPrices Test}
  {minimum : ℕ → ℝ} {rawFee : ℕ → Pos} {metric : Pos} {r : ℕ} {plan : SpatialGridPriceBook}

def SamplingPrices.forPhysicalBumps (ag : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry ag) (rim : MaterialPhaseCollar ag win.window)
    (p : SamplingPrices Test) (overlap sheets : ℕ) : SamplingPrices Test :=
  let localPrice := {p with multiplicity := max p.multiplicity (overlap*sheets)}
  let tags := rim.exists_bump_tags.choose*overlap*sheets
  let one := localPrice.forOccupiedRooms ag win rim tags
  let repeatCount := (1+receiverNeighbors ag)^2*(rim.roomFactor*tags)
  {one with multiplicity := max one.multiplicity ((Fintype.card idx*2^n)*repeatCount)}

theorem SamplingPrices.bump_price (ag : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry ag) (rim : MaterialPhaseCollar ag win.window)
    (p : SamplingPrices Test) (overlap sheets : ℕ) :
    let offer := p.forPhysicalBumps ag win rim overlap sheets
    overlap*sheets ≤ offer.multiplicity ∧
    (Fintype.card idx*2^n)*(rim.roomFactor*(rim.exists_bump_tags.choose*overlap*sheets)) ≤
      offer.multiplicity ∧
    (Fintype.card idx*2^n)*((1+receiverNeighbors ag)^2*
      (rim.roomFactor*(rim.exists_bump_tags.choose*overlap*sheets))) ≤ offer.multiplicity := by
  intro offer
  exact ⟨((le_max_right p.multiplicity _).trans (le_max_left _ _)).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),le_max_right _ _⟩

#print axioms SamplingPrices.bump_price

variable (site : MixedPhysicalSite Key idx n M)
  (rim : MaterialPhaseCollar site.atlas site.window) {Room : Type u} [Fintype Room]
  {U : MixedPhysicalWeight Key n M} {overlap sheets : ℕ}

/-- Consume the original support statement of the physical square
amplitude. Only the sampled fields meeting this room are assigned
labels. This also covers zeros in either quadrature. -/
theorem physical_bump_room_labels
    (owner : Room → idx) (point : Room → CriticalEmbedding.E n) (w : Pos)
    (buffer : ∀ a, closedBall (point a) (4*(w:ℝ)) ⊆ (site.chart (owner a)).target)
    (room : Fin U.weight.count → Room) (sheet : Fin U.weight.count → Fin sheets)
    (b : Pos) (width : (b:ℝ) ≤ w) (fit : 2*materialGridRadius n b ≤ rim.radius)
    (i : idx) (center : CriticalEmbedding.E n)
    (obs : closedBall center (materialGridRadius n b) ⊆ site.obs i)
    (region : Set M)
    (inside : region ⊆ (site.chart i).symm '' closedBall center (materialGridRadius n b)) :
    let bump := fun a ↦ materialPhysicalBump (site.chart (owner a)) (point a) w
    (∀ p, (Finset.univ.filter (fun a ↦ p ∈ tsupport (bump a))).card ≤ overlap) →
    (∀ a, tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a) ⊆
      site.window (owner (room a)) ∩ tsupport (bump (room a))) →
    ∃ labels : Finset (Room × Fin sheets),
      labels.card ≤ rim.exists_bump_tags.choose*overlap*sheets ∧
      ∀ a ∈ U.occupiedModes region, (room a,sheet a) ∈ labels := by
  intro bump paid carried
  let active := (U.occupiedModes region).image room
  have small : active.card ≤ rim.exists_bump_tags.choose*overlap := by
    apply rim.exists_bump_tags.choose_spec site.center site.scale site.smallScale owner point w
      buffer overlap paid b width fit i center obs active
    intro c hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨_,x,hx,live⟩ := Finset.mem_filter.mp ha
    obtain ⟨z,hz,eq⟩ := inside hx
    exact ⟨z,hz,eq.symm ▸ carried a live⟩
  refine ⟨active ×ˢ (Finset.univ : Finset (Fin sheets)),?_,?_⟩
  · rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right sheets small
  · intro a ha
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha,Finset.mem_univ _⟩

#print axioms physical_bump_room_labels

/-- Build the cover and the real quadratic spectrum together. No
estimate on a subsequently elected label set occurs among the inputs.
All centers, phases and quadrature fields are those of the same row. -/
theorem SamplingEntry.charged_radial_rooms
    (phase : Key → M → ℝ) (wave : Key → ℝ)
    (src : Fin U.weight.count → FixedGaussianMaterial site) (coeff : Fin U.weight.count → ℝ)
    (part : Room → M → ℝ) (owner : Room → idx)
    (point : Room → CriticalEmbedding.E n) (w : Pos)
    (buffer : ∀ a, closedBall (point a) (4*(w:ℝ)) ⊆ (site.chart (owner a)).target)
    (room : Fin U.weight.count → Room) (sheet : Fin U.weight.count → Fin sheets)
    (slot : Fin U.weight.count → Fin (price r).nodes) (index : Fin U.weight.count → Fin n → ℤ)
    (unique : Injective (fun a ↦ (room a,(sheet a).val,(slot a).val,index a)))
    (home : ∀ a, (src a).source = owner (room a))
    (step : Pos) (fixed : ∀ a, (src a).center = nativeGridCenter (0:CriticalEmbedding.E n) step (index a))
    (χ : Fin U.weight.count → CriticalEmbedding.E n → ℝ)
    (supp : ∀ a, tsupport (χ a) ⊆ closedBall (0:CriticalEmbedding.E n) 2)
    (label : ∀ a, U.label a = Finsupp.single (.inl a.val) 1)
    (o : idx → CriticalEmbedding.E n) (box : Finset (Fin n → ℤ))
    (stencil : ∀ c z, z ∈ tsupport (site.atlas.part c) →
      gridCardinalStencil (nativeChart (site.chart c) (o c) (site.nativeRadialMesh r) z) ⊆ box)
    (covered : overlap*sheets ≤ (price r).multiplicity)
    (funded : (Fintype.card idx*2^n)*(rim.roomFactor*(rim.exists_bump_tags.choose*overlap*sheets)) ≤
      (price r).multiplicity) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let P := samplingAt (q:=q) j dual basis site.atlas win plan r
    let count := (plan.seed r).primaryCount
    let bump := fun a ↦ materialPhysicalBump (site.chart (owner a)) (point a) w
    let L := site.withMaterialPhases phase wave
    let b := site.nativeRadialMesh r
    let cuts := (Finset.univ ×ˢ box : Finset (idx × (Fin n → ℤ)))
    let partition := physicalGridPartition site.atlas site.center site.scale o b box stencil
    let patch := fun c : cuts ↦ tsupport (partition c)
    let window := fun c : cuts ↦ (site.chart c.val.1).symm ''
      closedBall (nativeGridCenter (o c.val.1) b c.val.2) (materialGridRadius n b)
    SamplingEntry (q:=q) j dual basis site.atlas win rim orders loss price minimum rawFee metric r plan →
    2*materialGridRadius n b ≤ site.atlas.radius → 2*materialGridRadius n b ≤ rim.radius →
    (b:ℝ) ≤ w →
    (∀ x, (Finset.univ.filter (fun a ↦ x ∈ tsupport (bump a))).card ≤ overlap) →
    (∀ i x, part i x = bump i x * (Real.sqrt (∑ j, (bump j x)^2))⁻¹) →
    (∀ a, ((src a).width:ℝ) = Real.sqrt (site.amplitude^(blockExponent r+2*P.β))) →
    (∀ a, (step:ℝ) = ((src a).width:ℝ)*site.amplitude^P.β) →
    (∀ a, (src a).body ⊆
      primaryCutoffBody (fun z ↦ χ a (site.amplitude^P.β • z)) (src a).center (src a).width ∩
        (site.chart (owner (room a))).symm ⁻¹' tsupport (part (room a))) →
    (∀ a, U.weight.realField a = coeff a • (src a).onManifold (src a).nativeReal) →
    (∀ a, U.weight.imagField a = coeff a • (src a).onManifold (src a).nativeImag) →
    ∃ (cover : MixedPrimaryCover L U) (G : RegisteredGridSpectrum L U U U 0 cuts),
      cover.source = (fun a ↦ (src a).source) ∧ cover.body = (fun a ↦ (src a).body) ∧
      cover.primary = (fun a ↦ Sum.inl a.val) ∧ cover.countRate = count.coefficient ∧
      (cover.loss:ℝ) = (count.loss:ℝ)*(P.β+P.η) ∧
      (∀ i z, ((activeIntegerPacketModes site.chart cover.source cover.body i z).card:ℝ) ≤
        ((price r).multiplicity*(price r).nodes:ℕ)*(2*(2*site.amplitude^(-(P.β+P.β)))+5)^n) ∧
      G.partition = partition ∧ G.origin = (fun c ↦ c.val.1) ∧
      Injective (fun c : cuts ↦ (G.origin c,c.val.2)) ∧
      (∀ c, G.palette c = U.occupiedLetters (patch c)) ∧
      (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o b c.val.1 c.val.2) ∧
      (∀ c, patch c ⊆ window c) ∧
      (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card idx*2^n) ∧
      (∀ c, (patch c).Nonempty →
        ((U.occupiedModes (patch c)).card:ℝ) ≤
          ((rim.roomFactor*(rim.exists_bump_tags.choose*overlap*sheets)*(price r).nodes:ℕ):ℝ)*
            (2*(2*site.amplitude^(-(P.β+P.β)))+5)^n) ∧
      RegisteredGridSpectrum.roomPaletteBound site phase wave G cover := by
  intro win P count bump L b cuts partition patch window entry radius fit width
    paid square wide grid charged re im
  have support (i) : tsupport (part i) ⊆ tsupport (bump i) := by
    apply closure_mono
    intro x hx
    change part i x ≠ 0 at hx
    change bump i x ≠ 0
    intro vanish
    exact hx (by rw [square,vanish,zero_mul])
  have bounded (x : M) : (Finset.univ.filter (fun i ↦ x ∈ tsupport (part i))).card ≤ overlap := by
    refine (Finset.card_le_card ?_).trans (paid x)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,support i (Finset.mem_filter.mp hi).2⟩
  let tags (x : M) := (Finset.univ.filter (fun a ↦ x ∈ tsupport (part a))) ×ˢ
    (Finset.univ : Finset (Fin sheets))
  have size (x : M) : (tags x).card ≤ (price r).multiplicity := by
    unfold tags
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
    exact (Nat.mul_le_mul_right sheets (bounded x)).trans covered
  have located (a) : (src a).chart.symm '' (src a).body ⊆ tsupport (part (room a)) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [FixedGaussianMaterial.chart,home]
    exact (charged a hz).2
  have visible (a) (x) (hx : x ∈ (src a).chart.symm '' (src a).body) : (room a,sheet a) ∈ tags x :=
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,located a hx⟩,Finset.mem_univ _⟩
  have realBody (a) : tsupport (U.weight.realField a) ⊆ (src a).chart.symm '' (src a).body := by
    rw [re a]
    exact (tsupport_smul_subset_right (fun _ : M ↦ coeff a) _).trans (src a).real_spec.2.1
  have imagBody (a) : tsupport (U.weight.imagField a) ⊆ (src a).chart.symm '' (src a).body := by
    rw [im a]
    exact (tsupport_smul_subset_right (fun _ : M ↦ coeff a) _).trans (src a).imag_spec.2.1
  have distinct : Injective (fun a ↦ (((room a,sheet a),slot a),index a)) := by
    intro a d eq
    apply unique
    exact congrArg (fun p : ((Room × Fin sheets) × Fin (price r).nodes) × (Fin n → ℤ) ↦
      (p.1.1.1,p.1.1.2.val,p.1.2.val,p.2)) eq
  have cutoff (a) (z) (hz : z ∈ tsupport (χ a)) (k) : |z k| ≤ 2 := by
    exact (PiLp.norm_apply_le z k).trans
      (by simpa only [mem_closedBall,dist_zero_right] using supp a hz)
  have aligned (a) : (src a).body ⊆ primaryCutoffBody (fun z ↦ χ a (site.amplitude^P.β • z))
      (nativeGridCenter (0:CriticalEmbedding.E n) step (index a)) (src a).width := by
    rw [← fixed a]
    exact (charged a).trans inter_subset_left
  obtain ⟨cover,hs,hb,hp,hc,hl⟩ := SamplingEntry.calibrated_cover (q:=q)
    j dual basis site.atlas win rim entry L U (fun a ↦ (src a).source) (fun a ↦ (src a).body)
    (fun a ↦ Sum.inl a.val) (fun a ↦ (src a).closedBody) realBody imagBody (fun a ↦ Or.inl (label a))
    (fun a ↦ (room a,sheet a)) slot index distinct (fun p ↦ owner p.1) home
    (fun _ ↦ 0) (fun _ ↦ step) (fun a ↦ (src a).width) χ cutoff (fun a ↦ (src a).target)
    tags size visible grid aligned
  have placed (a) : cover.body a ⊆ primaryCutoffBody (fun z ↦ χ a (site.amplitude^P.β • z))
      (nativeGridCenter (0:CriticalEmbedding.E n) step (index a)) (src a).width := by
    rw [hb]
    exact aligned a
  have carried (a) : (site.chart (cover.source a)).symm '' cover.body a ⊆ site.window (cover.source a) := by
    rw [hs,hb]
    exact (src a).window
  have target (a) : cover.body a ⊆ (site.chart (cover.source a)).target := by
    rw [hs,hb]
    exact (src a).target
  have named (a) : cover.source a = owner (room a) := by rw [hs]; exact home a
  have installed (a) : tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a) ⊆
      site.window (owner (room a)) ∩ tsupport (bump (room a)) := by
    have localBody : tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a) ⊆
        (site.chart (cover.source a)).symm '' cover.body a :=
      union_subset (cover.realBody a) (cover.imagBody a)
    refine localBody.trans (subset_inter ?_ ?_)
    · rw [← named a]
      exact carried a
    · rw [hs,hb]
      exact (located a).trans (support _)
  have groups (c : cuts) (present : (patch c).Nonempty) :
      ∃ labels : Finset (Room × Fin sheets), labels.card ≤ rim.exists_bump_tags.choose*overlap*sheets ∧
        ∀ a ∈ U.occupiedModes (patch c), (room a,sheet a) ∈ labels := by
    have hit : (physicalGridSourceBody site.atlas site.center site.scale o b c.val.1 c.val.2).Nonempty :=
      present.image (site.chart c.val.1)
    have sub : patch c ⊆ window c := by
      change tsupport (physicalGridMask site.atlas site.center site.scale o b c.val.1 c.val.2) ⊆ _
      rw [← physicalGridSourceBody_inverse_image site o b c.val.1 c.val.2]
      exact Set.image_mono ((physicalGridSourceBody_ball site o b c.val.1 c.val.2).trans ball_subset_closedBall)
    exact physical_bump_room_labels (U:=U) site rim owner point w buffer room sheet b width fit c.val.1 _
      (physicalGrid_closedBall_observed site o b c.val.1 c.val.2 hit radius) (patch c) sub paid installed
  obtain ⟨G,ready⟩ := SamplingEntry.radial_primary_rooms (q:=q) j dual basis site rim phase wave
    cover o box stencil (fun a ↦ (room a,sheet a)) slot index distinct (fun p ↦ owner p.1) named
    (fun _ ↦ 0) (fun _ ↦ step) (fun a ↦ (src a).width) (fun _ ↦ blockExponent r+2*P.β)
    χ cutoff carried target funded entry radius fit hc hl (fun _ ↦ le_rfl) wide grid placed groups
  refine ⟨cover,G,hs,hb,hp,hc,hl,?_,ready⟩
  intro i z
  rw [hs,hb]
  exact active_at_placed_cutoffs site (fun a ↦ (src a).source) (fun a ↦ (src a).body)
    (fun a ↦ (room a,sheet a)) slot index distinct (fun p ↦ owner p.1) home
    (fun _ ↦ 0) (fun _ ↦ step) (fun a ↦ (src a).width) P.β grid χ cutoff aligned
    (fun a ↦ (src a).target) i z (tags ((site.chart i).symm z)) (size _) (fun a ha ↦ visible a _ ha)

#print axioms SamplingEntry.charged_radial_rooms

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
