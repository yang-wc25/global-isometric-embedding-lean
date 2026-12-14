import CriticalEmbedding.Feedback.SpatialRoomExecution

/-! The two exceptional families may produce a different measured
table at each slot. Assemble their actual columns, preserving the
wavelength, principal, two price columns and the designated fields. -/

noncomputable section
open Set Metric Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)
variable {Test : Type*} [Fintype Test]

variable {M idx S F J : Type*} {n q : ℕ} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (win : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag win.window)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test}
  {price : ℕ → SamplingPrices Test} {minimum : ℕ → ℝ} {raw : ℕ → Pos}
  {metric : Pos} {r : ℕ} {plan : SpatialGridPriceBook}

variable {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
  (site : MixedPhysicalSite Key idx n M)
  (rim : MaterialPhaseCollar site.atlas site.window)
  (phase : Key → M → ℝ) (wave : Key → ℝ)
  {U : MixedPhysicalWeight Key n M}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)

/-- Select one table per actual packet. The local table may depend
on the registered cell and the primary slot. The physical fields given
by each local solution are unchanged on all exceptional indices. -/
theorem ModeEntry.quadratic_rooms_of_local_tables
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card idx*2^n)
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (unique : Injective (fun c ↦ (G.origin c,index c)))
    (room : Cut → Set M)
    (lettersInRoom : ∀ c, G.palette c ⊆ U.occupiedLetters (room c))
    (palettes : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (shape : Cut → (Key →₀ ℤ) → MixedIntegerWord Key idx S F n q)
    (request : SamplingPrices Test) (k : ℕ) (families : Fin 3 → ℕ)
    (covered : (request.forFamilies n r k (loss r) (raw r) metric families).CoveredBy (price r))
    (three : 3 ≤ families 0)
    (unitCost : ℝ≥0)
    (doubleFields rayFields : Fin G.count → QuarticModeField n M) :
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let P := samplingAt (q:=q) j dual basis site.atlas geometry plan r
    let p := request.reserve n r k (raw r) metric
    let cost := sampledSeed site.atlas geometry r (loss r) p
    let R := fun l ↦ MaterialGridKernelCosts.rates basis (plan.inverse r l)
    let m := samplingGrade r
    let L := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let grade := quarticFeedbackBase m depth 0
    let c := modeRates (q:=q) j dual basis site.atlas geometry plan r 0
    let base := mixedGridWord L G.labels G.origin shape
    let mask := fun (a : Fin G.count) y ↦
      G.partition (mixedGridCell G.labels a) ((L.chart (base a).source).symm y)
    let mixed := RegisteredGridSpectrum.localReturnData j dual basis site phase wave G shape
      (R 0).buffered grade depth
    let W := fun t : Cut ↦ (site.chart (G.origin t)).symm ''
      closedBall (nativeGridCenter (o (G.origin t)) mesh (index t)) (materialGridRadius n mesh)
    let amount := spatialFeedbackPrices (q:=q) j dual basis site.atlas geometry r m
      (plan.inverse r) (plan.seed r) 0
    let piece := fun (a : Fin G.count) (data : QuarticComponentData n idx G.count)
        (field : QuarticModeField n M) ↦
      G.reads data a ∧ data.ModeReady L.chart L.obs L.reference L.σ L.δ grade a field ∧
      (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (grade+2) site.δ
        field.imagField (data.packetValue b z a)) ∧
      tsupport field.realField ∪ tsupport field.imagField ⊆ W (mixedGridCell G.labels a)
    let rawMode := fun (a : Fin G.count) (data : QuarticComponentData n idx G.count)
        (field : QuarticModeField n M) ↦
      piece a data field ∧ G.expandedPacketPrice o mesh index grade unitCost data a
    let input := fun (a : Fin G.count) ↦
      (R 0).buffered.words j dual basis (base a).blank (L.chart (base a).source)
          L.G L.slope L.amplitude (grade+3+depth) ∧
      Nonempty (MixedWordNativeSource j (base a) L U U U 0 (grade+3+depth) (mask a)) ∧
      G.body (mixedGridCell G.labels a) ⊆ (base a).domain ∧
      (L.chart (base a).source).symm '' (base a).outerBody ⊆ L.window (base a).source ∧
      (blockExponent r ≤ (base a).exponent ∧ (base a).exponent ≤ L.exponent) ∧
      L.amplitude^(physicalFeedbackMargin r/4) ≤ (c.determinant:ℝ)*(base a).determinant ∧
      (base a).seed ≤ (c.seed:ℝ)*L.amplitude^(-c.seedLoss)*L.δ^(-3*((0:Fin 3).val:ℝ)/2)
    ModeEntry (q:=q) j dual basis site.atlas geometry rim orders loss price minimum raw metric r plan →
    ((price r).allowance:ℝ) ≤ ((price r).roomLimit site.atlas geometry r unitCost:ℝ) →
    (∀ t, tsupport (G.partition t) ⊆ W t) →
    site.amplitude ≤ fundedCap (q:=q) j dual basis site.atlas geometry rim plan r →
    (∀ b z, z ∈ site.obs b →
      ((activeIntegerPacketModes site.chart cover.source cover.body b z).card:ℝ) ≤
        ((price r).multiplicity*(price r).nodes:ℕ)*(2*(2*site.amplitude^(-(P.β+P.β)))+5)^n) →
    ∀ mean : MaterialGridMeanData (q:=q) j dual basis site phase wave r m R cost U U U 0,
    cover.countRate ≤ (plan.seed r).primaryCount.coefficient →
    (cover.loss:ℝ) ≤ ((plan.seed r).primaryCount.loss:ℝ)*(P.β+P.η) →
    (∀ a (s : Fin U.weight.count), G.quadraticFamily a = 0 →
      (mixedGridLabel G.labels a = sampledDoubleRow s ∨
        mixedGridLabel G.labels a = -sampledDoubleRow s) → ∃ table, rawMode a table (doubleFields a)) →
    (∀ a (s t : Fin U.weight.count), G.quadraticFamily a = 1 →
      s ≠ t → (mixedGridLabel G.labels a).support = {(Sum.inl s.val : Key),Sum.inl t.val} →
      let b := mixedGridCell G.labels a
      hasCommonPhaseRay L (G.origin b) (G.body b) (mixedGridLabel G.labels a) → ∃ table, rawMode a table (rayFields a)) →
    (∀ a (s t : Fin U.weight.count), G.quadraticFamily a = 2 →
      s ≠ t → (mixedGridLabel G.labels a).support = {(Sum.inl s.val : Key),Sum.inl t.val} →
      let b := mixedGridCell G.labels a
      (∀ z ∈ G.body b, ∀ x y : ℝ, x • fderiv ℝ (L.phase (G.origin b) (.inl s.val)) z +
        y • fderiv ℝ (L.phase (G.origin b) (.inl t.val)) z = 0 → x = 0 ∧ y = 0) → input a) →
    ∃ columns : QuarticComponentData n idx G.count, ∃ modes : Fin G.count → QuarticModeField n M,
      let tables : Fin 3 → QuarticComponentData n idx G.count := ![columns,columns,mixed]
      let out : MixedPhysicalWeight Key n M :=
        ⟨QuarticWeight.fromComponents (fun a ↦ (tables (G.quadraticFamily a)).wavelength a)
          (finiteNormalMean Finset.univ mean.summands) modes,mixedGridLabel G.labels⟩
      (∀ a, G.quadraticFamily a = 0 → modes a = doubleFields a) ∧
      (∀ a, G.quadraticFamily a = 1 → modes a = rayFields a) ∧
      (∀ a, piece a (tables (G.quadraticFamily a)) (modes a)) ∧
      out.carriedByRooms W (fun t ↦ U.occupiedLetters (room t)) ∧
      QuarticComponentSolve L.chart L.obs (0 : Fin 3).succ
        (mixedLowerForcing L.demand U.weight U.weight U.weight 0)
        L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ
        (amount.1.toNNReal:ℝ) (amount.2.toNNReal:ℝ) {out.weight} := by
  classical
  intro geometry P p cost R m L depth grade c base mask mixed W amount piece rawMode input
    entry limit insideBall tiny active mean many size doubles collinear independent
  let valid := fun a data ↦
    (G.quadraticFamily a = 0 → rawMode a data (doubleFields a)) ∧
    (G.quadraticFamily a = 1 → rawMode a data (rayFields a))
  have localRows : ∀ a, ∃ data, valid a data := by
    apply G.quadratic_family_cases cover zero named (fun a ↦ ∃ data, valid a data)
    · intro a i tag orient
      obtain ⟨data,actual⟩ := doubles a i tag orient
      refine ⟨data,fun _ ↦ actual,?_⟩
      intro bad
      exact ((by decide : (0:Fin 3) ≠ 1) (tag.symm.trans bad)).elim
    · intro a i t tag ne support _ ray
      obtain ⟨data,actual⟩ := collinear a i t tag ne support ray
      refine ⟨data,?_,fun _ ↦ actual⟩
      intro bad
      exact ((by decide : (1:Fin 3) ≠ 0) (tag.symm.trans bad)).elim
    · intro a i t tag _ _ _ _
      refine ⟨mixed,?_,?_⟩
      · intro bad
        exact ((by decide : (2:Fin 3) ≠ 0) (tag.symm.trans bad)).elim
      · intro bad
        exact ((by decide : (2:Fin 3) ≠ 1) (tag.symm.trans bad)).elim
  choose localData retained using localRows
  let columns := selectFamilyTable id localData mean.value mean.error
  have left (a : Fin G.count) (tag : G.quadraticFamily a = 0) :
      rawMode a columns (doubleFields a) := (retained a).1 tag
  have right (a : Fin G.count) (tag : G.quadraticFamily a = 1) :
      rawMode a columns (rayFields a) := (retained a).2 tag
  have rayBranch (a : Fin G.count) (i t : Fin U.weight.count)
      (tag : G.quadraticFamily a = 1) (_ : i ≠ t)
      (_ : (mixedGridLabel G.labels a).support = {(Sum.inl i.val : Key),Sum.inl t.val}) :
      let b := mixedGridCell G.labels a
      hasCommonPhaseRay L (G.origin b) (G.body b) (mixedGridLabel G.labels a) →
        rawMode a columns (rayFields a) := by
    intro _ _
    exact right a tag
  refine ⟨columns,?_⟩
  exact ModeEntry.quadratic_rooms_component (q:=q) j dual basis site rim phase wave G
    cover zero named overlap o mesh index unique room lettersInRoom palettes shape request k families
    covered three unitCost columns columns doubleFields rayFields entry limit insideBall tiny active
    mean many size (fun a _ tag _ ↦ left a tag) rayBranch independent

#print axioms ModeEntry.quadratic_rooms_of_local_tables
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
