import CriticalEmbedding.Feedback.SpatialRoomTariff
import CriticalEmbedding.Feedback.SpatialFamilyFields
import CriticalEmbedding.Feedback.SpatialQuadraticFamilies
import CriticalEmbedding.Feedback.SpatialSelectedModes

/-! Pay both ray families on their actual closed mesh balls while the
mixed inverse is used only on the remaining independent pairs. The
full initial mean and the recorded primary fields are unchanged. -/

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

/-- Only the genuinely independent two-letter terms use a geometric
mixed inverse. All three bills use the same amount paid before the
sampling and the same actual first mean. -/
theorem ModeEntry.quadratic_rooms_component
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
    (ordinary rays : QuarticComponentData n idx G.count)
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
    let tables : Fin 3 → QuarticComponentData n idx G.count := ![ordinary,rays,mixed]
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
        mixedGridLabel G.labels a = -sampledDoubleRow s) → rawMode a ordinary (doubleFields a)) →
    (∀ a (s t : Fin U.weight.count), G.quadraticFamily a = 1 →
      s ≠ t → (mixedGridLabel G.labels a).support = {(Sum.inl s.val : Key),Sum.inl t.val} →
      let b := mixedGridCell G.labels a
      hasCommonPhaseRay L (G.origin b) (G.body b) (mixedGridLabel G.labels a) → rawMode a rays (rayFields a)) →
    (∀ a (s t : Fin U.weight.count), G.quadraticFamily a = 2 →
      s ≠ t → (mixedGridLabel G.labels a).support = {(Sum.inl s.val : Key),Sum.inl t.val} →
      let b := mixedGridCell G.labels a
      (∀ z ∈ G.body b, ∀ x y : ℝ, x • fderiv ℝ (L.phase (G.origin b) (.inl s.val)) z +
        y • fderiv ℝ (L.phase (G.origin b) (.inl t.val)) z = 0 → x = 0 ∧ y = 0) → input a) →
    ∃ modes : Fin G.count → QuarticModeField n M,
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
  intro geometry P p cost R m L depth grade c base mask mixed W tables amount piece rawMode input
    entry limit insideBall tiny active mean many size doubles collinear independent
  let keep := fun a ↦ G.quadraticFamily a = 2
  have rows : ∀ a, keep a → input a := by
    apply G.quadratic_family_cases cover zero named (fun a ↦ keep a → input a)
    · intro a s tag _ other
      have missing : (0:Fin 3) = 2 := tag.symm.trans other
      exact ((by decide : (0:Fin 3) ≠ 2) missing).elim
    · intro a s t tag _ _ _ _ other
      have missing : (1:Fin 3) = 2 := tag.symm.trans other
      exact ((by decide : (1:Fin 3) ≠ 2) missing).elim
    · intro a s t tag ne support _ distinct _
      exact independent a s t tag ne support distinct
  have letters (b : idx) (z : CriticalEmbedding.E n) (hz : z ∈ site.obs b) :
      ((occupiedFeedbackPalette U U U 0 {(site.chart b).symm z}).card:ℝ) ≤
        ((price r).multiplicity*(price r).nodes:ℕ)*(2*(2*site.amplitude^(-(P.β+P.β)))+5)^n := by
    have hit := cover.return_letters (V:=U) (Z:=U) 0 (fun h ↦ by omega) (fun h ↦ by omega) (fun h ↦ by omega)
      ((site.chart b).symm z)
    exact le_trans (Nat.cast_le.mpr ((Finset.card_le_card hit).trans (cover.letters_le_active b z)))
      (active b z hz)
  obtain ⟨placed,bill⟩ := ModeEntry.selected_modes (q:=q) j dual basis site.atlas geometry rim
    site phase wave entry rfl rfl tiny G overlap shape keep cover.hasLetterOrder
    (fun h ↦ by omega) (fun h ↦ by omega) letters
    (fun a ha ↦ (rows a ha).1) (fun a ha ↦ Classical.choice (rows a ha).2.1)
    (fun a ha ↦ (rows a ha).2.2.1) (fun a ha ↦ (rows a ha).2.2.2.1)
    (fun a ha ↦ (rows a ha).2.2.2.2.1) (fun a ha ↦ (rows a ha).2.2.2.2.2.1)
    (fun a ha ↦ (rows a ha).2.2.2.2.2.2)
  have actual (a : Fin G.count) :
      ∃ f, piece a (tables (G.quadraticFamily a)) f ∧
        (G.quadraticFamily a = 0 → f = doubleFields a) ∧
        (G.quadraticFamily a = 1 → f = rayFields a) ∧
        (G.quadraticFamily a = 0 → G.expandedPacketPrice o mesh index grade unitCost ordinary a) ∧
        (G.quadraticFamily a = 1 → G.expandedPacketPrice o mesh index grade unitCost rays a) := by
    let want := fun t ↦ ∃ f, piece t (tables (G.quadraticFamily t)) f ∧
      (G.quadraticFamily t = 0 → f = doubleFields t) ∧
      (G.quadraticFamily t = 1 → f = rayFields t) ∧
      (G.quadraticFamily t = 0 → G.expandedPacketPrice o mesh index grade unitCost ordinary t) ∧
      (G.quadraticFamily t = 1 → G.expandedPacketPrice o mesh index grade unitCost rays t)
    refine G.quadratic_family_cases cover zero named want ?_ ?_ ?_ a
    · intro t s tag sign
      obtain ⟨field,bound⟩ := doubles t s tag sign
      unfold want
      rw [tag]
      have ne : (0:Fin 3) ≠ 1 := by decide
      exact ⟨doubleFields t,field,fun _ ↦ rfl,fun bad ↦ (ne bad).elim,fun _ ↦ bound,
        fun bad ↦ (ne bad).elim⟩
    · intro t s v tag ne support _ ray
      obtain ⟨field,bound⟩ := collinear t s v tag ne support ray
      unfold want
      rw [tag]
      have diff : (1:Fin 3) ≠ 0 := by decide
      exact ⟨rayFields t,field,fun bad ↦ (diff bad).elim,fun _ ↦ rfl,fun bad ↦ (diff bad).elim,
        fun _ ↦ bound⟩
    · intro t s v tag _ _ _ _
      obtain ⟨read,field,ready,imag,support,_⟩ := placed t tag
      unfold want
      rw [tag]
      have ne : (2:Fin 3) ≠ 0 := by decide
      have diff : (2:Fin 3) ≠ 1 := by decide
      exact ⟨field,⟨read,ready,imag,support.trans (insideBall _)⟩,fun bad ↦ (ne bad).elim,
        fun bad ↦ (diff bad).elim,fun bad ↦ (ne bad).elim,fun bad ↦ (diff bad).elim⟩
  choose modes fields sameD sameR doublePaid rayPaid using actual
  have pay := SamplingEntry.expanded_room_bill (q:=q) j dual basis site rim phase wave G
    cover zero named palettes o mesh index unique unitCost entry.1 limit tiny many size
  have paid (t : Fin 3) :
      quarticModeBill L (0:Fin 3).succ grade (tables t) (fun a ↦ G.quadraticFamily a = t) := by
    fin_cases t
    · exact pay ordinary (fun a ↦ G.quadraticFamily a = 0) doublePaid
    · exact pay rays (fun a ↦ G.quadraticFamily a = 1) rayPaid
    · exact bill
  let data := selectFamilyTable G.quadraticFamily tables mean.value mean.error
  have read (a : Fin G.count) : G.reads data a := (fields a).1
  have fixed (a : Fin G.count) :
      data.ModeReady L.chart L.obs L.reference L.σ L.δ grade a (modes a) := (fields a).2.1
  have sums (t : Fin 3) : quarticModeBill L (0:Fin 3).succ grade data (fun a ↦ G.quadraticFamily a = t) :=
    selected_family_bill G.quadraticFamily tables mean.value mean.error L (0:Fin 3).succ grade t (paid t)
  refine ⟨modes,sameD,sameR,fields,?_,?_⟩
  · exact G.output_carried data.wavelength (finiteNormalMean Finset.univ mean.summands)
      modes W (fun t ↦ U.occupiedLetters (room t)) lettersInRoom (fun a ↦ (fields a).2.2.2)
  · exact SamplingEntry.family_solution (A:=Fin 3) (q:=q) j dual basis site rim phase wave G
      request k families covered (by rw [Fintype.card_fin]; exact three) entry.1 mean data modes
      G.quadraticFamily read rfl rfl fixed sums

#print axioms ModeEntry.quadratic_rooms_component
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
