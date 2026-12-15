import CriticalEmbedding.Coefficients.NativeRegisteredMenuReceiver

/-!
# The second weight on the chosen sampling stencil

Use the tagged receiver on the specified stencil, with the selected
primary itself. Retain the order, support, and later velocity bounds of
the second output. The next grid uses this very output, including its
normal mean. Only a successful reading on that grid moves the obstruction
to the fourth.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff NNReal BigOperators
open _root_.CriticalEmbedding.Endpoint Installation Convergence Convergence.Smoothing
  Correction.Phase1 Correction.IntegerCarriers Convergence.RegisteredGridSpectrum
  SpatialGridPriceBook

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {L S J V M : Type*}
  [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M

/-- The complete remaining conclusion after the readings at the
second grid have been supplied. All grids use the original partition.
The displacement and strain fees in each solve still include both
unit mode allowances. -/
def nativeSampledSecondResult {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (r : ℕ) (book : SpatialGridPriceBook)
    (origins : L → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    {U : Weight} (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (chart : Cut → L)
    (part : SmoothPartitionOfUnity Cut 𝓘(ℝ,X) M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (site.chart (chart c)).source)
    (packet : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos)
    (first : MaterialGridMeanData (q:=q) j dual basis site phase wave r (samplingGrade r)
      (fun t ↦ MaterialGridKernelCosts.rates basis (book.inverse r t)) (book.seed r)
      U U U 0) : Prop :=
  let live := site.withMaterialPhases phase wave
  let cost := book.seed r
  let rates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (book.inverse r t)
  let m := samplingGrade r
  let masks := fun c ↦ tsupport (part c)
  let balls := fun c ↦ nativeHarmonicWindow site origins mesh (chart c) (index c)
  let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r)
  let solve := fun (st : Fin 3) (second third out : Weight) =>
    QuarticComponentSolve live.chart live.obs st.succ
      (mixedLowerForcing live.demand U.weight second.weight third.weight st)
      site.reference m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ
      ((cost.meanMovement st:ℝ)+2) ((cost.meanError st:ℝ)+2) {out.weight}
  let G₂ := secondPriceGrid live U cover chart part inside
  ∃ (data₂ : QuarticComponentData n L G₂.count) (modes₂ : Fin G₂.count → QuarticModeField n M),
  let W₂ : Weight := ⟨QuarticWeight.fromComponents data₂.wavelength
    (finiteNormalMean Finset.univ first.summands) modes₂,mixedGridLabel G₂.labels⟩
  ∃ h₂ : W₂.hasLetterOrder 2,
    W₂.carriedByRooms balls (fun t ↦ U.occupiedLetters (masks t)) ∧
    Nonempty (W₂.Native site.chart site.obs (grade 0+2) site.δ) ∧
    solve 0 U U W₂ ∧
    (∀ k : Fin 3, 0 < k → registeredLowerWindow (q:=q) j dual basis site phase wave
        r m cost (book.inverse r) W₂ 1 k) ∧
    ∃ next : MaterialGridMeanData (q:=q) j dual basis site phase wave r m rates cost U W₂ U 1,
      next.count = 0 ∧ (∀ b z, next.value b z = 0) ∧ (∀ b z k, next.error b z k = 0) ∧
    let G₃ := thirdPriceGrid live U W₂ cover h₂ chart part inside
    registeredReadingsOn (q:=q) j dual basis site phase wave r m cost (book.inverse r)
      (book.kernel r) origins mesh index G₃ true next (packet 1) (owner 1) (gap 1) →
    ∃ (data₃ : QuarticComponentData n L G₃.count) (modes₃ : Fin G₃.count → QuarticModeField n M),
    let W₃ : Weight := ⟨QuarticWeight.fromComponents data₃.wavelength
      (finiteNormalMean Finset.univ next.summands) modes₃,mixedGridLabel G₃.labels⟩
    ∃ h₃ : W₃.hasLetterOrder 3,
      W₃.carriedByRooms balls
        (fun t ↦ U.occupiedLetters (masks t) ∪ W₂.occupiedLetters (masks t)) ∧
      Nonempty (W₃.Native site.chart site.obs (grade 1+2) site.δ) ∧
      solve 1 W₂ U W₃ ∧
      registeredLowerWindow (q:=q) j dual basis site phase wave r m cost (book.inverse r) W₃ 2 2 ∧
      let G₄ := fourthPriceGrid live U W₂ W₃ cover h₂ h₃ chart part inside
      ∀ last : MaterialGridMeanData (q:=q) j dual basis site phase wave r m rates cost U W₂ W₃ 2,
        ¬ registeredReadingsOn (q:=q) j dual basis site phase wave r m cost (book.inverse r)
          (book.kernel r) origins mesh index G₄ true last (packet 2) 0 (gap 2)

/-- Use the registered response at the actual box. Subordination follows
from the physical masks. Each observed width uses the original tariff,
and changing the name of the selected weight preserves every field. -/
theorem native_sampled_second {Test : Type*} [Fintype Test]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (book : SpatialGridPriceBook) (r : ℕ) (base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (packet : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos)
    (loss : SamplingLosses Test) (price : SamplingPrices Test)
    (tagged : registeredTaggedReceiver (q:=q) j dual basis book r base phase wave
      packet owner gap loss price) :
    let site := base.withMaterialPhases phase wave
    let geo : MixedPriceGeometry base.atlas := ⟨base.window,base.closed,base.inside⟩
    let anchor := sampledSeed base.atlas geo r loss price
    let par := earlySampling (q:=q) j dual basis base.atlas geo r loss
    let mesh : Pos := ⟨Real.sqrt (base.amplitude^blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩
    ∀ (origins : L → X) (box : Finset (Fin n → ℤ))
      (stencil : ∀ a z, z ∈ tsupport (base.atlas.part a) →
        gridCardinalStencil (nativeChart (base.chart a) (origins a) mesh z) ⊆ box),
    let cuts := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
    let part := physicalGridPartition base.atlas base.center base.scale origins mesh box stencil
    let sub : ∀ t, tsupport (part t) ⊆ (base.chart t.val.1).source :=
      fun t ↦ ((physicalGridPartition_spec base.atlas base.center base.scale origins
        mesh box stencil).2.2.2 t).trans (base.atlas.subordinate t.val.1)
    ∀ (U : Weight) (cover : MixedPrimaryCover site U),
      (∃ P : PrimaryFeedbackComponents site (samplingGrade r) 1 1, P.selected = U) →
      U.weight.mean = 0 →
      cover.countRate ≤ anchor.primaryCount.coefficient →
      (cover.loss:ℝ) ≤ (anchor.primaryCount.loss:ℝ)*(par.β+par.η) →
      (∀ k : Fin 3, ∀ y : ℝ, y = blockExponent r ∨ y = blockExponent r+2*par.β →
        let width : Pos := ⟨Real.sqrt (base.amplitude^y),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩
        ∀ a, ∀ z ∈ base.obs a, site.observedVelocityWindow U a
          (quarticFeedbackSourceOrder (samplingGrade r) (nativeGridFeedbackDepth n r) k)
          width anchor.primary (par.β+par.η) 0 z) →
      registeredRoomPalettes base phase wave cover (fun t : ↥cuts ↦ t.val.1) part sub
        (fun t ↦ registeredWideWindow base origins mesh t.val.1 t.val.2) →
      ∀ first : MaterialGridMeanData (q:=q) j dual basis base phase wave r (samplingGrade r)
        (fun t ↦ MaterialGridKernelCosts.rates basis (book.inverse r t)) (book.seed r) U U U 0,
      let G₂ := secondPriceGrid site U cover (fun t : ↥cuts ↦ t.val.1) part sub
      registeredReadingsOn (q:=q) j dual basis base phase wave r (samplingGrade r)
        (book.seed r) (book.inverse r) (book.kernel r) origins mesh (fun t : ↥cuts ↦ t.val.2)
        G₂ true first (packet 0) (owner 0) (gap 0) →
      nativeSampledSecondResult (q:=q) j dual basis base phase wave r book origins mesh
        (fun t : ↥cuts ↦ t.val.2) cover (fun t : ↥cuts ↦ t.val.1) part sub packet owner gap first := by
  intro site geo anchor par mesh origins box stencil cuts part sub U cover selected
  obtain ⟨P,rfl⟩ := selected
  intro zero count lossPaid velocity rooms first G₂ read
  have missing := tagged origins box stencil sub P cover zero count lossPaid velocity rooms
  exact missing zero first read

#print axioms nativeSampledSecondResult
#print axioms native_sampled_second

section Slots
open IsManifold CriticalEmbedding.Phase1

variable {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ V)
  (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
  (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
  (r : ℕ) (book : SpatialGridPriceBook)
  (origins : L → CriticalEmbedding.E n) (mesh : {t : ℝ // 0 < t}) (index : Cut → Fin n → ℤ)
  {U W Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U W Z i Cut)

private theorem same_column_prices
    (A B : Weight) (a : Fin A.weight.count) (b : Fin B.weight.count)
    (s : L) (N : ℕ) (d : Pos) (fee : ℝ)
    (label : B.label b = A.label a)
    (re : B.weight.realField b = A.weight.realField a)
    (im : B.weight.imagField b = A.weight.imagField a)
    (held : registeredOwnerJets site phase wave A a s N d fee) :
    registeredOwnerJets site phase wave B b s N d fee := by
  -- A non-mean column reads exactly its two fields and its own integer
  -- phase. There is no identity of the means of A and B here.
  dsimp only [registeredOwnerJets,fullIntegerVelocityOperators,
    weightRealSlot,weightImagSlot,weightPhaseSlot,WeightCarrierTable.integer]
  rw [label,re,im]
  exact held

/-- One actual packet, with both displacements and the linearized
strain. The owner test involves only the third spectrum among the
two remaining spectra. It is invariant under adjoining any other
columns, as the two directions of `native_sampled_slots_iff` show. -/
def nativeSampledSlot
    (a : Fin G.count) (bound owner : ℝ≥0) (gap : Pos) : Prop :=
  let m := samplingGrade r
  let g := quarticFeedbackBase m (nativeGridFeedbackDepth n r) i
  let rates := fun t : Fin 3 => MaterialGridKernelCosts.rates basis (book.inverse r t)
  let par := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) j dual basis site.atlas
    ⟨site.window,site.closed,site.inside⟩ r m rates (book.seed r)
  let cost := ((book.seed r).primaryCount.loss:ℝ)*(par.β+par.η)
  let growth := (i.succ.val:ℝ)*site.exponent/2+1/40-cost-(gap:ℝ)
  let decay := 2+1/8-((i.succ.val:ℝ)+1)/2+cost+(gap:ℝ)
  let movement := (bound:ℝ)*site.amplitude^(-growth-site.exponent*(i.succ.val:ℝ))
  let c := mixedGridCell G.labels a
  let body := nativeHarmonicBall site origins mesh (G.origin c) (index c)
  ∃ P : QuarticModeField n M,
    tsupport P.realField ∪ tsupport P.imagField ⊆ body ∧
    (∀ b z, z ∈ site.obs b → (site.chart b).symm z ∈ body →
      NativePacketBound (site.chart b) z (g+2) site.δ P.realField movement ∧
      NativePacketBound (site.chart b) z (g+2) site.δ P.imagField movement ∧
      ∀ k ≤ g, ∀ u v : X, Nonempty (QuarticComponentJet (fun y =>
        deriv (fun t : ℝ => quarticPacketComponent (site.chart b) u v
          (inducedMetric (I:=𝓘(ℝ,X)) (fun x => site.reference x + t • P.realField x)) y) 0 / site.σ -
        (G.entry a b y u v + G.entry a b y v u)/2) z k site.δ
          (((bound:ℝ)*site.amplitude^decay)*(‖u‖*‖v‖)))) ∧
    (i.val < 2 → ∃ (s : L) (x : ℝ),
      (x = blockExponent r ∨ x = blockExponent r+2*par.β) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ site.window s ∧
      ∀ (out : Weight) (col : Fin out.weight.count), out.label col = mixedGridLabel G.labels a →
        out.weight.realField col = P.realField → out.weight.imagField col = P.imagField →
        registeredOwnerJets site phase wave out col s (g+2)
          ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          (registeredOwnerAllowance owner site.amplitude site.δ par.η g (i.val+1)))

theorem native_sampled_slots_iff
    (normal : MaterialGridMeanData (q:=q) j dual basis site phase wave r (samplingGrade r)
      (fun t ↦ MaterialGridKernelCosts.rates basis (book.inverse r t)) (book.seed r) U W Z i)
    (bound owner : ℝ≥0) (gap : Pos) :
    registeredReadingsOn (q:=q) j dual basis site phase wave r (samplingGrade r)
      (book.seed r) (book.inverse r) (book.kernel r) origins mesh index G true normal bound owner gap ↔
    registeredMixedReadings (q:=q) j dual basis site phase wave r (samplingGrade r)
      (book.seed r) (book.inverse r) (book.kernel r) origins mesh index G ∧
    ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      nativeSampledSlot (q:=q) j dual basis site phase wave r book origins mesh index G a
        bound owner gap := by
  constructor
  · rintro ⟨mixed,p,freq,placed,_,packet,owners⟩
    refine ⟨mixed,?_⟩
    intro a single
    refine ⟨p a,placed a single,packet a single,?_⟩
    intro early
    have atOwner := owners early a single
    rw [if_pos rfl] at atOwner
    obtain ⟨s,x,band,inside,jets⟩ := atOwner
    refine ⟨s,x,band,inside,?_⟩
    intro out col label re im
    let assembled : Weight := ⟨QuarticWeight.fromComponents freq
      (finiteNormalMean Finset.univ normal.summands) p,mixedGridLabel G.labels⟩
    exact same_column_prices site phase wave assembled out a col s _ _ _ label re im jets
  · rintro ⟨mixed,solve⟩
    let single := fun a : Fin G.count => (mixedGridLabel G.labels a).support.card ≤ 1
    let p : Fin G.count → QuarticModeField n M := fun a =>
      if ha : single a then (solve a ha).choose else ⟨0,0,contMDiff_const⟩
    have kept (a : Fin G.count) (ha : single a) : p a = (solve a ha).choose := dif_pos ha
    let freq := fun _ : Fin G.count => site.δ
    let assembled : Weight := ⟨QuarticWeight.fromComponents freq
      (finiteNormalMean Finset.univ normal.summands) p,mixedGridLabel G.labels⟩
    refine ⟨mixed,p,freq,?_,?_,?_,?_⟩
    · intro a ha
      rw [kept a ha]
      exact (solve a ha).choose_spec.1
    · intro a _
      exact (Real.rpow_pos_of_pos site.positive site.exponent).ne'
    · intro a ha b z hz here fee
      rw [kept a ha]
      exact (solve a ha).choose_spec.2.1 b z hz here
    · intro early a ha
      obtain ⟨s,x,band,inside,paid⟩ := (solve a ha).choose_spec.2.2 early
      rw [if_pos rfl]
      refine ⟨s,x,band,?_,?_⟩
      · rw [kept a ha]
        exact inside
      · exact paid assembled a rfl (congrArg QuarticModeField.realField (kept a ha))
          (congrArg QuarticModeField.imagField (kept a ha))

end Slots

/-- A concrete obstruction on the last two grids of this very
partition. In the second alternative the mixed readings have already
been supplied on both grids. Obtaining a fourth mean still requires
a proof about these same three weights. -/
def nativeSampledPacketFailure {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (r : ℕ) (book : SpatialGridPriceBook)
    (origins : L → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    {U : Weight} (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (chart : Cut → L)
    (part : SmoothPartitionOfUnity Cut 𝓘(ℝ,X) M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (site.chart (chart c)).source)
    (packet : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos)
    (first : MaterialGridMeanData (q:=q) j dual basis site phase wave r (samplingGrade r)
      (fun t ↦ MaterialGridKernelCosts.rates basis (book.inverse r t)) (book.seed r)
      U U U 0) : Prop :=
  let live := site.withMaterialPhases phase wave
  let cost := book.seed r
  let rates := fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (book.inverse r t)
  let m := samplingGrade r
  let masks := fun c ↦ tsupport (part c)
  let balls := fun c ↦ nativeHarmonicWindow site origins mesh (chart c) (index c)
  let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r)
  let solve := fun (st : Fin 3) (second third out : Weight) =>
    QuarticComponentSolve live.chart live.obs st.succ
      (mixedLowerForcing live.demand U.weight second.weight third.weight st)
      site.reference m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ
      ((cost.meanMovement st:ℝ)+2) ((cost.meanError st:ℝ)+2) {out.weight}
  let G₂ := secondPriceGrid live U cover chart part inside
  ∃ (data₂ : QuarticComponentData n L G₂.count) (modes₂ : Fin G₂.count → QuarticModeField n M),
  let W₂ : Weight := ⟨QuarticWeight.fromComponents data₂.wavelength
    (finiteNormalMean Finset.univ first.summands) modes₂,mixedGridLabel G₂.labels⟩
  ∃ h₂ : W₂.hasLetterOrder 2,
    W₂.carriedByRooms balls (fun t ↦ U.occupiedLetters (masks t)) ∧
    Nonempty (W₂.Native site.chart site.obs (grade 0+2) site.δ) ∧
    solve 0 U U W₂ ∧
    (∀ k : Fin 3, 0 < k → registeredLowerWindow (q:=q) j dual basis site phase wave
        r m cost (book.inverse r) W₂ 1 k) ∧
    ∃ next : MaterialGridMeanData (q:=q) j dual basis site phase wave r m rates cost U W₂ U 1,
      next.count = 0 ∧ (∀ b z, next.value b z = 0) ∧ (∀ b z k, next.error b z k = 0) ∧
    let G₃ := thirdPriceGrid live U W₂ cover h₂ chart part inside
    registeredMixedReadings (q:=q) j dual basis site phase wave r m cost (book.inverse r)
      (book.kernel r) origins mesh index G₃ ∧
    ((∃ a : Fin G₃.count, (mixedGridLabel G₃.labels a).support.card ≤ 1 ∧
      ¬ nativeSampledSlot (q:=q) j dual basis site phase wave r book origins mesh index G₃ a
        (packet 1) (owner 1) (gap 1)) ∨
    ∃ (data₃ : QuarticComponentData n L G₃.count) (modes₃ : Fin G₃.count → QuarticModeField n M),
    let W₃ : Weight := ⟨QuarticWeight.fromComponents data₃.wavelength
      (finiteNormalMean Finset.univ next.summands) modes₃,mixedGridLabel G₃.labels⟩
    ∃ h₃ : W₃.hasLetterOrder 3,
      W₃.carriedByRooms balls
        (fun t ↦ U.occupiedLetters (masks t) ∪ W₂.occupiedLetters (masks t)) ∧
      Nonempty (W₃.Native site.chart site.obs (grade 1+2) site.δ) ∧
      solve 1 W₂ U W₃ ∧
      registeredLowerWindow (q:=q) j dual basis site phase wave r m cost (book.inverse r) W₃ 2 2 ∧
      let G₄ := fourthPriceGrid live U W₂ W₃ cover h₂ h₃ chart part inside
      registeredMixedReadings (q:=q) j dual basis site phase wave r m cost (book.inverse r)
        (book.kernel r) origins mesh index G₄ ∧
      (Nonempty (MaterialGridMeanData (q:=q) j dual basis site phase wave r m rates cost U W₂ W₃ 2) →
        ∃ a : Fin G₄.count, (mixedGridLabel G₄.labels a).support.card ≤ 1 ∧
          ¬ nativeSampledSlot (q:=q) j dual basis site phase wave r book origins mesh index G₄ a
            (packet 2) 0 (gap 2)))


/-- The successive mixed readings are requested only for outputs
whose real supports, letters and orders were delivered by the preceding
solve. The failed reading is then localized to a single actual slot. -/
theorem native_sampled_packet_failure {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (r : ℕ) (book : SpatialGridPriceBook)
    (origins : L → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    {U : Weight} (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (chart : Cut → L)
    (part : SmoothPartitionOfUnity Cut 𝓘(ℝ,X) M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (site.chart (chart c)).source)
    (packet : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos)
    (first : MaterialGridMeanData (q:=q) j dual basis site phase wave r (samplingGrade r)
      (fun t ↦ MaterialGridKernelCosts.rates basis (book.inverse r t)) (book.seed r)
      U U U 0)
    (firstReturn : nativeSampledSecondResult (q:=q) j dual basis site phase wave r book
      origins mesh index cover chart part inside packet owner gap first) :
    let live := site.withMaterialPhases phase wave
    let masks := fun c ↦ tsupport (part c)
    let balls := fun c ↦ nativeHarmonicWindow site origins mesh (chart c) (index c)
    (∀ (W Z : Weight) (i : Fin 3) (two : 1 ≤ i.val → W.hasLetterOrder 2)
        (three : 2 ≤ i.val → Z.hasLetterOrder 3),
        (1 ≤ i.val → W.carriedByRooms balls (fun t ↦ U.occupiedLetters (masks t))) →
        (2 ≤ i.val → Z.carriedByRooms balls
          (fun t ↦ U.occupiedLetters (masks t) ∪ W.occupiedLetters (masks t))) →
        let G := on_rooms live U W Z i cover.hasLetterOrder two three chart part inside
        registeredMixedReadings (q:=q) j dual basis site phase wave r (samplingGrade r)
          (book.seed r) (book.inverse r) (book.kernel r) origins mesh index G) →
    nativeSampledPacketFailure (q:=q) j dual basis site phase wave r book
      origins mesh index cover chart part inside packet owner gap first := by
  intro live masks balls mixed
  obtain ⟨data₂,modes₂,two,support₂,native₂,solved₂,window₂,next,empty₂,zero₂,err₂,resume⟩ :=
    firstReturn
  let G₂ := secondPriceGrid live U cover chart part inside
  let W₂ : Weight := ⟨QuarticWeight.fromComponents data₂.wavelength
    (finiteNormalMean Finset.univ first.summands) modes₂,mixedGridLabel G₂.labels⟩
  let G₃ := thirdPriceGrid live U W₂ cover two chart part inside
  have bought₃ := mixed W₂ U 1 (fun _ => two) (fun h => False.elim (Nat.not_succ_le_self 1 h))
    (fun _ => support₂) (fun h => False.elim (Nat.not_succ_le_self 1 h))
  refine ⟨data₂,modes₂,two,support₂,native₂,solved₂,window₂,next,empty₂,zero₂,err₂,bought₃,?_⟩
  by_cases slots : ∀ a, (mixedGridLabel G₃.labels a).support.card ≤ 1 →
      nativeSampledSlot (q:=q) j dual basis site phase wave r book origins mesh index G₃ a
        (packet 1) (owner 1) (gap 1)
  · right
    have read := (native_sampled_slots_iff (q:=q) j dual basis site phase wave r book
      origins mesh index G₃ next (packet 1) (owner 1) (gap 1)).mpr ⟨bought₃,slots⟩
    obtain ⟨data₃,modes₃,three,support₃,native₃,solved₃,window₃,missing⟩ := resume read
    let W₃ : Weight := ⟨QuarticWeight.fromComponents data₃.wavelength
      (finiteNormalMean Finset.univ next.summands) modes₃,mixedGridLabel G₃.labels⟩
    let G₄ := fourthPriceGrid live U W₂ W₃ cover two three chart part inside
    have bought₄ := mixed W₂ W₃ 2 (fun _ => two) (fun _ => three)
      (fun _ => support₂) (fun _ => support₃)
    refine ⟨data₃,modes₃,three,support₃,native₃,solved₃,window₃,bought₄,?_⟩
    rintro ⟨last⟩
    by_contra noFailure
    apply missing last
    apply (native_sampled_slots_iff (q:=q) j dual basis site phase wave r book
      origins mesh index G₄ last (packet 2) 0 (gap 2)).mpr
    refine ⟨bought₄,?_⟩
    intro a ha
    exact Classical.byContradiction fun absent => noFailure ⟨a,ha,absent⟩
  · left
    by_contra noFailure
    exact slots fun a ha => Classical.byContradiction fun absent => noFailure ⟨a,ha,absent⟩

#print axioms nativeSampledSlot
#print axioms native_sampled_slots_iff
#print axioms nativeSampledPacketFailure
#print axioms native_sampled_packet_failure

/-- The one tag used by the physical lattice has exactly the count and
velocity price of its installed primary, even after the metric reserve.
No equality of the inverse rates or of the mean prices is asserted. -/
theorem native_sampled_single_tag {Test : Type*} [Fintype Test]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (atlas : BufferedScalarAtlas L n M) (geo : MixedPriceGeometry atlas)
    {r index₀ : ℕ} {book : SpatialGridPriceBook}
    {collar : MaterialPhaseCollar atlas geo.window}
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test}
    {minimum : ℕ → ℝ} {rawPrice : ℕ → Pos} {metric : Pos}
    {menu : HistoryMenu Unit Test} {required : HistoryFloor}
    (quoted : MenuReceipt (q:=q) j dual basis atlas geo collar orders loss minimum rawPrice
      metric menu required r index₀ book) :
    let request := menu r (book.quoteHistory r) index₀ ()
    let tag := sampledSeed atlas geo r (loss r) request
    samplingAt (q:=q) j dual basis atlas geo book r =
      earlySampling (q:=q) j dual basis atlas geo r (loss r) ∧
    (book.seed r).primaryCount = tag.primaryCount ∧ (book.seed r).primary = tag.primary := by
  intro request tag
  let common := HistoryMenu.tariff menu r (book.quoteHistory r) index₀
  let reserved := common.reserve n r index₀ (rawPrice r) metric
  have totals := HistoryMenu.tariff_totals menu r (book.quoteHistory r) index₀
  have mulEq : common.multiplicity = request.multiplicity := by
    simpa only [Fintype.sum_unique] using totals.multiplicity
  have nodeEq : common.nodes = request.nodes := by
    simpa only [Fintype.sum_unique] using totals.nodes
  have massEq : common.mass = request.mass := by
    simpa only [Fintype.sum_unique] using totals.mass
  have intensityEq : common.intensity = request.intensity := by
    simpa only [Fintype.sum_unique] using totals.intensity
  have shapeEq : common.shape = request.shape := by
    simpa only [Fintype.sum_unique] using totals.shape
  have freqEq : common.frequency = request.frequency := by
    simpa only [Fintype.sum_unique] using totals.frequency
  have seed : book.seed r = sampledSeed atlas geo r (loss r) reserved := quoted.2.2.2.1
  constructor
  · unfold samplingAt
    rw [seed]
    exact earlySampling_eq (q:=q) j dual basis atlas geo r (loss r)
      {reserved with inverse := book.inverse r}
  rw [seed]
  let summarize := fun p : SamplingPrices Test => sampledSeed atlas geo r (loss r) p
  let live := summarize reserved
  have count : live.primaryCount.coefficient = tag.primaryCount.coefficient := by
    change ((common.multiplicity*common.nodes:ℕ):ℝ≥0)*(2*2+5)^n =
      ((request.multiplicity*request.nodes:ℕ):ℝ≥0)*(2*2+5)^n
    rw [mulEq,nodeEq]
  have speed : live.primary.coefficient = tag.primary.coefficient := by
    let g := quarticFeedbackOrder (samplingGrade r) (nativeGridFeedbackDepth n r)
    let chart := returnedVelocityAtlasBudget atlas geo.window geo.closed geo.inside
      (samplingGrade r) (nativeGridFeedbackDepth n r)
    change live.primaryCount.coefficient*(chart*(common.mass*common.intensity*common.shape*
      (1+(2:ℝ≥0)^g*common.frequency))) =
      tag.primaryCount.coefficient*(chart*(request.mass*request.intensity*request.shape*
        (1+(2:ℝ≥0)^g*request.frequency)))
    rw [count,massEq,intensityEq,shapeEq,freqEq]
  have sameRate (a b : ForcingSeedRate) (fee : a.coefficient = b.coefficient)
      (exponent : a.loss = b.loss) : a = b := by
    cases a
    cases b
    cases fee
    cases exponent
    rfl
  exact ⟨sameRate live.primaryCount tag.primaryCount count rfl,
    sameRate live.primary tag.primary speed rfl⟩

/-- Deliver the actual second solve and retain the obstruction on
the resulting third or fourth spectrum. The sole tag keeps its own
velocity and count, while the mixed slots use the common inverse prices. -/
theorem native_sampled_second_paid {Test : Type*} [Fintype Test]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (book : SpatialGridPriceBook) (r : ℕ) (base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (packet : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos)
    {index₀ : ℕ} {collar : MaterialPhaseCollar base.atlas base.window}
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test}
    {minimum : ℕ → ℝ} {rawPrice : ℕ → Pos} {metric : Pos}
    {menu : HistoryMenu Unit Test} {required : HistoryFloor}
    (quoted : MenuReceipt (q:=q) j dual basis base.atlas
      ⟨base.window,base.closed,base.inside⟩ collar orders loss minimum rawPrice
      metric menu required r index₀ book)
    (tagged : registeredTaggedReceiver (q:=q) j dual basis book r base phase wave
      packet owner gap (loss r) (menu r (book.quoteHistory r) index₀ ())) :
    let site := base.withMaterialPhases phase wave
    let geo : MixedPriceGeometry base.atlas := ⟨base.window,base.closed,base.inside⟩
    let par := samplingAt (q:=q) j dual basis base.atlas geo book r
    let mesh : Pos := ⟨Real.sqrt (base.amplitude^blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩
    ∀ (origins : L → X) (box : Finset (Fin n → ℤ))
      (stencil : ∀ a z, z ∈ tsupport (base.atlas.part a) →
        gridCardinalStencil (nativeChart (base.chart a) (origins a) mesh z) ⊆ box),
    let cuts := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
    let part := physicalGridPartition base.atlas base.center base.scale origins mesh box stencil
    let sub : ∀ t, tsupport (part t) ⊆ (base.chart t.val.1).source :=
      fun t ↦ ((physicalGridPartition_spec base.atlas base.center base.scale origins
        mesh box stencil).2.2.2 t).trans (base.atlas.subordinate t.val.1)
    ∀ (U : Weight) (cover : MixedPrimaryCover site U),
      (∃ P : PrimaryFeedbackComponents site (samplingGrade r) 1 1, P.selected = U) →
      U.weight.mean = 0 →
      cover.countRate ≤ (book.seed r).primaryCount.coefficient →
      (cover.loss:ℝ) ≤ ((book.seed r).primaryCount.loss:ℝ)*(par.β+par.η) →
      (∀ k : Fin 3, ∀ y : ℝ, y = blockExponent r ∨ y = blockExponent r+2*par.β →
        let width : Pos := ⟨Real.sqrt (base.amplitude^y),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos base.positive _)⟩
        ∀ a, ∀ z ∈ base.obs a, site.observedVelocityWindow U a
          (quarticFeedbackSourceOrder (samplingGrade r) (nativeGridFeedbackDepth n r) k)
          width (book.seed r).primary (par.β+par.η) 0 z) →
      registeredRoomPalettes base phase wave cover (fun t : ↥cuts ↦ t.val.1) part sub
        (fun t ↦ registeredWideWindow base origins mesh t.val.1 t.val.2) →
      ∀ first : MaterialGridMeanData (q:=q) j dual basis base phase wave r (samplingGrade r)
        (fun t ↦ MaterialGridKernelCosts.rates basis (book.inverse r t)) (book.seed r) U U U 0,
      let G₂ := secondPriceGrid site U cover (fun t : ↥cuts ↦ t.val.1) part sub
      let idx := fun t : ↥cuts => t.val.2
      let origin := fun t : ↥cuts => t.val.1
      let masks := fun t ↦ tsupport (part t)
      let balls := fun t ↦ nativeHarmonicWindow base origins mesh (origin t) (idx t)
      (∀ (W Z : Weight) (i : Fin 3) (two : 1 ≤ i.val → W.hasLetterOrder 2)
            (three : 2 ≤ i.val → Z.hasLetterOrder 3),
            (1 ≤ i.val → W.carriedByRooms balls (fun t ↦ U.occupiedLetters (masks t))) →
            (2 ≤ i.val → Z.carriedByRooms balls
              (fun t ↦ U.occupiedLetters (masks t) ∪ W.occupiedLetters (masks t))) →
            let G := on_rooms site U W Z i cover.hasLetterOrder two three origin part sub
            registeredMixedReadings (q:=q) j dual basis base phase wave r (samplingGrade r)
              (book.seed r) (book.inverse r) (book.kernel r) origins mesh idx G) →
      (∀ a, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
        nativeSampledSlot (q:=q) j dual basis base phase wave r book origins mesh idx G₂ a
          (packet 0) (owner 0) (gap 0)) →
      nativeSampledSecondResult (q:=q) j dual basis base phase wave r book origins mesh
        idx cover origin part sub packet owner gap first ∧
      nativeSampledPacketFailure (q:=q) j dual basis base phase wave r book origins mesh
        idx cover origin part sub packet owner gap first := by
  intro site geo par mesh origins box stencil cuts part sub U cover selected zero count lossPaid
    velocity rooms first G₂ idx origin masks balls mixed pure
  have bought := native_sampled_second (q:=q) j dual basis book r base phase wave
    packet owner gap (loss r) (menu r (book.quoteHistory r) index₀ ()) tagged
      origins box stencil U cover selected zero
  obtain ⟨same,countEq,velocityEq⟩ := native_sampled_single_tag
    (q:=q) j dual basis base.atlas geo quoted
  have firstMixed := mixed U U 0 (by intro h; omega) (by intro h; omega)
    (by intro h; omega) (by intro h; omega)
  have readings := (native_sampled_slots_iff (q:=q) j dual basis base phase wave r book
    origins mesh idx G₂ first (packet 0) (owner 0) (gap 0)).mpr ⟨firstMixed,pure⟩
  have next : nativeSampledSecondResult (q:=q) j dual basis base phase wave r book origins mesh
      idx cover origin part sub packet owner gap first := by
    unfold par at lossPaid velocity
    rw [countEq] at count
    rw [countEq,same] at lossPaid
    rw [velocityEq,same] at velocity
    exact bought count lossPaid velocity rooms first readings
  exact ⟨next,native_sampled_packet_failure (q:=q) j dual basis base phase wave r book
    origins mesh idx cover origin part sub packet owner gap first next mixed⟩

#print axioms native_sampled_single_tag
#print axioms native_sampled_second_paid

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
