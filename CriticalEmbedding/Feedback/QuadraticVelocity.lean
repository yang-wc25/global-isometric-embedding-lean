import CriticalEmbedding.Feedback.PhysicalSeedOrders

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Row" => κ →₀ ℤ
local notation "Pos" => {t : ℝ // 0 < t}

local notation "Word" => MixedIntegerWord κ «ι» S F n q

/-- The incoming physical source is paid at its original order. Its
restriction uses the measured geometric rows, with the same support,
seed and covectors. -/
private theorem registered_prepaid_geometry («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (L : Site) (R : MixedInverseRates) (U : Weight) {N k : ℕ} (less : k ≤ N) (mask : X → ℝ)
    (cut primary second third : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (shape : R.words j β basis ({«D».blank with seed := 1} : Word) (L.chart «D».source) L.G L.slope L.amplitude k)
    (off : ∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0) (unitWidth : L.amplitude^«D».exponent ≤ 1)
    (tables : ∀ z ∈ «D».samples ∩ tsupport mask, MixedCellPointTables «D» L U U U 0 N mask cut primary second third τ z) :
    let W := «D».prepaidMaterialCell j L U U U 0 mask N cut primary second third τ
    R.words j β basis W (L.chart «D».source) L.G L.slope L.amplitude k := by
  intro W
  have input := «D».prepaid_input_on_mask j L U U U 0 N mask cut primary second third τ hτ
    shape.openDomain shape.inChart shape.compact.isClosed shape.sampledBody off unitWidth tables
  exact {shape with seed_pos := input.1, input :=
    ⟨input.2.1,input.2.2.1,input.2.2.2.1,fun t ht => input.2.2.2.2 t (ht.trans less)⟩}

/-- The slow velocity fee of the shortened solve, including both
the actual occupied cuts and the observer chart transition. -/
def registeredQuadraticVelocity (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (r m : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts) : ForcingSeedRate :=
  let d := nativeGridFeedbackDepth n r
  let count := nativeGridCountRate «ι» n
  let grid := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R K count
  let offer := prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis (R 0) (quarticFeedbackBase m d 0) (d-520) (K.det 0)
  mixedActiveSeedRate 2 K.primaryCount (ForcingSeedRate.fixed count)
    ((ForcingSeedRate.fixed (K.chart 0)).times (((grid.1 0).positiveRate).times offer.2))

/-- Only a finite coefficient is added to the first mean account.
All exponents, determinant prices and physical movements are retained. -/
def NativeGridSeedCosts.registeredQuadraticReserve (K : NativeGridSeedCosts) (extra : ℝ≥0) :
    NativeGridSeedCosts :=
  {K with mean := fun i => if i = 0 then
    ⟨(K.mean i).coefficient + extra,(K.mean i).loss⟩ else K.mean i}

private theorem registered_quadratic_charge {I : Type*} [NormedAddCommGroup I] [NormedSpace ℝ I]
    {k N : ℕ} (below : k ≤ N) {ell : {s : ℝ // 0 < s}} {O Z : Set X} {f : X → I} {fee : ℝ}
    (v : ForcingJet N ell O Z f fee) : ForcingJet k ell O Z f fee :=
  ⟨v.smooth,v.smooth.of_le (by simp),v.budget.2.1,fun a ha => v.budget.2.2 a (ha.trans below)⟩

private theorem registered_quadratic_rate_paid (A V priorFee : ForcingSeedRate) (same : V.loss = priorFee.loss)
    {h δ τ x : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ δ) (paid : (A.plus V).Pays h δ τ 1 x) :
    let B : ForcingSeedRate := ⟨A.coefficient+V.coefficient,A.loss⟩
    (B.plus priorFee).Pays h δ τ 1 x := by
  intro B
  refine ⟨paid.nonneg,paid.bound.trans ?_⟩
  have coeff : ((A.plus V).coefficient:ℝ) ≤ ((B.plus priorFee).coefficient:ℝ) :=
    NNReal.coe_le_coe.mpr (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ priorFee.coefficient from bot_le))
  have eq : (A.plus V).loss = (B.plus priorFee).loss := congrArg (max A.loss) same
  unfold ForcingSeedRate.value
  rw [eq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeff (Real.rpow_nonneg hh _))
    (Real.rpow_nonneg hd _)

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
  (site : (MixedPhysicalSite κ «ι» n M)) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
  (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
local notation "L" => site.withMaterialPhases phase wave
local notation "d" => nativeGridFeedbackDepth n r
local notation "Q" => rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "R" => (fun i : Fin 3 ↦ (rawRates i).buffered)
local notation "P" => nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R Q (nativeGridCountRate «ι» n)
local notation "τ" => ((P).β+(P).η)
local notation "book" => prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R Q (nativeGridCountRate «ι» n)
local notation "rates" => prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R Q (nativeGridCountRate «ι» n) P
local notation "cap" => registeredQuadraticCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m (R 0) Q
local notation "order" => quarticFeedbackSourceOrder m d
local notation "grade" => quarticFeedbackBase m d
local notation "coarse" => (blockExponent r)
local notation "fine" => (blockExponent r+2*(P).β)
local notation "coarseRadius" => Real.sqrt (site.amplitude^coarse)

variable (o : «ι» → (E n)) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
  (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box)
local notation "Cuts" => (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
local notation "partition" => physicalGridPartition site.atlas site.center site.scale o b box enough
local notation "body" => (fun t : Cuts ↦ physicalGridSourceBody site.atlas site.center site.scale o b t.val.1 t.val.2)
local notation "search" => (fun t : Cuts ↦ nativeGridPaletteWindow L o b t.val.1 t.val.2)
variable (U : (MixedPhysicalWeight κ n M))
  (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
local notation "palette" => (fun t : Cuts ↦ fourierCellPrimaryPalette L U cover t.val.1 (search t))

local notation "base" => (fun c : Cuts ↦ c.val.1)
local notation "labels" => (fun c : Cuts ↦ selectedReturnWordSet (palette c) ((0:Fin 3).val+2) (body c) ((L).forcing U U U 0 (base c)))
local notation "slotCount" => Fintype.card (MixedGridEntries labels)
local notation "cell" => mixedGridCell labels
local notation "depth₀" => (d-520)
local notation "rows₀" => (grade 0+3+depth₀)
local notation "tariff₀" => ({(rates 0) with gap := 2*physicalFeedbackGain r} : MixedStageRates)

/-- A selected quadratic cell at the available derivative order. -/
structure RegisteredQuadraticWord (c : Cuts) (l : ↥(labels c)) (W : Word) : Prop where
  source : W.source = base c
  label : W.label = l.val
  phase : W.phase = (L).phase (base c)
  wave : W.wavelength = (L).wavelength (base c)
  samples : W.samples = body c
  outer : W.outerBody = body c
  inside : body c ⊆ W.domain
  band : W.exponent = coarse ∨ W.exponent = fine
  floor : site.amplitude^(P).detLoss ≤ ((Q).det 0:ℝ)*W.determinant
  blank : (R 0).words j β basis ({W.blank with seed := 1} : Word)
    ((L).chart W.source) (L).G (L).slope (L).amplitude rows₀

local notation "entry" => RegisteredQuadraticWord (q := q) j β basis site phase wave r m rawRates rawCost o b box U cover
local notation "stage" => MixedStageInput (Cut := Cuts) (q := q) j β basis L (R 0) tariff₀ (grade 0) depth₀ U U U 0 cover

/-- The actual returned fields have the same phase and wave register,
and their mean pays the later source orders at both bands. -/
def RegisteredQuadraticReturn (s : stage) : Prop :=
  (∀ a, let W := s.words a
    (W.exponent = coarse ∨ W.exponent = fine) ∧ site.amplitude^(P).detLoss ≤ ((Q).det 0:ℝ)*W.determinant ∧
    W.phase = (L).phase W.source ∧ W.wavelength = (L).wavelength W.source) ∧
  ∀ (k : Fin 3), 0 < k → ∀ y, (y = coarse ∨ y = fine) → ∀ a z, z ∈ (L).obs a →
    ∃ fee : ℝ, (rawCost.mean 0).Pays site.amplitude (L).δ τ 1 fee ∧
    ∀ t ≤ order k, (Real.sqrt (site.amplitude^y))^t*‖iteratedFDeriv ℝ (t+1)
      ((finiteNormalMean Finset.univ s.summands).field ∘ (((L).chart a).symm : X → M)) z‖ ≤ fee

local notation "receipt" => RegisteredQuadraticReturn j β basis site phase wave r m rawRates rawCost box U cover

include enough in
/-- Restrict the actual measured grid carriers before purchasing the
unit inverse. No higher derivative of a carrier is used here. -/
theorem registered_quadratic_inputs (inverse : MixedInverseRates) (C : MaterialGridKernelCosts)
    (calibrated : rawRates 0 = MaterialGridKernelCosts.rates basis inverse)
    (x Δ : Cuts → Row → ℝ) (collar : 2*materialGridRadius n b ≤ site.atlas.radius)
    (sizes : ∀ c (l : ↥(labels c)), 0 < Δ c l ∧ Δ c l ≤ 1 ∧
      materialGridRadius n b ≤ (C.spectralFraction j β basis inverse:ℝ)*Δ c l)
    (kinds : ∀ c (l : ↥(labels c)), x c l = coarse ∨ x c l = fine)
    (floors : ∀ c (l : ↥(labels c)), site.amplitude^(P).detLoss ≤ (rawCost.det 0:ℝ)*Δ c l)
    (material : ∀ c (l : ↥(labels c)), Metric.closedBall (nativeGridCenter (o (base c)) b c.val.2)
        (materialGridRadius n b) ⊆ (L).obs (base c) →
      MaterialGridCarrierSource (q := q) L j β basis inverse C rows₀ (base c) l
        (nativeGridCenter (o (base c)) b c.val.2) (materialGridRadius n b) (x c l) (Δ c l)) :
    ∀ c l, ∃ W : Word, entry c l W := by
  obtain ⟨_,seen,W,actual⟩ := exists_selected_material_grid_geometry (q := q) L o b box enough j β basis inverse C rows₀
    U U U 0 cover x Δ collar sizes material
  intro c l
  have row := actual c l (seen c l)
  refine ⟨W c l,row.origin,row.frequency,row.phase,row.wavelength,row.samples,row.outer.trans row.samples,?_,?_,?_,?_⟩
  · intro z hz
    apply row.solving
    rw [row.samples]
    exact hz
  · rw [row.exponent]; exact kinds c l
  · rw [row.determinant]
    apply rawCost.buffered_floor
    exact floors c l
  · dsimp only
    rw [calibrated,row.origin]
    exact row.raw

include enough in
/-- Solve on the selected quadratic spectrum. The outer support, labels,
mean, and the next two velocity orders are the ones of the physical
grid. The reduced depth affects only the number of inverse passes. -/
theorem exists_registered_quadratic_stage
    (meanData : MaterialGridMeanData (q:=q) j β basis site phase wave r m rawRates rawCost U U U 0)
    (supply : ∀ c l, ∃ W : Word, entry c l W) (zero : U.weight.mean = 0)
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarse ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fine) (amplitudeCap : site.amplitude ≤ cap)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : ∀ y : ℝ, (y = coarse ∨ y = fine) → ∀ a z, z ∈ (L).obs a →
      let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (L).observedVelocityWindow U a (order 0) w ((book).2 0) τ 0 z) :
    ∃ s : stage, receipt s ∧ (∀ a, (s.words a).label ∈ labels (s.cut a)) ∧
      (∀ a, (s.words a).source = (s.cut a).val.1 ∧
        (s.words a).outerBody = physicalGridSourceBody site.atlas site.center site.scale o b
          (s.cut a).val.1 (s.cut a).val.2) ∧
      Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rawRates rawCost U
        (s.output j β basis) U 1) := by
  classical
  choose geometry owns using supply
  let word := selectedGridWord L labels base geometry
  let readMask := fun (a : Fin slotCount) (y : X) ↦ partition (cell a) (((L).chart (word a).source).symm y)
  let out := fun a : Fin slotCount ↦ (word a).prepaidMaterialCell j L U U U 0 (readMask a) (order 0)
    ((Q).mask 0) ((book).2 0) ((book).2 1) ((book).2 2) τ
  have actual (a : Fin slotCount) : entry (cell a) (mixedGridIndex labels a).2 (word a) := by
    let e := mixedGridIndex labels a
    let W := geometry e.1 e.2
    have o := owns e.1 e.2
    have eq : word a = W := by
      change {W with source := base e.1,label := e.2.val,phase := (L).phase (base e.1),wavelength := (L).wavelength (base e.1)} = W
      rw [← o.phase,← o.wave,← o.source,← o.label]
    rw [eq]
    exact o
  have sub := (physicalGridPartition_spec site.atlas site.center site.scale o b box enough).2.1
  have maskSub (a : Fin slotCount) :
      (word a).domain ∩ tsupport (readMask a) ⊆ (word a).outerBody := by
    rw [(actual a).outer]
    exact (physicalGrid_mask_samples site.atlas site.center site.scale o b (base (cell a)) (cell a).val.2 site.smallScale
      (actual a).blank.inChart).1
  have points (a : Fin slotCount) (z : X) (hz : z ∈ (word a).samples ∩ tsupport (readMask a)) :
      Nonempty (MixedCellPointTables (word a) L U U U 0 (order 0) (readMask a) ((Q).mask 0)
        ((book).2 0) ((book).2 1) ((book).2 2) τ z) := by
    have geom := actual a
    have inBody : z ∈ body (cell a) := by rw [← geom.samples]; exact hz.1
    have observed := (physicalGridSourceBody_spec site.atlas site.center site.scale o b (base (cell a))
      (cell a).val.2 site.smallScale).2.1 inBody
    exact (word a).observedGridPointTable L o b (cell a).val.2 (order 0) small (fits _ geom.band)
      geom.blank.openDomain geom.blank.inChart z (geom.blank.sample hz.1) inBody U U U 0
      ((book).2 0) ((book).2 1) ((book).2 2) τ (primary _ geom.band _ z observed)
      (by simp) (by simp)
  have sourceWidth : (L).δ = (L).amplitude^fine := congrArg (fun y : ℝ ↦ site.amplitude^y) width
  have band (a : Fin slotCount) := registered_quadratic_band P (L).positive (L).small
    ((Q).determinant 0).property (actual a).floor (actual a).band
  have outside (a : Fin slotCount) (z : X) (hz : z ∈ (word a).domain) (off : z ∉ (word a).outerBody) :
      readMask a z = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ off (maskSub a ⟨hz,h⟩))).eq_of_nhds
  have geom (a : Fin slotCount) := registered_prepaid_geometry (word a) j β basis L (R 0) U
    (registered_quadratic_orders n r m).2.1
    (readMask a) ((Q).mask 0) ((book).2 0) ((book).2 1) ((book).2 2) τ (add_nonneg (P).beta_pos.le (P).eta_pos.le)
    (actual a).blank (outside a) (band a).2.1 (fun z hz ↦ (points a z hz).some)
  have inWindow (a : Fin slotCount) : ((L).chart (word a).source).symm '' (word a).outerBody ⊆ (L).window (word a).source := by
    rw [(actual a).outer]
    change ((L).chart (base (cell a))).symm '' body (cell a) ⊆ (L).window (base (cell a))
    erw [physicalGridSourceBody_inverse_image L o b (base (cell a)) (cell a).val.2]
    exact (physicalGridMask_tsupport site.atlas site.center site.scale o b _ _).trans (carry _)
  have inTarget (a : Fin slotCount) : (out a).body ⊆ ((L).chart (out a).source).target :=
    (mixedWordBody_subset (out a).forcing (geom a).compact.isClosed (geom a).input.2.2.1).trans
      ((geom a).sampledBody.trans ((geom a).sample.trans (geom a).inChart))
  have cutCount := mixedGrid_cutCount_of_partition site.chart (fun a ↦ (site.chart a).source) o b Cuts
    partition sub L j U U U 0 word cell readMask (fun _ _ _ h ↦ h) inTarget
  have gain := (registeredQuadraticCap_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m (R 0) Q).2.2
    (L).amplitude (L).positive amplitudeCap
  have mean := selectedGrid_meanBook j β basis site phase wave r m rawRates rawCost o b box enough U cover
    U U 0 geometry meanData (by simp) (by simp) (fun c l ↦ (owns c l).inside)
  let s : stage := {
    count := slotCount
    «words» := out
    cut := cell
    unique := mixedGridCell_label_injective labels
    «mask» := readMask
    reads := fun a k ↦ (word k).prepaidMaterialCell_reads j site phase wave U U U 0 (order 0) (readMask k)
      ((Q).mask 0) ((book).2 0) ((book).2 1) ((book).2 2) τ (actual k).blank.inChart a
    geometry := geom
    inWindow := inWindow
    band := fun a ↦ ⟨sourceWidth.trans_le (band a).1,(band a).2.1,(band a).2.2.1,
      by rw [sourceWidth]; exact (band a).2.2.2.1,(band a).2.2.2.2⟩
    depthGain := (registered_quadratic_orders n r m).2.2.2.2
    smallGain := gain.1
    reserve := nativeGridFeedbackParameters_reserve (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r m R Q (nativeGridCountRate «ι» n) 0 cover.loss loss
    seedBound := by
      intro a
      have pay := ((word a).prepaidMaterialCell_seed_value j L U U U 0 (order 0) (readMask a) ((Q).mask 0)
        ((book).2 0) ((book).2 1) ((book).2 2) τ (prepaidGridBase r Q (nativeGridCountRate «ι» n) 0)).le
      change _ ≤ ((((book).1 0).stageRates (prepaidGridBase r Q (nativeGridCountRate «ι» n) 0) τ).seed:ℝ)*
        (L).amplitude^(-(((book).1 0).stageRates (prepaidGridBase r Q (nativeGridCountRate «ι» n) 0) τ).seedLoss)*(L).δ^(-3*((0:Fin 3).val:ℝ)/2)
      rw [prepaidGridBook_stage (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R Q (nativeGridCountRate «ι» n) 0]
      exact pay
    cutCount := by
      intro a z _
      change _ ≤ (nativeGridCountRate «ι» n:ℝ)*(L).amplitude^(-(0:ℝ))
      rw [neg_zero,Real.rpow_zero,mul_one]
      have countBound : ((Finset.image cell (activeIntegerPacketModes (L).chart (fun a ↦ (out a).source)
          (fun a ↦ (out a).body) a z)).card : ℝ) ≤ (Fintype.card «ι» : ℝ) * 2 ^ n := cutCount a z
      simpa only [nativeGridCountRate, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] using countBound
    meanCount := meanData.count
    summands := meanData.summands
    meanValue := meanData.value
    meanError := meanData.error
    meanPosition := meanData.movement
    meanBook := mean
    meanMovement := meanData.paidPosition
    meanLast := meanData.paidError }
  refine ⟨s,⟨fun a ↦ ⟨(actual a).band,(actual a).floor,rfl,rfl⟩,?_⟩,
    (fun a ↦ (mixedGridIndex labels a).2.property), (fun a ↦ ⟨(actual a).source,(actual a).outer⟩),?_⟩
  · intro k hk y shape a z hz
    obtain ⟨fee,paid,rows⟩ := meanData.jets 0 rfl a z hz
    refine ⟨∑ u,fee u,paid,?_⟩
    intro t ht
    have smaller : Real.sqrt (site.amplitude^y) ≤ coarseRadius := by
      apply Real.sqrt_le_sqrt
      apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      rcases shape with h | h
      · exact h.ge
      · rw [h]; linarith only [(P).beta_pos]
    exact finiteNormalMean_observed_jet L meanData.summands a z hz t _ _ (Real.sqrt_nonneg _) smaller fee
      (fun u ↦ rows u t (ht.trans (quarticFeedback_earlier_order m d 0 k hk)))
  · refine ⟨selectedQuadratic_cubicMeanData j β basis site phase wave r m rawRates rawCost U
      (s.output j β basis) U cover zero ?_⟩
    intro a
    exact ⟨base (cell a),palette (cell a),body (cell a),(mixedGridIndex labels a).2.property⟩

#print axioms registered_quadratic_inputs
#print axioms exists_registered_quadratic_stage

local notation "velocity₀" => registeredQuadraticVelocity (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m R Q
local notation "reserve₀" => rawCost.registeredQuadraticReserve (velocity₀).coefficient
local notation "next₀" => (reserve₀).physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "more₀" => prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis m d R next₀ (nativeGridCountRate «ι» n)
local notation "slot₀" => (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis (R 0) (grade 0) depth₀ ((Q).det 0)).2

/-- The new coefficient is fixed before the state is observed.
The early parameter election is unchanged, and the next book pays
both the old first mean and the true shortened inverse. -/
theorem registered_quadratic_velocity_purchase :
    nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m R next₀ (nativeGridCountRate «ι» n) = P ∧
    ∀ h δ τ₀ x : ℝ, 0 ≤ h → 0 ≤ δ →
      ((rawCost.mean 0).plus velocity₀).Pays h δ τ₀ 1 x → ((more₀).2 1).Pays h δ τ₀ 1 x := by
  constructor
  · apply Coefficients.FlagStarRows.SmallPaths.original_native_grid_parameters_of_losses
      (Key₁:=κ) (Atlas₁:=«ι») (codim₁:=q) (Manifold₁:=M) j β basis r m
    · intro i
      rfl
    · rfl
    · rfl
    · intro i
      fin_cases i <;> rfl
  · intro h δ τ₀ x hh hd paid
    let original := (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis (R 0) (grade 0) d ((Q).det 0)).2
    let priorFee := mixedActiveSeedRate 2 (Q).primaryCount (ForcingSeedRate.fixed (nativeGridCountRate «ι» n))
      ((ForcingSeedRate.fixed ((Q).chart 0)).times (((book).1 0).positiveRate.times original))
    have eq : (slot₀).loss = original.loss :=
      (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
        j β basis (R 0) (grade 0) depth₀ ((Q).det 0)).2.trans
      (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
        j β basis (R 0) (grade 0) d ((Q).det 0)).2.symm
    have same : (velocity₀).loss = priorFee.loss := by
      let head := (ForcingSeedRate.fixed (nativeGridCountRate «ι» n)).loss +
        ((2:ℕ):ℝ≥0)*(Q).primaryCount.loss
      let prefixLoss := (ForcingSeedRate.fixed ((Q).chart 0)).loss
      let baseLoss := ((book).1 0).positiveRate.loss
      exact congrArg (fun u => head + (prefixLoss + (baseLoss + u))) eq
    exact registered_quadratic_rate_paid (rawCost.mean 0) velocity₀ priorFee same hh hd paid

variable (S₀ : stage) (k : Fin 3)
local notation "out" => S₀.output j β basis
local notation "tab" => (fun b ↦ WeightCarrierTable.integer (out).weight (out).label ((L).phase b) ((L).wavelength b))
local notation "rawFee" => mixedUnitFees (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis (R 0) (grade 0) depth₀
local notation "Nₖ" => (order k)

private theorem registered_quadratic_native_velocity
    (stored : receipt S₀) (small : site.amplitude ≤ cap)
    (later : 0 < k) (y : ℝ) (kind : y = coarse ∨ y = fine) (a : Fin S₀.count) :
    let W := S₀.words a
    let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    ∃ fee : ℝ, (ForcingJet Nₖ v W.domain W.samples
      (fun x ↦ (fullIntegerVelocityOperators (tab W.source) ((L).chart W.source) x (some a)).1) fee ∧
      ForcingJet Nₖ v W.domain W.samples
        (fun x ↦ (fullIntegerVelocityOperators (tab W.source) ((L).chart W.source) x (some a)).2) fee) ∧
      fee ≤ W.seed*(slot₀).value site.amplitude (L).δ τ 1 := by
  intro W v
  let raw := S₀.geometry a
  let e := (L).chart W.source
  have he := nativeChart_mem_maximalAtlas ((L).atlas.smoothChart W.source) ((L).center W.source) (L).scale
  have smooth := contMDiff_const_rescale (L).reference (L).smooth ((L).scale:ℝ)⁻¹
  have buy := (mixedUnitFees_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis (R 0) (grade 0) depth₀).2.2
  have paid := buy W e he (L).G smooth (L).slope site.amplitude (L).slope_ne site.positive
    (S₀.band a).2.2.1 (S₀.band a).2.1 raw
  have symbol : (tab W.source).phase a = materialIntegerPhase W.label W.phase W.wavelength := by
    change materialIntegerPhase W.label ((L).phase W.source) ((L).wavelength W.source) = _
    rw [(stored.1 a).2.2.1,(stored.1 a).2.2.2]
  let offer := exists_purchasedWord_velocity_proportional (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis (R 0) (grade 0) depth₀ ((Q).det 0)
  have capPaid := (registeredQuadraticCap_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m (R 0) Q).2.2 site.amplitude site.positive small
  have gain : offer.choose*((site.amplitude^W.exponent)/(Real.sqrt (site.amplitude^W.exponent)*W.determinant)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (S₀.band a).2.2.2.2 (zero_le_one.trans offer.choose_spec.choose_spec.1)).trans capPaid.2
  obtain ⟨fee,re,im,price⟩ := offer.choose_spec.choose_spec.2.2 W e he (L).G smooth (L).slope
    site.amplitude (L).δ coarse (P).β (P).η y (L).slope_le site.positive site.small
    (Real.rpow_pos_of_pos site.positive _) (P).beta_pos.le (P).eta_pos.le (stored.1 a).1 kind
    (S₀.band a).1 (S₀.band a).2.1 (S₀.band a).2.2.1 (S₀.band a).2.2.2.1 gain raw
    (rawFee).1 (rawFee).2 paid (out).weight (tab W.source) a rfl rfl symbol
  have below := quarticFeedback_earlier_order m d 0 k later
  exact ⟨fee,⟨registered_quadratic_charge below re,registered_quadratic_charge below im⟩,price⟩

private theorem registered_quadratic_modes
    (stored : receipt S₀) (small : site.amplitude ≤ cap) (later : 0 < k)
    (y : ℝ) (newKind : y = coarse ∨ y = fine)
    (primary : cover.countRate ≤ (Q).primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ ((Q).primaryCount.loss:ℝ)*τ)
    (b : «ι») (z : X) (hz : z ∈ (L).obs b) :
    let v : Pos := ⟨Real.sqrt ((L).amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos (L).positive _)⟩
    ∃ O : Set X, ∃ fees : Fin (out).weight.count → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L).chart b).target ∧
      (∀ a, ForcingJet Nₖ v O {z} (fun x ↦ (fullIntegerVelocityOperators (tab b) ((L).chart b) x (some a)).1) (fees a) ∧
        ForcingJet Nₖ v O {z} (fun x ↦ (fullIntegerVelocityOperators (tab b) ((L).chart b) x (some a)).2) (fees a)) ∧
      (velocity₀).Pays site.amplitude (L).δ τ 1 (∑ a,fees a) := by
  classical
  intro v
  have nativeFee := registered_quadratic_native_velocity j β basis site phase wave r m rawRates rawCost
    box U cover S₀ k stored small later y newKind
  have chartBudget := (rawCost.physicalAtlasPrices_spec L r m).2.2 0 k
  let active := activeIntegerPacketModes (L).chart (fun a ↦ (S₀.words a).source) (fun a ↦ (S₀.words a).body) b z
  have hw : (v:ℝ) ≤ 1 := by
    have y0 : 0 ≤ y := by
      rcases newKind with eq | eq
      · rw [eq]; exact (blockExponent_pos r).le
      · rw [eq]; linarith only [blockExponent_pos r,(P).beta_pos]
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one (L).positive.le (L).small y0)).trans_eq Real.sqrt_one
  choose fee jets single using nativeFee
  let incoming := ((book).1 0).positiveRate
  have bodyOut (a : Fin S₀.count) : (S₀.words a).body ⊆ (S₀.words a).outerBody :=
    mixedWordBody_subset (S₀.words a).forcing (S₀.geometry a).compact.isClosed (S₀.geometry a).input.2.2.1
  have target : z ∈ ((L).chart b).target := nativeOuterCutoff_support_in_chart ((L).atlas.supportCutoff b) _ _ hz
  obtain ⟨patch,opened,hit,nearby⟩ :=
    exists_primary_patch_at_observation (L).chart cover.source cover.body cover.closed b z target
  let O := patch ∩ ((L).chart b).target
  have openO : IsOpen O := opened.inter ((L).chart b).open_target
  let pool := integerObservedPrimaries (L).chart cover.source cover.body cover.primary b z
  have one (y : X) (hy : y ∈ O) := grid_velocities L U pool 1 b y (by
    intro a hySupport
    have inBody := hySupport.elim (fun hx ↦ cover.realBody a hx) (fun hx ↦ cover.imagBody a hx)
    have localSlot := nearby y hy.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ a,inBody⟩)
    exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters pool _).2
      (Or.inr ⟨cover.primary a,Finset.mem_image.mpr ⟨a,localSlot,rfl⟩,cover.label a⟩)))
  have letters (a : Fin S₀.count) (ha : a ∈ active) : (out).label a ∈ integerPrimaryWords pool 2 :=
    (S₀.words a).body_character j ((L).chart (S₀.words a).source) ((L).chart b) (S₀.geometry a).inChart
      ((bodyOut a).trans ((S₀.geometry a).sampledBody.trans ((S₀.geometry a).sample.trans (S₀.geometry a).inChart)))
      (U.carriers ((L).phase b) ((L).wavelength b)) (U.carriers ((L).phase b) ((L).wavelength b))
      (U.carriers ((L).phase b) ((L).wavelength b)) 0 pool openO ⟨hit,target⟩ target
      (Finset.mem_filter.mp ha).2 one (by simp) (by simp)
      (S₀.mask a) (fun y hy inChart _ ↦ S₀.reads b a y hy inChart)
  have primaryPaid : (Q).primaryCount.Pays (L).amplitude (L).δ τ 0 (pool.card:ℝ) := by
    refine ⟨Nat.cast_nonneg _,le_trans ?_ ((cover.count b z hz).trans ?_)⟩
    · dsimp only [pool]
      exact_mod_cast integerObservedPrimaries_card (L).chart cover.source cover.body cover.primary b z
    · simpa [ForcingSeedRate.value] using mul_le_mul (by exact_mod_cast primary :
          (cover.countRate:ℝ) ≤ (Q).primaryCount.coefficient)
        (Real.rpow_le_rpow_of_exponent_ge (L).positive (L).small
          (by linarith only [loss] : -((Q).primaryCount.loss:ℝ)*τ ≤ -(cover.loss:ℝ)))
        (Real.rpow_nonneg (L).positive.le _) (Q).primaryCount.coefficient.2
  apply MixedPhysicalWeight.returned_velocity_mode_window_of_occupied_seeds (S₀.output j β basis) site phase wave
    Nₖ v hw (fun a ↦ (S₀.words a).source)
    (fun a ↦ (S₀.words a).domain) (fun a ↦ (S₀.words a).samples) (fun a ↦ (S₀.words a).body)
    (fun a ↦ ⟨(S₀.geometry a).openDomain,(bodyOut a).trans (S₀.geometry a).sampledBody,
      (S₀.geometry a).sample,(S₀.geometry a).inChart,(Set.image_mono (bodyOut a)).trans (S₀.inWindow a)⟩)
    (fun a _ h ↦ h.elim (fun hx ↦ (S₀.piece j β basis a).paid.realSupport hx) (fun hx ↦ (S₀.piece j β basis a).paid.imagSupport hx))
    fee jets ((Q).chart 0) chartBudget (fun a ↦ (S₀.words a).seed) S₀.cut pool 2 0
    (Q).primaryCount (ForcingSeedRate.fixed (nativeGridCountRate «ι» n)) incoming slot₀ τ (add_nonneg (P).beta_pos.le (P).eta_pos.le) b z hz primaryPaid
  · apply ForcingSeedRate.fixed_pays (Nat.cast_nonneg _)
    have hcc := S₀.cutCount b z hz
    simp only [prepaidGridRates,ForcingSeedRate.stageRates,prepaidGridBase,neg_zero,Real.rpow_zero,mul_one] at hcc
    refine le_trans (le_of_eq ?_) hcc
    congr 1
  · exact letters
  · exact S₀.unique.injOn
  · intro a _
    refine ⟨(S₀.geometry a).seed_pos.le,?_⟩
    simpa only [incoming,ForcingSeedRate.value,prepaidGridRates,ForcingSeedRate.stageRates,
      ForcingSeedRate.positiveRate,neg_mul,Fin.val_castSucc] using S₀.seedBound a
  · exact fun a _ ↦ single a

/-- Both later sources can observe the very same quadratic output.
The primary count, word support and physical mean are read from that
output's own receipt. -/
theorem RegisteredQuadraticReturn.observed
    (stored : receipt S₀) (small : site.amplitude ≤ cap) (later : 0 < k)
    (primary : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (y : ℝ) (kind : y = coarse ∨ y = fine) (a : «ι») (z : X) (hz : z ∈ (L).obs a) :
    let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    (L).observedVelocityWindow (out) a Nₖ v ((more₀).2 1) τ 1 z := by
  intro v
  obtain ⟨meanFee,meanPaid,meanJet⟩ := stored.2 k later y kind a z hz
  obtain ⟨O,f,opened,hit,target,rows,pay⟩ := registered_quadratic_modes j β basis site phase wave r m
    rawRates rawCost box U cover S₀ k stored small later y kind primary loss a z hz
  obtain ⟨fees,full,spend⟩ :=
    MixedPhysicalWeight.returned_velocity_window_of_modes (out) site phase wave Nₖ v
      (rawCost.mean 0) velocity₀ (add_nonneg (P).beta_pos.le (P).eta_pos.le) 1 a z
      meanFee meanPaid meanJet O f opened hit target rows pay
  exact ⟨O,fees,opened,hit,target,full,(registered_quadratic_velocity_purchase (q:=q)
    j β basis site r m rawRates rawCost).2 _ _ _ _ site.positive.le (Real.rpow_nonneg site.positive.le _) spend⟩

#print axioms registered_quadratic_velocity_purchase
#print axioms RegisteredQuadraticReturn.observed

local notation "read₀" => (fun (W : Weight) (i old : Fin 3) ↦ ∀ y : ℝ, (y = coarse ∨ y = fine) →
  ∀ a z, z ∈ (L).obs a →
  let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  (L).observedVelocityWindow W a (order i) w ((book).2 old) τ old.val z)

/-- Read the actual fourth tensor from three velocity windows.
All three tables are restricted to the same open observation germ. -/
theorem registered_fourth_from_windows (B C : Weight) (width : site.exponent = fine)
    (primary : read₀ U 2 0) (readB : read₀ B 2 1) (readC : read₀ C 2 2)
    (a : «ι») (z : X) (hz : z ∈ (L).obs a) :
    let w : Pos := ⟨coarseRadius,Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
    let rate := quarticGramSeedRate (order 2) ((book).2 0) ((book).2 1) ((book).2 2) 2
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L).chart a).target ∧
      ForcingJet (order 2) w O {z}
        (A₀⁻¹ • chartTensorField ((L).chart a) (mixedFourthZeroTensor L U B C).val)
        ((rate.coefficient:ℝ)*site.amplitude^(coarse/64)) := by
  intro w A₀ rate
  let channels := fun W : Weight ↦ W.carriers ((L).phase a) ((L).wavelength a)
  obtain ⟨O₁,f₁,open₁,in₁,target₁,j₁,p₁⟩ := primary coarse (Or.inl rfl) a z hz
  obtain ⟨O₂,f₂,open₂,in₂,_,j₂,p₂⟩ := readB coarse (Or.inl rfl) a z hz
  obtain ⟨O₃,f₃,open₃,in₃,_,j₃,p₃⟩ := readC coarse (Or.inl rfl) a z hz
  let O := (O₁ ∩ O₂) ∩ O₃
  have opened : IsOpen O := (open₁.inter open₂).inter open₃
  have inside : z ∈ O := ⟨⟨in₁,in₂⟩,in₃⟩
  have sub₁ : O ⊆ O₁ := fun _ hy ↦ hy.1.1
  have sub₂ : O ⊆ O₂ := fun _ hy ↦ hy.1.2
  have sub₃ : O ⊆ O₃ := fun _ hy ↦ hy.2
  have sourceWidth : (L).δ = site.amplitude^fine := congrArg (fun y : ℝ ↦ site.amplitude^y) width
  rw [sourceWidth] at p₁ p₂ p₃
  have jet := normalized_fourth_seed_fee (e := coarse) (x := fine) (channels U) (channels B) (channels C) ((L).chart a)
    (order 2) w O {z} opened (Set.singleton_subset_iff.2 inside) f₁ f₂ f₃
    ((book).2 0) ((book).2 1) ((book).2 2) site.positive site.small (add_nonneg (P).beta_pos.le (P).eta_pos.le)
    (fullVelocityJetTable_restrict_domain j₁ sub₁) (fullVelocityJetTable_restrict_domain j₂ sub₂)
    (fullVelocityJetTable_restrict_domain j₃ sub₃) p₁ p₂ p₃
  have reserve : (rate.loss:ℝ)*τ+6*(P).β < coarse/64 :=
    nativeGridFeedbackParameters_fourth_reserve (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r m R Q (nativeGridCountRate «ι» n) (order 2)
  have bound : (rate.coefficient:ℝ)*site.amplitude^(coarse/32-(rate.loss:ℝ)*τ-3*(fine-coarse)) ≤
      (rate.coefficient:ℝ)*site.amplitude^(coarse/64) := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [reserve])) rate.coefficient.property
  refine ⟨O,opened,inside,sub₁.trans target₁,ForcingJet.congr opened (Set.singleton_subset_iff.2 inside)
    (jet.increase bound) ?_⟩
  intro y hy
  change A₀⁻¹ • chartTensorField ((L).chart a) (mixedFourthZeroTensor L U B C).val y =
    A₀⁻¹ • mixedFourthZeroForm L U B C a y
  exact congrArg (A₀⁻¹ • ·) (mixed_fourth_zero_tensor_chart site phase wave U B C a y (target₁ (sub₁ hy)))

local notation "coarseRead₀" => (fun (W : Weight) (i old : Fin 3) ↦
  ∀ a z, z ∈ (L).obs a →
  let w : Pos := ⟨Real.sqrt (site.amplitude^coarse),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  (L).observedVelocityWindow W a (order i) w ((book).2 old) τ old.val z)

/-- The fourth seed only reads the coarse germ at the final feedback order. -/
theorem registered_fourth_from_coarse_windows (B C : Weight) (width : site.exponent = fine)
    (primary : coarseRead₀ U 2 0) (readB : coarseRead₀ B 2 1) (readC : coarseRead₀ C 2 2)
    (a : «ι») (z : X) (hz : z ∈ (L).obs a) :
    let w : Pos := ⟨coarseRadius,Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
    let rate := quarticGramSeedRate (order 2) ((book).2 0) ((book).2 1) ((book).2 2) 2
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L).chart a).target ∧
      ForcingJet (order 2) w O {z}
        (A₀⁻¹ • chartTensorField ((L).chart a) (mixedFourthZeroTensor L U B C).val)
        ((rate.coefficient:ℝ)*site.amplitude^(coarse/64)) := by
  intro w A₀ rate
  let channels := fun W : Weight ↦ W.carriers ((L).phase a) ((L).wavelength a)
  obtain ⟨O₁,f₁,open₁,in₁,target₁,j₁,p₁⟩ := primary a z hz
  obtain ⟨O₂,f₂,open₂,in₂,_,j₂,p₂⟩ := readB a z hz
  obtain ⟨O₃,f₃,open₃,in₃,_,j₃,p₃⟩ := readC a z hz
  let O := (O₁ ∩ O₂) ∩ O₃
  have opened : IsOpen O := (open₁.inter open₂).inter open₃
  have inside : z ∈ O := ⟨⟨in₁,in₂⟩,in₃⟩
  have sub₁ : O ⊆ O₁ := fun _ hy ↦ hy.1.1
  have sub₂ : O ⊆ O₂ := fun _ hy ↦ hy.1.2
  have sub₃ : O ⊆ O₃ := fun _ hy ↦ hy.2
  have sourceWidth : (L).δ = site.amplitude^fine := congrArg (fun y : ℝ ↦ site.amplitude^y) width
  rw [sourceWidth] at p₁ p₂ p₃
  have jet := normalized_fourth_seed_fee (e := coarse) (x := fine) (channels U) (channels B) (channels C) ((L).chart a)
    (order 2) w O {z} opened (Set.singleton_subset_iff.2 inside) f₁ f₂ f₃
    ((book).2 0) ((book).2 1) ((book).2 2) site.positive site.small (add_nonneg (P).beta_pos.le (P).eta_pos.le)
    (fullVelocityJetTable_restrict_domain j₁ sub₁) (fullVelocityJetTable_restrict_domain j₂ sub₂)
    (fullVelocityJetTable_restrict_domain j₃ sub₃) p₁ p₂ p₃
  have reserve : (rate.loss:ℝ)*τ+6*(P).β < coarse/64 :=
    nativeGridFeedbackParameters_fourth_reserve (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r m R Q (nativeGridCountRate «ι» n) (order 2)
  have bound : (rate.coefficient:ℝ)*site.amplitude^(coarse/32-(rate.loss:ℝ)*τ-3*(fine-coarse)) ≤
      (rate.coefficient:ℝ)*site.amplitude^(coarse/64) := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [reserve])) rate.coefficient.property
  refine ⟨O,opened,inside,sub₁.trans target₁,ForcingJet.congr opened (Set.singleton_subset_iff.2 inside)
    (jet.increase bound) ?_⟩
  intro y hy
  change A₀⁻¹ • chartTensorField ((L).chart a) (mixedFourthZeroTensor L U B C).val y =
    A₀⁻¹ • mixedFourthZeroForm L U B C a y
  exact congrArg (A₀⁻¹ • ·) (mixed_fourth_zero_tensor_chart site phase wave U B C a y (target₁ (sub₁ hy)))

local notation "P₁" => nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
  j β basis r m R next₀ (nativeGridCountRate «ι» n)
local notation "fine₁" => (blockExponent r+2*(P₁).β)
local notation "τ₁" => ((P₁).β+(P₁).η)
local notation "rates₁" => prepaidGridRates (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
  j β basis r m d R next₀ (nativeGridCountRate «ι» n) P₁
local notation "cap₁" => prepaidGridCap (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
  j β basis r m d R next₀
local notation "later₁" => (fun (i : Fin 3) (V Z : Weight) ↦ MixedStageInput (Cut:=Cuts) (q:=q)
  j β basis L (R i) (rates₁ i) (grade i) d U V Z i cover)
local notation "ret₁" => MaterialGridReturn j β basis site phase wave r m rawRates reserve₀ box U cover
local notation "read₁" => (fun (W : Weight) (i old : Fin 3) ↦ ∀ y : ℝ, (y = coarse ∨ y = fine₁) →
  ∀ a z, z ∈ (L).obs a →
  let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  (L).observedVelocityWindow W a (order i) w ((more₀).2 old) τ₁ old.val z)

/-- The only change in depth occurs in the quadratic solve. Each
successor uses the actual preceding output at the original base grade. -/
structure RegisteredFeedbackHistory where
  second : stage
  secondReturn : receipt second
  third : later₁ 1 (second.output j β basis) U
  thirdReturn : ret₁ third
  thirdZero : (third.output j β basis).weight.mean = 0
  fourth : later₁ 2 (second.output j β basis) (third.output j β basis)
  fourthReturn : ret₁ fourth

local notation "fixed₁" => RegisteredFeedbackHistory (q:=q) j β basis site phase wave r m rawRates rawCost box U cover
local notation "inputs₁" => SelectedMaterialGridWords (q:=q) j β basis site phase wave r m rawRates reserve₀ o b box U cover

include enough in
/-- Select all three finite physical stages. The last mean is requested
only for the pair of outputs just purchased, with both its smoothness
and all normalized derivative estimates already proved. -/
theorem exists_registered_feedback_history
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarse ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fine) (can : site.amplitude ≤ cap) (canLater : site.amplitude ≤ cap₁)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : ∀ i : Fin 3, read₀ U i 0)
    (first : MaterialGridMeanData (q:=q) j β basis site phase wave r m rawRates rawCost U U U 0)
    (zero : U.weight.mean = 0) (supply : ∀ c l, ∃ W : Word, entry c l W)
    (secondWords : ∀ s : stage, receipt s → inputs₁ (s.output j β basis) U 1)
    (fourthData : ∀ (s : stage) (t : later₁ 1 (s.output j β basis) U),
      receipt s → ret₁ t → (t.output j β basis).weight.mean = 0 →
      let B := s.output j β basis
      let C := t.output j β basis
      let T := mixedFourthZeroTensor L U B C
      let w : Pos := ⟨coarseRadius,Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
      let rate := quarticGramSeedRate (order 2) ((more₀).2 0) ((more₀).2 1) ((more₀).2 2) 2
      (∀ a z, z ∈ (L).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L).chart a).target ∧
        ForcingJet (order 2) w O {z} (A₀⁻¹ • chartTensorField ((L).chart a) T.val)
          ((rate.coefficient:ℝ)*site.amplitude^(coarse/64))) →
      (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (SelectedMaterialGridForcing (q:=q) j β basis site phase wave r m rawRates reserve₀ o b box U cover B C 2)) :
    Nonempty fixed₁ := by
  obtain ⟨s,hs,_⟩ := exists_registered_quadratic_stage j β basis site phase wave r m rawRates rawCost
    o b box enough U cover first supply zero small fits width can loss carry (primary 0)
  let B := s.output j β basis
  have same : P₁ = P := (registered_quadratic_velocity_purchase (q:=q) j β basis site r m rawRates rawCost).1
  have width' : site.exponent = fine₁ := by rw [same]; exact width
  have fits' : ∀ y, y = coarse ∨ y = fine₁ → Real.sqrt (site.amplitude^y) ≤ b := by
    rw [same]
    exact fits
  have loss' : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ₁ := by rw [same]; exact loss
  have readU (i : Fin 3) : read₁ U i 0 := by
    intro y band
    rw [same] at band ⊢
    exact primary i y band
  have readB (i : Fin 3) (hi : 0 < i) : read₁ B i 1 := by
    intro y band
    rw [same] at band ⊢
    exact RegisteredQuadraticReturn.observed j β basis site phase wave r m rawRates rawCost box U cover
      s i hs can hi many loss y band
  have useB : (L).uses B ((L).forcing U U U 0) := s.uses_source j β basis
  let cubic := actualSecondReturn_cubicMeanData j β basis site phase wave r m rawRates reserve₀
    (R 0) tariff₀ (grade 0) depth₀ U U cover zero s
  obtain ⟨t,identity,ht⟩ := exists_selected_material_grid_stage j β basis site phase wave r m rawRates
    reserve₀ o b box enough U cover B U 1 cubic (secondWords s hs) (fun _ => useB) (by simp)
    small fits' width' canLater loss' carry (readU 1) (fun _ => readB 1 (by decide)) (by simp)
  let C := t.output j β basis
  have empty : (finiteNormalMean Finset.univ cubic.summands).field = 0 := by
    let means : Fin 0 → QuarticMeanField n M := fun i ↦ Fin.elim0 i
    change (finiteNormalMean Finset.univ means).field = 0
    simp [finiteNormalMean]
  have cubicZero : C.weight.mean = 0 := identity.trans empty
  have useC : (L).uses C ((L).forcing U B U 1) := t.uses_source j β basis
  have readC : read₁ C 2 2 :=
    MaterialGridReturn.observed j β basis site phase wave r m rawRates reserve₀ box U cover
      (1:Fin 2) 2 t ht width' canLater (by decide) (fun _ => useB) many loss'
  have jets := registered_fourth_from_windows (q:=q) j β basis site phase wave r m rawRates reserve₀
    U B C width' (readU 2) (readB 2 (by decide)) readC
  obtain ⟨fourth⟩ := fourthData s t hs ht cubicZero jets (by
    intro ob ho
    refine mixed_fourth_zero_tensor_regular L U B C _ ?_ ob ho
    intro a z hz
    obtain ⟨O,opened,hit,_,jet⟩ := jets a z hz
    exact ⟨O,opened,hit,jet.smooth⟩)
  obtain ⟨v,_,hv⟩ := exists_selected_material_grid_stage j β basis site phase wave r m rawRates
    reserve₀ o b box enough U cover B C 2 fourth.mean fourth.word (fun _ => useB) (fun _ => useC)
    small fits' width' canLater loss' carry (readU 2) (fun _ => readB 2 (by decide)) (fun _ => readC)
  exact ⟨⟨s,hs,t,ht,cubicZero,v,hv⟩⟩

#print axioms registered_fourth_from_windows
#print axioms exists_registered_feedback_history

/-- Settle the actual three outputs at the installed price four.
The quadratic coefficient is the one quoted at its shorter depth,
and both later coefficients use the increased velocity account. -/
theorem RegisteredFeedbackHistory.packet
    (history : fixed₁)
    (block : TransferBlock)
    (budget : 4*(4:ℝ) ≤ block.velocityPrice ∧ 4*4 + (2:ℝ)^m * (10*4^2) ≤ block.comparisonPrice)
    (primary : PrimaryFeedbackComponents L m 1 1) (same : primary.selected = U)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (move : ∀ i, (rawCost.meanMovement i:ℝ) ≤ 3) (error : ∀ i, (rawCost.meanError i:ℝ) ≤ 3)
    {D₀ u : ℝ} (unit : u ≤ 1)
    (paid : ∀ a gain : ℝ, a ≤ D₀ → 1/40 ≤ gain → a*site.amplitude^gain ≤ u) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := earlyMixedWeightPrices (κ:=κ) (q:=q) j β basis site.atlas win m d R rates₁
      rawCost.primaryCount.coefficient
    let early := earlyMixedPrice (κ:=κ) (q:=q) j β basis site.atlas win (R 0) tariff₀
      (grade 0) depth₀ 2 rawCost.primaryCount.coefficient
    registeredMixedSquares prices ≤ D₀ →
    early.1*site.amplitude^(3/160:ℝ) ≤ 1 → early.2*site.amplitude^(3/160:ℝ) ≤ 1 →
    ∃ W : QuarticPacketFamily n M, ∀ a z, z ∈ (L).obs a →
      Nonempty (QuarticPacketPrices W (L).demand (L).reference ((L).chart a) z block m
        (Real.sqrt site.amplitude) (L).σ site.amplitude (L).δ) := by
  intro win prices early fits earlyMove earlyLast
  have sameParams : P₁ = P := (registered_quadratic_velocity_purchase (q:=q) j β basis site r m rawRates rawCost).1
  have loss' : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ₁ := by rw [sameParams]; exact loss
  have original := registered_grid_loss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m R Q (nativeGridCountRate «ι» n) 0 cover.loss loss
  have tight (i : Fin 3) := registered_grid_loss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m R next₀ (nativeGridCountRate «ι» n) i cover.loss loss'
  have pos : 0 ≤ site.amplitude^(3/160:ℝ) := Real.rpow_nonneg site.positive.le _
  have short :
      let amount := mixedChainPrices (q:=q) j β basis L (R 0) tariff₀ (grade 0) depth₀ 2 cover.countRate
      amount.1*site.amplitude^(3/160:ℝ) ≤ 1 ∧ amount.2*site.amplitude^(3/160:ℝ) ≤ 1 := by
    intro amount
    have cmp : amount.1 ≤ early.1 ∧ amount.2 ≤ early.2 := by
      dsimp only [amount,early]
      rw [mixedChainPrices_eq_early j β basis site.atlas win L rfl rfl]
      exact earlyMixedPrice_monotone (κ:=κ) (q:=q) j β basis site.atlas win
        (R 0) tariff₀ (grade 0) depth₀ 2 many
    exact ⟨(mul_le_mul_of_nonneg_right cmp.1 pos).trans earlyMove,
      (mul_le_mul_of_nonneg_right cmp.2 pos).trans earlyLast⟩
  have discount (i : Fin 3) :
      let amount := mixedChainPrices (q:=q) j β basis L (R i) (rates₁ i) (grade i) d (i.val+2) cover.countRate
      amount.1*site.amplitude^(3/160:ℝ) ≤ 1 ∧ amount.2*site.amplitude^(3/160:ℝ) ≤ 1 := by
    intro amount
    have cmp : amount.1 ≤ (prices i).1 ∧ amount.2 ≤ (prices i).2 := by
      dsimp only [amount,prices,earlyMixedWeightPrices]
      rw [mixedChainPrices_eq_early j β basis site.atlas win L rfl rfl]
      exact earlyMixedPrice_monotone (κ:=κ) (q:=q) j β basis site.atlas win
        (R i) (rates₁ i) (grade i) d (i.val+2) many
    have rate := registered_mixed_discount site.positive unit paid prices fits i
    exact ⟨(mul_le_mul_of_nonneg_right cmp.1 pos).trans rate.1,
      (mul_le_mul_of_nonneg_right cmp.2 pos).trans rate.2⟩
  let second := history.second.registeredPaidStage j β basis original short
    (history.second.registered_mean_of_prices j β basis (move 0) (error 0))
  let third := history.third.registeredPaidStage j β basis (tight 1) (discount 1)
    (history.third.registered_mean_of_prices j β basis (move 1) (error 1))
  let fourth := history.fourth.registeredPaidStage j β basis (tight 2) (discount 2)
    (history.fourth.registered_mean_of_prices j β basis (move 2) (error 2))
  obtain ⟨W,selected,firstPrice⟩ := QuarticComponentSolve.exists_weight primary.componentSolve
  have weight : W = U.weight := (show W = primary.selected.weight from selected).trans (congrArg MixedPhysicalWeight.weight same)
  rw [weight] at firstPrice
  refine ⟨QuarticPacketFamily.ofWeights ![U.weight,second.output.weight,third.output.weight,fourth.output.weight],?_⟩
  exact quarticPacketPrices_of_paidStages L m d block U (fun _ => (4,4))
    second third fourth 1 1 firstPrice 4 4 (by norm_num) (by norm_num) (by norm_num) budget
    (fun _ => ⟨le_rfl,le_rfl⟩)

#print axioms RegisteredFeedbackHistory.packet

/-- At the actual shortened quadratic depth and the two original later
depths the estimates pay for the individual fields. The four forcing
tensors therefore come from the same selected weights. -/
theorem RegisteredFeedbackHistory.componentWeights
    (history : fixed₁)
    (primary : PrimaryFeedbackComponents L m 1 1) (same : primary.selected = U)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (move : ∀ i, (rawCost.meanMovement i:ℝ) ≤ 3) (error : ∀ i, (rawCost.meanError i:ℝ) ≤ 3)
    {D₀ u : ℝ} (unit : u ≤ 1)
    (paid : ∀ a gain : ℝ, a ≤ D₀ → 1/40 ≤ gain → a*site.amplitude^gain ≤ u) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := earlyMixedWeightPrices (κ:=κ) (q:=q) j β basis site.atlas win m d R rates₁
      rawCost.primaryCount.coefficient
    let early := earlyMixedPrice (κ:=κ) (q:=q) j β basis site.atlas win (R 0) tariff₀
      (grade 0) depth₀ 2 rawCost.primaryCount.coefficient
    registeredMixedSquares prices ≤ D₀ →
    early.1*site.amplitude^(3/160:ℝ) ≤ 1 → early.2*site.amplitude^(3/160:ℝ) ≤ 1 →
    ∃ parts : FeedbackComponentWeights L m (fun _ ↦ 4) (fun _ ↦ 4),
      parts.weights = ![U.weight,(history.second.output j β basis).weight,
        (history.third.output j β basis).weight,(history.fourth.output j β basis).weight] := by
  intro win prices early fits earlyMove earlyLast
  have sameParams : P₁ = P := (registered_quadratic_velocity_purchase (q:=q) j β basis site r m rawRates rawCost).1
  have loss' : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ₁ := by rw [sameParams]; exact loss
  have original := registered_grid_loss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m R Q (nativeGridCountRate «ι» n) 0 cover.loss loss
  have tight (i : Fin 3) := registered_grid_loss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m R next₀ (nativeGridCountRate «ι» n) i cover.loss loss'
  have pos : 0 ≤ site.amplitude^(3/160:ℝ) := Real.rpow_nonneg site.positive.le _
  have short :
      let amount := mixedChainPrices (q:=q) j β basis L (R 0) tariff₀ (grade 0) depth₀ 2 cover.countRate
      amount.1*site.amplitude^(3/160:ℝ) ≤ 1 ∧ amount.2*site.amplitude^(3/160:ℝ) ≤ 1 := by
    intro amount
    have cmp : amount.1 ≤ early.1 ∧ amount.2 ≤ early.2 := by
      dsimp only [amount,early]
      rw [mixedChainPrices_eq_early j β basis site.atlas win L rfl rfl]
      exact earlyMixedPrice_monotone (κ:=κ) (q:=q) j β basis site.atlas win
        (R 0) tariff₀ (grade 0) depth₀ 2 many
    exact ⟨(mul_le_mul_of_nonneg_right cmp.1 pos).trans earlyMove,
      (mul_le_mul_of_nonneg_right cmp.2 pos).trans earlyLast⟩
  have discount (i : Fin 3) :
      let amount := mixedChainPrices (q:=q) j β basis L (R i) (rates₁ i) (grade i) d (i.val+2) cover.countRate
      amount.1*site.amplitude^(3/160:ℝ) ≤ 1 ∧ amount.2*site.amplitude^(3/160:ℝ) ≤ 1 := by
    intro amount
    have cmp : amount.1 ≤ (prices i).1 ∧ amount.2 ≤ (prices i).2 := by
      dsimp only [amount,prices,earlyMixedWeightPrices]
      rw [mixedChainPrices_eq_early j β basis site.atlas win L rfl rfl]
      exact earlyMixedPrice_monotone (κ:=κ) (q:=q) j β basis site.atlas win
        (R i) (rates₁ i) (grade i) d (i.val+2) many
    have rate := registered_mixed_discount site.positive unit paid prices fits i
    exact ⟨(mul_le_mul_of_nonneg_right cmp.1 pos).trans rate.1,
      (mul_le_mul_of_nonneg_right cmp.2 pos).trans rate.2⟩
  exact feedbackComponents_of_discounted_returns (q:=q) (Cut:=Cuts) («d»:=d) (d₂:=depth₀) (d₃:=d) (d₄:=d) (cover:=cover)
    j β basis primary same history.second history.third history.fourth
    ⟨original,move 0,error 0,short⟩
    ⟨tight 1,move 1,error 1,discount 1⟩
    ⟨tight 2,move 2,error 2,discount 2⟩

#print axioms RegisteredFeedbackHistory.componentWeights

/-- The three finite sums use the same observation and the actual
incoming outputs. The shorter first solve and the enlarged later
coefficients have the same amplitude loss allowance. -/
theorem RegisteredFeedbackHistory.supported_seed_sum
    (history : fixed₁) (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (a : «ι») (z : X) (hz : z ∈ (L).obs a) :
    let x := ((L).chart a).symm z
    history.second.supportedReturnSeed j β basis x +
      history.third.supportedReturnSeed j β basis x +
      history.fourth.supportedReturnSeed j β basis x ≤
    registeredReturnSeedPrice rawCost.primaryCount.coefficient tariff₀ 0 (L).amplitude (L).δ +
      registeredReturnSeedPrice rawCost.primaryCount.coefficient (rates₁ 1) 1 (L).amplitude (L).δ +
      registeredReturnSeedPrice rawCost.primaryCount.coefficient (rates₁ 2) 2 (L).amplitude (L).δ := by
  intro x
  have sameParams : P₁ = P := (registered_quadratic_velocity_purchase (q:=q) j β basis site r m rawRates rawCost).1
  have loss' : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ₁ := by rw [sameParams]; exact loss
  have original := registered_grid_loss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m R Q (nativeGridCountRate «ι» n) 0 cover.loss loss
  have tight (i : Fin 3) := registered_grid_loss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m R next₀ (nativeGridCountRate «ι» n) i cover.loss loss'
  have useB := history.second.uses_source j β basis
  have useC := history.third.uses_source j β basis
  have b₂ := history.second.supportedReturnSeed_le j β basis many original a z hz
    (fun h => False.elim ((by decide : ¬ 1 ≤ (0:Fin 3).val) h))
    (fun h => False.elim ((by decide : ¬ 2 ≤ (0:Fin 3).val) h))
  have b₃ := history.third.supportedReturnSeed_le j β basis many (tight 1) a z hz
    (fun _ => useB) (fun h => False.elim ((by decide : ¬ 2 ≤ (1:Fin 3).val) h))
  have b₄ := history.fourth.supportedReturnSeed_le j β basis many (tight 2) a z hz
    (fun _ => useB) (fun _ => useC)
  exact add_le_add (add_le_add b₂ b₃) b₄

#print axioms RegisteredFeedbackHistory.supported_seed_sum

open Coefficients.FlagStarRows.SmallPaths

/-- Restricting the receiver jets does not move the kernel basis,
the covector or the observation ball. -/
def MaterialGridCarrierSource.atLowerOrder {site₀ : Site} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis J ℝ (StrongDual ℝ X)} {frame₀ : Module.Basis J ℝ F}
    {inverse : MixedInverseRates} {kernel : MaterialGridKernelCosts} {low high : ℕ}
    {chart : «ι»} {label : Row} {center : X} {radius exponent gap : ℝ}
    (a : MaterialGridCarrierSource (q:=q) site₀ tensor dual frame₀ inverse kernel high
      chart label center radius exponent gap) (below : low ≤ high) :
    MaterialGridCarrierSource (q:=q) site₀ tensor dual frame₀ inverse kernel low
      chart label center radius exponent gap :=
  {a with
    phaseJets := fun k hk bound => a.phaseJets k hk (bound.trans below)
    material := a.material.lower below}

local notation "chargedOrder" => (quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade r m)
    d (0:Fin 2).castSucc+3)
local notation "centre" => (fun c : Cuts ↦ nativeGridCenter (o (base c)) b c.val.2)
local notation "gridRadius" => materialGridRadius n b
local notation "activeWords" => (fun (V Z : Weight) (i : Fin 3) (c : Cuts) ↦
  selectedReturnWordSet (palette c) (i.val+2) (body c) ((L).forcing U V Z i (base c)))

variable (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)

/-- A carrier is needed only at a nonzero word whose entire underlying
primary support meets at *one* point of the physical source cell.
The datum is independent of the secondary and tertiary selections. -/
def RegisteredCellCarriers : Prop :=
  ∀ (a : «ι») (u : Fin n → ℤ) (i : Fin 3) (l : Row),
    l ∈ integerPrimaryWords (fourierCellPrimaryPalette L U cover a
      (nativeGridPaletteWindow L o b a u)) (i.val+2) → l ≠ 0 →
    (∃ z ∈ physicalGridSourceBody site.atlas site.center site.scale o b a u,
      ∀ key ∈ l.support, ∃ f, cover.primary f = key ∧
        ((L).chart a).symm z ∈ ((L).chart (cover.source f)).symm '' cover.body f) →
    ∃ x Δ : ℝ, (x = coarse ∨ x = fine) ∧
      Δ ≤ 1 ∧ site.amplitude^(P).detLoss ≤ (rawCost.det i:ℝ)*Δ ∧
      (Metric.closedBall (nativeGridCenter (o a) b u) gridRadius ⊆ (L).obs a →
        Nonempty (MaterialGridCarrierSource (q:=q) L j β basis (inverse i) (kernel i)
          chargedOrder a l (nativeGridCenter (o a) b u) gridRadius x Δ))

local notation "receivers" => RegisteredCellCarriers (q:=q) j β basis site phase wave r m
  rawRates rawCost o b U cover inverse kernel
local notation "angles" => (fun i : Fin 3 ↦ (kernel i).spectralFraction j β basis (inverse i))
local notation "reserveSize" => (∀ Δ : ℝ, site.amplitude^(P).detLoss ≤
  (commonMaterialDeterminantPrice rawCost.determinant:ℝ)*Δ →
    0 < Δ ∧ gridRadius ≤ (commonMaterialSpectralFraction angles:ℝ)*Δ)

private theorem registered_receiver_rows (physical : receivers) (size : reserveSize)
    (V Z : Weight) (i : Fin 3) (k : ℕ) (lower : k ≤ chargedOrder)
    (priorV : 1 ≤ i.val → (L).uses V ((L).forcing U U U 0))
    (priorZ : 2 ≤ i.val → (L).uses Z ((L).forcing U V U 1)) :
    ∃ x Δ : Cuts → Row → ℝ, ∀ c (l : ↥(activeWords V Z i c)),
      (x c l = coarse ∨ x c l = fine) ∧
      (0 < Δ c l ∧ Δ c l ≤ 1 ∧ gridRadius ≤ (angles i:ℝ)*Δ c l) ∧
      site.amplitude^(P).detLoss ≤ (rawCost.det i:ℝ)*Δ c l ∧
      (Metric.closedBall (centre c) gridRadius ⊆ (L).obs (base c) →
        Nonempty (MaterialGridCarrierSource (q:=q) L j β basis (inverse i) (kernel i)
          k (base c) l (centre c) gridRadius (x c l) (Δ c l))) := by
  classical
  have source (c : Cuts) (l : ↥(activeWords V Z i c)) :=
    physical (base c) c.val.2 i l.val
      (Finset.mem_filter.mp (orientIntegerRows_subset _ l.property)).1
      (selectedReturnWordSet_spec l.property).1
      (selected_word_common_primary_point L U V Z i cover (base c) (palette c) (body c)
        (physicalGridSourceBody_spec site.atlas site.center site.scale o b (base c) c.val.2
          site.smallScale).2.2 priorV priorZ l.val l.property)
  choose x Δ prices using source
  refine ⟨fun c l => if h : l ∈ activeWords V Z i c then x c ⟨l,h⟩ else 0,
    fun c l => if h : l ∈ activeWords V Z i c then Δ c ⟨l,h⟩ else 0,?_⟩
  intro c l
  simp only [dif_pos l.property]
  obtain ⟨band,one,floor,assemble⟩ := prices c l
  have positive : 0 < Δ c l := pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos site.positive _).trans_le floor) (rawCost.det i).2
  have enoughSize := size (Δ c l) (floor.trans (mul_le_mul_of_nonneg_right
    (le_commonMaterialDeterminantPrice rawCost.determinant i) positive.le))
  refine ⟨band,⟨positive,one,enoughSize.2.trans (mul_le_mul_of_nonneg_right
    (commonMaterialSpectralFraction_le angles i) positive.le)⟩,floor,?_⟩
  intro seen
  exact ⟨(assemble seen).some.atLowerOrder lower⟩

include enough in
/-- Select all three word tables using the one charged derivative order.
The reserve for the second velocity leaves the determinant and the
band election unchanged. -/
theorem registered_words_from_receivers
    (calibrated : ∀ i, rawRates i = MaterialGridKernelCosts.rates basis (inverse i))
    (collar : 2*gridRadius ≤ site.atlas.radius) (size : reserveSize) (physical : receivers) :
    (∀ c l, ∃ W : Word, entry c l W) ∧
    ∀ (V Z : Weight) (i : Fin 3), 0 < i →
      (1 ≤ i.val → (L).uses V ((L).forcing U U U 0)) →
      (2 ≤ i.val → (L).uses Z ((L).forcing U V U 1)) →
      inputs₁ V Z i := by
  have orders := registered_quadratic_orders n r m
  constructor
  · obtain ⟨x,Δ,data⟩ := registered_receiver_rows (q:=q) j β basis site phase wave r m rawRates rawCost
      o b box U cover inverse kernel physical size U U 0 rows₀ orders.1 (by simp) (by simp)
    exact registered_quadratic_inputs j β basis site phase wave r m rawRates rawCost o b box
      enough U cover (inverse 0) (kernel 0) (calibrated 0) x Δ collar
      (fun c l => (data c l).2.1) (fun c l => (data c l).1) (fun c l => (data c l).2.2.1)
      (fun c l seen => ((data c l).2.2.2 seen).some)
  · intro V Z i later priorV priorZ
    have rows : order i ≤ chargedOrder := by
      fin_cases i
      · exact False.elim (lt_irrefl _ later)
      · exact orders.2.2.1
      · exact orders.2.2.2.1
    obtain ⟨x,Δ,data⟩ := registered_receiver_rows (q:=q) j β basis site phase wave r m rawRates rawCost
      o b box U cover inverse kernel physical size V Z i (order i) rows priorV priorZ
    have same : P₁ = P :=
      (registered_quadratic_velocity_purchase (q:=q) j β basis site r m rawRates rawCost).1
    refine selectedGridInputs_of_material (q:=q) j β basis site phase wave r m rawRates reserve₀
      o b box enough U cover V Z i (inverse i) (kernel i) (calibrated i) x Δ collar
      (fun c l => (data c l).2.1) ?_ ?_ (fun c l seen => ((data c l).2.2.2 seen).some)
    · intro c l
      change x c l = coarse ∨ x c l = fine₁
      rw [same]
      exact (data c l).1
    · intro c l
      change site.amplitude^(P₁).detLoss ≤ (rawCost.det i:ℝ)*Δ c l
      rw [same]
      exact (data c l).2.2.1

#print axioms MaterialGridCarrierSource.atLowerOrder
#print axioms registered_words_from_receivers

include enough in
/-- The registered carriers pay all oscillatory words. Only the
normal mean itself is required when the cubic output is available. -/
theorem registered_feedback_from_carriers
    (calibrated : ∀ i, rawRates i = MaterialGridKernelCosts.rates basis (inverse i))
    (collar : 2*gridRadius ≤ site.atlas.radius) (size : reserveSize) (physical : receivers)
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarse ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fine) (can : site.amplitude ≤ cap) (canLater : site.amplitude ≤ cap₁)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : ∀ i : Fin 3, read₀ U i 0)
    (first : MaterialGridMeanData (q:=q) j β basis site phase wave r m rawRates rawCost U U U 0)
    (zero : U.weight.mean = 0)
    (fourthData : ∀ (s : stage) (t : later₁ 1 (s.output j β basis) U),
      receipt s → ret₁ t → (t.output j β basis).weight.mean = 0 →
      let B := s.output j β basis
      let C := t.output j β basis
      let T := mixedFourthZeroTensor L U B C
      let w : Pos := ⟨coarseRadius,Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
      let rate := quarticGramSeedRate (order 2) ((more₀).2 0) ((more₀).2 1) ((more₀).2 2) 2
      (∀ a z, z ∈ (L).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L).chart a).target ∧
        ForcingJet (order 2) w O {z} (A₀⁻¹ • chartTensorField ((L).chart a) T.val)
          ((rate.coefficient:ℝ)*site.amplitude^(coarse/64))) →
      (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rawRates reserve₀ U B C 2)) :
    Nonempty fixed₁ := by
  obtain ⟨firstWords,laterWords⟩ := registered_words_from_receivers (q:=q) j β basis site phase wave
    r m rawRates rawCost o b box enough U cover inverse kernel calibrated collar size physical
  refine exists_registered_feedback_history j β basis site phase wave r m rawRates rawCost
    o b box enough U cover small fits width can canLater many loss carry primary first zero firstWords ?_ ?_
  · intro s _
    exact laterWords _ U 1 (by decide) (fun _ => s.uses_source j β basis) (by simp)
  · intro s t hs ht cubic B C T w A₀ rate jets smooth
    obtain ⟨last⟩ := fourthData s t hs ht cubic jets smooth
    exact ⟨⟨laterWords B C 2 (by decide) (fun _ => s.uses_source j β basis)
      (fun _ => t.uses_source j β basis),last⟩⟩

#print axioms registered_feedback_from_carriers

/-- A discount set before the two physical spectra are chosen. -/
def radialPairLimit (x y : ℝ × ℝ) : Pos :=
  let fee := max (max |x.1| |x.2|) (max |y.1| |y.2|)
  have nn : 0 ≤ fee := (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  ⟨fixedSourceThreshold fee (3/160) 1,
    (fixedSourceThreshold_spec nn (by norm_num : (0:ℝ)<3/160) zero_lt_one).1⟩

theorem radial_pair_discounts (x y : ℝ × ℝ) {a : ℝ} (hp : 0 < a)
    (below : a ≤ (radialPairLimit x y:ℝ)) :
    (x.1*a^(3/160:ℝ) ≤ 1 ∧ x.2*a^(3/160:ℝ) ≤ 1) ∧
    (y.1*a^(3/160:ℝ) ≤ 1 ∧ y.2*a^(3/160:ℝ) ≤ 1) := by
  let fee := max (max |x.1| |x.2|) (max |y.1| |y.2|)
  have nn : 0 ≤ fee := (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have one (v : ℝ) (hv : |v| ≤ fee) : v*a^(3/160:ℝ) ≤ 1 := by
    have paid := (fixedSourceThreshold_spec nn (by norm_num : (0:ℝ)<3/160) zero_lt_one).2.2
      a 1 hp below zero_lt_one le_rfl 1 le_rfl |v| (abs_nonneg v) hv
    rw [one_mul,pow_one,mul_comm] at paid
    exact (mul_le_mul_of_nonneg_right (le_abs_self v) (Real.rpow_nonneg hp.le _)).trans paid
  exact ⟨⟨one _ ((le_max_left _ _).trans (le_max_left _ _)),
    one _ ((le_max_right _ _).trans (le_max_left _ _))⟩,
    one _ ((le_max_left _ _).trans (le_max_right _ _)),
    one _ ((le_max_right _ _).trans (le_max_right _ _))⟩

def registeredRadialReturnCap (A : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry A)
    (r₀ m₀ : ℕ) (raw₀ : Fin 3 → MixedInverseRates) (cost₀ : NativeGridSeedCosts)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (frame : Module.Basis J ℝ F) : Pos :=
  let depth := nativeGridFeedbackDepth n r₀
  let K := cost₀.physicalAtlasPrices A win.window win.closed win.inside r₀ m₀
  let buffered := fun i : Fin 3 => (raw₀ i).buffered
  let count := nativeGridCountRate «ι» n
  let extra := registeredQuadraticVelocity (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    tensor dual frame r₀ m₀ buffered K
  let nextCost := (cost₀.registeredQuadraticReserve extra.coefficient).physicalAtlasPrices
    A win.window win.closed win.inside r₀ m₀
  let parameters := fun T => nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    tensor dual frame r₀ m₀ buffered T count
  let table := fun T => prepaidGridRates (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    tensor dual frame r₀ m₀ depth buffered T count (parameters T)
  let short := { (table K 0) with gap := 2*physicalFeedbackGain r₀ }
  let early := earlyMixedPrice (κ:=κ) (q:=q) tensor dual frame A win (buffered 0) short
    (quarticFeedbackBase m₀ depth 0) (depth-520) 2 cost₀.primaryCount.coefficient
  let later := earlyMixedWeightPrices (κ:=κ) (q:=q) tensor dual frame A win m₀ depth
    buffered (table nextCost) cost₀.primaryCount.coefficient 1
  radialPairLimit early later

set_option maxHeartbeats 6500000 in
include enough in
/-- Stop the measured construction after the cubic step. Both spectra
retain their selected labels. The normalized fourth jet uses just the
three purchased velocities and no fourth-order mean. -/
theorem registered_radial_pair_from_carriers
    (calibrated : ∀ i, rawRates i = MaterialGridKernelCosts.rates basis (inverse i))
    (collar : 2*gridRadius ≤ site.atlas.radius) (size : reserveSize) (physical : receivers)
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarse ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fine) (can : site.amplitude ≤ cap) (canLater : site.amplitude ≤ cap₁)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : ∀ i : Fin 3, read₀ U i 0)
    (first : MaterialGridMeanData (q:=q) j β basis site phase wave r m rawRates rawCost U U U 0)
    (zero : U.weight.mean = 0)
    (move : ∀ i, (rawCost.meanMovement i:ℝ) ≤ 3) (error : ∀ i, (rawCost.meanError i:ℝ) ≤ 3) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let limit := registeredRadialReturnCap (κ:=κ) (q:=q) site.atlas win r m rawRates rawCost j β basis
    let live := (site.fourthExit r).withMaterialPhases phase wave
    let w : Pos := ⟨coarseRadius,Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
    let rate := quarticGramSeedRate (order 2) ((more₀).2 0) ((more₀).2 1) ((more₀).2 2) 2
    ∃ B C : Weight, C.weight.mean = 0 ∧ C.hasLetterOrder 3 ∧
      (∀ i, ∃ (a : «ι») (p : Finset κ) (O : Set X),
        B.label i ∈ selectedReturnWordSet p 2 O (live.forcing U U U 0 a)) ∧
      (∀ i, ∃ (a : «ι») (p : Finset κ) (O : Set X),
        C.label i ∈ selectedReturnWordSet p 3 O (live.forcing U B U 1 a)) ∧
      (∀ a z, z ∈ site.obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart a).target ∧
        ForcingJet (order 2) w O {z}
          (A₀⁻¹ • chartTensorField (site.chart a) (mixedFourthZeroTensor live U B C).val)
          ((rate.coefficient:ℝ)*site.amplitude^(coarse/64))) ∧
      (site.amplitude ≤ (limit:ℝ) →
        ∃ second : PaidQuarticStage L (grade 0) U U U 0 (4,4),
        ∃ third : PaidQuarticStage L (grade 1) U second.output U 1 (4,4),
          second.output = B ∧ third.output = C) := by
  classical
  intro win limit live w A₀ rate
  obtain ⟨supply,laterWords⟩ := registered_words_from_receivers (q:=q) j β basis site phase wave
    r m rawRates rawCost o b box enough U cover inverse kernel calibrated collar size physical
  obtain ⟨s,hs,labels₂,_⟩ := exists_registered_quadratic_stage j β basis site phase wave r m rawRates rawCost
    o b box enough U cover first supply zero small fits width can loss carry (primary 0)
  let B := s.output j β basis
  have same : P₁ = P := (registered_quadratic_velocity_purchase (q:=q) j β basis site r m rawRates rawCost).1
  have width' : site.exponent = fine₁ := by rw [same]; exact width
  have fits' : ∀ y, y = coarse ∨ y = fine₁ → Real.sqrt (site.amplitude^y) ≤ b := by
    rw [same]
    exact fits
  have loss' : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ₁ := by rw [same]; exact loss
  have readU (i : Fin 3) : read₁ U i 0 := by
    intro y band
    rw [same] at band ⊢
    exact primary i y band
  have readB (i : Fin 3) (hi : 0 < i) : read₁ B i 1 := by
    intro y band
    rw [same] at band ⊢
    exact RegisteredQuadraticReturn.observed j β basis site phase wave r m rawRates rawCost box U cover
      s i hs can hi many loss y band
  have useB : (L).uses B ((L).forcing U U U 0) := s.uses_source j β basis
  let cubic := actualSecondReturn_cubicMeanData j β basis site phase wave r m rawRates reserve₀
    (R 0) tariff₀ (grade 0) depth₀ U U cover zero s
  have words₃ := laterWords B U 1 (by decide) (fun _ => useB) (by simp)
  let ex := fun c : Cuts ↦ fun l : Row ↦
    if h : l ∈ activeWords B U 1 c then ((words₃ c ⟨l,h⟩).choose).exponent else 0
  obtain ⟨t,identity,ht,labels₃⟩ := exists_selected_material_grid_stage_with_exponent
    j β basis site phase wave r m rawRates reserve₀ o b box enough U cover B U 1 cubic ex
    (fun c l => ⟨(words₃ c l).choose,(words₃ c l).choose_spec,by simp [ex,l.property]⟩)
    (fun _ => useB) (by simp) small fits' width' canLater loss' carry (readU 1)
    (fun _ => readB 1 (by decide)) (by simp)
  let C := t.output j β basis
  have empty : (finiteNormalMean Finset.univ cubic.summands).field = 0 := by
    let means : Fin 0 → QuarticMeanField n M := fun i ↦ Fin.elim0 i
    change (finiteNormalMean Finset.univ means).field = 0
    simp [finiteNormalMean]
  have cubicZero : C.weight.mean = 0 := identity.trans empty
  have useC : (L).uses C ((L).forcing U B U 1) := t.uses_source j β basis
  have readC : read₁ C 2 2 :=
    MaterialGridReturn.observed j β basis site phase wave r m rawRates reserve₀ box U cover
      (1:Fin 2) 2 t ht width' canLater (by decide) (fun _ => useB) many loss'
  have jets := registered_fourth_from_windows (q:=q) j β basis site phase wave r m rawRates reserve₀
    U B C width' (readU 2) (readB 2 (by decide)) readC
  refine ⟨B,C,cubicZero,?_,?_,?_,jets,?_⟩
  · intro i
    obtain ⟨word,_⟩ := Finset.mem_filter.mp (orientIntegerRows_subset _ (labels₃ i).1)
    exact ⟨palette (t.cut i),word⟩
  · intro i
    exact ⟨base (s.cut i),palette (s.cut i),body (s.cut i),labels₂ i⟩
  · intro i
    exact ⟨base (t.cut i),palette (t.cut i),body (t.cut i),(labels₃ i).1⟩
  intro below
  let prices := earlyMixedWeightPrices (κ:=κ) (q:=q) j β basis site.atlas win m d R rates₁
    rawCost.primaryCount.coefficient
  let early := earlyMixedPrice (κ:=κ) (q:=q) j β basis site.atlas win (R 0) tariff₀
    (grade 0) depth₀ 2 rawCost.primaryCount.coefficient
  obtain ⟨⟨earlyMove,earlyLast⟩,later⟩ := radial_pair_discounts early (prices 1) site.positive below
  have original := registered_grid_loss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m R Q (nativeGridCountRate «ι» n) 0 cover.loss loss
  have tight (i : Fin 3) := registered_grid_loss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis r m R next₀ (nativeGridCountRate «ι» n) i cover.loss loss'
  have pos : 0 ≤ site.amplitude^(3/160:ℝ) := Real.rpow_nonneg site.positive.le _
  have short :
      let amount := mixedChainPrices (q:=q) j β basis L (R 0) tariff₀ (grade 0) depth₀ 2 cover.countRate
      amount.1*site.amplitude^(3/160:ℝ) ≤ 1 ∧ amount.2*site.amplitude^(3/160:ℝ) ≤ 1 := by
    intro amount
    have cmp : amount.1 ≤ early.1 ∧ amount.2 ≤ early.2 := by
      dsimp only [amount,early]
      rw [mixedChainPrices_eq_early j β basis site.atlas win L rfl rfl]
      exact earlyMixedPrice_monotone (κ:=κ) (q:=q) j β basis site.atlas win
        (R 0) tariff₀ (grade 0) depth₀ 2 many
    exact ⟨(mul_le_mul_of_nonneg_right cmp.1 pos).trans earlyMove,
      (mul_le_mul_of_nonneg_right cmp.2 pos).trans earlyLast⟩
  have discount (i : Fin 3) (hi : i = 1) :
      let amount := mixedChainPrices (q:=q) j β basis L (R i) (rates₁ i) (grade i) d (i.val+2) cover.countRate
      amount.1*site.amplitude^(3/160:ℝ) ≤ 1 ∧ amount.2*site.amplitude^(3/160:ℝ) ≤ 1 := by
    intro amount
    have cmp : amount.1 ≤ (prices i).1 ∧ amount.2 ≤ (prices i).2 := by
      dsimp only [amount,prices,earlyMixedWeightPrices]
      rw [mixedChainPrices_eq_early j β basis site.atlas win L rfl rfl]
      exact earlyMixedPrice_monotone (κ:=κ) (q:=q) j β basis site.atlas win
        (R i) (rates₁ i) (grade i) d (i.val+2) many
    subst i
    exact ⟨(mul_le_mul_of_nonneg_right cmp.1 pos).trans later.1,
      (mul_le_mul_of_nonneg_right cmp.2 pos).trans later.2⟩
  let second := s.registeredPaidStage j β basis original short
    (s.registered_mean_of_prices j β basis (move 0) (error 0))
  let third := t.registeredPaidStage j β basis (tight 1) (discount 1 rfl)
    (t.registered_mean_of_prices j β basis (move 1) (error 1))
  exact ⟨second,third,rfl,rfl⟩

#print axioms registeredRadialReturnCap
#print axioms registered_radial_pair_from_carriers
end CriticalEmbedding.Convergence
end
