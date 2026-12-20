import CriticalEmbedding.Installation.TerminalPrepaidTemplateAggregate

/-!
# Prepaid template columns on terminal rooms (slim `PrepaidContext` assembler)

Splits Stage 3 (`actual` tables, spectral nodes, native velocities, diagonal errors, and exact
weights) into tiny standalone declarations on `ctx : PrepaidContext`, then assembles the
public `native_prepaid_template_columns` preserving the exact signature and return structure
consumed by `TerminalSampledShape.lean`.
-/

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500
set_option linter.unusedSectionVars false
set_option linter.defProp false

open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms MeasureTheory
open scoped Classical BigOperators ContDiff Topology Matrix.Norms.Elementwise InnerProductSpace TensorProduct Bundle MeasureTheory NNReal ENNReal Manifold

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation _root_.CriticalEmbedding.Endpoint
  CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
  NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
  CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
  GlobalEmbedding.Upgrade SignedPencilScratch CriticalEmbedding.ThirdBatch06 Module

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

namespace PrepaidContext

universe uM uIdx uX uTile

variable {n : ℕ} {M : Type uM} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M]
  {Idx : Type uIdx} {X : Type uX} {S : Type} {k dim : ℕ} {Tile : Idx → Type uTile}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (ctx : PrepaidContext n M Idx X S k dim Tile)

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

attribute [local irreducible] nativeAngularColumn nativeAngularLocalMenu nativeAngularSlot nativeAngularMass
  compactMaterialHaar NativeAngularField.unitColumn nativeMeanGraphRead nativeMeanResponse
  PhysicalMeanMenu.fullMean PhysicalMeanMenu.intensity

abbrev tube := Classical.choice (exists_gaussianSourceTube ctx.K0 (tsupport ctx.unitCutoff.cutoff) ctx.coreRoom.choose
  (isCompact_closedBall _ _) ctx.unitCutoff.compact ctx.coreRoom.choose_spec.1 ctx.buffered)

theorem coreInside : ctx.coreRoom.choose ⊆ ctx.ep.target :=
  fun _ hx => ctx.upd.inside (ctx.onD (ctx.coreRoom.choose_spec.2.2.1 hx).1.1)

def actualSource (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) :=
  ctx.siteCentered s.val (Finset.mem_filter.mp s.property).2 ctx.K0 (isCompact_closedBall _ _)
    (ctx.inW.trans (ctx.subWindow s)) ctx.unitCutoff.cutoff ctx.unitCutoff.smooth ctx.unitCutoff.compact
    (fun u hu => ctx.unitCutoff.plateau (ctx.unitCutoff.includes (by simpa only [mem_closedBall, dist_zero_right] using hu.le))) t

def actualPlace (maximal : ctx.ep ∈ maximalAtlas IM ∞ M)
    (x : Model) (hx : x ∈ ctx.K0) (d : {b : ℝ // 0 < b}) (ρ : ℝ) (hr : ρ ≠ 0) (small : |(d : ℝ) / ρ| ≤ ctx.tube.cap)
    (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) (θ : ↥(ctx.srcBody s t)) :=
  (ctx.actualSource s t).2 ctx.coreRoom.choose ctx.coreInside ctx.tube maximal x hx d ρ hr small θ

def actualColumn (maximal : ctx.ep ∈ maximalAtlas IM ∞ M)
    (x : Model) (hx : x ∈ ctx.K0) (d : {b : ℝ // 0 < b}) (ρ : ℝ) (hr : ρ ≠ 0) (small : |(d : ℝ) / ρ| ≤ ctx.tube.cap)
    (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) :=
  let raw := (ctx.actualSource s t).1
  let track := fun θ : ↥(ctx.srcBody s t) => (x, ctx.siteShift s.val t x + ctx.a • θ.val)
  prepaid_actual_column_step ctx.upd raw.choose raw.choose_spec.1 (ctx.materials s t).1.choose_spec.choose
    track x (d : ℝ) (fun θ => (ctx.actualPlace maximal x hx d ρ hr small s t θ).choose) ((ctx.rows s).column x t)
    ((ctx.materials s t).2.1 x hx (d : ℝ))
    (fun θ => let eq := raw.choose_spec.2.2.2 x hx θ (d : ℝ); ⟨eq.2.2.1, eq.2.2.2.1, eq.2.2.2.2.2⟩)
    (fun θ => (ctx.actualPlace maximal x hx d ρ hr small s t θ).choose_spec.2.2.2.1)

def actualFamily (maximal : ctx.ep ∈ maximalAtlas IM ∞ M)
    (x : Model) (hx : x ∈ ctx.K0) (d : {b : ℝ // 0 < b}) (ρ : ℝ) (hr : ρ ≠ 0) (small : |(d : ℝ) / ρ| ≤ ctx.tube.cap) :=
  let Ω := Σ s : ↥ctx.participants, Σ t : ↥(ctx.templates.tags s.val), ↥(ctx.srcBody s t)
  prepaid_actual_family_step (ep := ctx.ep)
    (fun θ : Ω => (ctx.actualPlace maximal x hx d ρ hr small θ.1 θ.2.1 θ.2.2).choose) ctx.coreRoom.choose
    (fun θ => let h := (ctx.actualPlace maximal x hx d ρ hr small θ.1 θ.2.1 θ.2.2).choose_spec
      ⟨h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)

def actualSchedule (maximal : ctx.ep ∈ maximalAtlas IM ∞ M) (ν : ℝ) (nonneg : 0 ≤ ν) (short : ν < 1) :=
  let positive : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ^ ν ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)] with d hd
    exact (Real.rpow_pos_of_pos hd ν).ne'
  let available := exists_gaussian_radius_width ctx.tube.cap ctx.tube.positive (gaussian_power_effective_radius short) positive
  let cap := min 1 available.choose
  let uniform := fun (d : ℝ) (hd : d ∈ Ioc 0 cap) =>
    let p : {b : ℝ // 0 < b} := ⟨d, hd.1⟩
    let scale := available.choose_spec.2 d ⟨hd.1, hd.2.trans (min_le_right _ _)⟩
    let bounded : d ∈ Icc (0 : ℝ) 1 := ⟨hd.1.le, hd.2.trans (min_le_left _ _)⟩
    let hρ : d ^ ν ∈ Icc (0 : ℝ) 1 := ⟨(Real.rpow_pos_of_pos hd.1 ν).le, Real.rpow_le_one hd.1.le bounded.2 nonneg⟩
    let original := fun (x : Model) (hx : x ∈ ctx.K0) (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) (θ : ↥(ctx.srcBody s t)) =>
      And.intro (ctx.actualPlace maximal x hx p (d ^ ν) scale.1 scale.2 s t θ)
        (fun (J : ℕ) (Y : Set Model) => (ctx.materials s t).2.2.2 x hx θ.val θ.property d bounded J (d ^ ν) hρ Y)
    And.intro hρ (And.intro scale.2 original)
  And.intro (lt_min zero_lt_one available.choose_spec.1) uniform

abbrev profileCost (J : ℕ) (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) :=
  (ctx.materials s t).1.choose_spec.choose.positionPrice (J + 1)

abbrev totalProfilePrice (J : ℕ) :=
  ∑ s : ↥ctx.participants, ∑ t : ↥(ctx.templates.tags s.val), ctx.profileCost J s t

theorem profileCostBound (J : ℕ) (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) :
    ctx.profileCost J s t ≤ ctx.totalProfilePrice J :=
  (Finset.single_le_sum (s := Finset.univ) (f := ctx.profileCost J s) (fun _ _ => zero_le _) (Finset.mem_univ t)).trans
    (Finset.single_le_sum (s := Finset.univ) (f := fun s => ∑ t : ↥(ctx.templates.tags s.val), ctx.profileCost J s t)
      (fun _ _ => zero_le _) (Finset.mem_univ s))

def actualSampled (maximal : ctx.ep ∈ maximalAtlas IM ∞ M)
    (x : Model) (hx : x ∈ ctx.K0) (d : {b : ℝ // 0 < b}) (short : (d : ℝ) ≤ 1)
    (ρ : ℝ) (positive : 0 < ρ) (unit : ρ ≤ 1) (small : |(d : ℝ) / ρ| ≤ ctx.tube.cap)
    (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) (θ : ↥(ctx.srcBody s t)) (J : ℕ) :=
  let raw := (ctx.actualSource s t).1
  let ground := (ctx.materials s t).1.choose_spec.choose_spec
  let paid := raw.choose_spec.2.2.2 x hx θ (d : ℝ)
  let receipt := ctx.actualPlace maximal x hx d ρ positive.ne' small s t θ
  let track := (x, ctx.siteShift s.val t x + ctx.a • θ.val)
  let hJ := prepaid_actual_sampled_jets raw.choose (ctx.materials s t).1.choose_spec.choose
    raw.choose_spec.1 (raw.choose_spec.2.1.trans ground.2.1.symm)
    raw.choose_spec.2.2.1 ground.2.2.1 x θ d ρ J track
    paid.2.2.2.1 paid.2.2.2.2.1 paid.2.2.2.2.2 receipt.choose
    receipt.choose_spec.2.2.2.2.2.2.1 receipt.choose_spec.2.2.2.2.2.2.2.1
    ((ctx.materials s t).2.2.2 x hx θ.val θ.property (d : ℝ) ⟨d.property.le, short⟩ (J + 1) ρ ⟨positive.le, unit⟩
      (GaussianPrimary.offset receipt.choose.center receipt.choose.width '' receipt.choose.footprint)).2
  let output := native_sampled_fixed_source receipt.choose J (ctx.profileCost J s t) hJ.1 hJ.2
  And.intro output (output.choose_spec.2.2.2.1.le.trans (ctx.profileCostBound J s t))

def actualTables (maximal : ctx.ep ∈ maximalAtlas IM ∞ M) :=
  let power := fun (ν : ℝ) (hν : 0 ≤ ν) (short : ν < 1) =>
    let original := ctx.actualSchedule maximal ν hν short
    let realized := fun (d : ℝ) hd =>
      let reached := original.2 d hd
      fun (x : Model) (hx : x ∈ ctx.K0) (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) (θ : ↥(ctx.srcBody s t)) (J : ℕ) =>
        ctx.actualSampled maximal x hx ⟨d, hd.1⟩ (hd.2.trans (min_le_left _ _)) (d ^ ν) (Real.rpow_pos_of_pos hd.1 ν)
          reached.1.2 reached.2.1 s t θ J
    And.intro original.1 realized
  And.intro ctx.profileCostBound (And.intro (ctx.actualSampled maximal) power)

abbrev Tag := Σ s : ↥ctx.templates.sites, ↥(ctx.templates.tags s)
abbrev cellAt (k : ctx.Tag) := ctx.siteCell k.1 k.2
abbrev feeAt (k : ctx.Tag) : ℝ := (ctx.cellAt k).constant / ctx.a * (4 * (2 * ((ctx.cellAt k).cutoff : ℝ) + 3))
abbrev bodyAt (k : ctx.Tag) := ctx.siteBody k.1 k.2
abbrev sourceAt (k : ctx.Tag) := ctx.siteLaw k.1 k.2
abbrev amountAt (k : ctx.Tag) : ℝ := (ctx.sourceAt k (ctx.bodyAt k)).toReal

theorem positiveMass (k : ctx.Tag) : 0 < ctx.amountAt k := by
  letI : (ctx.sourceAt k).IsAddHaarMeasure := ctx.haar _ _ _ _
  exact ENNReal.toReal_pos (ctx.mass _ _ _ _).ne' ((ctx.compactBody _ _ _ _).measure_lt_top).ne

theorem nonnegativeFee (k : ctx.Tag) : 0 ≤ ctx.feeAt k :=
  mul_nonneg (div_nonneg (ctx.facts.guards ctx.index (ctx.siteLab k.1 k.2)).2.2.2.le ctx.ha.le) (by positivity)

abbrev electedFloor := native_finite_ground_spectral_floor ctx.amountAt ctx.feeAt ctx.positiveMass ctx.nonnegativeFee

def actualNodes (maximal : ctx.ep ∈ maximalAtlas IM ∞ M)
    (x : Model) (hx : x ∈ ctx.K0) (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) :=
  let k : ctx.Tag := ⟨s.val, t⟩
  let ν := compactMaterialHaar (ctx.bodyAt k) (ctx.sourceAt k)
  letI : (ctx.sourceAt k).IsAddHaarMeasure := ctx.haar _ _ _ _
  let marginal : ν univ = ctx.sourceAt k (ctx.bodyAt k) := by
    have h := congrArg (fun law : Measure (NativeMarkSource 96 (ctx.cellAt k).d) => law univ)
      (compactMaterialHaar_spec (ctx.bodyAt k) (ctx.sourceAt k) (ctx.compactBody _ _ _ _)).2
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] using h
  let pos : 0 < ν univ := by rw [marginal]; exact ctx.mass _ _ _ _
  let data := (ctx.elected s).2.1 x (ctx.subWindow s (ctx.inW hx)) t
  let fits : ctx.electedFloor.choose ≤ min 1 ((ν univ).toReal / (2 * (ctx.feeAt k + 1))) := by
    rw [marginal]; exact ctx.electedFloor.choose_spec.2.2 k
  let point := (data.1.2 univ pos).2.2 ctx.electedFloor.choose ctx.electedFloor.choose_spec.1 fits
  let real := fun (d : {b : ℝ // 0 < b}) (short : (d : ℝ) ≤ 1) (ρ : ℝ) (positive : 0 < ρ) (unit : ρ ≤ 1)
      (small : |(d : ℝ) / ρ| ≤ ctx.tube.cap) (J : ℕ) =>
    ctx.actualSampled maximal x hx d short ρ positive unit small s t point.choose J
  And.intro data.1 (And.intro point (And.intro (data.2 point.choose) real))

def actualSpectral (maximal : ctx.ep ∈ maximalAtlas IM ∞ M) :=
  And.intro ctx.electedFloor.choose_spec.1 (And.intro ctx.electedFloor.choose_spec.2.1 (ctx.actualNodes maximal))

abbrev Active := Σ s : ↥ctx.participants, ↥(ctx.templates.tags s.val)
abbrev mCard : ℕ := Fintype.card ctx.Active
abbrev activeName : Fin ctx.mCard ≃ ctx.Active := (Fintype.equivFin ctx.Active).symm

theorem activeCount : ctx.mCard ≤ ∑ s : ↥ctx.templates.sites, (ctx.templates.tags s).card := by
  simpa only [mCard, Active, Fintype.card_sigma, Fintype.card_coe] using ctx.aggAmount

abbrev activeKey (i : Fin ctx.mCard) : ctx.Tag := ⟨(ctx.activeName i).1.val, (ctx.activeName i).2⟩
abbrev activeMarginal (i : Fin ctx.mCard) := compactMaterialHaar (ctx.bodyAt (ctx.activeKey i)) (ctx.sourceAt (ctx.activeKey i))

theorem activeMassOf (i : Fin ctx.mCard) : ctx.activeMarginal i univ = ENNReal.ofReal (ctx.amountAt (ctx.activeKey i)) := by
  let k := ctx.activeKey i
  letI : (ctx.sourceAt k).IsAddHaarMeasure := ctx.haar _ _ _ _
  have h := congrArg (fun μ₀ : Measure (NativeMarkSource 96 (ctx.cellAt k).d) => μ₀ univ)
    (compactMaterialHaar_spec (ctx.bodyAt k) (ctx.sourceAt k) (ctx.compactBody _ _ _ _)).2
  have hm : ctx.activeMarginal i univ = ctx.sourceAt k (ctx.bodyAt k) := by
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] using h
  exact hm.trans (ENNReal.ofReal_toReal ((ctx.compactBody _ _ _ _).measure_lt_top).ne).symm

abbrev activeMagnitude (C : ℝ) (k : ctx.Active) :=
  (isCompact_closedBall ctx.y ctx.radius).exists_bound_of_continuousOn
    (((ctx.rows k.1).intensity_smooth C k.2).continuousOn.mono (ctx.inW.trans (ctx.subWindow k.1)))

abbrev activeFrequency (k : ctx.Active) :=
  let T₀ := (ctx.materials k.1 k.2).1.choose_spec.choose
  T₀.compactParameters.exists_bound_of_continuousOn T₀.smoothMark.frequency.continuous.continuousOn

abbrev activeRate (upper : Fin ctx.mCard → ℝ) (J : ℕ) (i : Fin ctx.mCard) : ℝ :=
  Real.sqrt (ctx.amountAt (ctx.activeKey i)) * Real.sqrt (upper i) *
    (ctx.profileCost J (ctx.activeName i).1 (ctx.activeName i).2 : ℝ) *
    (1 + (2 : ℝ) ^ J * max 0 (ctx.activeFrequency (ctx.activeName i)).choose)

def actualWithWeights (maximal : ctx.ep ∈ maximalAtlas IM ∞ M)
    (x : Model) (hx : x ∈ ctx.K0) (d : {b : ℝ // 0 < b}) (short : (d : ℝ) ≤ 1)
    (ρ : ℝ) (positive : 0 < ρ) (unit : ρ ≤ 1) (small : |(d : ℝ) / ρ| ≤ ctx.tube.cap) (J : ℕ)
    (intensity upper : Fin ctx.mCard → ℝ) (bright : ∀ i, 0 < intensity i) (capped : ∀ i, intensity i ≤ upper i) :=
  let Ω := Σ s : ↥ctx.participants, Σ t : ↥(ctx.templates.tags s.val), ↥(ctx.srcBody s t)
  let atTag := fun i : Fin ctx.mCard => ctx.actualNodes maximal x hx (ctx.activeName i).1 (ctx.activeName i).2
  let pick : Fin ctx.mCard → Ω := fun i => ⟨(ctx.activeName i).1, (ctx.activeName i).2, (atTag i).2.1.choose⟩
  let origin := ctx.actualFamily maximal x hx d ρ positive.ne' small
  let G := origin.choose.select pick
  let made := fun i : Fin ctx.mCard => ctx.actualPlace maximal x hx d ρ positive.ne' small (pick i).1 (pick i).2.1 (pick i).2.2
  let site := fun i : Fin ctx.mCard => (made i).choose
  let original : ∀ i, G.realPosition i = (site i).realPosition ∧ G.imagPosition i = (site i).imagPosition :=
    fun i => ⟨(origin.choose_spec (pick i)).1, (origin.choose_spec (pick i)).2.1⟩
  let receipt := fun i : Fin ctx.mCard => (atTag i).2.2.2 d short ρ positive unit small J
  let raw := fun i : Fin ctx.mCard => (receipt i).1.choose
  let thin (i : Fin ctx.mCard) : ((raw i).spatial : ℝ) ≤ 1 := by
    rw [(receipt i).1.choose_spec.2.1, (made i).choose_spec.2.2.1]; exact short
  let cap (i : Fin ctx.mCard) : Real.sqrt (ctx.amountAt (ctx.activeKey i)) * Real.sqrt (intensity i) * ((raw i).profile : ℝ) *
      (1 + (2 : ℝ) ^ J * ‖(raw i).frequency‖) ≤ ctx.activeRate upper J i := by
    let k := ctx.activeName i
    have freq : ‖(raw i).frequency‖ ≤ max 0 (ctx.activeFrequency k).choose := by
      let θ := (pick i).2.2
      have parameter := (ctx.materials k.1 k.2).1.choose_spec.choose_spec.2.2.2.2.1
        x hx θ.val θ.property (d : ℝ) (show (d : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨d.property.le, short⟩)
      rw [(receipt i).1.choose_spec.2.2.1, (made i).choose_spec.2.2.2.1,
        ((ctx.actualSource k.1 k.2).1.choose_spec.2.2.2 x hx θ (d : ℝ)).2.2.1]
      exact ((ctx.activeFrequency k).choose_spec _ parameter).trans (le_max_right _ _)
    rw [(receipt i).1.choose_spec.2.2.2.1]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (capped i)) (Real.sqrt_nonneg _)) (ctx.profileCost J k.1 k.2).property)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left freq (by positivity))) (by positivity) (by positivity)
  let velocities := native_selected_ground_velocity G site original
    (fun i => ↥(ctx.bodyAt (ctx.activeKey i))) ctx.activeMarginal (fun i => ctx.amountAt (ctx.activeKey i))
    intensity ctx.activeMassOf (fun i => ctx.positiveMass (ctx.activeKey i)) bright J raw thin (ctx.activeRate upper J) cap
  And.intro (fun i : Fin ctx.mCard => And.intro (atTag i).2.1.choose_spec.2 (atTag i).2.2.1) velocities

def actualNative (maximal : ctx.ep ∈ maximalAtlas IM ∞ M) :=
  let integer := fun (x : Model) (hx : x ∈ ctx.K0) (d : {b : ℝ // 0 < b}) (short : (d : ℝ) ≤ 1)
      (ρ : ℝ) (positive : 0 < ρ) (unit : ρ ≤ 1) (small : |(d : ℝ) / ρ| ≤ ctx.tube.cap) (J : ℕ)
      (C : ℝ) (enough : ctx.aggCommonPositive.choose ≤ C) =>
    let intensity := fun i : Fin ctx.mCard => (ctx.rows (ctx.activeName i).1).intensity C x (ctx.activeName i).2
    let bright (i : Fin ctx.mCard) : 0 < intensity i :=
      zero_lt_one.trans ((ctx.aggCommonPositive.choose_spec.2.choose_spec.2.2.2 C enough).1
        (ctx.activeName i).1 (ctx.activeName i).2 x (ctx.buffered hx))
    let upper := fun i : Fin ctx.mCard => max 0 (ctx.activeMagnitude C (ctx.activeName i)).choose
    let capped (i : Fin ctx.mCard) : intensity i ≤ upper i :=
      ((le_abs_self (intensity i)).trans
        (by simpa only [Real.norm_eq_abs] using (ctx.activeMagnitude C (ctx.activeName i)).choose_spec x hx)).trans (le_max_right _ _)
    ctx.actualWithWeights maximal x hx d short ρ positive unit small J intensity upper bright capped
  And.intro ctx.activeCount integer

def actualFunding (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) :=
  (ctx.elected s).2.2.1 ctx.K0 (isCompact_closedBall _ _) (ctx.inW.trans (ctx.subWindow s)) t

def actualDiagonal (maximal : ctx.ep ∈ maximalAtlas IM ∞ M) :=
  let radial := fun (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) => (ctx.actualFunding s t).1
  let sectionPrice := fun (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) => (ctx.actualFunding s t).2
  let lawAt := fun (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) => compactMaterialHaar (ctx.srcBody s t) (ctx.srcLaw s t)
  let sampledMean := fun (C : ℝ) (x : Model) (hx : x ∈ ctx.K0) =>
    prepaid_actual_sampledMean_step ctx.upd ctx.rows
      (fun s t => (lawAt s t).real univ • (radial s t).choose x (ctx.actualNodes maximal x hx s t).2.1.choose) ctx.a C
      (fun s t => max 0 (ctx.activeMagnitude C (⟨s, t⟩ : ctx.Active)).choose)
      (fun _ _ => le_max_left _ _)
      (fun s t => (by simpa only [Real.norm_eq_abs] using (ctx.activeMagnitude C (⟨s, t⟩ : ctx.Active)).choose_spec x hx).trans (le_max_right _ _))
      (fun s t => (radial s t).choose_spec.2.choose)
      (fun s t => (lawAt s t).real univ)
      (fun s t => (radial s t).choose_spec.2.choose_spec.2.2 x hx (ctx.actualNodes maximal x hx s t).2.1.choose)
      (fun v hv => (ctx.aggFull (fun _ => C)).2 x (ctx.inW hx) v hv)
  let centerRaw := fun (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) =>
    let receipt := ctx.earlyRaw s.val t
    let member := receipt.1.choose_spec.2.1
      (show ctx.par ctx.y ∈ ctx.ray.choose ∩ tsupport (ctx.templates.part s.val) from
        ⟨interior_subset (ctx.ray.choose_spec.2.1 ctx.base), (Finset.mem_filter.mp s.property).2⟩)
    let small : ctx.a ≤ (ctx.cellAt ⟨s.val, t⟩).scale := ctx.har.trans
      ((ctx.facts.windows ctx.index (ctx.siteLab s.val t)).2.2.1)
    receipt.2.2 (ctx.par ctx.y) (interior_subset member) ctx.a ⟨ctx.ha.le, small⟩
      (ctx.actualNodes maximal ctx.y (Metric.mem_closedBall_self ctx.positiveRadius.le) s t).2.1.choose
  let atSection := fun (x : Model) (hx : x ∈ ctx.K0) (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) =>
    let θ := (ctx.actualNodes maximal x hx s t).2.1.choose
    (sectionPrice s t).choose_spec.2 (ctx.siteRawAt s.val t x) ⟨x, hx, rfl⟩ ctx.a ⟨ctx.ha.le, ctx.har⟩ θ.val θ.property
  And.intro (And.intro ctx.earlyRaw centerRaw) (And.intro (And.intro sectionPrice atSection) (And.intro radial sampledMean))

def actualExactTable (maximal : ctx.ep ∈ maximalAtlas IM ∞ M) :=
  let primarySlot : ↥ctx.participants := ⟨ctx.primary, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, subset_tsupport _ ctx.selected.choose_spec.ne'⟩⟩
  let pointRoom := Metric.ball ctx.y ctx.radius ∩ (ctx.V ∩ ctx.par ⁻¹' interior ctx.ray.choose)
  let roomOpen : IsOpen pointRoom := Metric.isOpen_ball.inter (ctx.rawOn.continuousOn.isOpen_inter_preimage ctx.openV isOpen_interior)
  let atOrigin : ctx.y ∈ pointRoom := ⟨Metric.mem_ball_self ctx.positiveRadius, ctx.hy, ctx.ray.choose_spec.2.1 ctx.base⟩
  let exactNodes := fun (x : Model) (belongs : x ∈ pointRoom) =>
    let hx : x ∈ ctx.K0 := Metric.ball_subset_closedBall belongs.1
    let hxD := ctx.onD belongs.2.1
    let fiber := (ctx.upd.row x).ker
    let coord := (stdOrthonormalBasis ℝ fiber).repr.toContinuousLinearEquiv
    let draw := fun (k : ctx.Active) => (ctx.actualNodes maximal x hx k.1 k.2).2.1.choose
    let pointColumn := fun (k : ctx.Active) => (ctx.actualFunding k.1 k.2).1.choose x (draw k)
    let H := fun (i : Fin ctx.mCard) => ctx.amountAt (ctx.activeKey i) • pointColumn (ctx.activeName i)
    let vector := fun (i : Fin ctx.mCard) => coord (ctx.upd.projectMean x hxD (H i))
    let target := coord (ctx.upd.projectMean x hxD (ctx.upd.forcing x))
    let hit : ctx.par x ∈ tsupport (ctx.templates.part ctx.primary) := subset_tsupport _ (ctx.inW hx).1.2.ne'
    let cover := (ctx.elected primarySlot).2.2.2 x (ctx.subWindow primarySlot (ctx.inW hx)) (interior_subset belongs.2.2) hit
    let signs (u) (nu : u ≠ 0) := show ∃ i, 0 < inner ℝ (vector i) u from by
      obtain ⟨v, nonzero, tested⟩ := native_kernel_metric_test ctx.upd hxD coord u nu
      obtain ⟨t, observed⟩ := cover v nonzero
      let i := ctx.activeName.symm ⟨primarySlot, t⟩
      have mark : 0 < pointColumn ⟨primarySlot, t⟩ v := by
        change 0 < (ctx.actualFunding primarySlot t).1.choose x (draw ⟨primarySlot, t⟩) v
        rw [(ctx.actualFunding primarySlot t).1.choose_spec.1]; exact observed (draw ⟨primarySlot, t⟩)
      have actualH : 0 < H i v := by
        change 0 < ctx.amountAt (ctx.activeKey i) * pointColumn (ctx.activeName (ctx.activeName.symm ⟨primarySlot, t⟩)) v
        rw [ctx.activeName.apply_symm_apply]; exact mul_pos (ctx.positiveMass (ctx.activeKey i)) mark
      have orth := metricKernelProjection_orthogonal (ctx.upd.metric x) (ctx.upd.row x) ((ctx.upd.metric x).symm (H i)) v.val v.property
      change ctx.upd.metric x ((ctx.upd.metric x).symm (H i) - (ctx.upd.projectMean x hxD (H i) : S)) v = 0 at orth
      rw [map_sub, ContinuousLinearMap.sub_apply, ContinuousLinearEquiv.apply_symm_apply] at orth
      exact ⟨i, actualH.trans_eq ((sub_eq_zero.mp orth).trans ((tested (ctx.upd.projectMean x hxD (H i))).trans (real_inner_comm _ _)))⟩
    let first := (ctx.templates.info.2.2 ctx.primary).2.2.1
    letI : Nonempty (Fin ctx.mCard) := ⟨ctx.activeName.symm ⟨primarySlot, ⟨first.choose, first.choose_spec⟩⟩⟩
    let aim := target - ∑ i, vector i
    let z₀ := matrixExponentialMomentInverse vector aim
    let weight := fun i => 1 + Real.exp (inner ℝ (vector i) z₀)
    let solved := native_exact_positive_node_weights vector signs target
    let rec := prepaid_actual_exactNodes_step ctx.upd hxD H signs
    let baseline := ∑ i, weight i
    let prices := fun (d : {b : ℝ // 0 < b}) (short : (d : ℝ) ≤ 1) (ρ : ℝ) (pos : 0 < ρ) (unit : ρ ≤ 1)
        (small : |(d : ℝ) / ρ| ≤ ctx.tube.cap) (J : ℕ) =>
      ctx.actualWithWeights maximal x hx d short ρ pos unit small J weight (fun _ => baseline)
        (fun i => zero_lt_one.trans (solved.1 i)) solved.2.2
    And.intro signs (And.intro solved (And.intro rec.1 (And.intro rec.2 prices)))
  And.intro roomOpen (And.intro atOrigin exactNodes)

def actualBlock (maximal : ctx.ep ∈ maximalAtlas IM ∞ M) :=
  And.intro
    (And.intro
      (And.intro
        (And.intro
          (And.intro
            (And.intro (fun (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) => (ctx.actualSource s t).1)
              (And.intro (ctx.actualPlace maximal) (And.intro (ctx.actualColumn maximal)
                (And.intro (ctx.actualFamily maximal) (ctx.actualSchedule maximal)))))
            (ctx.actualTables maximal))
          (ctx.actualSpectral maximal))
        (ctx.actualNative maximal))
      (ctx.actualDiagonal maximal))
    (ctx.actualExactTable maximal)

end PrepaidContext

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

attribute [local irreducible] nativeAngularColumn nativeAngularLocalMenu nativeAngularSlot nativeAngularMass
  compactMaterialHaar NativeAngularField.unitColumn nativeMeanGraphRead nativeMeanResponse
  PhysicalMeanMenu.fullMean PhysicalMeanMenu.intensity

/-- Public assembler preserving the exact call signature and return structure consumed by
`TerminalSampledShape.lean` while keeping every internal stage modular and low-parameter. -/
def native_prepaid_template_columns
    {Idx X : Type*} {S : Type} {k : ℕ} (Tile : Idx → Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S ≃ₗ[ℝ] SymmetricSquare Model) (gm : S ≃L[ℝ] StrongDual ℝ S) (gmPos : ∀ v : S, v ≠ 0 → 0 < gm v v)
    (coords : Module.Basis (Fin n) ℝ Model)
    (K : ∀ i, Tile i → Set X) (C : Idx → X → S →L[ℝ] CriticalEmbedding.E k)
    (D₁ : Idx → X → Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k) (E₀ : ∀ i l, (↥(K i l)) × S → ℝ)
    (μ : Idx → ℝ → X × S → ∀ d, Measure (NativeMarkSource 96 d))
    (L : Idx → ℝ → X × S → ∀ d, Set (NativeMarkSource 96 d))
    (i₀ : Idx) (l₀ : Tile i₀) (compact : IsCompact (K i₀ l₀))
    (cn : ContinuousOn (C i₀) (K i₀ l₀)) (cd : ContinuousOn (D₁ i₀) (K i₀ l₀))
    (ce : Continuous (E₀ i₀ l₀)) (epos : ∀ key v, v ≠ 0 → 0 < E₀ i₀ l₀ (key, v))
    (resc : ∀ key v (r : ℝ), E₀ i₀ l₀ (key, r • v) = r * r * E₀ i₀ l₀ (key, v))
    (bought : NativeSignedUnitCellBook jg gm coords
      (fun p : (Σ i : Idx, Tile i × Bool) => K p.1 p.2.1) (fun p => C p.1) (fun p => D₁ p.1) (fun p => E₀ p.1 p.2.1)
      (fun p => if p.2.2 then (-1 : ℝ) else 1)
      (fun p => μ p.1 (if p.2.2 then (-1 : ℝ) else 1)) (fun p => L p.1 (if p.2.2 then (-1 : ℝ) else 1)))
    {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {F₀ : M → CriticalEmbedding.E (criticalDim n)}
    {amp : ℝ} (upd : NormalMeanChart (n := n) S k F₀ ep amp) (V : Set Model) (openV : IsOpen V) (onD : V ⊆ upd.domain)
    (liftY : Model → X) (test : Model → S →L[ℝ] CriticalEmbedding.E k)
    (rawOn : ContDiffOn ℝ ∞ (fun y : Model => (liftY y, (test y, fderiv ℝ test y))) V)
    (onto : ∀ y ∈ V, Surjective (test y))
    (undo : ∀ y ∈ V, ∃ u : CriticalEmbedding.E k ≃L[ℝ] CriticalEmbedding.E k,
      (∀ v, upd.row y v = u (test y v)) ∧
      ∀ h v, v ∈ (test y).ker → fderiv ℝ upd.row y h v = u (fderiv ℝ test y h v))
    (sameStress : upd.stress = jg)
    (haar : ∀ i s w d, (μ i s w d).IsAddHaarMeasure)
    (compactBody : ∀ i s w d, IsCompact (L i s w d)) (mass : ∀ i s w d, 0 < μ i s w d (L i s w d))
    (y : Model) (hy : y ∈ V)
    (base : (liftY y, (test y, fderiv ℝ test y)) ∈ Prod.fst '' {q : (X × ((S →L[ℝ] CriticalEmbedding.E k) × (Model →L[ℝ] S →L[ℝ] CriticalEmbedding.E k))) × S |
      ∃ h : q.1.1 ∈ K i₀ l₀, E₀ i₀ l₀ (⟨q.1.1, h⟩, q.2) = 1 ∧ q.1.2.1 q.2 = 0 ∧
        ‖q.1.2.1 - C i₀ q.1.1‖ ≤ min (Classical.choice bought).ρ (Classical.choice bought).δ / 2 ∧
        ‖q.1.2.2 - D₁ i₀ q.1.1‖ ≤ min (Classical.choice bought).ρ (Classical.choice bought).δ / 2})
    (a : ℝ) (ha : 0 < a) (har : a ≤ (Classical.choice bought).r ⟨i₀, l₀, false⟩)
    {dim : ℕ} (frame : (upd.row y).ker ≃L[ℝ] CriticalEmbedding.E dim) :=
  let ctx : PrepaidContext n M Idx X S k dim Tile :=
    { jg := jg, gm := gm, gmPos := gmPos, coords := coords, K := K, C := C, D₁ := D₁, E₀ := E₀, μ := μ, L := L
      i₀ := i₀, l₀ := l₀, compact := compact, cn := cn, cd := cd, ce := ce, epos := epos, resc := resc, bought := bought
      ep := ep, F₀ := F₀, amp := amp, upd := upd, V := V, openV := openV, onD := onD, liftY := liftY, test := test
      rawOn := rawOn, onto := onto, undo := undo, sameStress := sameStress, haar := haar, compactBody := compactBody
      mass := mass, y := y, hy := hy, base := base, a := a, ha := ha, har := har, frame := frame }
  And.intro ctx.aggregateAndGround (fun maximal => ctx.actualBlock maximal)

#print axioms native_prepaid_template_columns

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
