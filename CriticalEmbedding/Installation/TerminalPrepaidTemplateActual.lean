import CriticalEmbedding.Installation.TerminalPrepaidTemplateAggregate

/-!
# Stage 3a `PrepaidContext` actual placement, sampled tables, and spectral nodes

Splits the first half of Stage 3 (`actualSource`, `actualPlace`, `actualColumn`, `actualFamily`,
`actualSchedule`, `actualSampled`, `actualTables`, `actualNodes`, `actualSpectral`) into its own
lean low-parameter module calling `ctx.siteSpectral` directly (never unfolding `perSite`).
-/

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 260000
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

def tube : GaussianSourceTube ctx.K0 (tsupport ctx.unitCutoff.cutoff) ctx.coreRoomSet :=
  Classical.choice (exists_gaussianSourceTube ctx.K0 (tsupport ctx.unitCutoff.cutoff) ctx.coreRoomSet
    (isCompact_closedBall _ _) ctx.unitCutoff.compact ctx.coreRoomSet_open ctx.buffered)

theorem coreInside : ctx.coreRoomSet ⊆ ctx.ep.target :=
  fun _ hx => ctx.upd.inside (ctx.onD (ctx.coreRoomSet_sub hx).1.1)

def actualSource (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) :=
  ctx.siteCentered s.val (Finset.mem_filter.mp s.property).2 ctx.K0 (isCompact_closedBall _ _)
    (ctx.inW.trans (ctx.subWindow s)) ctx.unitCutoff.cutoff ctx.unitCutoff.smooth ctx.unitCutoff.compact
    (fun u hu => ctx.unitCutoff.plateau (ctx.unitCutoff.includes (by simpa only [mem_closedBall, dist_zero_right] using hu.le))) t

def actualPlace (maximal : ctx.ep ∈ maximalAtlas IM ∞ M)
    (x : Model) (hx : x ∈ ctx.K0) (d : {b : ℝ // 0 < b}) (ρ : ℝ) (hr : ρ ≠ 0) (small : |(d : ℝ) / ρ| ≤ ctx.tube.cap)
    (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) (θ : ↥(ctx.srcBody s t)) :=
  (ctx.actualSource s t).2 ctx.coreRoomSet ctx.coreInside ctx.tube maximal x hx d ρ hr small θ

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
    (fun θ : Ω => (ctx.actualPlace maximal x hx d ρ hr small θ.1 θ.2.1 θ.2.2).choose) ctx.coreRoomSet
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

def profileCost (J : ℕ) (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) : ℝ≥0 :=
  (ctx.materials s t).1.choose_spec.choose.positionPrice (J + 1)

def totalProfilePrice (J : ℕ) : ℝ≥0 :=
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

def electedFloorVal : ℝ :=
  (native_finite_ground_spectral_floor ctx.amountAt ctx.feeAt ctx.positiveMass ctx.nonnegativeFee).choose

theorem electedFloorVal_pos : 0 < ctx.electedFloorVal :=
  (native_finite_ground_spectral_floor ctx.amountAt ctx.feeAt ctx.positiveMass ctx.nonnegativeFee).choose_spec.1

theorem electedFloorVal_le_one : ctx.electedFloorVal ≤ 1 :=
  (native_finite_ground_spectral_floor ctx.amountAt ctx.feeAt ctx.positiveMass ctx.nonnegativeFee).choose_spec.2.1

theorem electedFloorVal_le (k : ctx.Tag) :
    ctx.electedFloorVal ≤ min 1 (ctx.amountAt k / (2 * (ctx.feeAt k + 1))) :=
  (native_finite_ground_spectral_floor ctx.amountAt ctx.feeAt ctx.positiveMass ctx.nonnegativeFee).choose_spec.2.2 k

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
  let data := ctx.siteSpectral s.val (Finset.mem_filter.mp s.property).2 x (ctx.subWindow s (ctx.inW hx)) t
  let fits : ctx.electedFloorVal ≤ min 1 ((ν univ).toReal / (2 * (ctx.feeAt k + 1))) := by
    rw [marginal]; exact ctx.electedFloorVal_le k
  let point := (data.1.2 univ pos).2.2 ctx.electedFloorVal ctx.electedFloorVal_pos fits
  let real := fun (d : {b : ℝ // 0 < b}) (short : (d : ℝ) ≤ 1) (ρ : ℝ) (positive : 0 < ρ) (unit : ρ ≤ 1)
      (small : |(d : ℝ) / ρ| ≤ ctx.tube.cap) (J : ℕ) =>
    ctx.actualSampled maximal x hx d short ρ positive unit small s t point.choose J
  And.intro data.1 (And.intro point (And.intro (data.2 point.choose) real))

def actualSpectral (maximal : ctx.ep ∈ maximalAtlas IM ∞ M) :=
  And.intro ctx.electedFloorVal_pos (And.intro ctx.electedFloorVal_le_one (ctx.actualNodes maximal))

end PrepaidContext

#print axioms PrepaidContext.actualTables
#print axioms PrepaidContext.actualSpectral

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
