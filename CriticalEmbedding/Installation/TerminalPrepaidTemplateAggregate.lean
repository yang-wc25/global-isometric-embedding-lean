import CriticalEmbedding.Installation.TerminalPrepaidTemplateCore

/-!
# Modular Stage-2 `PrepaidContext` builders (`aggregate`, `positions`, `covers`, `ground`)

Each sub-stage takes the single bundled `ctx : PrepaidContext` parameter and delegates all
heavy algebra to the flat standalone theorems in `TerminalPrepaidAggregateHelpers`.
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

def siteFund (site : ↥ctx.templates.sites) (atSite : ctx.par ctx.y ∈ tsupport (ctx.templates.part site)) :=
  And.intro (ctx.siteCount site)
    (And.intro (ctx.siteSeed site atSite)
      (And.intro (ctx.siteSpatial site atSite)
        (And.intro (ctx.siteNormalized site) (ctx.siteForcing site atSite))))

abbrev fund (s : ↥ctx.participants) := ctx.siteFund s.val (Finset.mem_filter.mp s.property).2
def rows (s : ↥ctx.participants) : NativeSiteForcing ctx.upd (ctx.siteT s.val) ctx.y (ctx.amps s.val) :=
  ctx.siteRows s.val (Finset.mem_filter.mp s.property).2
abbrev outside (s : ↥ctx.off) : Set Model := ctx.V ∩ ctx.par ⁻¹' (tsupport (ctx.templates.part s.val))ᶜ

abbrev neighborhood : Set Model :=
  ctx.positive ∩ ((⋂ s : ↥ctx.participants, (ctx.rows s).window) ∩ (⋂ s : ↥ctx.off, ctx.outside s))

theorem subWindow (s : ↥ctx.participants) : ctx.neighborhood ⊆ (ctx.rows s).window :=
  fun _ hx => mem_iInter.mp hx.2.1 s

theorem opened : IsOpen ctx.neighborhood :=
  ctx.posOpen.inter ((isOpen_iInter_of_finite (fun s => (ctx.rows s).opened)).inter
    (isOpen_iInter_of_finite (fun s =>
      ctx.rawOn.continuousOn.isOpen_inter_preimage ctx.openV (isClosed_tsupport _).isOpen_compl)))

theorem centerIn : ctx.y ∈ ctx.neighborhood :=
  ⟨ctx.posCenter, mem_iInter.mpr (fun s => (ctx.rows s).center), mem_iInter.mpr fun s =>
    ⟨ctx.hy, fun active => (Finset.mem_sdiff.mp s.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, active⟩)⟩⟩

theorem activeSquares (x : Model) (hx : x ∈ ctx.neighborhood) :
    (∑ s : ↥ctx.participants, (ctx.amps s.val x) ^ 2) = 1 := by
  rw [Finset.sum_coe_sort ctx.participants (fun s => (ctx.amps s x) ^ 2)]
  calc
    _ = ∑ s : ↥ctx.templates.sites, (ctx.amps s x) ^ 2 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s hs no
      have outsideAt := (mem_iInter.mp hx.2.2 ⟨s, Finset.mem_sdiff.mpr ⟨hs, no⟩⟩).2
      have zero : ctx.templates.part s (ctx.par x) = 0 := by by_contra h; exact outsideAt (subset_tsupport _ h)
      simp only [amps, zero, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    _ = 1 := ctx.partition x hx.1

def aggFull :=
  prepaid_aggregate_full_step ctx.upd ctx.rows ctx.neighborhood ctx.subWindow ctx.activeSquares

def aggCorrection :=
  prepaid_aggregate_correction_step ctx.upd ctx.rows ctx.neighborhood (fun _ hx => ctx.onD hx.1.1)
    (fun C x hx v hv => (ctx.aggFull C).2 x hx v hv)

def aggCommonPositive :=
  prepaid_aggregate_commonPositive_step ctx.upd ctx.rows ctx.neighborhood ctx.opened ctx.centerIn ctx.subWindow
    (fun C x hx v hv => (ctx.aggFull C).2 x hx v hv)

theorem aggAmount :
    (∑ s : ↥ctx.participants, (ctx.templates.tags s.val).card) ≤
      ∑ s : ↥ctx.templates.sites, (ctx.templates.tags s).card := by
  rw [Finset.sum_coe_sort ctx.participants (fun s => (ctx.templates.tags s).card)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

def aggregate :=
  let initial := ctx.siteFund ctx.primary (subset_tsupport _ ctx.selected.choose_spec.ne')
  let original := And.intro initial.2.1 (And.intro initial.2.2.1 (And.intro initial.2.2.2.1 initial.2.2.2.2.1))
  let supported := And.intro ctx.fund (And.intro ctx.opened (And.intro ctx.centerIn (And.intro ctx.subWindow
    (And.intro ctx.activeSquares (And.intro ctx.aggFull ctx.aggCorrection)))))
  And.intro initial.1 (And.intro original (And.intro ctx.aggAmount (And.intro supported ctx.aggCommonPositive)))

def positions (regular : ∀ z ∈ ctx.V, ContDiffAt ℝ 2 (ctx.F₀ ∘ (ctx.ep.symm : Model → M)) z)
    (C : ↥ctx.participants → ℝ) :=
  let pos := native_spatial_remainder_normal_position ctx.upd ctx.neighborhood ctx.opened
    (fun _ hx => ctx.onD hx.1.1)
    (fun x => ∑ s : ↥ctx.participants, ∑ t, (ctx.rows s).intensity (C s) x t • (ctx.rows s).column x t)
    (ctx.aggFull C).1 (ctx.aggCorrection C)
  And.intro pos.1 (And.intro pos.2.1 (And.intro pos.2.2.1 (And.intro pos.2.2.2.1
    (fun x (hx : x ∈ ctx.neighborhood) => pos.2.2.2.2 x hx (regular x hx.1.1)))))

abbrev srcBody (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) :=
  ctx.siteBody s.val t

abbrev srcLaw (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) :=
  ctx.siteLaw s.val t

def covers (x : Model) (hx : x ∈ ctx.neighborhood) :=
  let Source := fun s : ↥ctx.participants => Σ t : ↥(ctx.templates.tags s.val), ↥(ctx.srcBody s t)
  let atSite (s : ↥ctx.participants) :=
    let spatial := ctx.siteSpatial s.val (Finset.mem_filter.mp s.property).2
    let here : x ∈ spatial.choose := (ctx.siteRows_window s.val (Finset.mem_filter.mp s.property).2) ▸ ctx.subWindow s hx
    spatial.choose_spec.2.2.2.choose_spec.2.2.2.2.2 x here
  let tagged := fun s : ↥ctx.participants => (atSite s).choose_spec.2.2
  let Q (s : ↥ctx.participants) : PhysicalMeanMenu ctx.upd x (ctx.onD hx.1.1) (Source s) := (tagged s).choose
  let label := fun s : ↥ctx.participants => (tagged s).choose_spec.2.2.2.choose
  let signed (s : ↥ctx.participants) : (Q s).Signed := (tagged s).choose_spec.2.2.2.choose_spec.2.2.2.2.1
  let col (s : ↥ctx.participants) (j : Fin (Q s).count) : (Q s).column j = (ctx.rows s).column x (label s j) := by
    change (Q s).column j = (ctx.siteRows s.val (Finset.mem_filter.mp s.property).2).column x (label s j)
    rw [ctx.siteRows_column s.val (Finset.mem_filter.mp s.property).2]
    exact ((tagged s).choose_spec.2.2.2.choose_spec.2.2.2.1 j).trans ((atSite s).choose_spec.1 _).symm
  let weight (s : ↥ctx.participants) (b : ℝ) (j : Fin (Q s).count) :
      (Q s).intensity b (ctx.amps s.val x) (ctx.upd.forcing x) j = (ctx.rows s).intensity b x (label s j) := by
    change (Q s).intensity b (ctx.amps s.val x) (ctx.upd.forcing x) j =
      (ctx.siteRows s.val (Finset.mem_filter.mp s.property).2).intensity b x (label s j)
    rw [ctx.siteRows_intensity s.val (Finset.mem_filter.mp s.property).2]
    let here : x ∈ (ctx.siteSpatial s.val (Finset.mem_filter.mp s.property).2).choose :=
      (ctx.siteRows_window s.val (Finset.mem_filter.mp s.property).2) ▸ ctx.subWindow s hx
    exact ((ctx.siteForcing s.val (Finset.mem_filter.mp s.property).2).1.2 x here b).1 j
  let countEq : (∑ s : ↥ctx.participants, (Q s).count) = ∑ s : ↥ctx.participants, Fintype.card ↥(ctx.templates.tags s.val) :=
    Finset.sum_congr rfl (fun s _ => (tagged s).choose_spec.1)
  let countCard : (∑ s : ↥ctx.participants, (Q s).count) = ∑ s : ↥ctx.participants, (ctx.templates.tags s.val).card :=
    Finset.sum_congr rfl (fun s _ => (tagged s).choose_spec.1.trans (Fintype.card_coe _))
  let labels : ∀ s : ↥ctx.participants, ∃ e : Fin (Q s).count ≃ ↥(ctx.templates.tags s.val),
      (∀ j, (Q s).column j = (ctx.rows s).column x (e j)) ∧
      ∀ b j, (Q s).intensity b (ctx.amps s.val x) (ctx.upd.forcing x) j = (ctx.rows s).intensity b x (e j) :=
    fun s => ⟨label s, col s, weight s⟩
  let step := prepaid_covers_step ctx.upd ctx.rows Q signed label col weight countEq (ctx.activeSquares x hx)
    (fun C hC => (ctx.aggCommonPositive.choose_spec.2.choose_spec.2.2.2 C hC).1)
  let cover := fun gate : ↥ctx.participants → ℝ => native_supported_mean_cover ctx.upd (ctx.onD hx.1.1) Q signed
    (fun s => ctx.amps s.val x) gate (ctx.activeSquares x hx)
  let sizeCard (gate : ↥ctx.participants → ℝ) :
      (∑ i, ((cover gate).choose.menu i).count) = ∑ s : ↥ctx.participants, (ctx.templates.tags s.val).card :=
    (step.1 gate).1.trans (Finset.sum_congr rfl (fun s _ => Fintype.card_coe _))
  And.intro countCard (And.intro labels (And.intro (fun gate => And.intro (cover gate)
    (And.intro (sizeCard gate) (step.1 gate).2)) step.2))

def coreRoomSet : Set Model := ctx.aggCommonPositive.choose_spec.2.choose
theorem coreRoomSet_open : IsOpen ctx.coreRoomSet := ctx.aggCommonPositive.choose_spec.2.choose_spec.1
theorem coreRoomSet_center : ctx.y ∈ ctx.coreRoomSet := ctx.aggCommonPositive.choose_spec.2.choose_spec.2.1
theorem coreRoomSet_sub : ctx.coreRoomSet ⊆ ctx.neighborhood := ctx.aggCommonPositive.choose_spec.2.choose_spec.2.2.1

def radius : ℝ := (Metric.isOpen_iff.mp ctx.coreRoomSet_open ctx.y ctx.coreRoomSet_center).choose / 2
theorem positiveRadius : 0 < ctx.radius :=
  half_pos (Metric.isOpen_iff.mp ctx.coreRoomSet_open ctx.y ctx.coreRoomSet_center).choose_spec.1
abbrev K0 : Set Model := Metric.closedBall ctx.y ctx.radius

theorem buffered : ctx.K0 ⊆ ctx.coreRoomSet :=
  (Metric.closedBall_subset_ball (half_lt_self
    (Metric.isOpen_iff.mp ctx.coreRoomSet_open ctx.y ctx.coreRoomSet_center).choose_spec.1)).trans
    (Metric.isOpen_iff.mp ctx.coreRoomSet_open ctx.y ctx.coreRoomSet_center).choose_spec.2

theorem inW : ctx.K0 ⊆ ctx.neighborhood := ctx.buffered.trans ctx.coreRoomSet_sub

def unitCutoff := Classical.choice (PrimaryGaussianTransport.exists_nativeMaterialBuffer
  (Metric.closedBall (0 : Model) 1) (Metric.ball 0 2) (isCompact_closedBall _ _) Metric.isOpen_ball
  (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)))

def materials (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) :=
  ctx.siteMaterials s.val (Finset.mem_filter.mp s.property).2 ctx.K0 (isCompact_closedBall _ _)
    (ctx.inW.trans (ctx.subWindow s)) ctx.unitCutoff.cutoff ctx.unitCutoff.smooth ctx.unitCutoff.compact t

def ground :=
  let damping := fun (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) =>
    (ctx.materials s t).1.choose_spec.choose.dampingFloor
  let fl := prepaid_ground_floor_step damping (fun s t => (ctx.materials s t).1.choose_spec.choose.positive)
  let common := fun (s : ↥ctx.participants) (t : ↥(ctx.templates.tags s.val)) (x : Model) (hx : x ∈ ctx.K0)
      (θ : ctx.siteZ s.val t) (ht : θ ∈ ctx.srcBody s t) (d : ℝ) (hd : d ∈ Icc (0 : ℝ) 1) (v : Model) =>
    (mul_le_mul_of_nonneg_right (fl.2 s t) (sq_nonneg ‖v‖)).trans ((ctx.materials s t).2.2.1 x hx θ ht d hd v)
  let buffer := And.intro ctx.positiveRadius (And.intro ctx.buffered (And.intro ctx.unitCutoff.compact
    (And.intro ctx.unitCutoff.smooth (fun x (hx : x ∈ Metric.closedBall (0 : Model) 1) =>
      ctx.unitCutoff.plateau (ctx.unitCutoff.includes hx)))))
  And.intro buffer (And.intro ctx.materials (And.intro fl.1 common))

def aggregateAndGround :=
  And.intro (And.intro (And.intro ctx.aggregate ctx.positions) ctx.covers) ctx.ground

end PrepaidContext

#print axioms PrepaidContext.aggregate
#print axioms PrepaidContext.positions
#print axioms PrepaidContext.covers
#print axioms PrepaidContext.ground
#print axioms PrepaidContext.aggregateAndGround

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
