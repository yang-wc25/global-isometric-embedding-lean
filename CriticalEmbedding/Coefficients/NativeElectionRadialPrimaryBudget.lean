import CriticalEmbedding.Coefficients.NativeElectionQuoteFees
import CriticalEmbedding.Coefficients.NativeElectionRadialObserverCore

/-! Modular leaf `NativeElectionRadialPrimaryBudget` extracted from the tail of
`NativeElectionContinuousStages.lean` (lines 1405–1480). Exports
`radialStageMomentFee`, `radial_stage_moment_entry`, `radialSpatialSourcePrice`,
`RadialPrimaryBudget`, and `radial_primary_moment_entry`, unblocking
`Neon2Band0Stage0Closure` and `Neon2Stage0GaussianBridge`. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

private local instance oldNorm (x : M) :
    NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) :
    NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) :
    FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
  (height : M → CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse + 1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable {atlas}
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
variable {names}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)

section RadialPrimaryBudgetSection

open scoped NNReal
open Module SignedPencils.P04 CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline
  _root_.CriticalEmbedding.Endpoint GaussianPrimary Convergence.Smoothing Installation.TerminalShapeBudget
  Correction.Phase1 MeasureTheory Metric

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n)} {basis₀:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  {anchors:book.Anchors δ₁ δpos δsmall}

/-- Both bands read the same finite radial moment rule. The Gaussian value and all
density coefficients in this price come from the augmented source. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radialStageMomentFee
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N J degree:ℕ) (slow joint angular coord:ℝ) : ℝ :=
  let count:=∑o:«ι»,Fintype.card (anchors.Label o true)
  physicalMomentPairFee atlas geometry p N degree count par quote.«λ»
    (radialMaterialValueFee n r quote.gaussianValue) anchors.productMassFee angular coord
    quote.numbers.2.2.2.2.2.2.2.2.1 (quote.radialStageSourceFees geometry stage J slow joint)

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_stage_moment_entry
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N J degree:ℕ) (slow joint angular coord:ℝ) (eps:ℝ) (positive:0<eps) :
    ∃cap>(0:ℝ),cap≤1 ∧ ((9/8:ℝ)<((degree+1:ℕ):ℝ)*par.β → ∀h:ℝ,0<h→h≤cap→
      (r*h^par.β)^(degree+1)*quote.radialStageMomentFee geometry par p N J degree slow joint angular coord
        ≤eps*h^(9/8:ℝ) ∧ ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128) := by
  classical
  by_cases gap:(9/8:ℝ)<((degree+1:ℕ):ℝ)*par.β
  · obtain ⟨cap,hcap,one,paid⟩:=exists_fixed_moment_pair_entry atlas geometry par p N degree
      (∑o:«ι»,Fintype.card (anchors.Label o true)) r quote.«λ» (radialMaterialValueFee n r quote.gaussianValue)
      anchors.productMassFee angular coord quote.numbers.2.2.2.2.2.2.2.2.1 (δpos.le.trans δsmall)
      (quote.radialStageSourceFees geometry stage J slow joint) eps positive gap
    exact ⟨cap,hcap,one,fun _=>paid⟩
  · exact ⟨1,zero_lt_one,le_rfl,fun h=>False.elim (gap h)⟩

/-- Spatial lattice and continuum prices for the actual dilated Gaussian menu. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radialSpatialSourcePrice
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N J:ℕ) (slow joint:ℝ) : ℝ :=
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let value:=radialMaterialValueFee n r quote.gaussianValue
  let gaussian:=radialMaterialJointFee n J r quote.gaussianValue joint
  let prices:=quote.radialStageSourceFees geometry stage J slow joint
  let hp:0<quote.«λ»:=quote.numbers.2.2.2.2.2.2.2.2.1
  physicalPositivePrimaryPairFee atlas geometry p N count par anchors.productMassFee gaussian quote.«λ» value
      hp (fun k=>(prices k).2) +
    2*physicalFrozenGridPairFee atlas geometry p N (fixedPrimaryMeshOrder par p) count par
      anchors.productMassFee gaussian quote.«λ» value hp (fun k=>(prices k).2)

/-- A single numerical receipt pays the angular, spatial and width estimates for both physical bands. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialPrimaryBudget
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N J degree:ℕ) (slow joint angular coord eps h:ℝ) : Prop :=
  (r*h^par.β)^(degree+1)*quote.radialStageMomentFee geometry par p N J degree slow joint angular coord
    ≤eps*h^(9/8:ℝ) ∧
  ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
    let w:=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
    let d:=Real.sqrt (h^x)
    quote.radialSpatialSourcePrice geometry par p N J slow joint*(d/w)^(p+1)≤eps*h^(9/8:ℝ) ∧ d≤w

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_primary_moment_entry
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (N J degree:ℕ) (slow joint angular coord eps:ℝ) (positive:0<eps) :
    let p:=nativeGridFeedbackDepth n stage-520
    ∃cap>(0:ℝ),cap≤1 ∧ ((9/8:ℝ)<((degree+1:ℕ):ℝ)*par.β → ∀h:ℝ,0<h→h≤cap→
      quote.RadialPrimaryBudget geometry par p N J degree slow joint angular coord eps h) := by
  intro p
  let K:=quote.radialSpatialSourcePrice geometry par p N J slow joint
  have one:1≤K:=by
    dsimp only [K,OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radialSpatialSourcePrice]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))))
  obtain ⟨space,hspace,_,spend⟩:=exists_fixed_positive_primary_entry n stage par K eps one positive
  obtain ⟨angle,hangle,small,marks⟩:=quote.radial_stage_moment_entry geometry par p N J degree
    slow joint angular coord eps positive
  refine ⟨min space angle,lt_min hspace hangle,(min_le_right _ _).trans small,?_⟩
  intro gap h hp paid
  refine ⟨(marks gap h hp (paid.trans (min_le_right _ _))).1,?_⟩
  exact spend h hp (paid.trans (min_le_left _ _))

end RadialPrimaryBudgetSection

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
