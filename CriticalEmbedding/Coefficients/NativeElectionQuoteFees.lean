import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredQuotePrograms
import CriticalEmbedding.Coefficients.NativeElectionProductMass
import CriticalEmbedding.Coefficients.NativeMeasuredRadialTraceData
import CriticalEmbedding.Coefficients.NativeChargedGridComponentJets
import CriticalEmbedding.Coefficients.NativeElectionScalarEntries
import CriticalEmbedding.Coefficients.NativePurchasedTerminalWidthsCore
import CriticalEmbedding.Coefficients.NativeReachedSheetNormalization
import CriticalEmbedding.Coefficients.NativeTriangleMeanObservation
import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages

/-!
# Initial & Stage Quote Source Fees, Sampling Adapters & Fixed Positive Primary Entry (`NativeElectionQuoteFees`)

Modular zero-blocker slice extracted from `NativeElectionInitialDensity.lean` (lines 417–590)
and `NativeElectionRegisteredPairs.lean` (lines 675–765), cleanly decoupled from
`NativeMeasuredSmoothedShape` onto verified `NativeMeasuredAnchoredQuotePrograms`,
`NativeElectionProductMass`, and `NativeMeasuredRadialTraceData`:
- `OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialSlowFee`
- `OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialJointFee`
- `OriginalTerminalTemplates.Anchors.WeakMaterialQuote.solvedSourceFees`
- `OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radialStageSourceFees`
- `OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialRadialDensityEntry`
- `OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialRadialDensityEntry_pos`
- `OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialPositivePrimaryFee`
- `OriginalTerminalTemplates.Anchors.sampledBookPrices`
- `OriginalTerminalTemplates.Anchors.sampledBookPrices.gaussian`
- `OriginalMaterialQuoteSamplingAt`
- `OriginalAllStageQuotedGaussianSamplingAt.quote_sampling`
- `OriginalFixedMomentSamplingAt.quote_sampling`
- `OriginalQuadraticFixedMomentSamplingAt.quote_sampling`
- `OriginalTerminalTemplates.Anchors.WeakMaterialQuote.stageSourceFees`
- `OriginalTerminalTemplates.Anchors.WeakMaterialQuote.spatialSourcePrice`
- `OriginalTerminalTemplates.Anchors.WeakMaterialQuote.one_le_spatialSourcePrice`
- `exists_fixed_positive_primary_entry`
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances NativeRadialOperators
open CriticalEmbedding.Endpoint.InvoicePrimitives SliceCoordinates

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers SignedPencils.P04
open GaussianPrimary

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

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

variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
variable {qFrame : ℕ} {names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}

section QuoteFees

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
  {basis₀ : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : Vg ≃L[ℝ] StrongDual ℝ Vg}
  {eb : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : «ι» → M} {r : ℝ}
  {laws : (i : «ι») → nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
    B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i) →
    ∀ k, Measure (NativeMarkSource 96 k)}
  {bodies : (i : «ι») → nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
    B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i) →
    ∀ k, Set (NativeMarkSource 96 k)}
  {book : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
    (q := q) (fields := fields) j₀ basis₀ chart met eb laws bodies r}
  {δ₁ : ℝ} {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
  {A₀ : book.Anchors δ₁ δpos δsmall}

/-- The slow material price paid at stage zero by the initial quote. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialSlowFee
    {tol physical γ scalar : ℝ} {m₁ : ℕ} (quote : A₀.WeakMaterialQuote tol physical γ scalar m₁) : ℝ :=
  let J := quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0 : Fin 2).castSucc + 3
  let H := max 1 (tol + quote.Kfast + quote.η)
  let host := max (max A₀.stemBudget (max H H)) 2
  max ((J.factorial : ℝ) * quote.pJ * (1 + ((J : ℝ) + 1) * host) ^ J)
    (max (‖met.symm.toContinuousLinearMap‖ * ((J.factorial : ℝ) * quote.K * (1 + ((J : ℝ) + 1) * H) ^ J)) 1)

/-- The stage-zero joint coefficient price is selected by the initial material quote. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialJointFee
    {tol physical γ scalar : ℝ} {m₁ : ℕ} (quote : A₀.WeakMaterialQuote tol physical γ scalar m₁) : ℝ :=
  let J := quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0 : Fin 2).castSucc + 3
  let H := max 1 (tol + quote.Kfast + quote.η)
  (J.factorial : ℝ) * quote.jointFee * (1 + ((J : ℝ) + 1) *
    max (r * max quote.angularCap 1) (max (max A₀.stemBudget (max H H)) 2)) ^ J

/-- The density fees of the selected weak sampling template. The first tensor
uses the fixed kernel grade at stage zero and the stored scalar is used at
every degree of the shared recursion. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.solvedSourceFees
    {tol physical γ scalar : ℝ} {m₁ : ℕ} (quote : A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry : MixedPriceGeometry atlas) : ℕ → ℝ × ℝ :=
  let J := quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0 : Fin 2).castSucc + 3
  let H := max 1 (tol + quote.Kfast + quote.η)
  let host := max (max A₀.stemBudget (max H H)) 2
  let count := ∑ j : «ι», Fintype.card (A₀.Label j true)
  let bound := max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖ * quote.K₀) 1) + 1
  let slow := max ((J.factorial : ℝ) * quote.pJ * (1 + ((J : ℝ) + 1) * host) ^ J)
    (max (‖met.symm.toContinuousLinearMap‖ * ((J.factorial : ℝ) * quote.K * (1 + ((J : ℝ) + 1) * H) ^ J)) 1)
  let joint := (J.factorial : ℝ) * quote.jointFee * (1 + ((J : ℝ) + 1) *
    max (r * max quote.angularCap 1) (max (max A₀.stemBudget (max H H)) 2)) ^ J
  physicalSolvedSourcePrices atlas geometry j₀ J count
    (‖integerFeedbackStressRead j₀‖ * physicalDemandJetFee atlas 0 J) A₀.productMassFee joint
    quote.«λ» quote.gaussianValue bound (γ / 2) slow scalar
    (by obtain ⟨_, _, _, _, _, _, _, _, hlam, _⟩ := quote.numbers; exact hlam) (half_pos quote.margin_pos)

/-- The density recursion on the first elected radial room. The positive
damping, sheet masses, linear template, convex margin and selected scalar
come from the same quote as the angular source. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radialStageSourceFees
    {tol physical γ scalar : ℝ} {m₁ : ℕ} (quote : A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry : MixedPriceGeometry atlas) (stage J : ℕ) (slow joint : ℝ) : ℕ → ℝ × ℝ :=
  let count := ∑ i : «ι», Fintype.card (A₀.Label i true)
  let bound := max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖ * quote.K₀) 1) + 1
  physicalSolvedSourcePrices atlas geometry j₀ J count
    (‖integerFeedbackStressRead j₀‖ * physicalDemandJetFee atlas stage J) A₀.productMassFee
    (radialMaterialJointFee n J r quote.gaussianValue joint) quote.«λ»
    (radialMaterialValueFee n r quote.gaussianValue) bound (γ / 2) slow scalar
    (by obtain ⟨_, _, _, _, _, _, _, _, hlam, _⟩ := quote.numbers; exact hlam) (half_pos quote.margin_pos)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialRadialDensityEntry
    {tol physical γ scalar : ℝ} {m₁ : ℕ} (quote : A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry : MixedPriceGeometry atlas) (par : PhysicalFeedbackParameters n 0) : ℝ :=
  let J := quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0 : Fin 2).castSucc + 3
  physicalSharedDensityEntry par 32 atlas.radius
    (quote.radialStageSourceFees geometry 0 J quote.initialSlowFee quote.initialJointFee) J

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialRadialDensityEntry_pos
    {tol physical γ scalar : ℝ} {m₁ : ℕ} (quote : A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry : MixedPriceGeometry atlas) (par : PhysicalFeedbackParameters n 0) :
    0 < quote.initialRadialDensityEntry geometry par :=
  (physicalSharedDensityEntry_spec par 32 atlas.radius _ _ (by norm_num) atlas.radius_pos).1

/-- Stage-zero continuum Taylor fee from the very same selected scalar
and Gaussian quote. All inputs precede the analytic request. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialPositivePrimaryFee
    {tol physical γ scalar : ℝ} {m₁ : ℕ} (quote : A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry : MixedPriceGeometry atlas) (par : PhysicalFeedbackParameters n 0) (p N : ℕ) : ℝ :=
  physicalPositivePrimaryPairFee atlas geometry p N (∑ i : «ι», Fintype.card (A₀.Label i true)) par
    A₀.productMassFee quote.initialJointFee quote.«λ» quote.gaussianValue
    (by obtain ⟨_, _, _, _, _, _, _, _, hlam, _⟩ := quote.numbers; exact hlam)
    (fun j => (quote.solvedSourceFees geometry j).2)

/-- Keep the Hessian witnesses of the same finite book through the first
choice of correction prices and through the terminal window purchase. -/
def OriginalTerminalTemplates.Anchors.sampledBookPrices
    (A : book.Anchors δ₁ δpos δsmall) (quadratic : Bool) : Prop :=
  match quadratic with
  | false => A.PrepaidGaussianBounds 3
  | true => A.PrepaidGaussianBounds 3 ∧ ∀ i side room, (book.template i side room).QuadraticWindows

theorem OriginalTerminalTemplates.Anchors.sampledBookPrices.gaussian {quadratic : Bool}
    (paid : A₀.sampledBookPrices quadratic) : A₀.PrepaidGaussianBounds 3 := by
  cases quadratic with
  | false => exact paid
  | true => exact paid.1

def OriginalMaterialQuoteSamplingAt (sampleAll : Bool) (radius tolerance : ℝ) (quadratic : Bool := false) : Prop :=
  originalTerminalOrbitBook (names := names) (atlas := atlas) (g := g) (spray := spray)
    (q := q) (fields := fields) j₀ basis₀ chart met eb laws bodies radius ∧
  originalNominalKernelAllowance (qFrame := qFrame) (atlas := atlas) (g := g) (spray := spray)
    (q := q) (fields := fields) j₀ basis₀ chart radius tolerance ∧
  originalFullRankAllowance (qFrame := qFrame) (atlas := atlas) (g := g) (spray := spray)
    (q := q) (fields := fields) j₀ basis₀ chart tolerance ∧
  ∃ book : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
    (q := q) (fields := fields) j₀ basis₀ chart met eb laws bodies radius,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ radius, ∃ A : book.Anchors δ₁ hδ small,
      tolerance ≤ δ₁ / 8 ∧ A.sampledBookPrices quadratic ∧
      ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∀ m₁ : ℕ,
        ∃ quote : A.WeakMaterialQuote tolerance physical γ scalar m₁, quote.AngularStageLaw (anchors := A) sampleAll

theorem OriginalAllStageQuotedGaussianSamplingAt.quote_sampling {r tol : ℝ}
    (sample : OriginalAllStageQuotedGaussianSamplingAt (j₀ := j₀) (basis₀ := basis₀) (chart := chart) (met := met)
      (eb := eb) (laws := laws) (bodies := bodies) (names := names) (atlas := atlas) (g := g) (spray := spray)
      (q := q) (fields := fields) r tol) :
    OriginalMaterialQuoteSamplingAt (j₀ := j₀) (basis₀ := basis₀) (chart := chart) (met := met) (eb := eb)
      (laws := laws) (bodies := bodies) (names := names) (atlas := atlas) (g := g) (spray := spray) (q := q)
      (fields := fields) false r tol := by
  obtain ⟨orbit, recover, full, book, δ, hδ, small, A, fit, cash, physical, hp, γ, hγ, scalar, hs, M, hM, law, buy⟩ :=
    sample
  refine ⟨orbit, recover, full, book, δ, hδ, small, A, fit, cash, physical, hp, γ, hγ, scalar, hs, ?_⟩
  intro m₁
  obtain ⟨quote, same⟩ := buy m₁
  refine ⟨quote, ?_⟩
  change A.AllStageMaterialLaw _ (γ / 2) scalar
  rw [same]
  exact law

theorem OriginalFixedMomentSamplingAt.quote_sampling {r tol : ℝ}
    (sample : OriginalFixedMomentSamplingAt (j₀ := j₀) (basis₀ := basis₀) (chart := chart) (met := met)
      (eb := eb) (laws := laws) (bodies := bodies) (names := names) (atlas := atlas) (g := g) (spray := spray)
      (q := q) (fields := fields) r tol) :
    OriginalMaterialQuoteSamplingAt (j₀ := j₀) (basis₀ := basis₀) (chart := chart) (met := met) (eb := eb)
      (laws := laws) (bodies := bodies) (names := names) (atlas := atlas) (g := g) (spray := spray) (q := q)
      (fields := fields) true r tol := by
  obtain ⟨orbit, recover, full, book, δ, hδ, small, A, fit, cash, jets, physical, hp, γ, hγ, scalar, hs, M, hM, law, buy⟩ :=
    sample
  refine ⟨orbit, recover, full, book, δ, hδ, small, A, fit, cash, physical, hp, γ, hγ, scalar, hs, ?_⟩
  intro m₁
  obtain ⟨quote, same, uniform⟩ := buy m₁
  refine ⟨quote, ?_, uniform, jets⟩
  rw [same]
  exact law

/-- The scalar and every angular quote belong to the same book that paid
the quadratic sublevel estimates, before any installed amplitude is requested. -/
theorem OriginalQuadraticFixedMomentSamplingAt.quote_sampling {r tol : ℝ}
    (sample : OriginalQuadraticFixedMomentSamplingAt (j₀ := j₀) (basis₀ := basis₀) (chart := chart) (met := met)
      (eb := eb) (laws := laws) (bodies := bodies) (names := names) (atlas := atlas) (g := g)
      (spray := spray) (q := q) (fields := fields) r tol) :
    OriginalMaterialQuoteSamplingAt (j₀ := j₀) (basis₀ := basis₀) (chart := chart) (met := met)
      (eb := eb) (laws := laws) (bodies := bodies) (names := names) (atlas := atlas) (g := g)
      (spray := spray) (q := q) (fields := fields) true r tol true := by
  obtain ⟨orbit, recover, full, book, δ, hδ, small, A, fit, cash, jets, physical, hp, γ, hγ, scalar, hs,
    quotes, quadratics⟩ := sample
  obtain ⟨M, hM, law, buy⟩ := quotes
  refine ⟨orbit, recover, full, book, δ, hδ, small, A, fit, ⟨cash, quadratics⟩, physical, hp, γ, hγ, scalar, hs, ?_⟩
  intro m₁
  obtain ⟨quote, same, uniform⟩ := buy m₁
  refine ⟨quote, ?_, uniform, jets⟩
  rw [same]
  exact law

/-- The primitive budget for a positive block uses its own canonical grade,
the priced spatial derivatives on that block, and the same scalar as the first block. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.stageSourceFees
    {tol physical γ scalar : ℝ} {m₁ : ℕ} (quote : A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry : MixedPriceGeometry atlas) (stage J : ℕ) (slow joint : ℝ) : ℕ → ℝ × ℝ :=
  let count := ∑ i : «ι», Fintype.card (A₀.Label i true)
  let bound := max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖ * quote.K₀) 1) + 1
  physicalSolvedSourcePrices atlas geometry j₀ J count
    (‖integerFeedbackStressRead j₀‖ * physicalDemandJetFee atlas stage J) A₀.productMassFee joint
    quote.«λ» quote.gaussianValue bound (γ / 2) slow scalar
    (by obtain ⟨_, _, _, _, _, _, _, _, hlam, _⟩ := quote.numbers; exact hlam) (half_pos quote.margin_pos)

/-- Compute the price which must precede the initial or successor
amplitude. All derivative data in it belongs to the original quote. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.spatialSourcePrice
    {tol physical γ scalar : ℝ} {m₁ : ℕ} (quote : A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry : MixedPriceGeometry atlas) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (p N : ℕ) (joint : ℝ) (prices : ℕ → ℝ × ℝ) : ℝ :=
  let count := ∑ i : «ι», Fintype.card (A₀.Label i true)
  let pos : 0 < quote.«λ» := quote.numbers.2.2.2.2.2.2.2.2.1
  let mass := A₀.productMassFee
  physicalPositivePrimaryPairFee atlas geometry p N count par mass joint quote.«λ» quote.gaussianValue
      pos (fun j => (prices j).2) +
    2 * physicalFrozenGridPairFee atlas geometry p N (fixedPrimaryMeshOrder par p) count par
      mass joint quote.«λ» quote.gaussianValue pos (fun j => (prices j).2)

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.one_le_spatialSourcePrice
    {tol physical γ scalar : ℝ} {m₁ : ℕ} (quote : A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry : MixedPriceGeometry atlas) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (p N : ℕ) (joint : ℝ) (prices : ℕ → ℝ × ℝ) : 1 ≤ quote.spatialSourcePrice geometry par p N joint prices := by
  unfold OriginalTerminalTemplates.Anchors.WeakMaterialQuote.spatialSourcePrice
  dsimp only
  exact (le_max_left _ _).trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))))

end QuoteFees

/-- Purchase a common two-band positive-width remainder threshold at a
fixed stage. Both the price and the physical chart scale are explicit. -/
theorem exists_fixed_positive_primary_entry (n stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (K tolerance : ℝ) (one : 1 ≤ K) (ht : 0 < tolerance) :
    let p := nativeGridFeedbackDepth n stage - 520
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry → ∀ x : ℝ,
      (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
      let d := Real.sqrt (h ^ x)
      let w := (1 + 32 : ℝ) * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128
      K * (d / w) ^ (p + 1) ≤ tolerance * h ^ (9 / 8 : ℝ) ∧ d ≤ w := by
  intro p
  let depth := nativeGridFeedbackDepth n stage
  have returns : 4 < ((depth : ℝ) + 1) * (32 * blockExponent stage / 10000) := by
    have bought := (nativeGridFeedbackDepth_spec n stage).1
    simp only [physicalFeedbackMargin, Nat.cast_add, Nat.cast_one] at bought
    dsimp only [depth]
    convert bought using 1
    push_cast
    ring
  obtain ⟨entry, hEntry, entryOne, price⟩ := exists_fixed_flight_taylor_entry (blockExponent_pos stage)
    ((blockExponent_le stage).trans (by norm_num)) depth returns K (128 / 33) (min tolerance 1) (zero_le_one.trans one)
    (by norm_num) (lt_min ht zero_lt_one)
  refine ⟨entry, hEntry, entryOne, ?_⟩
  intro h hh used x band d w
  have small := used.trans entryOne
  have lower : blockExponent stage ≤ x := by
    rcases band with eq | eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have hw : 0 < w := by dsimp only [w]; positivity
  have dn : 0 ≤ d := Real.sqrt_nonneg _
  have base : d / w ≤ (128 / 33 : ℝ) * h ^ (blockExponent stage / 640) := by
    have hz : d = h ^ (x / 2) := by
      rw [show d = Real.sqrt (h ^ x) from rfl, Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
      congr 1
      ring
    have ratio := (fixed_flight_scale_ratios (β := par.β) hh small lower).1
    rw [show (blockExponent stage - 2 * (blockExponent stage / 640)) / 2 =
      blockExponent stage / 2 - blockExponent stage / 640 by ring] at ratio
    rw [hz]
    calc
      h ^ (x / 2) / w = (128 / 33 : ℝ) * (h ^ (x / 2) / h ^ (blockExponent stage / 2 - blockExponent stage / 640)) := by
        dsimp only [w]
        have _ : h ^ (blockExponent stage / 2 - blockExponent stage / 640) ≠ 0 :=
          (Real.rpow_pos_of_pos hh _).ne'
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ratio (by norm_num)
  have nn := div_nonneg dn hw.le
  have spent := price h hh used (d / w) nn base
  have short : (d / w) ^ (p + 1) ≤ 1 := calc
    _ ≤ K * (d / w) ^ (p + 1) := le_mul_of_one_le_left (pow_nonneg nn _) one
    _ ≤ min tolerance 1 * h ^ (9 / 8 : ℝ) := spent
    _ ≤ 1 := by
      have low := mul_le_mul_of_nonneg_right (min_le_right tolerance 1) (Real.rpow_nonneg hh.le (9 / 8 : ℝ))
      rw [one_mul] at low
      exact low.trans (Real.rpow_le_one hh.le small (by norm_num))
  have ratio : d / w ≤ 1 := by
    by_contra! larger
    exact (not_lt_of_ge short) (one_lt_pow₀ larger (Nat.succ_ne_zero p))
  exact ⟨spent.trans (mul_le_mul_of_nonneg_right (min_le_left tolerance 1) (Real.rpow_nonneg hh.le _)),
    (div_le_one hw).1 ratio⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
