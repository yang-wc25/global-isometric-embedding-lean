import CriticalEmbedding.Coefficients.Shape.HermiteWhitening

noncomputable section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
attribute [local instance] shapeElectionRelClosed
attribute [local instance] shapeElectionSqNorm
attribute [local instance] shapeElectionCompactAngle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
attribute [local instance] shapeElectionOldNorm
attribute [local instance] shapeElectionOldSpace
attribute [local instance] shapeElectionOldFinite
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
local notation "Nrm" => normalSpace (I := IM) f
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation:max "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)
open CategoryTheory
open scoped Manifold
local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)
attribute [local instance] NewBatch05.realAngleChartedSpace
attribute [local instance] shapeElectionSprayTorusChart
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
open SliceCoordinates DirectedMasterFunding Endpoint.InvoicePrimitives CriticalEmbedding.ThirdBatch07.TerminalMixedGram
local notation "ℓₑ" => sprayLabel n
open MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (electionRawDecode (n := n) q) y i
open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Qₑ" => ((n-2)*(n-1)/2)
variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → (ReferenceAmbient n)) (χ : (RetainedSite n («D».beforePulse+1)) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)
local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (electionRawDecode (n := n) q) pulse
variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → (FourColumnFamily n (ReferenceAmbient n)))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] (ReferenceAmbient n))) → ℝ)) (u : M → (ReferenceAmbient n))
local notation "H₁ₑ" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((H₁ₑ).family (n := n) A) A price η u
local notation "physicalₑ" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation:max "Th" t:arg => Tread B spray q t
local notation "priceRead" => (∀ τ : M → Time,
  (Th τ).RowSeparation H₁ₑ ∧ (Th τ).install H₁ₑ=H₁ₑ ∧
    ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ₑ a x v w=(H₁ₑ).family a x v w)
variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : (OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u))
local notation "innerData" => electionWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initialₑ" => referenceGraph u physicalHeight s
local notation "columnsₑ" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "validₑ" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
local notation "αₑ" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "stₑ" => realize (n := n) innerData columnsₑ initialₑ width αₑ pulseWidth αp
variable (doors : ∀ j≤«D».beforePulse,
  let recipe₀ :=
    ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
        amplitude := fun i => physicalDonorWeight χ
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
          strength i.castSucc } : Recipe M «D».beforePulse 4)
  let cols₀ := actualGraphColumns recipe₀ f u (inventoryHeight «D» height) s
    place.immersive place.door weak (fun i x _ => (And.left (And.right (And.right (And.right fields)))) i x)
  let hist₀ := realize (n := n) recipe₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (hist₀ j).F (hist₀ (j+1)).F)
local notation "rowsₑ" => historyDebit (n := n) innerData columnsₑ initialₑ width αₑ pulseWidth αp
local notation "slopeₑ" => historySlope αₑ αp
local notation "carryₑ" => realize_carries innerData columnsₑ initialₑ width αₑ pulseWidth αp validₑ doors bCount
local notation "priorₑ" => stₑ bCount
local notation "speedₑ" => incomingPulseMark innerData columnsₑ initialₑ priorₑ validₑ carryₑ pulseWidth
local notation "timeₑ" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speedₑ x))
local notation "tableₑ" => Th timeₑ
local notation:max "zeroValue" x:arg v:arg w:arg => (formalTrigMean ((tableₑ).residualGram H₁ₑ A x v w) +
  ∑ i∈(H₁ₑ).axes,formalTrigMean ((tableₑ).masterGram H₁ₑ A i x v w))
local notation "movesₑ" => (fun j : ℕ => inventoryGraphCoordinates «D» h₇ ∘ (stₑ j).F)
local notation "errsₑ" => ActualMetricHistory.stageError movesₑ rowsₑ slopeₑ
local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width αₑ pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : (RetainedSite n («D».beforePulse+1)) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)
local notation "ψₑ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => (speedₑ x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ₑ z m raw rawSmooth ε ψₑ
  tableₑ lastLift paidPhase paidStrength
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation "paidₑ" => criticalHistoryColumns «D» h₇ columnsₑ
local notation "preₑ" => historyMap (n := n) innerData paidₑ physicalₑ width αₑ pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap tableₑ H₁ₑ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice preₑ terminalWidth αt strength
local notation "Target" => CriticalEmbedding.E (criticalDim n)
attribute [local instance] shapeElectionElectionNormalComplete
variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁ₑ
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation:max "pullₑ" i:arg => ((atlas.chart i).symm : Model → M)
local notation:max "chartBill" i:arg => nativeInvoicePlan (N := criticalDim n) «D» z m raw (pullₑ i) ε ψₑ
  (terminalDebitChartData H₁ₑ (pullₑ i))
local notation:max "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ₑ z m raw ε ψₑ
  (pullₑ i) win fund rad
local notation:max "workAt" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData tableₑ (pullₑ i)) (terminalDebitChartData H₁ₑ (pullₑ i))
    (fun y => lastLift ((pullₑ i) y)) id id (fun j => paidPhase j ∘ (pullₑ i)) (fun j => paidStrength j ∘ (pullₑ i))
    (preₑ ∘ (pullₑ i)) (startAt i win fund rad))
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "entryₑ" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
local notation "gradeₑ" => (blocks.block 0).grade
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entryₑ (entrySpec).1 (entrySpec).2.1
local notation:max "Prefix" a:arg => nativePrefixGramError innerData paidₑ physicalₑ width αₑ pulseWidth αp (atlas.chart a)
local notation:max "receiptₑ" i:arg U:arg charge:arg hist:arg c₀:arg c₁:arg held:arg =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := electionRawDecode (n := n) q)
    (atlas := atlas) i gradeₑ U (fun _ => charge) hist c₀ c₁ held
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation:max "ordₑ" t:arg => (fun i : Fin bCount => prefixRatio t (Fin.castSucc i))
local notation:max "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation:max "termR" τ:arg t:arg => totalRatio τ t
local notation:max "debit" held:arg τ:arg t:arg => Hdebit ε (ordₑ t) (pulseR t) (termR τ t) held
local notation:max "recipe" held:arg => electionWindowRecipe («D» := «D») (raw := raw) (z := z)
  (m := m) (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation:max "colₑ" held:arg u:arg p:arg => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member₄
local notation:max "criticalF" u:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Φₑ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
variable {qFrame : ℕ} (names : Fin qFrame≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
local notation:max "seedBank" held:arg u:arg pl:arg =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    (pl).smooth hh (pl).immersive (pl).door rooms names
local notation "fractionₑ" => fun j : Fin bCount => donorFraction χ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc j)
local notation:max "ballAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation:max "initialBall" a:arg => Metric.ball (atlas.chart (rooms.chart a) a)
  (FundedPolarChartCover.collarRadius (rooms.radius a) 0)
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
section
variable {names}
section FirstReachedDensity
open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1 MeasureTheory Metric
variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n)} {basis₀:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)
  (seeds:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names) (fund cap τ:ℝ)
local notation:max "roomBaseᶠ" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "stateᶠ" => PhysicalIterationState (n:=n) (M:=M)
section RegisteredAddressPairs
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
local notation "RegisteredOutput" => CriticalEmbedding.E qFrame
local notation "RegisteredJet" => ((HeldChartMark Model (n/20)×Vg)×(RegisteredOutput→L[ℝ]RegisteredOutput))×
  ((Vg→L[ℝ]RegisteredOutput)×(Model→L[ℝ]Vg→L[ℝ]RegisteredOutput))
local notation:max "registeredValues" i₀:arg => (fun p:HeldChartMark Model (n/20)×Vg=>
  nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B spray q (fun h x=>(fields.2.1 h x).2) (chart i₀) j₀ p.1)
local notation:max "registeredDerivatives" i₀:arg => (fun p:HeldChartMark Model (n/20)×Vg=>
  nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B spray q (fun h x=>(fields.2.1 h x).2) (chart i₀) j₀ p.1)

section PhysicalPureSymbolExpansion

open Module Matrix GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Convergence
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped LineDeriv ComplexConjugate

local notation "axisₛ" => (fun i:Fin n↦EuclideanSpace.single i (1:ℝ))

/-- The real symbol with both the angular covector and the displacement
covector frozen. The material stress test still moves with the shape. -/
def MaterialHaarRoom.projectedOrdinarySymbol
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (c:Model)
    (ξ β:StrongDual ℝ Model) (q:(N₁.row c).ker) (z:Model):ℝ :=
  mixedStressCovector N₁.stress ξ β
    (metricKernelProjection (N₁.metric z) (N₁.row z) q.val)

/-- Differentiate the actual metric projection at the same frozen point.
The derivative of the source metric disappears when evaluated on its kernel. -/
theorem MaterialHaarRoom.projectedOrdinarySymbol_jet
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (c:Model) (hc:c∈P.window)
    (ξ β:StrongDual ℝ Model) (q:(N₁.row c).ker) (v:Model) :
    P.projectedOrdinarySymbol c ξ β q c=mixedStressPencil N₁.stress (N₁.row c) ξ β q ∧
    fderiv ℝ (P.projectedOrdinarySymbol c ξ β q) c v =
      -metricRowCoefficient (N₁.metric c) (N₁.row c) (mixedStressCovector N₁.stress ξ β)
        (fderiv ℝ N₁.row c v q.val) := by
  let «Πc»:=fun x↦metricKernelProjection (N₁.metric x) (N₁.row x)
  let read:=mixedStressCovector N₁.stress ξ β
  let eval:((Vg→L[ℝ]Vg)→L[ℝ]ℝ):=read.comp (ContinuousLinearMap.apply ℝ Vg q.val)
  have smooth:ContDiffAt ℝ ∞ «Πc» c:=(contDiffOn_metricKernelProjection N₁.metric N₁.row
    N₁.metricSmooth N₁.rowSmooth N₁.positive N₁.onto).contDiffAt (N₁.openDomain.mem_nhds (P.inDomain hc))
  have hder:=eval.hasFDerivAt.comp c ((smooth.differentiableAt (by simp)).hasFDerivAt)
  have exactProjection:=fderiv_metricKernelProjection_apply_of_mem N₁.openDomain N₁.metric N₁.row
    (N₁.metricSmooth.of_le (by simp)) (N₁.rowSmooth.of_le (by simp)) N₁.positive N₁.onto
    (P.inDomain hc) v q.val q.property
  constructor
  · simp only [MaterialHaarRoom.projectedOrdinarySymbol,metricKernelProjection_of_mem _ _ _ q.property]
    rfl
  · change fderiv ℝ (eval ∘ «Πc») c v = _
    rw [hder.fderiv]
    change read (fderiv ℝ «Πc» c v q.val)=_
    rw [exactProjection,map_neg]
    rfl

/-- The differential and the two divided differences are written in the
original offset variable. They are linear in the coefficient field. -/
def materialFirstDifference {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d:ℝ) (c:Model) (g:Model→F) (Y:Model):F :=
  d⁻¹ • (g (c+d • Y)-g c)

def materialSecondDifference {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d:ℝ) (c:Model) (g:Model→F) (Y:Model):F :=
  (d⁻¹)^2 • (g (c+d • Y)-g c-d • fderiv ℝ g c Y)

/-- The complete modulated scalar operator in one physical row, including
its carrier wavelength, envelope prefactor and connection term. -/
def ordinaryOffsetOperator (d m:ℝ) (c:Model) (A:Model→ℂ)
    (dir:Fin n→Model→ℂ) (Γ:Model→ℂ) (f:SchwartzMap Model ℂ) (Y:Model):ℂ :=
  let x:=c+d • Y
  Complex.I*(m:ℂ)/(d:ℂ)*A x*f Y+
    (∑i,dir i x*fderiv ℝ (f:Model→ℂ) Y (axisₛ i))+(d:ℂ)*Γ x*f Y

def ordinaryOffsetFirst (m:ℝ) (c:Model) (A:Model→ℂ) (dir:Fin n→Model→ℂ)
    (f:SchwartzMap Model ℂ) (Y:Model):ℂ :=
  Complex.I*(m:ℂ)*fderiv ℝ A c Y*f Y+
    ∑i,dir i c*fderiv ℝ (f:Model→ℂ) Y (axisₛ i)

def ordinaryOffsetRemainder (d m:ℝ) (c:Model) (A:Model→ℂ) (dir:Fin n→Model→ℂ)
    (Γ:Model→ℂ) (f:SchwartzMap Model ℂ) (Y:Model):ℂ :=
  (d:ℂ)*(Complex.I*(m:ℂ)*materialSecondDifference d c A Y*f Y+
    (∑i,materialFirstDifference d c (dir i) Y*fderiv ℝ (f:Model→ℂ) Y (axisₛ i))+
    Γ (c+d • Y)*f Y)

theorem ordinaryOffsetOperator_eq (d m:ℝ) (hd:d≠0) (c:Model) (A:Model→ℂ)
    (dir:Fin n→Model→ℂ) (Γ:Model→ℂ) (f:SchwartzMap Model ℂ) (Y:Model):
    ordinaryOffsetOperator d m c A dir Γ f Y=
      Complex.I*(m:ℂ)/(d:ℂ)*A c*f Y+ordinaryOffsetFirst m c A dir f Y+
        ordinaryOffsetRemainder d m c A dir Γ f Y := by
  have h:(d:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hd
  have directions:
      ∑i,dir i (c+d • Y)*fderiv ℝ (f:Model→ℂ) Y (axisₛ i)=
        (∑i,dir i c*fderiv ℝ (f:Model→ℂ) Y (axisₛ i))+
          (d:ℂ)*∑i,materialFirstDifference d c (dir i) Y*fderiv ℝ (f:Model→ℂ) Y (axisₛ i):=by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [materialFirstDifference,Complex.real_smul,Complex.ofReal_inv]
    field_simp <;> ring
  simp only [ordinaryOffsetOperator,ordinaryOffsetFirst,ordinaryOffsetRemainder,materialSecondDifference,
    Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_inv,directions]
  field_simp;ring

/-- The original packet's two real right covectors and both signs of their
imaginary combination, expressed throughout the same moving kernel section. -/
def MaterialHaarRoom.ordinaryOffsetSymbols
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:Model)
    (t:body (P.sheet j) (P.arity j)) (q:(N₁.row c).ker) (sign:ℝ) :
    (Model→ℂ)×(Fin n→Model→ℂ)×(Model→ℂ) :=
  let field:=P.original j
  let p:=(c,field.offset c+P.samplingRadius • t.val)
  let β:=field.angular.right p
  let read:=fun (ζ:StrongDual ℝ Model) (x:Model)↦
    (P.projectedOrdinarySymbol c ζ (β 0) q x:ℂ)+Complex.I*(sign:ℂ)*(P.projectedOrdinarySymbol c ζ (β 1) q x:ℂ)
  let metricStress:=fun (u:Fin 2) (x:Model)↦homogeneousStress N₁.stress (F₁ ∘ chart.symm)
    (fun _↦(InnerProductSpace.toDual ℝ Model).symm (β u)) x
    (metricKernelProjection (N₁.metric x) (N₁.row x) q.val)
  (read (field.frequency p),fun i↦read (EuclideanSpace.proj i),
    fun x↦(metricStress 0 x:ℂ)+Complex.I*(sign:ℂ)*(metricStress 1 x:ℂ))

/-- On every kernel test the first-order part of the real projected operator
equals the two-row construction, using the material coordinate basis selected
when the packet was bought. -/
theorem MaterialHaarRoom.ordinaryKernelAction_first
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (std:P.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j:Fin P.count) (c:Model) (hc:c∈P.window) (t:body (P.sheet j) (P.arity j))
    (m:ℝ) (A B:SchwartzMap Model ℂ) (Y:Model) (q:(N₁.row c).ker):
    let pos:=P.ordinaryOffsetSymbols j c t q 1
    let neg:=P.ordinaryOffsetSymbols j c t q (-1)
    P.ordinaryKernelAction j c t m A B Y q=
      ordinaryOffsetFirst m c pos.1 pos.2.1 A Y+ordinaryOffsetFirst m c neg.1 neg.2.1 B Y ∧
    pos.1 c=0 ∧ neg.1 c=0 := by
  intro pos neg
  let field:=P.original j
  let p:=(c,field.offset c+P.samplingRadius • t.val)
  let ξ:=field.frequency p
  let β:=field.angular.right p
  let cols:=ordinaryColumnsOnKernel N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c) ξ β
  let sym:=fun (ζ:StrongDual ℝ Model) (u:Fin 2)↦P.projectedOrdinarySymbol c ζ (β u) q
  have regular (u:Fin 2):DifferentiableAt ℝ (sym ξ u) c:=by
    let proj:=fun y↦metricKernelProjection (N₁.metric y) (N₁.row y)
    have reg:ContDiffAt ℝ ∞ proj c:=(contDiffOn_metricKernelProjection _ _ N₁.metricSmooth
      N₁.rowSmooth N₁.positive N₁.onto).contDiffAt (N₁.openDomain.mem_nhds (P.inDomain hc))
    exact ((mixedStressCovector N₁.stress ξ (β u)).contDiff.contDiffAt.comp c
      (reg.clm_apply contDiffAt_const)).differentiableAt (by simp)
  let form (u:Fin 2):Model→L[ℝ]ℝ:=
    (metricRowCoefficient (N₁.metric c) (N₁.row c) (mixedStressCovector N₁.stress ξ (β u))).comp
      ((ContinuousLinearMap.apply ℝ _ q.val).comp (fderiv ℝ N₁.row c))
  have der (u:Fin 2):fderiv ℝ (sym ξ u) c= -form u:=by
    ext v
    exact (P.projectedOrdinarySymbol_jet c hc ξ (β u) q v).2
  have rowD (i:Fin n):cols.1 i q=pos.2.1 i c ∧ conj (cols.1 i q)=neg.2.1 i c:=by
    have h0:=(P.projectedOrdinarySymbol_jet c hc (EuclideanSpace.proj i) (β 0) q 0).1
    have h1:=(P.projectedOrdinarySymbol_jet c hc (EuclideanSpace.proj i) (β 1) q 0).1
    dsimp only [pos,neg,MaterialHaarRoom.ordinaryOffsetSymbols]
    rw [h0,h1]
    simp [cols,ordinaryColumnsOnKernel,std,EuclideanSpace.basisFun_repr,mixedStressPencil_apply,
      field,p,β,ξ]
  let F:Model→L[ℝ]ℂ:=Complex.ofRealCLM.comp (form 0)+Complex.I • Complex.ofRealCLM.comp (form 1)
  have readF (i:Fin n):cols.2 i q=F (axisₛ i):=by
    simp [cols,F,form,ordinaryColumnsOnKernel,std,EuclideanSpace.basisFun_apply]
  have plus:fderiv ℝ pos.1 c Y= -F Y:=by
    have h:=((Complex.ofRealCLM.hasFDerivAt.comp c (regular 0).hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp c (regular 1).hasFDerivAt).const_smul Complex.I)).fderiv
    simpa [pos,MaterialHaarRoom.ordinaryOffsetSymbols,field,p,ξ,β,sym,F,der,Complex.real_smul] using
      congrArg (fun L:Model→L[ℝ]ℂ↦L Y) h
  have minus:fderiv ℝ neg.1 c Y= -conj (F Y):=by
    have h:=((Complex.ofRealCLM.hasFDerivAt.comp c (regular 0).hasFDerivAt).sub
      ((Complex.ofRealCLM.hasFDerivAt.comp c (regular 1).hasFDerivAt).const_smul Complex.I)).fderiv
    simpa [neg,MaterialHaarRoom.ordinaryOffsetSymbols,field,p,ξ,β,sym,F,der,Complex.real_smul,
      sub_eq_add_neg] using congrArg (fun L:Model→L[ℝ]ℂ↦L Y) h
  have vanish (u:Fin 2):sym ξ u c=0:=((P.projectedOrdinarySymbol_jet c hc ξ (β u) q 0).1).trans
    (DFunLike.congr_fun ((field.angular.physical p (field.inside c hc t)).1 u) q)
  refine ⟨?_,by simp [pos,MaterialHaarRoom.ordinaryOffsetSymbols,field,p,ξ,β,sym,vanish],
             by simp [neg,MaterialHaarRoom.ordinaryOffsetSymbols,field,p,ξ,β,sym,vanish]⟩
  let Fbar:=Complex.conjCLE.toContinuousLinearMap.comp F
  have expanded:=physical_coordinate_expand F Y
  have expandedBar:=physical_coordinate_expand Fbar Y
  change ordinaryFullRow m cols.1 cols.2 A Y q+
    ordinaryFullRow m (fun i↦Complex.conjCLE.toContinuousLinearMap.comp (cols.1 i))
      (fun i↦Complex.conjCLE.toContinuousLinearMap.comp (cols.2 i)) B Y q=_
  rw [ordinaryFullRow_read,ordinaryFullRow_read]
  have xp:(fun i↦cols.1 i q)=fun i↦pos.2.1 i c:=funext fun i↦(rowD i).1
  have xn:(fun i↦(Complex.conjCLE.toContinuousLinearMap.comp (cols.1 i)) q)=fun i↦neg.2.1 i c:=
    funext fun i↦(rowD i).2
  rw [xp,xn]
  have x1:(∑i,cols.2 i q*(Y i:ℂ))=F Y:=by
    rw [expanded]
    exact Finset.sum_congr rfl (fun i _↦by rw [readF,mul_comm])
  have x2:(∑i,(Complex.conjCLE.toContinuousLinearMap.comp (cols.2 i)) q*(Y i:ℂ))=conj (F Y):=by
    change (∑i,conj (cols.2 i q)*(Y i:ℂ))=Fbar Y
    rw [expandedBar]
    exact Finset.sum_congr rfl (fun i _↦by rw [readF,mul_comm])
  simp only [physicalOrdinaryStressRow,ordinaryOffsetFirst,plus,minus,x1,x2]
  ring

/-- Exact residual of the two actual kernel columns, on every fixed test
and before pricing any Taylor remainder. -/
theorem MaterialHaarRoom.two_column_offset_residual
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (std:P.basis=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j:Fin P.count) (c:Model) (hc:c∈P.window) (t:body (P.sheet j) (P.arity j))
    (m d:ℝ) (hd:0<d) (A B:SchwartzMap Model ℂ) (Y:Model) (q:(N₁.row c).ker):
    let pos:=P.ordinaryOffsetSymbols j c t q 1
    let neg:=P.ordinaryOffsetSymbols j c t q (-1)
    ordinaryOffsetOperator d m c pos.1 pos.2.1 pos.2.2 A Y+
      ordinaryOffsetOperator d m c neg.1 neg.2.1 neg.2.2 B Y-P.ordinaryKernelAction j c t m A B Y q=
        ordinaryOffsetRemainder d m c pos.1 pos.2.1 pos.2.2 A Y+
        ordinaryOffsetRemainder d m c neg.1 neg.2.1 neg.2.2 B Y := by
  intro pos neg
  obtain ⟨paid,pz,nz⟩:=P.ordinaryKernelAction_first std j c hc t m A B Y q
  rw [ordinaryOffsetOperator_eq d m hd.ne',ordinaryOffsetOperator_eq d m hd.ne',paid,pz,nz]
  ring

/-- Read one complex scalar times a fixed real right covector through the
two real Levi-Civita stresses of the original map. -/
def ordinaryColumnStrain (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target)
    (β : StrongDual ℝ Model) (f : Model → ℂ) (x : Model) (t : Vg) : ℂ :=
  let e := (InnerProductSpace.toDual ℝ Model).symm β
  (homogeneousStress j G (fun y ↦ (f y).re • e) x t : ℂ) +
    Complex.I * (homogeneousStress j G (fun y ↦ (f y).im • e) x t : ℂ)

private theorem ordinaryColumnStrain_read
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target)
    (β : StrongDual ℝ Model) (f : Model → ℂ) (x : Model) (t : Vg)
    (hf : DifferentiableAt ℝ f x) :
    let e := (InnerProductSpace.toDual ℝ Model).symm β
    let v := contractionKernelCovectorOperator j.toLinearMap β t
    ordinaryColumnStrain j G β f x t =
      f x * (homogeneousStress j G (fun _ ↦ e) x t : ℂ) + fderiv ℝ f x v := by
  intro e v
  let re := fun y ↦ (f y).re
  let im := fun y ↦ (f y).im
  have dr := Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have di := Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have r := homogeneousStress_cutoff j G re (fun _ ↦ e) dr.differentiableAt differentiableAt_const
  have h := homogeneousStress_cutoff j G im (fun _ ↦ e) di.differentiableAt differentiableAt_const
  change (homogeneousStress j G (fun y ↦ re y • e) x t : ℂ) +
    Complex.I * (homogeneousStress j G (fun y ↦ im y • e) x t : ℂ) = _
  rw [r,h,cutoffStress_eq_mixed,cutoffStress_eq_mixed]
  have realD : fderiv ℝ re x = Complex.reCLM.comp (fderiv ℝ f x) := dr.fderiv
  have imagD : fderiv ℝ im x = Complex.imCLM.comp (fderiv ℝ f x) := di.fderiv
  have sharp : InnerProductSpace.toDual ℝ Model e = β :=
    (InnerProductSpace.toDual ℝ Model).apply_symm_apply β
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    mixedStressCovector_apply,sharp,realD,imagD,ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply,Complex.imCLM_apply]
  apply Complex.ext <;> simp [re,im,v,Complex.mul_re,Complex.mul_im] <;> ring

/-- The carrier and the spatially rescaled profile are both differentiated.
The scalar cutoff contributes its own conormal term at the same physical
point. Its contribution is present even outside the central plateau. -/
theorem ordinaryOffsetOperator_cut_column
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target)
    (ξ β : StrongDual ℝ Model) (k : Model → Vg)
    (c : Model) (d m : ℝ) (hd : d ≠ 0) (carrier : Model → ℂ)
    (χ : Model → ℝ) (f : SchwartzMap Model ℂ) (y : Model) :
    let x := c + d • y
    let z := fun p : Model ↦ d⁻¹ • (p-c)
    let packet := fun p ↦ (χ p : ℂ) * ((d : ℂ) * (carrier p * f (z p)))
    let symbol := fun p ↦ (mixedStressCovector j ξ β (k p) : ℂ)
    let dir := fun i p ↦ (mixedStressCovector j (EuclideanSpace.proj i) β (k p) : ℂ)
    let Γ := fun p ↦ (homogeneousStress j G (fun _ ↦ (InnerProductSpace.toDual ℝ Model).symm β) p (k p) : ℂ)
    DifferentiableAt ℝ carrier x → DifferentiableAt ℝ χ x →
    (∀ v, fderiv ℝ carrier x v = Complex.I * (m : ℂ) / (d : ℂ)^2 * carrier x * (ξ v : ℂ)) →
    ordinaryColumnStrain j G β packet x (k x) =
      carrier x * ((χ x : ℂ) * ordinaryOffsetOperator d m c symbol dir Γ f y +
        (d : ℂ) * f y * (mixedStressCovector j (fderiv ℝ χ x) β (k x) : ℂ)) := by
  intro x z packet symbol dir Γ phase cut speed
  let v := contractionKernelCovectorOperator j.toLinearMap β (k x)
  have hdz := ((hasFDerivAt_id x).sub_const c).const_smul d⁻¹
  have restored : z x = y := by simp [z,x,smul_smul,hd]
  have hprofile := (f.smooth'.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x hdz
  have hcut := Complex.ofRealCLM.hasFDerivAt.comp x cut.hasFDerivAt
  have hp := hcut.mul ((phase.hasFDerivAt.mul hprofile).const_mul (d : ℂ))
  have reg : DifferentiableAt ℝ packet x := hp.differentiableAt
  rw [ordinaryColumnStrain_read j G β packet x (k x) reg]
  have value : packet x = (χ x : ℂ) * ((d : ℂ) * (carrier x * f y)) := by
    simp only [packet,restored]
  have der := congrArg (fun L : Model →L[ℝ] ℂ ↦ L v) hp.fderiv
  change fderiv ℝ packet x v = _ at der
  change _ + fderiv ℝ packet x v = _
  rw [value,der]
  have read (i : Fin n) : dir i x = (v i : ℂ) := rfl
  have atx : d⁻¹ • (x-c) = y := restored
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,Complex.ofRealCLM_apply,
    id_eq,atx,map_smul,Complex.real_smul,Complex.ofReal_inv,Function.comp_apply]
  rw [speed v,physical_coordinate_expand (fderiv ℝ (f : Model → ℂ) y) v]
  change _ = carrier x * ((χ x : ℂ) * (Complex.I * (m : ℂ) / (d : ℂ) * (ξ v : ℂ) * f y +
    (∑ i, dir i x * fderiv ℝ (f : Model → ℂ) y (axisₛ i)) +
    (d : ℂ) * Γ x * f y) + (d : ℂ) * f y * (fderiv ℝ χ x v : ℂ))
  simp only [read]
  have dc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  field_simp [Γ,dc] <;> ring

/-- On the paid phase germ the double character used by the material table
has exactly the frequency of the ordinary column at wavelength d². -/
theorem ordinary_double_character_speed {κ : Type*} [DecidableEq κ]
    (l : κ) (φ : κ → Model → ℝ) (wave : κ → ℝ) (ξ : StrongDual ℝ Model)
    (center x : Model) (d : ℝ) (wavelength : wave l = d^2)
    (affine : φ l =ᶠ[𝓝 x] fun y ↦ ξ (y-center)) :
    let carrier := materialIntegerPhase (Finsupp.single l (2 : ℤ)) φ wave
    DifferentiableAt ℝ carrier x ∧ ∀ v, fderiv ℝ carrier x v =
      Complex.I * (2 : ℂ) / (d : ℂ)^2 * carrier x * (ξ v : ℂ) := by
  classical
  intro carrier
  let h : ℂ := Complex.I * 2 / (d : ℂ)^2
  let g := fun y : Model ↦ Complex.exp (h * (ξ (y-center) : ℂ))
  have repr : carrier =ᶠ[𝓝 x] g := by
    filter_upwards [affine] with z hz
    let row := Finsupp.single l (2 : ℤ)
    have sum : (∑ k ∈ row.support, (row k : ℝ) * φ k z / wave k) = 2 * ξ (z-center) / d^2 := by
      simp [row,hz,wavelength]
    change (∏ k ∈ row.support, Complex.exp (Complex.I * ((φ k z / wave k : ℝ) : ℂ)) ^ row k) = _
    rw [congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp row φ wave) z,sum]
    apply congrArg Complex.exp
    dsimp only [h]
    push_cast
    ring
  have hd := ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const center)
  have derivG := ((Complex.ofRealCLM.hasFDerivAt.comp x hd).const_smul h).cexp
  have reg : DifferentiableAt ℝ g x := derivG.differentiableAt
  refine ⟨reg.congr_of_eventuallyEq repr,?_⟩
  intro v
  rw [repr.fderiv_eq,repr.eq_of_nhds]
  have read := congrArg (fun L : Model →L[ℝ] ℂ ↦ L v) derivG.fderiv
  simpa [g,h,ContinuousLinearMap.comp_apply,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using read

private theorem ordinaryOffsetOperator_join_right (c y : Model) (h : ℂ)
    (dr mr : ℝ) (A B Γ Θ : Model → ℂ) (p q : Fin n → Model → ℂ)
    (f : SchwartzMap Model ℂ) :
    ordinaryOffsetOperator dr mr c (fun x ↦ A x + h*B x)
      (fun i x ↦ p i x + h*q i x) (fun x ↦ Γ x + h*Θ x) f y =
        ordinaryOffsetOperator dr mr c A p Γ f y + h*ordinaryOffsetOperator dr mr c B q Θ f y := by
  let x := c + dr • y
  have sums : (∑ i, (p i x + h*q i x)*fderiv ℝ (f : Model → ℂ) y (axisₛ i)) =
      (∑ i, p i x*fderiv ℝ (f : Model → ℂ) y (axisₛ i)) +
        h*(∑ i, q i x*fderiv ℝ (f : Model → ℂ) y (axisₛ i)) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  dsimp only [ordinaryOffsetOperator]
  rw [sums]
  ring

/-- The two actual right covectors of the sampled ordinary mode produce the
offset operator on the moving test. The same doubled material character
multiplies the transition-region term for both signs. -/
theorem MaterialHaarRoom.ordinaryOffsetSymbols_cut_realization
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count) (c y : Model)
    (t : body (P.sheet j) (P.arity j)) (q : (N₁.row c).ker) (s d : ℝ) (hd : d ≠ 0)
    (f : SchwartzMap Model ℂ) (χ : Model → ℝ)
    {κ : Type*} [DecidableEq κ] (l : κ) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (center : Model) (wavelength : wave l = d^2) :
    let x := c + d • y
    let G := F₁ ∘ (chart.symm : Model → M)
    let field := P.original j
    let p := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency p
    let β := field.angular.right p
    let k := fun z ↦ metricKernelProjection (N₁.metric z) (N₁.row z) q.val
    let carrier := materialIntegerPhase (Finsupp.single l (2 : ℤ)) φ wave
    let packet := fun z ↦ (χ z : ℂ) * ((d : ℂ) * (carrier z * f (d⁻¹ • (z-c))))
    let read := fun i ↦ ordinaryColumnStrain N₁.stress G (β i) packet x (k x)
    let cut := fun i ↦ (mixedStressCovector N₁.stress (fderiv ℝ χ x) (β i) (k x) : ℂ)
    let symbols := P.ordinaryOffsetSymbols j c t q s
    (φ l =ᶠ[𝓝 x] fun z ↦ ξ (z-center)) → DifferentiableAt ℝ χ x →
    read 0 + Complex.I*(s : ℂ)*read 1 =
      carrier x * ((χ x : ℂ) * ordinaryOffsetOperator d 2 c symbols.1 symbols.2.1 symbols.2.2 f y +
        (d : ℂ) * f y * (cut 0 + Complex.I*(s : ℂ)*cut 1)) := by
  intro x G field p ξ β k carrier packet read cut symbols affine reg
  let A := fun (i : Fin 2) z ↦ (mixedStressCovector N₁.stress ξ (β i) (k z) : ℂ)
  let Q := fun (i : Fin 2) (u : Fin n) z ↦
    (mixedStressCovector N₁.stress (EuclideanSpace.proj u) (β i) (k z) : ℂ)
  let Γ := fun (i : Fin 2) z ↦ (homogeneousStress N₁.stress G
    (fun _ ↦ (InnerProductSpace.toDual ℝ Model).symm (β i)) z (k z) : ℂ)
  let h := Complex.I * (s : ℂ)
  have phase := ordinary_double_character_speed l φ wave ξ center x d wavelength affine
  have col (i : Fin 2) : read i = carrier x * ((χ x : ℂ) *
      ordinaryOffsetOperator d 2 c (A i) (Q i) (Γ i) f y + (d : ℂ)*f y*cut i) :=
    ordinaryOffsetOperator_cut_column N₁.stress G ξ (β i) k c d 2 hd carrier χ f y
      phase.1 reg phase.2
  have joined : ordinaryOffsetOperator d 2 c symbols.1 symbols.2.1 symbols.2.2 f y =
      ordinaryOffsetOperator d 2 c (A 0) (Q 0) (Γ 0) f y +
        h*ordinaryOffsetOperator d 2 c (A 1) (Q 1) (Γ 1) f y :=
    ordinaryOffsetOperator_join_right c y h d 2 (A 0) (A 1) (Γ 0) (Γ 1) (Q 0) (Q 1) f
  rw [col 0,col 1,joined]
  dsimp only [h]
  ring

/-- Subtract the solved Hermite row from the two measured cut columns.
Only their existing Taylor remainders and their two cutoff derivatives
remain, with the phase evaluated at the same physical point. -/
theorem MaterialHaarRoom.two_column_cut_residual
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c y : Model) (hc : c ∈ P.window)
    (t : body (P.sheet j) (P.arity j)) (q : (N₁.row c).ker) (d : ℝ) (hd : 0 < d)
    (A B : SchwartzMap Model ℂ) (χ : Model → ℝ)
    {κ : Type*} [DecidableEq κ] (l : κ) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (center : Model) (wavelength : wave l = d^2) :
    let x := c + d • y
    let G := F₁ ∘ (chart.symm : Model → M)
    let field := P.original j
    let p := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency p
    let β := field.angular.right p
    let k := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
    let carrier := materialIntegerPhase (Finsupp.single l (2 : ℤ)) φ wave
    let scalar := fun (f : SchwartzMap Model ℂ) z ↦
      (χ z : ℂ) * ((d : ℂ) * (carrier z * f (d⁻¹ • (z-c))))
    let read := fun (s : ℝ) (f : SchwartzMap Model ℂ) ↦
      ordinaryColumnStrain N₁.stress G (β 0) (scalar f) x k +
        Complex.I*(s : ℂ)*ordinaryColumnStrain N₁.stress G (β 1) (scalar f) x k
    let cut := fun (s : ℝ) ↦ (mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 0) k : ℂ) +
      Complex.I*(s : ℂ)*(mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 1) k : ℂ)
    let rem := fun (s : ℝ) (f : SchwartzMap Model ℂ) ↦
      let sym := P.ordinaryOffsetSymbols j c t q s
      ordinaryOffsetRemainder d 2 c sym.1 sym.2.1 sym.2.2 f y
    (φ l =ᶠ[𝓝 x] fun z ↦ ξ (z-center)) → DifferentiableAt ℝ χ x →
    read 1 A + read (-1) B - carrier x * (χ x : ℂ) * P.ordinaryKernelAction j c t 2 A B y q =
      carrier x * ((χ x : ℂ) * (rem 1 A + rem (-1) B) +
        (d : ℂ) * (A y * cut 1 + B y * cut (-1))) := by
  intro x G field p ξ β k carrier scalar read cut rem affine reg
  let op := fun (s : ℝ) (f : SchwartzMap Model ℂ) ↦
    let sym := P.ordinaryOffsetSymbols j c t q s
    ordinaryOffsetOperator d 2 c sym.1 sym.2.1 sym.2.2 f y
  have component (s : ℝ) (f : SchwartzMap Model ℂ) :
      read s f = carrier x * ((χ x : ℂ)*op s f + (d : ℂ)*f y*cut s) :=
    P.ordinaryOffsetSymbols_cut_realization j c y t q s d hd.ne' f χ l φ wave center wavelength affine reg
  have cancel : op 1 A + op (-1) B - P.ordinaryKernelAction j c t 2 A B y q =
      rem 1 A + rem (-1) B :=
    P.two_column_offset_residual std j c hc t 2 d hd A B y q
  rw [component 1 A,component (-1) B,←cancel]
  ring

/-- Compute the material stress of a modulated, varying complementary
covector. Its connection and its envelope derivative stay together in H,
while the derivative of its scalar multiplier produces the mixed symbol. -/
private theorem varyingOrdinaryColumn_read
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target)
    (e : Model → Model) (f : Model → ℂ) (x : Model) (t : Vg)
    (hf : DifferentiableAt ℝ f x) (he : DifferentiableAt ℝ e x) :
    let val := (homogeneousStress j G (fun z ↦ (f z).re • e z) x t : ℂ) +
      Complex.I * (homogeneousStress j G (fun z ↦ (f z).im • e z) x t : ℂ)
    let v := contractionKernelCovectorOperator j.toLinearMap (InnerProductSpace.toDual ℝ Model (e x)) t
    val = f x * (homogeneousStress j G e x t : ℂ) + fderiv ℝ f x v := by
  intro val v
  let re := fun y ↦ (f y).re
  let im := fun y ↦ (f y).im
  have dr := Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have di := Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have r := homogeneousStress_cutoff j G re e dr.differentiableAt he
  have h := homogeneousStress_cutoff j G im e di.differentiableAt he
  change (homogeneousStress j G (fun y ↦ re y • e y) x t : ℂ) +
    Complex.I * (homogeneousStress j G (fun y ↦ im y • e y) x t : ℂ) = _
  rw [r,h,cutoffStress_eq_mixed,cutoffStress_eq_mixed]
  have realD : fderiv ℝ re x = Complex.reCLM.comp (fderiv ℝ f x) := dr.fderiv
  have imagD : fderiv ℝ im x = Complex.imCLM.comp (fderiv ℝ f x) := di.fderiv
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    mixedStressCovector_apply,realD,imagD,ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply,Complex.imCLM_apply]
  apply Complex.ext <;> simp [re,im,v,Complex.mul_re,Complex.mul_im] <;> ring

/-- The d² complementary displacement has the same frozen symbol as the
ordinary inverse. Its additional mixed symbol is exactly the projection
drift, evaluated on the original Schwartz covector at the offset point. -/
theorem ordinary_double_complement_strain
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target) (ξ : StrongDual ℝ Model)
    (c y : Model) (d : ℝ) (hd : d ≠ 0) (t k : Vg)
    (a : SchwartzMap Model (StrongDual ℝ Model)) (χ : Model → ℝ)
    {κ : Type*} [DecidableEq κ] (l : κ) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (center : Model) (wavelength : wave l = d^2) :
    let x := c + d • y
    let z := fun u : Model ↦ d⁻¹ • (u-c)
    let carrier := materialIntegerPhase (Finsupp.single l (2 : ℤ)) φ wave
    let e := fun u ↦ (InnerProductSpace.toDual ℝ Model).symm (a (z u))
    let f := fun u ↦ (χ u : ℂ) * ((d : ℂ)^2 * carrier u)
    let read := (homogeneousStress j G (fun u ↦ (f u).re • e u) x k : ℂ) +
      Complex.I * (homogeneousStress j G (fun u ↦ (f u).im • e u) x k : ℂ)
    (φ l =ᶠ[𝓝 x] fun u ↦ ξ (u-center)) → DifferentiableAt ℝ χ x →
    read - carrier x * (χ x : ℂ) * (Complex.I * 2) * (mixedStressCovector j ξ (a y) t : ℂ) =
      carrier x * ((χ x : ℂ) * (Complex.I * 2) * (mixedStressCovector j ξ (a y) (k-t) : ℂ) +
        (d : ℂ)^2 * ((χ x : ℂ) * (homogeneousStress j G e x k : ℂ) +
          (mixedStressCovector j (fderiv ℝ χ x) (a y) k : ℂ))) := by
  intro x z carrier e f read affine cut
  let L := mixedStressCovector j ξ (a y)
  have restore : z x = y := by simp [z,x,smul_smul,hd]
  have sy : ContDiff ℝ ∞ z := (contDiff_id.sub contDiff_const).const_smul _
  let sharp := (InnerProductSpace.toDual ℝ Model).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have se : ContDiff ℝ ∞ e := sharp.contDiff.comp (a.smooth'.comp sy)
  have phase := ordinary_double_character_speed l φ wave ξ center x d wavelength affine
  have hf := (Complex.ofRealCLM.hasFDerivAt.comp x cut.hasFDerivAt).mul
    (phase.1.hasFDerivAt.const_mul ((d : ℂ)^2))
  let v := contractionKernelCovectorOperator j.toLinearMap (a y) k
  have base : InnerProductSpace.toDual ℝ Model (e x) = a y := by
    simp only [e,restore,LinearIsometryEquiv.apply_symm_apply]
  have actual := varyingOrdinaryColumn_read j G e f x k hf.differentiableAt
    (se.differentiable (by simp) x)
  dsimp only at actual
  change read = f x * (homogeneousStress j G e x k : ℂ) +
    fderiv ℝ f x (contractionKernelCovectorOperator j.toLinearMap _ k) at actual
  rw [base] at actual
  have df := congrArg (fun Dv : Model →L[ℝ] ℂ ↦ Dv v) hf.fderiv
  change fderiv ℝ f x v = _ at df
  change read = f x * (homogeneousStress j G e x k : ℂ) + fderiv ℝ f x v at actual
  rw [actual,df,map_sub]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Function.comp_apply]
  rw [phase.2 v]
  change _ - _ = carrier x * ((χ x : ℂ) * (Complex.I * 2) * ((L k - L t : ℝ) : ℂ) +
    (d : ℂ)^2 * ((χ x : ℂ) * (homogeneousStress j G e x k : ℂ) + (fderiv ℝ χ x v : ℂ)))
  simp only [f,Complex.ofReal_sub]
  have dc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  change _ = carrier x * ((χ x : ℂ) * (Complex.I * 2) * ((ξ v : ℂ) - (L t : ℂ)) +
    (d : ℂ)^2 * ((χ x : ℂ) * (homogeneousStress j G e x k : ℂ) + (fderiv ℝ χ x v : ℂ)))
  field_simp [dc,L] <;> ring

/-- Expand the stress of the two already placed covectors into the six
actual columns. Both quadratures use the same scalar amplitudes and the
same Riesz representatives as the placement. -/
theorem ordinaryReturnCovectors_stress_columns
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target)
    (c : Model) (d : ℝ) (β : Fin 2 → StrongDual ℝ Model) (carrier : Model → ℂ)
    (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
    (χ : Model → ℝ) (x : Model) (t : Vg) (cut : DifferentiableAt ℝ χ x)
    (phase : DifferentiableAt ℝ carrier x) :
    let y := fun u : Model ↦ d⁻¹ • (u-c)
    let f := fun (P : SchwartzMap Model ℂ) u ↦ (χ u : ℂ)*((d : ℂ)*(carrier u * P (y u)))
    let g := fun u ↦ (χ u : ℂ)*((d : ℂ)^2*carrier u)
    let sharp := (InnerProductSpace.toDual ℝ Model).symm
    let E := fun (h : SchwartzMap Model (StrongDual ℝ Model)) u ↦ sharp (h (y u))
    let column := fun (s : Model → ℂ) (e : Model → Model) ↦
      (homogeneousStress j G (fun u ↦ (s u).re • e u) x t : ℂ) +
        Complex.I*(homogeneousStress j G (fun u ↦ (s u).im • e u) x t : ℂ)
    let cov := ordinaryReturnCovectors c d β carrier A B a b
    (homogeneousStress j G (fun u ↦ χ u • (cov u).1) x t : ℂ) +
        Complex.I*(homogeneousStress j G (fun u ↦ χ u • (cov u).2) x t : ℂ) =
      (ordinaryColumnStrain j G (β 0) (f A) x t + Complex.I*ordinaryColumnStrain j G (β 1) (f A) x t) +
      (ordinaryColumnStrain j G (β 0) (f B) x t - Complex.I*ordinaryColumnStrain j G (β 1) (f B) x t) +
      (column g (E a) + Complex.I*column g (E b)) := by
  intro y f g sharp E column cov
  let scalar : Fin 6 → Model → ℂ := ![f A,fun u ↦ Complex.I*f A u,f B,
    fun u ↦ -Complex.I*f B u,g,fun u ↦ Complex.I*g u]
  let dir : Fin 6 → Model → Model := ![fun _ ↦ sharp (β 0),fun _ ↦ sharp (β 1),
    fun _ ↦ sharp (β 0),fun _ ↦ sharp (β 1),E a,E b]
  have regularY : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have hc := Complex.ofRealCLM.differentiableAt.comp x cut
  have hf (P : SchwartzMap Model ℂ) : DifferentiableAt ℝ (f P) x :=
    hc.mul ((phase.mul ((P.smooth'.comp regularY).differentiable (by simp) x)).const_mul _)
  have hg : DifferentiableAt ℝ g x := hc.mul (phase.const_mul _)
  have hs (i : Fin 6) : DifferentiableAt ℝ (scalar i) x := by
    fin_cases i <;> first | exact hf A | exact (hf A).const_mul _ | exact hf B |
      exact (hf B).const_mul _ | exact hg | exact hg.const_mul _
  have he (P : SchwartzMap Model (StrongDual ℝ Model)) : DifferentiableAt ℝ (E P) x :=
    sharp.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x
      ((P.smooth'.comp regularY).differentiable (by simp) x)
  have hv (i : Fin 6) : DifferentiableAt ℝ (dir i) x := by
    fin_cases i <;> first | exact differentiableAt_const | exact he a | exact he b
  have quadrature (op : ℂ →L[ℝ] ℝ) (i : Fin 6) :
      DifferentiableAt ℝ (fun u ↦ op (scalar i u) • dir i u) x :=
    (op.differentiableAt.comp x (hs i)).smul (hv i)
  let sr := fun (i : Fin 6) u ↦ (scalar i u).re • dir i u
  let si := fun (i : Fin 6) u ↦ (scalar i u).im • dir i u
  have realEq : (fun u ↦ χ u • (cov u).1) = fun u ↦ ∑ i, sr i u := by
    funext u
    simp [cov,ordinaryReturnCovectors,sr,scalar,dir,E,f,g,y,sharp,Fin.sum_univ_succ,
      Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.sub_im,
      map_sub,map_add,map_smul,smul_add,smul_sub,smul_smul]
    <;> module
  have imagEq : (fun u ↦ χ u • (cov u).2) = fun u ↦ ∑ i, si i u := by
    funext u
    simp [cov,ordinaryReturnCovectors,si,scalar,dir,E,f,g,y,sharp,Fin.sum_univ_succ,
      Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.sub_im,
      map_sub,map_add,map_smul,smul_add,smul_sub,smul_smul]
    <;> module
  have rsum := homogeneousStress_finset_sum j G Finset.univ sr x
    (fun i _ ↦ quadrature Complex.reCLM i)
  have isum := homogeneousStress_finset_sum j G Finset.univ si x
    (fun i _ ↦ quadrature Complex.imCLM i)
  rw [realEq,imagEq,rsum,isum]
  have neg (h : Model → Model) (dh : DifferentiableAt ℝ h x) :
      homogeneousStress j G (fun u ↦ -(h u)) x t = -homogeneousStress j G h x t := by
    have add := homogeneousStress_add j G h (fun u ↦ -(h u)) dh dh.neg
    simp only [add_neg_cancel,homogeneousStress_zero] at add
    have zero : homogeneousStress j G h x t + homogeneousStress j G (fun u ↦ -(h u)) x t = 0 :=
      (congrArg (fun L : StrongDual ℝ Vg ↦ L t) add).symm
    linarith only [zero]
  have sign (s : Model → ℂ) (e : Model → Model) (ss : DifferentiableAt ℝ s x) (se : DifferentiableAt ℝ e x) :
      homogeneousStress j G (fun u ↦ -(s u).im • e u) x t =
          -homogeneousStress j G (fun u ↦ (s u).im • e u) x t ∧
      homogeneousStress j G (fun u ↦ -(s u).re • e u) x t =
          -homogeneousStress j G (fun u ↦ (s u).re • e u) x t := by
    constructor
    · simpa only [neg_smul] using neg _ ((Complex.imCLM.differentiableAt.comp x ss).smul se)
    · simpa only [neg_smul] using neg _ ((Complex.reCLM.differentiableAt.comp x ss).smul se)
  let e₁ := fun _ : Model ↦ sharp (β 1)
  have nA := (sign (f A) e₁ (hf A) differentiableAt_const).1
  have nB := (sign (f B) e₁ (hf B) differentiableAt_const).2
  have nb := (sign g (E b) hg (he b)).1
  change homogeneousStress j G (fun u ↦ -((f A u).im) • sharp (β 1)) x t = _ at nA
  change homogeneousStress j G (fun u ↦ -((f B u).re) • sharp (β 1)) x t = _ at nB
  apply Complex.ext <;>
    simp [Fin.sum_univ_succ,sr,si,scalar,dir,column,ordinaryColumnStrain,
      Complex.mul_re,Complex.mul_im,← neg_smul] at nA nB nb ⊢ <;>
    linarith only [nA,nB,nb]

/-- The paid rows and their right inverses control the complete mixed-symbol
drift of the complementary profile. The price is uniform in the center,
the cutoff, the profile and the chosen center-kernel test. -/
theorem exists_ordinary_cut_complement_drift_price
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (met : Vg ≃L[ℝ] StrongDual ℝ Vg)
    (positive : ∀ u : Vg, u ≠ 0 → 0 < met u u) (R₀ R_B : ℝ) (rowNN : 0 ≤ R₀)
    (N : ℕ) (first : 1 ≤ N) :
    ∃ MP : ℝ, 0 ≤ MP ∧ ∀ (b : {s : ℝ // 0 < s}) (Ω K : Set Model)
      (μ Δ cG G₀ F₀ E₀ : ℝ) (G : Model → Target)
      (frame : Model → CriticalEmbedding.E qFrame →L[ℝ] Target)
      (strength : Model → CriticalEmbedding.E qFrame →L[ℝ] CriticalEmbedding.E qFrame),
      IsOpen Ω → Convex ℝ K → K ⊆ Ω → Δ ≤ 1 →
      PhysicalSourceRowGeometry j μ G frame strength Ω K b Δ N cG G₀ R₀ R_B F₀ E₀ →
      ∀ c ∈ K, ∀ d : ℝ, 0 < d → d ≤ (b : ℝ) →
      ∀ (χ : Model → ℝ) (bχ : {s : ℝ // 0 < s}) (Cχ : ℝ),
        ForcingJet N bχ univ univ χ Cχ → tsupport χ ⊆ K →
      ∀ (ξ : StrongDual ℝ Model) (a : SchwartzMap Model (StrongDual ℝ Model)) (p : ℕ),
        let B := physicalMaterialShapeRow j μ G frame strength
        let P := fun u ↦ metricKernelProjection met (B u)
        let x := fun y : Model ↦ c + d • y
        let e := EuclideanSpace.basisFun (Fin n) ℝ
        let L := fun i ↦ mixedStressCovector j ξ (InnerProductSpace.toDual ℝ Model (e i))
        let rectangle := ∑ i ∈ Finset.range (N+1),
            (SchwartzMap.seminorm ℝ p i a + SchwartzMap.seminorm ℝ (p+1) i a)
        let cost := fun i ↦ (2 : ℝ)^N * ((max 1 (d/(bχ : ℝ)))^N*Cχ) *
          (‖L i‖ * ((2 : ℝ)^N*MP*(d/(b : ℝ))*‖e i‖*rectangle))
        ∀ (q : (B c).ker) (y : Model) (k : ℕ), k ≤ N →
          ‖y‖^p * ‖iteratedFDeriv ℝ k (fun z ↦ χ (x z) *
            mixedStressCovector j ξ (a z) (P (x z) q.val - q.val)) y‖ ≤
            (∑ i, cost i)*‖q.val‖ := by
  classical
  obtain ⟨Mrow,_,material⟩ := exists_physical_material_row_jet_price (k := qFrame) j N R₀ rowNN
  obtain ⟨MP,hMP,buy⟩ := exists_physicalHermite_cut_complement_projection_price
    (Q := CriticalEmbedding.E qFrame) (n := n) met positive R_B Mrow N first
  refine ⟨MP,hMP,?_⟩
  intro b Ω K μ Δ cG G₀ F₀ E₀ G frame strength op convex inside small geo c hc d hd fit χ bχ Cχ cut support
  intro ξ a p B P x e L rectangle cost q y k hk
  obtain ⟨rows,sections⟩ := material b Ω K μ Δ cG G₀ R_B F₀ E₀ G frame strength op inside small geo
  have pay := buy b Ω K B op convex inside geo.onto geo.rowSmooth rows sections c hc d hd fit χ bχ Cχ cut support
  let term := fun (i : Fin n) z ↦ χ (x z) * (L i (P (x z) q.val - q.val) * (a z (e i)))
  have bound (i : Fin n) : ‖y‖^p * ‖iteratedFDeriv ℝ k (term i) y‖ ≤ cost i * ‖q.val‖ :=
    pay (L i) (e i) a p q y k hk
  have expand (z : Model) (v : Vg) :
      mixedStressCovector j ξ (a z) v = ∑ i, L i v * a z (e i) := by
    have coords := congrArg (fun l : StrongDual ℝ Model ↦
      ξ (contractionKernelCovectorOperator j.toLinearMap l v)) (primaryDerivative_coordinates (a z))
    simpa only [L,e,mixedStressCovector_apply,map_sum,map_smul,Finset.sum_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,mul_comm] using coords
  have eq : (fun z ↦ χ (x z) * mixedStressCovector j ξ (a z) (P (x z) q.val-q.val)) =
      fun z ↦ ∑ i, term i z := by
    funext z
    rw [expand,Finset.mul_sum]
  have sx : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul d)
  have projections : ContDiffOn ℝ ∞ P Ω := contDiffOn_metricKernelProjection
    (fun _ ↦ met) B contDiffOn_const geo.rowSmooth (fun _ _ ↦ positive) geo.onto
  have regular (i : Fin n) : ContDiffAt ℝ (k : ℕ) (term i) y := by
    by_cases hit : x y ∈ Ω
    · have proj := (projections.contDiffAt (op.mem_nhds hit)).comp y sx.contDiffAt
      have test := (proj.clm_apply (contDiffAt_const (c := q.val))).sub contDiffAt_const
      have slot := (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.contDiffAt.comp y a.smooth'.contDiffAt
      have sc := (contDiffOn_univ.mp cut.smooth).contDiffAt.comp y sx.contDiffAt
      exact (sc.mul (((L i).contDiff.contDiffAt.comp y test).mul slot)).of_le (by simp)
    · have off : x y ∉ tsupport χ := fun h ↦ hit (inside (support h))
      have zero := (notMem_tsupport_iff_eventuallyEq.mp off).comp_tendsto sx.continuous.continuousAt
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      exact zero.mono fun z hz ↦ by simp [term,show χ (x z) = 0 from hz]
  rw [eq,iteratedFDeriv_fun_sum_apply (fun i _ ↦ regular i)]
  calc
    _ ≤ ‖y‖^p * ∑ i, ‖iteratedFDeriv ℝ k (term i) y‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
    _ ≤ _ := by rw [Finset.mul_sum,Finset.sum_mul]; exact Finset.sum_le_sum (fun i _ ↦ bound i)

/-- Place any given four profiles on the same source. Keeping them as inputs
lets the physical residual and the seminorm bounds refer to identical functions. -/
theorem MaterialHaarRoom.place_given_double_profiles
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Target) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {κ : Type*} [DecidableEq κ] {A₀ B₀ C₀ : QuarticWeight n M}
    {pa : WeightCarrierTable A₀} {pb : WeightCarrierTable B₀} {pc : WeightCarrierTable C₀}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (ia : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (A₀.imagField i))
    (ib : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (B₀.imagField i))
    (ic : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (C₀.imagField i))
    (sa : ∀ i, ContDiffOn ℝ ∞ (pa.phase i) (P.window ∩ chart.target))
    (sb : ∀ i, ContDiffOn ℝ ∞ (pb.phase i) (P.window ∩ chart.target))
    (sc : ∀ i, ContDiffOn ℝ ∞ (pc.phase i) (P.window ∩ chart.target))
    (source : Model → ℝ) (ss : ContDiff ℝ ∞ source) (cs : HasCompactSupport source)
    (sub : tsupport source ⊆ P.window ∩ chart.target)
    (l : κ) (grade : Fin 3) (d : ℝ) (hd : 0 < d) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (regφ : ContDiffOn ℝ ∞ (φ l) (P.window ∩ chart.target))
    (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
    {Z : Set Model} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ} :
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let label := Finsupp.single l (2 : ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka kb kc chart chart label grade source
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : Model → M)
    let str := fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ∃ (χ : Model → ℝ) (U V : M → Target),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ContMDiff IM 𝓘(ℝ,Target) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      ∀ z ∈ Ω, ∀ u w : Model,
        let v := N₁.stress.symm (symmetricSquareProduct Model u w)
        let k := metricKernelProjection (N₁.metric z) (N₁.row z) v
        let cov := ordinaryReturnCovectors c d β carrier A B a b
        let strain := fun f ↦ quarticPacketComponent chart u w (linearStrain (I := IM) σ₁ F₁ f) z
        ((strain U : ℝ) : ℂ) + Complex.I*((strain V : ℝ) : ℂ) =
          carrier z * (((rows.1 z v - rows.1 z k : ℝ) : ℂ) +
            Complex.I*((rows.2 z v - rows.2 z k : ℝ) : ℂ)) +
          2 * ((homogeneousStress N₁.stress G (fun y ↦ χ y • (cov y).1) z k : ℂ) +
            Complex.I * (homogeneousStress N₁.stress G (fun y ↦ χ y • (cov y).2) z k : ℂ)) := by
  classical
  intro Ω field addr ξ β sym label rows carrier G str metric geo
  have op : IsOpen Ω := P.openWindow.inter chart.open_target
  obtain ⟨χ,Eχ,regularχ,compactχ,insideχ,_,openχ,includeχ,oneχ⟩ :=
    CriticalEmbedding.Convergence.Smoothing.exists_buffer_cutoff cs op sub
  have hnear (z : Model) (hz : z ∈ tsupport source) : χ =ᶠ[𝓝 z] fun _ ↦ 1 :=
    oneχ.eventuallyEq_of_mem (openχ.mem_nhds (includeχ hz))
  have outside : ∀ z ∈ Ω, z ∉ tsupport χ → rows.1 z = 0 ∧ rows.2 z = 0 := by
    intro z _ off
    have inactive : z ∉ tsupport source := fun hit ↦ off (subset_tsupport χ
      (show χ z ≠ 0 by rw [(hnear z hit).eq_of_nhds]; exact one_ne_zero))
    simp [rows,quarticFoldedSourceRows,image_eq_zero_of_notMem_tsupport inactive]
  let H := fun w z ↦ quarticIntegerBinary ka kb kc chart z w grade
  let re := fun z ↦ integerFeedbackStressRead N₁.stress ((H label z).1+(H (-label) z).1)
  let im := fun z ↦ integerFeedbackStressRead N₁.stress ((H (-label) z).2-(H label z).2)
  have binary := fun w ↦ pure_quartic_binary_regular ka kb kc chart he op inter_subset_right
    ia ib ic sa sb sc w grade
  have sr : ContDiffOn ℝ ∞ re Ω := (integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn
    ((binary label).fst.add (binary (-label)).fst)
  have si : ContDiffOn ℝ ∞ im Ω := (integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn
    ((binary (-label)).snd.sub (binary label).snd)
  let path := (chart : M → Model) ∘ (chart.symm : Model → M)
  have same (z : Model) (hz : z ∈ Ω) : rows.1 z = source z • re z ∧ rows.2 z = source z • im z := by
    have eq : path =ᶠ[𝓝 z] id := (chart.open_target.mem_nhds hz.2).mono fun y hy ↦ chart.right_inv hy
    have df : fderiv ℝ path z = ContinuousLinearMap.id ℝ Model := eq.fderiv_eq.trans fderiv_id
    change source z • integerFeedbackStressRead _ (((H label (path z)).1 + (H (-label) (path z)).1).bilinearComp
      (fderiv ℝ path z) (fderiv ℝ path z)) = _ ∧
      source z • integerFeedbackStressRead _ (((H (-label) (path z)).2 - (H label (path z)).2).bilinearComp
      (fderiv ℝ path z) (fderiv ℝ path z)) = _
    rw [df,eq.eq_of_nhds]; exact ⟨rfl,rfl⟩
  have smoothR : ContDiffOn ℝ ∞ rows.1 Ω := (ss.contDiffOn.smul sr).congr (fun z hz ↦ (same z hz).1)
  have smoothI : ContDiffOn ℝ ∞ rows.2 Ω := (ss.contDiffOn.smul si).congr (fun z hz ↦ (same z hz).2)
  have angle : carrier = fun z ↦ Complex.exp (Complex.I*((2 * φ l z / wave l : ℝ) : ℂ)) := by
    funext z
    have value := congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp label φ wave) z
    simpa [carrier,materialIntegerPhase,label,Finsupp.prod] using value
  have frequency : ContDiffOn ℝ ∞ carrier Ω := by
    rw [angle]
    exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_const.mul regφ).div_const _))).cexp
  have positive := N₁.positive c (P.inDomain hc)
  obtain ⟨U,V,su,sv,ku,kv,read⟩ := ordinaryReturnCovectors_placed F₁ sF chart he
    N₁.stress (N₁.metric c) positive nonzero c d β carrier A B a b χ rows.1 rows.2 N₁.frame str
    op inter_subset_right compactχ insideχ Subset.rfl outside frequency regularχ.contDiffOn smoothR smoothI geo
  refine ⟨χ,U,V,regularχ,compactχ,insideχ,hnear,su,sv,ku,kv,?_⟩
  intro z hz u w v k cov strain
  have row := normalChart_physical_shape N₁ z (P.inDomain hz.1)
    (geo.smooth.contDiffAt (op.mem_nhds hz))
  simpa only [k,metric z hz,row] using read z hz u w

/-- A selected ordinary doubled word supplies its own two kernel profiles,
its two complementary profiles, and two actual global displacements.
The outer cutoff is chosen from the true folded support and equals one
on a neighborhood of it. The forcing and the projected Hermite equation
are read from the same two lower-weight Fourier rows. -/
theorem MaterialHaarRoom.exists_placed_quartic_double_return
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {ε : ℝ} (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    {floor cap : ℝ} (lower : 0 < floor) (upper : 0 ≤ cap)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Target) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {κ : Type*} [DecidableEq κ] {A₀ B₀ C₀ : QuarticWeight n M}
    {pa : WeightCarrierTable A₀} {pb : WeightCarrierTable B₀} {pc : WeightCarrierTable C₀}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (ia : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (A₀.imagField i))
    (ib : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (B₀.imagField i))
    (ic : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (C₀.imagField i))
    (sa : ∀ i, ContDiffOn ℝ ∞ (pa.phase i) (P.window ∩ chart.target))
    (sb : ∀ i, ContDiffOn ℝ ∞ (pb.phase i) (P.window ∩ chart.target))
    (sc : ∀ i, ContDiffOn ℝ ∞ (pc.phase i) (P.window ∩ chart.target))
    (source : Model → ℝ) (ss : ContDiff ℝ ∞ source) (cs : HasCompactSupport source)
    (sub : tsupport source ⊆ P.window ∩ chart.target)
    (l : κ) (grade : Fin 3) (d : ℝ) (hd : 0 < d) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (regφ : ContDiffOn ℝ ∞ (φ l) (P.window ∩ chart.target))
    {Z : Set Model} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ} :
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let label := Finsupp.single l (2 : ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka kb kc chart chart label grade source
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : Model → M)
    let str := fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
    Module.finrank ℝ sym.ker = 2 →
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ∃ (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
      (χ : Model → ℝ) (U V : M → Target),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ContMDiff IM 𝓘(ℝ,Target) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      (∀ y (q : (N₁.row c).ker), let z := c + d • y
        let v := metricKernelProjection (N₁.metric z) (N₁.row z) q.val
        P.ordinaryKernelAction j c t 2 A B y q +
          Complex.I*2*((sym (a y) q : ℂ) + Complex.I*(sym (b y) q : ℂ)) =
            ((rows.1 z v : ℂ) + Complex.I*(rows.2 z v : ℂ))/2) ∧
      ∀ z ∈ Ω, ∀ u w : Model,
        let v := N₁.stress.symm (symmetricSquareProduct Model u w)
        let k := metricKernelProjection (N₁.metric z) (N₁.row z) v
        let cov := ordinaryReturnCovectors c d β carrier A B a b
        let strain := fun f ↦ quarticPacketComponent chart u w (linearStrain (I := IM) σ₁ F₁ f) z
        ((strain U : ℝ) : ℂ) + Complex.I*((strain V : ℝ) : ℂ) =
          carrier z * (((rows.1 z v - rows.1 z k : ℝ) : ℂ) +
            Complex.I*((rows.2 z v - rows.2 z k : ℝ) : ℂ)) +
          2 * ((homogeneousStress N₁.stress G (fun y ↦ χ y • (cov y).1) z k : ℂ) +
            Complex.I * (homogeneousStress N₁.stress G (fun y ↦ χ y • (cov y).2) z k : ℂ)) := by
  classical
  intro Ω field addr ξ β sym label rows carrier G str rank metric geo
  obtain ⟨A,B,a,b,solve⟩ := P.pure_quartic_complete_rows j c hc t pos sel lower upper paid he
    ka kb kc ia ib ic sa sb sc source ss cs sub l 2 (by decide) grade d hd rank
  obtain ⟨χ,U,V,regularχ,compactχ,insideχ,hnear,su,sv,ku,kv,read⟩ :=
    P.place_given_double_profiles j c hc t he sF nonzero ka kb kc ia ib ic sa sb sc
      source ss cs sub l grade d hd φ wave regφ A B a b metric geo
  exact ⟨A,B,a,b,χ,U,V,regularχ,compactχ,insideχ,hnear,su,sv,ku,kv,
    by simpa only [Int.cast_ofNat] using solve, read⟩

open MeasureTheory MvPolynomial
open scoped ENNReal
private def physicalOffsetOscillator :
    SchwartzMap Model ℂ →L[ℂ] SchwartzMap Model ℂ :=
  ContinuousLinearMap.id ℂ _ + ∑ i : Fin n,
    let X := SchwartzMap.smulLeftCLM ℂ (fun x : Model ↦ (x i : ℂ)/2)
    let V := lineDerivOpCLM ℂ (SchwartzMap Model ℂ) (axisₛ i)
    (X-V).comp (X+V)

private theorem physicalOffsetOscillator_apply (f : SchwartzMap Model ℂ) :
    physicalOffsetOscillator f = physicalShiftedOscillator f := by
  simp only [physicalOffsetOscillator,physicalShiftedOscillator,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply]
  rfl

/-- A finite set of input Schwartz seminorms pays the weighted occupation
sum. The set and the constant are fixed before choosing the physical
Hermite basis or the incoming source. -/
theorem exists_physical_offset_occupation_price (Q : ℕ) :
    ∃ s : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ B : HilbertBasis (Fin n → ℕ) ℂ (MeasureTheory.Lp ℂ 2 (volume : Measure Model)),
      let Z := Real.sqrt ((Real.sqrt (2*Real.pi))^n)
      (∀ α, (B α : Model → ℂ) =ᵐ[volume] fun x ↦ ((Z⁻¹ : ℝ) : ℂ) *
        MvPolynomial.eval (fun i ↦ (x i : ℂ)) (tensorHermiteMode α) * (Real.exp (-‖x‖^2/4) : ℂ)) →
      ∀ f : SchwartzMap Model ℂ,
        ∑' α : Fin n → ℕ, ‖B.repr (f.toLp 2 volume) α‖*physicalOccupationHeight α^Q ≤
          C*(s.sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  classical
  let T := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Model)).comp
    (physicalOffsetOscillator (n:=n) ^ (Q+2*n))
  let semin := (normSeminorm ℂ (MeasureTheory.Lp ℂ 2 (volume : Measure Model))).comp T.toLinearMap
  have continuous : Continuous semin := continuous_norm.comp T.continuous
  obtain ⟨s,C,_,paid⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Model ℂ) semin continuous
  let weights := fun a : Fin n → ℕ ↦ (physicalOccupationHeight a^(2*n))⁻¹
  have nonneg (a : Fin n → ℕ) : 0 ≤ weights a := by
    exact inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one a)) _)
  have sumWeights := occupation_summable_inverse_height (n:=n)
  refine ⟨s,(C : ℝ)*(∑' a,weights a),mul_nonneg C.property (tsum_nonneg nonneg),?_⟩
  intro B Z original f
  have read (α : Fin n → ℕ) (u : SchwartzMap Model ℂ) :
      B.repr (u.toLp 2 volume) α = ((Z⁻¹ : ℝ) : ℂ) *
        physicalIntegralPair (physicalGaussianMode (tensorHermiteMode α)) u := by
    rw [B.repr_apply_apply,MeasureTheory.L2.inner_def,physicalIntegralPair_apply,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [original α,u.coeFn_toLp 2 volume] with x hx hu
    rw [hx,hu]
    simp only [physicalGaussianMode_apply,physicalPolynomialValue,RCLike.inner_apply,map_mul,
      Complex.conj_ofReal,physical_hermite_eval_conj]
    ring
  have step (α : Fin n → ℕ) (u : SchwartzMap Model ℂ) :
      B.repr ((physicalOffsetOscillator u).toLp 2 volume) α =
        ((1+∑ i,α i : ℕ) : ℂ) * B.repr (u.toLp 2 volume) α := by
    rw [physicalOffsetOscillator_apply,read,read,physicalIntegralPair_number]
    ring
  have powers (J : ℕ) (α : Fin n → ℕ) :
      B.repr (((physicalOffsetOscillator (n:=n) ^ J) f).toLp 2 volume) α =
        ((1+∑ i,α i : ℕ) : ℂ)^J * B.repr (f.toLp 2 volume) α := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply,step,ih,pow_succ]
      ring
  have major (α : Fin n → ℕ) :
      ‖B.repr (f.toLp 2 volume) α‖*physicalOccupationHeight α^Q ≤ ‖T f‖*weights α := by
    have height := zero_lt_one.trans_le (physicalOccupationHeight_one α)
    have coeff : ‖B.repr (T f) α‖ ≤ ‖T f‖ := by
      simpa using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (B.repr (T f)) α
    change ‖B.repr (((physicalOffsetOscillator (n:=n)^(Q+2*n)) f).toLp 2 volume) α‖ ≤ ‖T f‖ at coeff
    rw [powers,norm_mul,norm_pow] at coeff
    have base : ‖((1+∑ i,α i : ℕ) : ℂ)‖ = physicalOccupationHeight α := by
      simp [physicalOccupationHeight]
    rw [base,pow_add] at coeff
    change _ ≤ ‖T f‖ * (physicalOccupationHeight α ^ (2*n))⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos height _)]
    linarith only [coeff]
  have series := (sumWeights.mul_left ‖T f‖).of_nonneg_of_le
    (fun α ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one α)) _)) major
  have fee : ‖T f‖ ≤ (C : ℝ)*(s.sup (schwartzSeminormFamily ℂ Model ℂ)) f := paid f
  calc
    _ ≤ ∑' α, ‖T f‖*weights α := series.tsum_le_tsum major (sumWeights.mul_left _)
    _ = ‖T f‖ * ∑' α,weights α := tsum_mul_left
    _ ≤ _ := (mul_le_mul_of_nonneg_right fee (tsum_nonneg nonneg)).trans_eq (by ring)

/-- The selected material curl has a right inverse whose fixed output
seminorm is paid by finitely many source seminorms. The only mark-dependent
denominator is its measured spectral separation and minus eigenvalue. -/
theorem exists_selected_ordinary_curl_rectangle :
    ∃ s : ℕ → ℕ → Finset (ℕ × ℕ), ∃ C : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ C k l) ∧
      ∀ {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {e₁ : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ e₁ σ₁}
        {y : Model} (P : MaterialHaarRoom law body N₁ y) (j : Fin P.count) (z : Model)
        (_ : z ∈ P.window) (t : body (P.sheet j) (P.arity j)) {ε m : ℝ},
        0 < ε → Endpoint.SpectralSeparated (P.fieldRatio j z t) ε → 0 < m →
        let field := P.original j
        let point := (z,field.offset z + P.samplingRadius • t.val)
        let pair := nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
          (field.frequency point) (field.angular.right point) (field.angular.left point)
        let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
        let gap := m*(|spectralMinus (gramCross U) (gramDet U)| * ε)
        ∀ f : SchwartzMap Model ℂ, ∃ u : SchwartzMap Model ℂ, physicalSchwartzRowCurl m U u = f ∧
          ∀ k l, SchwartzMap.seminorm ℂ k l u ≤
            C k l/gap*((s k l).sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  classical
  let Z := Real.sqrt ((Real.sqrt (2*Real.pi))^n)
  let Z₀ := ((Z⁻¹ : ℝ) : ℂ)
  obtain ⟨B,original,weighted⟩ := physical_schwartz_hermite_weighted_squares (n:=n)
  obtain ⟨S,_,model,_⟩ := physical_hermite_number_symmetric (n:=n)
  have same (α : Fin n → ℕ) : S (tensorHermiteMode α) = B α :=
    Lp.ext ((model (tensorHermiteMode α)).trans (original α).symm)
  choose R hR read using (fun k l ↦ physical_cut_seminorm_price B S same k l)
  choose s H hH source using (fun (k l : ℕ) ↦
    exists_physical_offset_occupation_price (n:=n) (n+(n+k+l)+2))
  refine ⟨s,fun k l ↦ ‖Z₀‖*R k l*(n+1 : ℝ)^2*H k l,fun k l ↦ by
    have := hR k l
    have := hH k l
    positivity,?_⟩
  intro Host law body F₁ e₁ σ₁ N₁ y P j z hz t ε m hε selected hm field point pair U gap f
  have gapPositive : 0 < gap := mul_pos hm (mul_pos
    (abs_pos.mpr (P.pure_draw_transport j z hz t hε selected).1.ne) hε)
  obtain ⟨S₁,model₁,invert⟩ := P.pure_draw_curl_l2 j z hz t hε selected
  have equalS : S₁ = S := LinearMap.ext (fun p ↦ Lp.ext ((model₁ p).trans (model p).symm))
  rw [equalS] at invert
  let inverse := fun α : Fin n → ℕ ↦ originalCurlInverse (∑ i,α i) m U (tensorHermiteMode α)
  let coef := fun α : Fin n → ℕ ↦ Z₀*B.repr (f.toLp 2 volume) α
  let piece := fun α ↦ coef α • physicalGaussianMode (inverse α)
  have grade (α : Fin n → ℕ) : tensorHermiteMode α ∈ restrictTotalDegree (Fin n) ℂ (∑ i,α i) := by
    rw [← tensorHermiteMode_span_totalDegree]
    exact Submodule.subset_span ⟨α,le_rfl,rfl⟩
  have degree (α : Fin n → ℕ) : inverse α ∈ restrictTotalDegree (Fin n) ℂ (∑ i,α i) :=
    inverseAtPoles_preserves _ _ (physicalRowCurl_cut m hm.le U _) _ (grade α)
  have solve (α : Fin n → ℕ) : physicalRowCurl m U (inverse α) = tensorHermiteMode α ∧
      ‖S (inverse α)‖ ≤ (n+1 : ℝ)^2/gap*physicalOccupationHeight α^2 := by
    obtain ⟨eq,bill⟩ := invert (∑ i,α i) m hm (tensorHermiteMode α)
      ((mem_restrictTotalDegree _ _ _).mp (grade α))
    rw [same,B.orthonormal.norm_eq_one,mul_one] at bill
    have height : (((∑ i,α i)+n : ℕ) : ℝ)+1 ≤ ((n : ℝ)+1)*physicalOccupationHeight α := by
      dsimp [physicalOccupationHeight]; push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) (∑ i,α i))]
    refine ⟨eq,bill.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) height 2)
      gapPositive.le).trans_eq ?_)⟩
    rw [mul_pow]; ring
  have major (k' l' : ℕ) (E : ℝ) (hE : 0 ≤ E)
      (bound : ∀ N : ℕ, ∀ p : MvPolynomial (Fin n) ℂ, p ∈ restrictTotalDegree (Fin n) ℂ N →
        SchwartzMap.seminorm ℂ k' l' (physicalGaussianMode p) ≤ E*((N : ℝ)+1)^(n+(n+k'+l'))*‖S p‖)
      (α : Fin n → ℕ) :
      SchwartzMap.seminorm ℂ k' l' (piece α) ≤
        (‖Z₀‖*E*((n+1 : ℝ)^2/gap)) *
          (‖B.repr (f.toLp 2 volume) α‖*physicalOccupationHeight α^(n+(n+k'+l')+2)) := by
    have point := bound _ _ (degree α)
    have height : (((∑ i,α i : ℕ) : ℝ)+1) = physicalOccupationHeight α := by
      simp [physicalOccupationHeight,add_comm]
    rw [height] at point
    change SchwartzMap.seminorm ℂ k' l' (coef α • physicalGaussianMode (inverse α)) ≤ _
    rw [map_smul_eq_mul,show ‖coef α‖ = _ from norm_mul Z₀ (B.repr (f.toLp 2 volume) α)]
    apply (mul_le_mul_of_nonneg_left (point.trans (mul_le_mul_of_nonneg_left (solve α).2
      (mul_nonneg hE (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one α)) _)))) (by positivity)).trans_eq
    rw [pow_add]; ring
  have rapid (q : ℕ) := physical_source_weighted_l1 B f
    (fun v ↦ by obtain ⟨g,h,_⟩ := weighted f v; exact ⟨g,h⟩) q
  have summed (k' l' : ℕ) : Summable (fun α ↦ SchwartzMap.seminorm ℂ k' l' (piece α)) := by
    obtain ⟨E,hE,price⟩ := physical_cut_seminorm_price B S same k' l'
    exact ((rapid _).mul_left _).of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (major k' l' E hE price)
  obtain ⟨u,has,sem⟩ := physical_schwartz_hasSum piece summed
  refine ⟨u,?_,?_⟩
  · let proj := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Model)
    have basis (α : Fin n → ℕ) : proj (Z₀ • physicalCartesianMode α) = B α := by
      apply Lp.ext
      filter_upwards [(Z₀ • physicalCartesianMode α).coeFn_toLp 2 volume,original α] with x hx h
      rw [hx,h]
      simp [Z₀,Z,physicalCartesianMode,physicalGaussianMode_apply,physicalPolynomialValue,mul_assoc]
    have each (α : Fin n → ℕ) : proj (physicalSchwartzRowCurl m U (piece α)) =
        B.repr (f.toLp 2 volume) α • B α := by
      change proj (physicalSchwartzRowCurl m U (coef α • physicalGaussianMode (inverse α))) = _
      rw [map_smul,physicalSchwartzRowCurl_mode,(solve α).1,← basis]
      simp only [map_smul,smul_smul]
      dsimp only [coef]; rw [mul_comm]
    have pass := (has.mapL (physicalSchwartzRowCurl m U)).mapL proj
    simp only [each] at pass
    exact SchwartzMap.injective_toLp 2 volume (pass.unique (B.hasSum_repr (f.toLp 2 volume)))
  · intro k l
    let E := ‖Z₀‖*R k l*((n+1 : ℝ)^2/gap)
    have nonneg : 0 ≤ E := by have := hR k l; dsimp [E]; positivity
    have compare := (summed k l).tsum_le_tsum (major k l (R k l) (hR k l) (read k l)) ((rapid _).mul_left E)
    apply (sem k l).trans (compare.trans ?_)
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (source k l B original f) nonneg).trans_eq (by dsimp [E]; ring)

/-- The two input rows are measured on a finite set of Cartesian seminorms fixed
before the two columns, oscillator frequency, and input fields are chosen. -/
theorem exists_ordinary_closed_primitive_rectangle :
    ∃ s : ℕ → ℕ → Finset (ℕ × ℕ), ∃ C : ℕ → ℕ → ℝ, (∀ w j, 0 ≤ C w j) ∧
      ∀ (m : ℝ), 0 < m → ∀ U : Matrix (Fin n) (Fin 2) ℂ, (twoColumnGram U).PosDef →
      ∀ h : Fin 2 → SchwartzMap Model ℂ,
        physicalSchwartzRow m (U.col 0) false (h 1) = physicalSchwartzRow m (U.col 1) false (h 0) →
        ∃ X : SchwartzMap Model ℂ, (∀ i, physicalSchwartzRow m (U.col i) false X = h i) ∧
          ∀ w j, SchwartzMap.seminorm ℂ w j X ≤
            C w j * ordinaryPrimitiveGramPrice m U *
              ∑ i : Fin 2, ((s w j).sup (schwartzSeminormFamily ℂ Model ℂ)) (h i) := by
  classical
  let Z := (((Real.sqrt ((Real.sqrt (2*Real.pi))^n))⁻¹ : ℝ) : ℂ)
  obtain ⟨B,original,weighted⟩ := physical_schwartz_hermite_weighted_squares (n:=n)
  obtain ⟨S,inj,actual,_⟩ := physical_hermite_number_symmetric (n:=n)
  have same (α : Fin n → ℕ) : S (tensorHermiteMode α) = B α :=
    Lp.ext ((actual (tensorHermiteMode α)).trans (original α).symm)
  choose R hR shell using (fun w j ↦ physical_cut_seminorm_price B S same w j)
  choose s H hH source using (fun (w j : ℕ) ↦
    exists_physical_offset_occupation_price (n:=n) (n+(n+w+j)))
  refine ⟨s,fun w j ↦ R w j*(2:ℝ)^(n+(n+w+j))*‖Z‖*H w j,fun w j ↦ by
    have := hR w j
    have := hH w j
    positivity,?_⟩
  intro m hm U gram h compatible
  obtain ⟨X,read,_,paid⟩ := physical_schwartz_closed_row_primitive_measured B S inj original actual
    (fun f v ↦ by obtain ⟨g,hg,_⟩ := weighted f v; exact ⟨g,hg⟩) m hm U gram h compatible
  refine ⟨X,read,?_⟩
  intro w j
  have gramFee : 0 ≤ ordinaryPrimitiveGramPrice m U := by
    dsimp [ordinaryPrimitiveGramPrice]; positivity
  have nonneg : 0 ≤ R w j*(2:ℝ)^(n+(n+w+j))*ordinaryPrimitiveGramPrice m U*‖Z‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (hR w j) (by positivity)) gramFee) (norm_nonneg _)
  have rows := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 2) _ ↦ source w j B original (h i))
  apply (paid w j (R w j) (hR w j) (shell w j)).trans
    ((mul_le_mul_of_nonneg_left rows nonneg).trans_eq ?_)
  rw [← Finset.mul_sum]
  ring

/-- Size of the two original creation and annihilation rows in Cartesian coordinates. -/
def ordinaryPhysicalRowPrice (m : ℝ) (U : Matrix (Fin n) (Fin 2) ℂ) : ℝ :=
  Real.sqrt (2*m) * ∑ j : Fin 2, ∑ i : Fin n, ‖U i j‖

theorem ordinary_physical_row_rectangle (s : Finset (ℕ × ℕ)) :
    ∃ r : Finset (ℕ × ℕ), ∃ A : ℝ, 0 ≤ A ∧
      ∀ (m : ℝ) (U : Matrix (Fin n) (Fin 2) ℂ) (j : Fin 2) (adj : Bool) (f : SchwartzMap Model ℂ),
        (s.sup (schwartzSeminormFamily ℂ Model ℂ)) (physicalSchwartzRow m (U.col j) adj f) ≤
          ordinaryPhysicalRowPrice m U*A*(r.sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  classical
  let p := s.sup (schwartzSeminormFamily ℂ Model ℂ)
  have hp : Continuous p := Seminorm.continuous_finsetSup fun i _ ↦
    (schwartz_withSeminorms ℂ Model ℂ).continuous_seminorm i
  let T := fun (b : Bool) (i : Fin n) ↦
    let X := SchwartzMap.smulLeftCLM ℂ (fun x : Model ↦ (x i : ℂ)/2)
    let d := lineDerivOpCLM ℂ (SchwartzMap Model ℂ) (EuclideanSpace.single i (1 : ℝ))
    if b then X-d else X+d
  let q := (Finset.univ : Finset (Bool × Fin n)).sup
    (fun a ↦ p.comp (T a.1 a.2).toLinearMap)
  have hq : Continuous q := Seminorm.continuous_finsetSup fun a _ ↦ hp.comp (T a.1 a.2).continuous
  obtain ⟨r,A,_,cost⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Model ℂ) q hq
  refine ⟨r,A,A.property,?_⟩
  intro m U j adj f
  let «λ₁» := fun k : Fin n ↦ if adj then starRingEnd ℂ (U k j) else U k j
  have factor (k : Fin n) : ‖«λ₁» k‖ = ‖U k j‖ := by cases adj <;> simp [«λ₁»]
  have eqn : physicalSchwartzRow m (U.col j) adj f =
      (Real.sqrt (2*m) : ℂ) • ∑ k : Fin n, «λ₁» k • T adj k f := by
    cases adj <;> simp [physicalSchwartzRow,«λ₁»,T,ContinuousLinearMap.sum_apply,Matrix.col]
  have component (k : Fin n) : p (T adj k f) ≤ q f :=
    Seminorm.le_finset_sup_apply (p:=fun a : Bool × Fin n ↦ p.comp (T a.1 a.2).toLinearMap)
      (i:=(adj,k)) (Finset.mem_univ _)
  let H := (r.sup (schwartzSeminormFamily ℂ Model ℂ)) f
  have price : q f ≤ (A : ℝ)*H := cost f
  have all : (∑ k : Fin n, ‖U k j‖) ≤ ∑ a : Fin 2, ∑ k : Fin n, ‖U k a‖ :=
    Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg (U k a)) (Finset.mem_univ j)
  change p _ ≤ _
  rw [eqn,map_smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (2*m)*∑ k : Fin n, p («λ₁» k • T adj k f) :=
      mul_le_mul_of_nonneg_left (Finset.map_sum_le_sum p _ _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (2*m)*∑ k : Fin n, ‖U k j‖*((A : ℝ)*H) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
        rw [map_smul_eq_mul,factor]
        exact mul_le_mul_of_nonneg_left ((component k).trans price) (norm_nonneg _)) (Real.sqrt_nonneg _)
    _ ≤ (Real.sqrt (2*m)*(∑ a : Fin 2,∑ k : Fin n,‖U k a‖))*((A : ℝ)*H) := by
      rw [← Finset.sum_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right all
        (mul_nonneg A.property (apply_nonneg _ _))) (Real.sqrt_nonneg _)
    _ = _ := by dsimp only [ordinaryPhysicalRowPrice,H]; ring

end PhysicalPureSymbolExpansion
end RegisteredAddressPairs
end FirstReachedDensity
end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
