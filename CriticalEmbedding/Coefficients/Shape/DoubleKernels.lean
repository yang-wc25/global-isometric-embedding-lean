import CriticalEmbedding.Coefficients.Shape.ChargedGridRows
import CriticalEmbedding.Coefficients.Shape.ReachedDensity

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

/-- All the determinants used by the two-sheet sublevel bound are
charged to the original finite book. The kernel basis is chosen once per
first cell, independently of the second cell, the frame and the amplitude. -/
theorem OriginalTerminalTemplates.registered_mixed_sheet_cost
    (windows:∀i side room,(book.template i side room).QuadraticWindows)
    (haar:∀i k l,(laws i k l).IsAddHaarMeasure) (compact:∀i k l,IsCompact (bodies i k l))
    (rp:0<r) (spatial:2≤n) :
    let Idx:=Σi:«ι»,Σside:Bool,Σroom:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    ∃ ε₀:ℝ,0<ε₀ ∧ ∃m dᵥ:ℕ,0<m ∧ 0<dᵥ ∧
    let exponent:=min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0<exponent ∧ ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rowBasis:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀inverseBound gain:ℝ,0≤inverseBound→0≤gain→∃ fee>0,
      ∀(i₁ i₂:«ι») (s₁ s₂:Bool) (a:book.Address i₁ s₁) (b:book.Address i₂ s₂)
        (L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model),‖L.symm.toContinuousLinearMap‖≤inverseBound→
      ∀(jet₁ jet₂:RegisteredJet),Surjective jet₁.2.1→Surjective jet₂.2.1→
        _root_.Dist.dist jet₁ ((a.mark,a.action),a.nominalJetPair book)<r →
        _root_.Dist.dist jet₂ ((b.mark,b.action),b.nominalJetPair book)<r →
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      ∀shift:StrongDual ℝ Model,∀c₁ c₂ ρ₀:ℝ,0<ρ₀→ρ₀≤|c₁|→ρ₀≤|c₂|→
        let idx:Idx:=⟨i₁,s₁,a.room,a.center⟩
        let rows:=fun l=>rankQKernelGraph ((templ idx).nominatedShape a.center) jet₁.2.1 (rowBasis idx l)
        let K:=bodies i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
        let L₂:=bodies i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
        let μ:=laws i₁ (a.haarSheet (registry:=book)) (a.haarArity (registry:=book))
        let ν:=laws i₂ (b.haarSheet (registry:=book)) (b.haarArity (registry:=book))
        let law₁:=compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)
        let law₂:=compactMaterialHaar (nativeRadialBody L₂) (nativeRadialLaw ν)
        let radius:=r*h^par.β
        let α:=fun t:ℝ=>1+radius*(t+1/2)
        (law₁.prod law₂).real {z:nativeRadialBody K×nativeRadialBody L₂ |
          let x:=nativeRadialSourceSplit _ z.1.val
          let y:=nativeRadialSourceSplit _ z.2.val
          |(nativeRegisteredPencilMatrix j₀ (β idx) rows
            (shift+(α x.2*c₁) • a.directionAt (book:=book) jet₁ radius x.1+
             (α y.2*c₂) • L (b.directionAt (book:=book) jet₂ radius y.1))).det|≤gain*ρ₀^n*h^par.η} ≤
          fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β) := by
  classical
  intro Idx templ
  obtain ⟨C,ε₀,m,dᵥ,hC,hε,_,hm,hd,qbound⟩:=book.quadratic_sublevel_inventory haar windows
  obtain ⟨β,rowBasis,hessian⟩:=book.registered_hessian_transport_inventory windows
  have hn:0<n:=by omega
  refine ⟨ε₀,hε,m,dᵥ,hm,hd,?_⟩
  intro exponent
  refine ⟨lt_min (by positivity) (by positivity),β,rowBasis,?_⟩
  intro inverseBound gain hInv hGain
  obtain ⟨κ,hκ,pairs⟩:=hessian inverseBound hInv
  let dimension (u:Idx):ℕ:=finrank ℝ (NativeMarkSource 96 ((templ u).cell u.2.2.2).d)
  let mass (u:Idx):ℝ:=(laws u.1 ⟨u.2.2.2.val.val.1,u.2.2.1.val.subset u.2.2.2.val.property.1⟩
    ((templ u).cell u.2.2.2).d).real (bodies u.1
      ⟨u.2.2.2.val.val.1,u.2.2.1.val.subset u.2.2.2.val.property.1⟩ ((templ u).cell u.2.2.2).d)
  let rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
  let factor:=(rem*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)
  have remPos:0<rem:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant_pos n
    (by linarith only [rp]) (by linarith only [rp])
  have factorNN:0≤factor:=Real.rpow_nonneg (div_nonneg (mul_nonneg remPos.le hGain) hκ.le) _
  let cost (uv:Idx×Idx):ℝ:=(r^dimension uv.2)⁻¹*(mass uv.1*C)+r⁻¹^2*(mass uv.1*mass uv.2*factor)
  have costNN (uv:Idx×Idx):0≤cost uv:=
    add_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg rp.le _)) (mul_nonneg ENNReal.toReal_nonneg hC.le))
      (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) factorNN))
  let fee:=1+∑uv:Idx×Idx,cost uv
  refine ⟨fee,add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun uv _=>costNN uv)),?_⟩
  intro i₁ i₂ s₁ s₂ a b L hL jet₁ jet₂ sur₁ sur₂ close₁ close₂ stage par h hp one tested
    shift c₁ c₂ ρ₀ hρ ha hb idx rows K L₂ μ ν law₁ law₂ radius α
  let other:Idx:=⟨i₂,s₂,b.room,b.center⟩
  letI:μ.IsAddHaarMeasure:=haar _ _ _
  letI:ν.IsAddHaarMeasure:=haar _ _ _
  have mf:μ K≠∞:=(show IsCompact K from compact _ _ _).measure_lt_top.ne
  have nf:ν L₂≠∞:=(show IsCompact L₂ from compact _ _ _).measure_lt_top.ne
  have pos:0<radius:=mul_pos rp (Real.rpow_pos_of_pos hp _)
  have small:radius≤r:=mul_le_of_le_one_right rp.le (Real.rpow_le_one hp.le one par.beta_pos.le)
  have quad:=qbound i₂ s₂ b.room b.center
  have dimBound:dimension other≤dᵥ:=by have hdim:=quad.1;change dimension other+1≤dᵥ at hdim;omega
  have raw:=book.addressed_radial_pair_price a b jet₁ jet₂ sur₁ sur₂ close₁ close₂
    (β idx) (rowBasis idx) L hκ (pairs idx other L hL) quad.2 haar compact spatial
    shift c₁ c₂ hp hρ pos small hGain ha hb tested
  have A:0≤mass idx*C:=mul_nonneg ENNReal.toReal_nonneg hC.le
  have B:0≤mass idx*mass other*factor:=mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) factorNN
  have analytic:=mixed_radial_sublevel_power hm hn dimBound hd hp one rp par.beta_pos.le par.eta_pos.le
    A B (min_le_left _ _) (min_le_right _ _)
  have finite₁:μ K*(ENNReal.ofReal ((radius^dimension other)⁻¹)*
      ENNReal.ofReal (C*(h^(par.η/2))^((m:ℝ)⁻¹)))≠∞:=ENNReal.mul_ne_top mf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have finite₂:μ K*ν L₂*ENNReal.ofReal (radius⁻¹^2*factor*h^(par.η/(4*(n:ℝ))))≠∞:=ENNReal.mul_ne_top (ENNReal.mul_ne_top mf nf) ENNReal.ofReal_ne_top
  have reduced:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite₁,finite₂⟩) raw
  rw [ENNReal.toReal_add finite₁ finite₂] at reduced
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg pos.le _)),
    ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _)),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (sq_nonneg _) factorNN) (Real.rpow_nonneg hp.le _))] at reduced
  have major:cost (idx,other)≤fee:=by
    have bound:=Finset.single_le_sum (f:=cost) (fun x _=>costNN x) (Finset.mem_univ (idx,other))
    dsimp only [fee];linarith
  apply le_trans reduced
  apply le_trans _ (mul_le_mul_of_nonneg_right major (Real.rpow_nonneg hp.le _))
  convert analytic using 1 <;> dsimp only [cost,mass,dimension,idx,other,factor,rem,radius,exponent] <;> ring


end RegisteredAddressPairs

/-- The same packet and its original Haar sources control the complete nonlinear
response on the sampling segment, including independent angles at each finite center. -/
def OriginalRoomFrozenResponses
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    (R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (laws i) (bodies i) a xm) : Prop :=
  let P:=R.packet
  ∀ degree m:ℕ,∀ price coord:ℝ,book.GaussianJets δ₁ 3 (degree+1+m) price →
    1≤coord → ‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖≤coord →
    ‖(nativeMomentEuclidean P.arity).symm.toContinuousLinearMap‖≤coord →
    (∀j,nativeSamplingUnitBall (P.arity j)⊆bodies i (P.sheet j) (P.arity j)) →
    P.FrozenMomentResponses degree m price coord ∧ P.FrozenAngularJets (degree+1+m) price

/-- The finite partition and its positive density fields on the actual
installed map and on a single reference budget. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityStagesAtAngularRadiusWithOrders
    (grades:PaidMaterialGrades n) (angularAt:ℕ→ℝ→ℝ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ) (keepInitial:Bool:=false) (keepLayout:Bool:=true) : Prop :=
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (if keepInitial then costs 0=quote.solvedSourceFees geometry ∧ jointCost 0=quote.initialJointFee ∧ slow 0=quote.initialSlowFee
      else costs 0=quote.solvedSourceFees geometry) ∧
    ∀ ceiling:ℕ→ℝ,(∀k,0<ceiling k)→
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      (∀k:ℕ,k≠0→caps k≤ceiling k) ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀(stage:ℕ) (state:stateᶠ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
      state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
      state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
      ‖state.low atlas centers terminalWidth‖≤guard →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wave:«ι»→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=costs stage
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) (angularAt stage state.amplitude) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (if keepLayout then ∀xm:M,
          ((R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
          (∀j,(R xm).packet.arity j≤anchors.momentArityBound) ∧
          OriginalRoomFrozenResponses (book:=book) (δ₁:=δ₁) (R xm)
        else ∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.«λ» quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2

/-- The original opening, angular marginal and fixed material reference
belong to this elected radial room, including after the spatial partition. -/
def OriginalRadialRoomTrace
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    (R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm) (keepRegistration : Bool := false) : Prop :=
  ∃y:Model,∃N:NormalMeanChart Vg qFrame site.reference (site.chart i) site.σ,
  ∃P:MaterialHaarRoom (laws i) (bodies i) N y,∃hx:xm∈(extChartAt IM (chart i)).source,
  ∃stamp kernel frame,∃menu:anchors.HaarMenu hx stamp kernel frame P a,
    MaterialEstimateWithRows keepRegistration
      (Nonempty (menu.WindowReceipt anchors hx stamp kernel frame
        ((integerFeedbackStressRead j₀) ∘ chartTensorField (site.chart i) site.demand.val)))
      (menu.RegisteredRawWindow anchors hx stamp kernel frame ∧ Convex ℝ P.window) ∧
    ∃labels:Fin P.count≃Fin R.packet.count,
      R.center=y ∧ R.normal=N ∧ P.RadialGaussianReadings R.packet labels ∧ R.packet.window=P.window ∧
      (∀j,R.packet.arity (labels j)=P.arity j+1 ∧ R.packet.sheet (labels j)=P.sheet j) ∧
      (∀ degree m:ℕ,∀price coord:ℝ,0≤price → book.GaussianJets δ₁ 3 (degree+1+m) price →
        1≤coord → ‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖≤coord →
        ‖(nativeMomentEuclidean P.arity).symm.toContinuousLinearMap‖≤coord →
        (∀j,nativeSamplingUnitBall (P.arity j)⊆bodies i (P.sheet j) (P.arity j)) →
        R.packet.FrozenAngularJets (degree+1+m) (radialMaterialJointFee n (degree+1+m) r price price)) ∧
        ∀ j,∃ read : nativeRadialBody (bodies i (P.sheet j) (P.arity j)) ≃ᵐ
              nativeRadialBodies (bodies i) (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
          MeasurePreserving read
            (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
              (nativeRadialLaw (laws i (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) ∧
          MeasurePreserving ((nativeRadialAngularKey _) ∘ read.symm)
            (R.packet.sheetLaw (labels j)) (P.sheetLaw j) ∧
          MaterialEstimateWithRows keepRegistration
            (∀z∈P.window,∀θ,R.packet.fieldRatio (labels j) z θ=
              P.fieldRatio j z (nativeRadialAngularKey _ (read.symm θ)))
            (R.packet.basis=P.basis ∧ ∀z∈P.window,∀θ,
              let draw:=read.symm θ
              let key:=nativeRadialAngularKey _ draw
              let α:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
              let fresh:=R.packet.original (labels j)
              let old:=P.original j
              fresh.frequency (z,fresh.offset z+R.packet.samplingRadius • θ.val)=
                α • old.frequency (z,old.offset z+P.samplingRadius • key.val)) ∧
          ∀ part reg cc inside order (z : R.active) (θ : R.packet.commonBody) (d : ℝ),
            let mark := ((R.dividedGaussian part reg cc inside order).menu (labels j)).mark θ (d,z.val)
            let draw := read.symm (R.packet.key (labels j) θ)
            let key := nativeRadialAngularKey _ draw
            let old := P.original j
            let p := (z.val,old.offset z.val+P.samplingRadius • key.val)
            let α := 1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
            let coords := EuclideanSpace.equiv (Fin n) ℝ
            mark.frequency=α • old.frequency p ∧
            mark.damping=markHessianForm (α • old.angular.hessian p) coords Complex.imCLM ∧
            mark.chirp=markHessianForm (α • old.angular.hessian p) coords Complex.reCLM ∧
            α∈Icc (1:ℝ) (1+P.samplingRadius) ∧
            ∀(K:Set Model),IsCompact K → Convex ℝ K → K⊆P.window →
            ∀(v:{s:ℝ//0<s}) (J:ℕ),1≤J → ∀fee:ℝ,P.JointCoefficientPrice J v K fee →
            ∀zref∈K,z.val∈K → ∀transition:Model→L[ℝ]Model,
              let target := α • old.frequency (zref,old.offset zref+P.samplingRadius • key.val)
              ‖mark.frequency.comp transition-target.comp transition‖≤
                (1+P.samplingRadius)*((fee/(v:ℝ))*_root_.Dist.dist z.val zref)*‖transition‖

theorem OriginalRadialRoomTrace.to_unregistered
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm} {keepRegistration:Bool}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R keepRegistration) :
    OriginalRadialRoomTrace (δ₁:=δ₁) anchors R := by
  cases keepRegistration
  · exact trace
  · obtain ⟨y,N,P,hx,stamp,kernel,frame,menu,receipt,labels,center,normal,readings,window,
      shape,angular,fields⟩:=trace
    refine ⟨y,N,P,hx,stamp,kernel,frame,menu,receipt.1,labels,center,normal,readings,window,
      shape,angular,?_⟩
    intro j
    obtain ⟨read,law,marginal,ratio,marks⟩:=fields j
    exact ⟨read,law,marginal,ratio.1,marks⟩

/-- The frequency tested at the reference is the chart frequency of the
original elected cell. The radial scalar, angular coordinate and original
sheet measure all come from the same draw used by the Gaussian position. -/
theorem OriginalRadialRoomTrace.address_frequency_at_reference
    {keepRegistration : Bool}
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R keepRegistration) :
    ∃y:Model,∃N:NormalMeanChart Vg qFrame site.reference (site.chart i) site.σ,
    ∃P:MaterialHaarRoom (laws i) (bodies i) N y,∃hx:xm∈(extChartAt IM (chart i)).source,
    ∃stamp kernel frame,∃menu:anchors.HaarMenu hx stamp kernel frame P a,
      ∃labels:Fin P.count≃Fin R.packet.count,
      MaterialEstimateWithRows keepRegistration (R.normal=N)
        (menu.RegisteredRawWindow anchors hx stamp kernel frame) ∧ R.packet.window=P.window ∧
      ∀j:Fin P.count,∃read:nativeRadialBody (bodies i (P.sheet j) (P.arity j))≃ᵐ
            nativeRadialBodies (bodies i) (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
        MeasurePreserving read
          (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
            (nativeRadialLaw (laws i (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) ∧
        ∀part reg cc supplied order (θ:R.packet.commonBody) (d:ℝ),
          let G:=R.dividedGaussian part reg cc supplied order
          let fz:=anchors.frozen (menu.index j).val
          let raw:=fun z=>frozen_mean_jet N (fz.mark,fz.action) z
          let draw:=read.symm (R.packet.key (labels j) θ)
          let u:=menu.sourceAngle anchors hx stamp kernel frame j (nativeRadialAngularKey _ draw).val
          let α:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
          let target:=fun z:Model=>α • fz.directionAt (book:=book) (raw z) P.samplingRadius u
          (∀z∈R.active,((G.menu (labels j)).mark θ (d,z)).frequency=target z) ∧
          ∀(K:Set Model),IsCompact K→Convex ℝ K→K⊆R.active→
          ∀(v:{s:ℝ//0<s}) (J:ℕ),1≤J→∀rate value fee:ℝ,
            R.packet.PolynomialGaussianBounds a rate value→R.packet.JointCoefficientPrice J v K fee→
          ∀c∈K,∀z∈K,∀C Z:Model→L[ℝ]Model,
            ‖((G.menu (labels j)).mark θ (d,c)).frequency.comp C-(target z).comp Z‖≤
              (fee/(v:ℝ)*_root_.Dist.dist c z)*‖C‖+value*‖C-Z‖ := by
  obtain ⟨y,N,P,hx,stamp,kernel,frame,menu,receipt,labels,_,normal,_,window,_,_,fields⟩:=trace
  refine ⟨y,N,P,hx,stamp,kernel,frame,menu,labels,?_,window,?_⟩
  · exact registeredTracePart receipt normal
  intro j
  obtain ⟨read,law,_,_,appears⟩:=fields j
  refine ⟨read,law,?_⟩
  intro part reg cc supplied order θ d G fz raw draw u α target
  have mark(z:Model)(hz:z∈R.active):((G.menu (labels j)).mark θ (d,z)).frequency=target z:=by
    have hzMet:N.metric z=met:=by rw [←normal,R.metric_eq]
    have physical:=(appears part reg cc supplied order ⟨z,hz⟩ θ d).1
    have tuple:=menu.sheet_gaussian_at_shift anchors hx stamp kernel frame j z hzMet P.samplingRadius
      (nativeRadialAngularKey _ draw).val d
    have frequency:(P.original j).frequency
        (z,(P.original j).offset z+P.samplingRadius • (nativeRadialAngularKey _ draw).val)=
        fz.directionAt (book:=book) (raw z) P.samplingRadius u:=by
      simpa only [MaterialHaarRoom.sheetPolynomial,one_smul] using congrArg Prod.fst tuple
    exact physical.trans (congrArg (fun ξ:StrongDual ℝ Model=>α • ξ) frequency)
  refine ⟨mark,?_⟩
  intro K compact convex subset v J first rate value fee values prices c hc z hz C Z
  rw [←mark z (subset hz)]
  exact R.divided_draw_frequency_difference part reg cc supplied order (labels j) θ
    v J first rate value fee values K compact convex subset prices d hc hz C Z

#print axioms OriginalRadialRoomTrace.address_frequency_at_reference

/-- Use the original sheet and its single radial factor on the whole first window.
The reference may lie outside the physical support of this particular site. -/
theorem OriginalRadialRoomTrace.address_frequency_on_window
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) :
    ∃y:Model,∃N:NormalMeanChart Vg qFrame site.reference (site.chart i) site.σ,
    ∃P:MaterialHaarRoom (laws i) (bodies i) N y,∃hx:xm∈(extChartAt IM (chart i)).source,
    ∃stamp kernel frame,∃menu:anchors.HaarMenu hx stamp kernel frame P a,
    ∃labels:Fin P.count≃Fin R.packet.count,
      R.normal=N ∧ R.packet.window=P.window ∧ menu.RegisteredRawWindow anchors hx stamp kernel frame ∧
      ∀j:Fin P.count,∃read:nativeRadialBody (bodies i (P.sheet j) (P.arity j))≃ᵐ
            nativeRadialBodies (bodies i) (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
        MeasurePreserving read
          (compactMaterialHaar (nativeRadialBody (bodies i (P.sheet j) (P.arity j)))
            (nativeRadialLaw (laws i (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) ∧
        ∀part reg cc supplied order (θ:R.packet.commonBody) (d:ℝ),
          let G:=R.dividedGaussian part reg cc supplied order
          let fz:=anchors.frozen (menu.index j).val
          let raw:=fun z=>frozen_mean_jet N (fz.mark,fz.action) z
          let draw:=read.symm (R.packet.key (labels j) θ)
          let u:=menu.sourceAngle anchors hx stamp kernel frame j (nativeRadialAngularKey _ draw).val
          let α:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
          let direction:=fun z:Model=>α • fz.directionAt (book:=book) (raw z) P.samplingRadius u
          ∀(v:{s:ℝ//0<s}) (J:ℕ),1≤J→∀rate value fee:ℝ,
            R.packet.PolynomialGaussianBounds a rate value→
          ∀{c z:Model},c∈R.active→z∈R.packet.window→
            (∀K⊆R.packet.window,R.packet.JointCoefficientPrice J v K fee)→
          ∀C Z:Model→L[ℝ]Model,
            ‖((G.menu (labels j)).mark θ (d,c)).frequency.comp C-(direction z).comp Z‖≤
              (fee/(v:ℝ)*_root_.Dist.dist c z)*‖C‖+value*‖C-Z‖ := by
  obtain ⟨y,N,P,hx,stamp,kernel,frame,menu,receipt,labels,_,normal,_,window,_,_,fields⟩:=trace
  refine ⟨y,N,P,hx,stamp,kernel,frame,menu,labels,normal,window,receipt.2.1,?_⟩
  have convex:Convex ℝ R.packet.window:=by rw [window]; exact receipt.2.2
  intro j
  obtain ⟨read,law,_,whole,_⟩:=fields j
  refine ⟨read,law,?_⟩
  intro part reg cc supplied order θ d G fz raw draw u α direction v J first rate value fee
    values c z active hz paid C Z
  have cover:segment ℝ c z⊆R.packet.window:=convex.segment_subset (R.subset active) hz
  have compact:IsCompact (segment ℝ c z):=by
    rw [segment_eq_image]
    exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have bound:=R.divided_draw_frequency_to_window part reg cc supplied order (labels j) θ
    v J first rate value fee values (segment ℝ c z) compact (convex_segment (𝕜:=ℝ) c z) cover
    (paid _ cover) d active (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) C Z
  have hzP:z∈P.window:=window ▸ hz
  have equal:=whole.2.2 z hzP (R.packet.key (labels j) θ)
  have hzMet:N.metric z=met:=by rw [←normal,R.metric_eq]
  have tuple:=menu.sheet_gaussian_at_shift anchors hx stamp kernel frame j z hzMet P.samplingRadius
    (nativeRadialAngularKey _ draw).val d
  have freq:(P.original j).frequency
      (z,(P.original j).offset z+P.samplingRadius • (nativeRadialAngularKey _ draw).val)=
      fz.directionAt (book:=book) (raw z) P.samplingRadius u:=by
    simpa only [MaterialHaarRoom.sheetPolynomial,one_smul] using congrArg Prod.fst tuple
  let field:=R.packet.original (labels j)
  have target:field.frequency (z,field.offset z+R.packet.samplingRadius • (R.packet.key (labels j) θ).val)=
      direction z:=equal.trans (congrArg (fun ξ:StrongDual ℝ Model=>α • ξ) freq)
  change ‖((G.menu (labels j)).mark θ (d,c)).frequency.comp C-
    (field.frequency (z,field.offset z+R.packet.samplingRadius • (R.packet.key (labels j) θ).val)).comp Z‖≤_ at bound
  rwa [target] at bound

#print axioms OriginalRadialRoomTrace.address_frequency_on_window

/-- The radial product purchase keeps the basis of the original signed pencil. -/
theorem OriginalRadialRoomTrace.basis_eq
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) : R.packet.basis=eb := by
  obtain ⟨y,N,P,hx,stamp,kernel,frame,menu,_,labels,_,_,_,_,_,_,fields⟩:=trace
  obtain ⟨_,_,_,whole,_⟩:=fields ⟨0,P.positiveCount⟩
  exact whole.2.1.trans menu.basis_eq

#print axioms OriginalRadialRoomTrace.basis_eq

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- For each registered physical sheet choose its live book address once. The
change of variables carries the actual sheet law, and the same transformed draw
gives the frequency tested at every reference in its original room. -/
theorem OriginalRadialRoomTrace.live_sheet_at_reference
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) (j:Fin R.packet.count) :
    ∃ frozen live:book.Address i true,
      let field:=fun z=>frozen_mean_jet R.normal (frozen.mark,frozen.action) z
      let K:=bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      let μ:=laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
      ∃take:nativeRadialBodies (bodies i) (R.packet.sheet j) (R.packet.arity j)≃ᵐnativeRadialBody K,
        MeasurePreserving take (R.packet.sheetLaw j) (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)) ∧
        ∀z∈R.packet.window,
          Surjective (field z).2.1 ∧ _root_.Dist.dist (field z) ((live.mark,live.action),live.nominalJetPair book)<r ∧
          let frequency:=fun θ=>
            let t:=nativeRadialSourceSplit _ (take θ).val
            (1+a*(t.2+1/2)) • live.directionAt (book:=book) (field z) a t.1
          Measurable frequency ∧
          ∀part reg cc supplied order (θ:R.packet.commonBody) (d:ℝ)
            (v:{s:ℝ//0<s}) (J:ℕ),1≤J→∀rate value fee:ℝ,
            R.packet.PolynomialGaussianBounds a rate value→
            (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J v Z fee)→
            ∀c∈R.active,∀C Z:Model→L[ℝ]Model,
              ‖(((R.dividedGaussian part reg cc supplied order).menu j).mark θ (d,c)).frequency.comp C-
                (frequency (R.packet.key j θ)).comp Z‖≤
                (fee/(v:ℝ)*_root_.Dist.dist c z)*‖C‖+value*‖C-Z‖ := by
  obtain ⟨y,N,P,hx,stamp,kernel,frames,menu,labels,normal,window,registered,fields⟩:=
    trace.address_frequency_on_window (anchors:=anchors)
  subst N
  obtain ⟨j,rfl⟩:=labels.surjective j
  let label:anchors.Label i true:=(menu.index j).val
  let frozen:=anchors.frozen label
  obtain ⟨observer,member,convertAngle,angleLaw,matched⟩:=
    menu.registered_radial_sheet anchors hx stamp kernel frames registered j
  let live:=anchors.matched label observer member
  obtain ⟨read,readLaw,compares⟩:=fields j
  let K:=bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
  let μ:=laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book))
  let take:=read.symm.trans convertAngle
  refine ⟨frozen,live,take,angleLaw.comp (readLaw.symm read),?_⟩
  intro z hz
  let raw:=frozen_mean_jet R.normal (frozen.mark,frozen.action) z
  have hzP:z∈P.window:=window ▸ hz
  have fit:=matched z hzP
  refine ⟨fit.1,fit.2.1,?_⟩
  intro frequency
  have smoothDir:ContinuousOn (live.directionAt (book:=book) raw a) K:=
    registered_address_continuous live raw fit.1 fit.2.1 a
      ⟨menu.radius ▸ P.radius_pos.le,menu.scale_le⟩
  have angular:Measurable (fun t:nativeRadialBody K=>
      live.directionAt (book:=book) raw a (nativeRadialSourceSplit _ t.val).1):=
    (continuousOn_iff_continuous_restrict.mp smoothDir).measurable.comp
      (nativeRadialAngularKey_continuous K).measurable
  have radial:Continuous (fun t:nativeRadialBody K=>
      1+a*((nativeRadialSourceSplit _ t.val).2+1/2)):=
    continuous_const.add (continuous_const.mul
      ((continuous_snd.comp ((nativeRadialSourceSplit _).continuous.comp continuous_subtype_val)).add continuous_const))
  refine ⟨(radial.measurable.smul angular).comp take.measurable,?_⟩
  intro part reg cc supplied order θ d v J first rate value fee values joint c active C Z
  let draw:=read.symm (R.packet.key (labels j) θ)
  let shift:=menu.sourceAngle anchors hx stamp kernel frames j (nativeRadialAngularKey _ draw).val
  have eqn:=fit.2.2 draw
  have same:frequency (R.packet.key (labels j) θ)=
      (1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)) •
        frozen.directionAt (book:=book) raw P.samplingRadius shift:=by
    change (1+a*((nativeRadialSourceSplit _ (convertAngle draw).val).2+1/2)) •
      live.directionAt (book:=book) raw a (nativeRadialSourceSplit _ (convertAngle draw).val).1=_
    rw [←menu.radius,eqn.1,eqn.2]
  rw [same]
  exact compares part reg cc supplied order θ d v J first rate value fee values active hz joint C Z

#print axioms OriginalRadialRoomTrace.live_sheet_at_reference

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- The addresses and law map for one physical letter. They stay fixed as the
reference, the other letters and the interference covector vary. -/
structure OriginalRadialSheetReading
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    (R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm) (j:Fin R.packet.count) where
  frozen : book.Address i true
  live : book.Address i true
  take : nativeRadialBodies (bodies i) (R.packet.sheet j) (R.packet.arity j)≃ᵐnativeRadialBody
    (bodies i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book)))
  law : MeasurePreserving take (R.packet.sheetLaw j)
    (compactMaterialHaar _ (nativeRadialLaw (laws i (live.haarSheet (registry:=book)) (live.haarArity (registry:=book)))))
  reference :
    let field:=fun z=>frozen_mean_jet R.normal (frozen.mark,frozen.action) z
    ∀z∈R.packet.window,
      Surjective (field z).2.1 ∧ _root_.Dist.dist (field z) ((live.mark,live.action),live.nominalJetPair book)<r ∧
      let frequency:=fun θ=>
        let t:=nativeRadialSourceSplit _ (take θ).val
        (1+a*(t.2+1/2)) • live.directionAt (book:=book) (field z) a t.1
      Measurable frequency ∧
      ∀part reg cc supplied order (θ:R.packet.commonBody) (d:ℝ)
        (v:{s:ℝ//0<s}) (J:ℕ),1≤J→∀rate value fee:ℝ,
        R.packet.PolynomialGaussianBounds a rate value→
        (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J v Z fee)→
        ∀c∈R.active,∀C Z:Model→L[ℝ]Model,
          ‖(((R.dividedGaussian part reg cc supplied order).menu j).mark θ (d,c)).frequency.comp C-
        (frequency (R.packet.key j θ)).comp Z‖≤
        (fee/(v:ℝ)*_root_.Dist.dist c z)*‖C‖+value*‖C-Z‖

noncomputable def OriginalRadialRoomTrace.registered_sheet
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) (j:Fin R.packet.count) :
    OriginalRadialSheetReading (book:=book) R j :=
  let proof:=trace.live_sheet_at_reference (anchors:=anchors) j
  let lhs:=proof.choose_spec
  let rhs:=lhs.choose_spec
  ⟨proof.choose,lhs.choose,rhs.choose,rhs.choose_spec.1,rhs.choose_spec.2⟩

/-- Transfer an event on a pair of independent sheets, including an event for
which only its outer measure has been estimated. -/
private theorem measured_radial_pair_preimage
    {X₁ Y₁ X₂ Y₂:Type*} [MeasurableSpace X₁] [MeasurableSpace Y₁]
    [MeasurableSpace X₂] [MeasurableSpace Y₂]
    (e₁:X₁≃ᵐY₁) (e₂:X₂≃ᵐY₂) {μ₁:Measure X₁} {μ₂:Measure X₂} {ν₁:Measure Y₁} {ν₂:Measure Y₂}
    [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    (p₁:MeasurePreserving e₁ μ₁ ν₁) (p₂:MeasurePreserving e₂ μ₂ ν₂) (event:Set (Y₁×Y₂)) :
    (μ₁.prod μ₂).real ((e₁.prodCongr e₂) ⁻¹' event)=(ν₁.prod ν₂).real event := by
  have eqn:(μ₁.prod μ₂).map (e₁.prodCongr e₂)=ν₁.prod ν₂:=(p₁.prod p₂).map_eq
  rw [measureReal_def,measureReal_def,←eqn,(e₁.prodCongr e₂).map_apply]

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- Price the mixed determinant on the two actual sheet laws of any two
purchased rooms. Each trace fixes the same address and measure-preserving
reading that it uses to compare its Gaussian mark at the reference. -/
theorem OriginalTerminalTemplates.registered_room_pair_cost
    (windows:∀i side room,(book.template i side room).QuadraticWindows)
    (haar:∀i k l,(laws i k l).IsAddHaarMeasure) (compact:∀i k l,IsCompact (bodies i k l))
    (rp:0<r) (spatial:2≤n) :
    let Idx:=Σi:«ι»,Σside:Bool,Σroom:book.rooms i side,(book.template i side room).centers
    let templ:=fun u:Idx=>book.template u.1 u.2.1 u.2.2.1
    ∃ ε₀:ℝ,0<ε₀ ∧ ∃m dᵥ:ℕ,0<m ∧ 0<dᵥ ∧
    let exponent:=min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0<exponent ∧ ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rowBasis:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀inverseBound gain:ℝ,0≤inverseBound→0≤gain→∃ fee>0,
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=r*h^par.β
      ∀{site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ i₂:«ι»} {xm₁ xm₂:M}
        (R₁:OriginalSpatialSiteRoom (h:=qFrame) site i₁ j₀ met (nativeRadialLaws (laws i₁))
          (nativeRadialBodies (bodies i₁)) radius xm₁)
        (R₂:OriginalSpatialSiteRoom (h:=qFrame) site i₂ j₀ met (nativeRadialLaws (laws i₂))
          (nativeRadialBodies (bodies i₂)) radius xm₂)
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=anchors) j
      let B₂:=tr₂.registered_sheet (anchors:=anchors) k
      ∀z₁∈R₁.packet.window,∀z₂∈R₂.packet.window,
      ∀(L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model),‖L.symm.toContinuousLinearMap‖≤inverseBound→
      ∀shift:StrongDual ℝ Model,∀c₁ c₂ ρ₀:ℝ,0<ρ₀→ρ₀≤|c₁|→ρ₀≤|c₂|→
        let raw₁:=frozen_mean_jet R₁.normal (A.frozen.mark,A.frozen.action) z₁
        let raw₂:=frozen_mean_jet R₂.normal (B₂.frozen.mark,B₂.frozen.action) z₂
        let idx:Idx:=⟨i₁,true,A.live.room,A.live.center⟩
        let rows:=fun l=>rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rowBasis idx l)
        let α:=fun v:ℝ=>1+radius*(v+1/2)
        ((R₁.packet.sheetLaw j).prod (R₂.packet.sheetLaw k)).real {u |
          let u₁:=nativeRadialSourceSplit _ (A.take u.1).val
          let u₂:=nativeRadialSourceSplit _ (B₂.take u.2).val
          |(nativeRegisteredPencilMatrix j₀ (β idx) rows
            (shift+(α u₁.2*c₁) • A.live.directionAt (book:=book) raw₁ radius u₁.1+
              (α u₂.2*c₂) • L (B₂.live.directionAt (book:=book) raw₂ radius u₂.1))).det|≤gain*ρ₀^n*h^par.η} ≤
          fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β) := by
  classical
  intro Idx templ
  obtain ⟨ε,hε,m,dᵥ,hm,hd,he,β,basis,menu⟩:=book.registered_mixed_sheet_cost windows haar compact rp spatial
  refine ⟨ε,hε,m,dᵥ,hm,hd,he,β,basis,?_⟩
  intro inverseBound gain positive nonnegative
  obtain ⟨fee,hfee,prices⟩:=menu inverseBound gain positive nonnegative
  refine ⟨fee,hfee,?_⟩
  intro stage par h hp one small radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂
    z₁ h₁ z₂ h₂ L hL shift c₁ c₂ ρ₀ hρ ha hb raw₁ raw₂ idx rows α
  have fit₁:=A.reference z₁ h₁
  have fit₂:=B₂.reference z₂ h₂
  have paid:=prices i₁ i₂ true true A.live B₂.live L hL raw₁ raw₂ fit₁.1 fit₂.1
    fit₁.2.1 fit₂.2.1 stage par h hp one small shift c₁ c₂ ρ₀ hρ ha hb
  let K₁:=bodies i₁ (A.live.haarSheet (registry:=book)) (A.live.haarArity (registry:=book))
  let K₂:=bodies i₂ (B₂.live.haarSheet (registry:=book)) (B₂.live.haarArity (registry:=book))
  let μ₁:=laws i₁ (A.live.haarSheet (registry:=book)) (A.live.haarArity (registry:=book))
  let μ₂:=laws i₂ (B₂.live.haarSheet (registry:=book)) (B₂.live.haarArity (registry:=book))
  letI:μ₁.IsAddHaarMeasure:=haar _ _ _
  letI:μ₂.IsAddHaarMeasure:=haar _ _ _
  letI:(nativeRadialLaw μ₁).IsAddHaarMeasure:=nativeRadialLaw_haar μ₁
  letI:(nativeRadialLaw μ₂).IsAddHaarMeasure:=nativeRadialLaw_haar μ₂
  letI:IsFiniteMeasure (compactMaterialHaar (nativeRadialBody K₁) (nativeRadialLaw μ₁)):=
    (compactMaterialHaar_spec _ _ (nativeRadialBody_compact (compact _ _ _))).1
  letI:IsFiniteMeasure (compactMaterialHaar (nativeRadialBody K₂) (nativeRadialLaw μ₂)):=
    (compactMaterialHaar_spec _ _ (nativeRadialBody_compact (compact _ _ _))).1
  letI:(nativeRadialLaws (laws i₁) (R₁.packet.sheet j) (R₁.packet.arity j)).IsAddHaarMeasure:=R₁.haar j
  letI:(nativeRadialLaws (laws i₂) (R₂.packet.sheet k) (R₂.packet.arity k)).IsAddHaarMeasure:=R₂.haar k
  letI:IsFiniteMeasure (R₁.packet.sheetLaw j):=(compactMaterialHaar_spec _ _ (R₁.compact j)).1
  letI:IsFiniteMeasure (R₂.packet.sheetLaw k):=(compactMaterialHaar_spec _ _ (R₂.compact k)).1
  let bad:Set (nativeRadialBody K₁×nativeRadialBody K₂):={u |
    let u₁:=nativeRadialSourceSplit _ u.1.val
    let u₂:=nativeRadialSourceSplit _ u.2.val
    |(nativeRegisteredPencilMatrix j₀ (β idx) rows
      (shift+(α u₁.2*c₁) • A.live.directionAt (book:=book) raw₁ radius u₁.1+
        (α u₂.2*c₂) • L (B₂.live.directionAt (book:=book) raw₂ radius u₂.1))).det|≤gain*ρ₀^n*h^par.η}
  exact (measured_radial_pair_preimage A.take B₂.take A.law B₂.law bad).le.trans paid

#print axioms OriginalRadialRoomTrace.registered_sheet
#print axioms OriginalTerminalTemplates.registered_room_pair_cost

theorem radial_sheet_outer_price {X₁ Y₁ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace Y₁]
    {μ₁ : Measure X₁} {ν₁ : Measure Y₁} [IsFiniteMeasure μ₁]
    {κ : X₁ → Y₁} (p₁ : MeasurePreserving κ μ₁ ν₁)
    (event : Set Y₁) {fee : ℝ} (hn : 0 ≤ fee)
    (h : ν₁ event ≤ ENNReal.ofReal fee) : μ₁.real (κ ⁻¹' event) ≤ fee := by
  have src : ν₁.real event ≤ fee := by
    have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal hn] at h₁
    exact h₁
  have «hull» : μ₁.real (κ ⁻¹' toMeasurable ν₁ event) = ν₁.real event := by
    rw [measureReal_def, ← Measure.map_apply p₁.measurable (measurableSet_toMeasurable ν₁ event),
      p₁.map_eq, measure_toMeasurable, measureReal_def]
  exact (measureReal_mono (Set.preimage_mono (f:=κ) (subset_toMeasurable ν₁ event))).trans
    («hull».le.trans src)

/-- Price the ordinary spectral event for the actual ratio returned by the
elected radial shader. The angular marginal and the ratio identity refer to
the same physical sheet and the same point in its purchased window. -/
theorem OriginalRadialRoomTrace.ordinary_sheet_price
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true)
    (haar:∀k l,(laws i k l).IsAddHaarMeasure) (compact:∀k l,IsCompact (bodies i k l))
    (j:Fin R.packet.count) (z:Model) (hz:z∈R.packet.window) (ε₀:ℝ) (hp:0≤ε₀) (one:ε₀≤1) :
    (R.packet.sheetLaw j).real (spectralFailure (R.packet.fieldRatio j z) ε₀)≤
      anchors.ordinaryRatioBudget*ε₀/a := by
  obtain ⟨y,N,P,hx,stamp,kernel,frames,menu,receipt,labels,_,normal,_,window,_,_,fields⟩:=trace
  obtain ⟨W⟩:=receipt.1
  obtain ⟨j,rfl⟩:=labels.surjective j
  obtain ⟨read,_,marginal,same,_⟩:=fields j
  have hzP:z∈P.window:=window ▸ hz
  have atMetric:N.metric z=met:=by rw [←normal,R.metric_eq]
  let B:=spectralFailure (P.fieldRatio j z) ε₀
  let μ:=P.sheetLaw j
  let ν:=R.packet.sheetLaw (labels j)
  let key:=(nativeRadialAngularKey _) ∘ read.symm
  letI:((laws i) (P.sheet j) (P.arity j)).IsAddHaarMeasure:=haar _ _
  letI:IsFiniteMeasure μ:=(compactMaterialHaar_spec _ _ (compact _ _)).1
  letI:(nativeRadialLaws (laws i) (R.packet.sheet (labels j)) (R.packet.arity (labels j))).IsAddHaarMeasure:=R.haar _
  letI:IsFiniteMeasure ν:=(compactMaterialHaar_spec _ _ (R.compact _)).1
  have original:=OriginalTerminalTemplates.Anchors.HaarMenu.WindowReceipt.ordinary_ratio_sheet_failure
    anchors hx stamp kernel frames menu W haar compact z hzP j ε₀ hp one
  rw [←menu.fieldRatio_eq anchors hx stamp kernel frames j z atMetric] at original
  have actual:spectralFailure (R.packet.fieldRatio (labels j) z) ε₀=key ⁻¹' B:=by
    rw [funext (same.1 z hzP)]
    rfl
  rw [actual]
  conv_rhs => rw [← menu.radius]
  exact radial_sheet_outer_price (μ₁:=ν) (ν₁:=μ) (κ:=key) marginal B
    (div_nonneg (mul_nonneg (zero_le_one.trans anchors.ordinaryRatioBudget_spec.1) hp)
      P.radius_pos.le) original

/-- Projection of the actual cubature point to a named radial sheet. The
complementary coordinates contribute exactly their original product mass. -/
theorem material_radial_moment_event_price {m:ℕ} {H:Type*} (sheet:Fin m→H)
    (actual arity:Fin m→ℕ) (shape:actual=fun j=>arity j+1) (j:Fin m) :
    let body:=nativeRadialBodies (fun (_:H) k=>nativeSamplingUnitBall k)
    let law:=nativeRadialLaws (fun (_:H) k=>(volume:Measure (NativeMarkSource 96 k)))
    let key:=materialSheetKey actual (fun l=>body (sheet l) (actual l)) j ∘ radialMomentCommonRead sheet actual arity shape
    ∀event:Set (body (sheet j) (actual j)),
      (radialMomentHaar arity).real (key ⁻¹' event)≤
        (radialOtherSheetMass arity j).toReal*(compactMaterialHaar (body (sheet j) (actual j)) (law (sheet j) (actual j))).real event := by
  subst actual
  intro body law key event
  let K:=nativeRadialBody (nativeSamplingUnitBall (arity j))
  let μ:=compactMaterialHaar K (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity j))))
  letI: (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity j)))).IsAddHaarMeasure:=
    nativeRadialLaw_haar volume
  letI:IsFiniteMeasure μ:=(compactMaterialHaar_spec _ _ (nativeRadialBody_compact (nativeSamplingUnitBall_compact _))).1
  exact radialMomentSheet_event_price arity j μ id (MeasurePreserving.id μ) event

/-- The probability estimate on two realized sheets transfers to the product
of their full moment laws before the two cubature nodes are drawn. -/
theorem material_radial_moment_pair_price {m n₁:ℕ} {H H₁:Type*}
    (sheet:Fin m→H) (other:Fin n₁→H₁) (actual arity:Fin m→ℕ) (actual₁ arity₁:Fin n₁→ℕ)
    (shape:actual=fun j=>arity j+1) (shape₁:actual₁=fun j=>arity₁ j+1) (j:Fin m) (k:Fin n₁) :
    let body:=nativeRadialBodies (fun (_:H) a=>nativeSamplingUnitBall a)
    let body₁:=nativeRadialBodies (fun (_:H₁) a=>nativeSamplingUnitBall a)
    let law:=nativeRadialLaws (fun (_:H) a=>(volume:Measure (NativeMarkSource 96 a)))
    let law₁:=nativeRadialLaws (fun (_:H₁) a=>(volume:Measure (NativeMarkSource 96 a)))
    let μ:=compactMaterialHaar (body (sheet j) (actual j)) (law (sheet j) (actual j))
    let ν:=compactMaterialHaar (body₁ (other k) (actual₁ k)) (law₁ (other k) (actual₁ k))
    let key:=materialSheetKey actual (fun l=>body (sheet l) (actual l)) j ∘ radialMomentCommonRead sheet actual arity shape
    let key₁:=materialSheetKey actual₁ (fun l=>body₁ (other l) (actual₁ l)) k ∘ radialMomentCommonRead other actual₁ arity₁ shape₁
    ∀event:Set (body (sheet j) (actual j)×body₁ (other k) (actual₁ k)),
      ((radialMomentHaar arity).prod (radialMomentHaar arity₁)).real ((Prod.map key key₁) ⁻¹' event)≤
        ((radialOtherSheetMass arity j).toReal*(radialOtherSheetMass arity₁ k).toReal)*(μ.prod ν).real event := by
  subst actual
  subst actual₁
  intro body body₁ law law₁ μ ν key key₁ event
  exact radialMomentSheet_pair_price arity arity₁ j k event

#print axioms OriginalRadialRoomTrace.ordinary_sheet_price
#print axioms material_radial_moment_event_price
#print axioms material_radial_moment_pair_price

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- The exact two-dimensional right kernel at every sampled angular coordinate
comes from the inverse chart of the selected cell throughout its guard. -/
theorem OriginalRadialRoomTrace.sheet_kernel_dimension
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) (j:Fin R.packet.count)
    (z:Model) (hz:z∈R.packet.window)
    (t:nativeRadialBodies (bodies i) (R.packet.sheet j) (R.packet.arity j)) :
    let fresh:=R.packet.original j
    let p:=(z,fresh.offset z+R.packet.samplingRadius • t.val)
    finrank ℝ (mixedStressPencil R.normal.stress (R.normal.row z) (fresh.frequency p)).ker=2 := by
  obtain ⟨y,N,P,hx,stamp,kernel,frames,menu,receipt,labels,_,normal,_,window,_,_,fields⟩:=trace
  subst N
  obtain ⟨j,rfl⟩:=labels.surjective j
  intro fresh p
  obtain ⟨read,_,_,whole,_⟩:=fields j
  obtain ⟨observer,member,toLive,_,matched⟩:=
    menu.registered_radial_sheet anchors hx stamp kernel frames receipt.2.1 j
  let l:anchors.Label i true:=(menu.index j).val
  let frozen:=anchors.frozen l
  let live:=anchors.matched l observer member
  let raw:=frozen_mean_jet R.normal (frozen.mark,frozen.action) z
  let draw:=read.symm t
  let source:=(nativeRadialAngularKey _ draw).val
  let key:=nativeRadialAngularKey _ (toLive draw)
  let α:=1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
  let ξ:=live.directionAt (book:=book) raw P.samplingRadius key.val
  have hzP:z∈P.window:=window ▸ hz
  have fit:=matched z hzP
  have ray:α≠0:=by
    have low:=draw.property.2.1
    have nonneg:0≤(nativeRadialSourceSplit _ draw.val).2+1/2:=by linarith
    exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.radius_pos.le nonneg)).ne'
  obtain ⟨_,_,_,works,guard⟩:=live.gaussian_guard_domain book
  have center:=works raw ⟨fit.1,fit.2.1⟩
  have radius:P.samplingRadius∈Icc 0 r:=⟨P.radius_pos.le,menu.radius.le.trans menu.scale_le⟩
  have inside:=guard raw ⟨fit.1,fit.2.1⟩ P.samplingRadius radius key.val key.property
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,inverse,_⟩:=center.2
  have chart:=inverse _ inside
  have dimension:finrank ℝ (mixedStressPencil j₀ (R.normal.row z) ξ).ker=2:=
    ((chart.2.2 _ chart.1).mpr rfl).1
  let old:=P.original j
  have tuple:=menu.sheet_gaussian_at_shift anchors hx stamp kernel frames j z
    (show R.normal.metric z=met by rw [R.metric_eq]) P.samplingRadius source 0
  have value:old.frequency (z,old.offset z+P.samplingRadius • source)=
      frozen.directionAt (book:=book) raw P.samplingRadius
        (menu.sourceAngle anchors hx stamp kernel frames j source):=by
    simpa only [MaterialHaarRoom.sheetPolynomial,one_smul] using congrArg Prod.fst tuple
  have equal:fresh.frequency p=α • ξ:=(whole.2.2 z hzP t).trans
    (congrArg (fun v:StrongDual ℝ Model=>α • v) (value.trans (fit.2.2 draw).2.symm))
  have ker:(mixedStressPencil j₀ (R.normal.row z) (α • ξ)).ker=
      (mixedStressPencil j₀ (R.normal.row z) ξ).ker:=by
    ext u
    change mixedStressPencil j₀ (R.normal.row z) (α • ξ) u=0 ↔ mixedStressPencil j₀ (R.normal.row z) ξ u=0
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_zero,ray,false_or]
  rw [R.tensor_eq,equal,ker,dimension]

#print axioms OriginalRadialRoomTrace.sheet_kernel_dimension

section OriginalMomentWordPrices

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 Metric MeasureTheory

local notation:max "momentCore" idx:arg =>
  nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun a x=>(fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation:max "ordinaryLaw" idx:arg => (fun (_:momentCore idx) k=>(volume:Measure (NativeMarkSource 96 k)))
local notation:max "ordinaryBody" idx:arg => (fun (_:momentCore idx) k=>nativeSamplingUnitBall k)

variable {cbk:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb (fun i=>(fun (_:nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)     B q (fun a x=>(fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) k=>(volume:Measure (NativeMarkSource 96 k)))) (fun i=>(fun (_:nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)     B q (fun a x=>(fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) k=>nativeSamplingUnitBall k)) r}
    (bank:cbk.Anchors δ₁ δpos δsmall)

/-- Both surviving letters are read on the full, independent site moment laws. Their
integer coefficients retain the ratio of the two actual band wavelengths. -/
theorem OriginalTerminalTemplates.Anchors.registered_moment_word_cost
    (windows:∀i side room,(cbk.template i side room).QuadraticWindows)
    (rp:0<r) (spatial:2≤n) :
    let Idx:=Σi:«ι»,Σside:Bool,Σroom:cbk.rooms i side,(cbk.template i side room).centers
    let templ:=fun u:Idx=>cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀:ℝ,0<ε₀ ∧ ∃m dᵥ:ℕ,0<m ∧ 0<dᵥ ∧
    let exponent:=min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0<exponent ∧ ∃β:Idx→Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃rowBasis:(u:Idx)→Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀inverseBound gain:ℝ,0≤inverseBound→0≤gain→∃ fee>0,
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=r*h^par.β
      ∀{site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ i₂:«ι»} {xm₁ xm₂:M}
        (R₁:OriginalSpatialSiteRoom (h:=qFrame) site i₁ j₀ met (nativeRadialLaws (ordinaryLaw i₁))
          (nativeRadialBodies (ordinaryBody i₁)) radius xm₁)
        (R₂:OriginalSpatialSiteRoom (h:=qFrame) site i₂ j₀ met (nativeRadialLaws (ordinaryLaw i₂))
          (nativeRadialBodies (ordinaryBody i₂)) radius xm₂)
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=bank) j
      let B₂:=tr₂.registered_sheet (anchors:=bank) k
      ∀z₁∈R₁.packet.window,∀z₂∈R₂.packet.window,
      ∀(L:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model),‖L.symm.toContinuousLinearMap‖≤inverseBound→
      ∀(arity₁:Fin R₁.packet.count→ℕ) (arity₂:Fin R₂.packet.count→ℕ)
        (shape₁:R₁.packet.arity=fun j=>arity₁ j+1) (shape₂:R₂.packet.arity=fun j=>arity₂ j+1),
      ∀{Key:Type*} [DecidableEq Key] (word:Key→₀ℤ) (fine:Key→Bool),
        (∑l∈word.support,|(word l:ℝ)|)≤4 → ∀a∈word.support,∀b∈word.support,a≠b →
        let fast:=decide (∃l∈word.support,fine l=true)
        let wave:=fun t:Bool=>if t then h^(blockExponent stage+2*par.β) else h^(blockExponent stage)
        let coeff:=fun l=>(word l:ℝ)*(wave fast/wave (fine l))
        let raw₁:=frozen_mean_jet R₁.normal (A.frozen.mark,A.frozen.action) z₁
        let raw₂:=frozen_mean_jet R₂.normal (B₂.frozen.mark,B₂.frozen.action) z₂
        let idx:Idx:=⟨i₁,true,A.live.room,A.live.center⟩
        let rows:=fun l=>rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rowBasis idx l)
        let angle₁:=radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂:=radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁:=fun θ:radialMomentBody arity₁=>
          let u:=nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1+radius*(u.2+1/2)) • A.live.directionAt (book:=cbk) raw₁ radius u.1
        let f₂:=fun θ:radialMomentBody arity₂=>
          let u:=nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1+radius*(u.2+1/2)) • L (B₂.live.directionAt (book:=cbk) raw₂ radius u.1)
        ∀shift:StrongDual ℝ Model,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(nativeRegisteredPencilMatrix j₀ (β idx) rows
              (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det|≤gain*h^par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal*(radialOtherSheetMass arity₂ k).toReal)*
              (fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀,hε,m₀,d₀,hm,hd,he,β₀,basis,menu⟩:=
    OriginalTerminalTemplates.registered_room_pair_cost (book:=cbk) (anchors:=bank)
      windows (fun _ _ _=>inferInstance) (fun _ _ _=>nativeSamplingUnitBall_compact _) rp spatial
  refine ⟨ε₀,hε,m₀,d₀,hm,hd,he,β₀,basis,?_⟩
  intro inverseBound gain nonneg gainNonnegative
  obtain ⟨fee,hfee,applyPrice⟩:=menu inverseBound gain nonneg gainNonnegative
  refine ⟨fee,hfee,?_⟩
  intro stage par h hp one thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂
    z₁ h₁ z₂ h₂ L hL arity₁ arity₂ shape₁ shape₂ Key inst word fine mass a ha b hb _different
    fast wave coeff raw₁ raw₂ idx rows angle₁ angle₂ f₁ f₂ shift
  let ρ₀:=h^(2*par.β)
  have magnitudes:=quartic_fastest_coefficients (e:=blockExponent stage) word fine hp one par.beta_pos.le mass
  have paid:=applyPrice stage par h hp one thin R₁ R₂ tr₁ tr₂ j k z₁ h₁ z₂ h₂ L hL
    shift (coeff a) (coeff b) ρ₀ (Real.rpow_pos_of_pos hp _) (magnitudes a ha).1 (magnitudes b hb).1
  let event:Set ((nativeRadialBodies (ordinaryBody i₁) (R₁.packet.sheet j) (R₁.packet.arity j))×
      (nativeRadialBodies (ordinaryBody i₂) (R₂.packet.sheet k) (R₂.packet.arity k))):={u |
    let u₁:=nativeRadialSourceSplit _ (A.take u.1).val
    let u₂:=nativeRadialSourceSplit _ (B₂.take u.2).val
    |(nativeRegisteredPencilMatrix j₀ (β₀ idx) rows
      (shift+((1+radius*(u₁.2+1/2))*coeff a) • A.live.directionAt (book:=cbk) raw₁ radius u₁.1+
        ((1+radius*(u₂.2+1/2))*coeff b) • L (B₂.live.directionAt (book:=cbk) raw₂ radius u₂.1))).det|≤
      gain*ρ₀^n*h^par.η}
  have proj:=material_radial_moment_pair_price R₁.packet.sheet R₂.packet.sheet
    R₁.packet.arity arity₁ R₂.packet.arity arity₂ shape₁ shape₂ j k event
  have power:gain*ρ₀^n*h^par.η=gain*h^par.detLoss:=by
    dsimp only [ρ₀,PhysicalFeedbackParameters.detLoss]
    rw [←Real.rpow_mul_natCast hp.le,mul_assoc,←Real.rpow_add hp]
    congr 2 <;> ring
  let key₁:=R₁.packet.key j ∘ angle₁
  let key₂:=R₂.packet.key k ∘ angle₂
  have same:{x:radialMomentBody arity₁×radialMomentBody arity₂ |
      |(nativeRegisteredPencilMatrix j₀ (β₀ idx) rows
        (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det|≤gain*h^par.detLoss}=
      Prod.map key₁ key₂ ⁻¹' event:=by
    ext x
    simp only [event,Set.mem_preimage,Set.mem_setOf_eq,Prod.map_apply,f₁,f₂,smul_smul,
      mul_comm (coeff a),mul_comm (coeff b),power,key₁,key₂,Function.comp_apply]
  rw [same]
  exact proj.trans (mul_le_mul_of_nonneg_left paid
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))


/-- The one-letter price on the actual full site law uses the ordinary
ratio in this room and the mass of every other sheet in that site. -/
theorem OriginalRadialRoomTrace.ordinary_moment_word_cost
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {h:ℝ} (hp:0<h) (one:h≤1) (rp:0<r)
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) (r*h^par.β) xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) bank R true) (j:Fin R.packet.count)
    (arity:Fin R.packet.count→ℕ) (shape:R.packet.arity=fun j=>arity j+1) (z:Model) (hz:z∈R.packet.window) :
    let key:=R.packet.key j ∘ radialMomentCommonRead R.packet.sheet R.packet.arity arity shape
    (radialMomentHaar arity).real (spectralFailure (R.packet.fieldRatio j z ∘ key) (h^par.η))≤
      ((radialOtherSheetMass arity j).toReal*(bank.ordinaryRatioBudget/r))*h^(par.η-par.β) := by
  intro key
  let bad:=spectralFailure (R.packet.fieldRatio j z) (h^par.η)
  have localCost:=trace.ordinary_sheet_price (anchors:=bank) (fun _ _=>inferInstance)
    (fun _ l=>nativeSamplingUnitBall_compact l) j z hz (h^par.η) (Real.rpow_nonneg hp.le _)
    (Real.rpow_le_one hp.le one par.eta_pos.le)
  have projected:=material_radial_moment_event_price R.packet.sheet R.packet.arity arity shape j bad
  have reading:spectralFailure (R.packet.fieldRatio j z ∘ key) (h^par.η)=key ⁻¹' bad:=by
    ext θ
    rfl
  rw [reading]
  refine projected.trans ((mul_le_mul_of_nonneg_left localCost ENNReal.toReal_nonneg).trans_eq ?_)
  rw [Real.rpow_sub hp]
  ring

/-- The sublevel inventory buys the feedback parameters at the same stage as the
physical word. Both spatial meshes then satisfy the rounded dependency bound,
with the two actual stratum-mass denominators. -/
theorem calibrated_quartic_cluster_entry {codim₁:ℕ} {JIdx F₁:Type*}
    [Fintype JIdx] [DecidableEq JIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual:Basis JIdx ℝ (StrongDual ℝ Model)) (normal:Basis JIdx ℝ F₁)
    (geo:MixedPriceGeometry atlas) (stage grade:ℕ) (rates:Fin 3→MixedInverseRates)
    (costs:NativeGridSeedCosts) (dᵥ:ℕ) (exponent:{v:ℝ//0<v}) (ε₀:ℝ) (thin:0<ε₀)
    (roomCap sheets slots:ℕ) (span ordinary mixed reserve:ℝ≥0) (positive:0<reserve) :
    let dim:=fun _:Unit=>dᵥ
    let power:=fun _:Unit=>exponent
    let start:=calibratedSpatialMomentGaussianSeedCosts costs atlas geo stage grade 1 1 dim power 1 1 1 1
    let par:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) j₀ dual normal atlas geo stage grade rates start
    (∀N nodes:ℕ,∀ mass intensity shape frequency:ℝ≥0,
      let actual:=calibratedSpatialMomentGaussianSeedCosts costs atlas geo stage grade N nodes dim power
        mass intensity shape frequency
      pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) j₀ dual normal atlas geo stage grade rates actual=par) ∧
    ∃ entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry →
      let e:=blockExponent stage
      let halo:=(span:ℝ)*h^(e/2-par.β)
      let w:=33*h^(e/2-e/640)/128
      let x:=fun t:Fin 2=>if t=0 then e else e+2*par.β
      let step:=fun t=>Real.sqrt (h^(x t))*h^par.β
      let cap:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/step t)+5)^n⌉₊
      let one:=(ordinary:ℝ)*h^(par.η-par.β)
      let two:=(mixed:ℝ)*h^((exponent:ℝ)*par.η-2*(dᵥ:ℝ)*par.β)
      h^(par.η/2)<ε₀ ∧ 0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧
        Real.exp 1*(one/(reserve:ℝ)+two/(reserve:ℝ)^2)*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ)<1 := by
  intro dim power start par
  have calibrated:=original_calibrated_spatial_moment_window (Key₁:=ℕ⊕ℕ) (codim₁:=codim₁)
    j₀ dual normal atlas geo stage grade rates costs 1 1 dim power 1 1 1 1
  have gap:=calibrated.2.2.2.2 ()
  obtain ⟨cluster,pos,unit,buy⟩:=exists_quartic_cluster_sampling_entry par exponent dᵥ roomCap sheets slots
    span (ordinary/reserve) (mixed/reserve^2) gap
  obtain ⟨tube,good,_,atTube⟩:=exists_registered_cluster_transfer_entry par 0 0 1 ε₀
    le_rfl le_rfl zero_lt_one thin
  refine ⟨?_,min cluster tube,lt_min pos good,(min_le_left _ _).trans unit,?_⟩
  · intro N nodes mass intensity shape frequency actual
    exact original_calibrated_spatial_moment_grid_parameters (Key₁:=ℕ⊕ℕ) (codim₁:=codim₁)
      j₀ dual normal atlas geo stage grade rates costs costs dim power (fun _=>rfl)
      N nodes 1 1 mass intensity shape frequency 1 1 1 1
  · intro h hp bounded e halo w x step cap one two
    obtain ⟨nonneg,width,stepPos,ok⟩:=buy h hp (bounded.trans (min_le_left _ _))
    refine ⟨(atTube h hp (bounded.trans (min_le_right _ _))).1,nonneg,width,stepPos,?_⟩
    convert ok using 2 <;> dsimp only [one,two] <;> push_cast <;> ring

#print axioms OriginalTerminalTemplates.Anchors.registered_moment_word_cost
#print axioms OriginalRadialRoomTrace.ordinary_moment_word_cost
#print axioms calibrated_quartic_cluster_entry

end OriginalMomentWordPrices

end FirstReachedDensity
end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
