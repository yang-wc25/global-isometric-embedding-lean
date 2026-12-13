import CriticalEmbedding.Coefficients.Shape.RadialDensityWindows
import CriticalEmbedding.Coefficients.Shape.CanonicalMoments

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

def OriginalRadialPrimaryInstallationAtJoint (keepWitnesses : Bool) (holdPivot registered:Bool) {tol:ℝ} (r:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPricesAt true holdPivot ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) true ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ (parAt:∀k,PhysicalFeedbackParameters n k) (degrees:ℕ→ℕ),
      let par:=parAt 0
      ∃ slots:ℕ→ℕ,∃ reserve velocity:ℕ→ℝ,
        (∀k,0<slots k ∧ 0<reserve k ∧ 0<velocity k ∧ ∀c≤∑i:«ι»,Fintype.card (bank.Label i true),
          ∀arity:Fin c→ℕ,(∀j,arity j≤bank.momentArityBound)→
            RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
            Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k)≤velocity k) ∧
      let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
      ∃coord:ℝ,∃angular:ℕ→ℝ,bank.RadialAngularInventory degrees observer coord angular ∧
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      ∀ costs:ℕ→NativeGridSeedCosts,
      let detPrice:=fun k=>commonMaterialDeterminantPrice (costs k).determinant
      radialChargeRequest registered (fun charges=>
      let entry:=fun k slow joint eps=>(charges.cap atlas geometry (parAt k) slow joint eps:ℝ)
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>0,taylorEntry≤min 1 upperBound ∧ taylorEntry≤originalChargedMeshCap atlas geometry 0 ∧
          taylorEntry≤originalChargedGridRowCap par (detPrice 0) ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        (((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β) → ∀h:ℝ,0<h→h≤taylorEntry→
          quote.RadialPrimaryBudget geometry par p N J (degrees 0) quote.initialSlowFee quote.initialJointFee
            (angular 0) coord tolerance h) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (min taylorEntry (quote.initialRadialDensityEntry geometry par))
        ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
        ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
        ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
          let initial:=weightInitialAllowance request mc
          let hp:=weightInitialAllowance_pos req mcPos
          let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
          let h₀ := installedQuarticAmplitude atlas chosen initial room positive
          ((0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
            ∀ budget:ℕ→ℝ,budget 0=initial 0 →
              installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
              ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
                amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
                128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧
            (∀h:ℝ,0<h→h≤h₀→registeredReturnAt registered
              (entry 0 quote.initialSlowFee quote.initialJointFee tolerance) h (OriginalChargedRowReturnAt par (detPrice 0) h)) ∧
            ((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β → ∀h:ℝ,0<h→h≤h₀→
              quote.RadialPrimaryBudget geometry par p N J (degrees 0) quote.initialSlowFee
                quote.initialJointFee (angular 0) coord tolerance h)) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
              quote.RadialDensityWindowsWithJointPrices (earlyCost:=early) (lateCost:=H) (keepWitnesses:=keepWitnesses) (positiveCost:=some (fun k slow joint eps h=>
                 let parₖ:=parAt k
                 let depthₖ:=nativeGridFeedbackDepth n k
                 let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
                   (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
                 registeredReturnAt registered (entry k slow joint eps) h (OriginalChargedRowReturnAt parₖ (detPrice k) h) ∧
                 ((9/8:ℝ)<((degrees k+1:ℕ):ℝ)*parₖ.β →
                   quote.RadialPrimaryBudget geometry parₖ (depthₖ-520) (observer k) orders (degrees k)
                     slow joint (angular k) coord eps h))) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      ∀ upperBound>0,accept upperBound)

/-- The proof of the outer template bound and the optional bill refer
to precisely the book used by the entire installation. -/
def OriginalRadialPrimaryInstallationWithShellReceipt (keepWitnesses : Bool) (registered:Bool) {tol:ℝ} (r:ℝ)
    (receipt : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r → Prop) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPricesAt true true ∧ receipt book ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) true ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ (parAt:∀k,PhysicalFeedbackParameters n k) (degrees:ℕ→ℕ),
      let par:=parAt 0
      ∃ slots:ℕ→ℕ,∃ reserve velocity:ℕ→ℝ,
        (∀k,0<slots k ∧ 0<reserve k ∧ 0<velocity k ∧ ∀c≤∑i:«ι»,Fintype.card (bank.Label i true),
          ∀arity:Fin c→ℕ,(∀j,arity j≤bank.momentArityBound)→
            RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
            Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k)≤velocity k) ∧
      let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
      ∃coord:ℝ,∃angular:ℕ→ℝ,bank.RadialAngularInventory degrees observer coord angular ∧
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      ∀ costs:ℕ→NativeGridSeedCosts,
      let detPrice:=fun k=>commonMaterialDeterminantPrice (costs k).determinant
      radialChargeRequest registered (fun charges=>
      let entry:=fun k slow joint eps=>(charges.cap atlas geometry (parAt k) slow joint eps:ℝ)
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>0,taylorEntry≤min 1 upperBound ∧ taylorEntry≤originalChargedMeshCap atlas geometry 0 ∧
          taylorEntry≤originalChargedGridRowCap par (detPrice 0) ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        (((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β) → ∀h:ℝ,0<h→h≤taylorEntry→
          quote.RadialPrimaryBudget geometry par p N J (degrees 0) quote.initialSlowFee quote.initialJointFee
            (angular 0) coord tolerance h) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (min taylorEntry (quote.initialRadialDensityEntry geometry par))
        ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
        ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
        ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
          let initial:=weightInitialAllowance request mc
          let hp:=weightInitialAllowance_pos req mcPos
          let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
          let h₀ := installedQuarticAmplitude atlas chosen initial room positive
          ((0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
            ∀ budget:ℕ→ℝ,budget 0=initial 0 →
              installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
              ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
                amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
                128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧
            (∀h:ℝ,0<h→h≤h₀→registeredReturnAt registered
              (entry 0 quote.initialSlowFee quote.initialJointFee tolerance) h (OriginalChargedRowReturnAt par (detPrice 0) h)) ∧
            ((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β → ∀h:ℝ,0<h→h≤h₀→
              quote.RadialPrimaryBudget geometry par p N J (degrees 0) quote.initialSlowFee
                quote.initialJointFee (angular 0) coord tolerance h)) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
              quote.RadialDensityWindowsWithRowPricesWitnessMode (keepWitnesses:=keepWitnesses) (positiveCost:=some (fun k slow joint eps h=>
                 let parₖ:=parAt k
                 let depthₖ:=nativeGridFeedbackDepth n k
                 let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
                   (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
                 registeredReturnAt registered (entry k slow joint eps) h (OriginalChargedRowReturnAt parₖ (detPrice k) h) ∧
                 ((9/8:ℝ)<((degrees k+1:ℕ):ℝ)*parₖ.β →
                   quote.RadialPrimaryBudget geometry parₖ (depthₖ-520) (observer k) orders (degrees k)
                     slow joint (angular k) coord eps h))) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      ∀ upperBound>0,accept upperBound)

def OriginalRadialPrimaryInstallationWithJointShell (keepWitnesses : Bool) (registered:Bool) {tol:ℝ} (r:ℝ)
    (receipt : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r → Prop) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPricesAt true true ∧ receipt book ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) true ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ (parAt:∀k,PhysicalFeedbackParameters n k) (degrees:ℕ→ℕ),
      let par:=parAt 0
      ∃ slots:ℕ→ℕ,∃ reserve velocity:ℕ→ℝ,
        (∀k,0<slots k ∧ 0<reserve k ∧ 0<velocity k ∧ ∀c≤∑i:«ι»,Fintype.card (bank.Label i true),
          ∀arity:Fin c→ℕ,(∀j,arity j≤bank.momentArityBound)→
            RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
            Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k)≤velocity k) ∧
      let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
      ∃coord:ℝ,∃angular:ℕ→ℝ,bank.RadialAngularInventory degrees observer coord angular ∧
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      ∀ costs:ℕ→NativeGridSeedCosts,
      let detPrice:=fun k=>commonMaterialDeterminantPrice (costs k).determinant
      radialChargeRequest registered (fun charges=>
      let entry:=fun k slow joint eps=>(charges.cap atlas geometry (parAt k) slow joint eps:ℝ)
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>0,taylorEntry≤min 1 upperBound ∧ taylorEntry≤originalChargedMeshCap atlas geometry 0 ∧
          taylorEntry≤originalChargedGridRowCap par (detPrice 0) ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        (((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β) → ∀h:ℝ,0<h→h≤taylorEntry→
          quote.RadialPrimaryBudget geometry par p N J (degrees 0) quote.initialSlowFee quote.initialJointFee
            (angular 0) coord tolerance h) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (min taylorEntry (quote.initialRadialDensityEntry geometry par))
        ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
        ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
        ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
          let initial:=weightInitialAllowance request mc
          let hp:=weightInitialAllowance_pos req mcPos
          let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
          let h₀ := installedQuarticAmplitude atlas chosen initial room positive
          ((0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
            ∀ budget:ℕ→ℝ,budget 0=initial 0 →
              installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
              ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
                amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
                128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧
            (∀h:ℝ,0<h→h≤h₀→registeredReturnAt registered
              (entry 0 quote.initialSlowFee quote.initialJointFee tolerance) h (OriginalChargedRowReturnAt par (detPrice 0) h)) ∧
            ((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β → ∀h:ℝ,0<h→h≤h₀→
              quote.RadialPrimaryBudget geometry par p N J (degrees 0) quote.initialSlowFee
                quote.initialJointFee (angular 0) coord tolerance h)) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
              quote.RadialDensityWindowsWithJointPrices (earlyCost:=early) (lateCost:=H) (keepWitnesses:=keepWitnesses) (positiveCost:=some (fun k slow joint eps h=>
                 let parₖ:=parAt k
                 let depthₖ:=nativeGridFeedbackDepth n k
                 let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
                   (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
                 registeredReturnAt registered (entry k slow joint eps) h (OriginalChargedRowReturnAt parₖ (detPrice k) h) ∧
                 ((9/8:ℝ)<((degrees k+1:ℕ):ℝ)*parₖ.β →
                   quote.RadialPrimaryBudget geometry parₖ (depthₖ-520) (observer k) orders (degrees k)
                     slow joint (angular k) coord eps h))) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      ∀ upperBound>0,accept upperBound)


def OriginalRadialPrimaryInstallationAt (holdPivot registered:Bool) {tol:ℝ} (r:ℝ) : Prop :=
  OriginalRadialPrimaryInstallationAtWitnessMode (keepWitnesses:=false)
    (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met) (chart:=chart) (laws:=laws) (bodies:=bodies)
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) (names:=names)
    holdPivot registered r

def OriginalRadialPrimaryInstallationAtWithWitnesses (holdPivot registered:Bool) {tol:ℝ} (r:ℝ) : Prop :=
  OriginalRadialPrimaryInstallationAtWitnessMode (keepWitnesses:=true)
    (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met) (chart:=chart) (laws:=laws) (bodies:=bodies)
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) (names:=names)
    holdPivot registered r

section
variable {rawSmooth core copies}

/-- Reuse all the choices in the installation, forgetting just the extra stage receipts. -/
theorem OriginalRadialPrimaryInstallationAtWithWitnesses.to_original
    {holdPivot registered:Bool} {tol r:ℝ}
    (installed:OriginalRadialPrimaryInstallationAtWithWitnesses holdPivot registered (tol:=tol)
      (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met) (chart:=chart) (laws:=laws) (bodies:=bodies)
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (atlas:=atlas) (names:=names) r) :
    OriginalRadialPrimaryInstallationAt holdPivot registered (tol:=tol)
      (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met) (chart:=chart) (laws:=laws) (bodies:=bodies)
      (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (atlas:=atlas) (names:=names) r := by
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=installed
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,?_⟩
  intro parAt degrees par
  obtain ⟨slots,reserves,velocities,layouts,coord,angular,inventory,charged⟩:=entries parAt degrees
  refine ⟨slots,reserves,velocities,layouts,?_⟩
  intro observer
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK hTol costs detPrice
  refine radialChargeRequest_map (charged K tolerance hK hTol costs) ?_
  intro charges accepted entryAt accept cap capPos
  obtain ⟨taylor,ht,observable,meshPaid,rowPaid,ratios,budget,spend⟩:=accepted cap capPos
  refine ⟨taylor,ht,observable,meshPaid,rowPaid,ratios,budget,?_⟩
  intro pdeEntry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=spend
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  refine ⟨numeric,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  exact ⟨η,hη,u,pl,μpos,μone,μmax,radialDensityWindowsOriginal windows⟩

end

#print axioms OriginalRadialPrimaryInstallationAtWithWitnesses.to_original

#print axioms OriginalRadialPrimaryInstallationAtWithWitnesses

#print axioms OriginalRadialPrimaryInstallationAt

def OriginalRadialPrimaryInstallationFor (registered:Bool) {tol:ℝ} (r:ℝ) : Prop :=
  OriginalRadialPrimaryInstallationAt false registered (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
    (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r

def OriginalRadialPrimaryInstallationWithRowPrices {tol:ℝ} (r:ℝ) : Prop :=
  OriginalRadialPrimaryInstallationFor false (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
    (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r

def OriginalRadialDensityInstallationWithRowPricesWitnessMode (keepWitnesses : Bool) {tol:ℝ} (r:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPrices true ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) true ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ (parAt:∀k,PhysicalFeedbackParameters n k) (degrees:ℕ→ℕ),
      let par:=parAt 0
      ∃ slots:ℕ→ℕ,∃ reserve velocity:ℕ→ℝ,
        (∀k,0<slots k ∧ 0<reserve k ∧ 0<velocity k ∧ ∀c≤∑i:«ι»,Fintype.card (bank.Label i true),
          ∀arity:Fin c→ℕ,(∀j,arity j≤bank.momentArityBound)→
            RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
            Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k)≤velocity k) ∧
      let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
      ∃coord:ℝ,∃angular:ℕ→ℝ,bank.RadialAngularInventory degrees observer coord angular ∧
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      let angularFee:=quote.radialStageMomentFee geometry par p N J (degrees 0)
        quote.initialSlowFee quote.initialJointFee (angular 0) coord
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>0,taylorEntry≤min 1 upperBound ∧ taylorEntry≤originalChargedMeshCap atlas geometry 0 ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        (((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β) → ∀h:ℝ,0<h→h≤taylorEntry→
          (r*h^par.β)^(degrees 0+1)*angularFee≤tolerance*h^(9/8:ℝ) ∧
          ∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
            Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (min taylorEntry (quote.initialRadialDensityEntry geometry par))
        ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
        ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
        ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
          let initial:=weightInitialAllowance request mc
          let hp:=weightInitialAllowance_pos req mcPos
          let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
          let h₀ := installedQuarticAmplitude atlas chosen initial room positive
          (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
            ∀ budget:ℕ→ℝ,budget 0=initial 0 →
              installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
              ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
                amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
                128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
              quote.RadialDensityWindowsWithRowPricesWitnessMode (keepWitnesses:=keepWitnesses) (positiveCost:=some (fun k slow joint eps h=>
                 let parₖ:=parAt k
                 let depthₖ:=nativeGridFeedbackDepth n k
                 let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
                   (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
                 (9/8:ℝ)<((degrees k+1:ℕ):ℝ)*parₖ.β →
                   (r*h^parₖ.β)^(degrees k+1)*quote.radialStageMomentFee geometry parₖ
                     (depthₖ-520) (observer k) orders (degrees k) slow joint (angular k) coord
                   ≤eps*h^(9/8:ℝ) ∧ ∀x:ℝ,(x=blockExponent k ∨ x=blockExponent k+2*parₖ.β) →
                     Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent k/2-blockExponent k/640)/128)) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      ∀ upperBound>0,accept upperBound

def OriginalRadialDensityInstallationWithRowPrices {tol:ℝ} (r:ℝ) : Prop :=
  OriginalRadialDensityInstallationWithRowPricesWitnessMode (keepWitnesses:=false)
    (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met) (chart:=chart) (laws:=laws) (bodies:=bodies)
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) (names:=names)
    r

def OriginalRadialDensityInstallationWithRowPricesAndWitnesses {tol:ℝ} (r:ℝ) : Prop :=
  OriginalRadialDensityInstallationWithRowPricesWitnessMode (keepWitnesses:=true)
    (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met) (chart:=chart) (laws:=laws) (bodies:=bodies)
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) (names:=names)
    r

def OriginalRadialDensityInstallation {tol:ℝ} (r:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.sampledBookPrices true ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
      quote.AngularStageLaw (anchors:=bank) true ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ (parAt:∀k,PhysicalFeedbackParameters n k) (degrees:ℕ→ℕ),
      let par:=parAt 0
      ∃ slots:ℕ→ℕ,∃ reserve velocity:ℕ→ℝ,
        (∀k,0<slots k ∧ 0<reserve k ∧ 0<velocity k ∧ ∀c≤∑i:«ι»,Fintype.card (bank.Label i true),
          ∀arity:Fin c→ℕ,(∀j,arity j≤bank.momentArityBound)→
            RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
            Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k)≤velocity k) ∧
      let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
      ∃coord:ℝ,∃angular:ℕ→ℝ,bank.RadialAngularInventory degrees observer coord angular ∧
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      let angularFee:=quote.radialStageMomentFee geometry par p N J (degrees 0)
        quote.initialSlowFee quote.initialJointFee (angular 0) coord
      let accept:=fun upperBound:ℝ =>
        ∃ taylorEntry>0,taylorEntry≤min 1 upperBound ∧ taylorEntry≤originalChargedMeshCap atlas geometry 0 ∧
          (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
            let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
            K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ)) ∧
        (((9/8:ℝ)<((degrees 0+1:ℕ):ℝ)*par.β) → ∀h:ℝ,0<h→h≤taylorEntry→
          (r*h^par.β)^(degrees 0+1)*angularFee≤tolerance*h^(9/8:ℝ) ∧
          ∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) →
            Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128) ∧
        let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J)
          (min taylorEntry (quote.initialRadialDensityEntry geometry par))
        ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
          (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
          (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
            quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
        ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
        ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
          let initial:=weightInitialAllowance request mc
          let hp:=weightInitialAllowance_pos req mcPos
          let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
          let h₀ := installedQuarticAmplitude atlas chosen initial room positive
          (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
            ∀ budget:ℕ→ℝ,budget 0=initial 0 →
              installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
              ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
                amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
                128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
            ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
            ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
            ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
              (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
              (1+32) Λ geometricEntry H maxμ ∧
            ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
            ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
            ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
              ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
              ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
              quote.RadialDensityWindows (positiveCost:=some (fun k slow joint eps h=>
                 let parₖ:=parAt k
                 let depthₖ:=nativeGridFeedbackDepth n k
                 let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
                   (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
                 (9/8:ℝ)<((degrees k+1:ℕ):ℝ)*parₖ.β →
                   (r*h^parₖ.β)^(degrees k+1)*quote.radialStageMomentFee geometry parₖ
                     (depthₖ-520) (observer k) orders (degrees k) slow joint (angular k) coord
                   ≤eps*h^(9/8:ℝ) ∧ ∀x:ℝ,(x=blockExponent k ∨ x=blockExponent k+2*parₖ.β) →
                     Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent k/2-blockExponent k/640)/128)) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      ∀ upperBound>0,accept upperBound

include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingAtMode.installed_radial_primary_budgets_with_caps_witness_mode (keepWitnesses : Bool) (registered:Bool) {holdPivot:Bool}
    {tol:ℝ} (sample:OriginalQuadraticFixedMomentSamplingAtMode
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) holdPivot r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψₑ ε Φₑ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : OriginalRadialPrimaryInstallationAtWitnessMode (keepWitnesses:=keepWitnesses) holdPivot registered (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalMaterialQuoteSamplingAtMode.fixed_flight_quartic_windows_with_row_prices (holdPivot:=holdPivot) (quadratic:=true) (keepRows:=true) (allowCap:=true) (radialEntry:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) (OriginalQuadraticFixedMomentSamplingAtMode.quote_sampling (holdPivot:=holdPivot) sample) tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,?_⟩
  intro parAt degrees par
  choose slots hslots reserves hres velocities hvel layouts using fun k:ℕ =>
    finite_radial_moment_layouts (∑i:«ι»,Fintype.card (bank.Label i true)) bank.momentArityBound (degrees k)
  refine ⟨slots,reserves,velocities,fun k=>⟨hslots k,hres k,hvel k,layouts k⟩,?_⟩
  intro observer
  obtain ⟨coord,angular,inventory⟩:=bank.radial_moment_jet_costs cash.1 degrees observer
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK hTol costs detPrice
  apply radialChargeRequest_of_all
  intro charges entryAt accept cap capPos
  let sourceCap:=charges.cap atlas geometry par quote.initialSlowFee quote.initialJointFee tolerance
  let shared:=min cap (sourceCap:ℝ)
  have sharedPos:0<shared:=lt_min capPos sourceCap.property
  let depth:=nativeGridFeedbackDepth n 0
  let p:=depth-520
  let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
  let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
  obtain ⟨angleCap,positive,_,spent⟩:=quote.radial_primary_moment_entry geometry par N J (degrees 0)
    quote.initialSlowFee quote.initialJointFee (angular 0) coord tolerance hTol
  obtain ⟨taylor,ht,below,ratios,spend⟩:=entries par K tolerance hK hTol
    (min shared (min (originalChargedGridRowCap par (detPrice 0)) (min angleCap (originalChargedMeshCap atlas geometry 0))))
    (lt_min sharedPos (lt_min (originalChargedGridRowCap_spec par (detPrice 0)).1
      (lt_min positive (originalChargedMeshCap_spec atlas geometry 0).1)))
  have bothCap:taylor≤shared:=below.trans ((min_le_right _ _).trans (min_le_left _ _))
  have referencePaid:taylor≤sourceCap:=bothCap.trans (min_le_right _ _)
  have observable:taylor≤min 1 cap:=le_min (below.trans (min_le_left _ _)) (bothCap.trans (min_le_left _ _))
  have combined:taylor≤min (originalChargedGridRowCap par (detPrice 0))
        (min angleCap (originalChargedMeshCap atlas geometry 0)):=
    below.trans ((min_le_right _ _).trans (min_le_right _ _))
  have rowPaid:taylor≤originalChargedGridRowCap par (detPrice 0):=combined.trans (min_le_left _ _)
  have both:taylor≤min angleCap (originalChargedMeshCap atlas geometry 0):=combined.trans (min_le_right _ _)
  have angularPaid:taylor≤angleCap:=both.trans (min_le_left _ _)
  have meshPaid:taylor≤originalChargedMeshCap atlas geometry 0:=both.trans (min_le_right _ _)
  refine ⟨taylor,ht,observable,meshPaid,rowPaid,ratios,fun gap h hp used=>spent gap h hp (used.trans angularPaid),?_⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=spend
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  have firstSmall:h₀≤taylor:=numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨⟨numeric,fun h pos inc=>registeredReturnAt_of_le registered
      (inc.trans (firstSmall.trans referencePaid))
      (originalChargedRowReturnAt_of_cap par (detPrice 0) pos (inc.trans (firstSmall.trans rowPaid))),
    fun gap h pos inc=>spent gap h pos (inc.trans (firstSmall.trans angularPaid))⟩,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  have purchased:=quote.fixed_radial_density_windows_with_row_prices_witness_mode (keepWitnesses:=keepWitnesses) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>(parAt k).β) (fun k=>(parAt k).beta_pos.le)
    μpos μone initial paid guard hg L α axis initialPrice fullOrder G upper lower stages column bill
    hist fees comparison velocity prices (numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))) windows
  refine quote.radial_windows_with_positive_caps_and_row_prices_witness_mode (keepWitnesses:=keepWitnesses) (anchors:=bank) (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
    (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held)
    (τ:=τ) (A:=A₁) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees _ ?_ purchased
  intro k slow joint eps heps
  let depthₖ:=nativeGridFeedbackDepth n k
  let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
    (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
  obtain ⟨entryₖ,hₖ,_,angularBound⟩:=quote.radial_primary_moment_entry geometry (parAt k)
    (observer k) orders (degrees k) slow joint (angular k) coord eps heps
  have rowPos:0<originalChargedGridRowCap (parAt k) (detPrice k):=
    (originalChargedGridRowCap_spec (parAt k) (detPrice k)).1
  let sourceGate:=charges.cap atlas geometry (parAt k) slow joint eps
  let common:=min (originalChargedGridRowCap (parAt k) (detPrice k)) (sourceGate:ℝ)
  refine ⟨min entryₖ common,lt_min hₖ (lt_min rowPos sourceGate.property),?_⟩
  intro h pos used
  have paid:h≤common:=used.trans (min_le_right _ _)
  exact ⟨registeredReturnAt_of_le registered (paid.trans (min_le_right _ _))
    (originalChargedRowReturnAt_of_cap (parAt k) (detPrice k) pos (paid.trans (min_le_left _ _))),
    fun gap=>angularBound gap h pos (used.trans (min_le_left _ _))⟩

include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingAtMode.installed_radial_primary_budgets_with_joint_prices (keepWitnesses : Bool) (registered:Bool) {holdPivot:Bool}
    {tol:ℝ} (sample:OriginalQuadraticFixedMomentSamplingAtMode
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) holdPivot r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψₑ ε Φₑ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : OriginalRadialPrimaryInstallationAtJoint (keepWitnesses:=keepWitnesses) holdPivot registered (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalMaterialQuoteSamplingAtMode.fixed_flight_quartic_windows_with_joint_prices (holdPivot:=holdPivot) (quadratic:=true) (allowCap:=true) (radialEntry:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) (OriginalQuadraticFixedMomentSamplingAtMode.quote_sampling (holdPivot:=holdPivot) sample) tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,?_⟩
  intro parAt degrees par
  choose slots hslots reserves hres velocities hvel layouts using fun k:ℕ =>
    finite_radial_moment_layouts (∑i:«ι»,Fintype.card (bank.Label i true)) bank.momentArityBound (degrees k)
  refine ⟨slots,reserves,velocities,fun k=>⟨hslots k,hres k,hvel k,layouts k⟩,?_⟩
  intro observer
  obtain ⟨coord,angular,inventory⟩:=bank.radial_moment_jet_costs cash.1 degrees observer
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK hTol costs detPrice
  apply radialChargeRequest_of_all
  intro charges entryAt accept cap capPos
  let sourceCap:=charges.cap atlas geometry par quote.initialSlowFee quote.initialJointFee tolerance
  let shared:=min cap (sourceCap:ℝ)
  have sharedPos:0<shared:=lt_min capPos sourceCap.property
  let depth:=nativeGridFeedbackDepth n 0
  let p:=depth-520
  let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
  let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
  obtain ⟨angleCap,positive,_,spent⟩:=quote.radial_primary_moment_entry geometry par N J (degrees 0)
    quote.initialSlowFee quote.initialJointFee (angular 0) coord tolerance hTol
  obtain ⟨taylor,ht,below,ratios,spend⟩:=entries par K tolerance hK hTol
    (min shared (min (originalChargedGridRowCap par (detPrice 0)) (min angleCap (originalChargedMeshCap atlas geometry 0))))
    (lt_min sharedPos (lt_min (originalChargedGridRowCap_spec par (detPrice 0)).1
      (lt_min positive (originalChargedMeshCap_spec atlas geometry 0).1)))
  have bothCap:taylor≤shared:=below.trans ((min_le_right _ _).trans (min_le_left _ _))
  have referencePaid:taylor≤sourceCap:=bothCap.trans (min_le_right _ _)
  have observable:taylor≤min 1 cap:=le_min (below.trans (min_le_left _ _)) (bothCap.trans (min_le_left _ _))
  have combined:taylor≤min (originalChargedGridRowCap par (detPrice 0))
        (min angleCap (originalChargedMeshCap atlas geometry 0)):=
    below.trans ((min_le_right _ _).trans (min_le_right _ _))
  have rowPaid:taylor≤originalChargedGridRowCap par (detPrice 0):=combined.trans (min_le_left _ _)
  have both:taylor≤min angleCap (originalChargedMeshCap atlas geometry 0):=combined.trans (min_le_right _ _)
  have angularPaid:taylor≤angleCap:=both.trans (min_le_left _ _)
  have meshPaid:taylor≤originalChargedMeshCap atlas geometry 0:=both.trans (min_le_right _ _)
  refine ⟨taylor,ht,observable,meshPaid,rowPaid,ratios,fun gap h hp used=>spent gap h hp (used.trans angularPaid),?_⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=spend
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  have firstSmall:h₀≤taylor:=numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨⟨numeric,fun h pos inc=>registeredReturnAt_of_le registered
      (inc.trans (firstSmall.trans referencePaid))
      (originalChargedRowReturnAt_of_cap par (detPrice 0) pos (inc.trans (firstSmall.trans rowPaid))),
    fun gap h pos inc=>spent gap h pos (inc.trans (firstSmall.trans angularPaid))⟩,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  have purchased:=quote.fixed_radial_density_windows_with_joint_prices (earlyCost:=early) (lateCost:=H) (keepWitnesses:=keepWitnesses) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>(parAt k).β) (fun k=>(parAt k).beta_pos.le)
    μpos μone initial paid guard hg L α axis initialPrice fullOrder G upper lower stages column bill
    hist fees comparison velocity prices (numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))) windows
  refine quote.radial_windows_with_positive_caps_and_joint_prices (earlyCost:=early) (lateCost:=H) (keepWitnesses:=keepWitnesses) (anchors:=bank) (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
    (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held)
    (τ:=τ) (A:=A₁) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees _ ?_ purchased
  intro k slow joint eps heps
  let depthₖ:=nativeGridFeedbackDepth n k
  let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
    (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
  obtain ⟨entryₖ,hₖ,_,angularBound⟩:=quote.radial_primary_moment_entry geometry (parAt k)
    (observer k) orders (degrees k) slow joint (angular k) coord eps heps
  have rowPos:0<originalChargedGridRowCap (parAt k) (detPrice k):=
    (originalChargedGridRowCap_spec (parAt k) (detPrice k)).1
  let sourceGate:=charges.cap atlas geometry (parAt k) slow joint eps
  let common:=min (originalChargedGridRowCap (parAt k) (detPrice k)) (sourceGate:ℝ)
  refine ⟨min entryₖ common,lt_min hₖ (lt_min rowPos sourceGate.property),?_⟩
  intro h pos used
  have paid:h≤common:=used.trans (min_le_right _ _)
  exact ⟨registeredReturnAt_of_le registered (paid.trans (min_le_right _ _))
    (originalChargedRowReturnAt_of_cap (parAt k) (detPrice k) pos (paid.trans (min_le_left _ _))),
    fun gap=>angularBound gap h pos (used.trans (min_le_left _ _))⟩

include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingWithShell.installed_radial_primary_budgets_with_caps_witness_mode (keepWitnesses : Bool) (registered:Bool)
    {tol:ℝ} (sample:OriginalQuadraticFixedMomentSamplingWithShell
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψₑ ε Φₑ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : OriginalRadialPrimaryInstallationWithShellReceipt (keepWitnesses:=keepWitnesses) registered (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r (fun book => book.originalOuterShell) := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,shell,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalMaterialQuoteSamplingWithShell.fixed_flight_quartic_windows_with_row_prices (keepRows:=true) (allowCap:=true) (radialEntry:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) (OriginalQuadraticFixedMomentSamplingWithShell.quote_sampling sample) tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,shell,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,?_⟩
  intro parAt degrees par
  choose slots hslots reserves hres velocities hvel layouts using fun k:ℕ =>
    finite_radial_moment_layouts (∑i:«ι»,Fintype.card (bank.Label i true)) bank.momentArityBound (degrees k)
  refine ⟨slots,reserves,velocities,fun k=>⟨hslots k,hres k,hvel k,layouts k⟩,?_⟩
  intro observer
  obtain ⟨coord,angular,inventory⟩:=bank.radial_moment_jet_costs cash.1 degrees observer
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK hTol costs detPrice
  apply radialChargeRequest_of_all
  intro charges entryAt accept cap capPos
  let sourceCap:=charges.cap atlas geometry par quote.initialSlowFee quote.initialJointFee tolerance
  let shared:=min cap (sourceCap:ℝ)
  have sharedPos:0<shared:=lt_min capPos sourceCap.property
  let depth:=nativeGridFeedbackDepth n 0
  let p:=depth-520
  let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
  let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
  obtain ⟨angleCap,positive,_,spent⟩:=quote.radial_primary_moment_entry geometry par N J (degrees 0)
    quote.initialSlowFee quote.initialJointFee (angular 0) coord tolerance hTol
  obtain ⟨taylor,ht,below,ratios,spend⟩:=entries par K tolerance hK hTol
    (min shared (min (originalChargedGridRowCap par (detPrice 0)) (min angleCap (originalChargedMeshCap atlas geometry 0))))
    (lt_min sharedPos (lt_min (originalChargedGridRowCap_spec par (detPrice 0)).1
      (lt_min positive (originalChargedMeshCap_spec atlas geometry 0).1)))
  have bothCap:taylor≤shared:=below.trans ((min_le_right _ _).trans (min_le_left _ _))
  have referencePaid:taylor≤sourceCap:=bothCap.trans (min_le_right _ _)
  have observable:taylor≤min 1 cap:=le_min (below.trans (min_le_left _ _)) (bothCap.trans (min_le_left _ _))
  have combined:taylor≤min (originalChargedGridRowCap par (detPrice 0))
        (min angleCap (originalChargedMeshCap atlas geometry 0)):=
    below.trans ((min_le_right _ _).trans (min_le_right _ _))
  have rowPaid:taylor≤originalChargedGridRowCap par (detPrice 0):=combined.trans (min_le_left _ _)
  have both:taylor≤min angleCap (originalChargedMeshCap atlas geometry 0):=combined.trans (min_le_right _ _)
  have angularPaid:taylor≤angleCap:=both.trans (min_le_left _ _)
  have meshPaid:taylor≤originalChargedMeshCap atlas geometry 0:=both.trans (min_le_right _ _)
  refine ⟨taylor,ht,observable,meshPaid,rowPaid,ratios,fun gap h hp used=>spent gap h hp (used.trans angularPaid),?_⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=spend
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  have firstSmall:h₀≤taylor:=numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨⟨numeric,fun h pos inc=>registeredReturnAt_of_le registered
      (inc.trans (firstSmall.trans referencePaid))
      (originalChargedRowReturnAt_of_cap par (detPrice 0) pos (inc.trans (firstSmall.trans rowPaid))),
    fun gap h pos inc=>spent gap h pos (inc.trans (firstSmall.trans angularPaid))⟩,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  have purchased:=quote.fixed_radial_density_windows_with_row_prices_witness_mode (keepWitnesses:=keepWitnesses) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>(parAt k).β) (fun k=>(parAt k).beta_pos.le)
    μpos μone initial paid guard hg L α axis initialPrice fullOrder G upper lower stages column bill
    hist fees comparison velocity prices (numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))) windows
  refine quote.radial_windows_with_positive_caps_and_row_prices_witness_mode (keepWitnesses:=keepWitnesses) (anchors:=bank) (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
    (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held)
    (τ:=τ) (A:=A₁) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees _ ?_ purchased
  intro k slow joint eps heps
  let depthₖ:=nativeGridFeedbackDepth n k
  let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
    (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
  obtain ⟨entryₖ,hₖ,_,angularBound⟩:=quote.radial_primary_moment_entry geometry (parAt k)
    (observer k) orders (degrees k) slow joint (angular k) coord eps heps
  have rowPos:0<originalChargedGridRowCap (parAt k) (detPrice k):=
    (originalChargedGridRowCap_spec (parAt k) (detPrice k)).1
  let sourceGate:=charges.cap atlas geometry (parAt k) slow joint eps
  let common:=min (originalChargedGridRowCap (parAt k) (detPrice k)) (sourceGate:ℝ)
  refine ⟨min entryₖ common,lt_min hₖ (lt_min rowPos sourceGate.property),?_⟩
  intro h pos used
  have paid:h≤common:=used.trans (min_le_right _ _)
  exact ⟨registeredReturnAt_of_le registered (paid.trans (min_le_right _ _))
    (originalChargedRowReturnAt_of_cap (parAt k) (detPrice k) pos (paid.trans (min_le_left _ _))),
    fun gap=>angularBound gap h pos (used.trans (min_le_left _ _))⟩


include hh rawSmooth in
theorem OriginalQuadraticFixedMomentSamplingWithShell.installed_radial_primary_budgets_with_joint_prices (keepWitnesses : Bool) (registered:Bool)
    {tol:ℝ} (sample:OriginalQuadraticFixedMomentSamplingWithShell
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψₑ ε Φₑ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : OriginalRadialPrimaryInstallationWithJointShell (keepWitnesses:=keepWitnesses) registered (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r (fun book => book.originalOuterShell) := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,shell,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalMaterialQuoteSamplingWithShell.fixed_flight_quartic_windows_with_joint_prices (allowCap:=true) (radialEntry:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) (OriginalQuadraticFixedMomentSamplingWithShell.quote_sampling sample) tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,shell,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,depthPaid,readerPaid,early,hEarly,?_⟩
  intro parAt degrees par
  choose slots hslots reserves hres velocities hvel layouts using fun k:ℕ =>
    finite_radial_moment_layouts (∑i:«ι»,Fintype.card (bank.Label i true)) bank.momentArityBound (degrees k)
  refine ⟨slots,reserves,velocities,fun k=>⟨hslots k,hres k,hvel k,layouts k⟩,?_⟩
  intro observer
  obtain ⟨coord,angular,inventory⟩:=bank.radial_moment_jet_costs cash.1 degrees observer
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK hTol costs detPrice
  apply radialChargeRequest_of_all
  intro charges entryAt accept cap capPos
  let sourceCap:=charges.cap atlas geometry par quote.initialSlowFee quote.initialJointFee tolerance
  let shared:=min cap (sourceCap:ℝ)
  have sharedPos:0<shared:=lt_min capPos sourceCap.property
  let depth:=nativeGridFeedbackDepth n 0
  let p:=depth-520
  let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
  let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
  obtain ⟨angleCap,positive,_,spent⟩:=quote.radial_primary_moment_entry geometry par N J (degrees 0)
    quote.initialSlowFee quote.initialJointFee (angular 0) coord tolerance hTol
  obtain ⟨taylor,ht,below,ratios,spend⟩:=entries par K tolerance hK hTol
    (min shared (min (originalChargedGridRowCap par (detPrice 0)) (min angleCap (originalChargedMeshCap atlas geometry 0))))
    (lt_min sharedPos (lt_min (originalChargedGridRowCap_spec par (detPrice 0)).1
      (lt_min positive (originalChargedMeshCap_spec atlas geometry 0).1)))
  have bothCap:taylor≤shared:=below.trans ((min_le_right _ _).trans (min_le_left _ _))
  have referencePaid:taylor≤sourceCap:=bothCap.trans (min_le_right _ _)
  have observable:taylor≤min 1 cap:=le_min (below.trans (min_le_left _ _)) (bothCap.trans (min_le_left _ _))
  have combined:taylor≤min (originalChargedGridRowCap par (detPrice 0))
        (min angleCap (originalChargedMeshCap atlas geometry 0)):=
    below.trans ((min_le_right _ _).trans (min_le_right _ _))
  have rowPaid:taylor≤originalChargedGridRowCap par (detPrice 0):=combined.trans (min_le_left _ _)
  have both:taylor≤min angleCap (originalChargedMeshCap atlas geometry 0):=combined.trans (min_le_right _ _)
  have angularPaid:taylor≤angleCap:=both.trans (min_le_left _ _)
  have meshPaid:taylor≤originalChargedMeshCap atlas geometry 0:=both.trans (min_le_right _ _)
  refine ⟨taylor,ht,observable,meshPaid,rowPaid,ratios,fun gap h hp used=>spent gap h hp (used.trans angularPaid),?_⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=spend
  refine ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request hp initial paid G h₀
  obtain ⟨numeric,minHeld,one,chooseHeld⟩:=respond request hp
  have firstSmall:h₀≤taylor:=numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨⟨numeric,fun h pos inc=>registeredReturnAt_of_le registered
      (inc.trans (firstSmall.trans referencePaid))
      (originalChargedRowReturnAt_of_cap par (detPrice 0) pos (inc.trans (firstSmall.trans rowPaid))),
    fun gap h pos inc=>spent gap h pos (inc.trans (firstSmall.trans angularPaid))⟩,minHeld,one,?_⟩
  intro held large
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩:=chooseHeld held large
  refine ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,
    hb,H,hH,maxμ,hmaxμ,firstBand,?_⟩
  intro ratio hr amplitude ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,pick⟩:=chooseRatio ratio hr amplitude ha
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,byAmp,fee,hfee,?_⟩
  intro A₁ hA₁
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩:=pick A₁ hA₁
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  have purchased:=quote.fixed_radial_density_windows_with_joint_prices (earlyCost:=early) (lateCost:=H) (keepWitnesses:=keepWitnesses) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>(parAt k).β) (fun k=>(parAt k).beta_pos.le)
    μpos μone initial paid guard hg L α axis initialPrice fullOrder G upper lower stages column bill
    hist fees comparison velocity prices (numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))) windows
  refine quote.radial_windows_with_positive_caps_and_joint_prices (earlyCost:=early) (lateCost:=H) (keepWitnesses:=keepWitnesses) (anchors:=bank) (hh:=hh) (seed:=seed)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
    (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held)
    (τ:=τ) (A:=A₁) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    geometry parAt (fun k h=>r*h^(parAt k).β) μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees _ ?_ purchased
  intro k slow joint eps heps
  let depthₖ:=nativeGridFeedbackDepth n k
  let orders:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k
    (chosen.block (k+1)).grade) depthₖ (0:Fin 2).castSucc+3
  obtain ⟨entryₖ,hₖ,_,angularBound⟩:=quote.radial_primary_moment_entry geometry (parAt k)
    (observer k) orders (degrees k) slow joint (angular k) coord eps heps
  have rowPos:0<originalChargedGridRowCap (parAt k) (detPrice k):=
    (originalChargedGridRowCap_spec (parAt k) (detPrice k)).1
  let sourceGate:=charges.cap atlas geometry (parAt k) slow joint eps
  let common:=min (originalChargedGridRowCap (parAt k) (detPrice k)) (sourceGate:ℝ)
  refine ⟨min entryₖ common,lt_min hₖ (lt_min rowPos sourceGate.property),?_⟩
  intro h pos used
  have paid:h≤common:=used.trans (min_le_right _ _)
  exact ⟨registeredReturnAt_of_le registered (paid.trans (min_le_right _ _))
    (originalChargedRowReturnAt_of_cap (parAt k) (detPrice k) pos (paid.trans (min_le_left _ _))),
    fun gap=>angularBound gap h pos (used.trans (min_le_left _ _))⟩

end FirstReachedDensity
end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
