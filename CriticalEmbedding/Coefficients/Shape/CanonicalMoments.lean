import CriticalEmbedding.Coefficients.Shape.FlightQuartics
import CriticalEmbedding.Coefficients.Shape.IntegralStagePrices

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

/-- The shared physical Gaussian table with the full observation grade,
the preselected Taylor cutoff and the uniform exponent for both bands. -/
def OriginalFixedFlightDensityInstallation {tol:ℝ} (samplingRadius:ℝ) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies samplingRadius,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤samplingRadius,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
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
      bank.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let depth:=nativeGridFeedbackDepth n 0
      let p:=depth-520
      let N:=quarticFeedbackBase (chosen.block 1).grade depth (0:Fin 2).castSucc
      let J:=quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade) depth (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      N+p+5≤J ∧ max 1 (J+513)+1≤quarticFeedbackOrder (chosen.block 1).grade depth ∧
      ∃ early>0,∀ parAt:∀stage,PhysicalFeedbackParameters n stage,
      let par:=parAt 0
      ∀ K tolerance:ℝ,0≤K→0<tolerance→
      ∃ taylorEntry>0,taylorEntry≤1 ∧
        (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
          let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
          K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ) ∧
          quote.initialPositivePrimaryFee geometry par p N*(Real.sqrt (h^x)/w)^(p+1)≤tolerance*h^(9/8:ℝ) ∧
          Real.sqrt (h^x)≤w) ∧
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) taylorEntry
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K samplingRadius quote.η (1+32) Λ geometricEntry H maxμ) ∧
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
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K samplingRadius quote.η
            (1+32) Λ geometricEntry H maxμ ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
            quote.DensityWindowsWithOrders (keepInitial:=true) (grades:=PaidMaterialGrades.fixedFlight n) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
              geometry parAt (fun k=>blockExponent k/640-(parAt k).β) μpos μone initial hp room positive
                L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees

include hh rawSmooth in
/-- Consume the installed windows at the two bands on their original widths, blocks and initial allowance. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_density_installation
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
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
    : OriginalFixedFlightDensityInstallation (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_quartic_windows (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact metricPos isHaar mass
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
  intro parAt par K eps hK heps
  let p:=nativeGridFeedbackDepth n 0-520
  let N:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc
  let calibrated:=quote.initialPositivePrimaryFee geometry par p N
  obtain ⟨taylor,hTaylor,taylorOne,ratios,first⟩:=entries par (max K calibrated) (min eps 1)
    (hK.trans (le_max_left _ _)) (lt_min heps zero_lt_one)
  refine ⟨taylor,hTaylor,taylorOne,?_,?_⟩
  · intro h hh used x band w
    have hw:0<w:=by dsimp only [w]; positivity
    have nonneg:0≤(Real.sqrt (h^x)/w)^(p+1):=pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hw.le) _
    have spent:=ratios h hh used x band
    have powerNN:=Real.rpow_nonneg hh.le (9/8:ℝ)
    have relaxed:=spent.trans (mul_le_mul_of_nonneg_right (min_le_left eps 1) powerNN)
    have one:1≤calibrated:=le_max_left _ _
    have size:(Real.sqrt (h^x)/w)^(p+1)≤1:=calc
      _≤max K calibrated*(Real.sqrt (h^x)/w)^(p+1):=le_mul_of_one_le_left nonneg (one.trans (le_max_right _ _))
      _≤min eps 1*h^(9/8:ℝ):=spent
      _≤1:=by
        have low:=mul_le_mul_of_nonneg_right (min_le_right eps 1) powerNN
        rw [one_mul] at low
        exact low.trans (Real.rpow_le_one hh.le (used.trans taylorOne) (by norm_num))
    have ratio:Real.sqrt (h^x)/w≤1:=by
      by_contra! larger
      exact (not_lt_of_ge size) (one_lt_pow₀ larger (Nat.succ_ne_zero p))
    exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) nonneg).trans relaxed,
      (mul_le_mul_of_nonneg_right (le_max_right _ _) nonneg).trans relaxed,(div_le_one hw).1 ratio⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=first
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
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.density_windows_with_orders (keepInitial:=true) (grades:=PaidMaterialGrades.fixedFlight n) (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt (fun k=>blockExponent k/640-(parAt k).β)
    (fun k=>(physical_fixed_flight_loss (parAt k)).1) (fun k=>(physical_fixed_flight_loss (parAt k)).2.1)
    μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees comparison velocity prices (numeric.2.2.2.1.trans (min_le_left _ _)) windows

include hh rawSmooth in
/-- The same physical Gaussian parameter and its signed pencil give both density bands on the complete metric history. -/
theorem PreferredMeasuredGaussianProgram.installed_fixed_flight_density
    (positive : ∀ v:Vg,v≠0→0<met v v)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h))
    (hflag : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h))
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (unitCutoff:∀ i y,|atlas.cutoff i y|≤1)
    (switch:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged:∀ i,range (χ i)⊆Icc 0 1)
    (layer:∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1})
    (firsts:WholePaymentFirsts «D» z m raw sf d ds C code ψₑ ε
      (solvedScalarFamily (CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (hn:100≤n) (hz:z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (prices:HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (program : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=basis₀) («D»:=«D»)
      (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ)
      (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names)
      j₀ chart charts imm) :
    ∃ B' : M×ℝ→Arr,
    ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
    ∃ p∈Metric.ball (0:Parameter) 1,
      OriginalRegularSignedGroupRotation basis₀ «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧
      OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
      OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
        (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
        (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
      MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
      OriginalSignedComplexCharts basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
      ∃ radius>0,∃ tolerance:ℝ,∃ hTol:0<tolerance,tolerance≤radius ∧
      OriginalAllStageQuotedGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
        (laws:=(fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))) (bodies:=(fun _ _ k => nativeSamplingUnitBall k)) (names:=names) (atlas:=atlas) (g:=g) (spray:=live) (q:=p) (fields:=fields) radius tolerance ∧
      OriginalFixedFlightDensityInstallation (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
        (chart:=chart) (laws:=(fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (bodies:=(fun _ _ k=>nativeSamplingUnitBall k)) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) radius := by
  obtain ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,_⟩:=
    PreferredMeasuredGaussianProgram.first_all_stage_quoted_gaussian_purchase
      (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (eb:=eb) (met:=met) positive href imm solve rad geom hd hflag hsite charts unitCutoff switch
      ranged layer (@firsts) hn hz prices program
  have outer := outer_support_of_two_layers (a₁:=d) (a₂:=χ) (a₃:=ds) layer
  refine ⟨B',live,p,hp,groups,rotation,units,reads,regular,complex,r,hr,tol,ht,fit,sampling,?_⟩
  exact OriginalAllStageQuotedGaussianSamplingAt.fixed_flight_density_installation (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer (@firsts) hn hz solve prices


/-- The original scalar feedback threshold pays the angular remainder on the
entire interval of actual amplitudes, including its prescribed upper endpoint. -/
private theorem angular_moment_entry {β radius cost tolerance:ℝ} (degree:ℕ)
    (radiusNN:0≤radius) (costNN:0≤cost) (pos:0<tolerance)
    (gap:(9/8:ℝ)<((degree+1:ℕ):ℝ)*β) :
    ∃ cap>0,cap≤1 ∧ ∀ h:ℝ,0<h→h≤cap→
      cost*(radius*h^β)^(degree+1)≤tolerance*h^(9/8:ℝ) := by
  let e:=((degree+1:ℕ):ℝ)*β
  let bill:=cost*radius^(degree+1)
  have eb:0<e-(9/8:ℝ):=sub_pos.mpr gap
  have nn:0≤bill:=mul_nonneg costNN (pow_nonneg radiusNN _)
  have bought:=fixedSourceThreshold_spec nn eb pos
  refine ⟨min 1 (fixedSourceThreshold bill (e-(9/8:ℝ)) tolerance),
    lt_min zero_lt_one bought.1,min_le_left _ _,?_⟩
  intro h hp used
  have paid:=bought.2.2 h 1 hp (used.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl bill nn le_rfl
  have coeff:h^(e-(9/8:ℝ))*bill≤tolerance:=by simpa only [one_mul,mul_one,pow_one] using paid
  have split:(h^β)^(degree+1)=h^(e-(9/8:ℝ))*h^(9/8:ℝ):=by
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
    congr 1
    dsimp only [e]
    ring
  calc
    cost*(radius*h^β)^(degree+1)=(h^(e-(9/8:ℝ))*bill)*h^(9/8:ℝ):=by
      rw [mul_pow,split]; dsimp only [bill]; ring
    _≤tolerance*h^(9/8:ℝ):=mul_le_mul_of_nonneg_right coeff (Real.rpow_nonneg hp.le _)

/-- The angular and material derivatives of the same Gaussian book share a price for all
spatial orders at or below the prescribed observer order. -/
theorem OriginalTerminalTemplates.Anchors.fixed_moment_jet_costs (cash:anchors.PrepaidGaussianBounds 3)
    (degree observer:ℕ→ℕ) :
    ∃ coord:ℝ,1≤coord ∧
      (∀k≤∑i:«ι»,Fintype.card (anchors.Label i true),∀arity:Fin k→ℕ,(∀j,arity j≤anchors.momentArityBound) →
        ‖(nativeMomentEuclidean arity).toContinuousLinearMap‖≤coord ∧ ‖(nativeMomentEuclidean arity).symm.toContinuousLinearMap‖≤coord) ∧
    ∃ cost:ℕ→ℝ,∀k,0<cost k ∧ ∀m≤observer k,book.GaussianJets δ₁ 3 (degree k+1+m) (cost k) := by
  classical
  obtain ⟨bound,one,coordinates⟩:=finite_native_moment_coordinate_price
    (∑i:«ι»,Fintype.card (anchors.Label i true)) anchors.momentArityBound
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,jets⟩:=cash
  choose cost positive paid using fun k=>jets (degree k+1+observer k)
  refine ⟨bound,one,coordinates,cost,?_⟩
  intro k
  refine ⟨positive k,?_⟩
  intro m hm i side address stem move row jet close frame hf angle ha θ inside j hj
  exact paid k i side address stem move row jet close frame hf angle ha θ inside j (hj.trans (Nat.add_le_add_left hm _))

theorem OriginalRadialRoomTrace.arity_le
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R) (j:Fin R.packet.count) :
    R.packet.arity j≤anchors.momentArityBound+1 := by
  obtain ⟨y,N,P,hx,stamp,ker,frame,menu,_,labels,_,_,_,_,layout,_⟩:=trace
  obtain ⟨k,rfl⟩:=labels.surjective j
  rw [(layout k).1]
  exact Nat.succ_le_succ (menu.arity_le anchors hx stamp ker frame k)

def OriginalTerminalTemplates.Anchors.RadialAngularInventory
    (degree observer:ℕ→ℕ) (coord:ℝ) (cost:ℕ→ℝ) : Prop :=
    1≤coord ∧
      (∀c≤∑o:«ι»,Fintype.card (anchors.Label o true),∀v:Fin c→ℕ,
        (∀j,v j≤anchors.momentArityBound+1)→‖(nativeMomentEuclidean v).toContinuousLinearMap‖≤coord ∧
        ‖(nativeMomentEuclidean v).symm.toContinuousLinearMap‖≤coord) ∧
      (∀k,1≤cost k) ∧ ∀k (i:«ι») (site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M) (xm:M) (a:ℝ)
        (R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
          (nativeRadialBodies (bodies i)) a xm),
        OriginalRadialRoomTrace (δ₁:=δ₁) anchors R →
        (∀l s,nativeSamplingUnitBall s⊆bodies i l s) →
        ∀m≤observer k,R.packet.FrozenAngularJets (degree k+1+m) (cost k)

/-- The angular derivatives of the radial field are priced before choosing a room.
The coordinate comparison includes the additional radial variable in every sheet. -/
theorem OriginalTerminalTemplates.Anchors.radial_moment_jet_costs
    (cash:anchors.PrepaidGaussianBounds 3) (degree observer:ℕ→ℕ) :
    ∃coord:ℝ,∃cost:ℕ→ℝ,anchors.RadialAngularInventory degree observer coord cost := by
  classical
  obtain ⟨coord,one,coordinates⟩:=finite_native_moment_coordinate_price
    (∑o:«ι»,Fintype.card (anchors.Label o true)) (anchors.momentArityBound+1)
  obtain ⟨_,_,_,base,baseline⟩:=anchors.fixed_moment_jet_costs cash degree observer
  let orders:=fun k=>degree k+1+observer k
  let cost:=fun k=>max 1 (radialMaterialJointFee n (orders k) r (base k) (base k))
  refine ⟨coord,cost,one,coordinates,fun k=>le_max_left _ _,?_⟩
  intro k i site xm a R trace body m hm
  obtain ⟨y,N,P,hx,stamp,ker,frame,menu,_,labels,_,_,_,_,layout,original,_⟩:=trace
  have count:P.count≤∑o:«ι»,Fintype.card (anchors.Label o true):=menu.count_uniform anchors hx stamp ker frame
  have co:=coordinates P.count count P.arity (fun j=>
    (menu.arity_le anchors hx stamp ker frame j).trans (Nat.le_succ _))
  have charged:=original (degree k) (observer k) (base k) coord (baseline k).1.le
    ((baseline k).2 (observer k) le_rfl) one co.1 co.2 (fun j=>body (P.sheet j) (P.arity j))
  intro label center atCenter
  obtain ⟨U,oU,sm,atAngle⟩:=charged label center atCenter
  refine ⟨U,oU,sm,?_⟩
  intro θ s hs
  obtain ⟨inside,fees⟩:=atAngle θ s hs
  exact ⟨inside,fun j hj=>(fees j (hj.trans (Nat.add_le_add_left hm _))).trans (le_max_right _ _)⟩

theorem exists_fixed_moment_pair_entry {L₀:Type*} [Fintype L₀] (base:BufferedScalarAtlas L₀ n M)
    (geometry:MixedPriceGeometry base) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N degree count:ℕ) (radius rate value mass cost coord:ℝ) (positive:0<rate) (rr:0≤radius)
    (fees:ℕ→ℝ×ℝ) (tolerance:ℝ) (ht:0<tolerance) (gap:(9/8:ℝ)<((degree+1:ℕ):ℝ)*par.β) :
    ∃ cap>0,cap≤1 ∧ ∀h:ℝ,0<h→h≤cap→
      (radius*h^par.β)^(degree+1)*physicalMomentPairFee base geometry p N degree count par rate value mass cost coord positive fees
        ≤tolerance*h^(9/8:ℝ) ∧
      ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128 := by
  let price:=physicalMomentPairFee base geometry p N degree count par rate value mass cost coord positive fees
  have nn:0≤price:=zero_le_one.trans (le_max_left _ _)
  obtain ⟨a,ap,ao,angular⟩:=angular_moment_entry degree rr nn ht gap
  obtain ⟨b,bp,_,width⟩:=exists_fixed_positive_primary_entry n stage par 1 1 le_rfl zero_lt_one
  refine ⟨min a b,lt_min ap bp,(min_le_left _ _).trans ao,?_⟩
  intro h hp small
  exact ⟨(mul_comm _ _).le.trans (angular h hp (small.trans (min_le_left _ _))),
    fun x band=>(width h hp (small.trans (min_le_right _ _)) x band).2⟩

section CanonicalRadialMomentPrices

local notation:max "originalMomentMarks" i:arg =>
  nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)

variable {canonicalBook:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g)
    (spray:=spray) (q:=q) (fields:=fields) j₀ basis₀ chart met eb
    (fun _ _ k=>(volume:Measure (NativeMarkSource 96 k))) (fun _ _ k=>nativeSamplingUnitBall k) r}
  {bank:canonicalBook.Anchors δ₁ δpos δsmall}

theorem OriginalTerminalTemplates.Anchors.RadialAngularInventory.observer_estimate
    {degree observer:ℕ→ℕ} {coord:ℝ} {angleCost:ℕ→ℝ}
    (inventory:bank.RadialAngularInventory degree observer coord angleCost)
    {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {own:M→«ι»} {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {h:ℝ} (hp:0<h)
    {R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) (Hh:=originalMomentMarks (own xm))
      site (own xm) j₀ met (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*h^par.β) xm}
    (E₀:ReachedGaussianPartition R) (order p J slots:ℕ) (fit:p≤J) (scalar:ℝ)
    (rate value mass:ℝ) (positive:0<rate) (εobs:ℝ) (fees:ℕ→ℝ×ℝ)
    (counted:∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (bank.Label o true))
    (trace:∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm))
    (values:∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
      (R xm).packet.PolynomialGaussianBounds (r*h^par.β) rate value ∧
      (compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤mass ∧
      ∀a,((R xm).packet.density a:ℝ)≤mass)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1) (one:(w:ℝ)≤1)
    (sources:∀k≤J,∀i:↥E₀.labels,∀a,WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^k • (E₀.sharedTargets R order scalar k).densityRead R E₀ order k scalar i a z) (fees k).2)
    (x:ℝ) (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (admitted:∀i a,E₀.admitsBand R order par x h i a)
    (floor:∀i:↥E₀.labels,∀a,∀z:(E₀.equation R i).domain,
      let G:=E₀.gaussian R order i
      (1/2:ℝ)≤∑k:Fin (p+1),(Real.sqrt (h^x))^k.val*(E₀.sharedTargets R order scalar k.val).intensities R E₀ k.val scalar i z
        ((G.labels z a).1) ((G.labels z a).2))
    (within:Real.sqrt (h^x)≤(w:ℝ)) (step:{s:ℝ//0<s}) (fine:(step:ℝ)≤Real.sqrt (h^x))
    (arity:∀i:↥E₀.labels,Fin (R i.val).packet.count→ℕ)
    (layout:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
    (packets:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→
      RadialFixedMomentPacket (arity i) (degree stage) slots)
    (reserve:(r*h^par.β)^(degree stage+1)*physicalMomentPairFee site.atlas
      ⟨site.window,site.closed,site.inside⟩ p (observer stage) (degree stage)
      (∑o:«ι»,Fintype.card (bank.Label o true)) par rate value mass (angleCost stage) coord positive fees
      ≤εobs*h^(9/8:ℝ)) :
    let wd:=Real.sqrt (h^x)
    let δobs:{t:ℝ//0<t}:=⟨h^x,Real.rpow_pos_of_pos hp _⟩
    let prim:=fun i:↥E₀.labels=>E₀.chargedGridPrimary R order p scalar par band i wd step
    let atoms:=fun i l=>E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    ∀o:«ι»,let ob:=site.chart o
      let sample:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let grid:=fun z=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p scalar par band i wd step ob z
      WeightedJetBound (observer stage) δobs (CenteredGaussianMenu.sourceInterior site o)
        (sample-grid) (εobs*h^(9/8:ℝ)) := by
  classical
  let count:=∑o:«ι»,Fintype.card (bank.Label o true)
  have coords (i:↥E₀.labels) :=
    inventory.2.1 _ (counted i.val) (fun j=>arity i j+1)
      (fun j=>(congrFun (layout i).symm j).le.trans (OriginalRadialRoomTrace.arity_le (anchors:=bank) (trace i.val) j))
  have charged (i:↥E₀.labels) (k:ℕ) (hk:k≤observer stage) :=
    inventory.2.2.2 stage (own i.val) site i.val (r*h^par.β) (R i.val) (trace i.val)
      (fun _ _=>Subset.rfl) k hk
  have rad:0≤r*h^par.β:=mul_nonneg (δpos.le.trans δsmall) (Real.rpow_nonneg hp.le _)
  have output:=E₀.radial_site_moment_observer_error R order p (observer stage) J (degree stage) slots count fit scalar par band hp
    rate value mass (angleCost stage) coord positive rad (fun i=>counted i.val)
    (fun i=>(values i.val).1) (fun i=>(values i.val).2.1)
    (fun i=>(values i.val).2.2.1) (fun i a=>(values i.val).2.2.2 a)
    arity layout charged inventory.1 (fun i=>(coords i).1) (fun i=>(coords i).2)
    w bumps siteSmall step within one fine admitted fees (fun i a k hk=>sources k (hk.trans fit) i a)
    (fun i a z=>by rw [E₀.actualStrength_eq R order p scalar i a _ z]; exact floor i a z) packets
  dsimp only
  intro o
  have bound:=output o
  refine ⟨bound.1,?_⟩
  intro k hk z hz
  apply (bound.2 k hk z hz).trans
  apply le_trans _ reserve
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg rad _)
  change physicalMomentObserverFee site.atlas ⟨site.window,site.closed,site.inside⟩ p
    (observer stage) (degree stage) count rate value (2*par.β/x) mass (angleCost stage) coord
    positive (physical_band_radius par band).1 fees≤_
  unfold physicalMomentPairFee
  rcases band with eq|eq <;> subst x
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The full physical and placed-strain errors for the actual registered nodal diagonal. -/
theorem OriginalTerminalTemplates.Anchors.RadialAngularInventory.primary_return_on_registered_atoms
    {degree observer:ℕ→ℕ} {coord:ℝ} {angleCost:ℕ→ℝ}
    (inventory:bank.RadialAngularInventory degree observer coord angleCost)
    {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {own:M→«ι»} {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {h:ℝ} (hp:0<h)
    {R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) (Hh:=originalMomentMarks (own xm))
      site (own xm) j₀ met (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*h^par.β) xm}
    (E₀:ReachedGaussianPartition R) (order p J slots:ℕ) (shape:observer stage+p+5≤J) (scalar:ℝ)
    (rate value mass:ℝ) (positive:0<rate) (εobs:ℝ) (fees:ℕ→ℝ×ℝ)
    (counted:∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (bank.Label o true))
    (trace:∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm))
    (values:∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
      (R xm).packet.PolynomialGaussianBounds (r*h^par.β) rate value ∧
      (compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤mass ∧
      ∀a,((R xm).packet.density a:ℝ)≤mass)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1) (one:(w:ℝ)≤1)
    (sources:∀k≤J,∀i:↥E₀.labels,∀a,WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^k • (E₀.sharedTargets R order scalar k).densityRead R E₀ order k scalar i a z) (fees k).2)
    (x:ℝ) (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (admitted:∀i a,E₀.admitsBand R order par x h i a)
    (floor:∀i:↥E₀.labels,∀a,∀z:(E₀.equation R i).domain,
      let G:=E₀.gaussian R order i
      (1/2:ℝ)≤∑k:Fin (p+1),(Real.sqrt (h^x))^k.val*(E₀.sharedTargets R order scalar k.val).intensities R E₀ k.val scalar i z
        ((G.labels z a).1) ((G.labels z a).2))
    (within:Real.sqrt (h^x)≤(w:ℝ)) (step:{s:ℝ//0<s}) (mesh:(step:ℝ)=Real.sqrt (h^x)*h^par.β)
    (arity:∀i:↥E₀.labels,Fin (R i.val).packet.count→ℕ)
    (layout:∀i,(R i.val).packet.arity=fun j=>arity i j+1)
    (packets:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→
      RadialFixedMomentPacket (arity i) (degree stage) slots)
    (reserve:(r*h^par.β)^(degree stage+1)*physicalMomentPairFee site.atlas
      ⟨site.window,site.closed,site.inside⟩ p (observer stage) (degree stage)
      (∑o:«ι»,Fintype.card (bank.Label o true)) par rate value mass (angleCost stage) coord positive fees
      ≤εobs*h^(9/8:ℝ))
    (joint:ℝ) (gaussian:∀i:↥E₀.labels,∀Z⊆(R i.val).packet.window,
      (R i.val).packet.JointCoefficientPrice J w Z joint)
    (massOne:1≤mass) (hOne:h≤1)
    (scale:(w:ℝ)=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128)
    (charts:∀i,(site.atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:∀i,originalCutoffBody site.atlas chart i⊆interior (site.window i))
    (spatial:let count:=∑i:«ι»,Fintype.card (bank.Label i true)
      let geom:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
      let cont:=physicalPositivePrimaryPairFee site.atlas geom p (observer stage) count par mass joint rate value
        positive (fun k=>(fees k).2)
      let grid:=physicalFrozenGridPairFee site.atlas geom p (observer stage) (fixedPrimaryMeshOrder par p) count par
        mass joint rate value positive (fun k=>(fees k).2)
      (cont+2*grid)*(Real.sqrt (h^x)/(w:ℝ))^(p+1)≤εobs*h^(9/8:ℝ)) :
    let d:=Real.sqrt (h^x)
    let prim:=fun i:↥E₀.labels=>E₀.chargedGridPrimary R order p scalar par band i d step
    let atoms:=fun i l=>E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets i l)
    ∀o:«ι»,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
      ∀z∈site.obs o,∀k≤observer stage,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h^x)
          ((2*εobs*h^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h^x)
          ((εobs*h^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  classical
  intro d prim atoms
  let count:=∑i:«ι»,Fintype.card (bank.Label i true)
  let geometry:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
  let orderMesh:=fixedPrimaryMeshOrder par p
  let cont:=physicalPositivePrimaryPairFee site.atlas geometry p (observer stage) count par mass joint rate
    value positive (fun j=>(fees j).2)
  let grid:=physicalFrozenGridPairFee site.atlas geometry p (observer stage) orderMesh count par
    mass joint rate value positive (fun j=>(fees j).2)
  let material:=(d/(w:ℝ))^(p+1)
  let lattice:=((step:ℝ)/d)^orderMesh
  have gridPos:0≤grid:=zero_le_one.trans (le_max_left _ _)
  have contPos:0≤cont:=zero_le_one.trans (le_max_left _ _)
  have first:(cont+2*grid)*(d/((1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128))^(p+1)
      ≤εobs*h^(9/8:ℝ):=by rw [←scale]; exact spatial
  have costs:=fixed_primary_spatial_budget par p cont grid εobs gridPos hp hOne band first
  dsimp only at costs
  rw [←scale,←mesh] at costs
  have fine:(step:ℝ)≤d:=costs.2.1
  have both:material*cont+(material+lattice)*grid≤εobs*h^(9/8:ℝ):=costs.2.2.2
  have matPos:0≤material:=pow_nonneg (div_nonneg (Real.sqrt_nonneg _) w.property.le) _
  have meshPos:0≤lattice:=pow_nonneg (div_nonneg step.property.le (Real.sqrt_nonneg _)) _
  have left:(material+lattice)*grid+εobs*h^(9/8:ℝ)≤2*εobs*h^(9/8:ℝ):=by
    nlinarith only [both,mul_nonneg matPos contPos]
  have right:cont*material≤εobs*h^(9/8:ℝ):=by
    nlinarith only [both,mul_nonneg (add_nonneg matPos meshPos) gridPos]
  have fit:p≤J:=by omega
  have angle:=inventory.observer_estimate (bank:=bank) par hp E₀ order p J slots fit scalar rate value mass
    positive εobs fees counted trace values w bumps siteSmall one sources x band admitted floor within
    step fine arity layout packets reserve
  have components:=E₀.charged_grid_component_jets_of_site_atoms R order p (observer stage) J orderMesh
    shape scalar count (fun i=>counted i.val) (fun i=>(values i.val).1) par band hp rate value positive
    (fun i=>(values i.val).2.1) w one bumps siteSmall mass joint massOne (fun j=>(fees j).2) step
    (2*εobs) εobs (εobs*h^(9/8:ℝ)) left right (fun i=>(values i.val).2.2.1)
    (fun i a=>(values i.val).2.2.2 a) gaussian (fun i j hj=>sources j (hj.trans fit) i)
    admitted within fine floor atoms
  have obs (o:«ι»):site.obs o⊆CenteredGaussianMenu.sourceInterior site o :=
    observed_inside_physical_source site chart charts cover o
  have jets:=components (fun o z hz k hk=>(angle o).2 k hk z (obs o hz))
  intro o ob physical sampled leading z hz k hk u v
  exact jets o z hz (obs o hz) k hk u v

end CanonicalRadialMomentPrices

section
variable {anchors}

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
    ∃cap>0,cap≤1 ∧ ((9/8:ℝ)<((degree+1:ℕ):ℝ)*par.β → ∀h:ℝ,0<h→h≤cap→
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
    ∃cap>0,cap≤1 ∧ ((9/8:ℝ)<((degree+1:ℕ):ℝ)*par.β → ∀h:ℝ,0<h→h≤cap→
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


/-- The initial angular cap is fixed by the quoted density table and Gaussian derivative
prices before choosing the held strength, correction request or installed map. -/
noncomputable def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialMomentCap
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0)
    (degree observer:ℕ→ℕ) (cash:anchors.PrepaidGaussianBounds 3)
    (tolerance:ℝ) (ht:0<tolerance) (gap:(9/8:ℝ)<((degree 0+1:ℕ):ℝ)*par.β) : ℝ :=
  let buy:=anchors.fixed_moment_jet_costs cash degree observer
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let hp:0<quote.«λ»:=quote.numbers.2.2.2.2.2.2.2.2.1
  min (originalChargedMeshCap atlas geometry 0)
    (exists_fixed_moment_pair_entry atlas geometry par (nativeGridFeedbackDepth n 0-520) (observer 0) (degree 0) count
    r quote.«λ» quote.gaussianValue anchors.productMassFee (buy.choose_spec.2.2.choose 0) buy.choose hp
    (δpos.le.trans δsmall) (quote.solvedSourceFees geometry) tolerance ht gap).choose

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialMomentCap_pos
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0)
    (degree observer:ℕ→ℕ) (cash:anchors.PrepaidGaussianBounds 3)
    (tolerance:ℝ) (ht:0<tolerance) (gap:(9/8:ℝ)<((degree 0+1:ℕ):ℝ)*par.β) :
    0<quote.initialMomentCap geometry par degree observer cash tolerance ht gap := by
  let pay:=anchors.fixed_moment_jet_costs cash degree observer
  let hp:0<quote.«λ»:=quote.numbers.2.2.2.2.2.2.2.2.1
  refine lt_min (originalChargedMeshCap_spec atlas geometry 0).1 ?_
  exact (exists_fixed_moment_pair_entry atlas geometry par (nativeGridFeedbackDepth n 0-520) (observer 0)
    (degree 0) (∑i:«ι»,Fintype.card (anchors.Label i true)) r quote.«λ» quote.gaussianValue anchors.productMassFee
    (pay.choose_spec.2.2.choose 0) pay.choose hp (δpos.le.trans δsmall) (quote.solvedSourceFees geometry)
    tolerance ht gap).choose_spec.1

/-- The very same first amplitude delivered by the initial angular purchase also
fits the atlas comparison collar and the inner half of the bought phase ball. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialMomentCap_mesh
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:anchors.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0)
    (degree observer:ℕ→ℕ) (cash:anchors.PrepaidGaussianBounds 3)
    (tolerance:ℝ) (ht:0<tolerance) (gap:(9/8:ℝ)<((degree 0+1:ℕ):ℝ)*par.β) :
    let cmp:=original_charged_chart_displacement atlas geometry
    let δ:=cmp.choose
    let A:=cmp.choose_spec.2.choose
    ∀h:ℝ,0<h→h≤quote.initialMomentCap geometry par degree observer cash tolerance ht gap→
      let b:=Real.sqrt (h^blockExponent 0)
      let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
      (2*(n+1:ℝ))*b≤δ ∧ A*((2*(n+1:ℝ))*b)≤4*w := by
  intro cmp δ A h hp admitted
  exact (originalChargedMeshCap_spec atlas geometry 0).2.2.2 h hp (admitted.trans (min_le_left _ _))

end

/-- On the original correction history the initial angular cap pays the two physical
components at stage zero. Every successor uses its own upper bound before choosing
the material centers. Corrected angular packets may then vary independently by site. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_moment_primary_stages
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (cash:anchors.PrepaidGaussianBounds 3)
    (laws_eq:laws=fun _ _ k=>(volume:Measure (NativeMarkSource 96 k)))
    (bodies_eq:bodies=fun _ _ k=>nativeSamplingUnitBall k)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (chartId:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀k,PhysicalFeedbackParameters n k) (degree slots:ℕ→ℕ)
    (gap:∀k,(9/8:ℝ)<((degree k+1:ℕ):ℝ)*(parAt k).β) (tolerance:ℕ→ℝ) (tolPos:∀k,0<tolerance k) :
  let observer:=fun k=>quarticFeedbackBase (blocks.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
  let pAt:=fun k=>nativeGridFeedbackDepth n k-520
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let entry:=quote.initialMomentCap geometry (parAt 0) degree observer cash (tolerance 0) (tolPos 0) (gap 0)
  ∀request:ℕ→ℝ,∀guard:ℝ,∀ hg:0<guard,installedQuarticAmplitude atlas blocks request guard hg≤entry →
    quote.SpatialPrimaryStages (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth)
      (blocks:=blocks) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (fun k v=>r*v^(parAt k).β) smoothFout geometry request guard hg slopePos slopeOne parAt tolerance →
    let grades:=PaidMaterialGrades.fixedFlight n
    let lossAt:=fun k=>blockExponent k/640-(parAt k).β
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (costs 0=quote.solvedSourceFees geometry ∧ jointCost 0=quote.initialJointFee ∧ slow 0=quote.initialSlowFee) ∧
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
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (fun _ k=>(volume:Measure (NativeMarkSource 96 k))) (fun _ k=>nativeSamplingUnitBall k) (r*state.amplitude^(parAt stage).β) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,((R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
          (∀j,(R xm).packet.arity j≤anchors.momentArityBound)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^(parAt stage).β) quote.«λ» quote.gaussianValue ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        (∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2) ∧
        let depth:=nativeGridFeedbackDepth n stage
        let p:=depth-520
        let N:=quarticFeedbackBase (blocks.block (stage+1)).grade depth (0:Fin 2).castSucc
        ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β,
          let d:=Real.sqrt (state.amplitude^x)
          let step:{v:ℝ//0<v}:=⟨d*state.amplitude^par.β,
            mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive x))
              (Real.rpow_pos_of_pos state.positive _)⟩
          let prim:=fun i=>E₀.chargedGridPrimary R order p scalar par band i d step
          ∀ packets:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→
              NativeFixedMomentPacket (R i.val).packet.arity (degree stage) (slots stage),
            let atoms:=fun i l=>E₀.fixedSiteMomentAtoms R order (degree stage) (slots stage) i (packets i l)
            ∀o:«ι»,let ob:=site.chart o
              let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
              let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
              let leading:=chartTensorField ob site.demand.val-chartTensorField ob
                (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
              ∀z∈site.obs o,∀k≤N,∀u v:Model,
                Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (state.amplitude^x)
                  ((2*tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
                Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
                  ((tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  classical
  subst laws
  subst bodies
  intro observer pAt count entry
  have positive:0<quote.«λ»:=quote.numbers.2.2.2.2.2.2.2.2.1
  let source:=anchors.fixed_moment_jet_costs cash degree observer
  let coord:=source.choose
  let cost:=source.choose_spec.2.2.choose
  have coordOne:=source.choose_spec.1
  have coords:=source.choose_spec.2.1
  have gaussian:=source.choose_spec.2.2.choose_spec
  let reserve:=fun (k:ℕ) (fees:ℕ→ℝ×ℝ)=>
    physicalMomentPairFee atlas geometry (pAt k) (observer k) (degree k) count (parAt k) quote.«λ»
      quote.gaussianValue anchors.productMassFee (cost k) coord positive fees
  have buy(k:ℕ)(fees:ℕ→ℝ×ℝ):=exists_fixed_moment_pair_entry atlas geometry (parAt k) (pAt k) (observer k)
    (degree k) count r quote.«λ» quote.gaussianValue anchors.productMassFee (cost k) coord positive
    (δpos.le.trans δsmall) fees (tolerance k) (tolPos k) (gap k)
  have payFirst:=(buy 0 (quote.solvedSourceFees geometry)).choose_spec.2.2
  intro request guard hg admittedFirst original grades lossAt orders
  obtain ⟨slow,jointCost,same,select⟩:=original
  let costs:=fun k=>quote.stageSourceFees geometry k (orders k) (slow k) (jointCost k)
  choose cap capPos capOne pay using fun k=>buy k (costs k)
  refine ⟨slow,jointCost,same,?_⟩
  intro ceiling hceil
  obtain ⟨slot,belongs,points⟩:=select (fun k=>min (cap k) (ceiling k)) (fun k=>lt_min (capPos k) (hceil k))
  refine ⟨slot,belongs,?_⟩
  intro centers
  obtain ⟨small,caps,hcaps,capsZero,unchanged,below,table,run⟩:=points centers
  refine ⟨small,caps,hcaps,capsZero,unchanged,fun k hk=>(below k hk).trans (min_le_right _ _),table,?_⟩
  intro stage state standard init exit low phase wave par J fee site t own
  obtain ⟨R,E₀,widths,bumps,admits,layout,hw,roomsAt,targets⟩:=run stage state standard init exit low phase wave
  refine ⟨R,E₀,widths,bumps,admits,fun xm=>⟨(layout xm).1,(layout xm).2.1⟩,hw,roomsAt,?_⟩
  intro order target G
  obtain ⟨jets,floors,bands⟩:=targets order
  refine ⟨jets,floors,?_⟩
  intro depth p N x band d step prim packets
  let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
  have shape:p≤J:=by
    change depth-520≤(blocks.block (stage+1)).grade+(depth-520)+3+2*(depth+1)+3
    omega
  have widthValue:(w:ℝ)=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128:=by
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))/128=_
    rw [show blockExponent stage/2-par.β-(blockExponent stage/640-par.β)=blockExponent stage/2-blockExponent stage/640 by ring]
  have wOne:(w:ℝ)≤1:=by
    rw [widthValue]
    have le:=Real.rpow_le_one state.positive.le state.small.le
      (show 0≤blockExponent stage/2-blockExponent stage/640 by linarith only [blockExponent_pos stage])
    linarith only [le]
  have paid:(r*state.amplitude^par.β)^(degree stage+1)*reserve stage fee≤tolerance stage*state.amplitude^(9/8:ℝ) ∧ d≤(w:ℝ):=by
    rw [widthValue]
    by_cases zero:stage=0
    · subst stage
      have firstFees:costs 0=quote.solvedSourceFees geometry:=same.1
      have current:=payFirst state.amplitude state.positive (init.trans (admittedFirst.trans (min_le_right _ _)))
      exact ⟨by simpa only [reserve,show fee=quote.solvedSourceFees geometry from firstFees] using current.1,current.2 x band⟩
    · have last:state.amplitude≤cap stage:=exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
        ((min_le_left _ _).trans ((below stage zero).trans (min_le_left _ _))))
      have current:=pay stage state.amplitude state.positive last
      exact ⟨current.1,current.2 x band⟩
  have rulePrice(i:↥E₀.labels)(m:ℕ)(hm:m≤N):(R i.val).packet.FrozenMomentResponses (degree stage) m (cost stage) coord:=by
    have coordinate:=coords (R i.val).packet.count (layout i.val).1 (R i.val).packet.arity (layout i.val).2.1
    exact ((layout i.val).2.2 (degree stage) m (cost stage) coord ((gaussian stage).2 m hm) coordOne
      coordinate.1 coordinate.2 (fun _ _ hz=>hz)).1
  have fine:(step:ℝ)≤d:=by
    change d*state.amplitude^par.β≤d
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.rpow_le_one state.positive.le state.small.le par.beta_pos.le)
  exact E₀.fixed_site_moment_primary_return R order p N J (degree stage) (slots stage) count shape scalar par band state.positive
    quote.«λ» quote.gaussianValue anchors.productMassFee (cost stage) coord positive
    (mul_nonneg (δpos.le.trans δsmall) (Real.rpow_nonneg state.positive.le _)) (fun i=>(layout i.val).1)
    (fun i=>(roomsAt i.val).1) (fun i=>(roomsAt i.val).2.1) (fun i=>(roomsAt i.val).2.2.1.1)
    (fun i=>(roomsAt i.val).2.2.1.2) rulePrice w bumps small step paid.2 wOne fine (admits order x band) fee
    (fun i a k hk=>(jets k (hk.trans shape) i).2 a)
    (fun i a z=>by
      rw [E₀.actualStrength_eq R order p scalar i a d z]
      exact floors p shape x band d ⟨Real.sqrt_nonneg _,le_rfl⟩ i a z)
    (observed_inside_physical_source site chart chartId cover) _ _ _ paid.1 (bands x band).2 packets

/-- A fixed corrected moment layout is chosen for each *actual* stage exponent,
before the Gaussian history is requested.  The count includes the spatial lattice
as well as the angular primaries in each occupied sheet. -/
def OriginalTerminalTemplates.Anchors.SpatialMomentStageHistory
    (geometry:MixedPriceGeometry atlas) (order:ℕ→ℕ)
    (use:(∀k,PhysicalFeedbackParameters n k)→(ℕ→ℝ)→Prop)
    (atLayout:Option ((ℕ→ℕ)→(∀k,PhysicalFeedbackParameters n k)→Prop):=none) : Prop :=
  ∀ {Idx Norm:Type} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup Norm] [NormedSpace ℝ Norm]
    (βbasis:Module.Basis Idx ℝ (StrongDual ℝ Model)) (basis:Module.Basis Idx ℝ Norm)
    (rates:ℕ→Fin 3→MixedInverseRates) (raw:ℕ→NativeGridSeedCosts) (required:ℕ→ℝ),
    let par:=fun k=>pricedGridParameters (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ βbasis basis atlas geometry k (order k) (rates k)
      (spatialMomentGaussianSeedCosts (raw k) atlas geometry k (order k) 1 1 1 1 1 1)
    let sheets:=∑i:«ι»,Fintype.card (anchors.Label i true)
    let multiplicity:=physicalMaterialOverlap (n:=n) M «ι»*sheets
    ∃ degree slots:ℕ→ℕ,∃ amplitude rejection:ℕ→ℝ,
      (∀k,0<degree k ∧ required k<((degree k+1:ℕ):ℝ)*(par k).β ∧
        0<slots k ∧ 0<amplitude k ∧ 0<rejection k ∧
        (∀m≤sheets,∀arity:Fin m→ℕ,(∀j,arity j≤anchors.momentArityBound) →
          NativeMomentStrataAt arity (degree k) (slots k) (rejection k) ∧
            Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt (slots k)≤amplitude k) ∧
        (∀cost≥0,∀ tolerance>0,∃ entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry→
          cost*(r*h^(par k).β)^(degree k+1)≤tolerance*h^(9/8:ℝ)) ∧
        ∀ mass intensity shape frequency:ℝ≥0,
          pricedGridParameters (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ βbasis basis atlas geometry k (order k) (rates k)
            (spatialMomentGaussianSeedCosts (raw k) atlas geometry k (order k) multiplicity (slots k)
              mass intensity shape frequency)=par k) ∧
      match atLayout with
      | none=>use par (fun k=>(par k).β)
      | some spend=>use par (fun k=>(par k).β) ∧ spend degree par

private theorem OriginalTerminalTemplates.Anchors.spatial_moment_stage_history
    (geometry:MixedPriceGeometry atlas) (order:ℕ→ℕ)
    (use:(∀k,PhysicalFeedbackParameters n k)→(ℕ→ℝ)→Prop)
    (buy:∀ par:∀k,PhysicalFeedbackParameters n k,∀ σ:ℕ→ℝ,(∀k,0≤σ k)→use par σ) :
    ∀spend:(ℕ→ℕ)→(∀k,PhysicalFeedbackParameters n k)→Prop,
      (∀deg par,(∀k,(9/8:ℝ)<((deg k+1:ℕ):ℝ)*(par k).β)→spend deg par) →
      anchors.SpatialMomentStageHistory geometry order use (some spend) := by
  classical
  intro spend extra Idx Norm fidx didx nrm space βbasis basis rates raw required par sheets multiplicity
  have degreeAt(k:ℕ):=original_spatial_moment_degree_before_count (Key₁:=ℕ⊕ℕ) (codim₁:=qFrame)
    j₀ βbasis basis atlas geometry k (order k) (rates k) (raw k) (max (required k) 2)
  choose degree positive enough agrees using degreeAt
  choose slots slotPos amplitude ampPos rejection rejectPos law using
    fun k:ℕ=>anchors.initial_fixed_moment_packets (degree k)
  have gap(k:ℕ):(9/8:ℝ)<((degree k+1:ℕ):ℝ)*(par k).β:=
    (show (9/8:ℝ)<2 by norm_num).trans_le ((le_max_right _ _).trans (enough k).le)
  refine ⟨degree,slots,amplitude,rejection,?_,buy par _ (fun k=>(par k).beta_pos.le),extra degree par gap⟩
  intro k
  exact ⟨positive k,(le_max_left _ _).trans_lt (enough k),slotPos k,ampPos k,rejectPos k,law k,
    fun cost hcost tolerance ht=>angular_moment_entry (degree k) (δpos.le.trans δsmall) hcost ht
      ((show (9/8:ℝ)<2 by norm_num).trans_le ((le_max_right _ _).trans (enough k).le)),
    fun mass intensity shape frequency=>
      agrees k multiplicity (slots k) mass intensity shape frequency⟩

/-- The first positive spatial return retains the same sampled room, amplitude and angular layout throughout the installed history. -/
def OriginalFixedAngularSpatialInstallation {tol:ℝ} (samplingRadius:ℝ) (allowCap:Bool:=false) : Prop :=
    ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies samplingRadius,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤samplingRadius,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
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
      ∃ early>0,∀ degree:ℕ,∃ slots:ℕ,0<slots ∧ ∃ amplitudeBound>0,
      let layouts:=∀ k:ℕ,k≤∑i:«ι»,Fintype.card (bank.Label i true) →
        ∀ arity:Fin k→ℕ,(∀ j,arity j≤bank.momentArityBound) →
          NativeMomentStrata arity degree slots ∧ Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots≤amplitudeBound
      (if allowCap then layouts ∧ ∃ rejection>0,∀ k≤∑i:«ι»,Fintype.card (bank.Label i true),
         ∀ arity:Fin k→ℕ,(∀ j,arity j≤bank.momentArityBound) →
           NativeMomentStrataAt arity degree slots rejection else layouts) ∧
      let purchase:=fun (parAt:∀stage,PhysicalFeedbackParameters n stage) (σangle tolerance:ℕ→ℝ) (K upperBound:ℝ)=>
         let par:=parAt 0
         ∃ taylorEntry>0,(if allowCap then taylorEntry≤min 1 upperBound else taylorEntry≤1) ∧
           (∀h:ℝ,0<h→h≤taylorEntry→∀x:ℝ,(x=blockExponent 0 ∨ x=blockExponent 0+2*par.β)→
             let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
             K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance 0*h^(9/8:ℝ) ∧
             quote.spatialSourcePrice geometry par p N quote.initialJointFee sheetFees*(Real.sqrt (h^x)/w)^(p+1)≤tolerance 0*h^(9/8:ℝ) ∧
             Real.sqrt (h^x)≤w) ∧
         let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) taylorEntry
         ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
           (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
           (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
             (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
             quote.K samplingRadius quote.η (1+32) Λ geometricEntry H maxμ) ∧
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
               (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K samplingRadius quote.η
               (1+32) Λ geometricEntry H maxμ ∧
             ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
             ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
             ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
               ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
               ∃ μpos:0<A*totalRatio τ t,∃ μone:A*totalRatio τ t≤1,A*totalRatio τ t≤maxμ ∧
               quote.SpatialPrimaryWindows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
                 (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
                 (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
                 (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
                 geometry parAt (fun k h=>samplingRadius*h^(σangle k)) tolerance μpos μone initial hp room positive
                   L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees
      let use:=fun (parAt:∀stage,PhysicalFeedbackParameters n stage) (σangle:ℕ→ℝ) =>
       ∀ tolerance:ℕ→ℝ,(∀stage,0<tolerance stage) → ∀K:ℝ,0≤K→
       let accept:=purchase parAt σangle tolerance K
       if allowCap then ∀ upperBound>0,accept upperBound else accept 1
      let scheduled:=fun (deg:ℕ→ℕ) (parAt:∀k,PhysicalFeedbackParameters n k)=>
        ∀tolerance:ℕ→ℝ,∀tpos:∀k,0<tolerance k,∀K:ℝ,0≤K→∀funded:bank.PrepaidGaussianBounds 3,
          ∀gap:(9/8:ℝ)<((deg 0+1:ℕ):ℝ)*(parAt 0).β,
          let observer:=fun k=>quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
          let first:=quote.initialMomentCap geometry (parAt 0) deg observer funded (tolerance 0) (tpos 0) gap
          purchase parAt (fun k=>(parAt k).β) tolerance K first
      let general:=∀parAt:∀stage,PhysicalFeedbackParameters n stage,∀σangle:ℕ→ℝ,
        (∀stage,0≤σangle stage)→use parAt σangle
      if allowCap then general ∧ bank.SpatialMomentStageHistory geometry
        (fun k=>(chosen.block (k+1)).grade) use (some scheduled) else general

include hh rawSmooth in
theorem OriginalFixedMomentSamplingAt.fixed_angular_spatial_installation
    {tol:ℝ} (sample:OriginalFixedMomentSamplingAt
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
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) (allowCap:Bool:=false)
    : OriginalFixedAngularSpatialInstallation (allowCap:=allowCap) (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalMaterialQuoteSamplingAt.fixed_flight_quartic_windows (allowCap:=true) (sampleAll:=true) (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample.quote_sampling tolPos charts compact metricPos isHaar mass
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
  intro degree
  obtain ⟨slots,slotsPos,densityBound,hbound,layouts⟩:=bank.initial_fixed_moment_layouts degree
  refine ⟨slots,slotsPos,densityBound,hbound,?_⟩
  change _ ∧ _
  constructor
  · cases allowCap
    · exact layouts
    · obtain ⟨rejection,positive,all⟩:=finite_native_moment_rejection _ _ degree slots
        (fun k hk arity ha=>(layouts k hk arity ha).1)
      exact ⟨layouts,rejection,positive,all⟩
  intro purchase use scheduled general
  suffices spent:general by
    cases allowCap
    · exact spent
    · refine ⟨spent,bank.spatial_moment_stage_history geometry (fun k=>(chosen.block (k+1)).grade) use spent scheduled ?_⟩
      intro deg params _ tolerances tpos K hK funded gap observer first
      exact spent params (fun k=>(params k).β) (fun k=>(params k).beta_pos.le) tolerances tpos K hK first
        (quote.initialMomentCap_pos geometry (params 0) deg observer funded (tolerances 0) (tpos 0) gap)
  intro parAt σangle nonnegative tolerance positiveTolerance K hK accept
  suffices paid:∀ upperBound>0,accept upperBound by
    cases allowCap
    · exact paid 1 zero_lt_one
    · exact paid
  intro upperBound upperPos par
  let eps:=tolerance 0
  have heps:0<eps:=positiveTolerance 0
  let p:=nativeGridFeedbackDepth n 0-520
  let N:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc
  let calibrated:=quote.spatialSourcePrice geometry par p N quote.initialJointFee (quote.solvedSourceFees geometry)
  obtain ⟨taylor,hTaylor,capBound,ratios,first⟩:=entries par (max K calibrated) (min eps 1)
    (hK.trans (le_max_left _ _)) (lt_min heps zero_lt_one) upperBound upperPos
  have taylorOne:taylor≤1:=capBound.trans (min_le_left _ _)
  have limit:if allowCap then taylor≤min 1 upperBound else taylor≤1:=by
    cases allowCap
    · exact taylorOne
    · exact capBound
  have actual (h:ℝ) (hh:0<h) (used:h≤taylor) (x:ℝ)
      (band:x=blockExponent 0 ∨ x=blockExponent 0+2*par.β) :
      let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
      K*(Real.sqrt (h^x)/w)^(p+1)≤eps*h^(9/8:ℝ) ∧
      calibrated*(Real.sqrt (h^x)/w)^(p+1)≤eps*h^(9/8:ℝ) ∧ Real.sqrt (h^x)≤w := by
    intro w
    have hw:0<w:=by dsimp only [w]; positivity
    have nonneg:0≤(Real.sqrt (h^x)/w)^(p+1):=pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hw.le) _
    have spent:=ratios h hh used x band
    have powerNN:=Real.rpow_nonneg hh.le (9/8:ℝ)
    have relaxed:=spent.trans (mul_le_mul_of_nonneg_right (min_le_left eps 1) powerNN)
    have one:1≤calibrated:=quote.one_le_spatialSourcePrice geometry par p N quote.initialJointFee (quote.solvedSourceFees geometry)
    have size:(Real.sqrt (h^x)/w)^(p+1)≤1:=calc
      _≤max K calibrated*(Real.sqrt (h^x)/w)^(p+1):=le_mul_of_one_le_left nonneg (one.trans (le_max_right _ _))
      _≤min eps 1*h^(9/8:ℝ):=spent
      _≤1:=by
        have low:=mul_le_mul_of_nonneg_right (min_le_right eps 1) powerNN
        rw [one_mul] at low
        exact low.trans (Real.rpow_le_one hh.le (used.trans taylorOne) (by norm_num))
    have ratio:Real.sqrt (h^x)/w≤1:=by
      by_contra! larger
      exact (not_lt_of_ge size) (one_lt_pow₀ larger (Nat.succ_ne_zero p))
    exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) nonneg).trans relaxed,
      (mul_le_mul_of_nonneg_right (le_max_right _ _) nonneg).trans relaxed,(div_le_one hw).1 ratio⟩
  refine ⟨taylor,hTaylor,limit,actual,?_⟩
  intro entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=first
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
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.fixed_spatial_primary_windows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt σangle nonnegative tolerance positiveTolerance
    μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees comparison velocity prices (numeric.2.2.2.1.trans (min_le_left _ _))
    (fun h hh bound x band=>(actual h hh (bound.trans (numeric.2.2.2.1.trans (min_le_right _ _))) x band).2) windows

/- The installed history with the augmented angular and radial source at every material point.
For each prescribed degree, the positive strata and their velocity allowance precede the first
amplitude. The density entry uses the actual radial Gaussian costs on both bands. -/
/-- The receiver consumes the original determinant allowance at this stage. -/
def OriginalChargedRowReturnAt {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (C:{s:ℝ//0<s}) (h:ℝ) : Prop :=
  h≤originalChargedGridRowCap par C ∧
  let e:=blockExponent stage
  let w:=33*h^(e/2-e/640)/128
  ∀Δ x:ℝ,h^par.detLoss≤(C:ℝ)*Δ → (x=e ∨ x=e+2*par.β) →
    0<w ∧ w≤1 ∧ Real.sqrt (h^x)≤w ∧ Real.sqrt (h^x)/w≤Δ/2

theorem originalChargedRowReturnAt_of_cap {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (C:{s:ℝ//0<s}) {h:ℝ} (hp:0<h) (cap:h≤originalChargedGridRowCap par C) :
    OriginalChargedRowReturnAt par C h :=
  ⟨cap,(originalChargedGridRowCap_spec par C).2.2 h hp cap⟩

/-- The two numerical entries used by one stage. The first quoted source costs are
available before the first amplitude. At a positive stage the same functions read
the source costs supplied to the original successor-budget callback. -/
structure RegisteredRadialCharges where
  transferFee : ℕ → ℝ → ℝ → ℝ → ℝ≥0
  tolerance : ℕ → ℝ → ℝ → ℝ → {v:ℝ // 0<v}
  clusterEntry : ℕ → ℝ → ℝ → ℝ → {v:ℝ // 0<v}

private def trivialRadialCharges : RegisteredRadialCharges :=
  ⟨fun _ _ _ _=>0,fun _ _ _ _=>⟨1,one_pos⟩,fun _ _ _ _=>⟨1,one_pos⟩⟩

noncomputable def RegisteredRadialCharges.cap (charge:RegisteredRadialCharges) {L₁:Type*} [Fintype L₁]
    (atlas:BufferedScalarAtlas L₁ n M) (geometry:MixedPriceGeometry atlas)
    {k:ℕ} (par:PhysicalFeedbackParameters n k) (slow joint eps:ℝ) : {v:ℝ // 0<v} :=
  let chart:=original_charged_chart_displacement_near atlas geometry
  let fee:=charge.transferFee k slow joint eps
  let tol:=charge.tolerance k slow joint eps
  let cluster:=charge.clusterEntry k slow joint eps
  let paid:=exists_charged_lattice_reference_entry_with_span par chart.choose_spec.2.choose
    chart.choose fee tol chart.choose_spec.2.choose_spec.1 chart.choose_spec.1 fee.property tol.property
  ⟨min (cluster:ℝ) paid.choose,lt_min cluster.property paid.choose_spec.1⟩

theorem RegisteredRadialCharges.cap_iff (charge:RegisteredRadialCharges) {L₁:Type*} [Fintype L₁]
    (atlas:BufferedScalarAtlas L₁ n M) (geometry:MixedPriceGeometry atlas)
    {k:ℕ} (par:PhysicalFeedbackParameters n k) (slow joint eps h:ℝ) :
    let chart:=original_charged_chart_displacement_near atlas geometry
    let fee:=charge.transferFee k slow joint eps
    let tol:=charge.tolerance k slow joint eps
    h≤(charge.cap atlas geometry par slow joint eps:ℝ) ↔
      h≤(charge.clusterEntry k slow joint eps:ℝ) ∧
      h≤(exists_charged_lattice_reference_entry_with_span par chart.choose_spec.2.choose
        chart.choose fee tol chart.choose_spec.2.choose_spec.1 chart.choose_spec.1 fee.property tol.property).choose :=
  le_min_iff

/-- The collision, displacement and two-band count estimates are priced on the
same material atlas. The degree and the positive masses come from the fixed
book. All later grid counts leave the calibrated exponents unchanged. -/
theorem exists_calibrated_radial_charges {codim₁:ℕ} {Idx F₁:Type*}
    [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual:Module.Basis Idx ℝ (StrongDual ℝ Model)) (normal:Module.Basis Idx ℝ F₁)
    (geometry:MixedPriceGeometry atlas) (grade:ℕ→ℕ) (rates:ℕ→Fin 3→MixedInverseRates)
    (costs:ℕ→NativeGridSeedCosts) (dᵥ:ℕ) (exponent:{v:ℝ//0<v}) (ε₀:ℝ) (thin:0<ε₀)
    (sheets:ℕ) (slots:ℕ→ℕ) (reserve:ℕ→{v:ℝ≥0//0<v})
    (ordinary mixed transfer:ℕ→ℝ→ℝ→ℝ→ℝ≥0) (tolerance:ℕ→ℝ→ℝ→ℝ→{v:ℝ//0<v}) :
    let chart:=original_charged_chart_displacement_near atlas geometry
    let A:=chart.choose_spec.2.choose
    let span:=(A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    let dim:=fun _:Unit=>dᵥ
    let power:=fun _:Unit=>exponent
    let par:=fun k=>pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) j₀ dual normal atlas geometry k (grade k) (rates k)
      (calibratedSpatialMomentGaussianSeedCosts (costs k) atlas geometry k (grade k) 1 1 dim power 1 1 1 1)
    ∃charge:RegisteredRadialCharges,charge.transferFee=transfer ∧ charge.tolerance=tolerance ∧
      ∀k,(∀N nodes:ℕ,∀mass intensity shape frequency:ℝ≥0,
         pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) j₀ dual normal atlas geometry k (grade k) (rates k)
           (calibratedSpatialMomentGaussianSeedCosts (costs k) atlas geometry k (grade k) N nodes dim power
             mass intensity shape frequency)=par k) ∧
        ∀slow joint eps h:ℝ,0<h→h≤(charge.cap atlas geometry (par k) slow joint eps:ℝ) →
          let e:=blockExponent k
          let δ:=chart.choose
          let μ:=tolerance k slow joint eps
          let fee:=transfer k slow joint eps
          let halo:=span*h^(e/2-(par k).β)
          let w:=33*h^(e/2-e/640)/128
          let x:=fun t:Fin 2=>if t=0 then e else e+2*(par k).β
          let step:=fun t=>Real.sqrt (h^(x t))*h^(par k).β
          let c:=⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M «ι»*sheets*slots k:ℕ):ℝ)*(2*(halo/step t)+5)^n⌉₊
          let one:=(ordinary k slow joint eps:ℝ)*h^((par k).η-(par k).β)
          let two:=(mixed k slow joint eps:ℝ)*h^((exponent:ℝ)*(par k).η-2*(dᵥ:ℝ)*(par k).β)
          h≤(exists_charged_lattice_reference_entry_with_span (par k) A δ fee μ
            chart.choose_spec.2.choose_spec.1 chart.choose_spec.1 fee.property μ.property).choose ∧
          h^((par k).η/2)<ε₀ ∧ 0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧
            Real.exp 1*(one/((reserve k).val:ℝ)+two/((reserve k).val:ℝ)^2)*
              ((4*(Fintype.card (Option (Fin 4→Fin 3))*c^4):ℕ)+1:ℝ)<1 := by
  classical
  intro chart A span dim power par
  have hA:0≤A:=zero_le_one.trans chart.choose_spec.2.choose_spec.1
  have nonneg:0≤span:=by dsimp only [span]; positivity
  let radius:ℝ≥0:=⟨span,nonneg⟩
  let quoted (k:ℕ) (slow joint eps:ℝ):=calibrated_quartic_cluster_entry (j₀:=j₀) (codim₁:=codim₁)
    dual normal geometry k (grade k) (rates k) (costs k) dᵥ exponent ε₀ thin
    (materialClusterRoomPrice (n:=n) M «ι») sheets (slots k) radius (ordinary k slow joint eps)
    (mixed k slow joint eps) (reserve k).val (reserve k).property
  let charge:RegisteredRadialCharges:=⟨transfer,tolerance,fun k slow joint eps=>
    ⟨(quoted k slow joint eps).2.choose,(quoted k slow joint eps).2.choose_spec.1⟩⟩
  refine ⟨charge,rfl,rfl,?_⟩
  intro k
  refine ⟨(quoted k 0 0 1).1,?_⟩
  intro slow joint eps h pos paid e δ μ fee halo w x step c one two
  have jointBound:=(charge.cap_iff atlas geometry (par k) slow joint eps h).mp paid
  exact ⟨jointBound.2,(quoted k slow joint eps).2.choose_spec.2.2 h pos jointBound.1⟩

def radialChargeRequest (registered:Bool) (P:RegisteredRadialCharges→Prop) : Prop :=
  if registered then ∀c,P c else P trivialRadialCharges

theorem radialChargeRequest_of_all (registered:Bool) {P:RegisteredRadialCharges→Prop}
    (proved:∀c,P c) : radialChargeRequest registered P := by
  cases registered
  · exact proved trivialRadialCharges
  · exact proved

theorem radialChargeRequest_map {registered:Bool} {P Q:RegisteredRadialCharges→Prop}
    (paid:radialChargeRequest registered P) (project:∀c,P c → Q c) :
    radialChargeRequest registered Q := by
  cases registered
  · exact project trivialRadialCharges paid
  · exact fun c => project c (paid c)

def registeredReturnAt (registered:Bool) (entry h:ℝ) (P:Prop) : Prop :=
  if registered then h≤entry ∧ P else P

theorem registeredReturnAt_of_le (registered:Bool) {entry h:ℝ} {P:Prop}
    (small:h≤entry) (paid:P) : registeredReturnAt registered entry h P := by
  cases registered
  · exact paid
  · exact ⟨small,paid⟩

def OriginalRadialPrimaryInstallationAtWitnessMode (keepWitnesses : Bool) (holdPivot registered:Bool) {tol:ℝ} (r:ℝ) : Prop :=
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

end FirstReachedDensity
end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
