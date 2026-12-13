import CriticalEmbedding.Coefficients.Shape.MomentWords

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

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities_with_orders
    (grades:PaidMaterialGrades n) (interpolation:Bool)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStagesWithOrders (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) (keepInitial:Bool:=false) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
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
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.«λ» quote.gaussianValue ∧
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
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  exact quote.all_reached_densities_at_angular_radius (grades:=grades) (interpolation:=interpolation)
    (angularAt:=fun _ _=>r) (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    charts compact isHaar smoothFout geometry cover L α₀ guard hg request starts slopePos slopeOne
    parAt lossAt wide sampled comparison velocity ordinary run keepInitial false

/-- Use the original early angular moment layout on the packet first selected at
`r*h^σ`. The count and arities of every reached room satisfy that same layout. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.density_stages_on_sampled_angles
    (grades:PaidMaterialGrades n) (interpolation:Bool) (σangle:ℕ→ℝ) (nonnegative:∀stage,0≤σangle stage)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (requestPos:∀k,0<request k) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.FixedMomentQuarticStagesWithOrders (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let angularAt:=fun stage (h:ℝ)=>r*h^(σangle stage)
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
      quote.DensityStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades)
        (keepLayout:=true) (keepInitial:=true) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
        smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  intro angularAt orders entry
  have radiusPos:0<r:=lt_of_lt_of_le δpos δsmall
  have amplitudeOne:installedQuarticAmplitude atlas blocks request guard hg<1:=
    (installedQuarticAmplitude_spec atlas blocks request requestPos guard hg).2.1
  have allowed (stage:ℕ) (h:ℝ) (hp:0<h) (capH:h≤installedQuarticAmplitude atlas blocks request guard hg) :
      angularAt stage h∈Ioc 0 r:=by
    change 0<r*h^(σangle stage) ∧ r*h^(σangle stage)≤r
    exact ⟨mul_pos radiusPos (Real.rpow_pos_of_pos hp _),mul_le_of_le_one_right radiusPos.le
      (Real.rpow_le_one hp.le (capH.trans amplitudeOne.le) (nonnegative stage))⟩
  have selected:=
    OriginalTerminalTemplates.Anchors.WeakMaterialQuote.FixedMomentQuarticStagesWithOrders.at_angular_radius
      (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      quote smoothFout request guard hg starts L α₀ (fun _=>32) run angularAt allowed
  exact quote.all_reached_densities_at_angular_radius (grades:=grades) (interpolation:=interpolation)
    (angularAt:=angularAt) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) charts compact isHaar smoothFout geometry cover L α₀ guard hg
    request starts slopePos slopeOne parAt lossAt wide sampled comparison velocity ordinary selected true true entry

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_moment_density_stages
    (grades:PaidMaterialGrades n) (interpolation:Bool) (σangle:ℕ→ℝ) (nonnegative:∀stage,0≤σangle stage) (degree:ℕ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (requestPos:∀k,0<request k) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss interpolation (parAt stage) (blockExponent stage) (lossAt stage))
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.FixedMomentQuarticStagesWithOrders (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let angularAt:=fun stage (h:ℝ)=>r*h^(σangle stage)
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
    ∃ slots:ℕ,0<slots ∧ ∃ amplitude>0,
      (∀ k:ℕ,k≤∑ i:«ι»,Fintype.card (anchors.Label i true) →
        ∀ arity:Fin k→ℕ,(∀ j,arity j≤anchors.momentArityBound) →
          NativeMomentStrata arity degree slots ∧
          Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots≤amplitude) ∧
      quote.DensityStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades)
        (keepLayout:=true) (keepInitial:=true) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
        smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  intro angularAt orders entry
  obtain ⟨slots,slotsPos,amplitude,positive,layouts⟩:=anchors.initial_fixed_moment_layouts degree
  refine ⟨slots,slotsPos,amplitude,positive,layouts,?_⟩
  exact quote.density_stages_on_sampled_angles (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
    (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) σangle nonnegative
    charts compact isHaar smoothFout geometry cover L α₀ guard hg request requestPos starts slopePos slopeOne
    parAt lossAt wide sampled comparison velocity ordinary run entry

/-- Refine the positive entries of one installed sequence to pay the
two physical bandwidths on each block. At index zero the cost is exactly the
quote used when buying the original amplitude. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (L α₀ guard:ℝ) (hg:0<guard) (request:ℕ→ℝ) (starts:«ι»→Model→Local)
    (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (run:quote.QuarticStages (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    costs 0=quote.solvedSourceFees geometry ∧
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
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
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds r quote.«λ» quote.gaussianValue ∧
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
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  intro orders initialEntry
  obtain ⟨slow,jointCost,zeroCost,pick⟩:=quote.all_reached_densities_with_orders (keepInitial:=false)
    (grades:=PaidMaterialGrades.blockGrades n) (interpolation:=false)
    (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts compact isHaar smoothFout geometry cover
    L α₀ guard hg request starts slopePos slopeOne parAt (fun k=>(parAt k).η) (fun _=>le_rfl)
    (fun k=>by change (parAt k).η≤2*(parAt k).η; linarith only [(parAt k).eta_pos])
    comparison velocity ordinary run initialEntry
  obtain ⟨slot,slots,states⟩:=pick (fun _=>1) (fun _=>zero_lt_one)
  refine ⟨slow,jointCost,zeroCost,slot,slots,?_⟩
  intro centers
  obtain ⟨small,caps,paid,same,first,_,table,reached⟩:=states centers
  refine ⟨small,caps,paid,same,first,table,?_⟩
  intro stage state standard initial exit low phase wave par J fee site t own
  obtain ⟨R,E₀,width,bumps,bandAdmitted,_,rest⟩:=reached stage state standard initial exit low phase wave
  exact ⟨R,E₀,width,bumps,bandAdmitted,rest⟩

section DensityStageWindows

open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09
open scoped NNReal

local notation:max "runOrd" t:arg => (fun k : Fin bCount => prefixRatio t k.castSucc)
local notation:max "runPulse" t:arg => prefixRatio t (Fin.last bCount)
local notation:max "runDebit" t:arg => Hdebit ε (runOrd t) (runPulse t) (totalRatio τ t) strength

variable (charge : ℝ) (schedule : Fin («D».beforePulse+1)→ℝ)
  (pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) (fun k : Fin «D».beforePulse => prefixRatio schedule k.castSucc) (prefixRatio schedule (Fin.last «D».beforePulse)) (totalRatio τ schedule) strength).family A) A price η u)
  (chosenSeeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    pl.smooth hh pl.immersive pl.door rooms names)
local notation "runColumns" => actualGraphColumns innerData f u physicalHeight s pl.immersive pl.door weak member₄
local notation "runTrajectory" => realize (n:=n) innerData runColumns initialₑ width
  (fun k => A*prefixRatio schedule k.castSucc) pulseWidth (A*(runPulse schedule))
local notation "runLocal" => Window (Register n) (physicalTerminalLabels (runDebit schedule))
  (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityRun
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
    (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      ∃ correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive),
      ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model→runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center) ∧
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        quote.DensityStages (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          installedHeight.1 geometry requestCaps guard positive μpos μone parAt

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityWindows
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∃ last>0,∀ requested>0,∃ base:Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤requested ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((runDebit schedule).family A) u (A*totalRatio τ schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base ∧
        ∃ (widths:Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e:Installation.FiniteInstallationFamily.Scale),(∀ k,(widths k:ℝ)≤base) ∧ (p:ℝ)≤base ∧
          (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j₀ tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          quote.DensityRun (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt μpos μone requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps


/-- Keep the doors and normal columns selected by the quartic history while
passing its constant flight of size 32 to the density recursion. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.density_windows
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry)
        (quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3))
    (source:quote.QuarticWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      32 request pos guard hg L α₀ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.DensityWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      geometry parAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain ⟨chosen,last,hLast,serve⟩:=source
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,applyStages⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,?_⟩
  exact quote.all_reached_densities (anchors:=anchors) (hh:=hh) (place:=pl) (seed:=seed)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
    (A:=A) (price:=price) (η:=η) (u:=u)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms) (seeds:=chosen) (fund:=fund) (cap:=cap₁)
    (τ:=τ) (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
    charts compact isHaar heightOk.1 geometry cover L α₀ guard hg request starts μpos μone
    parAt comparison velocity ordinary (applyStages (fun _=>32) (by intro; norm_num) rfl) entryPaid

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityRunWithOrders
    (grades:PaidMaterialGrades n) {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
    (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps) (keepInitial:Bool:=false) : Prop :=
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      ∃ correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive),
      ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model→runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center) ∧
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        quote.DensityStagesWithOrders (keepInitial:=keepInitial) (grades:=grades) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms) (blocks:=blocks)
          installedHeight.1 geometry requestCaps guard positive μpos μone parAt lossAt

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityWindowsWithOrders
    (grades:PaidMaterialGrades n) {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps) (keepInitial:Bool:=false) : Prop :=
    ∃ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∃ last>0,∀ requested>0,∃ base:Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤requested ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((runDebit schedule).family A) u (A*totalRatio τ schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base ∧
        ∃ (widths:Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e:Installation.FiniteInstallationFamily.Scale),(∀ k,(widths k:ℝ)≤base) ∧ (p:ℝ)≤base ∧
          (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j₀ tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          quote.DensityRunWithOrders (keepInitial:=keepInitial) (grades:=grades) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt lossAt μpos μone requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps


/-- Keep the doors and normal columns selected by the quartic history while
passing its constant flight of size 32 to the density recursion. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.density_windows_with_orders
    (grades:PaidMaterialGrades n) {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (wide:∀stage,(parAt stage).η≤lossAt stage)
    (sampled:∀stage,materialWindowLoss true (parAt stage) (blockExponent stage) (lossAt stage))
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry)
        (quarticFeedbackBase (grades.grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3))
    (source:quote.QuarticWindowsWithOrders (grades:=grades) (interpolation:=true) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      32 request pos guard hg L α₀ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) (keepInitial:Bool:=false) :
    quote.DensityWindowsWithOrders (keepInitial:=keepInitial) (grades:=grades) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      geometry parAt lossAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain ⟨chosen,last,hLast,serve⟩:=source
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,applyStages⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,?_⟩
  exact quote.all_reached_densities_with_orders (keepInitial:=keepInitial) (grades:=grades) (interpolation:=true) (anchors:=anchors) (hh:=hh) (place:=pl) (seed:=seed)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
    (A:=A) (price:=price) (η:=η) (u:=u)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms) (seeds:=chosen) (fund:=fund) (cap:=cap₁)
    (τ:=τ) (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
    charts compact isHaar heightOk.1 geometry cover L α₀ guard hg request starts μpos μone
    parAt lossAt wide sampled comparison velocity ordinary (applyStages (fun _=>32) (by intro; norm_num) rfl) entryPaid

theorem physical_fixed_flight_loss {stage:ℕ} (par:PhysicalFeedbackParameters n stage) :
    let loss:=blockExponent stage/640-par.β
    par.η≤loss ∧ materialWindowLoss true par (blockExponent stage) loss ∧
      blockExponent stage/2-par.β-loss=blockExponent stage/2-blockExponent stage/640 := by
  intro loss
  have nβ:0≤2*(n:ℝ)*par.β:=mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le
  have det:=par.determinant_loss
  dsimp only [physicalFeedbackMargin] at det
  refine ⟨?_,?_,?_⟩
  · dsimp only [loss]
    linarith only [det,nβ,par.fine_width,blockExponent_pos stage]
  · change blockExponent stage-blockExponent stage/256≤blockExponent stage-2*par.β-2*loss
    dsimp only [loss]
    linarith only [blockExponent_pos stage]
  · dsimp only [loss]
    ring


def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.SpatialPrimaryRun
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ) (tolerance:ℕ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
    (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      ∃ correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive),
      ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model→runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center) ∧
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        quote.SpatialPrimaryStages (angularAt:=angularAt) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms) (blocks:=blocks)
          installedHeight.1 geometry requestCaps guard positive μpos μone parAt tolerance

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.SpatialPrimaryWindows
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ) (tolerance:ℕ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps) : Prop :=
    ∃ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∃ last>0,∀ requested>0,∃ base:Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤requested ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((runDebit schedule).family A) u (A*totalRatio τ schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base ∧
        ∃ (widths:Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e:Installation.FiniteInstallationFamily.Scale),(∀ k,(widths k:ℝ)≤base) ∧ (p:ℝ)≤base ∧
          (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j₀ tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          quote.SpatialPrimaryRun (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt angularAt tolerance μpos μone requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_spatial_primary_windows
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (σangle:ℕ→ℝ) (nonnegative:∀stage,0≤σangle stage)
    (tolerance:ℕ→ℝ) (tolerancePos:∀stage,0<tolerance stage)
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry)
        (quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3))
    (initial:let p:=nativeGridFeedbackDepth n 0-520
      let N:=quarticFeedbackBase (blocks.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc
      let K:=quote.spatialSourcePrice geometry (parAt 0) p N quote.initialJointFee (quote.solvedSourceFees geometry)
      ∀ h,0<h→h≤installedQuarticAmplitude atlas blocks request guard hg →∀x:ℝ,
        (x=blockExponent 0 ∨ x=blockExponent 0+2*(parAt 0).β) →
        let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
        K*(Real.sqrt (h^x)/w)^(p+1)≤tolerance 0*h^(9/8:ℝ) ∧ Real.sqrt (h^x)≤w)
    (source:quote.QuarticWindowsWithOrders (sampleAll:=true) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      32 request pos guard hg L α₀ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.SpatialPrimaryWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      geometry parAt (fun j h=>r*h^(σangle j)) tolerance μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain ⟨chosen,last,hLast,serve⟩:=source
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,applyStages⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,?_⟩
  have density:=quote.density_stages_on_sampled_angles (grades:=PaidMaterialGrades.fixedFlight n)
    (interpolation:=true) (anchors:=anchors) (hh:=hh) (place:=pl) (seed:=seed)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
    (A:=A) (price:=price) (η:=η) (u:=u)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms) (seeds:=chosen) (fund:=fund) (cap:=cap₁)
    (τ:=τ) (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
    σangle nonnegative charts compact isHaar heightOk.1 geometry cover L α₀ guard hg request pos starts μpos μone
    parAt (fun k=>blockExponent k/640-(parAt k).β) (fun k=>(physical_fixed_flight_loss (parAt k)).1)
    (fun k=>(physical_fixed_flight_loss (parAt k)).2.1) comparison velocity ordinary
    (applyStages (fun _=>32) (by intro; norm_num) rfl) entryPaid
  exact quote.priced_primary_stages_at_angular_radius (keepLayout:=true) (useGrid:=true)
    (angularAt:=fun j h=>r*h^(σangle j)) (anchors:=anchors) (hh:=hh) (place:=pl) (seed:=seed)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
    (A:=A) (price:=price) (η:=η) (u:=u)
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (U:=U) (names:=names) (rooms:=rooms)
    (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors₁)
    heightOk.1 geometry charts cover request guard hg μpos μone parAt tolerance tolerancePos density initial

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityRunWithRowPricesWitnessMode (keepWitnesses : Bool)
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
    (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      ∃ correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive),
      ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model→runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center) ∧
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        ∃ rowCost inverseCost : ℕ→ℝ,
          rowCost 0=max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0=quote.K ∧
          quote.RadialDensityStagesWithRowPricesWitnessMode (keepWitnesses:=keepWitnesses) (keepRows:=true) (rowCost:=rowCost) (inverseCost:=inverseCost)
            (positiveCost:=positiveCost) (grades:=PaidMaterialGrades.fixedFlight n) (angularAt:=angularAt) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms) (blocks:=blocks)
          installedHeight.1 geometry requestCaps guard positive μpos μone parAt (fun k=>blockExponent k/640-(parAt k).β)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityRunWithRowPrices
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
    (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
  quote.RadialDensityRunWithRowPricesWitnessMode (keepWitnesses:=false)
    (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
    (charge:=charge) (fund:=fund) (τ:=τ) (chosenSeeds:=chosenSeeds) (width:=width) (pulseWidth:=pulseWidth)
    (terminalWidth:=terminalWidth) (positiveCost:=positiveCost)
    geometry parAt angularAt μpos μone requestCaps initialCaps guard positive L α₀ shapeOrder paidGrade
    fixedCost history componentCaps

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityRunWithRowPricesAndWitnesses
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
    (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
  quote.RadialDensityRunWithRowPricesWitnessMode (keepWitnesses:=true)
    (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
    (charge:=charge) (fund:=fund) (τ:=τ) (chosenSeeds:=chosenSeeds) (width:=width) (pulseWidth:=pulseWidth)
    (terminalWidth:=terminalWidth) (positiveCost:=positiveCost)
    geometry parAt angularAt μpos μone requestCaps initialCaps guard positive L α₀ shapeOrder paidGrade
    fixedCost history componentCaps

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityRun
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j) (guard:ℝ) (positive:0<guard)
    (L α₀:ℝ) (shapeOrder paidGrade:ℕ) (fixedCost:ℝ)
    (history:«ι»→HistoryPrices) (componentCaps:«ι»→FundedShapeCaps)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
    ∃ runDoors : ∀ k≤bCount,ProjectionDoor (n:=n) (runTrajectory k).F (runTrajectory (k+1)).F,
      ∃ correction : OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (analytic:=requestCaps) (hα:=initialCaps) (guard:=guard) (hg:=positive),
      ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
      OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
        (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks requestCaps guard positive) ∧
      ∃ savedCap : ℝ,savedCap≤τ^2*(installedQuarticAmplitude atlas blocks requestCaps guard positive/4)/((bCount:ℝ)+2) ∧
      ∃ starts : «ι»→Model→runLocal,(∀ i center,
        FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
          (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
          (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (U:=U) (J:=paidGrade) (charge:=charge) (fund:=fund) (cap:=savedCap) (τ:=τ)
          i center (starts i center) shapeOrder (history i) (componentCaps i) fixedCost) ∧
        (∀ a∈rooms.centers,∀ center : Model,let i := rooms.chart a
          OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center) ∧
          OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
            (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
            (seeds:=chosenSeeds) (doors:=runDoors) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
            (U:=U) (fund:=fund) (cap:=savedCap) (τ:=τ) (terminalWidth:=terminalWidth)
            i a center (starts i center)) ∧
        quote.RadialDensityStagesWithOrders (positiveCost:=positiveCost) (grades:=PaidMaterialGrades.fixedFlight n) (angularAt:=angularAt) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms) (blocks:=blocks)
          installedHeight.1 geometry requestCaps guard positive μpos μone parAt (fun k=>blockExponent k/640-(parAt k).β)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityWindowsWithRowPricesWitnessMode (keepWitnesses : Bool)
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
    ∃ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∃ last>0,∀ requested>0,∃ base:Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤requested ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((runDebit schedule).family A) u (A*totalRatio τ schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base ∧
        ∃ (widths:Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e:Installation.FiniteInstallationFamily.Scale),(∀ k,(widths k:ℝ)≤base) ∧ (p:ℝ)≤base ∧
          (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j₀ tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          quote.RadialDensityRunWithRowPricesWitnessMode (keepWitnesses:=keepWitnesses) (positiveCost:=positiveCost) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt angularAt μpos μone requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityWindowsWithRowPrices
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
  quote.RadialDensityWindowsWithRowPricesWitnessMode (keepWitnesses:=false)
    (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
    (charge:=charge) (fund:=fund) (τ:=τ) (positiveCost:=positiveCost)
    geometry parAt angularAt μpos μone requestCaps initialCaps guard positive L α₀ axisCost initialCost
    shapeOrder paidGrade upper lower stageCost columnCost fixedCost history componentCaps

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityWindowsWithRowPricesAndWitnesses
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
  quote.RadialDensityWindowsWithRowPricesWitnessMode (keepWitnesses:=true)
    (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
    (charge:=charge) (fund:=fund) (τ:=τ) (positiveCost:=positiveCost)
    geometry parAt angularAt μpos μone requestCaps initialCaps guard positive L α₀ axisCost initialCost
    shapeOrder paidGrade upper lower stageCost columnCost fixedCost history componentCaps

section
variable {rawSmooth core copies blocks U rooms anchors fund τ charge schedule pl}

/-- Keep the chosen room, partition and all stage prices when discarding the extra receipts. -/
theorem radialDensityWindowsOriginal
    {tol physical γ scalar:ℝ}
    {quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade)}
    {geometry:MixedPriceGeometry atlas} {parAt:∀stage,PhysicalFeedbackParameters n stage} {angularAt:ℕ→ℝ→ℝ}
    {μpos:0<A*totalRatio τ schedule} {μone:A*totalRatio τ schedule≤1}
    {requestCaps:ℕ→ℝ} {initialCaps:∀ j,0<requestCaps j}
    {guard:ℝ} {positive:0<guard} {L α₀ axisCost initialCost:ℝ} {shapeOrder paidGrade:ℕ}
    {upper lower stageCost columnCost fixedCost:ℝ} {history:«ι»→HistoryPrices}
    {componentCaps:«ι»→FundedShapeCaps}
    {positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop)}
    (windows:quote.RadialDensityWindowsWithRowPricesWitnessMode (keepWitnesses:=true)
      (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (charge:=charge) (fund:=fund) (τ:=τ) (positiveCost:=positiveCost)
      geometry parAt angularAt μpos μone requestCaps initialCaps guard positive L α₀ axisCost initialCost
      shapeOrder paidGrade upper lower stageCost columnCost fixedCost history componentCaps) :
    quote.RadialDensityWindowsWithRowPricesWitnessMode (keepWitnesses:=false)
      (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
      (charge:=charge) (fund:=fund) (τ:=τ) (positiveCost:=positiveCost)
      geometry parAt angularAt μpos μone requestCaps initialCaps guard positive L α₀ axisCost initialCost
      shapeOrder paidGrade upper lower stageCost columnCost fixedCost history componentCaps := by
  obtain ⟨chosen,last,hLast,serve⟩:=windows
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,rowCost,inverseCost,firstRow,firstInverse,slow,joint,zero,stagesAt⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,rowCost,inverseCost,firstRow,firstInverse,slow,joint,zero,?_⟩
  intro ceiling hceiling
  obtain ⟨slot,member,perCenter⟩:=stagesAt ceiling hceiling
  refine ⟨slot,member,?_⟩
  intro centers
  obtain ⟨one,caps,below,initial,fixed,late,table,points⟩:=perCenter centers
  refine ⟨one,caps,below,initial,fixed,late,table,?_⟩
  intro stage state standard entered exit low phase wave par J fee site t own
  obtain ⟨R,E₀,kept,bumps,bands,counts,traces,hw,rest⟩:=points stage state standard entered exit low phase wave
  refine ⟨R,E₀,kept,bumps,bands,counts,traces,hw,?_⟩
  intro w
  exact radialStageEvidence_forget rest

end

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityWindows
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule) (μone:A*totalRatio τ schedule≤1)
    (requestCaps:ℕ→ℝ) (initialCaps:∀ j,0<requestCaps j)
    (guard:ℝ) (positive:0<guard) (L α₀ axisCost initialCost:ℝ) (shapeOrder paidGrade:ℕ)
    (upper lower stageCost columnCost fixedCost:ℝ) (history:«ι»→HistoryPrices)
    (componentCaps:«ι»→FundedShapeCaps)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
    ∃ seeds₁:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names,
      ∃ last>0,∀ requested>0,∃ base:Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤requested ∧ (base:ℝ)≤1 ∧ (base:ℝ)≤last/2 ∧
        RawHorizontalNativeTables atlas g₀ ((runDebit schedule).family A) u (A*totalRatio τ schedule)
          (installedQuarticAmplitude atlas blocks requestCaps guard positive) (blocks.block 0).grade base ∧
        ∃ (widths:Fin bCount→Installation.FiniteInstallationFamily.Scale) (p e:Installation.FiniteInstallationFamily.Scale),(∀ k,(widths k:ℝ)≤base) ∧ (p:ℝ)≤base ∧
          (e:ℝ)≤p ∧ (e:ℝ)/(p:ℝ)=τ ∧ (e:ℝ)<last ∧
          MeasuredQuarticTerminalRun (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) (blocks:=blocks) (analytic:=requestCaps) (hα:=initialCaps)
      (guard:=guard) (hg:=positive) (U:=U) (names:=names) (rooms:=rooms)
        j₀ tol L α₀ axisCost initialCost shapeOrder paidGrade charge fund upper lower stageCost
        columnCost fixedCost history componentCaps strength τ schedule A price η u pl seeds₁ base widths p e ∧
          quote.RadialDensityRun (positiveCost:=positiveCost) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt angularAt μpos μone requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps

end DensityStageWindows
end FirstReachedDensity
end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
