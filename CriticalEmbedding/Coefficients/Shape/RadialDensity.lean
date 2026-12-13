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

/-- At every installed stage, select the radial room before its partition and
Gaussian family, and spend the radial first-entry receipt on both physical bands. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_radial_densities_with_row_prices_witness_mode (keepWitnesses : Bool)
    (keepRows : Bool) (rowCost inverseCost : ℕ→ℝ)
    (grades:PaidMaterialGrades n) (interpolation:Bool) (angularAt:ℕ→ℝ→ℝ)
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
    (run:quote.QuarticStagesSelectingWithRowPrices (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost)
      (useAngle:=fun j h test=>test (angularAt j h)) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤quote.initialRadialDensityEntry geometry (parAt 0) →
    quote.RadialDensityStagesWithRowPricesWitnessMode (keepWitnesses:=keepWitnesses) (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost) (grades:=grades) (angularAt:=angularAt)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  classical
  intro orders initialEntry
  obtain ⟨slow,jointCost,unit,slowZero,jointZero,_,slowOne,slot,slots,states⟩:=run
  let costs:=fun stage=>quote.radialStageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
  have zeroEntry : physicalSharedDensityEntry (parAt 0) 32 atlas.radius (costs 0) (orders 0)=
      quote.initialRadialDensityEntry geometry (parAt 0):=by
    dsimp only [costs]
    rw [slowZero,jointZero] <;> rfl
  refine ⟨slow,jointCost,⟨jointZero,slowZero⟩,?_⟩
  intro ceiling ceilingPos
  refine ⟨slot,fun x=>(slots x).1,?_⟩
  intro centers
  obtain ⟨small,old,oldPaid,oldZero,_,oldTable,points⟩:=states centers
  let entry:=fun stage=>physicalSharedDensityEntry (parAt stage) 32 atlas.radius (costs stage) (orders stage)
  let caps:=fun stage:ℕ=>if stage=0 then old stage else min (old stage) (min (entry stage) (ceiling stage))
  have epos (stage:ℕ):0<entry stage:=
    (physicalSharedDensityEntry_spec (parAt stage) 32 atlas.radius (costs stage) (orders stage) (by norm_num)
      atlas.radius_pos).1
  have below (k:ℕ):caps k≤old k:=by
    by_cases z:k=0
    · simp [caps,z]
    · simpa only [caps,if_neg z] using min_le_left (old k) (min (entry k) (ceiling k))
  have paid (k:ℕ):0<caps k ∧ caps k≤request k:=by
    refine ⟨?_,(below k).trans (oldPaid k).2⟩
    by_cases z:k=0
    · simpa only [caps,if_pos z] using (oldPaid k).1
    · simpa only [caps,if_neg z] using lt_min (oldPaid k).1 (lt_min (epos k) (ceilingPos k))
  have same:caps 0=request 0:=by simpa only [caps,if_pos rfl] using oldZero
  refine ⟨small,caps,paid,same,installedQuarticAmplitude_initial_congr atlas blocks caps request guard hg same,?_,?_,?_⟩
  · intro k nz
    change (if k=0 then old k else min (old k) (min (entry k) (ceiling k)))≤ceiling k
    rw [if_neg nz]
    exact (min_le_right _ _).trans (min_le_right _ _)
  · intro stage amplitude w ha entered wp wone i k hk high y hy
    exact oldTable stage amplitude w ha (entered.trans
      (finiteExitCap_mono atlas blocks caps old guard hg below (stage+1))) wp wone i k hk high y hy
  intro stage state standard initial exit low phase wave par J fee site t own
  have pde:state.amplitude≤entry stage:=by
    by_cases z:stage=0
    · subst stage
      change _≤physicalSharedDensityEntry (parAt 0) 32 atlas.radius (costs 0) (orders 0)
      rw [zeroEntry]
      exact initial.trans initialEntry
    · have smallAt:caps stage≤entry stage:=by simpa only [caps,if_neg z] using (min_le_right (old stage) (min (entry stage) (ceiling stage))).trans (min_le_left _ _)
      exact exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
        ((min_le_left _ _).trans smallAt))
  have previous:=exit.trans (finiteExitCap_mono atlas blocks caps old guard hg below stage)
  have grade:=(ordinary.prices stage).1
  have exp:=(ordinary.prices stage).2.1
  have ratePos:0<quote.«λ»:=quote.numbers.2.2.2.2.2.2.2.2.1
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  have tpos:0<t:=mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
  let w:{s:ℝ//0<s}:=⟨t/128,by positivity⟩
  have widthArms:=(physicalObserverEntry_spec par 32 atlas.radius (by norm_num) atlas.radius_pos).2
    state.amplitude state.positive state.small.le (pde.trans (min_le_left _ _))
    state.incomingExponent (blocks.block stage).ε exp state.width_le_one (standard.feedback_margin exp)
  have enrolled:=materialWindowLoss.band par (Or.inl (rfl:blockExponent stage=blockExponent stage)) (sampled stage)
  have actualWidth:(w:ℝ)≤state.width*state.amplitude^(blocks.block stage).ε:=by
    obtain ⟨_,_,_,uSmall,_,sourceSmall,_⟩:=
      native_flight_interpolation_window standard exp par (blockExponent stage-2*par.β-2*lossAt stage) enrolled.floor
    change Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*lossAt stage))≤_ at sourceSmall
    rw [gaussian_flight_wavelength state.positive] at sourceSmall
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/128≤_
    have comp:=sourceSmall.trans uSmall
    linarith only [comp,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.β-lossAt stage)]
  have baseWidth:(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)/128≤(w:ℝ):=by
    have powers:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show blockExponent stage/2-par.β-lossAt stage≤blockExponent stage/2-par.β-par.η by linarith only [wide stage])
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)/128≤
      (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/128
    linarith only [powers]
  have wOne:(w:ℝ)≤1:=actualWidth.trans ((mul_le_of_le_one_right state.width_pos.le
    (Real.rpow_le_one state.positive.le state.small.le (blocks.block stage).ε_pos.le)).trans state.width_le_one)
  have short:(w:ℝ)≤2*t:=by change t/128≤2*t; linarith only [tpos]
  let nativeWidth:{s:ℝ//0<s}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
  choose y coord hx reached using points
  have individual (xm:M):
      ∃ R:OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (nativeRadialLaws (laws (own xm))) (nativeRadialBodies (bodies (own xm))) (angularAt stage state.amplitude) xm,
      R.radius=t/4 ∧ Metric.closedBall R.center (2*R.radius)⊆CenteredGaussianMenu.sourceInterior site (own xm) ∧
      R.ground.cut=physicalGroundCutoff n ∧ R.active⊆site.obs (own xm) ∧
      ∃ m:ℕ,∃ f:Fin m≃Fin R.packet.count,m≤count ∧
        (∀z∈R.active,‖R.packet.templateRaw f z‖≤bound) ∧
        (∀z∈R.active,∀a:Fin m,∀u:Model,‖u‖=1→let p:=R.packet.templateRaw f z a
          ∃j,γ/2≤inner ℝ (p.2.1 (p.1 j)) u) ∧
        WeightedJetBound J w R.active (R.packet.templateRaw f) (slow stage) ∧
        R.packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
        (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (jointCost stage))) ∧
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ≤anchors.productMassFee ∧
          ∀j,(R.packet.density j:ℝ)≤anchors.productMassFee) ∧
        R.packet.PhysicalMeanPrice f site (own xm) J nativeWidth scalar (unit stage:ℝ) true ∧
        MaterialEstimateWithRows keepRows (OriginalRadialRoomTrace (δ₁:=δ₁) anchors R keepRows)
          (PurchasedNormalRowBounds R.normal met J R.packet.window t (rowCost stage) (inverseCost stage)) := by
    let a:=slot xm
    let i:=own xm
    have member:a∈rooms.centers:=(slots xm).1
    have target:centers i+(terminalWidth:ℝ) • y xm∈(extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have info:=reached xm stage state standard initial previous low
    obtain ⟨ht,N,aff,stress,metN,val,der,P,window,forcing,graph,menu,receipt,W,observed,
      equals,signed,rawPrices,damping,jointPrice,responses,plan⟩:=
      info.2.2.2 par (blockExponent stage) (lossAt stage) (Or.inl rfl)
        (par.eta_pos.le.trans (wide stage)) (sampled stage)
    have size:(1+32:ℝ)*Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*lossAt stage))=t:=by
      rw [gaussian_flight_wavelength state.positive]
    rw [size] at ht window observed rawPrices jointPrice
    have rawJet := radial_estimate_of_rows rawPrices
    have chartBack:(site.chart i).symm (y xm)=xm:=by
      change (atlas.chart i).symm (centers i+(terminalWidth:ℝ) • y xm)=xm
      exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:ℝ) • y xm)) (charts i)).trans back
    have physicalBall:Metric.closedBall (y xm) (t/2)⊆CenteredGaussianMenu.sourceInterior site i:=
      observed_flight_ball_source site chart charts cover i ht observed
    obtain ⟨room,labels,center,sameN,radius,active,cut,same,win,layout,rawEq,meanAt,fieldsAt⟩:=
      OriginalSpatialSiteRoom.purchaseRadialFirstBall_at_reference (site:=site) (idx:=i) (keepWindow:=keepRows)
        N P chartBack stress metN menu.radius forcing (isHaar i) (compact i) t ht window physicalBall
        (fun z hz=>signed z (by rwa [equals]))
    have sub:room.active⊆P.window:=win ▸ room.subset
    have oldActive:room.active⊆W.domain:=by rw [equals]; exact sub
    have obs:room.active⊆site.obs i:=by
      intro z hz
      rw [active] at hz
      exact (observed ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4≤2*t))) hz)).1
    have collar:Metric.closedBall room.center (2*room.radius)⊆CenteredGaussianMenu.sourceInterior site i:=by
      rwa [center,radius,show 2*(t/4)=t/2 by ring]
    let f:=menu.slots anchors (hx xm) _ _ _
    have raw:=rawEq _ f
    have card:=Fintype.card_congr f
    rw [Fintype.card_fin,Fintype.card_fin] at card
    have sameRadius:room.packet.samplingRadius=P.samplingRadius:=room.sample_eq.trans menu.radius.symm
    have cap:P.samplingRadius≤r:=menu.radius.le.trans menu.scale_le
    have originalMass:=menu.product_mass_bounds anchors (hx xm) _ _ _ (fun j=>isHaar i _ _) (fun j=>compact i _ _)
    have massEq:=P.radial_product_masses (fun j=>isHaar i _ _) (fun j=>compact i _ _) room.packet labels layout
    refine ⟨room,radius,collar,cut,obs,_,f.trans labels,card.le.trans (menu.count_uniform anchors (hx xm) _ _ _),
      ?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro z hz
      rw [raw (sub hz)]
      exact W.cost z (oldActive hz)
    · intro z hz a u hu
      rw [raw (sub hz)]
      exact W.margin z (oldActive hz) a u hu
    · have old:=rawJet w short room.active oldActive
      refine ⟨old.1,?_⟩
      intro k hk z hz
      rw [((raw.eventuallyEq_of_mem (P.openWindow.mem_nhds (sub hz))).iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
      exact old.2 k hk z hz
    · simpa only [menu.radius] using same.polynomial_bounds win P.radius_pos cap ratePos.le damping
    · intro Z fit
      have oldZ:Z⊆P.window:=win ▸ fit
      exact same.joint_price sameRadius J w wOne Z oldZ r quote.«λ» quote.gaussianValue (jointCost stage)
        _ cap damping (jointPrice w short wOne Z (by rwa [equals]))
        (radial_gaussian_joint_price_before_rooms n J r quote.gaussianValue).choose_spec.1
        (radial_gaussian_joint_price_before_rooms n J r quote.gaussianValue).choose_spec.2
    · refine ⟨massEq.1.le.trans originalMass.1,?_⟩
      intro j
      obtain ⟨a,rfl⟩:=labels.surjective j
      exact (massEq.2 a).le.trans (originalMass.2 a)
    · exact meanAt _ f _ _ _ _ true (plan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wave)
    · refine radial_estimate_keep_rows keepRows ?_ ?_
      · have convexWindow:Convex ℝ P.window:=by rw [window]; exact convex_ball _ _
        have registered : MaterialEstimateWithRows keepRows _
            (menu.RegisteredRawWindow anchors (hx xm) _ _ _ ∧ Convex ℝ P.window) :=
          radial_estimate_keep_rows keepRows receipt
            (fun kept=>⟨(radial_rows_at_purchase rawPrices kept).2,convexWindow⟩)
        refine ⟨y xm,N,P,hx xm,_,_,_,menu,registered,labels,center,sameN,same,win,layout,?_,fieldsAt⟩
        intro degree m₀ price coord pos paid coordOne cf cb insideBody
        exact same.frozen_angular_jets win sameRadius _ cap pos
          ((responses degree m₀ price coord paid coordOne cf cb insideBody).2)
          (radial_gaussian_joint_price_before_rooms n (degree+1+m₀) r price).choose_spec.2
      · intro kept
        rw [sameN,win,←equals]
        exact (radial_rows_at_purchase rawPrices kept).1
  let R:=fun x:M=>(individual x).choose
  have facts (x:M):=(individual x).choose_spec
  have radii (x:M):=(facts x).1
  have collar (x:M):=(facts x).2.1
  have cut (x:M):=(facts x).2.2.1
  have observed (x:M):=(facts x).2.2.2.1
  let data:=fun x:M=>(facts x).2.2.2.2
  let size:=fun x:M=>(data x).choose
  let slotsOf:=fun x:M=>(data x).choose_spec.choose
  have items (x:M):=(data x).choose_spec.choose_spec
  have number (x:M):=(items x).1
  have normed (x:M):=(items x).2.1
  have margin (x:M):=(items x).2.2.1
  have rawPrice (x:M):=(items x).2.2.2.1
  have damping (x:M):=(items x).2.2.2.2.1
  have jointPaid (x:M):=(items x).2.2.2.2.2.1
  have massBounds (x:M):=(items x).2.2.2.2.2.2.1
  have mean (x:M):=(items x).2.2.2.2.2.2.2.1
  have traces (x:M):=(items x).2.2.2.2.2.2.2.2
  obtain ⟨E₀,kept,bumps⟩:=exists_reached_gaussian_partition_on_flight R w w.property wOne
    (fun x=>by rw [radii x]; change t/4=32*(t/128); ring)
  have counts (xm:M):(R xm).packet.count≤count:=by
    have card:=Fintype.card_congr (slotsOf xm)
    rw [Fintype.card_fin,Fintype.card_fin] at card
    exact card.ge.trans (number xm)
  refine ⟨R,E₀,kept,bumps,?_,counts,traces,w.property,?_⟩
  · intro order x band i a
    have ex:blockExponent stage≤x:=by rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have pos:0<x:=lt_of_lt_of_le (blockExponent_pos stage) ex
    have smallWidth:Real.sqrt (state.amplitude^x)≤1:=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    have price:8*state.amplitude^(x/2-par.β)≤(R i.val).radius:=by
      rw [radii i.val]
      have le:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
        (show blockExponent stage/2-par.β-lossAt stage≤x/2-par.β by linarith only [ex,par.eta_pos,wide stage])
      change 8*state.amplitude^(x/2-par.β)≤(1+32)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/4
      nlinarith only [le,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.β-lossAt stage)]
    have roots:Real.sqrt (state.amplitude^x)≤state.amplitude^(x/2-par.β):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le (by linarith only [par.beta_pos])
    obtain ⟨capEq,cutoff,_⟩:=E₀.band_geometry_on_original_balls R order kept (fun j=>collar j.val) i a
    have capOk:state.amplitude^(x/2-par.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg state.positive.le (x/2-par.β))
    refine ⟨smallWidth,roots.trans capOk,capOk,?_⟩
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  · intro v
    refine radialStageEvidence_intro keepWitnesses (slowOne stage) ?_ ?_
    · intro xm
      exact ⟨radii xm,collar xm,observed xm,size xm,slotsOf xm,
        number xm,normed xm,margin xm,rawPrice xm⟩
    refine ⟨fun x=>⟨cut x,damping x,massBounds x,jointPaid x⟩,?_⟩
    intro order target G
    have source:=(exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent stage)) J).choose_spec.2
      geometry centers terminalWidth small (blocks.block stage) grade g Fout smoothFout αt slopePos slopeOne
      stage par.β par.beta_pos.le par.fine_width state phase wave standard.1 widthArms.2 w actualWidth
    exact E₀.shared_density_on_larger_scale R order stage J par 32 (by norm_num) w bumps wOne small
      state.amplitude state.positive baseWidth count quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) anchors.productMassFee
      (radialMaterialJointFee n J r quote.gaussianValue (jointCost stage))
      bound γ (slow stage) scalar ratePos anchors.productMassFee_one quote.margin_pos
      (slowOne stage) (fun i=>size i.val) (fun i=>slotsOf i.val)
      (fun i=>number i.val) (fun i=>cut i.val) (fun i=>damping i.val)
      (fun i=>(massBounds i.val).1) (fun i=>(massBounds i.val).2)
      nativeWidth (unit stage:ℝ) (fun i=>mean i.val) (fun i=>observed i.val)
      (fun i=>normed i.val) (fun i=>margin i.val) (fun i=>rawPrice i.val) (fun i=>jointPaid i.val)
      source pde


set_option maxHeartbeats 8000000 in
/-- Projection from the compact set of bounded row/right inverse pairs
keeps surjectivity, including at its boundary. Thus the order used for
an earlier inverse does not limit the order of the later reader. -/
theorem registered_integral_metric_and_reader (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (metric : Vg ≃L[ℝ] StrongDual ℝ Vg)
    (positive : ∀ u:Vg,u≠0→0<metric u u) (d₁:ℕ) (B I:ℝ) :
    ∃ K>0, ∀ C:Vg→L[ℝ]X, ‖C‖≤B → ∀ base:ℕ, FullMetricRowJetPrice metric base I C →
      FullMetricRowJetPrice metric d₁ K C ∧ FullMeanReaderJetPrice metric d₁ K C := by
  let H := (Vg→L[ℝ]X) × (X→L[ℝ]Vg)
  let pairs : Set H := (Metric.closedBall 0 B ×ˢ Metric.closedBall 0 I) ∩
    ⋂ y : X, {p : H | p.1 (p.2 y) = y}
  have closed : IsClosed (⋂ y : X, {p : H | p.1 (p.2 y) = y}) := by
    apply isClosed_iInter
    intro y
    exact isClosed_eq ((continuous_fst : Continuous (fun p:H=>p.1)).clm_apply ((continuous_snd : Continuous (fun p:H=>p.2)).clm_apply (show Continuous (fun _:H=>y) from continuous_const)))
      continuous_const
  have compact : IsCompact pairs :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right closed
  have onto : ∀ C ∈ Prod.fst '' pairs, Surjective C := by
    rintro _ ⟨p,hp,rfl⟩ y
    exact ⟨p.2 y,Set.mem_iInter.mp hp.2 y⟩
  obtain ⟨δ,hδ,_,K,hK,buy⟩ := compact_full_metric_and_mean_jets _
    (compact.image continuous_fst) onto metric positive d₁ 1 zero_lt_one
  refine ⟨K,hK,?_⟩
  intro C bound base inverse
  have inside : C ∈ Prod.fst '' pairs := by
    refine ⟨(C,metricRowRightInverse metric C),⟨⟨?_,?_⟩,Set.mem_iInter.mpr (fun y=>inverse.2.1 y)⟩,rfl⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right] using bound
    · simpa only [Metric.mem_closedBall,dist_zero_right] using inverse.2.2.1
  exact buy C inside C (by simpa only [sub_self,norm_zero] using hδ.le)

#print axioms registered_integral_metric_and_reader

theorem registered_integral_reader (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (metric : Vg ≃L[ℝ] StrongDual ℝ Vg)
    (positive : ∀ u:Vg,u≠0→0<metric u u) (d₁:ℕ) (B I:ℝ) :
    ∃ K>0, ∀ C:Vg→L[ℝ]X, ‖C‖≤B → ∀ base:ℕ, FullMetricRowJetPrice metric base I C →
      FullMeanReaderJetPrice metric d₁ K C := by
  obtain ⟨K,hK,buy⟩ := registered_integral_metric_and_reader X metric positive d₁ B I
  exact ⟨K,hK,fun C hC base h ↦ (buy C hC base h).2⟩

/-- The higher order inverse holds on the original spatial set. We
restrict only the observation widths to those supplied by the integral
bounds. The constant precedes the choice of chart and state. -/
theorem registered_integral_purchased_rows
    (metric : Vg ≃L[ℝ] StrongDual ℝ Vg)
    (positive : ∀ x : Vg, x ≠ 0 → 0 < metric x x)
    (d₁ : ℕ) (B I : ℝ) :
    ∃ K > 0, ∀ {F : M → Target} {e : OpenPartialHomeomorph M Model}
      {σ : ℝ} (N : NormalMeanChart Vg qFrame F e σ)
      (J : ℕ) (Z : Set Model) (t : ℝ), 0 < t →
      PurchasedNormalRowBounds N metric J Z t B I →
      ∀ m : ℕ, d₁ ≤ m →
      (∀ (v : {s : ℝ // 0 < s}), (v : ℝ) ≤ 1 → (v : ℝ) ≤ 2*t → ∀ T ⊆ Z,
        WeightedJetBound m v T N.row (B+1) ∧
        WeightedJetBound m v T (fderiv ℝ N.row) (B+1) ∧
        WeightedJetBound m v T N.frame 2) →
      PurchasedNormalRowBounds N metric d₁ Z (min t (1/2)) (B+1) K := by
  obtain ⟨K,hK,buy⟩ := registered_integral_metric_and_reader
    (CriticalEmbedding.E qFrame) metric positive (d₁+513) B I
  refine ⟨K,hK,?_⟩
  intro F e σ N J Z t ht paid m enough rows
  constructor
  · intro z hz
    have first := (paid.2 ⟨2*t,by positivity⟩ le_rfl Z Subset.rfl).1
    have bound : ‖N.row z‖ ≤ B := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using first.2 0 (Nat.zero_le _) z hz
    exact (buy (N.row z) bound (J+513) (paid.1 z hz)).1
  · intro v fits T inside
    have one : (v:ℝ) ≤ 1 := by linarith only [fits,min_le_right t (1/2:ℝ)]
    have twice : (v:ℝ) ≤ 2*t := by linarith only [fits,min_le_left t (1/2:ℝ)]
    obtain ⟨row,jet,frame⟩ := rows v one twice T inside
    exact ⟨⟨row.1,fun l hl ↦ row.2 l (hl.trans enough)⟩,
      ⟨jet.1,fun l hl ↦ jet.2 l (hl.trans enough)⟩,
      ⟨frame.1,fun l hl ↦ frame.2 l (hl.trans enough)⟩⟩

#print axioms registered_integral_purchased_rows

def registeredIntegralRawFee (d₁:ℕ) (stem B K price normRead:ℝ) : ℝ :=
  let host:=max (max stem (max B B)) 2
  let col:=(d₁.factorial:ℝ)*price*(1+((d₁:ℝ)+1)*host)^d₁
  let reader:=normRead*((d₁.factorial:ℝ)*K*(1+((d₁:ℝ)+1)*B)^d₁)
  max col (max reader 1)

#print axioms registered_integral_reader

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityStagesWithJointPrices (keepWitnesses : Bool)
    (keepRows : Bool) (rowCost inverseCost : ℕ→ℝ)
    (grades:PaidMaterialGrades n) (angularAt:ℕ→ℝ→ℝ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade) (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
    ∃ slow jointCost:ℕ→ℝ,
    let costs:=fun stage=>quote.radialStageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
    (jointCost 0=quote.initialJointFee ∧ slow 0=quote.initialSlowFee) ∧
    ∀ ceiling:ℕ→ℝ,(∀k,0<ceiling k)→
    ∃slot:M→M,(∀xm,slot xm∈rooms.centers) ∧ ∀centers:«ι»→Model,
    ∃small:(terminalWidth:ℝ)≤1,∃caps:ℕ→ℝ,(∀k,0<caps k∧caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      (∀k:ℕ,k≠0→match positiveCost with
        | none => caps k≤ceiling k
        | some pay => caps k≤ceiling k ∧ ∀h:ℝ,0<h→h≤finiteExitCap atlas blocks caps guard hg k→
            pay k (slow k) (jointCost k) (ceiling k) h) ∧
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
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (nativeRadialLaws (laws (own xm))) (nativeRadialBodies (bodies (own xm))) (angularAt stage state.amplitude) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
        (∀xm:M,MaterialEstimateWithRows keepRows (OriginalRadialRoomTrace (δ₁:=δ₁) anchors (R xm) keepRows)
          (PurchasedNormalRowBounds (R xm).normal met J (R xm).packet.window t (rowCost stage) (inverseCost stage) ∧
            ((R xm).packet.window=Metric.ball (R xm).center t ∧
              (centers (own xm)+(terminalWidth:ℝ) • (R xm).center) ∈
                Metric.ball (atlas.chart (own xm) (slot xm)) (rooms.radius (slot xm)/8) ∧
              (∃ actual : Model → CriticalEmbedding.E qFrame →L[ℝ] Target,
                AffineMeasuredShapeChart j₀ site.reference (site.chart (own xm)) site.σ (R xm).center actual (R xm).normal ∧
                (R xm).normal.frame (R xm).center=actual (R xm).center ∧ ‖(R xm).normal.frame (R xm).center‖≤1) ∧
              ∀ (d₁ : ℕ) (price cap₀ : ℝ), 0 ≤ price → book.GaussianJets δ₁ 3 d₁ price →
              0 ≤ cap₀ → (∀ l : anchors.Label (own xm) true, let c := anchors.frozen l
                ∀ θ ∈ bodies (own xm) (c.haarSheet (registry:=book)) (c.haarArity (registry:=book)),
                ‖θ‖ ≤ cap₀) →
              ∀ (v : {s:ℝ // 0<s}), (v:ℝ) ≤ 1 →
              ∀ Z ⊆ (R xm).packet.window, ∀ A B C₁ : ℝ,
              WeightedJetBound d₁ v Z (R xm).normal.row A →
              WeightedJetBound d₁ v Z (fderiv ℝ (R xm).normal.row) B →
              WeightedJetBound d₁ v Z (R xm).normal.frame C₁ →
              (R xm).packet.JointCoefficientPrice d₁ v Z (radialMaterialJointFee n d₁ r quote.gaussianValue
                ((d₁.factorial:ℝ)*price*
                 (1+((d₁:ℝ)+1)*max (r*max cap₀ 1) (max (max anchors.stemBudget (max A B)) C₁))^d₁))))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        radialStageEvidence keepWitnesses (1 ≤ slow stage)
          (∃ vMean:{s:ℝ // 0<s}, ∃ uMean:ℝ, ∀ xm:M, (R xm).radius=t/4 ∧
            Metric.closedBall (R xm).center (2*(R xm).radius)⊆CenteredGaussianMenu.sourceInterior site (own xm) ∧
            (R xm).active⊆site.obs (own xm) ∧
            ∃ m:ℕ,∃ f:Fin m≃Fin (R xm).packet.count,m≤(∑i:«ι»,Fintype.card (anchors.Label i true)) ∧
              (∀z∈(R xm).active,‖(R xm).packet.templateRaw f z‖≤max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) ∧
              (∀z∈(R xm).active,∀a:Fin m,∀u:Model,‖u‖=1→let p:=(R xm).packet.templateRaw f z a
                ∃j,γ/2≤inner ℝ (p.2.1 (p.1 j)) u) ∧
              WeightedJetBound J w (R xm).active ((R xm).packet.templateRaw f) (slow stage) ∧
              (R xm).packet.PhysicalMeanPrice f site (own xm) J vMean scalar uMean true ∧
              (keepRows=true → (∀ u:Vg,u≠0→0<met u u) →
          ∀ (d₁:ℕ) (B K price:ℝ), 0≤K → 0≤price →
          book.WholeHaarPrice δ₁ 3 d₁ price (angularAt stage state.amplitude) →
          WeightedJetBound d₁ w (R xm).active (R xm).normal.row B →
          WeightedJetBound d₁ w (R xm).active (fderiv ℝ (R xm).normal.row) B →
          WeightedJetBound d₁ w (R xm).active (R xm).normal.frame 2 →
          (∀ z∈(R xm).active, FullMeanReaderJetPrice met d₁ K ((R xm).normal.row z)) →
          WeightedJetBound d₁ w (R xm).active ((R xm).packet.templateRaw f)
            (registeredIntegralRawFee d₁ anchors.stemBudget B K price ‖met.symm.toContinuousLinearMap‖)))
          ((∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
             (R xm).packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
             ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
               ∀a,((R xm).packet.density a:ℝ)≤anchors.productMassFee) ∧
             ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (jointCost stage))) ∧
           ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
           let G:=E₀.gaussian R order
           (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
             WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
             ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
               (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
           ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
             ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
             (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
               ((G i).labels z a).1 ((G i).labels z a).2)

set_option maxHeartbeats 50000000 in
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_radial_densities_with_joint_prices (keepWitnesses : Bool)
    (keepRows : Bool) (rowCost inverseCost : ℕ→ℝ)
    (grades:PaidMaterialGrades n) (interpolation:Bool) (angularAt:ℕ→ℝ→ℝ)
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
    (run:quote.QuarticStagesSelectingWithJointPrices (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost)
      (useAngle:=fun j h test=>test (angularAt j h)) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤quote.initialRadialDensityEntry geometry (parAt 0) →
    quote.RadialDensityStagesWithJointPrices (keepWitnesses:=keepWitnesses) (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost) (grades:=grades) (angularAt:=angularAt)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  classical
  intro orders initialEntry
  obtain ⟨slow,jointCost,unit,slowZero,jointZero,_,slowOne,slot,slots,states⟩:=run
  let costs:=fun stage=>quote.radialStageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
  have zeroEntry : physicalSharedDensityEntry (parAt 0) 32 atlas.radius (costs 0) (orders 0)=
      quote.initialRadialDensityEntry geometry (parAt 0):=by
    dsimp only [costs]
    rw [slowZero,jointZero] <;> rfl
  refine ⟨slow,jointCost,⟨jointZero,slowZero⟩,?_⟩
  intro ceiling ceilingPos
  refine ⟨slot,fun x=>(slots x).1,?_⟩
  intro centers
  obtain ⟨small,old,oldPaid,oldZero,_,oldTable,points⟩:=states centers
  let entry:=fun stage=>physicalSharedDensityEntry (parAt stage) 32 atlas.radius (costs stage) (orders stage)
  let caps:=fun stage:ℕ=>if stage=0 then old stage else min (old stage) (min (entry stage) (ceiling stage))
  have epos (stage:ℕ):0<entry stage:=
    (physicalSharedDensityEntry_spec (parAt stage) 32 atlas.radius (costs stage) (orders stage) (by norm_num)
      atlas.radius_pos).1
  have below (k:ℕ):caps k≤old k:=by
    by_cases z:k=0
    · simp [caps,z]
    · simpa only [caps,if_neg z] using min_le_left (old k) (min (entry k) (ceiling k))
  have paid (k:ℕ):0<caps k ∧ caps k≤request k:=by
    refine ⟨?_,(below k).trans (oldPaid k).2⟩
    by_cases z:k=0
    · simpa only [caps,if_pos z] using (oldPaid k).1
    · simpa only [caps,if_neg z] using lt_min (oldPaid k).1 (lt_min (epos k) (ceilingPos k))
  have same:caps 0=request 0:=by simpa only [caps,if_pos rfl] using oldZero
  refine ⟨small,caps,paid,same,installedQuarticAmplitude_initial_congr atlas blocks caps request guard hg same,?_,?_,?_⟩
  · intro k nz
    change (if k=0 then old k else min (old k) (min (entry k) (ceiling k)))≤ceiling k
    rw [if_neg nz]
    exact (min_le_right _ _).trans (min_le_right _ _)
  · intro stage amplitude w ha entered wp wone i k hk high y hy
    exact oldTable stage amplitude w ha (entered.trans
      (finiteExitCap_mono atlas blocks caps old guard hg below (stage+1))) wp wone i k hk high y hy
  intro stage state standard initial exit low phase wave par J fee site t own
  have pde:state.amplitude≤entry stage:=by
    by_cases z:stage=0
    · subst stage
      change _≤physicalSharedDensityEntry (parAt 0) 32 atlas.radius (costs 0) (orders 0)
      rw [zeroEntry]
      exact initial.trans initialEntry
    · have smallAt:caps stage≤entry stage:=by simpa only [caps,if_neg z] using (min_le_right (old stage) (min (entry stage) (ceiling stage))).trans (min_le_left _ _)
      exact exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
        ((min_le_left _ _).trans smallAt))
  have previous:=exit.trans (finiteExitCap_mono atlas blocks caps old guard hg below stage)
  have grade:=(ordinary.prices stage).1
  have exp:=(ordinary.prices stage).2.1
  have ratePos:0<quote.«λ»:=quote.numbers.2.2.2.2.2.2.2.2.1
  let count:=∑i:«ι»,Fintype.card (anchors.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  have tpos:0<t:=mul_pos (by norm_num) (Real.rpow_pos_of_pos state.positive _)
  let w:{s:ℝ//0<s}:=⟨t/128,by positivity⟩
  have widthArms:=(physicalObserverEntry_spec par 32 atlas.radius (by norm_num) atlas.radius_pos).2
    state.amplitude state.positive state.small.le (pde.trans (min_le_left _ _))
    state.incomingExponent (blocks.block stage).ε exp state.width_le_one (standard.feedback_margin exp)
  have enrolled:=materialWindowLoss.band par (Or.inl (rfl:blockExponent stage=blockExponent stage)) (sampled stage)
  have actualWidth:(w:ℝ)≤state.width*state.amplitude^(blocks.block stage).ε:=by
    obtain ⟨_,_,_,uSmall,_,sourceSmall,_⟩:=
      native_flight_interpolation_window standard exp par (blockExponent stage-2*par.β-2*lossAt stage) enrolled.floor
    change Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*lossAt stage))≤_ at sourceSmall
    rw [gaussian_flight_wavelength state.positive] at sourceSmall
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/128≤_
    have comp:=sourceSmall.trans uSmall
    linarith only [comp,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.β-lossAt stage)]
  have baseWidth:(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)/128≤(w:ℝ):=by
    have powers:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show blockExponent stage/2-par.β-lossAt stage≤blockExponent stage/2-par.β-par.η by linarith only [wide stage])
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-par.η)/128≤
      (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/128
    linarith only [powers]
  have wOne:(w:ℝ)≤1:=actualWidth.trans ((mul_le_of_le_one_right state.width_pos.le
    (Real.rpow_le_one state.positive.le state.small.le (blocks.block stage).ε_pos.le)).trans state.width_le_one)
  have short:(w:ℝ)≤2*t:=by change t/128≤2*t; linarith only [tpos]
  let nativeWidth:{s:ℝ//0<s}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
    Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
  choose y coord hx reached using points
  have individual (xm:M):
      ∃ R:OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (nativeRadialLaws (laws (own xm))) (nativeRadialBodies (bodies (own xm))) (angularAt stage state.amplitude) xm,
      R.radius=t/4 ∧ Metric.closedBall R.center (2*R.radius)⊆CenteredGaussianMenu.sourceInterior site (own xm) ∧
      R.ground.cut=physicalGroundCutoff n ∧ R.active⊆site.obs (own xm) ∧
      ∃ m:ℕ,∃ f:Fin m≃Fin R.packet.count,m≤count ∧
        (∀z∈R.active,‖R.packet.templateRaw f z‖≤bound) ∧
        (∀z∈R.active,∀a:Fin m,∀u:Model,‖u‖=1→let p:=R.packet.templateRaw f z a
          ∃j,γ/2≤inner ℝ (p.2.1 (p.1 j)) u) ∧
        WeightedJetBound J w R.active (R.packet.templateRaw f) (slow stage) ∧
        R.packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
        (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (jointCost stage))) ∧
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ≤anchors.productMassFee ∧
          ∀j,(R.packet.density j:ℝ)≤anchors.productMassFee) ∧
        R.packet.PhysicalMeanPrice f site (own xm) J nativeWidth scalar (unit stage:ℝ) true ∧
        (keepRows=true → (∀ u:Vg,u≠0→0<met u u) →
          ∀ (d₁:ℕ) (B K price:ℝ), 0≤K → 0≤price →
          book.WholeHaarPrice δ₁ 3 d₁ price (angularAt stage state.amplitude) →
          WeightedJetBound d₁ w R.active R.normal.row B →
          WeightedJetBound d₁ w R.active (fderiv ℝ R.normal.row) B →
          WeightedJetBound d₁ w R.active R.normal.frame 2 →
          (∀ z∈R.active, FullMeanReaderJetPrice met d₁ K (R.normal.row z)) →
          WeightedJetBound d₁ w R.active (R.packet.templateRaw f)
            (registeredIntegralRawFee d₁ anchors.stemBudget B K price ‖met.symm.toContinuousLinearMap‖)) ∧
        MaterialEstimateWithRows keepRows (OriginalRadialRoomTrace (δ₁:=δ₁) anchors R keepRows)
          (PurchasedNormalRowBounds R.normal met J R.packet.window t (rowCost stage) (inverseCost stage) ∧
            (R.packet.window=Metric.ball R.center t ∧
              (centers (own xm)+(terminalWidth:ℝ) • R.center) ∈
                Metric.ball (atlas.chart (own xm) (slot xm)) (rooms.radius (slot xm)/8) ∧
              (∃ actual : Model → CriticalEmbedding.E qFrame →L[ℝ] Target,
                AffineMeasuredShapeChart j₀ site.reference (site.chart (own xm)) site.σ R.center actual R.normal ∧
                R.normal.frame R.center=actual R.center ∧ ‖R.normal.frame R.center‖≤1) ∧
              ∀ (d₁ : ℕ) (price cap₀ : ℝ), 0 ≤ price → book.GaussianJets δ₁ 3 d₁ price →
              0 ≤ cap₀ → (∀ l : anchors.Label (own xm) true, let c := anchors.frozen l
                ∀ θ ∈ bodies (own xm) (c.haarSheet (registry:=book)) (c.haarArity (registry:=book)),
                ‖θ‖ ≤ cap₀) →
              ∀ (v : {s:ℝ // 0<s}), (v:ℝ) ≤ 1 →
              ∀ Z ⊆ R.packet.window, ∀ A B C₁ : ℝ,
              WeightedJetBound d₁ v Z R.normal.row A →
              WeightedJetBound d₁ v Z (fderiv ℝ R.normal.row) B →
              WeightedJetBound d₁ v Z R.normal.frame C₁ →
              R.packet.JointCoefficientPrice d₁ v Z (radialMaterialJointFee n d₁ r quote.gaussianValue
                ((d₁.factorial:ℝ)*price*
                 (1+((d₁:ℝ)+1)*max (r*max cap₀ 1) (max (max anchors.stemBudget (max A B)) C₁))^d₁)))) := by
    let a:=slot xm
    let i:=own xm
    have member:a∈rooms.centers:=(slots xm).1
    have target:centers i+(terminalWidth:ℝ) • y xm∈(extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have info:=reached xm stage state standard initial previous low
    obtain ⟨ht,N,aff,stress,metN,val,der,P,window,forcing,graph,menu,receipt,W,observed,
      equals,signed,rawPrices,damping,jointPrice,responses,plan⟩:=
      info.2.2.2 par (blockExponent stage) (lossAt stage) (Or.inl rfl)
        (par.eta_pos.le.trans (wide stage)) (sampled stage)
    have size:(1+32:ℝ)*Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*lossAt stage))=t:=by
      rw [gaussian_flight_wavelength state.positive]
    rw [size] at ht window observed rawPrices jointPrice
    have rawJet := radial_estimate_of_rows rawPrices
    have chartBack:(site.chart i).symm (y xm)=xm:=by
      change (atlas.chart i).symm (centers i+(terminalWidth:ℝ) • y xm)=xm
      exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:ℝ) • y xm)) (charts i)).trans back
    have physicalBall:Metric.closedBall (y xm) (t/2)⊆CenteredGaussianMenu.sourceInterior site i:=
      observed_flight_ball_source site chart charts cover i ht observed
    obtain ⟨room,labels,center,sameN,radius,active,cut,same,win,layout,rawEq,meanAt,fieldsAt⟩:=
      OriginalSpatialSiteRoom.purchaseRadialFirstBall_at_reference (site:=site) (idx:=i) (keepWindow:=keepRows)
        N P chartBack stress metN menu.radius forcing (isHaar i) (compact i) t ht window physicalBall
        (fun z hz=>signed z (by rwa [equals]))
    have sub:room.active⊆P.window:=win ▸ room.subset
    have oldActive:room.active⊆W.domain:=by rw [equals]; exact sub
    have obs:room.active⊆site.obs i:=by
      intro z hz
      rw [active] at hz
      exact (observed ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4≤2*t))) hz)).1
    have collar:Metric.closedBall room.center (2*room.radius)⊆CenteredGaussianMenu.sourceInterior site i:=by
      rwa [center,radius,show 2*(t/4)=t/2 by ring]
    let f:=menu.slots anchors (hx xm) _ _ _
    have raw:=rawEq _ f
    have card:=Fintype.card_congr f
    rw [Fintype.card_fin,Fintype.card_fin] at card
    have sameRadius:room.packet.samplingRadius=P.samplingRadius:=room.sample_eq.trans menu.radius.symm
    have cap:P.samplingRadius≤r:=menu.radius.le.trans menu.scale_le
    have originalMass:=menu.product_mass_bounds anchors (hx xm) _ _ _ (fun j=>isHaar i _ _) (fun j=>compact i _ _)
    have massEq:=P.radial_product_masses (fun j=>isHaar i _ _) (fun j=>compact i _ _) room.packet labels layout
    refine ⟨room,radius,collar,cut,obs,_,f.trans labels,card.le.trans (menu.count_uniform anchors (hx xm) _ _ _),
      ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro z hz
      rw [raw (sub hz)]
      exact W.cost z (oldActive hz)
    · intro z hz a u hu
      rw [raw (sub hz)]
      exact W.margin z (oldActive hz) a u hu
    · have old:=rawJet w short room.active oldActive
      refine ⟨old.1,?_⟩
      intro k hk z hz
      rw [((raw.eventuallyEq_of_mem (P.openWindow.mem_nhds (sub hz))).iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
      exact old.2 k hk z hz
    · simpa only [menu.radius] using same.polynomial_bounds win P.radius_pos cap ratePos.le damping
    · intro Z fit
      have oldZ:Z⊆P.window:=win ▸ fit
      exact same.joint_price sameRadius J w wOne Z oldZ r quote.«λ» quote.gaussianValue (jointCost stage)
        _ cap damping (jointPrice w short wOne Z (by rwa [equals]))
        (radial_gaussian_joint_price_before_rooms n J r quote.gaussianValue).choose_spec.1
        (radial_gaussian_joint_price_before_rooms n J r quote.gaussianValue).choose_spec.2
    · refine ⟨massEq.1.le.trans originalMass.1,?_⟩
      intro j
      obtain ⟨a,rfl⟩:=labels.surjective j
      exact (massEq.2 a).le.trans (originalMass.2 a)
    · exact meanAt _ f _ _ _ _ true (plan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wave)
    · intro chosenRows positive d₁ B K price hK hp all rows jets frames inverse
      have common := (radial_rows_at_purchase rawPrices chosenRows).2.2.2.2.2.1
      rw [sameN] at rows jets frames inverse
      have old:=W.raw_spatial_price anchors (hx xm) _ _ _ common positive (isHaar i) (compact i)
        stress (fun z _=>congrFun metN z) oldActive w d₁ B B 2 K price hK hp all rows jets frames inverse
      refine ⟨old.1,?_⟩
      intro k hk z hz
      rw [((raw.eventuallyEq_of_mem (P.openWindow.mem_nhds (sub hz))).iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
      exact old.2 k hk z hz
    · refine radial_estimate_keep_rows keepRows ?_ ?_
      · have convexWindow:Convex ℝ P.window:=by rw [window]; exact convex_ball _ _
        have registered : MaterialEstimateWithRows keepRows _
            (menu.RegisteredRawWindow anchors (hx xm) _ _ _ ∧ Convex ℝ P.window) :=
          radial_estimate_keep_rows keepRows receipt
            (fun kept=>⟨(radial_rows_at_purchase rawPrices kept).2.1,convexWindow⟩)
        refine ⟨y xm,N,P,hx xm,_,_,_,menu,registered,labels,center,sameN,same,win,layout,?_,fieldsAt⟩
        intro degree m₀ price coord pos paid coordOne cf cb insideBody
        exact same.frozen_angular_jets win sameRadius _ cap pos
          ((responses degree m₀ price coord paid coordOne cf cb insideBody).2)
          (radial_gaussian_joint_price_before_rooms n (degree+1+m₀) r price).choose_spec.2
      · intro kept
        obtain ⟨paidRow,_,frameSame,frameUpper,inside,_,allOrders⟩ :=
          radial_rows_at_purchase rawPrices kept
        refine ⟨?_,win.trans (window.trans (by rw [center])),?_,?_,?_⟩
        · rw [sameN,win,←equals]
          exact paidRow
        · rw [center]
          exact inside
        · rw [center,sameN]
          exact ⟨_,aff,frameSame,frameUpper⟩
        · intro d₁ price cap₀ hp priced hc angles v unitV Z subset A B C₁ rows jets frames
          rw [sameN] at rows jets frames
          have oldZ : Z ⊆ P.window := win ▸ subset
          exact same.joint_price sameRadius d₁ v unitV Z oldZ r quote.«λ» quote.gaussianValue _
            _ cap damping (allOrders d₁ price cap₀ hp priced hc angles v unitV Z oldZ A B C₁ rows jets frames)
            (radial_gaussian_joint_price_before_rooms n d₁ r quote.gaussianValue).choose_spec.1
            (radial_gaussian_joint_price_before_rooms n d₁ r quote.gaussianValue).choose_spec.2
  let R:=fun x:M=>(individual x).choose
  have facts (x:M):=(individual x).choose_spec
  have radii (x:M):=(facts x).1
  have collar (x:M):=(facts x).2.1
  have cut (x:M):=(facts x).2.2.1
  have observed (x:M):=(facts x).2.2.2.1
  let data:=fun x:M=>(facts x).2.2.2.2
  let size:=fun x:M=>(data x).choose
  let slotsOf:=fun x:M=>(data x).choose_spec.choose
  have items (x:M):=(data x).choose_spec.choose_spec
  have number (x:M):=(items x).1
  have normed (x:M):=(items x).2.1
  have margin (x:M):=(items x).2.2.1
  have rawPrice (x:M):=(items x).2.2.2.1
  have damping (x:M):=(items x).2.2.2.2.1
  have jointPaid (x:M):=(items x).2.2.2.2.2.1
  have massBounds (x:M):=(items x).2.2.2.2.2.2.1
  have mean (x:M):=(items x).2.2.2.2.2.2.2.1
  have higher (x:M):=(items x).2.2.2.2.2.2.2.2.1
  have traces (x:M):=(items x).2.2.2.2.2.2.2.2.2
  obtain ⟨E₀,kept,bumps⟩:=exists_reached_gaussian_partition_on_flight R w w.property wOne
    (fun x=>by rw [radii x]; change t/4=32*(t/128); ring)
  have counts (xm:M):(R xm).packet.count≤count:=by
    have card:=Fintype.card_congr (slotsOf xm)
    rw [Fintype.card_fin,Fintype.card_fin] at card
    exact card.ge.trans (number xm)
  refine ⟨R,E₀,kept,bumps,?_,counts,traces,w.property,?_⟩
  · intro order x band i a
    have ex:blockExponent stage≤x:=by rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
    have pos:0<x:=lt_of_lt_of_le (blockExponent_pos stage) ex
    have smallWidth:Real.sqrt (state.amplitude^x)≤1:=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    have price:8*state.amplitude^(x/2-par.β)≤(R i.val).radius:=by
      rw [radii i.val]
      have le:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
        (show blockExponent stage/2-par.β-lossAt stage≤x/2-par.β by linarith only [ex,par.eta_pos,wide stage])
      change 8*state.amplitude^(x/2-par.β)≤(1+32)*state.amplitude^(blockExponent stage/2-par.β-lossAt stage)/4
      nlinarith only [le,Real.rpow_nonneg state.positive.le (blockExponent stage/2-par.β-lossAt stage)]
    have roots:Real.sqrt (state.amplitude^x)≤state.amplitude^(x/2-par.β):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le (by linarith only [par.beta_pos])
    obtain ⟨capEq,cutoff,_⟩:=E₀.band_geometry_on_original_balls R order kept (fun j=>collar j.val) i a
    have capOk:state.amplitude^(x/2-par.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg state.positive.le (x/2-par.β))
    refine ⟨smallWidth,roots.trans capOk,capOk,?_⟩
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  · intro v
    refine radialStageEvidence_intro keepWitnesses (slowOne stage) ?_ ?_
    · refine ⟨nativeWidth,(unit stage:ℝ),?_⟩
      intro xm
      exact ⟨radii xm,collar xm,observed xm,size xm,slotsOf xm,
        number xm,normed xm,margin xm,rawPrice xm,mean xm,higher xm⟩
    refine ⟨fun x=>⟨cut x,damping x,massBounds x,jointPaid x⟩,?_⟩
    intro order target G
    have source:=(exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent stage)) J).choose_spec.2
      geometry centers terminalWidth small (blocks.block stage) grade g Fout smoothFout αt slopePos slopeOne
      stage par.β par.beta_pos.le par.fine_width state phase wave standard.1 widthArms.2 w actualWidth
    exact E₀.shared_density_on_larger_scale R order stage J par 32 (by norm_num) w bumps wOne small
      state.amplitude state.positive baseWidth count quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) anchors.productMassFee
      (radialMaterialJointFee n J r quote.gaussianValue (jointCost stage))
      bound γ (slow stage) scalar ratePos anchors.productMassFee_one quote.margin_pos
      (slowOne stage) (fun i=>size i.val) (fun i=>slotsOf i.val)
      (fun i=>number i.val) (fun i=>cut i.val) (fun i=>damping i.val)
      (fun i=>(massBounds i.val).1) (fun i=>(massBounds i.val).2)
      nativeWidth (unit stage:ℝ) (fun i=>mean i.val) (fun i=>observed i.val)
      (fun i=>normed i.val) (fun i=>margin i.val) (fun i=>rawPrice i.val) (fun i=>jointPaid i.val)
      source pde

#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_radial_densities_with_joint_prices

section
variable {U}

set_option maxHeartbeats 15000000 in
/-- Reprice the radial packet on the actual first window. Entry and cost
are independent of the later curvature H and the elected amplitude. -/
theorem OriginalTerminalTemplates.Anchors.integral_first_joint_price
    (compact:∀ i l k,IsCompact (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3)
    (m₀ J:ℕ) (ord:1≤J) (L₀ a₀ bill low R K limit η b value:ℝ)
    (hα:0<a₀) (hb:0≤bill) (hl:0≤low) (hr:0≤R) (hk:0≤K)
    (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    ∃ cost:ℝ, ∃ entry>0, entry≤1 ∧ ∀ H:ℝ,0≤H → ∃ maxμ>0,
    ∀ (blocks:PhysicalTransferBlocks atlas) (aux:ℕ→TransferBlock) (order:ℕ),
    (blocks.block 0).grade=m₀ → max 1 (J+513)+1≤order →
    ∀ (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1) (μ:ℝ),0<μ → μ≤maxμ →
    ∀ F:M→Target,ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:stateᶠ) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers width (materialObservationBlocks blocks.block aux) g F μ L₀ a₀ lowCheck 0 order state →
    ‖state.low atlas centers width‖≤low →
    PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) 0 state →
    (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤entry →
    let β:=state.width*state.amplitude^(blocks.block 0).ε
    let u:=β*state.amplitude^(blockExponent 0/1024)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
    let σ:=(width:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g current σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block 0).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (a:M),a∈rooms.centers → let i:=rooms.chart a
      let e:=native.chart i
      let point:=fun v:Model=>centers i+(width:ℝ) • v
      let f₀:=nativePosition (F ∘ ((atlas.chart i).symm:Model→M)) (centers i) width
      ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
      (∀ z∈atlas.observationSet centers width i,
        ∀ k≤max 1 (J+513),‖μ⁻¹ • iteratedFDeriv ℝ (k+2) f₀ z‖≤bill+1+(if k=0 then H else 1)) →
      ∀ (N:NormalMeanChart Vg qFrame Fbar e σ),
      (∃ actual:Model→CriticalEmbedding.E qFrame→L[ℝ]Target,
        AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
        N.frame y=actual y ∧ ‖N.frame y‖≤1) →
      ∀ (par:PhysicalFeedbackParameters n 0) (z₀:ℝ), sampledFeedbackBand true par z₀ →
      let t:=b*Real.sqrt (state.amplitude^z₀)
      ∀ (P:MaterialHaarRoom (nativeRadialLaws (laws i)) (nativeRadialBodies (bodies i)) N y)
        (base:ℕ), P.window=Metric.ball y t → PurchasedNormalRowBounds N met base P.window t R K →
      (∀ (d₁ : ℕ) (price cap₀ : ℝ), 0 ≤ price → book.GaussianJets δ₁ 3 d₁ price →
              0 ≤ cap₀ → (∀ l : anchors.Label i true, let c := anchors.frozen l
                ∀ θ ∈ bodies i (c.haarSheet (registry:=book)) (c.haarArity (registry:=book)),
                ‖θ‖ ≤ cap₀) →
              ∀ (v : {s:ℝ // 0<s}), (v:ℝ) ≤ 1 →
              ∀ Z ⊆ P.window, ∀ A B C₁ : ℝ,
              WeightedJetBound d₁ v Z N.row A →
              WeightedJetBound d₁ v Z (fderiv ℝ N.row) B →
              WeightedJetBound d₁ v Z N.frame C₁ →
              P.JointCoefficientPrice d₁ v Z (radialMaterialJointFee n d₁ r value
                ((d₁.factorial:ℝ)*price*
                 (1+((d₁:ℝ)+1)*max (r*max cap₀ 1) (max (max anchors.stemBudget (max A B)) C₁))^d₁))) →
      ∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t → ∀ Z ⊆ P.window,
      P.JointCoefficientPrice J v Z cost := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,all⟩ := cash
  obtain ⟨price,hp,gaussian⟩ := all J
  obtain ⟨cap₀,hc,angles⟩ := anchors.angle_budget compact
  obtain ⟨entry,he,hu,elect⟩ := rooms.integral_first_normal_prices (g:=g) (j₀:=j₀)
    (qFrame:=qFrame) m₀ J ord L₀ a₀ bill low R K limit η b hα hb hl hr hk limitPos etaPos bPos
  let fee := (J.factorial:ℝ)*price*
    (1+((J:ℝ)+1)*max (r*max cap₀ 1) (max (max anchors.stemBudget (max (R+η) (R+η))) 2))^J
  refine ⟨radialMaterialJointFee n J r value fee,entry,he,hu,?_⟩
  intro H hH
  obtain ⟨maxμ,hμ,band⟩ := elect H hH
  refine ⟨maxμ,hμ,?_⟩
  intro blocks aux order grade enough centers width small μ hpμ cap F smoothF state lowCheck
    source lowPaid standard exponent used β u native σ current demand pair Fbar a ha i e point f₀
    y inner curvature N affine par z₀ sampled t P base window paid buy v one fits Z inside
  obtain ⟨rows,jets,frames⟩ :=
    band blocks aux order grade enough centers width small μ hpμ cap F smoothF state lowCheck
      source lowPaid standard exponent used a ha y inner curvature N affine par z₀ sampled
      met base P.window window paid v fits Z inside
  exact buy J price cap₀ hp.le gaussian hc.le (angles i) v one Z inside _ _ _ rows jets frames

#print axioms OriginalTerminalTemplates.Anchors.integral_first_joint_price

set_option maxHeartbeats 15000000 in
theorem OriginalTerminalTemplates.Anchors.integral_stage_joint_price
    (compact:∀ i l k,IsCompact (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3)
    (stage J:ℕ) (ord:1≤J) (L₀ a₀ μ R K limit η b value:ℝ)
    (hα:0<a₀)
    (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    ∃ cost:ℝ, ∃ entry>0, entry≤1 ∧
    ∀ (blocks:PhysicalTransferBlocks atlas) (aux:ℕ→TransferBlock) (order:ℕ),
    max 1 (J+513)+1≤order →
    ∀ (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1),
    ∀ F:M→Target,ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:stateᶠ) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers width (materialObservationBlocks blocks.block aux) g F μ L₀ a₀ lowCheck stage order state →
    PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) stage state →
    (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry →
    let β:=state.width*state.amplitude^(blocks.block stage).ε
    let u:=β*state.amplitude^(blockExponent stage/1024)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
    let σ:=(width:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g current σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (a:M),a∈rooms.centers → let i:=rooms.chart a
      let e:=native.chart i
      let point:=fun v:Model=>centers i+(width:ℝ) • v
      ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
      ∀ (N:NormalMeanChart Vg qFrame Fbar e σ),
      (∃ actual:Model→CriticalEmbedding.E qFrame→L[ℝ]Target,
        AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
        N.frame y=actual y ∧ ‖N.frame y‖≤1) →
      ∀ (par:PhysicalFeedbackParameters n stage) (z₀:ℝ), sampledFeedbackBand true par z₀ →
      let t:=b*Real.sqrt (state.amplitude^z₀)
      ∀ (P:MaterialHaarRoom (nativeRadialLaws (laws i)) (nativeRadialBodies (bodies i)) N y)
        (base:ℕ), P.window=Metric.ball y t → PurchasedNormalRowBounds N met base P.window t R K →
      (∀ (d₁ : ℕ) (price cap₀ : ℝ), 0 ≤ price → book.GaussianJets δ₁ 3 d₁ price →
              0 ≤ cap₀ → (∀ l : anchors.Label i true, let c := anchors.frozen l
                ∀ θ ∈ bodies i (c.haarSheet (registry:=book)) (c.haarArity (registry:=book)),
                ‖θ‖ ≤ cap₀) →
              ∀ (v : {s:ℝ // 0<s}), (v:ℝ) ≤ 1 →
              ∀ Z ⊆ P.window, ∀ A B C₁ : ℝ,
              WeightedJetBound d₁ v Z N.row A →
              WeightedJetBound d₁ v Z (fderiv ℝ N.row) B →
              WeightedJetBound d₁ v Z N.frame C₁ →
              P.JointCoefficientPrice d₁ v Z (radialMaterialJointFee n d₁ r value
                ((d₁.factorial:ℝ)*price*
                 (1+((d₁:ℝ)+1)*max (r*max cap₀ 1) (max (max anchors.stemBudget (max A B)) C₁))^d₁))) →
      ∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t → ∀ Z ⊆ P.window,
      P.JointCoefficientPrice J v Z cost := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,all⟩ := cash
  obtain ⟨price,hp,gaussian⟩ := all J
  obtain ⟨cap₀,hc,angles⟩ := anchors.angle_budget compact
  obtain ⟨entry,he,hu,elect⟩ := rooms.integral_stage_normal_prices (g:=g) (j₀:=j₀)
    (qFrame:=qFrame) stage J ord L₀ a₀ μ R K limit η b hα limitPos etaPos bPos
  let fee := (J.factorial:ℝ)*price*
    (1+((J:ℝ)+1)*max (r*max cap₀ 1) (max (max anchors.stemBudget (max (R+η) (R+η))) 2))^J
  refine ⟨radialMaterialJointFee n J r value fee,entry,he,hu,?_⟩
  intro blocks aux order enough centers width small F smoothF state lowCheck
    source standard exponent used β u native σ current demand pair Fbar a ha i e point
    y inner N affine par z₀ sampled t P base window paid buy v one fits Z inside
  obtain ⟨rows,jets,frames⟩ :=
    elect blocks aux order enough centers width small F smoothF state lowCheck
      source standard exponent used a ha y inner N affine par z₀ sampled
      met base P.window window paid v fits Z inside
  exact buy J price cap₀ hp.le gaussian hc.le (angles i) v one Z inside _ _ _ rows jets frames

#print axioms OriginalTerminalTemplates.Anchors.integral_stage_joint_price

set_option maxHeartbeats 15000000 in
/-- The ceiling is chosen before the cap table and before the failure
state. Its positive-stage branch consumes the actual finite exit bound. -/
theorem OriginalTerminalTemplates.Anchors.integral_positive_exit_prices
    (compact:∀ i l k,IsCompact (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3)
    (wanted:ℕ→ℕ) (orders:∀ k,1≤wanted k) (R K:ℕ→ℝ)
    (L₀ a₀ μ value:ℝ) (hα:0<a₀) :
    ∃ cost ceiling:ℕ→ℝ, (∀ k,0<ceiling k) ∧
    ∀ stage:ℕ, stage≠0 →
    let J:=wanted stage
    ∀ (blocks:PhysicalTransferBlocks atlas) (caps:ℕ→ℝ) (guard:ℝ) (hg:0<guard),
    caps stage≤ceiling stage →
    ∀ (aux:ℕ→TransferBlock) (order:ℕ), J+514≤order →
    ∀ (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1),
    ∀ F:M→Target,ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:stateᶠ) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers width (materialObservationBlocks blocks.block aux) g F μ L₀ a₀ lowCheck stage order state →
    PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) stage state →
    (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
    let β:=state.width*state.amplitude^(blocks.block stage).ε
    let u:=β*state.amplitude^(blockExponent stage/1024)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
    let σ:=(width:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g current σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (a:M),a∈rooms.centers → let i:=rooms.chart a
      let e:=native.chart i
      let point:=fun v:Model=>centers i+(width:ℝ) • v
      ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
      ∀ (N:NormalMeanChart Vg qFrame Fbar e σ),
      (∃ actual:Model→CriticalEmbedding.E qFrame→L[ℝ]Target,
        AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
        N.frame y=actual y ∧ ‖N.frame y‖≤1) →
      ∀ (par:PhysicalFeedbackParameters n stage) (loss:ℝ) (interpolation:Bool),
      materialWindowLoss interpolation par (blockExponent stage) loss →
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-loss)
      ∀ (P:MaterialHaarRoom (nativeRadialLaws (laws i)) (nativeRadialBodies (bodies i)) N y)
        (base:ℕ), P.window=Metric.ball y t → PurchasedNormalRowBounds N met base P.window t (R stage) (K stage) →
      (∀ (d₁ : ℕ) (price cap₀ : ℝ), 0 ≤ price → book.GaussianJets δ₁ 3 d₁ price →
              0 ≤ cap₀ → (∀ l : anchors.Label i true, let c := anchors.frozen l
                ∀ θ ∈ bodies i (c.haarSheet (registry:=book)) (c.haarArity (registry:=book)),
                ‖θ‖ ≤ cap₀) →
              ∀ (v : {s:ℝ // 0<s}), (v:ℝ) ≤ 1 →
              ∀ Z ⊆ P.window, ∀ A B C₁ : ℝ,
              WeightedJetBound d₁ v Z N.row A →
              WeightedJetBound d₁ v Z (fderiv ℝ N.row) B →
              WeightedJetBound d₁ v Z N.frame C₁ →
              P.JointCoefficientPrice d₁ v Z (radialMaterialJointFee n d₁ r value
                ((d₁.factorial:ℝ)*price*
                 (1+((d₁:ℝ)+1)*max (r*max cap₀ 1) (max (max anchors.stemBudget (max A B)) C₁))^d₁))) →
      ∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t → ∀ Z ⊆ P.window,
      P.JointCoefficientPrice J v Z (cost stage) := by
  classical
  have supply (k:ℕ) := anchors.integral_stage_joint_price (g:=g) (rooms:=rooms)
    compact cash k (wanted k) (orders k) L₀ a₀ μ (R k) (K k) 1 1 (1+32) value
    hα zero_lt_one zero_lt_one (by norm_num)
  let cost:=fun k=>(supply k).choose
  let ceiling:=fun k=>(supply k).choose_spec.choose
  refine ⟨cost,ceiling,fun k=>(supply k).choose_spec.choose_spec.1,?_⟩
  intro stage nonzero J blocks caps guard hg cap aux order enough centers width small F smoothF state lowCheck
    source standard exponent exit β u native σ current demand pair Fbar a ha i e point
    y inner N affine par loss interpolation sampled t P base window paid buy v one fits Z inside
  have below:state.amplitude≤ceiling stage:=exit.trans
    ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans ((min_le_left _ _).trans cap))
  have enrolled:=materialWindowLoss.band par (Or.inl (rfl:blockExponent stage=blockExponent stage)) sampled
  have usePrice:=(supply stage).choose_spec.choose_spec.2.2 blocks aux order (by omega)
    centers width small F smoothF state lowCheck source standard exponent below a ha y inner N affine
    par (blockExponent stage-2*par.β-2*loss) enrolled
  have size:(1+32:ℝ)*Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*loss))=t:=by
    rw [gaussian_flight_wavelength state.positive]
  try dsimp only at usePrice
  rw [size] at usePrice
  exact usePrice P base window paid buy v one fits Z inside

#print axioms OriginalTerminalTemplates.Anchors.integral_positive_exit_prices

set_option maxHeartbeats 15000000 in
/-- The first cap is chosen before the zeroth curvature. Paying it
through request zero keeps the actual installed amplitude. -/
theorem OriginalTerminalTemplates.Anchors.integral_initial_exit_price
    (compact:∀ i l k,IsCompact (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3)
    (m₀ J:ℕ) (ord:1≤J) (L₀ a₀ bill low R K limit η value:ℝ)
    (hα:0<a₀) (hb:0≤bill) (hl:0≤low) (hr:0≤R) (hk:0≤K)
    (limitPos:0<limit) (etaPos:0<η) :
    ∃ cost:ℝ, ∃ entry>0, entry≤1 ∧ ∀ H:ℝ,0≤H → ∃ maxμ>0,
    ∀ (blocks:PhysicalTransferBlocks atlas) (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard),
    (∀ k,0<request k) → request 0≤entry →
    ∀ (aux:ℕ→TransferBlock) (order:ℕ),
    (blocks.block 0).grade=m₀ → J+514≤order →
    ∀ (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1) (μ:ℝ),0<μ → μ≤maxμ →
    ∀ F:M→Target,ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:stateᶠ) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers width (materialObservationBlocks blocks.block aux) g F μ L₀ a₀ lowCheck 0 order state →
    ‖state.low atlas centers width‖≤low →
    PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) 0 state →
    (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
    let β:=state.width*state.amplitude^(blocks.block 0).ε
    let u:=β*state.amplitude^(blockExponent 0/1024)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
    let σ:=(width:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g current σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block 0).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (a:M),a∈rooms.centers → let i:=rooms.chart a
      let e:=native.chart i
      let point:=fun v:Model=>centers i+(width:ℝ) • v
      ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
      (∀ z∈atlas.observationSet (fun _=>centers i) width i, ∀ k≤J+513,
        ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (nativePosition (F ∘ ((atlas.chart i).symm:Model→M))
          (centers i) width) z‖≤bill+1+(if k=0 then H else 1)) →
      ∀ (N:NormalMeanChart Vg qFrame Fbar e σ),
      (∃ actual:Model→CriticalEmbedding.E qFrame→L[ℝ]Target,
        AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
        N.frame y=actual y ∧ ‖N.frame y‖≤1) →
      ∀ (par:PhysicalFeedbackParameters n 0) (loss:ℝ) (interpolation:Bool),
      materialWindowLoss interpolation par (blockExponent 0) loss →
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-loss)
      ∀ (P:MaterialHaarRoom (nativeRadialLaws (laws i)) (nativeRadialBodies (bodies i)) N y)
        (base:ℕ), P.window=Metric.ball y t → PurchasedNormalRowBounds N met base P.window t R K →
      (∀ (d₁ : ℕ) (price cap₀ : ℝ), 0 ≤ price → book.GaussianJets δ₁ 3 d₁ price →
              0 ≤ cap₀ → (∀ l : anchors.Label i true, let c := anchors.frozen l
                ∀ θ ∈ bodies i (c.haarSheet (registry:=book)) (c.haarArity (registry:=book)),
                ‖θ‖ ≤ cap₀) →
              ∀ (v : {s:ℝ // 0<s}), (v:ℝ) ≤ 1 →
              ∀ Z ⊆ P.window, ∀ A B C₁ : ℝ,
              WeightedJetBound d₁ v Z N.row A →
              WeightedJetBound d₁ v Z (fderiv ℝ N.row) B →
              WeightedJetBound d₁ v Z N.frame C₁ →
              P.JointCoefficientPrice d₁ v Z (radialMaterialJointFee n d₁ r value
                ((d₁.factorial:ℝ)*price*
                 (1+((d₁:ℝ)+1)*max (r*max cap₀ 1) (max (max anchors.stemBudget (max A B)) C₁))^d₁))) →
      ∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t → ∀ Z ⊆ P.window,
      P.JointCoefficientPrice J v Z cost := by
  obtain ⟨cost,entry,he,hu,elect⟩:=anchors.integral_first_joint_price (g:=g) (rooms:=rooms)
    compact cash m₀ J ord L₀ a₀ bill low R K limit η (1+32) value hα hb hl hr hk limitPos etaPos (by norm_num)
  refine ⟨cost,entry,he,hu,?_⟩
  intro H hH
  obtain ⟨maxμ,hμ,band⟩:=elect H hH
  refine ⟨maxμ,hμ,?_⟩
  intro blocks request guard hg positive initial aux order grade enough centers width small μ hpμ cap F smoothF state lowCheck
    source lowPaid standard exponent used β u native σ current demand pair Fbar a ha i e point
    y inner curvature N affine par loss interpolation sampled t P base window paid buy v one fits Z inside
  have below:state.amplitude≤entry:=used.trans
    ((installedQuarticAmplitude_spec atlas blocks request positive guard hg).2.2.trans
      ((finiteExitCap_le_uniform atlas blocks request guard hg 0).trans ((min_le_left _ _).trans initial)))
  have enrolled:=materialWindowLoss.band par (Or.inl (rfl:blockExponent 0=blockExponent 0)) sampled
  have usePrice:=band blocks aux order grade (by omega) centers width small μ hpμ cap F smoothF state lowCheck
    source lowPaid standard exponent below a ha y inner (fun z hz k hk=>curvature z hz k (by omega))
    N affine par (blockExponent 0-2*par.β-2*loss) enrolled
  have size:(1+32:ℝ)*Real.sqrt (state.amplitude^(blockExponent 0-2*par.β-2*loss))=t:=by
    rw [gaussian_flight_wavelength state.positive]
  try dsimp only at usePrice
  rw [size] at usePrice
  exact usePrice P base window paid buy v one fits Z inside

#print axioms OriginalTerminalTemplates.Anchors.integral_initial_exit_price

set_option maxHeartbeats 15000000 in
/-- Reprice the radial packet on the actual first window. Entry and cost
are independent of the later curvature H and the elected amplitude. -/
theorem OriginalTerminalTemplates.Anchors.integral_first_joint_price_and_rows
    (compact:∀ i l k,IsCompact (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3)
    (m₀ J:ℕ) (ord:1≤J) (L₀ a₀ bill low R K limit η b value:ℝ)
    (hα:0<a₀) (hb:0≤bill) (hl:0≤low) (hr:0≤R) (hk:0≤K)
    (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    ∃ cost:ℝ, ∃ entry>0, entry≤1 ∧ ∀ H:ℝ,0≤H → ∃ maxμ>0,
    ∀ (blocks:PhysicalTransferBlocks atlas) (aux:ℕ→TransferBlock) (order:ℕ),
    (blocks.block 0).grade=m₀ → max 1 (J+513)+1≤order →
    ∀ (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1) (μ:ℝ),0<μ → μ≤maxμ →
    ∀ F:M→Target,ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:stateᶠ) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers width (materialObservationBlocks blocks.block aux) g F μ L₀ a₀ lowCheck 0 order state →
    ‖state.low atlas centers width‖≤low →
    PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) 0 state →
    (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤entry →
    let β:=state.width*state.amplitude^(blocks.block 0).ε
    let u:=β*state.amplitude^(blockExponent 0/1024)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
    let σ:=(width:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g current σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block 0).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (a:M),a∈rooms.centers → let i:=rooms.chart a
      let e:=native.chart i
      let point:=fun v:Model=>centers i+(width:ℝ) • v
      let f₀:=nativePosition (F ∘ ((atlas.chart i).symm:Model→M)) (centers i) width
      ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
      (∀ z∈atlas.observationSet centers width i,
        ∀ k≤max 1 (J+513),‖μ⁻¹ • iteratedFDeriv ℝ (k+2) f₀ z‖≤bill+1+(if k=0 then H else 1)) →
      ∀ (N:NormalMeanChart Vg qFrame Fbar e σ),
      (∃ actual:Model→CriticalEmbedding.E qFrame→L[ℝ]Target,
        AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
        N.frame y=actual y ∧ ‖N.frame y‖≤1) →
      ∀ (par:PhysicalFeedbackParameters n 0) (z₀:ℝ), sampledFeedbackBand true par z₀ →
      let t:=b*Real.sqrt (state.amplitude^z₀)
      ∀ (P:MaterialHaarRoom (nativeRadialLaws (laws i)) (nativeRadialBodies (bodies i)) N y)
        (base:ℕ), P.window=Metric.ball y t → PurchasedNormalRowBounds N met base P.window t R K →
      (∀ (d₁ : ℕ) (price cap₀ : ℝ), 0 ≤ price → book.GaussianJets δ₁ 3 d₁ price →
              0 ≤ cap₀ → (∀ l : anchors.Label i true, let c := anchors.frozen l
                ∀ θ ∈ bodies i (c.haarSheet (registry:=book)) (c.haarArity (registry:=book)),
                ‖θ‖ ≤ cap₀) →
              ∀ (v : {s:ℝ // 0<s}), (v:ℝ) ≤ 1 →
              ∀ Z ⊆ P.window, ∀ A B C₁ : ℝ,
              WeightedJetBound d₁ v Z N.row A →
              WeightedJetBound d₁ v Z (fderiv ℝ N.row) B →
              WeightedJetBound d₁ v Z N.frame C₁ →
              P.JointCoefficientPrice d₁ v Z (radialMaterialJointFee n d₁ r value
                ((d₁.factorial:ℝ)*price*
                 (1+((d₁:ℝ)+1)*max (r*max cap₀ 1) (max (max anchors.stemBudget (max A B)) C₁))^d₁))) →
      ∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t → ∀ Z ⊆ P.window,
      P.JointCoefficientPrice J v Z cost ∧
      WeightedJetBound J v Z N.row (R+η) ∧
      WeightedJetBound J v Z (fderiv ℝ N.row) (R+η) ∧ WeightedJetBound J v Z N.frame 2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,all⟩ := cash
  obtain ⟨price,hp,gaussian⟩ := all J
  obtain ⟨cap₀,hc,angles⟩ := anchors.angle_budget compact
  obtain ⟨entry,he,hu,elect⟩ := rooms.integral_first_normal_prices (g:=g) (j₀:=j₀)
    (qFrame:=qFrame) m₀ J ord L₀ a₀ bill low R K limit η b hα hb hl hr hk limitPos etaPos bPos
  let fee := (J.factorial:ℝ)*price*
    (1+((J:ℝ)+1)*max (r*max cap₀ 1) (max (max anchors.stemBudget (max (R+η) (R+η))) 2))^J
  refine ⟨radialMaterialJointFee n J r value fee,entry,he,hu,?_⟩
  intro H hH
  obtain ⟨maxμ,hμ,band⟩ := elect H hH
  refine ⟨maxμ,hμ,?_⟩
  intro blocks aux order grade enough centers width small μ hpμ cap F smoothF state lowCheck
    source lowPaid standard exponent used β u native σ current demand pair Fbar a ha i e point f₀
    y inner curvature N affine par z₀ sampled t P base window paid buy v one fits Z inside
  obtain ⟨rows,jets,frames⟩ :=
    band blocks aux order grade enough centers width small μ hpμ cap F smoothF state lowCheck
      source lowPaid standard exponent used a ha y inner curvature N affine par z₀ sampled
      met base P.window window paid v fits Z inside
  exact ⟨buy J price cap₀ hp.le gaussian hc.le (angles i) v one Z inside _ _ _ rows jets frames,rows,jets,frames⟩

#print axioms OriginalTerminalTemplates.Anchors.integral_first_joint_price_and_rows

set_option maxHeartbeats 15000000 in
theorem OriginalTerminalTemplates.Anchors.integral_stage_joint_price_and_rows
    (compact:∀ i l k,IsCompact (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3)
    (stage J:ℕ) (ord:1≤J) (L₀ a₀ μ R K limit η b value:ℝ)
    (hα:0<a₀)
    (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    ∃ cost:ℝ, ∃ entry>0, entry≤1 ∧
    ∀ (blocks:PhysicalTransferBlocks atlas) (aux:ℕ→TransferBlock) (order:ℕ),
    max 1 (J+513)+1≤order →
    ∀ (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1),
    ∀ F:M→Target,ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:stateᶠ) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers width (materialObservationBlocks blocks.block aux) g F μ L₀ a₀ lowCheck stage order state →
    PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) stage state →
    (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry →
    let β:=state.width*state.amplitude^(blocks.block stage).ε
    let u:=β*state.amplitude^(blockExponent stage/1024)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
    let σ:=(width:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g current σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (a:M),a∈rooms.centers → let i:=rooms.chart a
      let e:=native.chart i
      let point:=fun v:Model=>centers i+(width:ℝ) • v
      ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
      ∀ (N:NormalMeanChart Vg qFrame Fbar e σ),
      (∃ actual:Model→CriticalEmbedding.E qFrame→L[ℝ]Target,
        AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
        N.frame y=actual y ∧ ‖N.frame y‖≤1) →
      ∀ (par:PhysicalFeedbackParameters n stage) (z₀:ℝ), sampledFeedbackBand true par z₀ →
      let t:=b*Real.sqrt (state.amplitude^z₀)
      ∀ (P:MaterialHaarRoom (nativeRadialLaws (laws i)) (nativeRadialBodies (bodies i)) N y)
        (base:ℕ), P.window=Metric.ball y t → PurchasedNormalRowBounds N met base P.window t R K →
      (∀ (d₁ : ℕ) (price cap₀ : ℝ), 0 ≤ price → book.GaussianJets δ₁ 3 d₁ price →
              0 ≤ cap₀ → (∀ l : anchors.Label i true, let c := anchors.frozen l
                ∀ θ ∈ bodies i (c.haarSheet (registry:=book)) (c.haarArity (registry:=book)),
                ‖θ‖ ≤ cap₀) →
              ∀ (v : {s:ℝ // 0<s}), (v:ℝ) ≤ 1 →
              ∀ Z ⊆ P.window, ∀ A B C₁ : ℝ,
              WeightedJetBound d₁ v Z N.row A →
              WeightedJetBound d₁ v Z (fderiv ℝ N.row) B →
              WeightedJetBound d₁ v Z N.frame C₁ →
              P.JointCoefficientPrice d₁ v Z (radialMaterialJointFee n d₁ r value
                ((d₁.factorial:ℝ)*price*
                 (1+((d₁:ℝ)+1)*max (r*max cap₀ 1) (max (max anchors.stemBudget (max A B)) C₁))^d₁))) →
      ∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t → ∀ Z ⊆ P.window,
      P.JointCoefficientPrice J v Z cost ∧
      WeightedJetBound J v Z N.row (R+η) ∧
      WeightedJetBound J v Z (fderiv ℝ N.row) (R+η) ∧ WeightedJetBound J v Z N.frame 2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,all⟩ := cash
  obtain ⟨price,hp,gaussian⟩ := all J
  obtain ⟨cap₀,hc,angles⟩ := anchors.angle_budget compact
  obtain ⟨entry,he,hu,elect⟩ := rooms.integral_stage_normal_prices (g:=g) (j₀:=j₀)
    (qFrame:=qFrame) stage J ord L₀ a₀ μ R K limit η b hα limitPos etaPos bPos
  let fee := (J.factorial:ℝ)*price*
    (1+((J:ℝ)+1)*max (r*max cap₀ 1) (max (max anchors.stemBudget (max (R+η) (R+η))) 2))^J
  refine ⟨radialMaterialJointFee n J r value fee,entry,he,hu,?_⟩
  intro blocks aux order enough centers width small F smoothF state lowCheck
    source standard exponent used β u native σ current demand pair Fbar a ha i e point
    y inner N affine par z₀ sampled t P base window paid buy v one fits Z inside
  obtain ⟨rows,jets,frames⟩ :=
    elect blocks aux order enough centers width small F smoothF state lowCheck
      source standard exponent used a ha y inner N affine par z₀ sampled
      met base P.window window paid v fits Z inside
  exact ⟨buy J price cap₀ hp.le gaussian hc.le (angles i) v one Z inside _ _ _ rows jets frames,rows,jets,frames⟩

#print axioms OriginalTerminalTemplates.Anchors.integral_stage_joint_price_and_rows

set_option maxHeartbeats 15000000 in
/-- The ceiling is chosen before the cap table and before the failure
state. Its positive-stage branch consumes the actual finite exit bound. -/
theorem OriginalTerminalTemplates.Anchors.integral_positive_exit_prices_and_rows
    (compact:∀ i l k,IsCompact (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3)
    (wanted:ℕ→ℕ) (orders:∀ k,1≤wanted k) (R K:ℕ→ℝ)
    (L₀ a₀ μ value:ℝ) (hα:0<a₀) :
    ∃ cost ceiling:ℕ→ℝ, (∀ k,0<ceiling k) ∧
    ∀ stage:ℕ, stage≠0 →
    let J:=wanted stage
    ∀ (blocks:PhysicalTransferBlocks atlas) (caps:ℕ→ℝ) (guard:ℝ) (hg:0<guard),
    caps stage≤ceiling stage →
    ∀ (aux:ℕ→TransferBlock) (order:ℕ), J+514≤order →
    ∀ (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1),
    ∀ F:M→Target,ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:stateᶠ) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers width (materialObservationBlocks blocks.block aux) g F μ L₀ a₀ lowCheck stage order state →
    PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) stage state →
    (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
    let β:=state.width*state.amplitude^(blocks.block stage).ε
    let u:=β*state.amplitude^(blockExponent stage/1024)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
    let σ:=(width:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g current σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (a:M),a∈rooms.centers → let i:=rooms.chart a
      let e:=native.chart i
      let point:=fun v:Model=>centers i+(width:ℝ) • v
      ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
      ∀ (N:NormalMeanChart Vg qFrame Fbar e σ),
      (∃ actual:Model→CriticalEmbedding.E qFrame→L[ℝ]Target,
        AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
        N.frame y=actual y ∧ ‖N.frame y‖≤1) →
      ∀ (par:PhysicalFeedbackParameters n stage) (loss:ℝ) (interpolation:Bool),
      materialWindowLoss interpolation par (blockExponent stage) loss →
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-loss)
      ∀ (P:MaterialHaarRoom (nativeRadialLaws (laws i)) (nativeRadialBodies (bodies i)) N y)
        (base:ℕ), P.window=Metric.ball y t → PurchasedNormalRowBounds N met base P.window t (R stage) (K stage) →
      (∀ (d₁ : ℕ) (price cap₀ : ℝ), 0 ≤ price → book.GaussianJets δ₁ 3 d₁ price →
              0 ≤ cap₀ → (∀ l : anchors.Label i true, let c := anchors.frozen l
                ∀ θ ∈ bodies i (c.haarSheet (registry:=book)) (c.haarArity (registry:=book)),
                ‖θ‖ ≤ cap₀) →
              ∀ (v : {s:ℝ // 0<s}), (v:ℝ) ≤ 1 →
              ∀ Z ⊆ P.window, ∀ A B C₁ : ℝ,
              WeightedJetBound d₁ v Z N.row A →
              WeightedJetBound d₁ v Z (fderiv ℝ N.row) B →
              WeightedJetBound d₁ v Z N.frame C₁ →
              P.JointCoefficientPrice d₁ v Z (radialMaterialJointFee n d₁ r value
                ((d₁.factorial:ℝ)*price*
                 (1+((d₁:ℝ)+1)*max (r*max cap₀ 1) (max (max anchors.stemBudget (max A B)) C₁))^d₁))) →
      ∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t → ∀ Z ⊆ P.window,
      P.JointCoefficientPrice J v Z (cost stage) ∧
      WeightedJetBound J v Z N.row (R stage+1) ∧
      WeightedJetBound J v Z (fderiv ℝ N.row) (R stage+1) ∧ WeightedJetBound J v Z N.frame 2 := by
  classical
  have supply (k:ℕ) := anchors.integral_stage_joint_price_and_rows (g:=g) (rooms:=rooms)
    compact cash k (wanted k) (orders k) L₀ a₀ μ (R k) (K k) 1 1 (1+32) value
    hα zero_lt_one zero_lt_one (by norm_num)
  let cost:=fun k=>(supply k).choose
  let ceiling:=fun k=>(supply k).choose_spec.choose
  refine ⟨cost,ceiling,fun k=>(supply k).choose_spec.choose_spec.1,?_⟩
  intro stage nonzero J blocks caps guard hg cap aux order enough centers width small F smoothF state lowCheck
    source standard exponent exit β u native σ current demand pair Fbar a ha i e point
    y inner N affine par loss interpolation sampled t P base window paid buy v one fits Z inside
  have below:state.amplitude≤ceiling stage:=exit.trans
    ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans ((min_le_left _ _).trans cap))
  have enrolled:=materialWindowLoss.band par (Or.inl (rfl:blockExponent stage=blockExponent stage)) sampled
  have usePrice:=(supply stage).choose_spec.choose_spec.2.2 blocks aux order (by omega)
    centers width small F smoothF state lowCheck source standard exponent below a ha y inner N affine
    par (blockExponent stage-2*par.β-2*loss) enrolled
  have size:(1+32:ℝ)*Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*loss))=t:=by
    rw [gaussian_flight_wavelength state.positive]
  try dsimp only at usePrice
  rw [size] at usePrice
  exact usePrice P base window paid buy v one fits Z inside

#print axioms OriginalTerminalTemplates.Anchors.integral_positive_exit_prices_and_rows

set_option maxHeartbeats 15000000 in
/-- The first cap is chosen before the zeroth curvature. Paying it
through request zero keeps the actual installed amplitude. -/
theorem OriginalTerminalTemplates.Anchors.integral_initial_exit_price_and_rows
    (compact:∀ i l k,IsCompact (bodies i l k))
    (cash:anchors.PrepaidGaussianBounds 3)
    (m₀ J:ℕ) (ord:1≤J) (L₀ a₀ bill low R K limit η value:ℝ)
    (hα:0<a₀) (hb:0≤bill) (hl:0≤low) (hr:0≤R) (hk:0≤K)
    (limitPos:0<limit) (etaPos:0<η) :
    ∃ cost:ℝ, ∃ entry>0, entry≤1 ∧ ∀ H:ℝ,0≤H → ∃ maxμ>0,
    ∀ (blocks:PhysicalTransferBlocks atlas) (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard),
    (∀ k,0<request k) → request 0≤entry →
    ∀ (aux:ℕ→TransferBlock) (order:ℕ),
    (blocks.block 0).grade=m₀ → J+514≤order →
    ∀ (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1) (μ:ℝ),0<μ → μ≤maxμ →
    ∀ F:M→Target,ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:stateᶠ) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers width (materialObservationBlocks blocks.block aux) g F μ L₀ a₀ lowCheck 0 order state →
    ‖state.low atlas centers width‖≤low →
    PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) 0 state →
    (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
    let β:=state.width*state.amplitude^(blocks.block 0).ε
    let u:=β*state.amplitude^(blockExponent 0/1024)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
    let σ:=(width:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g current σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block 0).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (a:M),a∈rooms.centers → let i:=rooms.chart a
      let e:=native.chart i
      let point:=fun v:Model=>centers i+(width:ℝ) • v
      ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
      (∀ z∈atlas.observationSet (fun _=>centers i) width i, ∀ k≤J+513,
        ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (nativePosition (F ∘ ((atlas.chart i).symm:Model→M))
          (centers i) width) z‖≤bill+1+(if k=0 then H else 1)) →
      ∀ (N:NormalMeanChart Vg qFrame Fbar e σ),
      (∃ actual:Model→CriticalEmbedding.E qFrame→L[ℝ]Target,
        AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
        N.frame y=actual y ∧ ‖N.frame y‖≤1) →
      ∀ (par:PhysicalFeedbackParameters n 0) (loss:ℝ) (interpolation:Bool),
      materialWindowLoss interpolation par (blockExponent 0) loss →
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent 0/2-par.β-loss)
      ∀ (P:MaterialHaarRoom (nativeRadialLaws (laws i)) (nativeRadialBodies (bodies i)) N y)
        (base:ℕ), P.window=Metric.ball y t → PurchasedNormalRowBounds N met base P.window t R K →
      (∀ (d₁ : ℕ) (price cap₀ : ℝ), 0 ≤ price → book.GaussianJets δ₁ 3 d₁ price →
              0 ≤ cap₀ → (∀ l : anchors.Label i true, let c := anchors.frozen l
                ∀ θ ∈ bodies i (c.haarSheet (registry:=book)) (c.haarArity (registry:=book)),
                ‖θ‖ ≤ cap₀) →
              ∀ (v : {s:ℝ // 0<s}), (v:ℝ) ≤ 1 →
              ∀ Z ⊆ P.window, ∀ A B C₁ : ℝ,
              WeightedJetBound d₁ v Z N.row A →
              WeightedJetBound d₁ v Z (fderiv ℝ N.row) B →
              WeightedJetBound d₁ v Z N.frame C₁ →
              P.JointCoefficientPrice d₁ v Z (radialMaterialJointFee n d₁ r value
                ((d₁.factorial:ℝ)*price*
                 (1+((d₁:ℝ)+1)*max (r*max cap₀ 1) (max (max anchors.stemBudget (max A B)) C₁))^d₁))) →
      ∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t → ∀ Z ⊆ P.window,
      P.JointCoefficientPrice J v Z cost ∧
      WeightedJetBound J v Z N.row (R+η) ∧
      WeightedJetBound J v Z (fderiv ℝ N.row) (R+η) ∧ WeightedJetBound J v Z N.frame 2 := by
  obtain ⟨cost,entry,he,hu,elect⟩:=anchors.integral_first_joint_price_and_rows (g:=g) (rooms:=rooms)
    compact cash m₀ J ord L₀ a₀ bill low R K limit η (1+32) value hα hb hl hr hk limitPos etaPos (by norm_num)
  refine ⟨cost,entry,he,hu,?_⟩
  intro H hH
  obtain ⟨maxμ,hμ,band⟩:=elect H hH
  refine ⟨maxμ,hμ,?_⟩
  intro blocks request guard hg positive initial aux order grade enough centers width small μ hpμ cap F smoothF state lowCheck
    source lowPaid standard exponent used β u native σ current demand pair Fbar a ha i e point
    y inner curvature N affine par loss interpolation sampled t P base window paid buy v one fits Z inside
  have below:state.amplitude≤entry:=used.trans
    ((installedQuarticAmplitude_spec atlas blocks request positive guard hg).2.2.trans
      ((finiteExitCap_le_uniform atlas blocks request guard hg 0).trans ((min_le_left _ _).trans initial)))
  have enrolled:=materialWindowLoss.band par (Or.inl (rfl:blockExponent 0=blockExponent 0)) sampled
  have usePrice:=band blocks aux order grade (by omega) centers width small μ hpμ cap F smoothF state lowCheck
    source lowPaid standard exponent below a ha y inner (fun z hz k hk=>curvature z hz k (by omega))
    N affine par (blockExponent 0-2*par.β-2*loss) enrolled
  have size:(1+32:ℝ)*Real.sqrt (state.amplitude^(blockExponent 0-2*par.β-2*loss))=t:=by
    rw [gaussian_flight_wavelength state.positive]
  try dsimp only at usePrice
  rw [size] at usePrice
  exact usePrice P base window paid buy v one fits Z inside

#print axioms OriginalTerminalTemplates.Anchors.integral_initial_exit_price_and_rows
end


theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_radial_densities_with_row_prices
    (keepRows : Bool) (rowCost inverseCost : ℕ→ℝ)
    (grades:PaidMaterialGrades n) (interpolation:Bool) (angularAt:ℕ→ℝ→ℝ)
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
    (run:quote.QuarticStagesSelectingWithRowPrices (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost)
      (useAngle:=fun j h test=>test (angularAt j h)) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤quote.initialRadialDensityEntry geometry (parAt 0) →
    quote.RadialDensityStagesWithRowPrices (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost) (grades:=grades) (angularAt:=angularAt)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  exact quote.all_reached_radial_densities_with_row_prices_witness_mode (keepWitnesses:=false)
    (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth)
    (blocks:=blocks) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds)
    (fund:=fund) (cap:=cap) (τ:=τ) (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost)
    (grades:=grades) (interpolation:=interpolation) (angularAt:=angularAt) (tol:=tol) (physical:=physical)
    (γ:=γ) (scalar:=scalar)
    charts compact isHaar smoothFout geometry cover L α₀ guard hg request starts slopePos slopeOne parAt
    lossAt wide sampled comparison velocity ordinary run

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_radial_densities_with_row_prices_and_witnesses
    (keepRows : Bool) (rowCost inverseCost : ℕ→ℝ)
    (grades:PaidMaterialGrades n) (interpolation:Bool) (angularAt:ℕ→ℝ→ℝ)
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
    (run:quote.QuarticStagesSelectingWithRowPrices (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost)
      (useAngle:=fun j h test=>test (angularAt j h)) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤quote.initialRadialDensityEntry geometry (parAt 0) →
    quote.RadialDensityStagesWithRowPricesAndWitnesses (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost) (grades:=grades) (angularAt:=angularAt)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  exact quote.all_reached_radial_densities_with_row_prices_witness_mode (keepWitnesses:=true)
    (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth)
    (blocks:=blocks) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds)
    (fund:=fund) (cap:=cap) (τ:=τ) (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost)
    (grades:=grades) (interpolation:=interpolation) (angularAt:=angularAt) (tol:=tol) (physical:=physical)
    (γ:=γ) (scalar:=scalar)
    charts compact isHaar smoothFout geometry cover L α₀ guard hg request starts slopePos slopeOne parAt
    lossAt wide sampled comparison velocity ordinary run

#print axioms OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_radial_densities_with_row_prices_and_witnesses

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_radial_densities
    (grades:PaidMaterialGrades n) (interpolation:Bool) (angularAt:ℕ→ℝ→ℝ)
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
    (run:quote.QuarticStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (grades:=grades) (interpolation:=interpolation) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤quote.initialRadialDensityEntry geometry (parAt 0) →
    quote.RadialDensityStagesWithOrders (grades:=grades) (angularAt:=angularAt)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt := by
  exact quote.all_reached_radial_densities_with_row_prices (keepRows:=false) (rowCost:=fun _=>0) (inverseCost:=fun _=>0)
    (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    (grades:=grades) (interpolation:=interpolation) (angularAt:=angularAt) (tol:=tol) (physical:=physical)
    (γ:=γ) (scalar:=scalar) (charts:=charts) (compact:=compact) (isHaar:=isHaar) (smoothFout:=smoothFout)
    (geometry:=geometry) (cover:=cover) (L:=L) (α₀:=α₀) (guard:=guard) (hg:=hg) (request:=request)
    (starts:=starts) (slopePos:=slopePos) (slopeOne:=slopeOne) (parAt:=parAt) (lossAt:=lossAt)
    (wide:=wide) (sampled:=sampled) (comparison:=comparison) (velocity:=velocity) (ordinary:=ordinary)
    (run:=run)

end FirstReachedDensity
end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
