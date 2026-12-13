import CriticalEmbedding.Coefficients.Shape.RadialDensity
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

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_radial_density_windows_with_row_prices_witness_mode (keepWitnesses : Bool)
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (σangle:ℕ→ℝ) (nonnegative:∀stage,0≤σangle stage)
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg≤quote.initialRadialDensityEntry geometry (parAt 0))
    (source:quote.QuarticWindowsWithRowPrices (keepRows:=true) (sampleAll:=true) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      32 request pos guard hg L α₀ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.RadialDensityWindowsWithRowPricesWitnessMode (keepWitnesses:=keepWitnesses) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      geometry parAt (fun j h=>r*h^(σangle j)) μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain ⟨chosen,last,hLast,serve⟩:=source
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,applyStages⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,?_⟩
  let angularAt:=fun k (h:ℝ)=>r*h^(σangle k)
  have radiusPos:0<r:=δpos.trans_le δsmall
  have amplitudeOne:installedQuarticAmplitude atlas blocks request guard hg<1:=
    (installedQuarticAmplitude_spec atlas blocks request pos guard hg).2.1
  have allowed (k:ℕ) (h:ℝ) (hp:0<h) (used:h≤installedQuarticAmplitude atlas blocks request guard hg) :
      angularAt k h∈Ioc 0 r:=
    ⟨mul_pos radiusPos (Real.rpow_pos_of_pos hp _),mul_le_of_le_one_right radiusPos.le
      (Real.rpow_le_one hp.le (used.trans amplitudeOne.le) (nonnegative k))⟩
  obtain ⟨rowCost,inverseCost,firstRow,firstInverse,stagesWithRows⟩ :=
    applyStages (fun _=>32) (by intro; norm_num) rfl
  refine ⟨rowCost,inverseCost,firstRow,firstInverse,?_⟩
  have selected:=
    OriginalTerminalTemplates.Anchors.WeakMaterialQuote.row_prices_at_angular_radius
      (rowCost:=rowCost) (inverseCost:=inverseCost)
      (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors)
      (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=pl) (seed:=seed) (doors:=doors₁) (spray:=spray) (q:=q) (seeds:=chosen)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap₁)
      (τ:=τ) (blocks:=blocks) quote heightOk.1 request guard hg starts L α₀ (fun _=>32)
      stagesWithRows angularAt allowed
  exact quote.all_reached_radial_densities_with_row_prices_witness_mode (keepWitnesses:=keepWitnesses) (keepRows:=true) (rowCost:=rowCost) (inverseCost:=inverseCost) (grades:=PaidMaterialGrades.fixedFlight n)
    (interpolation:=true) (angularAt:=angularAt) (anchors:=anchors)
    (hh:=hh) (place:=pl) (seed:=seed) (doors:=doors₁) (spray:=spray) (q:=q)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
    (A:=A) (price:=price) (η:=η) (u:=u)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (seeds:=chosen) (U:=U)
    (fund:=fund) (cap:=cap₁) (τ:=τ) (names:=names) (rooms:=rooms) (blocks:=blocks)
    (width:=ws) (pulseWidth:=p) (terminalWidth:=e) charts compact isHaar heightOk.1 geometry cover
    L α₀ guard hg request starts μpos μone parAt (fun k=>blockExponent k/640-(parAt k).β)
    (fun k=>(physical_fixed_flight_loss (parAt k)).1) (fun k=>(physical_fixed_flight_loss (parAt k)).2.1)
    comparison velocity ordinary selected entryPaid

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_radial_density_windows_with_row_prices
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (σangle:ℕ→ℝ) (nonnegative:∀stage,0≤σangle stage)
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg≤quote.initialRadialDensityEntry geometry (parAt 0))
    (source:quote.QuarticWindowsWithRowPrices (keepRows:=true) (sampleAll:=true) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      32 request pos guard hg L α₀ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.RadialDensityWindowsWithRowPrices (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      geometry parAt (fun j h=>r*h^(σangle j)) μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  exact quote.fixed_radial_density_windows_with_row_prices_witness_mode (keepWitnesses:=false)
    (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
    (charge:=charge) (fund:=fund) (τ:=τ)
    charts compact isHaar geometry cover parAt σangle nonnegative μpos μone request pos guard hg L α₀ axis
    initialCost shapeOrder paidGrade upper lower stages column bill hist fees comparison velocity ordinary
    entryPaid source

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_radial_density_windows
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (σangle:ℕ→ℝ) (nonnegative:∀stage,0≤σangle stage)
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg≤quote.initialRadialDensityEntry geometry (parAt 0))
    (source:quote.QuarticWindowsWithOrders (sampleAll:=true) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      32 request pos guard hg L α₀ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.RadialDensityWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      geometry parAt (fun j h=>r*h^(σangle j)) μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain ⟨chosen,last,hLast,serve⟩:=source
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,applyStages⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,?_⟩
  let angularAt:=fun k (h:ℝ)=>r*h^(σangle k)
  have radiusPos:0<r:=δpos.trans_le δsmall
  have amplitudeOne:installedQuarticAmplitude atlas blocks request guard hg<1:=
    (installedQuarticAmplitude_spec atlas blocks request pos guard hg).2.1
  have allowed (k:ℕ) (h:ℝ) (hp:0<h) (used:h≤installedQuarticAmplitude atlas blocks request guard hg) :
      angularAt k h∈Ioc 0 r:=
    ⟨mul_pos radiusPos (Real.rpow_pos_of_pos hp _),mul_le_of_le_one_right radiusPos.le
      (Real.rpow_le_one hp.le (used.trans amplitudeOne.le) (nonnegative k))⟩
  have selected:=
    OriginalTerminalTemplates.Anchors.WeakMaterialQuote.FixedMomentQuarticStagesWithOrders.at_angular_radius
      (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors)
      (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=pl) (seed:=seed) (doors:=doors₁) (spray:=spray) (q:=q) (seeds:=chosen)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap₁)
      (τ:=τ) (blocks:=blocks) quote heightOk.1 request guard hg starts L α₀ (fun _=>32)
      (applyStages (fun _=>32) (by intro; norm_num) rfl) angularAt allowed
  exact quote.all_reached_radial_densities (grades:=PaidMaterialGrades.fixedFlight n)
    (interpolation:=true) (angularAt:=angularAt) (anchors:=anchors)
    (hh:=hh) (place:=pl) (seed:=seed) (doors:=doors₁) (spray:=spray) (q:=q)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
    (A:=A) (price:=price) (η:=η) (u:=u)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (seeds:=chosen) (U:=U)
    (fund:=fund) (cap:=cap₁) (τ:=τ) (names:=names) (rooms:=rooms) (blocks:=blocks)
    (width:=ws) (pulseWidth:=p) (terminalWidth:=e) charts compact isHaar heightOk.1 geometry cover
    L α₀ guard hg request starts μpos μone parAt (fun k=>blockExponent k/640-(parAt k).β)
    (fun k=>(physical_fixed_flight_loss (parAt k)).1) (fun k=>(physical_fixed_flight_loss (parAt k)).2.1)
    comparison velocity ordinary selected entryPaid

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_windows_with_positive_caps_and_row_prices_witness_mode (keepWitnesses : Bool)
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (pay:ℕ→ℝ→ℝ→ℝ→ℝ→Prop)
    (purchase:∀k:ℕ,∀slow joint eps:ℝ,0<eps→∃entry>0,∀h:ℝ,0<h→h≤entry→pay k slow joint eps h)
    (windows:quote.RadialDensityWindowsWithRowPricesWitnessMode (keepWitnesses:=keepWitnesses) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      geometry parAt angularAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees) :
    quote.RadialDensityWindowsWithRowPricesWitnessMode (keepWitnesses:=keepWitnesses) (positiveCost:=some pay) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      geometry parAt angularAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  classical
  obtain ⟨chosen,last,hLast,serve⟩:=windows
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,rowCost,inverseCost,firstRow,firstInverse,slow,joint,zero,stagesAt⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,rowCost,inverseCost,firstRow,firstInverse,slow,joint,zero,?_⟩
  intro ceiling hceiling
  choose entry hentry consume using fun k=>purchase k (slow k) (joint k) (ceiling k) (hceiling k)
  let newCap:=fun k=>min (ceiling k) (entry k)
  obtain ⟨slot,member,perCenter⟩:=stagesAt newCap (fun k=>lt_min (hceiling k) (hentry k))
  refine ⟨slot,member,?_⟩
  intro center
  obtain ⟨one,caps,below,initial,fixed,late,table,points⟩:=perCenter center
  refine ⟨one,caps,below,initial,fixed,?_,table,points⟩
  intro k notZero
  have hc:caps k≤min (ceiling k) (entry k):=late k notZero
  refine ⟨hc.trans (min_le_left _ _),?_⟩
  intro h positive exit
  exact consume k h positive (exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg k).trans
    ((min_le_left _ _).trans (hc.trans (min_le_right _ _)))))

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityRunWithJointPrices (earlyCost lateCost:ℝ) (keepWitnesses : Bool)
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
      InstalledReferenceCurvatureAt (hh:=hh) (place:=pl) (seed:=seed) (spray:=spray) (q:=q)
        (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
        (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=runDoors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) shapeOrder earlyCost lateCost ∧
        ∃ rowCost inverseCost : ℕ→ℝ,
          rowCost 0=max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0=quote.K ∧
          quote.RadialDensityStagesWithJointPrices (keepWitnesses:=keepWitnesses) (keepRows:=true) (rowCost:=rowCost) (inverseCost:=inverseCost)
            (positiveCost:=positiveCost) (grades:=PaidMaterialGrades.fixedFlight n) (angularAt:=angularAt) (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth)
          (terminalWidth:=terminalWidth) (hh:=hh) (place:=pl) (seed:=seed) (doors:=runDoors)
          (spray:=spray) (q:=q) (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule)
          (strength:=strength) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (names:=names) (rooms:=rooms) (blocks:=blocks)
          installedHeight.1 geometry requestCaps guard positive μpos μone parAt (fun k=>blockExponent k/640-(parAt k).β)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityWindowsWithJointPrices (earlyCost lateCost:ℝ) (keepWitnesses : Bool)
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
          quote.RadialDensityRunWithJointPrices (earlyCost:=earlyCost) (lateCost:=lateCost) (keepWitnesses:=keepWitnesses) (positiveCost:=positiveCost) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
        (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl) (chosenSeeds:=seeds₁)
        (charge:=charge) (fund:=fund) (τ:=τ) (width:=widths) (pulseWidth:=p) (terminalWidth:=e)
            geometry parAt angularAt μpos μone requestCaps initialCaps guard positive
            L α₀ shapeOrder paidGrade fixedCost history componentCaps

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.fixed_radial_density_windows_with_joint_prices (earlyCost lateCost:ℝ) (keepWitnesses : Bool)
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k)) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (geometry:MixedPriceGeometry atlas) (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (σangle:ℕ→ℝ) (nonnegative:∀stage,0≤σangle stage)
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (comparison velocity:ℕ→ℝ≥0) (ordinary:ObservedQuarticBlockPrices blocks comparison velocity)
    (entryPaid:installedQuarticAmplitude atlas blocks request guard hg≤quote.initialRadialDensityEntry geometry (parAt 0))
    (source:quote.QuarticWindowsWithJointPrices (earlyCost:=earlyCost) (lateCost:=lateCost) (sampleAll:=true) (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      32 request pos guard hg L α₀ axis initialCost shapeOrder paidGrade upper lower stages column bill hist fees) :
    quote.RadialDensityWindowsWithJointPrices (earlyCost:=earlyCost) (lateCost:=lateCost) (keepWitnesses:=keepWitnesses) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      geometry parAt (fun j h=>r*h^(σangle j)) μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  obtain ⟨chosen,last,hLast,serve⟩:=source
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,curvature,applyStages⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,curvature,?_⟩
  let angularAt:=fun k (h:ℝ)=>r*h^(σangle k)
  have radiusPos:0<r:=δpos.trans_le δsmall
  have amplitudeOne:installedQuarticAmplitude atlas blocks request guard hg<1:=
    (installedQuarticAmplitude_spec atlas blocks request pos guard hg).2.1
  have allowed (k:ℕ) (h:ℝ) (hp:0<h) (used:h≤installedQuarticAmplitude atlas blocks request guard hg) :
      angularAt k h∈Ioc 0 r:=
    ⟨mul_pos radiusPos (Real.rpow_pos_of_pos hp _),mul_le_of_le_one_right radiusPos.le
      (Real.rpow_le_one hp.le (used.trans amplitudeOne.le) (nonnegative k))⟩
  obtain ⟨rowCost,inverseCost,firstRow,firstInverse,stagesWithRows⟩ :=
    applyStages (fun _=>32) (by intro; norm_num) rfl
  refine ⟨rowCost,inverseCost,firstRow,firstInverse,?_⟩
  have selected:=
    OriginalTerminalTemplates.Anchors.WeakMaterialQuote.joint_prices_at_angular_radius
      (rowCost:=rowCost) (inverseCost:=inverseCost)
      (grades:=PaidMaterialGrades.fixedFlight n) (interpolation:=true) (anchors:=anchors)
      (width:=ws) (pulseWidth:=p) (terminalWidth:=e) (names:=names) (rooms:=rooms) (hh:=hh)
      (place:=pl) (seed:=seed) (doors:=doors₁) (spray:=spray) (q:=q) (seeds:=chosen)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap₁)
      (τ:=τ) (blocks:=blocks) quote heightOk.1 request guard hg starts L α₀ (fun _=>32)
      stagesWithRows angularAt allowed
  exact quote.all_reached_radial_densities_with_joint_prices (keepWitnesses:=keepWitnesses) (keepRows:=true) (rowCost:=rowCost) (inverseCost:=inverseCost) (grades:=PaidMaterialGrades.fixedFlight n)
    (interpolation:=true) (angularAt:=angularAt) (anchors:=anchors)
    (hh:=hh) (place:=pl) (seed:=seed) (doors:=doors₁) (spray:=spray) (q:=q)
    (ratios:=runOrd schedule) (rp:=runPulse schedule) (rt:=totalRatio τ schedule) (strength:=strength)
    (A:=A) (price:=price) (η:=η) (u:=u)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (seeds:=chosen) (U:=U)
    (fund:=fund) (cap:=cap₁) (τ:=τ) (names:=names) (rooms:=rooms) (blocks:=blocks)
    (width:=ws) (pulseWidth:=p) (terminalWidth:=e) charts compact isHaar heightOk.1 geometry cover
    L α₀ guard hg request starts μpos μone parAt (fun k=>blockExponent k/640-(parAt k).β)
    (fun k=>(physical_fixed_flight_loss (parAt k)).1) (fun k=>(physical_fixed_flight_loss (parAt k)).2.1)
    comparison velocity ordinary selected entryPaid

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_windows_with_positive_caps_and_joint_prices (earlyCost lateCost:ℝ) (keepWitnesses : Bool)
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (pay:ℕ→ℝ→ℝ→ℝ→ℝ→Prop)
    (purchase:∀k:ℕ,∀slow joint eps:ℝ,0<eps→∃entry>0,∀h:ℝ,0<h→h≤entry→pay k slow joint eps h)
    (windows:quote.RadialDensityWindowsWithJointPrices (earlyCost:=earlyCost) (lateCost:=lateCost) (keepWitnesses:=keepWitnesses) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      geometry parAt angularAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees) :
    quote.RadialDensityWindowsWithJointPrices (earlyCost:=earlyCost) (lateCost:=lateCost) (keepWitnesses:=keepWitnesses) (positiveCost:=some pay) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      geometry parAt angularAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  classical
  obtain ⟨chosen,last,hLast,serve⟩:=windows
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,curvature,rowCost,inverseCost,firstRow,firstInverse,slow,joint,zero,stagesAt⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,curvature,rowCost,inverseCost,firstRow,firstInverse,slow,joint,zero,?_⟩
  intro ceiling hceiling
  choose entry hentry consume using fun k=>purchase k (slow k) (joint k) (ceiling k) (hceiling k)
  let newCap:=fun k=>min (ceiling k) (entry k)
  obtain ⟨slot,member,perCenter⟩:=stagesAt newCap (fun k=>lt_min (hceiling k) (hentry k))
  refine ⟨slot,member,?_⟩
  intro center
  obtain ⟨one,caps,below,initial,fixed,late,table,points⟩:=perCenter center
  refine ⟨one,caps,below,initial,fixed,?_,table,points⟩
  intro k notZero
  have hc:caps k≤min (ceiling k) (entry k):=late k notZero
  refine ⟨hc.trans (min_le_left _ _),?_⟩
  intro h positive exit
  exact consume k h positive (exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg k).trans
    ((min_le_left _ _).trans (hc.trans (min_le_right _ _)))))

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_windows_with_positive_caps_and_row_prices
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (pay:ℕ→ℝ→ℝ→ℝ→ℝ→Prop)
    (purchase:∀k:ℕ,∀slow joint eps:ℝ,0<eps→∃entry>0,∀h:ℝ,0<h→h≤entry→pay k slow joint eps h)
    (windows:quote.RadialDensityWindowsWithRowPrices (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      geometry parAt angularAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees) :
    quote.RadialDensityWindowsWithRowPrices (positiveCost:=some pay) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      geometry parAt angularAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  exact quote.radial_windows_with_positive_caps_and_row_prices_witness_mode (keepWitnesses:=false)
    (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) (U:=U) (names:=names) (rooms:=rooms) (schedule:=schedule) (pl:=pl)
    (charge:=charge) (fund:=fund) (τ:=τ)
    geometry parAt angularAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade upper
    lower stages column bill hist fees pay purchase windows

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radial_windows_with_positive_caps
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (geometry:MixedPriceGeometry atlas) (parAt:∀stage,PhysicalFeedbackParameters n stage) (angularAt:ℕ→ℝ→ℝ)
    (μpos:0<A*totalRatio τ schedule)
    (μone:A*totalRatio τ schedule≤1)
    (request:ℕ→ℝ) (pos:∀j,0<request j) (guard:ℝ) (hg:0<guard) (L α₀ axis initialCost:ℝ)
    (shapeOrder paidGrade:ℕ) (upper lower stages column bill:ℝ)
    (hist:«ι»→HistoryPrices) (fees:«ι»→FundedShapeCaps)
    (pay:ℕ→ℝ→ℝ→ℝ→ℝ→Prop)
    (purchase:∀k:ℕ,∀slow joint eps:ℝ,0<eps→∃entry>0,∀h:ℝ,0<h→h≤entry→pay k slow joint eps h)
    (windows:quote.RadialDensityWindows (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      geometry parAt angularAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees) :
    quote.RadialDensityWindows (positiveCost:=some pay) (anchors:=anchors) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (U:=U) (names:=names)
      (rooms:=rooms) (schedule:=schedule) (pl:=pl) (charge:=charge) (fund:=fund) (τ:=τ)
      geometry parAt angularAt μpos μone request pos guard hg L α₀ axis initialCost shapeOrder paidGrade
      upper lower stages column bill hist fees := by
  classical
  obtain ⟨chosen,last,hLast,serve⟩:=windows
  refine ⟨chosen,last,hLast,?_⟩
  intro desired hd
  obtain ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,slow,joint,zero,stagesAt⟩:=serve desired hd
  refine ⟨base,hbase,small,half,tables,ws,p,e,hws,hp,he,ratio,hLastE,run,doors₁,corr,heightOk,
    first,cap₁,hcap,starts,valid₁,columns₁,slow,joint,zero,?_⟩
  intro ceiling hceiling
  choose entry hentry consume using fun k=>purchase k (slow k) (joint k) (ceiling k) (hceiling k)
  let newCap:=fun k=>min (ceiling k) (entry k)
  obtain ⟨slot,member,perCenter⟩:=stagesAt newCap (fun k=>lt_min (hceiling k) (hentry k))
  refine ⟨slot,member,?_⟩
  intro center
  obtain ⟨one,caps,below,initial,fixed,late,table,points⟩:=perCenter center
  refine ⟨one,caps,below,initial,fixed,?_,table,points⟩
  intro k notZero
  have hc:caps k≤min (ceiling k) (entry k):=late k notZero
  refine ⟨hc.trans (min_le_left _ _),?_⟩
  intro h positive exit
  exact consume k h positive (exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg k).trans
    ((min_le_left _ _).trans (hc.trans (min_le_right _ _)))))

end DensityStageWindows

/-- A single labelled Gaussian family supplies all correction stages on the
funded metric history. Each state uses its own finite partition for both bands. -/
def OriginalTwoBandDensityInstallation {tol:ℝ} (samplingRadius:ℝ) : Prop :=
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
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar (chosen.block 1).grade,
      bank.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∃ early>0,∀ parAt:(∀stage,PhysicalFeedbackParameters n stage),
      let par:=parAt 0
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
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
            quote.DensityWindows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
              geometry parAt μpos μone initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees

include hh rawSmooth in
/-- Consume the installed windows at the two bands on their original widths, blocks and initial allowance. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.two_band_density_installation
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
    : OriginalTwoBandDensityInstallation (tol:=tol) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
      (chart:=chart) (laws:=laws) (bodies:=bodies) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (names:=names) r := by
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.quoted_quartic_windows (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact metricPos isHaar mass
      unitCutoff refSmooth refImm rad geom rot regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,select⟩:=serve shapeOrder
  refine ⟨L,α,limit,hL,hα,hl,leOne,leSmooth,?_⟩
  intro guard hg roomFit comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,early,hEarly,entries⟩:=
    select guard hg roomFit comparison velocity
  refine ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,all,early,hEarly,?_⟩
  intro parAt par entry
  obtain ⟨Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=entries par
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
  exact quote.density_windows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=A₁)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts compact isHaar geometry cover parAt μpos μone initial paid guard hg L α axis initialPrice
    fullOrder G upper lower stages column bill hist fees comparison velocity prices numeric.2.2.2.1 windows


include hh rawSmooth in
/-- The same physical Gaussian parameter and its signed pencil give both density bands on the complete metric history. -/
theorem PreferredMeasuredGaussianProgram.installed_two_band_density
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
      OriginalTwoBandDensityInstallation (tol:=tolerance) (j₀:=j₀) (basis₀:=basis₀) (eb:=eb) (met:=met)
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
  exact OriginalAllStageQuotedGaussianSamplingAt.two_band_density_installation (hh:=hh)
    (seed:=seed) (spray:=live) (q:=p) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    sampling ht charts (fun _ _ k=>nativeSamplingUnitBall_compact k) positive (fun _ _ _=>inferInstance)
    (fun _ _ k=>nativeSamplingUnitBall_pos k volume) unitCutoff href imm rad geom rotation
    switch ranged hflag hsite hd outer layer (@firsts) hn hz solve prices

end FirstReachedDensity
end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
