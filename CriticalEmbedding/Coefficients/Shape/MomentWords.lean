import CriticalEmbedding.Coefficients.Shape.ReferenceJacobians
import CriticalEmbedding.Coefficients.Shape.DoubleKernels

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

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- Compare one actual registered Gaussian phase with the ordinary sheet at
the first lattice point. Both sides use the same draw, radial factor and
sheet law as the determinant estimate. The early coefficient multiplies
the same two-center displacement used by the lattice entry. -/
theorem OriginalRadialRoomTrace.charged_reference_frequency
    {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {own:M→«ι»} {a:ℝ}
    {R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met
      (nativeRadialLaws (laws (own xm))) (nativeRadialBodies (bodies (own xm))) a xm}
    (E₀:ReachedGaussianPartition R)
    (o:«ι») (z:Model) (seen:z∈site.obs o) (i j:↥E₀.labels) (slot:Fin (R j.val).packet.count)
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors (R j.val) true)
    {c₁ c₂:Model} (w:{s:ℝ//0<s}) (small:(w:ℝ)≤1) {t₁ t₂ cut₁ cut₂ δ A:ℝ}
    (first:ChargedLatticeLetterAt site (own i.val) (R i.val).center c₁ (w:ℝ) t₁ cut₁
      ((site.chart o).symm z))
    (second:ChargedLatticeLetterAt site (own j.val) (R j.val).center c₂ (w:ℝ) t₂ cut₂
      ((site.chart o).symm z))
    (center₁:c₁∈Metric.closedBall (R i.val).center (E₀.width i.val))
    (center₂:c₂∈Metric.closedBall (R j.val).center (E₀.width j.val))
    (wide:∀k:↥E₀.labels,8*(w:ℝ)≤E₀.width k.val) (step:t₁≤4*(w:ℝ))
    (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (collar:(site.scale:ℝ)*(t₁+cut₁)≤δ) (fit:A*(t₁+cut₁)+t₂≤4*(w:ℝ)) :
    let B:=chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let sheet:=trace.registered_sheet (anchors:=anchors) slot
    let ob:=site.chart o
    let e₁:=site.chart (own i.val)
    let e₂:=site.chart (own j.val)
    let ref:=e₂ (e₁.symm c₁)
    let raw:=frozen_mean_jet (R j.val).normal (sheet.frozen.mark,sheet.frozen.action) ref
    let C:=fderiv ℝ ((e₂:M→Model) ∘ (ob.symm:Model→M)) z
    let Z:=(fderiv ℝ ((e₂:M→Model) ∘ (e₁.symm:Model→M)) c₁).comp
      (fderiv ℝ ((e₁:M→Model) ∘ (ob.symm:Model→M)) z)
    ∀part reg cc supplied order (θ:(R j.val).packet.commonBody) (d:ℝ) (J:ℕ),1≤J→
    ∀rate value fee:ℝ,0≤fee→0≤value→(R j.val).packet.PolynomialGaussianBounds a rate value→
      (∀S⊆(R j.val).packet.window,(R j.val).packet.JointCoefficientPrice J w S fee)→
      let t:=nativeRadialSourceSplit _ (sheet.take ((R j.val).packet.key slot θ)).val
      let ξ:StrongDual ℝ Model:=(1+a*(t.2+1/2)) • sheet.live.directionAt (book:=book) raw a t.1
      let η:=((((R j.val).dividedGaussian part reg cc supplied order).menu slot).mark θ (d,c₂)).frequency
      ‖η.comp C-ξ.comp Z‖≤(fee*B+value*B^3)*((A*(t₁+cut₁)+t₂+cut₂)/(w:ℝ)) := by
  intro B sheet ob e₁ e₂ ref raw C Z part reg cc supplied order θ d J firstOrder rate value fee
    feeNN valueNN values joint t ξ η
  have Ann:0≤A:=zero_le_one.trans hA
  obtain ⟨_,_,_,inWindow,_,travel⟩:=
    E₀.charged_lattice_reference_window R first second Ann compare collar fit (wide j)
  have active:=((E₀.buffer j.val).2 center₂).1
  obtain ⟨bpos,bound,drift,_⟩:=
    E₀.charged_reference_jacobians R o z seen i j first second center₁ wide step Ann compare collar fit
  have applyLaw:‖η.comp C-ξ.comp Z‖≤(fee/(w:ℝ)*_root_.Dist.dist c₂ ref)*‖C‖+value*‖C-Z‖:=
    (sheet.reference ref inWindow).2.2.2 part reg cc supplied order θ d w J firstOrder
      rate value fee values joint c₂ active C Z
  let length:=A*(t₁+cut₁)+t₂+cut₂
  have stepNN:0≤t₁+cut₁:=dist_nonneg.trans first.toLattice
  have otherNN:0≤t₂+cut₂:=dist_nonneg.trans second.toLattice
  have lengthLeg:t₁+cut₁≤length:=by
    have firstLe:=le_mul_of_one_le_left stepNN hA
    dsimp only [length]
    linarith only [firstLe,otherNN]
  have stepRatio:t₁+cut₁≤length/(w:ℝ):=(le_div_iff₀ w.property).mpr
    ((mul_le_of_le_one_right stepNN small).trans lengthLeg)
  have bnn:0≤B:=zero_le_one.trans bpos
  have moved:_root_.Dist.dist c₂ ref≤length:=by rw [dist_comm]; exact travel
  have term₁:(fee/(w:ℝ)*_root_.Dist.dist c₂ ref)*‖C‖≤(fee*B)*(length/(w:ℝ)):=by
    calc
      _≤(fee/(w:ℝ)*length)*B:=mul_le_mul
        (mul_le_mul_of_nonneg_left moved (div_nonneg feeNN w.property.le)) bound (norm_nonneg _)
        (mul_nonneg (div_nonneg feeNN w.property.le) (stepNN.trans lengthLeg))
      _=_:=by ring
  have term₂:value*‖C-Z‖≤(value*B^3)*(length/(w:ℝ)):=by
    calc
      _≤value*(B^3*(length/(w:ℝ))):=mul_le_mul_of_nonneg_left
        (drift.trans (mul_le_mul_of_nonneg_left stepRatio (pow_nonneg bnn _))) valueNN
      _=_:=by ring
  exact applyLaw.trans ((add_le_add term₁ term₂).trans_eq (add_mul _ _ _).symm)

#print axioms OriginalRadialRoomTrace.charged_reference_frequency


/-- Read the angular dimensions of this elected radial room and use its original layout
to produce moment strata on the augmented coordinates. -/
theorem OriginalRadialRoomTrace.moment_strata
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R)
    (degree slots:ℕ) (reserve velocity:ℝ)
    (count:R.packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true))
    (layouts:∀c≤∑o:«ι»,Fintype.card (anchors.Label o true),∀arity:Fin c→ℕ,
      (∀j,arity j≤anchors.momentArityBound)→RadialMomentStrata arity degree slots reserve ∧
      Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt slots≤velocity) :
    ∃oldArity:Fin R.packet.count→ℕ,(∀j,R.packet.arity j=oldArity j+1) ∧
      RadialMomentStrata oldArity degree slots reserve ∧
      Real.sqrt ((radialMomentHaar oldArity).real univ)*Real.sqrt slots≤velocity := by
  obtain ⟨y,N,P,hx,stamp,kernel,frame,menu,_,labels,_,_,_,_,shape,_⟩:=trace
  let old:=fun j=>P.arity (labels.symm j)
  refine ⟨old,?_,layouts _ count old (fun j=>menu.arity_le anchors hx stamp kernel frame (labels.symm j))⟩
  intro j
  simpa only [old,labels.apply_symm_apply] using (shape (labels.symm j)).1

theorem radial_estimate_of_rows {keepRows : Bool} {estimate rows : Prop}
    (paid : MaterialEstimateWithRows keepRows estimate rows) : estimate := by
  cases keepRows
  · exact paid
  · exact paid.1

theorem radial_rows_at_purchase {keepRows : Bool} {estimate rows : Prop}
    (paid : MaterialEstimateWithRows keepRows estimate rows) (kept : keepRows=true) : rows := by
  subst keepRows
  exact paid.2

theorem radial_estimate_keep_rows {estimate rows : Prop} (keepRows : Bool)
    (paid : estimate) (price : keepRows=true → rows) : MaterialEstimateWithRows keepRows estimate rows := by
  cases keepRows
  · exact paid
  · exact ⟨paid,price rfl⟩

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityStagesWithRowPricesWitnessMode (keepWitnesses : Bool)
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
          (PurchasedNormalRowBounds (R xm).normal met J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        radialStageEvidence keepWitnesses (1 ≤ slow stage)
          (∀ xm:M, (R xm).radius=t/4 ∧
            Metric.closedBall (R xm).center (2*(R xm).radius)⊆CenteredGaussianMenu.sourceInterior site (own xm) ∧
            (R xm).active⊆site.obs (own xm) ∧
            ∃ m:ℕ,∃ f:Fin m≃Fin (R xm).packet.count,m≤(∑i:«ι»,Fintype.card (anchors.Label i true)) ∧
              (∀z∈(R xm).active,‖(R xm).packet.templateRaw f z‖≤max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) ∧
              (∀z∈(R xm).active,∀a:Fin m,∀u:Model,‖u‖=1→let p:=(R xm).packet.templateRaw f z a
                ∃j,γ/2≤inner ℝ (p.2.1 (p.1 j)) u) ∧
              WeightedJetBound J w (R xm).active ((R xm).packet.templateRaw f) (slow stage))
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

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityStagesWithRowPrices
    (keepRows : Bool) (rowCost inverseCost : ℕ→ℝ)
    (grades:PaidMaterialGrades n) (angularAt:ℕ→ℝ→ℝ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
  quote.RadialDensityStagesWithRowPricesWitnessMode (keepWitnesses:=false)
    (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth)
    (blocks:=blocks) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost) (grades:=grades)
    (angularAt:=angularAt) (positiveCost:=positiveCost)
    smoothFout geometry request guard hg slopePos slopeOne parAt lossAt

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityStagesWithRowPricesAndWitnesses
    (keepRows : Bool) (rowCost inverseCost : ℕ→ℝ)
    (grades:PaidMaterialGrades n) (angularAt:ℕ→ℝ→ℝ)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ)
    (positiveCost:Option (ℕ→ℝ→ℝ→ℝ→ℝ→Prop):=none) : Prop :=
  quote.RadialDensityStagesWithRowPricesWitnessMode (keepWitnesses:=true)
    (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth)
    (blocks:=blocks) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (keepRows:=keepRows) (rowCost:=rowCost) (inverseCost:=inverseCost) (grades:=grades)
    (angularAt:=angularAt) (positiveCost:=positiveCost)
    smoothFout geometry request guard hg slopePos slopeOne parAt lossAt

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.RadialDensityStagesWithOrders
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
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) anchors (R xm)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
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
            ((G i).labels z a).1 ((G i).labels z a).2

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityStagesWithOrders
    (grades:PaidMaterialGrades n)
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (grades.grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (lossAt:ℕ→ℝ) (keepInitial:Bool:=false) : Prop :=
  quote.DensityStagesAtAngularRadiusWithOrders (grades:=grades) (angularAt:=fun _ _=>r)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt keepInitial false

/-- The two observer errors for the actual positive positions on one correction history.
The sampled diagonal and the placed strain use the same finite partition and physical width. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.SpatialPrimaryStages
    (angularAt:ℕ→ℝ→ℝ) {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (tolerance:ℕ→ℝ) : Prop :=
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
      ∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) (angularAt stage state.amplitude) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,((R xm).packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true)) ∧
          (∀j,(R xm).packet.arity j≤anchors.momentArityBound) ∧
          OriginalRoomFrozenResponses (book:=book) (δ₁:=δ₁) (R xm)) ∧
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
          (∃atoms:∀i:↥E₀.labels,OriginalAngularAtoms (G i).law₀,
            (∀i,(∀j,0<Real.sqrt ((atoms i).weight j)) ∧
              (∑j,(Real.sqrt ((atoms i).weight j))^2=(G i).law₀.real univ)) ∧
            ∀o:«ι»,let ob:=site.chart o
            let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
            let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
            let leading:=chartTensorField ob site.demand.val-chartTensorField ob
              (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
            ∀z∈site.obs o,∀k≤N,∀u v:Model,
              Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (state.amplitude^x)
                ((2*tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
              Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
                ((tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) ∧
          E₀.SitewisePrimaryReturn R order p N scalar par band state.amplitude d step
            (tolerance stage*state.amplitude^(9/8:ℝ)) (2*tolerance stage*state.amplitude^(9/8:ℝ))
            (tolerance stage*state.amplitude^(9/8:ℝ))


/-- Spend the pre-request first-band quote and refine the positive reference
budgets once for the measured continuous primary. Every original window,
source jet and solved density remains attached to the same partition. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.priced_primary_stages_at_angular_radius
    (angularAt:ℕ→ℝ→ℝ) (keepLayout useGrid:Bool)
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (tolerance:ℕ→ℝ) (pos:∀k,0<tolerance k)
    (stages:quote.DensityStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (keepLayout:=keepLayout) (keepInitial:=true) (grades:=PaidMaterialGrades.fixedFlight n)
      (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout geometry request guard hg
      slopePos slopeOne parAt (fun k=>blockExponent k/640-(parAt k).β)) :
    let grades:=PaidMaterialGrades.fixedFlight n
    let lossAt:=fun k=>blockExponent k/640-(parAt k).β
    let depth₀:=nativeGridFeedbackDepth n 0
    let p₀:=depth₀-520
    let N₀:=quarticFeedbackBase (blocks.block 1).grade depth₀ (0:Fin 2).castSucc
    (∀h:ℝ,0<h→h≤installedQuarticAmplitude atlas blocks request guard hg→∀x:ℝ,
      (x=blockExponent 0 ∨ x=blockExponent 0+2*(parAt 0).β)→
      let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
      (if useGrid then quote.spatialSourcePrice geometry (parAt 0) p₀ N₀ quote.initialJointFee
          (quote.solvedSourceFees geometry) else quote.initialPositivePrimaryFee geometry (parAt 0) p₀ N₀)*(Real.sqrt (h^x)/w)^(p₀+1)≤
        tolerance 0*h^(9/8:ℝ) ∧ Real.sqrt (h^x)≤w) →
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
        (∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2) ∧
        let depth:=nativeGridFeedbackDepth n stage
        let p:=depth-520
        let N:=quarticFeedbackBase (blocks.block (stage+1)).grade depth (0:Fin 2).castSucc
        ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β,
          let d:=Real.sqrt (state.amplitude^x)
          if useGrid then
            let step:{v:ℝ//0<v}:=⟨d*state.amplitude^par.β,
              mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive x))
                (Real.rpow_pos_of_pos state.positive _)⟩
            let prim:=fun i=>E₀.chargedGridPrimary R order p scalar par band i d step
            (∃atoms:∀i:↥E₀.labels,OriginalAngularAtoms (G i).law₀,
              (∀i,(∀j,0<Real.sqrt ((atoms i).weight j)) ∧
                (∑j,(Real.sqrt ((atoms i).weight j))^2=(G i).law₀.real univ)) ∧
              ∀o:«ι»,let ob:=site.chart o
              let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
              let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
              let leading:=chartTensorField ob site.demand.val-chartTensorField ob
                (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
              ∀z∈site.obs o,∀k≤N,∀u v:Model,
                Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (state.amplitude^x)
                  ((2*tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
                Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
                  ((tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) ∧
            E₀.SitewisePrimaryReturn R order p N scalar par band state.amplitude d step
              (tolerance stage*state.amplitude^(9/8:ℝ)) (2*tolerance stage*state.amplitude^(9/8:ℝ))
              (tolerance stage*state.amplitude^(9/8:ℝ))
          else
            ∀o:«ι»,let ob:=site.chart o
            let leading:=chartTensorField ob site.demand.val-chartTensorField ob
              (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
            let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
            ∀z∈site.obs o,∀k≤N,∀u v:Model,
              Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
                ((tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  classical
  intro grades lossAt depth₀ p₀ N₀ initial orders
  obtain ⟨slow,jointCost,first,chooseWindows⟩:=stages
  let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
  have same:costs 0=quote.solvedSourceFees geometry ∧ jointCost 0=quote.initialJointFee ∧
      slow 0=quote.initialSlowFee:=first
  let count:=∑o:«ι»,Fintype.card (anchors.Label o true)
  let pAt:=fun k=>nativeGridFeedbackDepth n k-520
  let nAt:=fun k=>quarticFeedbackBase (blocks.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
  have rate:0<quote.«λ»:=quote.numbers.2.2.2.2.2.2.2.2.1
  let continuousCost:=fun k=>physicalPositivePrimaryPairFee atlas geometry (pAt k) (nAt k) count (parAt k)
    anchors.productMassFee (jointCost k) quote.«λ» quote.gaussianValue rate (fun j=>(costs k j).2)
  let price:=fun k=>if useGrid then quote.spatialSourcePrice geometry (parAt k) (pAt k) (nAt k)
      (jointCost k) (costs k) else continuousCost k
  have one (k:ℕ):1≤price k:=by
    cases useGrid
    · exact le_max_left _ _
    · exact quote.one_le_spatialSourcePrice geometry (parAt k) (pAt k) (nAt k) (jointCost k) (costs k)
  have before:price 0=(if useGrid then quote.spatialSourcePrice geometry (parAt 0) p₀ N₀
      quote.initialJointFee (quote.solvedSourceFees geometry) else quote.initialPositivePrimaryFee geometry
      (parAt 0) p₀ N₀):=by
    cases useGrid
    · change physicalPositivePrimaryPairFee atlas geometry p₀ N₀ count (parAt 0) anchors.productMassFee
        (jointCost 0) quote.«λ» quote.gaussianValue rate (fun j=>(costs 0 j).2)=_
      rw [same.1,same.2.1] <;> rfl
    · change quote.spatialSourcePrice geometry (parAt 0) p₀ N₀ (jointCost 0) (costs 0)=_
      rw [same.1,same.2.1]
  choose tail tailPos tailOne spend using fun k=>
    exists_fixed_positive_primary_entry n k (parAt k) (price k) (tolerance k) (one k) (pos k)
  refine ⟨slow,jointCost,same,?_⟩
  intro ceiling ceilingPos
  obtain ⟨slot,belongs,windows⟩:=chooseWindows (fun k=>min (tail k) (ceiling k))
    (fun k=>lt_min (tailPos k) (ceilingPos k))
  refine ⟨slot,belongs,?_⟩
  intro centers
  obtain ⟨small,caps,paid,capsZero,amplitude,below,table,points⟩:=windows centers
  refine ⟨small,caps,paid,capsZero,amplitude,fun k nz=>(below k nz).trans (min_le_right _ _),table,?_⟩
  intro stage state standard init exit low phase wave par J fee site t own
  obtain ⟨R,E₀,widths,bumps,admitted,counted,hw,roomsAt,targets⟩:=
    points stage state standard init exit low phase wave
  have number (xm:M):(R xm).packet.count≤count:=by
    cases keepLayout
    · exact counted xm
    · exact (counted xm).1
  refine ⟨R,E₀,widths,bumps,admitted,counted,hw,roomsAt,?_⟩
  intro order target G
  obtain ⟨jets,floors⟩:=targets order
  refine ⟨jets,floors,?_⟩
  intro depth p N x band d
  let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
  have shape:N+p+5≤J:=by
    change (blocks.block (stage+1)).grade+2*(depth+1)+p+5≤
      (blocks.block (stage+1)).grade+p+3+2*(depth+1)+3
    omega
  have widthValue:(w:ℝ)=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128:=by
    change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))/128=_
    rw [show blockExponent stage/2-par.β-(blockExponent stage/640-par.β)=
      blockExponent stage/2-blockExponent stage/640 by ring]
  have widthOne:(w:ℝ)≤1:=by
    rw [widthValue]
    have le:=Real.rpow_le_one state.positive.le state.small.le
      (show 0≤blockExponent stage/2-blockExponent stage/640 by linarith only [blockExponent_pos stage])
    linarith only [le]
  have cost:price stage*(d/(w:ℝ))^(p+1)≤tolerance stage*state.amplitude^(9/8:ℝ) ∧ d≤(w:ℝ):=by
    rw [widthValue]
    by_cases zero:stage=0
    · subst stage
      rw [before]
      exact initial state.amplitude state.positive init x band
    · have buy:state.amplitude≤tail stage:=
        exit.trans ((finiteExitCap_le_uniform atlas blocks caps guard hg stage).trans
          ((min_le_left _ _).trans ((below stage zero).trans (min_le_left _ _))))
      exact spend stage state.amplitude state.positive buy x band
  have half (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (c:Model)
      (hc:c∈closedBall (R i.val).center (E₀.width i.val)) :
      0≤E₀.actualStrength R order p scalar i a d c:=by
    let ξ:(E₀.equation R i).domain:=⟨c,((E₀.buffer i.val).2 hc).1⟩
    rw [E₀.actualStrength_eq R order p scalar i a d ξ]
    exact (by norm_num : (0:ℝ)≤1/2).trans
      (floors p (by omega) x band d ⟨Real.sqrt_nonneg _,le_rfl⟩ i a ξ)
  cases useGrid
  · intro o ob leading physical z hz k hk u v
    exact E₀.positive_primary_component_at_entry R order p N J shape scalar count
      (fun i=>number i.val) (fun i=>(roomsAt i.val).1) par band state.positive quote.«λ» quote.gaussianValue
      rate (fun i=>(roomsAt i.val).2.1) w widthOne bumps small anchors.productMassFee (jointCost stage)
      anchors.productMassFee_one (fun j=>(fee j).2) (tolerance stage) cost.1
      (fun i=>(roomsAt i.val).2.2.1.1) (fun i=>(roomsAt i.val).2.2.1.2)
      (fun i=>(roomsAt i.val).2.2.2) (fun i j hj=>(jets j (by omega) i).2)
      (admitted order x band) cost.2 half o z (observed_inside_physical_source site chart charts cover o hz) k hk u v
  · intro step prim
    let m:=fixedPrimaryMeshOrder par p
    let material:=(d/(w:ℝ))^(p+1)
    let mesh:=((step:ℝ)/d)^m
    let grid:=physicalFrozenGridPairFee atlas geometry p N m count par anchors.productMassFee (jointCost stage)
      quote.«λ» quote.gaussianValue rate (fun j=>(fee j).2)
    let cont:=continuousCost stage
    let angular:=tolerance stage*state.amplitude^(9/8:ℝ)
    have ap:0<angular:=mul_pos (pos _) (Real.rpow_pos_of_pos state.positive _)
    have gn:0≤grid:=zero_le_one.trans (le_max_left _ _)
    have cn:0≤cont:=zero_le_one.trans (le_max_left _ _)
    have matNN:0≤material:=pow_nonneg (div_nonneg (Real.sqrt_nonneg _) w.property.le) _
    have meshNN:0≤mesh:=pow_nonneg (div_nonneg step.property.le (Real.sqrt_nonneg _)) _
    have combined:(cont+2*grid)*material≤angular:=cost.1
    let fixedWidth:ℝ:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128
    have sameRatio:(d/fixedWidth)^(p+1)=material:=by
      rw [←show (w:ℝ)=fixedWidth from widthValue]
    have expanded:(cont+2*grid)*(d/fixedWidth)^(p+1)≤angular:=by
      rw [sameRatio]
      exact combined
    have arms:=fixed_primary_spatial_budget par p cont grid (tolerance stage) gn
      state.positive state.small.le band expanded
    change 0<(step:ℝ) ∧ (step:ℝ)≤d ∧ mesh≤(d/fixedWidth)^(p+1) ∧
      (d/fixedWidth)^(p+1)*cont+((d/fixedWidth)^(p+1)+mesh)*grid≤angular at arms
    rw [sameRatio] at arms
    have left:(material+mesh)*grid+angular≤2*tolerance stage*state.amplitude^(9/8:ℝ):=by
      have reserve:=arms.2.2.2
      dsimp only [angular] at reserve ⊢
      nlinarith only [reserve,mul_nonneg matNN cn]
    have right:cont*material≤tolerance stage*state.amplitude^(9/8:ℝ):=by
      have reserve:=arms.2.2.2
      dsimp only [angular] at reserve
      nlinarith only [reserve,mul_nonneg (add_nonneg matNN meshNN) gn]
    constructor
    · obtain ⟨atoms,positive,read⟩:=E₀.charged_grid_component_jets R order p N J m shape scalar count
        (fun i=>number i.val) (fun i=>(roomsAt i.val).1) par band state.positive quote.«λ» quote.gaussianValue
        rate (fun i=>(roomsAt i.val).2.1) w widthOne bumps small anchors.productMassFee (jointCost stage)
        anchors.productMassFee_one (fun j=>(fee j).2) step (2*tolerance stage) (tolerance stage) angular ap left right
        (fun i=>(roomsAt i.val).2.2.1.1) (fun i=>(roomsAt i.val).2.2.1.2)
        (fun i=>(roomsAt i.val).2.2.2) (fun i j hj=>(jets j (by omega) i).2)
        (admitted order x band) cost.2 arms.2.1
        (fun i a ξ=>floors p (by omega) x band d ⟨Real.sqrt_nonneg _,le_rfl⟩ i a ξ)
      refine ⟨atoms,positive,?_⟩
      intro o ob physical sampled leading z hz k hk u v
      exact read o z hz (observed_inside_physical_source site chart charts cover o hz) k hk u v
    · have use:=E₀.charged_grid_component_jets_of_site_atoms R order p N J m shape scalar count
        (fun i=>number i.val) (fun i=>(roomsAt i.val).1) par band state.positive quote.«λ» quote.gaussianValue
        rate (fun i=>(roomsAt i.val).2.1) w widthOne bumps small anchors.productMassFee (jointCost stage)
        anchors.productMassFee_one (fun j=>(fee j).2) step (2*tolerance stage) (tolerance stage) angular left right
        (fun i=>(roomsAt i.val).2.2.1.1) (fun i=>(roomsAt i.val).2.2.1.2)
        (fun i=>(roomsAt i.val).2.2.2) (fun i j hj=>(jets j (by omega) i).2)
        (admitted order x band) cost.2 arms.2.1
        (fun i a ξ=>floors p (by omega) x band d ⟨Real.sqrt_nonneg _,le_rfl⟩ i a ξ)
      intro G₁ prim₁ atoms angle o ob physical sampled leading z hz k hk u v
      exact use atoms angle o z hz (observed_inside_physical_source site chart charts cover o hz) k hk u v

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.continuous_primary_stages_at_angular_radius
    (angularAt:ℕ→ℝ→ℝ) (keepLayout:Bool)
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (tolerance:ℕ→ℝ) (pos:∀k,0<tolerance k)
    (stages:quote.DensityStagesAtAngularRadiusWithOrders (angularAt:=angularAt) (keepLayout:=keepLayout) (keepInitial:=true) (grades:=PaidMaterialGrades.fixedFlight n)
      (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout geometry request guard hg
      slopePos slopeOne parAt (fun k=>blockExponent k/640-(parAt k).β)) :
    let grades:=PaidMaterialGrades.fixedFlight n
    let lossAt:=fun k=>blockExponent k/640-(parAt k).β
    let depth₀:=nativeGridFeedbackDepth n 0
    let p₀:=depth₀-520
    let N₀:=quarticFeedbackBase (blocks.block 1).grade depth₀ (0:Fin 2).castSucc
    (∀h:ℝ,0<h→h≤installedQuarticAmplitude atlas blocks request guard hg→∀x:ℝ,
      (x=blockExponent 0 ∨ x=blockExponent 0+2*(parAt 0).β)→
      let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
      quote.initialPositivePrimaryFee geometry (parAt 0) p₀ N₀*(Real.sqrt (h^x)/w)^(p₀+1)≤
        tolerance 0*h^(9/8:ℝ) ∧ Real.sqrt (h^x)≤w) →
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
        (∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2) ∧
        let depth:=nativeGridFeedbackDepth n stage
        let p:=depth-520
        let N:=quarticFeedbackBase (blocks.block (stage+1)).grade depth (0:Fin 2).castSucc
        ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β,
          let d:=Real.sqrt (state.amplitude^x)
          ∀o:«ι»,let ob:=site.chart o
          let leading:=chartTensorField ob site.demand.val-chartTensorField ob
            (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
          let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
          ∀z∈site.obs o,∀k≤N,∀u v:Model,
            Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
              ((tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  exact quote.priced_primary_stages_at_angular_radius (angularAt:=angularAt) (keepLayout:=keepLayout)
      (useGrid:=false) (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) smoothFout geometry charts cover
      request guard hg slopePos slopeOne parAt tolerance pos stages

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.continuous_primary_stages
    {tol physical γ scalar:ℝ}
    (quote:anchors.WeakMaterialQuote tol physical γ scalar ((PaidMaterialGrades.fixedFlight n).grade 0 (blocks.block 1).grade))
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (cover:∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) (tolerance:ℕ→ℝ) (pos:∀k,0<tolerance k)
    (stages:quote.DensityStagesWithOrders (keepInitial:=true) (grades:=PaidMaterialGrades.fixedFlight n)
      (anchors:=anchors) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (hh:=hh) (place:=place) (doors:=doors) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout geometry request guard hg
      slopePos slopeOne parAt (fun k=>blockExponent k/640-(parAt k).β)) :
    let grades:=PaidMaterialGrades.fixedFlight n
    let lossAt:=fun k=>blockExponent k/640-(parAt k).β
    let depth₀:=nativeGridFeedbackDepth n 0
    let p₀:=depth₀-520
    let N₀:=quarticFeedbackBase (blocks.block 1).grade depth₀ (0:Fin 2).castSucc
    (∀h:ℝ,0<h→h≤installedQuarticAmplitude atlas blocks request guard hg→∀x:ℝ,
      (x=blockExponent 0 ∨ x=blockExponent 0+2*(parAt 0).β)→
      let w:=(1+32:ℝ)*h^(blockExponent 0/2-blockExponent 0/640)/128
      quote.initialPositivePrimaryFee geometry (parAt 0) p₀ N₀*(Real.sqrt (h^x)/w)^(p₀+1)≤
        tolerance 0*h^(9/8:ℝ) ∧ Real.sqrt (h^x)≤w) →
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
        (∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2) ∧
        let depth:=nativeGridFeedbackDepth n stage
        let p:=depth-520
        let N:=quarticFeedbackBase (blocks.block (stage+1)).grade depth (0:Fin 2).castSucc
        ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β,
          let d:=Real.sqrt (state.amplitude^x)
          ∀o:«ι»,let ob:=site.chart o
          let leading:=chartTensorField ob site.demand.val-chartTensorField ob
            (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
          let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
          ∀z∈site.obs o,∀k≤N,∀u v:Model,
            Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (state.amplitude^x)
              ((tolerance stage*state.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  exact quote.continuous_primary_stages_at_angular_radius (angularAt:=fun _ _=>r) (keepLayout:=false)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) smoothFout geometry charts cover
      request guard hg slopePos slopeOne parAt tolerance pos stages

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.DensityStages
    {tol physical γ scalar:ℝ} (quote:anchors.WeakMaterialQuote tol physical γ scalar (blocks.block 1).grade)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (geometry:MixedPriceGeometry atlas)
    (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard) (slopePos:0<αt) (slopeOne:αt≤1)
    (parAt:∀stage,PhysicalFeedbackParameters n stage) : Prop :=
    let orders:=fun stage=>quarticFeedbackBase (blocks.block (stage+1)).grade (nativeGridFeedbackDepth n stage)
      (0:Fin 2).castSucc+3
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
            ((G i).labels z a).1 ((G i).labels z a).2

/-- Refine the positive entries of one installed sequence to pay the
two physical bandwidths on each block. At index zero the cost is exactly the
quote used when buying the original amplitude. -/
theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.all_reached_densities_at_angular_radius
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
      (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) smoothFout request guard hg starts L α₀ (fun _=>32)) (keepInitial:Bool:=false) (keepLayout:Bool:=true) :
    let orders:=fun stage=>quarticFeedbackBase (grades.grade stage (blocks.block (stage+1)).grade)
      (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+3
    installedQuarticAmplitude atlas blocks request guard hg≤physicalSharedDensityEntry (parAt 0) 32
      atlas.radius (quote.solvedSourceFees geometry) (orders 0) →
    quote.DensityStagesAtAngularRadiusWithOrders (grades:=grades) (angularAt:=angularAt)
      (anchors:=anchors) (hh:=hh) (place:=place) (doors:=doors) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (terminalWidth:=terminalWidth) (blocks:=blocks)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      smoothFout geometry request guard hg slopePos slopeOne parAt lossAt keepInitial keepLayout := by
  classical
  intro orders initialEntry
  obtain ⟨slow,jointCost,unit,slowZero,jointZero,_,slowOne,slot,slots,states⟩:=run
  let costs:=fun stage=>quote.stageSourceFees geometry stage (orders stage) (slow stage) (jointCost stage)
  have zeroCost:costs 0=quote.solvedSourceFees geometry:=by
    dsimp only [costs]
    rw [slowZero,jointZero] <;> rfl
  have first : jointCost 0=quote.initialJointFee:=jointZero
  have firstSlow : slow 0=quote.initialSlowFee:=slowZero
  refine ⟨slow,jointCost,?_,?_⟩
  · cases keepInitial
    · exact zeroCost
    · exact ⟨zeroCost,first,firstSlow⟩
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
      rw [zeroCost]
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
      ∃ R:OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) (angularAt stage state.amplitude) xm,
      R.radius=t/4 ∧ Metric.closedBall R.center (2*R.radius)⊆CenteredGaussianMenu.sourceInterior site (own xm) ∧
      R.ground.cut=physicalGroundCutoff n ∧ R.active⊆site.obs (own xm) ∧
      ∃ m:ℕ,∃ f:Fin m≃Fin R.packet.count,m≤count ∧
        (∀z∈R.active,‖R.packet.templateRaw f z‖≤bound) ∧
        (∀z∈R.active,∀a:Fin m,∀u:Model,‖u‖=1→let p:=R.packet.templateRaw f z a
          ∃j,γ/2≤inner ℝ (p.2.1 (p.1 j)) u) ∧
        WeightedJetBound J w R.active (R.packet.templateRaw f) (slow stage) ∧
        R.packet.PolynomialGaussianBounds (angularAt stage state.amplitude) quote.«λ» quote.gaussianValue ∧
        (∀Z⊆R.packet.window,R.packet.JointCoefficientPrice J w Z (jointCost stage)) ∧
        ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ≤anchors.productMassFee ∧
          ∀j,(R.packet.density j:ℝ)≤anchors.productMassFee) ∧
        R.packet.PhysicalMeanPrice f site (own xm) J nativeWidth scalar (unit stage:ℝ) true ∧
        (∀j,R.packet.arity j≤anchors.momentArityBound) ∧
        OriginalRoomFrozenResponses (book:=book) (δ₁:=δ₁) R := by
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
      equals,signed,rawJet,damping,jointPrice,responses,plan⟩:=
      info.2.2.2 par (blockExponent stage) (lossAt stage) (Or.inl rfl)
        (par.eta_pos.le.trans (wide stage)) (sampled stage)
    have size:(1+32:ℝ)*Real.sqrt (state.amplitude^(blockExponent stage-2*par.β-2*lossAt stage))=t:=by
      rw [gaussian_flight_wavelength state.positive]
    rw [size] at ht window observed rawJet jointPrice
    have chartBack:(site.chart i).symm (y xm)=xm:=by
      change (atlas.chart i).symm (centers i+(terminalWidth:ℝ) • y xm)=xm
      exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:ℝ) • y xm)) (charts i)).trans back
    have physicalBall:Metric.closedBall (y xm) (t/2)⊆CenteredGaussianMenu.sourceInterior site i:=
      observed_flight_ball_source site chart charts cover i ht observed
    let room:=OriginalSpatialSiteRoom.ofFirstBall (site:=site) (i:=i) N P chartBack stress metN
      menu.radius forcing (fun j=>isHaar i _ _) (fun j=>compact i _ _) t ht window physicalBall
      (fun z hz=>signed z (by rwa [equals]))
    have active:room.active⊆W.domain:=by rw [equals]; exact room.subset
    have obs:room.active⊆site.obs i:=by
      intro z hz
      have outer:z∈Metric.closedBall (y xm) (2*t):=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4≤2*t))) hz
      exact (observed outer).1
    let f:=menu.slots anchors (hx xm) _ _ _
    have eqn:=Fintype.card_congr f
    rw [Fintype.card_fin,Fintype.card_fin] at eqn
    refine ⟨room,rfl,?_,rfl,obs,_,f,eqn.le.trans (menu.count_uniform anchors (hx xm) _ _ _),
      fun z h=>W.cost z (active h),fun z h=>W.margin z (active h),rawJet w short room.active active,
      (congrArg (fun rad=>P.PolynomialGaussianBounds rad quote.«λ» quote.gaussianValue) menu.radius).mp damping,
      fun Z sub=>jointPrice w short wOne Z (by rw [equals]; exact sub),
      menu.product_mass_bounds anchors (hx xm) _ _ _ room.haar room.compact,
      plan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wave,
      menu.arity_le anchors (hx xm) _ _ _,responses⟩
    change Metric.closedBall (y xm) (2*(t/4))⊆_
    rwa [show 2*(t/4)=t/2 by ring]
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
  have arities (x:M):=(items x).2.2.2.2.2.2.2.2.1
  have responses (x:M):=(items x).2.2.2.2.2.2.2.2.2
  obtain ⟨E₀,kept,bumps⟩:=exists_reached_gaussian_partition_on_flight R w w.property wOne
    (fun x=>by rw [radii x]; change t/4=32*(t/128); ring)
  have counts (xm:M):(R xm).packet.count≤count:=by
    have card:=Fintype.card_congr (slotsOf xm)
    rw [Fintype.card_fin,Fintype.card_fin] at card
    exact card.ge.trans (number xm)
  refine ⟨R,E₀,kept,bumps,?_,?_,w.property,?_⟩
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
  · cases keepLayout
    · exact counts
    · exact fun xm=>⟨counts xm,arities xm,responses xm⟩
  · intro v
    refine ⟨fun x=>⟨cut x,damping x,massBounds x,jointPaid x⟩,?_⟩
    intro order target G
    have source:=(exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent stage)) J).choose_spec.2
      geometry centers terminalWidth small (blocks.block stage) grade g Fout smoothFout αt slopePos slopeOne
      stage par.β par.beta_pos.le par.fine_width state phase wave standard.1 widthArms.2 w actualWidth
    exact E₀.shared_density_on_larger_scale R order stage J par 32 (by norm_num) w bumps wOne small
      state.amplitude state.positive baseWidth count quote.«λ» quote.gaussianValue anchors.productMassFee (jointCost stage)
      bound γ (slow stage) scalar ratePos anchors.productMassFee_one quote.margin_pos
      (slowOne stage) (fun i=>size i.val) (fun i=>slotsOf i.val)
      (fun i=>number i.val) (fun i=>cut i.val) (fun i=>damping i.val)
      (fun i=>(massBounds i.val).1) (fun i=>(massBounds i.val).2)
      nativeWidth (unit stage:ℝ) (fun i=>mean i.val) (fun i=>observed i.val)
      (fun i=>normed i.val) (fun i=>margin i.val) (fun i=>rawPrice i.val) (fun i=>jointPaid i.val)
      source pde

end FirstReachedDensity
end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
