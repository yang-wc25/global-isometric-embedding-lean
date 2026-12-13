import CriticalEmbedding.Coefficients.Shape.MaskedHermitian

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
section ReachedPhysicalCoefficients
open CriticalEmbedding.Convergence.Smoothing
open GlobalEmbedding.Offline CriticalEmbedding.NewBatch09
open Endpoint GaussianPrimary MeasureTheory Metric IsManifold CriticalEmbedding.Convergence
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)
variable (H₁:ReachedGaussianTarget R E₀)

/-- All intensities of the reached history are multiples of this same
unit-density source. Its two original positions, raw marks and Haar
law are unchanged by passage to later Taylor stages. -/
def ReachedGaussianPartition.unitPacket (order:ℕ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    (E₀.gaussian R order i).Coefficients a SpatialGaussianFamily.unitIntensity :=
  ((R i.val).gaussian_unit_with_prices (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose

theorem ReachedGaussianTarget.coefficient_unit_density (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (θ) (d:ℝ) (z:Model) :
    (H₁.coefficient R E₀ order j C i a).density (θ,(d,z)) =
      H₁.densityRead R E₀ order j C i a z*(E₀.unitPacket R order i a).density (θ,(d,z)) := rfl

def ReachedGaussianPartition.actualStrength (order p:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (d:ℝ) (z:Model) : ℝ:=
  ∑j:Fin (p+1),d^j.val*(E₀.sharedTargets R order C j.val).densityRead R E₀ order j.val C i a z

theorem ReachedGaussianPartition.actualStrength_eq (order p:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (d:ℝ) (z:(E₀.equation R i).domain) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    E₀.actualStrength R order p C i a d z.val=∑j:Fin (p+1),d^j.val*(stages j.val).intensities R E₀
      j.val C i z (G.labels z a).1 (G.labels z a).2:=by
  intro G stages
  exact Finset.sum_congr rfl fun j _=>congrArg (d^j.val*·) (((stages j.val).densityRead_spec R E₀ order j.val C i a).2 z)

def ReachedGaussianPartition.positiveBandMean (order p:ℕ) (C:ℝ) {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (u v:Model) (d:ℝ) (z:Model) : ℝ:=
  let G:=E₀.gaussian R order i
  let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
  let U₀:=powerGaussianCoefficients G (2*P.β/x) (physical_band_radius P band).1
    (physical_band_radius P band).2.1 (E₀.unitPacket R order i a)
  ∫y:Model,∫θ,reachedPositiveHermitianRead Q a U₀ (E₀.actualStrength R order p C i a d)
    (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 u v d z y θ ∂Q.law₀

/-- The difference actually observed at positive width, with the
positive real/imaginary pair placed once per source and the shared
global coefficient tensors read in the same standard matrix entry. -/
def ReachedGaussianPartition.physicalBandDifference (order p q:ℕ) (C:ℝ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (i:↥E₀.labels) (p₀ p₁:Fin n) (h₀:ℝ) (z:Model) : ℝ:=
  let d:=Real.sqrt (h₀^x)
  let u:=nativeSlotBasis n p₀
  let v:=nativeSlotBasis n p₁
  let stages:=E₀.sharedTargets R order C
  (∑a:Fin (R i.val).packet.count,E₀.positiveBandMean R order p C P band i a u v d z)-
    ∑j:Fin (p+1),d^j.val*∑l∈Finset.range (q+4+1),d^l*chartTensorField (site.chart (owner i.val))
      ((stages j.val).contribution R E₀ order j.val l C i).val z u v

/-- All signed Taylor stages retain the same Gaussian mark on the
extended compact set. Changing the signed intensity changes only
the density. Each angle has its own purchased frequency and ground pair. -/
theorem ReachedGaussianTarget.coefficient_original_parameters (order j:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    (∀θ:P.commonBody,∀z∈row.compactCenters,∀d:ℝ,
      row.raw =ᶠ[𝓝 (θ.val,(d,z))] fun w=>repeatGroundCoefficient (G.menu a).size
        (P.sheetPolynomial a 1 (w.2.2,(P.original a).offset w.2.2+P.samplingRadius • w.1 a) w.2.1)) ∧
    ∀rate value:ℝ,P.PolynomialGaussianBounds r rate value→∀θ:P.commonBody,∀z∈row.compactCenters,∀d:ℝ,
      let mark:=row.raw (θ.val,(d,z))
      (∀u:Model,rate*‖u‖^2≤mark.damping u u) ∧ ∀l,
        ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))‖≤value := by
  intro G P row
  exact ((R i.val).gaussian_unit_with_prices (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose_spec.2.2.2.2

/-- The complete compact extension used by every Taylor coefficient
lies in the first purchased material window. -/
theorem ReachedGaussianTarget.coefficient_compact_centers (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) :
    (H₁.coefficient R E₀ order j C i a).compactCenters⊆(R i.val).packet.window :=
  ((R i.val).gaussian_unit_with_prices (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose_spec.2.2.2.1

/-- On the signed material cylinder the normalized weight is the
actual stage density divided by its purchased price. The Gaussian
tuple keeps the joint angle/width/space price. The Gaussian price
does not acquire a power of the magnitude of the signed density. -/
theorem ReachedGaussianTarget.paid_ground_host (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (N:ℕ)
    (v:{s:ℝ//0<s}) (small:(v:ℝ)≤1) (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
    let X:=Θ×(ℝ×Model)
    let A:GrowingPrimaryMenu (Fin 1) X n:=originalPositionMenu G a row
    let gaussian:=fun x:X=>
      let mark:=row.raw x
      (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))
    ∀Z:Set X,(∀p∈Z,p.1∈P.commonBody ∧ |p.2.1|≤1 ∧ p.2.2∈row.compactCenters) →
      WeightedJetBound N v Z row.density densityFee →
      (∀K⊆P.window,P.JointCoefficientPrice N v K jointFee) →
      let gain:=max 1 densityFee
      WeightedJetBound N v Z (fun p=>normalizedGroundParameter gain (A.mark p)) (max 1 jointFee) ∧
      ∀p∈Z,|(A.mark p).width|≤1 ∧ |(A.mark p).weight|≤gain ∧
        ‖((A.mark p).frequency,((A.mark p).damping,((A.mark p).chirp,
          ((A.mark p).realCoeff 0,(A.mark p).imagCoeff 0))))‖≤value ∧
        ∀y:Model,rate*‖y‖^2≤(A.mark p).damping y y := by
  intro G P row Θ X A gaussian Z whereZ densityPrice allCenters gain
  have gp:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  have actual:=H₁.coefficient_original_parameters R E₀ order j C i a
  have originalJoint:=(allCenters row.compactCenters (H₁.coefficient_compact_centers R E₀ order j C i a))
    a (G.menu a).size row.raw (fun θ hθ z hz d=>actual.1 ⟨θ,hθ⟩ z hz d) 0
  have jointPrice:WeightedJetBound N v Z gaussian jointFee:=
    ⟨originalJoint.1,fun k hk x hx=>originalJoint.2 k hk x ⟨(whereZ x hx).1,(whereZ x hx).2.2⟩⟩
  let widthL:X→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Model).comp
    (ContinuousLinearMap.snd ℝ Θ (ℝ×Model))
  have widNorm:‖widthL‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x=>by
    simpa only [one_mul] using (le_max_left ‖x.2.1‖ ‖x.2.2‖).trans (le_max_right ‖x.1‖ ‖x.2‖))
  have widthPaid:WeightedJetBound N v Z widthL 1:=by
    simpa only [max_self] using weighted_jet_linear_map widthL Z v small N 1 1 zero_le_one
      (fun p hp=>by simpa only [Real.norm_eq_abs] using (whereZ p hp).2.1) widNorm
  have densityPaid:=normalized_density_jets row.density row.smoothDensity Z v N densityFee densityPrice
  have split:=weighted_jet_pair widthL (fun p=>row.density p/gain) isOpen_univ
    widthL.contDiff.contDiffOn (row.smoothDensity.div_const gain).contDiffOn (subset_univ Z)
    v N widthPaid densityPaid
  have gaussianSmooth:ContDiff ℝ ∞ gaussian:=row.smooth.frequency.prodMk
    (row.smooth.damping.prodMk (row.smooth.chirp.prodMk
      ((row.smooth.realCoeff 0).prodMk (row.smooth.imagCoeff 0))))
  have combined:=weighted_jet_pair (fun p:X=>(widthL p,row.density p/gain)) gaussian isOpen_univ
    (widthL.contDiff.prodMk (row.smoothDensity.div_const gain)).contDiffOn
    gaussianSmooth.contDiffOn (subset_univ Z) v N split jointPrice
  have hostEq (p:X) (hp:p∈Z):
      (fun x=>normalizedGroundParameter gain (A.mark x)) =ᶠ[𝓝 p]
        (fun x:X=>((widthL x,row.density x/gain),gaussian x)):=by
    obtain ⟨theta,wid,center⟩:=whereZ p hp
    have germ:=actual.1 ⟨p.1,theta⟩ p.2.2 center p.2.1
    filter_upwards [germ] with x hx
    change (( (row.raw x).width,(row.density x*(row.raw x).weight)/gain),gaussian x)=_
    rw [hx]
    simp only [widthL,one_smul,mul_one] <;> rfl
  have host:WeightedJetBound N v Z (fun p=>normalizedGroundParameter gain (A.mark p)) (max 1 jointFee):=by
    refine ⟨zero_le_one.trans (le_max_left _ _),?_⟩
    intro k hk p hp
    rw [((hostEq p hp).iteratedFDeriv ℝ k).eq_of_nhds]
    simpa only [max_self] using combined.2 k hk p hp
  have point(p:X)(hp:p∈Z) :
      |(A.mark p).width|≤1 ∧ |(A.mark p).weight|≤gain ∧
      ‖((A.mark p).frequency,((A.mark p).damping,((A.mark p).chirp,
        ((A.mark p).realCoeff 0,(A.mark p).imagCoeff 0))))‖≤value ∧
      ∀y:Model,rate*‖y‖^2≤(A.mark p).damping y y:=by
    obtain ⟨theta,wid,center⟩:=whereZ p hp
    have param:=(actual.2 rate value early ⟨p.1,theta⟩ p.2.2 center p.2.1)
    have eqn:=(actual.1 ⟨p.1,theta⟩ p.2.2 center p.2.1).self_of_nhds
    have w:(A.mark p).width=p.2.1:=congrArg PolynomialMark.width eqn
    have wt:(row.raw p).weight=1:=congrArg PolynomialMark.weight eqn
    have absWeight:|row.density p|≤gain:=by
      have zeroCost:|row.density p|≤densityFee:=by
        simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
          using densityPrice.2 0 (Nat.zero_le N) p hp
      exact zeroCost.trans (le_max_right _ _)
    refine ⟨by simpa only [w] using wid,?_,param.2 0,param.1⟩
    change |row.density p*(row.raw p).weight|≤gain
    simpa only [wt,mul_one] using absWeight
  exact ⟨host,point⟩

theorem ReachedGaussianTarget.paid_ground_slot (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (ν:ℝ) (posν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (N q:ℕ)
    (v:{s:ℝ//0<s}) (small:(v:ℝ)≤1) (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
    let X:=Θ×(ℝ×Model)
    let A:GrowingPrimaryMenu (Fin 1) X n:=originalPositionMenu G a row
    let gaussian:=fun x:X=>
      let mark:=row.raw x
      (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))
    ∀Z:Set X,(∀p∈Z,p.1∈P.commonBody ∧ |p.2.1|≤1 ∧ p.2.2∈row.compactCenters) →
      WeightedJetBound N v Z row.density densityFee →
      (∀K⊆P.window,P.JointCoefficientPrice N v K jointFee) →
      let gain:=max 1 densityFee
      let B:=gain*((N.factorial:ℝ)*groundParameterPrice rate value positive ν posν test slot N q*(max 1 jointFee)^N)
      ∀p∈Z,∀y:Model,∀k≤N,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k (translatedPacketSlot A slot) (p,y)‖≤
        B*Real.exp (-(rate/2)*‖y‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,(v:ℝ)^k*‖iteratedFDeriv ℝ k
        (cutTranslatedPacketSlot A slot (d^ν)-translatedPacketSlot A slot) (p,y)‖≤
        d^q*(B*Real.exp (-(rate/2)*‖y‖^2)) := by
  intro G P row Θ X A gaussian Z whereZ densityPrice allCenters gain B
  have gp:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨host,point⟩:=H₁.paid_ground_host R E₀ order j C i a rate value positive early N v small
    densityFee jointFee Z whereZ densityPrice allCenters
  have bound:=physical_ground_slot_price A rate value positive cut rfl rfl rfl ν posν test slot N q
    v small gain (max 1 jointFee) gp host point
  simpa only [max_assoc,max_left_comm,max_comm,max_self] using bound

/-- Every width belongs to the certified native buffer above the same
original center domain. The unit density still is the original
constant material sheet density, even at nonzero width. -/
theorem ReachedGaussianPartition.unitPacket_cylinder (order:ℕ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) :
    let u:=E₀.unitPacket R order i a
    u.buffer=(Prod.snd:ℝ×Model→Model) ⁻¹' (E₀.equation R i).domain ∧
        u.density=(fun _=>((R i.val).packet.density a:ℝ)) := by
  have spec:=((R i.val).gaussian_unit_with_prices (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose_spec
  exact ⟨spec.2.1,spec.2.2.1⟩

/-- The actual ground Hessian on a sheet depends on its material
point and angular translation, and is constant in its width. The
same width-zero lower bound therefore holds at every real width. -/
theorem ReachedGaussianTarget.coefficient_damping_all_widths (order j:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    let G:=E₀.gaussian R order i
    let unit:=E₀.unitPacket R order i a
    let row:=H₁.coefficient R E₀ order j C i a
    row.buffer=(Prod.snd:ℝ×Model→Model) ⁻¹' (E₀.equation R i).domain ∧
    row.raw=unit.raw ∧ ∀θ:(R i.val).packet.commonBody,∀z:(E₀.equation R i).domain,∀d:ℝ,
      (row.raw (θ.val,(d,z.val))).damping=(row.raw (θ.val,(0,z.val))).damping ∧
      ∀y:Model,row.floor.choose*‖y‖^2≤(row.raw (θ.val,(d,z.val))).damping y y := by
  intro G unit row
  have cylinder:row.buffer=(Prod.snd:ℝ×Model→Model) ⁻¹' (E₀.equation R i).domain :=
    (E₀.unitPacket_cylinder R order i a).1
  refine ⟨cylinder,rfl,?_⟩
  intro θ z d
  have buf (s:ℝ):(s,z.val)∈row.buffer:=by rw [cylinder]; exact z.property
  have mark (s:ℝ):
      (row.raw (θ.val,(s,z.val))).damping=((G.menu a).mark θ (s,z.val)).damping:=
    congrArg PolynomialMark.damping (row.marks (s,z.val) (buf s) θ)
  have actual:((G.menu a).mark θ (d,z.val)).damping=((G.menu a).mark θ (0,z.val)).damping:=rfl
  have same:=(mark d).trans (actual.trans (mark 0).symm)
  refine ⟨same,?_⟩
  intro y
  rw [same]
  exact row.floor.choose_spec.2 (θ.val,((0:ℝ),z.val)) ⟨θ.property,rfl,row.contains z.property⟩ y

/-- A lower bound for the actual sheet at zero width holds on the full
signed coefficient cylinder at every width. This uses the charged
angular mark itself, independently of the auxiliary coefficient floor. -/
theorem ReachedGaussianTarget.coefficient_sheet_damping (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (rate:ℝ)
    (floor:∀ θ:(R i.val).packet.commonBody,∀ z:(E₀.equation R i).domain,∀ y:Model,
      rate*‖y‖^2≤(((E₀.gaussian R order i).menu a).mark θ (0,z.val)).damping y y) :
    let row:=H₁.coefficient R E₀ order j C i a
    ∀ θ:(R i.val).packet.commonBody,∀ z:(E₀.equation R i).domain,∀d:ℝ,∀y:Model,
      rate*‖y‖^2≤(row.raw (θ.val,(d,z.val))).damping y y := by
  intro row θ z d y
  obtain ⟨buffer,_,damp⟩:=H₁.coefficient_damping_all_widths R E₀ order j C i a
  have zero:((0:ℝ),z.val)∈row.buffer:=by rw [buffer];exact z.property
  rw [(damp θ z d).1,congrArg PolynomialMark.damping (row.marks (0,z.val) zero θ)]
  exact floor θ z y

/-- The source derivatives are priced up through the supplied width,
without shrinking to a width chosen from continuity at zero. This
works on the exact signed extension used in each global stage. -/
theorem ReachedGaussianTarget.coefficient_full_width_jet_price (order j:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (cap:ℝ) :
    let G:=E₀.gaussian R order i
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let row:=H₁.coefficient R E₀ order j C i a
    (∀d:ℝ,∀z∈K,(d,z)∈row.buffer) ∧ ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J:ℕ),
      let read:=translatedPacketSlot (originalPositionMenu G a row) slot
      ContDiff ℝ ∞ read ∧ ∃B>0,∀θ:(R i.val).packet.commonBody,∀d,|d|≤cap→∀z∈K,∀y:Model,∀k≤J,
        ‖iteratedFDeriv ℝ k read ((θ.val,(d,z)),y)‖≤B*Real.exp (-(row.floor.choose/4)*‖y‖^2) := by
  intro G K row
  obtain ⟨buffer,_,damp⟩:=H₁.coefficient_damping_all_widths R E₀ order j C i a
  have inside:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  refine ⟨?_,?_⟩
  · intro d z hz
    rw [buffer]
    exact inside hz
  have price:=original_slot_price_at_width G a row K (isCompact_closedBall _ _) cap
    (fun θ ht d _ z hz y=>
      (mul_le_mul_of_nonneg_right (half_le_self row.floor.choose_spec.1.le) (sq_nonneg _)).trans
        ((damp ⟨θ,ht⟩ ⟨z,inside hz⟩ d).2 y))
  intro test slot J read
  obtain ⟨smooth,B,positive,fee⟩:=price test slot J
  exact ⟨smooth,B,positive,fun θ=>fee θ.val θ.property⟩

/-- Admission of an already fixed amplitude, in either band, is
equivalent to two concrete tests on the original installation tube. -/
theorem ReachedGaussianPartition.band_plan_admission (order:ℕ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    {x h₀:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (hh:0<h₀) :
    let G:=E₀.gaussian R order i
    let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let d:=Real.sqrt (h₀^x)
    d≤(Q.plan a).cap ↔ d≤(G.plan a).tube.cap ∧ h₀^(x/2-P.β)≤(G.plan a).tube.cap := by
  intro G Q d
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  change d≤powerPlanCap (G.plan a).tube.cap (2*P.β/x) ↔ _
  rw [powerPlanCap_iff (G.plan a).tube.positive dd (physical_band_radius P band).2.1,
    ((physical_band_radius P band).2.2 h₀ hh).2]

theorem ReachedGaussianPartition.band_stage_offset_buffer (order j:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    {x h₀:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (hh:0<h₀)
    (L:ℝ) (fee:h₀^(x/2-P.β)*L≤E₀.width i.val/2) :
    let d:=Real.sqrt (h₀^x)
    let row:=H₁.coefficient R E₀ order j C i a
    ∀z∈closedBall (R i.val).center (E₀.width i.val/2),∀y:Model,‖(h₀^P.β)•y‖≤L→
      ∀s∈Icc (0:ℝ) d,(s,z-s•y)∈row.buffer := by
  intro d row z hz y hy s hs
  have ratio:d/(h₀^P.β)=h₀^(x/2-P.β):=P.growing_radius_identity hh
  have center:=power_offset_collar_of_ratio (R i.val).center (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _))
    (Real.rpow_pos_of_pos hh _) (by simpa only [ratio] using fee) hz hy hs
  rw [(H₁.coefficient_damping_all_widths R E₀ order j C i a).1]
  exact ((E₀.buffer i.val).2 center).1


/-- The material half-ball must absorb every center translation
`d / d^ν` times the support radius. This cap uses only the original
ball and cutoff. It is common to all signed Taylor stages. -/
def materialTrackCap (r L ν:ℝ) : ℝ := min 1 ((r/(2*L))^((1-ν)⁻¹))

theorem materialTrackCap_positive {r L ν:ℝ} (hr:0<r) (hL:0<L) :
    0<materialTrackCap r L ν :=
  lt_min one_pos (Real.rpow_pos_of_pos (div_pos hr (by positivity)) _)

theorem materialTrackCap_iff {r L ν d:ℝ} (hr:0<r) (hL:0<L) (hd:0<d) (small:ν<1) :
    d≤materialTrackCap r L ν ↔ d≤1 ∧ (d/d^ν)*L≤r/2 := by
  let b:=r/(2*L)
  have hb:0<b:=div_pos hr (by positivity)
  have tpos:0<1-ν:=sub_pos.mpr small
  have identity:d^(1-ν)=d/d^ν:=by rw [Real.rpow_sub hd,Real.rpow_one]
  have scale:b*L=r/2:=by dsimp [b]; field_simp [hL.ne'] <;> ring
  change d≤min 1 (b^((1-ν)⁻¹)) ↔ _
  rw [le_min_iff]
  apply and_congr_right
  intro _
  constructor
  · intro limit
    have raised:=Real.rpow_le_rpow hd.le limit tpos.le
    rw [Real.rpow_inv_rpow hb.le tpos.ne',identity] at raised
    exact (mul_le_mul_of_nonneg_right raised hL.le).trans_eq scale
  · intro limit
    have gain:d^(1-ν)≤b:=by
      rw [identity]
      exact le_of_mul_le_mul_right (limit.trans_eq scale.symm) hL
    have raised:=Real.rpow_le_rpow (Real.rpow_nonneg hd.le _) gain (inv_nonneg.mpr tpos.le)
    rwa [Real.rpow_rpow_inv hd.le tpos.ne'] at raised

/-- The slab for an elected signed coefficient is certified by the
same cylindrical extension that built its table. Only its material
width and the true cutoff support enter the cap. -/
theorem ReachedGaussianTarget.coefficient_material_slab (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (ν:ℝ) (small:ν<1) :
    let G:=E₀.gaussian R order i
    let c:=(R i.val).center
    let r:=E₀.width i.val
    MaterialWidthSlab G a (H₁.coefficient R E₀ order j C i a) c r ν
      (materialTrackCap r (materialCutoffBound G a) ν) := by
  intro G c r
  let row:=H₁.coefficient R E₀ order j C i a
  let L:=materialCutoffBound G a
  have hr:0<r:=(E₀.buffer i.val).1
  have hL:0<L:=zero_lt_one.trans_le (materialCutoffBound_one G a)
  have inside:closedBall c r⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  obtain ⟨cyl,_,damp⟩:=H₁.coefficient_damping_all_widths R E₀ order j C i a
  refine ⟨materialTrackCap_positive hr hL,min_le_left _ _,?_,?_,?_⟩
  · intro d _ z hz
    rw [cyl]
    exact inside hz
  · intro θ hθ d _ z hz y
    exact (mul_le_mul_of_nonneg_right (half_le_self row.floor.choose_spec.1.le) (sq_nonneg _)).trans
      ((damp ⟨θ,hθ⟩ ⟨z,inside hz⟩ d).2 y)
  · intro d hd z hz y hy s hs
    exact power_offset_collar_of_ratio c hd.1 (Real.rpow_pos_of_pos hd.1 _)
      ((materialTrackCap_iff hr hL hd.1 small).mp hd.2).2 hz hy hs


/-- The density of the selected physical sheet depends only on its center.
Pulling its derivatives to the product space costs only the actual constant
Haar density from that same room. -/
theorem ReachedGaussianTarget.coefficient_density_spatial_price (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (J:ℕ) (v:{s:ℝ//0<s}) (K:Set Model) (fee:ℝ)
    (bought:WeightedJetBound J v K (H₁.densityRead R E₀ order j C i a) fee) :
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    WeightedJetBound J v (packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ K)) row.density ((packet.density a:ℝ)*fee) := by
  intro packet row
  let gain:ℝ:=packet.density a
  have gn:0≤gain:=(packet.density a).property
  let Θ:=(l:Fin packet.count)→NativeMarkSource 96 (packet.arity l)
  let proj:(Θ×(ℝ×Model))→L[ℝ]Model:=(ContinuousLinearMap.snd ℝ ℝ Model).comp
    (ContinuousLinearMap.snd ℝ Θ (ℝ×Model))
  let f:=H₁.densityRead R E₀ order j C i a
  have reg:ContDiff ℝ ∞ f:=(H₁.densityRead_spec R E₀ order j C i a).1
  have eqn:row.density=gain • (f∘proj):=by
    funext p
    change row.density (p.1,(p.2.1,p.2.2))=gain*f p.2.2
    rw [H₁.coefficient_unit_density R E₀ order j C i a p.1 p.2.1 p.2.2,
      (E₀.unitPacket_cylinder R order i a).2]
    exact mul_comm _ _
  have normP:‖proj‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
    simpa only [one_mul] using (le_max_right ‖p.2.1‖ ‖p.2.2‖).trans (le_max_right ‖p.1‖ ‖p.2‖))
  refine ⟨mul_nonneg gn bought.1,?_⟩
  intro k hk p hp
  have jet:=proj.iteratedFDerivWithin_comp_right (reg.contDiffOn (s:=univ)) uniqueDiffOn_univ
    (by simpa only [preimage_univ] using (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ:Set (Θ×(ℝ×Model)))))
    (Set.mem_univ (proj p)) (i:=k) (by simp)
  simp only [preimage_univ,iteratedFDerivWithin_univ] at jet
  have contract:‖iteratedFDeriv ℝ k (f∘proj) p‖≤‖iteratedFDeriv ℝ k f (proj p)‖:=by
    rw [jet]
    apply ((iteratedFDeriv ℝ k f (proj p)).norm_compContinuousLinearMap_le (fun _:Fin k=>proj)).trans
    have hprod:(∏_i:Fin k,‖proj‖)≤1:=by
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using pow_le_one₀ (norm_nonneg proj) normP
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (norm_nonneg (iteratedFDeriv ℝ k f (proj p)))
  rw [eqn,iteratedFDeriv_const_smul_apply' ((reg.comp proj.contDiff).contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg gn]
  calc
    _ = gain*((v:ℝ)^k*‖iteratedFDeriv ℝ k (f∘proj) p‖) := by ring
    _ ≤ gain*fee := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left contract (pow_nonneg v.property.le _)).trans (bought.2 k hk (proj p) hp.2.2)) gn

/-- All tests for a fixed amplitude are readings of the original
installation tube and the original material ball. -/
def ReachedGaussianPartition.admitsBand (order:ℕ) {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (x h₀:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) : Prop :=
  let G:=E₀.gaussian R order i
  let d:=Real.sqrt (h₀^x)
  d≤1 ∧ d≤(G.plan a).tube.cap ∧ h₀^(x/2-P.β)≤(G.plan a).tube.cap ∧
    h₀^(x/2-P.β)*materialCutoffBound G a≤E₀.width i.val/2

theorem ReachedGaussianPartition.admitsBand_iff (order:ℕ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (hh:0<h₀)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    let G:=E₀.gaussian R order i
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let d:=Real.sqrt (h₀^x)
    E₀.admitsBand R order P x h₀ i a ↔
      d≤materialTrackCap (E₀.width i.val) (materialCutoffBound G a) ν ∧ d≤(Q.plan a).cap := by
  intro G ν Q d
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have width:=materialTrackCap_iff (E₀.buffer i.val).1 (zero_lt_one.trans_le (materialCutoffBound_one G a))
    dd (physical_band_radius P band).2.1
  rw [width,E₀.band_plan_admission R order i a P band hh,((physical_band_radius P band).2.2 h₀ hh).2]
  unfold admitsBand
  tauto

/-- The full weighted observation of the admitted source has a price
with explicit dependence on its signed density, the prior joint Gaussian
price and the mass of its original angular law. It applies at the already
chosen amplitude and uses the two original band exponents. -/
theorem ReachedGaussianTarget.paid_integrated_source (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ closedBall c w)
    let N₀:=J+(q+1)
    let ν:=2*P.β/x
    let B:=(max 1 densityFee)*((N₀.factorial:ℝ)*groundParameterPrice rate value positive ν
      (physical_band_radius P band).1 test slot N₀ (q+1)*(max 1 jointFee)^N₀)
    WeightedJetBound N₀ v Z row.density densityFee →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K jointFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a →
    let d:=Real.sqrt (h₀^x)
    let f:=fun z:Model=>(∫y:Model,movingCutAngularSlot G a row slot d (h₀^P.β) z y)-
      ∑l∈Finset.range (q+1),d^l*((l.factorial:ℝ)⁻¹*
        ∫y:Model,iteratedDeriv l (movingAngularSlot G a row slot z y) 0)
    ContDiffOn ℝ J f (ball c (w/2)) ∧ ∀z∈ball c (w/2),∀k≤J,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k f z‖≤(d/(v:ℝ))^(q+1)*
        ((1+G.law₀.real univ)*B*materialTaylorOffsetFactor ν rate q)*
          ∫y:Model,Real.exp (-(rate/16)*‖y‖^2) := by
  intro G packet row c w Z N₀ ν B density joint h₀ hh bandAdmitted d f
  have allowed:=physical_band_radius P band
  have hprice:0<groundParameterPrice rate value positive ν allowed.1 test slot N₀ (q+1):=
    (ground_parameter_slot_prices rate value positive ν allowed.1 test slot N₀ (q+1)).choose_spec.1
  have bpos:0<B:=by
    dsimp only [B]
    exact mul_pos (zero_lt_one.trans_le (le_max_left _ _))
      (mul_pos (mul_pos (by positivity) hprice) (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _))
  have inside:closedBall c w⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have fits:closedBall c w⊆row.compactCenters:=inside.trans
    (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  have prices:=H₁.paid_ground_slot R E₀ order j C i a cut rate value positive early ν allowed.1
    test slot N₀ (q+1) v one densityFee jointFee Z
    (fun p hp=>⟨hp.1,abs_le.mpr hp.2.1,fits hp.2.2⟩) density joint
  let W:=H₁.coefficient_material_slab R E₀ order j C i a ν allowed.2.1
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have bought:=((E₀.admitsBand_iff R order P band hh i a).mp bandAdmitted).1
  let factor:=(d/(v:ℝ))^(q+1)*((1+G.law₀.real univ)*B*materialTaylorOffsetFactor ν rate q)
  have factor_pos:0≤factor:=by
    dsimp only [factor,materialTaylorOffsetFactor]
    have hm:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
    positivity
  let env:=fun y:Model=>factor*Real.exp (-(rate/16)*‖y‖^2)
  have envInt:Integrable env:=(integrable_floor_gaussian n (div_pos positive (by norm_num : 0<(16:ℝ)))).const_mul factor
  have estimate (k:ℕ) (hk:k≤J) (z:Model) (hz:z∈closedBall c (w/2)) (y:Model):
      (v:ℝ)^k*‖movingCutSlotSpatialJet G a row slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a row slot k z y) d‖≤env y:=by
    have tracks:=power_spatial_jet_from_slot_prices G ν allowed.1 allowed.2.1 a row c (E₀.buffer i.val).1 W
      rate positive test slot k q v one B bpos (fun θ hθ s hs u hu y' b hb=>
        prices (θ,(s,u)) ⟨hθ,abs_le.mp (hs.trans W.one),hu⟩ y' b (hb.trans (Nat.add_le_add_right hk _)))
    simpa only [env,factor,mul_assoc] using tracks d ⟨dd,bought⟩ z hz y
  have out:=material_integrated_error_from_envelope G ν allowed.1 allowed.2.1 a row c
    (E₀.buffer i.val).1 inside test slot J q v d dd env
    (fun y=>mul_nonneg factor_pos (Real.exp_pos _).le) envInt estimate
  have radius:d^ν=h₀^P.β:=(allowed.2.2 h₀ hh).1
  simpa only [radius,env,integral_const_mul,factor,f] using out


/-- The native cubature error for an uncut frozen coefficient of a
reached density. For a prescribed lattice order N every one of the
N+n+2 integrals uses the same q-jet of the true material map. -/
theorem ReachedGaussianTarget.frozen_material_coefficient_price (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (q k:ℕ)
    (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1) (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let A:=originalPositionMenu G a row
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let Z:=P.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ K)
    let gain:=max 1 densityFee
    let L:=max 1 jointFee
    let price:=fun b:ℕ=>(frozen_gaussian_width_coefficient rate value positive test slot q k b).choose
    WeightedJetBound q v Z row.density densityFee →
    (∀S⊆P.window,P.JointCoefficientPrice q v S jointFee) →
    ∀z∈K,
      let coeff:=fun y:Model=>(v:ℝ)^q • iteratedDeriv q (frozenSlotTrack G.law₀ (translatedPacketSlot A slot) k z y) 0
      ContDiff ℝ ∞ coeff ∧ ∀b,∀y:Model,‖iteratedFDeriv ℝ b coeff y‖≤
        gain*G.law₀.real univ*price b*L^q*Real.exp (-(rate/4)*‖y‖^2) := by
  classical
  intro G P row A K Z gain L price density joint z hz coeff
  letI:=G.law₀_finite
  have inside:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have fits:K⊆row.compactCenters:=inside.trans
    (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  obtain ⟨host,point⟩:=H₁.paid_ground_host R E₀ order j C i a rate value positive early q v one
    densityFee jointFee Z (fun p hp=>⟨hp.1,abs_le.mpr hp.2.1,fits hp.2.2⟩) density joint
  have atZero (θ:P.commonBody):(θ.val,((0:ℝ),z))∈Z:=⟨θ.property,⟨by norm_num,zero_le_one⟩,hz⟩
  let source:=fun y:Model=>iteratedDeriv q (frozenSlotTrack G.law₀ (translatedPacketSlot A slot) k z y) 0
  let weight:=(v:ℝ)^q
  have hgain:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  have hL:1≤L:=le_max_left _ _
  let fee:=fun l:ℕ=>gain*G.law₀.real univ*price l*L^q
  have normalize (b:ℕ): ContDiff ℝ ∞ source ∧ ∀l≤b,∀y:Model,
      weight*‖iteratedFDeriv ℝ l source y‖≤fee b*Real.exp (-(rate/4)*‖y‖^2):=by
    apply original_frozen_haar_coefficient G.law₀ G.compactAngle rate value positive test slot q k b A
      cut rfl rfl rfl z v gain L hgain hL
    · intro θ hθ
      have pt:=point (θ,(0,z)) (atZero ⟨θ,hθ⟩)
      exact normalizedGroundParameter_mem gain rate value (A.mark (θ,(0,z))) hgain
        pt.1 pt.2.1 pt.2.2.1 pt.2.2.2
    · intro θ hθ l hl
      exact host.2 l hl (θ,(0,z)) (atZero ⟨θ,hθ⟩)
  have ss:ContDiff ℝ ∞ source:=(normalize 0).1
  have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have hFee (l:ℕ):0≤fee l:=by
    have pp:0<price l:=(frozen_gaussian_width_coefficient rate value positive test slot q k l).choose_spec.1
    have nl:0≤L:=zero_le_one.trans hL
    dsimp [fee]; positivity
  have bounded (b:ℕ) (y:Model):‖iteratedFDeriv ℝ b coeff y‖≤fee b*Real.exp (-(rate/4)*‖y‖^2):=by
    change ‖iteratedFDeriv ℝ b (weight • source) y‖≤_
    rw [iteratedFDeriv_const_smul_apply' (ss.contDiffAt.of_le (by simp)),norm_smul,
      Real.norm_of_nonneg (pow_nonneg v.property.le q)]
    exact (normalize b).2 b le_rfl y
  exact ⟨ss.const_smul weight,bounded⟩


/-- The native cubature error for an uncut frozen coefficient of a
reached density. For a prescribed lattice order N every one of the
N+n+2 integrals uses the same q-jet of the true material map. -/
theorem ReachedGaussianTarget.frozen_material_grid_price (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (q k N₁:ℕ)
    (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1) (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let A:=originalPositionMenu G a row
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let Z:=P.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ K)
    let gain:=max 1 densityFee
    let L:=max 1 jointFee
    let price:=fun b:ℕ=>(frozen_gaussian_width_coefficient rate value positive test slot q k b).choose
    let κ:=(exists_translated_lattice_quadrature_bound_banach n N₁).choose
    let budget:=κ*(∑l∈Finset.range (N₁+n+1+1),price l)*∫u:Model,Real.exp (-(rate/4)*‖u‖^2)
    WeightedJetBound q v Z row.density densityFee →
    (∀S⊆P.window,P.JointCoefficientPrice q v S jointFee) →
    ∀z∈K,∀ step:{t:ℝ//0<t},∀d:ℝ,0<d→(step:ℝ)≤d →
      let coeff:=fun y:Model=>(v:ℝ)^q • iteratedDeriv q (frozenSlotTrack G.law₀ (translatedPacketSlot A slot) k z y) 0
      ‖(((step:ℝ)/d)^n) • (∑'m:Fin n→ℤ,coeff (siteOffset d z (physicalLatticeSite (step:ℝ) m)))-
        ∫y:Model,coeff y‖≤((step:ℝ)/d)^N₁*(gain*G.law₀.real univ*L^q)*budget := by
  intro G P row A K Z gain L price κ budget density joint z hz step d hd fine coeff
  let fee:=fun b:ℕ=>gain*G.law₀.real univ*price b*L^q
  obtain ⟨reg,bounded⟩:=H₁.frozen_material_coefficient_price R E₀ order j C i a cut rate value positive early
    test slot q k v one densityFee jointFee density joint z hz
  have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have hFee (l:ℕ):0≤fee l:=by
    have pp:0<price l:=(frozen_gaussian_width_coefficient rate value positive test slot q k l).choose_spec.1
    have hl:0≤L:=zero_le_one.trans (le_max_left _ _)
    have hg:0≤gain:=zero_le_one.trans (le_max_left _ _)
    dsimp [fee];positivity
  have grid:=frozen_gaussian_grid (rate/4) (by linarith) N₁ coeff reg fee hFee bounded
    ((step:ℝ)/d) (div_pos step.property hd) ((div_le_one hd).mpr fine) (d⁻¹ • z)
  rw [show (fun m:Fin n→ℤ=>coeff (siteOffset d z (physicalLatticeSite (step:ℝ) m)))=
       (fun m=>coeff (d⁻¹ • z+((step:ℝ)/d) • nativeIntegerPoint m)) from
         funext (fun m=>congrArg coeff (siteOffset_grid z (step:ℝ) m))]
  apply grid.trans_eq
  dsimp only [budget,fee,κ]
  simp only [Finset.mul_sum,Finset.sum_mul]
  ring



/-- One lattice rule for the whole Taylor polynomial. All offsets in
the rule come from the same physical center grid. The cost is uniform
when the width d lies within the purchased material scale v. -/
theorem ReachedGaussianTarget.frozen_material_polynomial_grid (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (q k N₁:ℕ)
    (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1) (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let A:=originalPositionMenu G a row
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let Z:=P.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ K)
    let gain:=max 1 densityFee
    let L:=max 1 jointFee
    let fee:=fun b:ℕ=>gain*G.law₀.real univ*
      (∑l:Fin (q+1),(frozen_gaussian_width_coefficient rate value positive test slot l.val k b).choose*L^l.val)
    let κ:=(exists_translated_lattice_quadrature_bound_banach n N₁).choose
    WeightedJetBound q v Z row.density densityFee →
    (∀S⊆P.window,P.JointCoefficientPrice q v S jointFee) →
    ∀z∈K,∀d:ℝ,0<d→d≤(v:ℝ) →
      let poly:=fun y:Model=>materialTaylorPolynomial q
        (frozenSlotTrack G.law₀ (translatedPacketSlot A slot) k z y) d
      ContDiff ℝ ∞ poly ∧ (∀b,∀y:Model,‖iteratedFDeriv ℝ b poly y‖≤fee b*Real.exp (-(rate/4)*‖y‖^2)) ∧
      ∀step:{s:ℝ//0<s},(step:ℝ)≤d →
        ‖(((step:ℝ)/d)^n) • (∑'m:Fin n→ℤ,poly (siteOffset d z (physicalLatticeSite (step:ℝ) m)))-
          ∫y:Model,poly y‖ ≤ κ*((step:ℝ)/d)^N₁*(∑l∈Finset.range (N₁+n+1+1),fee l)*
            ∫y:Model,Real.exp (-(rate/4)*‖y‖^2) := by
  classical
  intro G P row A K Z gain L fee κ density joint z hz d hd small poly
  let Jj:=Fin (q+1)
  let raw:=fun (l:Jj) (y:Model)=>(v:ℝ)^l.val • iteratedDeriv l.val
    (frozenSlotTrack G.law₀ (translatedPacketSlot A slot) k z y) 0
  let weight:=fun l:Jj=>(d/(v:ℝ))^l.val*(l.val.factorial:ℝ)⁻¹
  let price:=fun (l:Jj) (b:ℕ)=>(frozen_gaussian_width_coefficient rate value positive test slot l.val k b).choose
  have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have gainNN:0≤gain:=zero_le_one.trans (le_max_left _ _)
  have lNN:0≤L:=zero_le_one.trans (le_max_left _ _)
  have pp (l:Jj) (b:ℕ):0<price l b:=
    (frozen_gaussian_width_coefficient rate value positive test slot l.val k b).choose_spec.1
  have weightBounds (l:Jj):0≤weight l ∧ weight l≤1:=by
    have fac:1≤(l.val.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos l.val
    refine ⟨mul_nonneg (pow_nonneg (div_nonneg hd.le v.property.le) _) (by positivity),?_⟩
    exact mul_le_one₀ (pow_le_one₀ (div_nonneg hd.le v.property.le) ((div_le_one v.property).mpr small))
      (by positivity) (inv_le_one_of_one_le₀ fac)
  have each (l:Jj):ContDiff ℝ ∞ (raw l) ∧ ∀b,∀y:Model,
      ‖iteratedFDeriv ℝ b (raw l) y‖≤gain*G.law₀.real univ*price l b*L^l.val*Real.exp (-(rate/4)*‖y‖^2):=by
    have lq:l.val≤q:=by have :=l.isLt;omega
    apply H₁.frozen_material_coefficient_price R E₀ order j C i a cut rate value positive early test
      slot l.val k v one densityFee jointFee _ _ z hz
    · exact ⟨density.1,fun b hb=>density.2 b (hb.trans lq)⟩
    · intro S sub label size original same t
      have bought:=joint S sub label size original same t
      exact ⟨bought.1,fun b hb=>bought.2 b (hb.trans lq)⟩
  have eqn:poly=fun y:Model=>∑l:Jj,weight l • raw l y:=by
    funext y
    change materialTaylorPolynomial q _ d= _
    unfold materialTaylorPolynomial
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [weight,raw]
    rw [smul_smul]
    congr 1
    rw [div_pow]
    field_simp [v.property.ne']
  have reg:ContDiff ℝ ∞ poly:=by rw [eqn]; exact ContDiff.sum (fun l _=>(each l).1.const_smul _)
  have bounded (b:ℕ) (y:Model):‖iteratedFDeriv ℝ b poly y‖≤fee b*Real.exp (-(rate/4)*‖y‖^2):=by
    rw [eqn,iteratedFDeriv_fun_sum_apply (fun l _=>((each l).1.const_smul (weight l)).contDiffAt.of_le (by simp))]
    apply (norm_sum_le _ _).trans
    change _≤(gain*G.law₀.real univ*∑l:Jj,price l b*L^l.val)*Real.exp (-(rate/4)*‖y‖^2)
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    rw [iteratedFDeriv_const_smul_apply' ((each l).1.contDiffAt.of_le (by simp)),norm_smul,
      Real.norm_of_nonneg (weightBounds l).1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (weightBounds l).2).trans
      ((each l).2 b y)).trans_eq (by ring)
  have nn (b:ℕ):0≤fee b:=by
    apply mul_nonneg (mul_nonneg gainNN mass)
    exact Finset.sum_nonneg fun l _=>mul_nonneg (pp l b).le (pow_nonneg lNN _)
  refine ⟨reg,bounded,?_⟩
  intro step hs
  simpa only [siteOffset_grid] using frozen_gaussian_grid (rate/4) (by linarith) N₁ poly reg fee nn bounded
    ((step:ℝ)/d) (div_pos step.property hd) ((div_le_one hd).mpr hs) (d⁻¹ • z)


theorem ReachedGaussianTarget.paid_frozen_offset_taylor (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ closedBall c w)
    let N₀:=J+(q+1)
    let ν:=2*P.β/x
    let B:=(max 1 densityFee)*((N₀.factorial:ℝ)*groundParameterPrice rate value positive ν
      (physical_band_radius P band).1 test slot N₀ (q+1)*(max 1 jointFee)^N₀)
    WeightedJetBound N₀ v Z row.density densityFee →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K jointFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a →
    let d:=Real.sqrt (h₀^x)
    let K:=closedBall c w
    let F:=translatedPacketSlot (originalPositionMenu G a row) slot
    let Fcut:=cutTranslatedPacketSlot (originalPositionMenu G a row) slot (h₀^P.β)
    let capPrice:=(1+G.law₀.real univ)*B*(1+((q+1).factorial:ℝ)*
      Real.exp (1+1/(2*(rate/4)))/(q.factorial:ℝ))
    ∀z∈K,∀k≤J,∀y:Model,z-d•y∈K →
      (v:ℝ)^k*‖frozenSlotTrack G.law₀ Fcut k z y d-
        materialTaylorPolynomial q (frozenSlotTrack G.law₀ F k z y) d‖≤
        (d/(v:ℝ))^(q+1)*capPrice*Real.exp (-(rate/8)*‖y‖^2) := by
  intro G packet row c w Z N₀ ν B density joint h₀ hh bandAdmitted d K F Fcut capPrice
  letI:=G.law₀_finite
  let allowed:=physical_band_radius P band
  have hprice:0<groundParameterPrice rate value positive ν allowed.1 test slot N₀ (q+1):=
    (ground_parameter_slot_prices rate value positive ν allowed.1 test slot N₀ (q+1)).choose_spec.1
  have bpos:0<B:=by
    dsimp only [B]
    exact mul_pos (zero_lt_one.trans_le (le_max_left _ _))
      (mul_pos (mul_pos (by positivity) hprice) (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _))
  have inside:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have fits:K⊆row.compactCenters:=inside.trans
    (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  have prices:=H₁.paid_ground_slot R E₀ order j C i a cut rate value positive early ν allowed.1
    test slot N₀ (q+1) v one densityFee jointFee Z
    (fun p hp=>⟨hp.1,abs_le.mpr hp.2.1,fits hp.2.2⟩) density joint
  let W:=H₁.coefficient_material_slab R E₀ order j C i a ν allowed.2.1
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have bought:=((E₀.admitsBand_iff R order P band hh i a).mp bandAdmitted).1
  have radius:d^ν=h₀^P.β:=(allowed.2.2 h₀ hh).1
  intro z hz k hk y hy
  have point:=frozen_slot_taylor_on_centers G ν allowed.1 allowed.2.1 a row c (E₀.buffer i.val).1 W
    rate positive test slot k q v one B bpos (fun θ hθ s hs u hu yy l hl=>
      prices (θ,(s,u)) ⟨hθ,abs_le.mp (hs.trans W.one),hu⟩ yy l (hl.trans (Nat.add_le_add_right hk _)))
    d ⟨dd,bought⟩ z hz y hy
  simpa only [radius,Fcut,capPrice,F] using point


/-- Outside the true elected ball every frozen offset derivative of
the cutoff vanishes, including derivatives of the cutoff itself. -/
private theorem frozenSlotTrack_zero_outside {Ω:Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    [FiniteDimensional ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω}
    (μ:Measure ↥Kθ) [IsFiniteMeasure μ] (compact:IsCompact Kθ)
    (A:GrowingPrimaryMenu (Fin 1) (Ω×(ℝ×Model)) n) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (k:ℕ) (z y:Model) (d ρ:ℝ)
    (miss:ρ•y∉tsupport A.cutoff) :
    frozenSlotTrack μ (cutTranslatedPacketSlot A slot ρ) k z y d=0 := by
  rw [frozenSlotTrack_eq μ compact _ (cutTranslatedPacketSlot_regular A test slot ρ)]
  have «near»:∀ᶠ t:Model in 𝓝 y,ρ•t∉tsupport A.cutoff:=
    (continuous_const.smul continuous_id).continuousAt.preimage_mem_nhds
      ((isClosed_tsupport A.cutoff).isOpen_compl.mem_nhds miss)
  have germ:(fun u:Model=>∫θ:Kθ,cutTranslatedPacketSlot A slot ρ ((θ.val,(d,z-d•y)),u) ∂μ)=ᶠ[𝓝 y]
      (fun _=>0):=by
    filter_upwards [«near»] with u hu
    simp only [show (fun θ:Kθ=>cutTranslatedPacketSlot A slot ρ ((θ.val,(d,z-d•y)),u))=0 from
      funext (fun _=>cutTranslatedPacketSlot_off A test slot hu),integral_zero]
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  simp


theorem ReachedGaussianTarget.paid_frozen_offset_global (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ closedBall c w)
    let N₀:=J+(q+1)
    let ν:=2*P.β/x
    let B:=(max 1 densityFee)*((N₀.factorial:ℝ)*groundParameterPrice rate value positive ν
      (physical_band_radius P band).1 test slot N₀ (q+1)*(max 1 jointFee)^N₀)
    WeightedJetBound N₀ v Z row.density densityFee →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K jointFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a →
    let d:=Real.sqrt (h₀^x)
    let K:=closedBall c w
    let F:=translatedPacketSlot (originalPositionMenu G a row) slot
    let Fcut:=cutTranslatedPacketSlot (originalPositionMenu G a row) slot (h₀^P.β)
    let capPrice:=(1+G.law₀.real univ)*B*(1+((q+1).factorial:ℝ)*
      Real.exp (1+1/(2*(rate/4)))/(q.factorial:ℝ))
    (d≤(v:ℝ)) → ∀z∈closedBall c (w/2),∀k≤J,
      let actual:=fun y:Model=>frozenSlotTrack G.law₀ Fcut k z y d
      let poly:=fun y:Model=>materialTaylorPolynomial q (frozenSlotTrack G.law₀ F k z y) d
      let large:=max 1 densityFee*G.law₀.real univ*∑l:Fin (q+1),
        (frozen_gaussian_width_coefficient rate value positive test slot l.val k 0).choose*(max 1 jointFee)^l.val
      let escape:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))
      let radiusPrice:=(d/(v:ℝ))^(q+1)*(capPrice+large*escape)
      (∀y:Model,z-d•y∉K→actual y=0 ∧ 1≤‖d^ν • y‖) ∧
        (∀y:Model,‖(v:ℝ)^k • (actual y-poly y)‖≤radiusPrice*Real.exp (-(rate/8)*‖y‖^2)) ∧
        ‖∫y:Model,(v:ℝ)^k • (actual y-poly y)‖≤radiusPrice*∫y:Model,Real.exp (-(rate/8)*‖y‖^2) := by
  intro G packet row c w Z N₀ ν B density joint h₀ hh bandAdmitted d K F Fcut capPrice small z hz k hk actual poly large escape radiusPrice
  letI:=G.law₀_finite
  let W:=H₁.coefficient_material_slab R E₀ order j C i a ν (physical_band_radius P band).2.1
  have posν:0<ν:=(physical_band_radius P band).1
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have bought:=((E₀.admitsBand_iff R order P band hh i a).mp bandAdmitted).1
  have hw:= (E₀.buffer i.val).1
  have hzK:z∈K:=closedBall_subset_closedBall (half_le_self hw.le) hz
  have radius:d^ν=h₀^P.β:=((physical_band_radius P band).2.2 h₀ hh).1
  have wr:0≤(v:ℝ)^k:=pow_nonneg v.property.le _
  let factor:=(d/(v:ℝ))^(q+1)
  have fn:0≤factor:=pow_nonneg (div_nonneg dd.le v.property.le) _
  have largeNN:0≤large:=by
    dsimp only [large]
    have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
    apply mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) mass)
    apply Finset.sum_nonneg
    intro l _
    exact mul_nonneg (frozen_gaussian_width_coefficient rate value positive test slot l.val k 0).choose_spec.1.le
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have escNN:0≤escape:=by dsimp only [escape]; positivity
  have bpos:0<B:=by
    have price:0<groundParameterPrice rate value positive ν posν test slot N₀ (q+1):=
      (ground_parameter_slot_prices rate value positive ν posν test slot N₀ (q+1)).choose_spec.1
    dsimp only [B];positivity
  have capNN:0≤capPrice:=by
    have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
    dsimp only [capPrice]; positivity
  have smaller:q≤N₀:=by dsimp [N₀];omega
  have reduceJoint:∀S⊆packet.window,packet.JointCoefficientPrice q v S jointFee:=by
    intro S sub label size original same l
    have h:=joint S sub label size original same l
    exact ⟨h.1,fun j hj=>h.2 j (hj.trans smaller)⟩
  have reduceDensity:WeightedJetBound q v Z row.density densityFee:=
    ⟨density.1,fun l hl=>density.2 l (hl.trans smaller)⟩
  have polynomial:=H₁.frozen_material_polynomial_grid R E₀ order j C i a cut rate value positive early
    test slot q k 0 v one densityFee jointFee reduceDensity reduceJoint z hzK d dd small
  have zero (y:Model) (out:z-d•y∉K):actual y=0 ∧ 1≤‖d^ν • y‖:=by
    have escape:materialCutoffBound G a<‖d^ν • y‖:=lt_of_not_ge (fun hit:‖d^ν • y‖≤materialCutoffBound G a=>
      out (W.track d ⟨dd,bought⟩ z hz y hit d ⟨dd.le,le_rfl⟩))
    have missing:d^ν • y∉tsupport (G.menu a).cutoff:=fun hy=>(not_le_of_gt escape) (materialCutoffBound_support G a _ hy)
    refine ⟨?_,(materialCutoffBound_one G a).trans escape.le⟩
    exact frozenSlotTrack_zero_outside G.law₀ G.compactAngle (originalPositionMenu G a row) test slot k z y d
      (h₀^P.β) (by simpa only [←radius] using missing)
  have total (y:Model):‖(v:ℝ)^k • (actual y-poly y)‖≤radiusPrice*Real.exp (-(rate/8)*‖y‖^2):=by
    rw [norm_smul,Real.norm_of_nonneg wr]
    by_cases inside:z-d•y∈K
    · have paid:=H₁.paid_frozen_offset_taylor R E₀ order j C i a cut P band rate value positive early
        test slot J q v one densityFee jointFee density joint h₀ hh bandAdmitted z hzK k hk y inside
      apply paid.trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg largeNN escNN)) fn) (Real.exp_pos _).le
    · have endpt:=zero y inside
      rw [endpt.1,zero_sub,norm_neg]
      have pb:‖poly y‖≤large*Real.exp (-(rate/4)*‖y‖^2):=by
        simpa only [norm_iteratedFDeriv_zero] using polynomial.2.1 0 y
      have decay:=escaping_power_gaussian ν posν (q+1) (show 0<rate/4 by linarith)
        ⟨dd,bought.trans W.one⟩ y endpt.2
      rw [show rate/4/2=rate/8 by ring] at decay
      have size:d≤d/(v:ℝ):=(le_div_iff₀ v.property).mpr (mul_le_of_le_one_right dd.le one)
      calc
        _≤large*Real.exp (-(rate/4)*‖y‖^2):=(mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le one)).trans pb
        _≤large*(d^(q+1)*(escape*Real.exp (-(rate/8)*‖y‖^2))):=mul_le_mul_of_nonneg_left decay largeNN
        _=d^(q+1)*(large*escape)*Real.exp (-(rate/8)*‖y‖^2):=by ring
        _≤radiusPrice*Real.exp (-(rate/8)*‖y‖^2):=by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul (pow_le_pow_left₀ dd.le size _) (le_add_of_nonneg_left capNN)
            (mul_nonneg largeNN escNN) fn
  refine ⟨zero,total,?_⟩
  have inte:Integrable (fun y:Model=>radiusPrice*Real.exp (-(rate/8)*‖y‖^2)):=
    (integrable_floor_gaussian n (div_pos positive (by norm_num : 0<(8:ℝ)))).const_mul _
  simpa only [integral_const_mul] using norm_integral_le_of_norm_le inte (ae_of_all _ total)



/-- Compare a genuine compact site table to its center integral with
a Schwartz polynomial on the full translated lattice. Both errors use
the same Gaussian measure bound, including omitted integer sites. -/
private theorem original_slot_grid_join {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (K:Set Model) (compact:IsCompact K) (step:{s:ℝ//0<s}) (d:ℝ) (z:Model) (hd:0<d) (fine:(step:ℝ)≤d)
    (rate:ℝ) (pos:0<rate) (actual poly:Model→B) (ca:Continuous actual) (cp:Continuous poly)
    (δ γ err:ℝ) (dpos:0≤δ) (gpos:0≤γ)
    (bounded:∀y,‖actual y-poly y‖≤δ*Real.exp (-rate*‖y‖^2))
    (polyBound:∀y,‖poly y‖≤γ*Real.exp (-rate*‖y‖^2))
    (outside:∀m:Fin n→ℤ,physicalLatticeSite (step:ℝ) m∉K→
      actual (siteOffset d z (physicalLatticeSite (step:ℝ) m))=0)
    (quadrature:‖(((step:ℝ)/d)^n) •
      (∑'m:Fin n→ℤ,poly (siteOffset d z (physicalLatticeSite (step:ℝ) m)))-∫y:Model,poly y‖≤err) :
    let mass:=(exists_original_gaussian_grid_mass n rate pos).choose
    ‖(((step:ℝ)/d)^n) • (∑m∈physicalLatticeSites K compact step,
      actual (siteOffset d z (physicalLatticeSite (step:ℝ) m)))-∫y:Model,actual y‖≤
      δ*(mass+∫y:Model,Real.exp (-rate*‖y‖^2))+err := by
  classical
  intro mass
  let mesh:=((step:ℝ)/d)^n
  let offset:=fun m:Fin n→ℤ=>siteOffset d z (physicalLatticeSite (step:ℝ) m)
  let φ:=fun y:Model=>Real.exp (-rate*‖y‖^2)
  let rest:=fun y:Model=>actual y-poly y
  let sold:=exists_original_gaussian_grid_mass n rate pos
  have bill:=sold.choose_spec.2 step d z hd fine
  have g:Summable (fun m=>φ (offset m)):=bill.1
  have gauss:=integrable_floor_gaussian n pos
  have ss {hat:Model→B} {D₁:ℝ} (bound:∀y,‖hat y‖≤D₁*φ y) :
      Summable (fun m=>hat (offset m)):=by
    have ns:Summable (fun m=>‖hat (offset m)‖):=
      Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun m=>bound (offset m)) (g.mul_left D₁)
    exact ns.of_norm
  have ii {hat:Model→B} {D₁:ℝ} (ct:Continuous hat) (bound:∀y,‖hat y‖≤D₁*φ y) :
      Integrable hat:= (gauss.const_mul D₁).mono' ct.aestronglyMeasurable (ae_of_all _ bound)
  have ps:=ss polyBound
  have rs:=ss bounded
  have pi:=ii cp polyBound
  have ri:=ii (ca.sub cp) bounded
  have full (y:Model):rest y+poly y=actual y:=sub_add_cancel _ _
  have rnorm:Summable (fun m=>‖rest (offset m)‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun m=>bounded (offset m)) (g.mul_left δ)
  have massRest:‖mesh • (∑'m,rest (offset m))‖≤δ*mass:=by
    have nn:0≤mesh:=pow_nonneg (div_nonneg step.property.le hd.le) _
    rw [norm_smul,Real.norm_of_nonneg nn]
    calc
      _≤mesh*(∑'m,‖rest (offset m)‖):=mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm rnorm) nn
      _≤mesh*(∑'m,δ*φ (offset m)):=mul_le_mul_of_nonneg_left
        (rnorm.tsum_le_tsum (fun m=>bounded (offset m)) (g.mul_left δ)) nn
      _=δ*(mesh*∑'m,φ (offset m)):=by rw [tsum_mul_left];ring
      _≤_:=mul_le_mul_of_nonneg_left bill.2.1 dpos
  have integralRest:‖∫y:Model,rest y‖≤δ*∫y:Model,φ y:=by
    simpa only [integral_const_mul] using norm_integral_le_of_norm_le (gauss.const_mul δ) (ae_of_all _ bounded)
  have truncate:(∑m∈physicalLatticeSites K compact step,actual (offset m))=
      (∑'m,rest (offset m))+(∑'m,poly (offset m)):=by
    rw [←rs.tsum_add ps]
    simp only [full]
    exact (tsum_eq_sum (fun m hm=>outside m (fun h=>hm ((mem_physicalLatticeSites K compact step m).mpr h)))).symm
  have integ:(∫y:Model,actual y)=(∫y:Model,rest y)+∫y:Model,poly y:=by
    rw [←integral_add ri pi]; simp only [full]
  change ‖mesh • (∑m∈physicalLatticeSites K compact step,actual (offset m))-_‖≤_
  rw [truncate,integ,smul_add]
  let a:=mesh • (∑'m,rest (offset m))
  let b:=mesh • (∑'m,poly (offset m))-(∫y:Model,poly y)
  let e:=∫y:Model,rest y
  rw [show mesh • (∑'m,rest (offset m))+mesh • (∑'m,poly (offset m))-
      ((∫y:Model,rest y)+∫y:Model,poly y)=a+b-e by dsimp [a,b,e];abel]
  apply (norm_sub_le _ _).trans
  apply (add_le_add_right (norm_add_le _ _) _).trans
  exact (add_le_add (add_le_add massRest quadrature) integralRest).trans_eq (by dsimp [φ];ring)


theorem ReachedGaussianTarget.fixed_center_slot_lattice_error (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q Ngrid:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ closedBall c w)
    let N₀:=J+(q+1)
    let ν:=2*P.β/x
    let B:=(max 1 densityFee)*((N₀.factorial:ℝ)*groundParameterPrice rate value positive ν
      (physical_band_radius P band).1 test slot N₀ (q+1)*(max 1 jointFee)^N₀)
    WeightedJetBound N₀ v Z row.density densityFee →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K jointFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a →
    let d:=Real.sqrt (h₀^x)
    let K:=closedBall c w
    let F:=translatedPacketSlot (originalPositionMenu G a row) slot
    let Fcut:=cutTranslatedPacketSlot (originalPositionMenu G a row) slot (h₀^P.β)
    let capPrice:=(1+G.law₀.real univ)*B*(1+((q+1).factorial:ℝ)*
      Real.exp (1+1/(2*(rate/4)))/(q.factorial:ℝ))
    (d≤(v:ℝ)) → ∀z∈closedBall c (w/2),∀k≤J,
      let actual:=fun y:Model=>frozenSlotTrack G.law₀ Fcut k z y d
      let poly:=fun y:Model=>materialTaylorPolynomial q (frozenSlotTrack G.law₀ F k z y) d
      let large:=max 1 densityFee*G.law₀.real univ*∑l:Fin (q+1),
        (frozen_gaussian_width_coefficient rate value positive test slot l.val k 0).choose*(max 1 jointFee)^l.val
      let escape:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))
      let radiusPrice:=(d/(v:ℝ))^(q+1)*(capPrice+large*escape)
      let fee:=fun b:ℕ=>max 1 densityFee*G.law₀.real univ*
        ∑l:Fin (q+1),(frozen_gaussian_width_coefficient rate value positive test slot l.val k b).choose*(max 1 jointFee)^l.val
      let κ:=(exists_translated_lattice_quadrature_bound_banach n Ngrid).choose
      let mass:=(exists_original_gaussian_grid_mass n (rate/8) (by positivity)).choose
      let cost:=κ*(∑l∈Finset.range (Ngrid+n+1+1),fee l)*∫y:Model,Real.exp (-(rate/4)*‖y‖^2)
      let field:=fun (c₁ x':Model)=>∫θ:packet.commonBody,Fcut ((θ.val,(d,c₁)),siteOffset d x' c₁) ∂G.law₀
      ∀step:{s:ℝ//0<s},(step:ℝ)≤d →
        let sites:=physicalLatticeSites K (isCompact_closedBall _ _) step
        let jet:=fun c₁:Model=>iteratedFDeriv ℝ k (field c₁) z
        ‖((v:ℝ)*d)^k • ((((step:ℝ)/d)^n) • (∑m∈sites,jet (physicalLatticeSite (step:ℝ) m))-
            (d^n)⁻¹ • ∫c₁:Model,jet c₁)‖≤
          radiusPrice*(mass+∫y:Model,Real.exp (-(rate/8)*‖y‖^2))+((step:ℝ)/d)^Ngrid*cost := by
  classical
  intro G packet row c w Z N₀ ν B density joint h₀ hh bandAdmitted d K F Fcut capPrice small z hz k hk
    actual poly large escape radiusPrice fee κ mass cost field step fine sites jet
  letI:=G.law₀_finite
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have hzK:z∈K:=closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) hz
  let mesh:=((step:ℝ)/d)^n
  let sc:=(v:ℝ)^k
  have scNN:0≤sc:=pow_nonneg v.property.le _
  have smallSC:sc≤1:=pow_le_one₀ v.property.le one
  let offset:=fun m:Fin n→ℤ=>siteOffset d z (physicalLatticeSite (step:ℝ) m)
  have lower:q≤N₀:=by dsimp only [N₀];omega
  have reduce:∀S⊆packet.window,packet.JointCoefficientPrice q v S jointFee:=by
    intro S sub label size orig same l
    have a:=joint S sub label size orig same l
    exact ⟨a.1,fun j hj=>a.2 j (hj.trans lower)⟩
  have frozen:=H₁.frozen_material_polynomial_grid R E₀ order j C i a cut rate value positive early
    test slot q k Ngrid v one densityFee jointFee ⟨density.1,fun b hb=>density.2 b (hb.trans lower)⟩
    reduce z hzK d dd small
  have remainder:=H₁.paid_frozen_offset_global R E₀ order j C i a cut P band rate value positive early
    test slot J q v one densityFee jointFee density joint h₀ hh bandAdmitted small z hz k hk
  have out (m:Fin n→ℤ) (miss:physicalLatticeSite (step:ℝ) m∉K):sc • actual (offset m)=0:=by
    rw [(remainder.1 (offset m) (by simpa only [offset,offset_original_site dd.ne'] using miss)).1,smul_zero]
  have rNN:0≤radiusPrice:=by
    have b₁:0≤radiusPrice*Real.exp (-(rate/8)*‖(0:Model)‖^2):=
      (norm_nonneg _).trans (remainder.2.1 0)
    simpa using b₁
  have fNN:0≤fee 0:=by
    simpa using (norm_nonneg _).trans (frozen.2.1 0 0)
  have envelope (y:Model):‖sc • poly y‖≤fee 0*Real.exp (-(rate/8)*‖y‖^2):=by
    rw [norm_smul,Real.norm_of_nonneg scNN]
    apply (mul_le_of_le_one_left (norm_nonneg _) smallSC).trans
    apply (by simpa only [norm_iteratedFDeriv_zero] using frozen.2.1 0 y : ‖poly y‖≤_).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [positive]) (sq_nonneg _))) fNN
  have ca:Continuous actual:=by
    let F₀:=packetFrozenJet k Fcut
    have sf:=packetFrozenJet_smooth k (cutTranslatedPacketSlot_regular (originalPositionMenu G a row) test slot (h₀^P.β))
    let read:=fun q:((l:Fin packet.count)→NativeMarkSource 96 (packet.arity l))×Model=>
      F₀ ((q.1,(d,z-d•q.2)),q.2)
    have smooth:ContDiff ℝ ∞ read:=sf.comp (by dsimp;fun_prop)
    letI : CompactSpace packet.commonBody:=isCompact_iff_compactSpace.mp G.compactAngle
    exact (angularIntegral_smooth G.law₀ ((↑):packet.commonBody→_) continuous_subtype_val read smooth).continuous
  have grid:‖mesh • (∑'m:Fin n→ℤ,sc • poly (offset m))-∫y:Model,sc • poly y‖≤
      ((step:ℝ)/d)^Ngrid*cost:=by
    rw [tsum_const_smul,integral_smul,smul_comm mesh sc,←smul_sub,norm_smul,Real.norm_of_nonneg scNN]
    apply (mul_le_of_le_one_left (norm_nonneg _) smallSC).trans
    apply (frozen.2.2 step fine).trans_eq
    dsimp [cost];ring
  have joined:=original_slot_grid_join K (isCompact_closedBall _ _) step d z dd fine
    (rate/8) (by positivity) (fun y=>sc • actual y) (fun y=>sc • poly y) (ca.const_smul _)
    (frozen.1.continuous.const_smul _) radiusPrice (fee 0) _ rNN fNN
    (fun y=>by rw [←smul_sub];exact remainder.2.1 y) envelope out grid
  let H:=fun p₁:Model×Model=>∫θ:packet.commonBody,Fcut ((θ.val,(d,p₁.1)),p₁.2) ∂G.law₀
  let TJ:=frozenSiteTensor H k
  have fixed (c₁:Model):TJ (c₁,siteOffset d z c₁)=d^k • jet c₁:=
    (frozenSiteTensor_physical H ⟨d,dd⟩ k c₁ z).symm
  have shape (y:Model):actual y=shiftedBanachSource TJ d z y:=
    frozenSlotTrack_eq G.law₀ G.compactAngle Fcut (cutTranslatedPacketSlot_regular _ test slot _)
      k z y d
  have value (m:Fin n→ℤ):sc • actual (offset m)=((v:ℝ)*d)^k • jet (physicalLatticeSite (step:ℝ) m):=by
    rw [shape,shiftedBanachSource,offset,offset_original_site dd.ne',fixed,smul_smul,mul_pow]
  have center:(∫y:Model,sc • actual y)=((v:ℝ)*d)^k • ((d^n)⁻¹ • ∫c₁:Model,jet c₁):=by
    rw [integral_smul]
    simp_rw [shape]
    rw [shiftedBanachSource_original_volume TJ dd z]
    simp_rw [fixed]
    rw [integral_smul,smul_comm ((d^n)⁻¹) (d^k),smul_smul,mul_pow]
  change ‖mesh • (∑m∈sites,sc • actual (offset m))-(∫y:Model,sc • actual y)‖≤_ at joined
  simp_rw [value] at joined
  rw [←Finset.smul_sum,smul_comm mesh (((v:ℝ)*d)^k),center,←smul_sub] at joined
  exact joined

theorem ReachedGaussianTarget.paid_frozen_lattice_taylor (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ closedBall c w)
    let N₀:=J+(q+1)
    let ν:=2*P.β/x
    let B:=(max 1 densityFee)*((N₀.factorial:ℝ)*groundParameterPrice rate value positive ν
      (physical_band_radius P band).1 test slot N₀ (q+1)*(max 1 jointFee)^N₀)
    WeightedJetBound N₀ v Z row.density densityFee →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K jointFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a →
    let d:=Real.sqrt (h₀^x)
    let K:=closedBall c w
    let compact:IsCompact K:=isCompact_closedBall _ _
    let F:=translatedPacketSlot (originalPositionMenu G a row) slot
    let Fcut:=cutTranslatedPacketSlot (originalPositionMenu G a row) slot (h₀^P.β)
    let capPrice:=(1+G.law₀.real univ)*B*(1+((q+1).factorial:ℝ)*
      Real.exp (1+1/(2*(rate/4)))/(q.factorial:ℝ))
    let latticeCap:=(exists_original_physical_gaussian_lattice_mass n (rate/8)
      (div_pos positive (by norm_num : 0<(8:ℝ)))).choose
    ∀(step:{s:ℝ//0<s}), (step:ℝ)≤d → ∀z∈K,∀k≤J,
      let offset:=fun m:Fin n→ℤ=>siteOffset d z (physicalLatticeSite (step:ℝ) m)
      let read:=fun m:Fin n→ℤ=>d^k • iteratedFDeriv ℝ k
        (fun x':Model=>∫θ:packet.commonBody,Fcut ((θ.val,(d,physicalLatticeSite (step:ℝ) m)),
          siteOffset d x' (physicalLatticeSite (step:ℝ) m)) ∂G.law₀) z
      let frozen:=fun m:Fin n→ℤ=>materialTaylorPolynomial q (frozenSlotTrack G.law₀ F k z (offset m)) d
      ‖(((step:ℝ)/d)^n) • (∑m∈physicalLatticeSites K compact step,(v:ℝ)^k • (read m-frozen m))‖≤
        (d/(v:ℝ))^(q+1)*capPrice*latticeCap := by
  intro G packet row c w Z N₀ ν B density joint h₀ hh bandAdmitted d K compact F Fcut capPrice latticeCap
  letI:=G.law₀_finite
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have hprice:0<groundParameterPrice rate value positive ν (physical_band_radius P band).1 test slot N₀ (q+1):=
    (ground_parameter_slot_prices rate value positive ν (physical_band_radius P band).1 test slot N₀ (q+1)).choose_spec.1
  have bpos:0<B:=by dsimp only [B];positivity
  have angle:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have co:0≤capPrice:=by dsimp only [capPrice]; positivity
  let mass:=exists_original_physical_gaussian_lattice_mass n (rate/8)
    (div_pos positive (by norm_num : 0<(8:ℝ)))
  intro step hs z hz k hk offset read frozen
  apply original_physical_lattice_gaussian_sum_price (rate/8) latticeCap
    ((d/(v:ℝ))^(q+1)*capPrice) (mul_nonneg (pow_nonneg (div_nonneg dd.le v.property.le) _) co)
    K compact step d z dd (mass.choose_spec.2 K compact step d z dd hs)
  intro m hm
  let source:=physicalLatticeSite (step:ℝ) m
  have src:source∈K:=(mem_physicalLatticeSites K compact step m).mp hm
  have recenter:z-d•offset m=source:=offset_original_site dd.ne' z source
  have reg:ContDiff ℝ ∞ Fcut:=cutTranslatedPacketSlot_regular _ test slot _
  have atSite:frozenSlotTrack G.law₀ Fcut k z (offset m) d=read m:=by
    let sampled:=fun t₁:Model×Model=>∫θ:packet.commonBody,Fcut ((θ.val,(d,t₁.1)),t₁.2) ∂G.law₀
    calc
      _=frozenSiteTensor sampled k (source,offset m):=by
        simpa only [recenter,frozenSiteTensor,sampled] using
          (frozenSlotTrack_eq G.law₀ G.compactAngle Fcut reg k z (offset m) d)
      _=read m:=(frozenSiteTensor_physical sampled ⟨d,dd⟩ k source z).symm
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg v.property.le _),←atSite]
  exact H₁.paid_frozen_offset_taylor R E₀ order j C i a cut P band rate value positive early
    test slot J q v one densityFee jointFee density joint h₀ hh bandAdmitted z hz k hk (offset m) (recenter.symm ▸ src)

end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
