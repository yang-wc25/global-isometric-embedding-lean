import CriticalEmbedding.Coefficients.Shape.FixedWidthSlots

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

section ReachedPositivePacketSampling

open Correction.Phase1

/-- The two global band positions at a physical center, with the
spatial mass, original sheet density, and solved positive intensity
included once in the square of their amplitude. -/
def ReachedGaussianPartition.chargedBandPrimary (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (d space:ℝ) (c:Model) :
    GlobalSamplingPrimary ((R i.val).packet.commonBody) n M :=
  let G:=E₀.gaussian R order i
  let ν:=2*par.β/x
  let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let V:=materialAmplitudePrimary ((Q.plan a).family d c) (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1
  V.reweight (fun _=>space*((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c))

theorem ReachedGaussianPartition.chargedBandPrimary_row (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (d space:ℝ) (hd:0<d) (nn:0≤space)
    (c:Model) (hc:c∈(E₀.equation R i).domain) :
    let P:=(R i.val).packet
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let strength:=E₀.actualStrength R order p C i a d
    let α:=E₀.amplitude R i
    let sm:=((E₀.amplitude_data R).1 i).1
    let U:=E₀.chargedBandPrimary R order p C par band i a d space c
    ∀θ:P.commonBody,∀z u v:Model,U.chartMean (site.chart (owner i.val)) θ z u v=
      space*reachedPositiveHermitianRead Q a unit strength α sm u v d z (siteOffset d z c) θ := by
  intro P G ν Q unit strength α sm U θ z u v
  let e:=site.chart (owner i.val)
  let V:=materialAmplitudePrimary ((Q.plan a).family d c) α sm
  let X:=E₀.sharedTargets R order C 0
  let row:=X.coefficient R E₀ order 0 C i a
  have compactCenter:c∈row.compactCenters:=interior_subset ((X.thick R E₀ order 0 C i a) (subset_closure hc))
  have wt:(unit.raw (θ.val,(d,c))).weight=1:=
    congrArg PolynomialMark.weight (((X.coefficient_original_parameters R E₀ order 0 C i a).1 θ c compactCenter d).eq_of_nhds)
  have buffer:(d,c)∈unit.buffer:=by
    change (d,c)∈(E₀.unitPacket R order i a).buffer
    rw [(E₀.unitPacket_cylinder R order i a).1]
    exact hc
  have native:((Q.menu a).mark θ (d,c)).weight=1:=
    (congrArg PolynomialMark.weight (unit.marks (d,c) buffer θ)).symm.trans wt
  have den:unit.density (θ.val,(d,c))=(P.density a:ℝ):=congrFun (E₀.unitPacket_cylinder R order i a).2 _
  let b:=space*(P.density a:ℝ)*max 0 (strength c)
  have nonneg:0≤b:=mul_nonneg (mul_nonneg nn (P.density a).property) (le_max_left _ _)
  have scaled:=V.chartMean_reweight (fun _=>b) (fun _=>nonneg) e θ z
  rw [reachedPositiveHermitianRead_scale,materialPlanHermitianRead,offset_original_site hd.ne',den,native,mul_one]
  change (U.chartMean e θ z) u v=space*(max 0 (strength c)*((P.density a:ℝ)*(V.chartMean e θ z u v)))
  rw [show U.chartMean e θ z=b • V.chartMean e θ z from scaled]
  change b*(V.chartMean e θ z u v)=_
  dsimp only [b]
  ring

private theorem fixed_angular_error_jets {A X T:Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    {μ:Measure T} [IsFiniteMeasure μ] (Q:OriginalAngularAtoms μ)
    (key:T→A) (ck:Continuous key) (f:A×X→ℝ) (regular:ContDiff ℝ ∞ f) :
    let F:=fun z:X=>Q.read (fun θ=>f (key θ,z))-∫θ,f (key θ,z) ∂μ
    ContDiff ℝ ∞ F ∧ ∀m:ℕ,∀z:X,iteratedFDeriv ℝ m F z=
      Q.read (fun θ=>iteratedFDeriv ℝ m (fun u:X=>f (key θ,u)) z)-
        ∫θ,iteratedFDeriv ℝ m (fun u:X=>f (key θ,u)) z ∂μ := by
  classical
  intro F
  have node (θ:T):ContDiff ℝ ∞ (fun z:X=>f (key θ,z)):=regular.comp (contDiff_const.prodMk contDiff_id)
  have finite:ContDiff ℝ ∞ (fun z:X=>Q.read (fun θ=>f (key θ,z))):=by
    exact ContDiff.sum (s:=Finset.univ) (fun i _=>(node (Q.point i)).const_smul (Q.weight i))
  have mean:ContDiff ℝ ∞ (fun z:X=>∫θ,f (key θ,z) ∂μ):=contDiff_infty.mpr fun k=>
    (compact_fixed_parameter_regular_jet μ key ck f regular k 0).1
  refine ⟨finite.sub mean,fun m z=>?_⟩
  change iteratedFDeriv ℝ m ((fun u:X=>Q.read (fun θ=>f (key θ,u)))-(fun u:X=>∫θ,f (key θ,u) ∂μ)) z=_
  rw [iteratedFDeriv_sub_apply (finite.contDiffAt.of_le (by simp)) (mean.contDiffAt.of_le (by simp)),
    compact_fixed_parameter_jet μ key ck f regular m z]
  congr 1
  change iteratedFDeriv ℝ m (fun u:X=>∑i,Q.weight i • f (key (Q.point i),u)) z=_
  rw [iteratedFDeriv_fun_sum_apply
    (f:=fun i (u:X) => Q.weight i • f (key (Q.point i),u)) (u:=Finset.univ)
    (fun i _ => ((node (Q.point i)).const_smul (Q.weight i)).contDiffAt.of_le (by simp))]
  apply Finset.sum_congr rfl
  intro i _
  exact iteratedFDeriv_const_smul_apply' ((node (Q.point i)).contDiffAt.of_le (by simp))

/-- Four physical slots with a common observer multiplier are averaged
with the very same finite atoms and original angular law. -/
private theorem fixed_angular_error_sum {T I:Type*} [Fintype I]
    [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [T2Space T]
    {μ:Measure T} [IsFiniteMeasure μ] (Q:OriginalAngularAtoms μ)
    (f:I→T→ℝ) (continuous:∀i,Continuous (f i)) (a:I→ℝ) (s:ℝ) :
    Q.read (fun θ=>s*∑i,a i*f i θ)-(∫θ,s*∑i,a i*f i θ ∂μ)=
      s*∑i,a i*(Q.read (f i)-∫θ,f i θ ∂μ) := by
  classical
  have int(i):Integrable (f i) μ:=(continuous i).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have sum:Q.read (fun θ=>∑i,a i*f i θ)=∑i,a i*Q.read (f i):=by
    change (∑j,Q.weight j*(∑i,a i*f i (Q.point j)))=∑i,a i*(∑j,Q.weight j*f i (Q.point j))
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _;apply Finset.sum_congr rfl
    intro j _;ring
  have finite:Q.read (fun θ=>s*∑i,a i*f i θ)=s*∑i,a i*Q.read (f i):=
    (Q.read_smul s _).trans (congrArg (s*·) sum)
  rw [finite,integral_const_mul,integral_finsetSum _ (fun i _=>(int i).const_mul _),←mul_sub]
  simp only [integral_const_mul,mul_sub,Finset.sum_sub_distrib]

def groundAngularSlotFee (rate value:ℝ) (positive:0<rate) (ν:ℝ) (hν:0<ν)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (degree m:ℕ)
    (mass gain cost coord:ℝ) : ℝ :=
  let J:=degree+1+m
  let profile:=2*gain*groundParameterPrice rate value positive ν hν test slot J 0
  mass*(2*(m.factorial:ℝ)*((J.factorial:ℝ)*profile*(max 1 cost)^J*coord^J)*
    coord^(degree+1)/(degree.factorial:ℝ))

/-- The charged real and imaginary fields of one physical site, read in any
two material directions. Each of the four terms keeps its derivative of the
actual mask. Only the fixed intensity at the chosen center multiplies the
angular quadrature error. -/
theorem ReachedGaussianPartition.charged_site_error_of_slot_prices
    (order p:ℕ) (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (rate value:ℝ) (positive:0<rate)
    {Θ:Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (law₁:Measure Θ) [IsFiniteMeasure law₁] (atoms:OriginalAngularAtoms law₁)
    (read:Θ→(R i.val).packet.commonBody) (ck:Continuous (fun θ=>(read θ).val))
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:E₀.admitsBand R order par x h i a) (test:Fin n) (u v:Model)
    (degree N:ℕ) (cost coord:ℝ)
    (slotsPaid:
      let P:=(R i.val).packet
      let G:=E₀.gaussian R order i
      let ν:=2*par.β/x
      let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
      let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
        (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
      let actual:=originalPositionMenu Q a unit
      let d:=Real.sqrt (h^x)
      ∀c∈(E₀.equation R i).domain,∀Y:Model,∀s:Fin 4,∀k≤N,
        let slot:=maskedMomentSlot u v s
        let jets:=fun θ:Θ=>iteratedFDeriv ℝ k
          (fun z:Model=>cutTranslatedPacketSlot actual slot (h^par.β) (((read θ).val,(d,c)),d⁻¹ • (z-c))) (c+d • Y)
        let fee:=groundAngularSlotFee rate value positive ν (physical_band_radius par band).1 test slot degree k
          (law₁.real univ) (max 1 (P.density a:ℝ)) cost coord
        (h^x)^k*‖atoms.read jets-∫θ,jets θ ∂law₁‖≤
          d^k*(fee*P.samplingRadius^(degree+1)*Real.exp (-(rate/2)*‖Y‖^2)))
    (w:{t:ℝ//0<t}) (within:Real.sqrt (h^x)≤(w:ℝ))
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1) (space:ℝ) (snn:0≤space) :
    let P:=(R i.val).packet
    let d:=Real.sqrt (h^x)
    let ν:=2*par.β/x
    let strength:=E₀.actualStrength R order p C i a d
    let amplitude:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amplitude*amplitude)
    let μ:=law₁
    let per:=fun (s:Fin 4)(k:ℕ)=>groundAngularSlotFee rate value positive ν (physical_band_radius par band).1
      test (maskedMomentSlot u v s) degree k (μ.real univ) (max 1 (P.density a:ℝ)) cost coord
    let B:=∑s:Fin 4,2^N*mask*(∑k:Fin (N+1),|per s k.val|)
    ∀c∈(E₀.equation R i).domain,∀Y:Model,c+d • Y∈(site.chart (owner i.val)).target →
      let U:=E₀.chargedBandPrimary R order p C par band i a d space c
      let e:=site.chart (owner i.val)
      let error:=fun z:Model=>atoms.read (fun θ=>U.chartMean e (read θ) z u v)-
        ∫θ:Θ,U.chartMean e (read θ) z u v ∂μ
      ∀k≤N,(h^x)^k*‖iteratedFDeriv ℝ k error (c+d • Y)‖≤
        d^k*(space*max 0 (strength c)*B*P.samplingRadius^(degree+1)*Real.exp (-(rate/2)*‖Y‖^2)) := by
  classical
  intro P d ν strength amplitude mask μ per B c hc Y point U e error
  let z:=c+d • Y
  let G:=E₀.gaussian R order i
  let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
    (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
  let actual:=originalPositionMenu Q a unit
  let α:=E₀.amplitude R i
  let sm:=((E₀.amplitude_data R).1 i).1
  let α₀:=materialChartPart e α
  let mult:=fun s:Fin 4=>scaledMaskedMultiplier α₀ (w:ℝ) u v s
  let jac:=space*max 0 (strength c)
  let tail:=P.samplingRadius^(degree+1)*Real.exp (-(rate/2)*‖Y‖^2)
  let scalar:=fun s:Fin 4=>d^(maskedMomentDegree s-maskedCutDerivativeCount s)*
    (d/(w:ℝ))^(maskedCutDerivativeCount s)
  let packet:=fun (s:Fin 4) (b:NativeMomentSpace P.arity×Model)=>
    cutTranslatedPacketSlot actual (maskedMomentSlot u v s) (h^par.β) ((b.1,(d,c)),d⁻¹ • (b.2-c))
  let delta:=fun (s:Fin 4) (q:Model)=>atoms.read (fun θ=>packet s ((read θ).val,q))-
    ∫θ:Θ,packet s ((read θ).val,q) ∂μ
  let term:=fun (s:Fin 4)(q:Model)=>scalar s • (mult s q • delta s q)
  let slotFee:=fun s:Fin 4=>∑k:Fin (N+1),|per s k.val|
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have h1:d≤1:=admitted.1
  let v₀:{t:ℝ//0<t}:=⟨d,dd⟩
  have nn:0≤jac:=mul_nonneg snn (le_max_left _ _)
  have tailNN:0≤tail:=mul_nonneg (pow_nonneg P.radius_pos.le _) (Real.exp_pos _).le
  have square:h^x=d^2:=(Real.sq_sqrt (Real.rpow_nonneg hp.le _)).symm
  have sc(s):ContDiff ℝ ∞ (packet s):=(cutTranslatedPacketSlot_regular actual test _ _).comp
    ((contDiff_fst.prodMk contDiff_const).prodMk ((contDiff_snd.sub contDiff_const).const_smul _))
  have integral(s):ContDiff ℝ ∞ (delta s) ∧ ∀k q,iteratedFDeriv ℝ k (delta s) q=
    atoms.read (fun θ=>iteratedFDeriv ℝ k (fun u:Model=>packet s ((read θ).val,u)) q)-
      ∫θ:Θ,iteratedFDeriv ℝ k (fun u:Model=>packet s ((read θ).val,u)) q ∂μ:=
    fixed_angular_error_jets atoms (fun θ=>(read θ).val) ck (packet s) (sc s)
  have coeffNN(s):0≤scalar s:=mul_nonneg (pow_nonneg dd.le _) (pow_nonneg (div_nonneg dd.le w.property.le) _)
  have coeffOne(s):scalar s≤1:=mul_le_one₀ (pow_le_one₀ dd.le h1)
    (pow_nonneg (div_nonneg dd.le w.property.le) _) (pow_le_one₀ (div_nonneg dd.le w.property.le)
      ((div_le_one w.property).mpr within))
  have split(s):scalar s*(w:ℝ)^(maskedCutDerivativeCount s)=d^(maskedMomentDegree s):=by
    have count:maskedCutDerivativeCount s≤maskedMomentDegree s:=by fin_cases s <;> decide
    dsimp only [scalar];rw [mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne'),
      ←pow_add,Nat.sub_add_cancel count]
  have legal:d∈Ioc (0:ℝ) (Q.plan a).cap:=⟨dd,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
  have buf:(d,c)∈unit.buffer:=by
    change (d,c)∈(E₀.unitPacket R order i a).buffer
    rw [(E₀.unitPacket_cylinder R order i a).1];exact hc
  have rad:Q.radius a d=h^par.β:=((physical_band_radius par band).2.2 h hp).1
  have center(q:Model):q-d • (d⁻¹ • (q-c))=c:=by
    rw [smul_smul,mul_inv_cancel₀ dd.ne',one_smul];abel
  have chartBase:z∈e.target:=point
  have same:error=ᶠ[𝓝 z] jac • (fun q=>∑s:Fin 4,term s q):=by
    filter_upwards [e.open_target.mem_nhds chartBase] with q hq
    let wgt:=fun s:Fin 4=>scalar s*mult s q
    have named(θ:Θ):
        U.chartMean e (read θ) q u v=jac*∑s:Fin 4,wgt s*packet s ((read θ).val,q):=by
      have rows:=materialPlanHermitianRead_slots Q a unit α sm test u v legal q (d⁻¹ • (q-c))
        hq (fun _=>by rw [center];exact buf) (read θ)
      dsimp only at rows
      rw [rad,center] at rows
      rw [E₀.chargedBandPrimary_row R order p C par band i a d space dd snn c hc (read θ) q u v]
      change space*reachedPositiveHermitianRead Q a unit strength α sm u v d q (d⁻¹ • (q-c)) (read θ)=_
      rw [reachedPositiveHermitianRead_scale,center,rows,←mul_assoc]
      apply congrArg (jac*·)
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [wgt,mult,scaledMaskedMultiplier,packet]
      rw [←split s];ring
    have combined:=fixed_angular_error_sum atoms (fun s θ=>packet s ((read θ).val,q))
      (fun s=>(sc s).continuous.comp (ck.prodMk continuous_const)) wgt jac
    change atoms.read (fun θ=>U.chartMean e (read θ) q u v)-
      (∫θ:Θ,U.chartMean e (read θ) q u v ∂μ)=_
    simp only [named]
    exact combined.trans (by
      change jac*(∑s:Fin 4,wgt s*delta s q)=jac*(∑s:Fin 4,term s q)
      apply congrArg (jac*·);apply Finset.sum_congr rfl;intro s _
      dsimp only [wgt,term,smul_eq_mul];ring)
  have pointPrice(s:Fin 4):WeightedJetBound N v₀ ({z}:Set Model) (delta s) (slotFee s*tail):=by
    refine ⟨mul_nonneg (Finset.sum_nonneg (fun _ _=>abs_nonneg _)) tailNN,?_⟩
    intro k hk t ht
    rw [Set.mem_singleton_iff.mp ht,(integral s).2]
    have estimate:=slotsPaid c hc Y s k hk
    dsimp only at estimate
    rw [square,pow_two,mul_pow,mul_assoc] at estimate
    have bound:=le_of_mul_le_mul_left estimate (pow_pos dd k)
    apply bound.trans
    have charge:(per s k)≤slotFee s:=(le_abs_self _).trans
      (material_fee_le_sum (fun b:Fin (N+1)=>|per s b.val|) (fun _=>abs_nonneg _) ⟨k,by omega⟩)
    calc
      _=per s k*tail:=by dsimp only [tail,per,groundAngularSlotFee];ring
      _≤_:=mul_le_mul_of_nonneg_right charge tailNN
  have maskAll:=E₀.selected_mask_prices R i w v₀ bumps within siteSmall u v N
  have amreg:ContDiff ℝ ∞ α₀:=((E₀.amplitude_data R).2.2.1 i).1
  have ms(s):ContDiff ℝ ∞ (mult s):=contDiff_const.mul (maskedMultiplier_smooth α₀ amreg u v s)
  have ts(s):ContDiff ℝ ∞ (term s):=((ms s).smul (integral s).1).const_smul _
  have single(s:Fin 4):WeightedJetBound N v₀ ({z}:Set Model) (term s) (2^N*mask*(slotFee s*tail)):=by
    have maskJet:WeightedJetBound N v₀ ({z}:Set Model) (mult s) mask:=by
      by_cases inside:z∈(E₀.equation R i).domain
      · exact ⟨(maskAll s).1,fun k hk t ht=>(maskAll s).2 k hk t (by rw [Set.mem_singleton_iff.mp ht];exact inside)⟩
      · have outside:z∉tsupport α₀:=fun h=>inside (((E₀.amplitude_data R).2.2.1 i).2.2.1 h)
        have zero:α₀=ᶠ[𝓝 z] (0:Model→ℝ):=notMem_tsupport_iff_eventuallyEq.mp outside
        have vanish:mult s=ᶠ[𝓝 z] (0:Model→ℝ):=by
          filter_upwards [zero,zero.fderiv (𝕜:=ℝ)] with t value deriv
          have h:fderiv ℝ α₀ t=0:=by rw [deriv];simp
          fin_cases s <;> simp [mult,scaledMaskedMultiplier,maskedMomentMultiplier,value,h]
        refine ⟨(maskAll s).1,?_⟩
        intro k hk t ht
        rw [Set.mem_singleton_iff.mp ht,(vanish.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
        simpa using (maskAll s).1
    have both:=weighted_jet_scalar_product (mult s) (delta s) isOpen_univ (ms s).contDiffOn
      (integral s).1.contDiffOn (subset_univ _) v₀ N maskJet (pointPrice s)
    have scaled:=weighted_jet_fixed_scalar _ isOpen_univ ((ms s).smul (integral s).1).contDiffOn
      (subset_univ _) v₀ N both (scalar s)
    have le:|scalar s| * (2^N*mask*(slotFee s*tail))≤2^N*mask*(slotFee s*tail):=by
      rw [abs_of_nonneg (coeffNN s)];exact mul_le_of_le_one_left both.1 (coeffOne s)
    exact ⟨scaled.1.trans le,fun k hk t ht=>(scaled.2 k hk t ht).trans le⟩
  intro k hk
  have sreg:ContDiff ℝ ∞ (fun q=>∑s:Fin 4,term s q):=ContDiff.sum (s:=Finset.univ) (fun s _=>ts s)
  have total:d^k*‖iteratedFDeriv ℝ k (fun q=>∑s:Fin 4,term s q) z‖≤B*tail:=by
    rw [iteratedFDeriv_fun_sum_apply (f:=term) (u:=Finset.univ)
      (fun s _=>(ts s).contDiffAt.of_le (by simp))]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg dd.le k)).trans
    rw [Finset.mul_sum]
    change _≤(∑s:Fin 4,2^N*mask*slotFee s)*tail
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _=>((single s).2 k hk z (Set.mem_singleton z)).trans_eq (by ring)
  rw [square,pow_two,mul_pow,mul_assoc,(same.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' (sreg.contDiffAt.of_le (by simp)),norm_smul,Real.norm_eq_abs,abs_of_nonneg nn]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg dd.le _)
  calc
    _=jac*(d^k*‖iteratedFDeriv ℝ k (fun q=>∑s:Fin 4,term s q) z‖):=by ring
    _≤jac*(B*tail):=mul_le_mul_of_nonneg_left total nn
    _=_:=by dsimp only [jac,tail];ring

theorem ReachedGaussianPartition.charged_site_fixed_moment_error
    (order p:ℕ) (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:(R i.val).packet.PolynomialGaussianBounds (R i.val).packet.samplingRadius rate value)
    (body:∀θ:nativeMomentBody (R i.val).packet.arity,θ.val∈(R i.val).packet.commonBody)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:E₀.admitsBand R order par x h i a) (test:Fin n) (u v:Model)
    (degree slots N:ℕ) (cost coord:ℝ) (paid:∀m≤N,(R i.val).packet.FrozenMomentResponses degree m cost coord)
    (rule:NativeFixedMomentPacket (R i.val).packet.arity degree slots)
    (w:{t:ℝ//0<t}) (within:Real.sqrt (h^x)≤(w:ℝ))
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1) (space:ℝ) (snn:0≤space) :
    let P:=(R i.val).packet
    let d:=Real.sqrt (h^x)
    let ν:=2*par.β/x
    let strength:=E₀.actualStrength R order p C i a d
    let amplitude:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amplitude*amplitude)
    let μ:=nativeMomentHaar P.arity
    let per:=fun (s:Fin 4)(k:ℕ)=>groundAngularSlotFee rate value positive ν (physical_band_radius par band).1
      test (maskedMomentSlot u v s) degree k (μ.real univ) (max 1 (P.density a:ℝ)) cost coord
    let B:=∑s:Fin 4,2^N*mask*(∑k:Fin (N+1),|per s k.val|)
    ∀c∈(E₀.equation R i).domain,∀Y:Model,c+d • Y∈(site.chart (owner i.val)).target →
      let U:=E₀.chargedBandPrimary R order p C par band i a d space c
      let e:=site.chart (owner i.val)
      let error:=fun z:Model=>rule.atoms.read (fun θ=>U.chartMean e ⟨θ.val,body θ⟩ z u v)-
        ∫θ:nativeMomentBody P.arity,U.chartMean e ⟨θ.val,body θ⟩ z u v ∂μ
      ∀k≤N,(h^x)^k*‖iteratedFDeriv ℝ k error (c+d • Y)‖≤
        d^k*(space*max 0 (strength c)*B*P.samplingRadius^(degree+1)*Real.exp (-(rate/2)*‖Y‖^2)) := by
  classical
  let μ:=nativeMomentHaar (R i.val).packet.arity
  have compactBody:IsCompact (nativeMomentBody (R i.val).packet.arity):=
    isCompact_univ_pi (fun j=>nativeSamplingUnitBall_compact ((R i.val).packet.arity j))
  letI : CompactSpace (nativeMomentBody (R i.val).packet.arity):=isCompact_iff_compactSpace.mp compactBody
  letI : IsFiniteMeasure μ:=(compactMaterialHaar_spec _ _ compactBody).1
  refine E₀.charged_site_error_of_slot_prices R order p C i a rate value positive
    μ rule.atoms (fun θ=>⟨θ.val,body θ⟩) continuous_subtype_val par band hp admitted test u v degree N
    cost coord ?_ w within bumps siteSmall space snn
  dsimp only
  intro c hc Y s k hk
  exact E₀.unit_fixed_moment_slot R order i a cut rate value positive early body par band hp
    admitted test (maskedMomentSlot u v s) degree slots k cost coord (paid k hk) rule c hc Y

/-- Mean of the two charged physical positions at the actual sites of
the finite lattice, using the original angular law. -/
def ReachedGaussianPartition.chargedPhysicalGridMean (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (d:ℝ) (step:{s:ℝ//0<s}) (u v z:Model) : ℝ :=
  let K:=closedBall (R i.val).center (E₀.width i.val)
  let e:=site.chart (owner i.val)
  let μ:=(E₀.gaussian R order i).law₀
  ∑m∈physicalLatticeSites K (isCompact_closedBall _ _) step,
    ∫θ,(E₀.chargedBandPrimary R order p C par band i a d (((step:ℝ)/d)^n)
      (physicalLatticeSite (step:ℝ) m)).chartMean e θ z u v ∂μ

private theorem physical_grid_linear_sum {T:Type*} [Fintype T]
    (U:Finset (Fin n→ℤ)) (c:(Fin n→ℤ)→Model) (K:Set Model) (ck:IsCompact K)
    (f:T→Model→ℝ) (a:T→ℝ) (jac jac₁:ℝ) (con:∀t,Continuous (f t)) :
    jac*(∑m∈U,∑t:T,a t*f t (c m))-jac₁*(∫p in K,∑t:T,a t*f t p)=
      ∑t:T,a t*(jac*(∑m∈U,f t (c m))-jac₁*(∫p in K,f t p)) := by
  classical
  letI : CompactSpace K:=isCompact_iff_compactSpace.mp ck
  let μ:Measure K:=Measure.comap Subtype.val volume
  letI:IsFiniteMeasure μ:=by
    constructor
    rw [μ,Measure.comap_subtype_coe_apply ck.measurableSet,Set.image_univ,Subtype.range_coe]
    exact ck.measure_lt_top
  have integral:(∫p in K,∑t:T,a t*f t p)=∑t:T,a t*(∫p in K,f t p):=by
    rw [←integral_subtype_comap ck.measurableSet]
    change (∫p:K,∑t:T,a t*f t p.val ∂μ)=_
    rw [integral_finsetSum _ (fun t _=>by
      have hi:Integrable (fun p:K=>f t p.val) μ:=((con t).comp continuous_subtype_val).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
      exact hi.const_mul (a t))]
    apply Finset.sum_congr rfl
    intro t _
    rw [integral_const_mul,μ,integral_subtype_comap ck.measurableSet]
  rw [Finset.sum_comm,integral,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [←Finset.mul_sum]
  ring

/-- On the actual buffered observation ball the entire difference,
including both differentiated masks, equals the four slot errors of
each solved density. The equality uses the same physical positions,
angular marks and finite center list on both sides. -/
theorem ReachedGaussianPartition.charged_grid_error_eq (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (adm:E₀.admitsBand R order par x h i a)
    (test:Fin n) (u v:Model) (step:{s:ℝ//0<s}) :
    let G:=E₀.gaussian R order i
    let d:=Real.sqrt (h^x)
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let α₀:=materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let stages:=E₀.sharedTargets R order C
    let V:=fun (j:Fin (p+1)) (s:Fin 4)=>cutTranslatedPacketSlot
      (originalPositionMenu G a ((stages j.val).coefficient R E₀ order j.val C i a))
      (maskedMomentSlot u v s) (h^par.β)
    (∀c∈K,0≤E₀.actualStrength R order p C i a d c) →
    EqOn (fun z=>E₀.chargedPhysicalGridMean R order p C par band i a d step u v z-
        E₀.positiveBandMean R order p C par band i a u v d z)
      (fun z=>∑j:Fin (p+1),∑s:Fin 4,(d^j.val*d^(maskedMomentDegree s))*
        (maskedMomentMultiplier α₀ u v s z*frozenSourceGridError G.law₀ (V j s) K (isCompact_closedBall _ _) step d z))
      (ball (R i.val).center (E₀.width i.val/2)) := by
  classical
  intro G d K α₀ stages V floor z hz
  let packet:=(R i.val).packet
  let ν:=2*par.β/x
  let ex:=physical_band_radius par band
  let Q:=powerGaussianFamily G ν ex.1 ex.2.1
  let unit:=powerGaussianCoefficients G ν ex.1 ex.2.1 (E₀.unitPacket R order i a)
  let row:=fun j:Fin (p+1)=>(stages j.val).coefficient R E₀ order j.val C i a
  let upg:=fun j:Fin (p+1)=>powerGaussianCoefficients G ν ex.1 ex.2.1 (row j)
  let α:=E₀.amplitude R i
  let sm:=((E₀.amplitude_data R).1 i).1
  let e:=site.chart (owner i.val)
  let str:=E₀.actualStrength R order p C i a d
  letI:=G.law₀_finite
  letI:CompactSpace packet.commonBody:=isCompact_iff_compactSpace.mp G.compactAngle
  let Θ:=(l:Fin packet.count)→NativeMarkSource 96 (packet.arity l)
  let B:=Fin (p+1)×Fin 4
  let A:=fun b:B=>(d^b.1.val*d^(maskedMomentDegree b.2))*maskedMomentMultiplier α₀ u v b.2 z
  let field:=fun (b:B) (c:Model)=>∫θ:packet.commonBody,V b.1 b.2 ((θ.val,(d,c)),siteOffset d z c) ∂G.law₀
  let physical:=fun (c:Model) (θ:packet.commonBody)=>
    reachedPositiveHermitianRead Q a unit str α sm u v d z (siteOffset d z c) θ
  let mean:=fun c:Model=>∫θ:packet.commonBody,physical c θ ∂G.law₀
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  obtain ⟨track,cap⟩:=(E₀.admitsBand_iff R order par band hp i a).mp adm
  have legal:d∈Ioc (0:ℝ) (Q.plan a).cap:=⟨dd,cap⟩
  have into:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have target:z∈e.target:=(E₀.equation R i).inside (into (closedBall_subset_closedBall
    (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz)))
  have ρ:Q.radius a d=h^par.β:=(ex.2.2 h hp).1
  have smoothV (b:B):ContDiff ℝ ∞ (V b.1 b.2):=
    cutTranslatedPacketSlot_regular (originalPositionMenu G a (row b.1)) test _ _
  have fieldCon (b:B):Continuous (field b):=by
    let read:=fun w:Θ×Model=>V b.1 b.2 ((w.1,(d,w.2)),siteOffset d z w.2)
    have sr:ContDiff ℝ ∞ read:=(smoothV b).comp (by dsimp [siteOffset];fun_prop)
    exact (angularIntegral_smooth G.law₀ ((↑):packet.commonBody→Θ) continuous_subtype_val read sr).continuous
  have table (c:Model) (hc:c∈K):mean c=∑b:B,A b*field b c:=by
    let y:=siteOffset d z c
    have restore:z-d•y=c:=by dsimp [y,siteOffset];rw [smul_smul,mul_inv_cancel₀ dd.ne',one_smul];abel
    let profile:=fun (b:B) (θ:packet.commonBody)=>V b.1 b.2 ((θ.val,(d,c)),y)
    have readable (θ:packet.commonBody) (j:Fin (p+1)):
        materialPlanHermitianRead Q a (upg j) α sm u v d z y θ=
          (stages j.val).densityRead R E₀ order j.val C i a c * materialPlanHermitianRead Q a unit α sm u v d z y θ:=by
      let m:=(Q.menu a).mark θ (d,z-d•y)
      let g:=(materialAmplitudePrimary ((Q.plan a).family d (z-d•y)) α sm).chartMean e θ z u v
      change (upg j).density (θ.val,(d,z-d•y))*m.weight*g= _*(unit.density (θ.val,(d,z-d•y))*m.weight*g)
      change ((stages j.val).densityRead R E₀ order j.val C i a (z-d•y)*unit.density (θ.val,(d,z-d•y)))*m.weight*g=_
      rw [restore];ring
    have terms (θ:packet.commonBody) (j:Fin (p+1)):materialPlanHermitianRead Q a (upg j) α sm u v d z y θ=
        ∑s:Fin 4,d^(maskedMomentDegree s)*(maskedMomentMultiplier α₀ u v s z*profile (j,s) θ):=by
      have win: (d,c)∈(upg j).buffer:=
        ((stages j.val).coefficient_material_slab R E₀ order j.val C i a ν ex.2.1).buffer d
          (by rwa [abs_of_pos dd]) c hc
      have slots:=materialPlanHermitianRead_slots Q a (upg j) α sm test u v legal z y target
        (fun _=>by rwa [restore]) θ
      dsimp only at slots
      simpa only [ρ,restore] using slots
    have angular (θ:packet.commonBody):physical c θ=∑b:B,A b*profile b θ:=by
      change reachedPositiveHermitianRead Q a unit str α sm u v d z y θ=_
      rw [reachedPositiveHermitianRead_scale,restore,max_eq_right (floor c hc)]
      change (∑j:Fin (p+1),d^j.val*(stages j.val).densityRead R E₀ order j.val C i a c)*_=_
      rw [Finset.sum_mul,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc,←readable θ j,terms,Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _=>by dsimp only [A];ring
    change (∫θ:packet.commonBody,physical c θ ∂G.law₀)=_
    simp_rw [angular]
    rw [integral_finsetSum _ (fun b _=>by
      have cts:Continuous (profile b):=(smoothV b).continuous.comp
        ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
      exact (cts.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact).const_mul _)]
    exact Finset.sum_congr rfl fun b _=>integral_const_mul _ _
  let sites:=physicalLatticeSites K (isCompact_closedBall _ _) step
  let loc:=physicalLatticeSite (step:ℝ)
  let jac:=((step:ℝ)/d)^n
  have nonneg:0≤jac:=pow_nonneg (div_nonneg step.property.le dd.le) _
  have sampled:E₀.chargedPhysicalGridMean R order p C par band i a d step u v z=
      jac*(∑m∈sites,∑b:B,A b*field b (loc m)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hc:loc m∈K:=(mem_physicalLatticeSites K (isCompact_closedBall _ _) step m).mp hm
    have eqn:=E₀.chargedBandPrimary_row R order p C par band i a d jac dd nonneg (loc m) (into hc)
    rw [←table _ hc,←integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun θ=>eqn θ z u v)
  have outside (c:Model) (hc:c∉K):mean c=0:=by
    have inside:=(E₀.positiveBandMean_admitted R order p C par band i a h hp adm floor z hz u v test).1
    have missed:(Q.radius a d)•siteOffset d z c∉tsupport (Q.menu a).cutoff:=by
      intro hit
      exact hc (by simpa only [offset_original_site dd.ne'] using (inside _ hit).1)
    have none (θ:packet.commonBody):physical c θ=0:=by
      dsimp only [physical]
      rw [reachedPositiveHermitianRead_scale,materialPlanHermitianRead_off Q a unit α sm test u v legal z _ target missed θ,mul_zero]
    simp only [mean,none,integral_zero]
  have continuum:E₀.positiveBandMean R order p C par band i a u v d z=
      (d^n)⁻¹*(∫c in K,∑b:B,A b*field b c):=by
    rw [E₀.positiveBandMean_fixed_centers R order p C par band i a u v dd z]
    change (d^n)⁻¹*(∫c,mean c)=_
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero outside]
    exact congrArg ((d^n)⁻¹*·) (setIntegral_congr_fun (isCompact_closedBall _ _).measurableSet table)
  rw [sampled,continuum,physical_grid_linear_sum sites loc K (isCompact_closedBall _ _) field A jac ((d^n)⁻¹) fieldCon,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun s _=>mul_assoc _ _ _

private theorem frozen_density_scale {d w M den:ℝ} (j:ℕ) (dn:0≤d) (wp:0<w) (one:w≤1)
    (mn:0≤M) (sn:0≤den):
    d^j*max 1 (M*(den/w^j))≤(d/w)^j*(1+M*den) := by
  have powPos:0<w^j:=pow_pos wp _
  have base:w^j*max 1 (M*(den/w^j))≤1+M*den:=by
    rw [mul_max_of_nonneg _ _ powPos.le,mul_one]
    apply max_le ((pow_le_one₀ wp.le one).trans (le_add_of_nonneg_right (mul_nonneg mn sn)))
    rw [show w^j*(M*(den/w^j))=M*den by field_simp [powPos.ne']]
    linarith
  have changeScale:d^j=(d/w)^j*w^j:=by rw [div_pow,div_mul_cancel₀ _ powPos.ne']
  calc
    _=(d/w)^j*(w^j*max 1 (M*(den/w^j))):=by rw [←mul_assoc,←changeScale]
    _≤_:=mul_le_mul_of_nonneg_left base (pow_nonneg (div_nonneg dn wp.le) _)

private theorem positive_grid_damping {d w M den pref H T Q err:ℝ} (p j:ℕ) (fit:j≤p)
    (dn:0≤d) (wp:0<w) (one:w≤1) (within:d≤w) (mn:0≤M) (sn:0≤den)
    (small:pref≤1) (hH:0≤H) (hT:0≤T) (hQ:0≤Q) (he:0≤err) :
    (d^j*pref)*(H*(max 1 (M*(den/w^j))*((d/w)^(p-j+1)*T+err*Q)))≤
      ((d/w)^(p+1)+err)*(H*(1+M*den)*(T+Q)) := by
  let r:=d/w
  have rp:0≤r:=div_nonneg dn wp.le
  have ro:r≤1:=(div_le_one wp).mpr within
  have eqp:r^j*r^(p-j+1)=r^(p+1):=by rw [←pow_add,show j+(p-j+1)=p+1 by omega]
  have gain:=frozen_density_scale j dn wp one mn sn
  have grow:0≤max 1 (M*(den/w^j)):=zero_le_one.trans (le_max_left _ _)
  have mpos:0≤1+M*den:=by positivity
  have ep:0≤r^(p-j+1)*T+err*Q:=add_nonneg (mul_nonneg (pow_nonneg rp _) hT) (mul_nonneg he hQ)
  have npp:pref*(d^j*max 1 (M*(den/w^j)))≤r^j*(1+M*den):=
    (mul_le_of_le_one_left (mul_nonneg (pow_nonneg dn _) grow) small).trans gain
  have upper:r^j*(r^(p-j+1)*T+err*Q)≤(r^(p+1)+err)*(T+Q):=by
    calc
      _=(r^j*r^(p-j+1))*T+r^j*(err*Q):=by ring
      _≤r^(p+1)*T+err*Q:=by rw [eqp];exact add_le_add_left (mul_le_of_le_one_left (mul_nonneg he hQ) (pow_le_one₀ rp ro)) _
      _≤_:=by nlinarith only [mul_nonneg (pow_nonneg rp (p+1)) hQ,mul_nonneg he hT]
  calc
    _=(pref*(d^j*max 1 (M*(den/w^j))))*(H*(r^(p-j+1)*T+err*Q)):=by dsimp only [r];ring
    _≤(r^j*(1+M*den))*(H*(r^(p-j+1)*T+err*Q)):=mul_le_mul_of_nonneg_right npp (mul_nonneg hH ep)
    _=(H*(1+M*den))*(r^j*(r^(p-j+1)*T+err*Q)):=by ring
    _≤(H*(1+M*den))*((r^(p+1)+err)*(T+Q)):=mul_le_mul_of_nonneg_left upper (mul_nonneg hH mpos)
    _=_:=by dsimp only [r];ring

/-- The finite physical lattice against the actual positive-width mean.
The observer derivatives use the original scale hˣ. Both error factors
multiply a price fixed before the width, lattice, and solved rows. -/
theorem ReachedGaussianPartition.charged_grid_mean_price (order p N grade Ngrid:ℕ)
    (fit:N+p+1≤grade) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate cap:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate cap)
    (test:Fin n) (u v:Model) (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1)
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1) (mass joint:ℝ) (prices:ℕ→ℝ) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let stages:=E₀.sharedTargets R order C
    let O:=(E₀.equation R i).domain
    let ν:=2*par.β/x
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
    let fees:=fun (j:Fin (p+1)) (s:Fin 4) (k:Fin (N+1))=>
      originalFrozenGridFees n N (p-j.val) k.val Ngrid test (maskedMomentSlot u v s) rate cap ν mass joint positive (physical_band_radius par band).1
    let total:=∑j:Fin (p+1),∑s:Fin 4,(2^N*mask*(1+mass*prices j.val))*
      ((∑k:Fin (N+1),(fees j s k).1)+(∑k:Fin (N+1),(fees j s k).2))
    G.law₀.real univ≤mass → (P.density a:ℝ)≤mass → (∀U⊆P.window,P.JointCoefficientPrice grade w U joint) →
    (∀j≤p,WeightedJetBound (grade-j) w O (fun z=>(w:ℝ)^j • (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    ∀h:ℝ,0<h→E₀.admitsBand R order par x h i a →
    let d:=Real.sqrt (h^x)
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let V:=ball (R i.val).center (E₀.width i.val/2)
    d≤(w:ℝ) → (∀c∈K,0≤E₀.actualStrength R order p C i a d c) →
    ∀step:{s:ℝ//0<s},(step:ℝ)≤d →
    let diff:=fun z=>E₀.chargedPhysicalGridMean R order p C par band i a d step u v z-
      E₀.positiveBandMean R order p C par band i a u v d z
    ContDiffOn ℝ ∞ diff V ∧ WeightedJetBound N ⟨h^x,Real.rpow_pos_of_pos ‹0<h› _⟩ V diff
      (((d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid)*total) := by
  classical
  intro G P stages O ν amp mask fees total lawMass sheetMass jointPaid pricesPaid h hh adm d K V small floor step fine diff
  letI:=G.law₀_finite
  let B:=Fin (p+1)×Fin 4
  let α:=materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
  let den:=fun j:Fin (p+1)=>mass*(prices j.val/(w:ℝ)^j.val)
  let cut₁:=fun s:Fin 4=>scaledMaskedMultiplier α (w:ℝ) u v s
  let q:=fun b:B=>p-b.1.val
  let row:=fun b:B=>(stages b.1.val).coefficient R E₀ order b.1.val C i a
  let slot:=fun b:B=>maskedMomentSlot u v b.2
  let Gcut:=fun b:B=>cutTranslatedPacketSlot (originalPositionMenu G a (row b)) (slot b) (h^par.β)
  let field:=fun b:B=>frozenSourceGridError G.law₀ (Gcut b) K (isCompact_closedBall _ _) step d
  let t:=d/(w:ℝ)
  let grid:=((step:ℝ)/d)^Ngrid
  let scale:=t^(p+1)+grid
  let A:=fun b:B=>∑l:Fin (N+1),(fees b.1 b.2 l).1
  let D₁:=fun b:B=>∑l:Fin (N+1),(fees b.1 b.2 l).2
  let factor:=fun s:Fin 4=>d^(maskedMomentDegree s-maskedCutDerivativeCount s)*t^(maskedCutDerivativeCount s)
  let M:=fun b:B=>d^b.1.val*factor b.2
  let f:=fun (b:B) (z:Model)=>M b • (cut₁ b.2 z • field b z)
  let κ:=fun b:B=>(2^N*mask*(1+mass*prices b.1.val))*(A b+D₁ b)
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have mn:0≤mass:=measureReal_nonneg.trans lawMass
  have dg:0≤grid:=pow_nonneg (div_nonneg step.property.le dd.le) _
  have tp:0≤t:=div_nonneg dd.le w.property.le
  have to₁:t≤1:=(div_le_one w.property).mpr small
  have sc:0≤scale:=add_nonneg (pow_nonneg tp _) dg
  let d₁:{s:ℝ//0<s}:=⟨d^2,pow_pos dd _⟩
  have d₂:(d₁:ℝ)≤w:=by
    change d^2≤(w:ℝ)
    calc
      _≤d:=by rw [pow_two];exact mul_le_of_le_one_right dd.le (small.trans one)
      _≤_:=small
  have actual:(d₁:ℝ)=h^x:=Real.sq_sqrt (Real.rpow_nonneg hh.le _)
  have mk:=E₀.selected_mask_prices R i w d₁ bumps d₂ siteSmall u v N
  have into:K⊆O:=(E₀.buffer i.val).2.trans inter_subset_left
  have half: V⊆K:=ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le))
  have regCut(s:Fin 4):ContDiff ℝ ∞ (cut₁ s):=contDiff_const.mul
    (maskedMultiplier_smooth α ((E₀.amplitude_data R).2.2.1 i).1 u v s)
  have smooth (b:B):ContDiff ℝ ∞ (field b):=
    (frozenSourceGridError_jet G.law₀ G.compactAngle (Gcut b) (cutTranslatedPacketSlot_regular _ test _ _)
      K (isCompact_closedBall _ _) step d).1
  have smoothF(b:B):ContDiff ℝ ∞ (f b):=((regCut b.2).smul (smooth b)).const_smul _
  have nz(b:B):0≤A b ∧ 0≤D₁ b:=by
    have hf(k:Fin (N+1)):=originalFrozenGridFees_positive N (q b) k.val Ngrid test (slot b) rate cap ν mass joint positive
      (physical_band_radius par band).1 mn
    exact ⟨Finset.sum_nonneg (fun l _=>(hf l).1),Finset.sum_nonneg (fun l _=>(hf l).2)⟩
  have mask₀:0≤mask:=(mk (0:Fin 4)).1
  have oneF(b:B):WeightedJetBound N d₁ V (f b) (scale*κ b):=by
    let j:=b.1.val
    have hj:j≤p:=by dsimp [j];omega
    have need:N+(q b+1)≤grade-j:=by dsimp [q,j];omega
    have raw:=pricesPaid j hj
    have original:=unscale_material_source (E₀.equation R i).openDomain _ ((stages j).densityRead_spec R E₀ order j C i a).1.contDiffOn w j (prices j) raw
    have short:WeightedJetBound (N+(q b+1)) w K ((stages j).densityRead R E₀ order j C i a) (prices j/(w:ℝ)^j):=
      ⟨original.1,fun l hl z hz=>original.2 l (hl.trans need) z (into hz)⟩
    have coeff:=(stages j).coefficient_density_spatial_price R E₀ order j C i a (N+(q b+1)) w K _ short
    have larger:(P.density a:ℝ)*(prices j/(w:ℝ)^j)≤den b.1:=mul_le_mul_of_nonneg_right sheetMass short.1
    have paid:WeightedJetBound (N+(q b+1)) w (P.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ K)) (row b).density (den b.1):=
      ⟨coeff.1.trans larger,fun l hl z hz=>(coeff.2 l hl z hz).trans larger⟩
    have selected:∀U⊆P.window,P.JointCoefficientPrice (N+(q b+1)) w U joint:=by
      intro U hU label size orig same l
      have havePaid:=jointPaid U hU label size orig same l
      exact ⟨havePaid.1,fun k hk=>havePaid.2 k (hk.trans (need.trans (Nat.sub_le _ _)))⟩
    have rowFee:=(stages j).original_grid_error_price R E₀ order j C i a cut par band rate cap positive early test
      (slot b) N (q b) Ngrid w one (den b.1) joint mass lawMass paid selected h hh adm small step fine
    have budget:WeightedJetBound N d₁ V (field b) (max 1 (den b.1)*(t^(q b+1)*A b+grid*D₁ b)):=
      ⟨rowFee.1,fun k hk z hz=>rowFee.2 k hk z (ball_subset_closedBall hz)⟩
    have cutFee:WeightedJetBound N d₁ V (cut₁ b.2) mask:=
      ⟨(mk b.2).1,fun k hk z hz=>(mk b.2).2 k hk z (into (half hz))⟩
    have both:=weighted_jet_scalar_product (cut₁ b.2) (field b) isOpen_univ (regCut b.2).contDiffOn
      (smooth b).contDiffOn (subset_univ V) d₁ N cutFee budget
    have applied:=weighted_jet_fixed_scalar (fun z=>cut₁ b.2 z • field b z) isOpen_univ
      ((regCut b.2).smul (smooth b)).contDiffOn (subset_univ V) d₁ N both (M b)
    have fpos:0≤factor b.2:=mul_nonneg (pow_nonneg dd.le _) (pow_nonneg tp _)
    have fone:factor b.2≤1:=mul_le_one₀ (pow_le_one₀ dd.le (small.trans one))
      (pow_nonneg tp _) (pow_le_one₀ tp to₁)
    have limit:|M b| * (2^N*mask*(max 1 (den b.1)*(t^(q b+1)*A b+grid*D₁ b)))≤scale*κ b:=by
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg dd.le _) fpos)]
      exact positive_grid_damping p j hj dd.le w.property one small mn raw.1 fone
        (mul_nonneg (by positivity) mask₀) (nz b).1 (nz b).2 dg
    exact ⟨applied.1.trans limit,fun k hk z hz=>(applied.2 k hk z hz).trans limit⟩
  have same:EqOn diff (fun z=>∑b:B,f b z) V:=by
    intro z hz
    have eqn:=E₀.charged_grid_error_eq R order p C par band hh i a adm test u v step floor hz
    rw [eqn,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro s _
    have cnt:maskedCutDerivativeCount s≤maskedMomentDegree s:=by fin_cases s <;> decide
    have buy:factor s*(w:ℝ)^(maskedCutDerivativeCount s)=d^(maskedMomentDegree s):=by
      dsimp only [factor,t]
      rw [mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne'),←pow_add,Nat.sub_add_cancel cnt]
    dsimp only [f,M,cut₁,scaledMaskedMultiplier,smul_eq_mul]
    rw [←buy]
    ring
  have global:ContDiff ℝ ∞ (fun z=>∑b:B,f b z):=ContDiff.sum fun b _=>smoothF b
  have sumBuy:(∑b:B,scale*κ b)=scale*total:=by rw [←Finset.mul_sum,Fintype.sum_prod_type];rfl
  refine ⟨global.contDiffOn.congr same,?_,?_⟩
  · rw [←sumBuy];exact Finset.sum_nonneg fun b _=>(oneF b).1
  · intro k hk z hz
    rw [←actual,((eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) same).iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply (fun b _=>(smoothF b).contDiffAt.of_le (by simp))]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg d₁.property.le k)).trans
    rw [Finset.mul_sum,←sumBuy]
    exact Finset.sum_le_sum fun b _=>(oneF b).2 k hk z hz

/-- The two finite sums here use only the material order and directions,
the fixed sheet and Haar bounds, and the pure Gaussian quadrature order. -/
def physicalFrozenGridBasisFee (p N Ngrid count:ℕ) (u₀ u₁:Fin n) (amp mass joint rate cap ν:ℝ)
    (hr:0<rate) (hν:0<ν) (prices:ℕ→ℝ) : ℝ :=
  let u:=nativeSlotBasis n u₀
  let v:=nativeSlotBasis n u₁
  let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
  let fee:=fun (j:Fin (p+1)) (s:Fin 4) (k:Fin (N+1))=>
    originalFrozenGridFees n N (p-j.val) k.val Ngrid u₀ (maskedMomentSlot u v s)
      rate cap ν mass joint hr hν
  (count:ℝ)*∑j:Fin (p+1),∑s:Fin 4,(2^N*mask*(1+mass*prices j.val))*
    ((∑k:Fin (N+1),(fee j s k).1)+(∑k:Fin (N+1),(fee j s k).2))

def physicalFrozenGridObserverFee (n₁ p N Ngrid count:ℕ) (amp transition rate cap ν mass joint:ℝ)
    (positive:0<rate) (hν:0<ν) (prices:ℕ→ℝ) (overlap:ℕ) : ℝ :=
  (overlap:ℝ)*materialTensorPullbackPrice N transition*
    (‖materialSlotAssembler (n:=n₁)‖*∑uv:Fin n₁×Fin n₁,
      |physicalFrozenGridBasisFee p N Ngrid count uv.1 uv.2 amp mass joint rate cap ν positive hν prices|)

/-- One mesh order works for both physical bands since both use the
same dimensionless factor h^β in r/d. Its choice precedes all constants
that depend on the pure Gaussian derivatives of that order. -/
theorem exists_physical_gaussian_mesh_entry {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (tolerance:ℝ)
    (pos:0<tolerance) :
    ∃Ngrid:ℕ,0<Ngrid ∧ ∀fee:ℝ,0≤fee → ∃entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry→∀d>0,
      let step:=d*h^par.β
      0<step ∧ step≤d ∧ fee*(step/d)^Ngrid≤tolerance*h^(9/8:ℝ) := by
  obtain ⟨N,large⟩:=exists_nat_gt ((9/8:ℝ)/par.β)
  have hi:9/8<(N:ℝ)*par.β:=(div_lt_iff₀ par.beta_pos).mp large
  have hn:0<N:=by
    by_contra! zero
    rw [show N=0 by omega] at hi
    norm_num at hi
  refine ⟨N,hn,?_⟩
  intro fee nonneg
  let gap:=(N:ℝ)*par.β-9/8
  have gpos:0<gap:=sub_pos.mpr hi
  let pay:=fixedSourceThreshold_spec nonneg gpos pos
  refine ⟨min 1 (fixedSourceThreshold fee gap tolerance),lt_min one_pos pay.1,min_le_left _ _,?_⟩
  intro h hp used d hd step
  have small:h≤1:=used.trans (min_le_left _ _)
  have rate:0<h^par.β:=Real.rpow_pos_of_pos hp _
  have stepId:step/d=h^par.β:=by dsimp only [step];field_simp
  have cash:=pay.2.2 h 1 hp (used.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl fee nonneg le_rfl
  have positiveBound:h^gap*fee≤tolerance:=by simpa only [one_mul,mul_one,pow_one] using cash
  have powEq:(h^par.β)^N=h^gap*h^(9/8:ℝ):=by
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
    congr 1
    dsimp [gap]
    ring
  refine ⟨mul_pos hd rate,mul_le_of_le_one_right hd.le (Real.rpow_le_one hp.le small par.beta_pos.le),?_⟩
  rw [stepId,powEq]
  calc
    _=(h^gap*fee)*h^(9/8:ℝ):=by ring
    _≤_:=mul_le_mul_of_nonneg_right positiveBound (Real.rpow_nonneg hp.le _)

/-- Fixed representatives and masses commute with all observer jets of
the original band. The identities include the Hermitian pairs of the
actual weighted global positions and their unit Fourier carriers. -/
theorem ReachedGaussianPartition.chargedBandPrimary_atoms (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (d space:ℝ) (hd:0<d) (nn:0≤space)
    (c:Model) (hc:c∈(E₀.equation R i).domain) :
    let P:=(R i.val).packet
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let U:=E₀.chargedBandPrimary R order p C par band i a d space c
    let e:=site.chart (owner i.val)
    ∀atoms:OriginalAngularAtoms Q.law₀,∀(wavelength:Fin atoms.count→ℝ)
      (carrier:WeightCarrierTable (atoms.weightField U wavelength)) (u v:Model),
      let W:=atoms.weightField U wavelength
      let row:=fun q:Model=>∑j:Fin W.count,fourierHermitianPair
        (weightFourierVelocity W carrier.phase e (some j) q u)
        (weightFourierVelocity W carrier.phase e (some j) q v)
      let F:=fun (θ:P.commonBody) (q:Model)=>reachedPositiveHermitianRead Q a unit
        (E₀.actualStrength R order p C i a d) (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1
        u v d q (siteOffset d q c) θ
      row=(fun q=>atoms.diagonal U e q u v) ∧
        ContDiffOn ℝ ∞ row e.target ∧ ∀q∈e.target,∀k:ℕ,
          iteratedFDeriv ℝ k row q=space • atoms.read (fun θ=>iteratedFDeriv ℝ k (F θ) q) := by
  classical
  intro P G ν Q unit U e atoms wavelength carrier u v W row F
  have he:e∈IsManifold.maximalAtlas IM ∞ M:=original_mixed_chart_maximal (site:=site) _
  have literal:row=(fun q=>atoms.diagonal U e q u v):=funext fun q=>
    atoms.weighted_positions_Hermitian U wavelength carrier e q u v
  have reg:ContDiffOn ℝ ∞ row e.target:=by
    rw [literal]
    exact ((atoms.diagonal_smooth U e he).clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have first(θ:P.commonBody):ContDiffOn ℝ ∞ (F θ) e.target:=by
    let U₁:=E₀.chargedBandPrimary R order p C par band i a d 1 c
    have s:ContDiffOn ℝ ∞ (fun q=>U₁.chartMean e θ q u v) e.target:=
      (((U₁.chartMean_smooth e he θ).clm_apply contDiffOn_const).clm_apply contDiffOn_const)
    apply s.congr
    intro q _
    simpa only [one_mul] using (E₀.chargedBandPrimary_row R order p C par band i a d 1 hd
      zero_le_one c hc θ q u v).symm
  have «matches»:row=fun q=>space • ∑j:Fin atoms.count,atoms.weight j • F (atoms.point j) q:=by
    funext q
    rw [literal,atoms.diagonal_eq_read]
    simp only [OriginalAngularAtoms.read,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [E₀.chargedBandPrimary_row R order p C par band i a d space hd nn c hc]
    change atoms.weight j*(space*(F (atoms.point j) q))=space*(atoms.weight j*(F (atoms.point j) q))
    ring
  refine ⟨literal,reg,?_⟩
  intro q hq k
  have one(j:Fin atoms.count):ContDiffAt ℝ ∞ (F (atoms.point j)) q:=
    (first _).contDiffAt (e.open_target.mem_nhds hq)
  have whole:ContDiffAt ℝ ∞ (fun x=>∑j:Fin atoms.count,atoms.weight j • F (atoms.point j) x) q:=
    (ContDiffOn.sum (s:=Finset.univ) (fun j _=>(first (atoms.point j)).const_smul (atoms.weight j))).contDiffAt
      (e.open_target.mem_nhds hq)
  rw [«matches»,iteratedFDeriv_const_smul_apply' (whole.of_le (by simp))]
  apply congrArg (space • ·)
  rw [iteratedFDeriv_fun_sum_apply (fun j _=>((one j).const_smul (atoms.weight j)).of_le (by simp))]
  exact Finset.sum_congr rfl fun j _=>iteratedFDeriv_const_smul_apply' ((one j).of_le (by simp))


/-- At the given admitted width buy one positive angular rule for all
occupied lattice sites and every sheet in this room. The finite fields
include their original grid mass before the angular rule is chosen.
The same rule works in every supplied preferred observation chart. -/
theorem ReachedGaussianPartition.selected_positive_band_grid_angles
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h) (i:↥E₀.labels)
    (admitted:∀a,E₀.admitsBand R order par x h i a) (step:{s:ℝ//0<s})
    (m charts:ℕ) (ob:Fin charts→OpenPartialHomeomorph M Model)
    (maximal:∀b,ob b∈IsManifold.maximalAtlas IM ∞ M) (window:Fin charts→Set Model)
    (comp:∀b,IsCompact (window b)) (inside:∀b,window b⊆(ob b).target) (vmax ε₀:ℝ)
    (nv:0≤vmax) (positive:0<ε₀) :
    let P:=(R i.val).packet
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let d:=Real.sqrt (h^x)
    let grid:=((step:ℝ)/d)^n
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let sites:=physicalLatticeSites K (isCompact_closedBall _ _) step
    let members:=↥sites×Fin P.count
    let count:=Fintype.card members
    let enum:=Fintype.equivFin members
    let U:=fun j:Fin count=>E₀.chargedBandPrimary R order p C par band i (enum.symm j).2 d grid
      (physicalLatticeSite (step:ℝ) (enum.symm j).1.val)
    ∃ A:GlobalPrimaryObservations (Fin count) (Fin charts) P.commonBody n M m,
      A.primary=U ∧ A.chart=ob ∧ A.window=window ∧
      ∃ atoms:OriginalAngularAtoms Q.law₀,
        (∀j,0<Real.sqrt (atoms.weight j)) ∧ (∑j,(Real.sqrt (atoms.weight j))^2=Q.law₀.real univ) ∧
        (∀b,∀z∈window b,∀ k≤m,∀v,0≤v→v≤vmax→
          v^k*‖iteratedFDeriv ℝ k (fun q:Model=>(∑j:Fin count,atoms.diagonal (U j) (ob b) q)-
            ∑j:Fin count,A.continuum Q.law₀ j b q) z‖≤ε₀) ∧
        ∀ j (wave:Fin atoms.count→ℝ) (carrier:WeightCarrierTable (atoms.weightField (U j) wave))
          (b:Fin charts) (z u v:Model),
          (∑l:Fin (atoms.weightField (U j) wave).count,
            fourierHermitianPair (weightFourierVelocity (atoms.weightField (U j) wave) carrier.phase (ob b) (some l) z u)
              (weightFourierVelocity (atoms.weightField (U j) wave) carrier.phase (ob b) (some l) z v))=
              atoms.diagonal (U j) (ob b) z u v := by
  classical
  intro P G ν Q d grid K sites members count enum U
  have hd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have into:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have jet(j:Fin count)(b:Fin charts)(k:ℕ):
      ContinuousOn (fun q:Model×P.commonBody=>iteratedFDeriv ℝ k ((U j).chartMean (ob b) q.2) q.1)
        ((ob b).target ×ˢ univ):=by
    let a:Fin P.count:=(enum.symm j).2
    let c:=physicalLatticeSite (step:ℝ) (enum.symm j).1.val
    have hc:c∈(E₀.equation R i).domain:=into ((mem_physicalLatticeSites K (isCompact_closedBall _ _)
      step (enum.symm j).1.val).mp (enum.symm j).1.property)
    let row:=E₀.unitPacket R order i a
    have buf:(d,c)∈row.buffer:=by
      rw [(E₀.unitPacket_cylinder R order i a).1]
      exact hc
    let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
    let mark:=fun θ:Θ=>row.raw (θ,(d,c))
    have sr:PolynomialMarkSmooth mark:=by
      let φ:=fun θ:Θ=>(θ,(d,c))
      have smooth:ContDiff ℝ ∞ φ:=contDiff_id.prodMk contDiff_const
      exact ⟨row.smooth.width.comp smooth,row.smooth.weight.comp smooth,row.smooth.frequency.comp smooth,
        row.smooth.damping.comp smooth,row.smooth.chirp.comp smooth,
        fun l=>(row.smooth.realCoeff l).comp smooth,fun l=>(row.smooth.imagCoeff l).comp smooth⟩
    have footprint:tsupport (E₀.amplitude R i)⊆(site.chart (owner i.val)).source:=by
      rw [((E₀.amplitude_data R).1 i).2.2.1]
      exact (E₀.subordinate i).trans inter_subset_left
    have legal:d∈Ioc (0:ℝ) (Q.plan a).cap:=⟨hd,((E₀.admitsBand_iff R order par band hp i a).mp (admitted a)).2⟩
    exact gaussian_amplitude_observer_jets (Q.plan a) legal (row.placed _ buf) mark sr (row.marks _ buf)
      (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 footprint
      (grid*(P.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c)) (ob b) (maximal b) k
  let A:=finiteRoomObservations U ob maximal window comp inside m jet
  let denom:ℝ:=1+(count:ℝ)
  have dp:0<denom:=by dsimp [denom];positivity
  letI : CompactSpace P.commonBody:=isCompact_iff_compactSpace.mp Q.compactAngle
  letI := Q.law₀_finite
  obtain ⟨atoms,pos,mass,bounds,hermitian⟩:=exists_positive_global_primary_weight A Q.law₀ vmax
    (ε₀/denom) nv (div_pos positive dp)
  refine ⟨A,rfl,rfl,rfl,atoms,pos,mass,?_,hermitian⟩
  intro b z hz k hk v vpos vmax'
  let diff:=fun (j:Fin count) (q:Model)=>atoms.diagonal (U j) (ob b) q-A.continuum Q.law₀ j b q
  have target:z∈(ob b).target:=inside b hz
  have regular(j:Fin count):ContDiffAt ℝ k (diff j) z:=by
    let obs:=A.family.atInput j b
    have reg:ContDiffOn ℝ k (diff j) (ob b).target:=
      ((atoms.diagonal_smooth (U j) (ob b) (maximal b)).of_le (by simp)).sub
        ((obs.mean_regular Q.law₀).of_le (by exact_mod_cast hk))
    exact reg.contDiffAt ((ob b).open_target.mem_nhds target)
  have total:(fun q:Model=>(∑j:Fin count,atoms.diagonal (U j) (ob b) q)-
      ∑j:Fin count,A.continuum Q.law₀ j b q)=(fun q=>∑j:Fin count,diff j q):=by
    funext q
    exact (Finset.sum_sub_distrib ..).symm
  rw [total,iteratedFDeriv_fun_sum_apply (fun j _=>regular j)]
  calc
    _≤v^k*∑j:Fin count,‖iteratedFDeriv ℝ k (diff j) z‖:=mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg vpos _)
    _≤∑_j:Fin count,ε₀/denom:=by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _=>(bounds j b z hz k hk v vpos vmax').le
    _≤ε₀:=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply (le_of_le_of_eq (mul_le_mul_of_nonneg_right (show (count:ℝ)≤denom by dsimp [denom];linarith)
        (div_pos positive dp).le))
      field_simp [dp.ne']


/-- The observer jets of a finite original angular and spatial packet.
The lattice bound is chosen before the center, spacing, angular rule,
carrier phases, waveform, and observation point. The two masses appear
in the two global positions through their square roots. -/
theorem ReachedGaussianPartition.finite_positive_band_observer_price
    (order p J N:ℕ) (fit:p≤J) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (u v:Model) (w:{t:ℝ//0<t}) (within:Real.sqrt (h^x)≤(w:ℝ))
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (fee:ℕ→ℝ×ℝ) (source:∀j≤p,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fee j).2) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let d:=Real.sqrt (h^x)
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let compact:IsCompact K:=isCompact_closedBall _ _
    let e:=site.chart (owner i.val)
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let maskFee:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*A*A)
    let slots:=∑s:Fin 4,2^N*maskFee*(2*max 1 (P.density a:ℝ)*groundParameterPrice rate value positive
      ν (physical_band_radius par band).1 test (maskedMomentSlot u v s) N 0)
    let gridFee:=(exists_original_physical_gaussian_lattice_mass n (rate/2) (half_pos positive)).choose
    let price:=physicalDensityPolynomialFee p 0 fee*|slots| * Q.law₀.real univ*gridFee
    (∀c:(E₀.equation R i).domain,(1/2:ℝ)≤E₀.actualStrength R order p C i a d c.val) →
      ∀ step:{t:ℝ//0<t},(step:ℝ)≤d →
      let sites:=physicalLatticeSites K compact step
      let center:=fun m:↥sites=>physicalLatticeSite (step:ℝ) m.val
      let U:=fun m:↥sites=>E₀.chargedBandPrimary R order p C par band i a d (((step:ℝ)/d)^n) (center m)
      ∀ atoms:↥sites→OriginalAngularAtoms Q.law₀,∀(wavelength:∀m,Fin (atoms m).count→ℝ)
        (carrier:∀m,WeightCarrierTable ((atoms m).weightField (U m) (wavelength m))),
        let field:=fun z:Model=>∑m:↥sites,∑l:Fin ((atoms m).weightField (U m) (wavelength m)).count,
          fourierHermitianPair (weightFourierVelocity ((atoms m).weightField (U m) (wavelength m)) (carrier m).phase e (some l) z u)
            (weightFourierVelocity ((atoms m).weightField (U m) (wavelength m)) (carrier m).phase e (some l) z v)
        ContDiffOn ℝ ∞ field e.target ∧
        ∀z∈ball (R i.val).center (E₀.width i.val/2),∀k≤N,(h^x)^k*‖iteratedFDeriv ℝ k field z‖≤d^k*price := by
  classical
  intro G P ν Q d K compact e A maskFee slots gridFee price floor step fine sites center U atoms wavelength carrier field
  let jac:=((step:ℝ)/d)^n
  let phi:=fun y:Model=>Real.exp (-(rate/2)*‖y‖^2)
  let m₁:=Q.law₀.real univ
  let value₀:=physicalDensityPolynomialFee p 0 fee
  let ν₁:=(physical_band_radius par band).1
  let hi:=(physical_band_radius par band).2.1
  let unit:=powerGaussianCoefficients G ν ν₁ hi (E₀.unitPacket R order i a)
  let strength:=E₀.actualStrength R order p C i a d
  let α:=E₀.amplitude R i
  let sm:=((E₀.amplitude_data R).1 i).1
  let row:=fun (m:↥sites) (q:Model)=>∑l:Fin ((atoms m).weightField (U m) (wavelength m)).count,
    fourierHermitianPair (weightFourierVelocity ((atoms m).weightField (U m) (wavelength m)) (carrier m).phase e (some l) q u)
      (weightFourierVelocity ((atoms m).weightField (U m) (wavelength m)) (carrier m).phase e (some l) q v)
  have hd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have nj:0≤jac:=pow_nonneg (div_nonneg step.property.le hd.le) _
  have into:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have siteIn(m:↥sites):center m∈K:=(mem_physicalLatticeSites K compact step m.val).mp m.property
  have data(m:↥sites):=E₀.chargedBandPrimary_atoms R order p C par band i a d jac hd nj (center m)
    (into (siteIn m)) (atoms m) (wavelength m) (carrier m) u v
  have reg(m:↥sites):ContDiffOn ℝ ∞ (row m) e.target:=(data m).2.1
  refine ⟨ContDiffOn.sum (fun m _=>reg m),?_⟩
  intro z hz k hk
  have zIn:=into (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))
  have ez:z∈e.target:=(E₀.equation R i).inside zIn
  let dk:=(h^x)^k
  have nd:0≤dk:=pow_nonneg (Real.rpow_nonneg hp.le _) _
  have paid:=E₀.actualStrength_sqrt_jet R order p 0 J (by omega) C i a w fee ({d}:Set ℝ)
    (fun s hs=>by rw [Set.mem_singleton_iff.mp hs,abs_of_pos hd];exact within) source
    (fun s hs y=>by rw [Set.mem_singleton_iff.mp hs];exact floor y)
  let B:=d^k*value₀*|slots|
  let raw:=fun (m:↥sites) (θ:P.commonBody)=>iteratedFDeriv ℝ k
    (fun q:Model=>reachedPositiveHermitianRead Q a unit strength α sm u v d q (siteOffset d q (center m)) θ) z
  have point (m:↥sites) (θ:P.commonBody):‖dk • raw m θ‖≤B*phi (siteOffset d z (center m)):=by
    let c:=center m
    let y:=siteOffset d z c
    have ci:=into (siteIn m)
    have occupied:c+d•y=z:=by
      dsimp only [y,siteOffset]
      rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
      abel
    have top:max 0 (strength c)≤value₀:=by
      rw [max_eq_right ((by norm_num : (0:ℝ)≤1/2).trans (floor ⟨c,ci⟩))]
      exact (le_abs_self _).trans (by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using paid.2.2.1.2 0 le_rfl (d,c) ⟨Set.mem_singleton _,ci⟩)
    have base:=E₀.fixed_center_positive_hermitian_price R order p C i a cut rate value positive early
      par band hp admitted test u v N w within bumps siteSmall c ci θ y (occupied.symm ▸ zIn) k hk
    dsimp only at base
    rw [occupied] at base
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg nd]
    apply base.trans
    have growth:max 0 (strength c)*slots≤value₀*|slots|:=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (le_max_left _ _)).trans
        (mul_le_mul_of_nonneg_right top (abs_nonneg _))
    change d^k*(max 0 (strength c)*slots*phi y)≤B*phi y
    calc
      _≤d^k*(value₀*|slots| * phi y):=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right growth (Real.exp_pos _).le) (pow_nonneg hd.le _)
      _=_:=by dsimp only [B];ring
  have grid:= (exists_original_physical_gaussian_lattice_mass n (rate/2) (half_pos positive)).choose_spec.2
    K compact step d z hd fine
  have summed:jac*(∑m:↥sites,phi (siteOffset d z (center m)))≤gridFee:=by
    simpa only [jac,center,sites,phi,Finset.sum_coe_sort] using grid
  have nn:0≤m₁*B:=mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg hd.le _) paid.2.2.1.1) (abs_nonneg _))
  have each(m:↥sites):dk*‖iteratedFDeriv ℝ k (row m) z‖≤(m₁*B)*(jac*phi (siteOffset d z (center m))):=by
    have eq:iteratedFDeriv ℝ k (row m) z=jac • (atoms m).read (raw m):=(data m).2.2 z ez k
    rw [eq]
    have av:‖(atoms m).read (fun θ=>dk • raw m θ)‖≤m₁*(B*phi (siteOffset d z (center m))):=
      (atoms m).read_norm _ _ (fun j=>point m ((atoms m).point j))
    rw [(atoms m).read_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg nd] at av
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg nj]
    calc
      _=jac*(dk*‖(atoms m).read (raw m)‖):=by ring
      _≤jac*(m₁*(B*phi (siteOffset d z (center m)))):=mul_le_mul_of_nonneg_left av nj
      _=_:=by ring
  change dk*‖iteratedFDeriv ℝ k (fun q=>∑m:↥sites,row m q) z‖≤d^k*price
  rw [iteratedFDeriv_fun_sum_apply (fun m _=>((reg m).contDiffAt (e.open_target.mem_nhds ez)).of_le (by simp))]
  calc
    _≤dk*∑m:↥sites,‖iteratedFDeriv ℝ k (row m) z‖:=mul_le_mul_of_nonneg_left (norm_sum_le _ _) nd
    _≤∑m:↥sites,(m₁*B)*(jac*phi (siteOffset d z (center m))):=by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _=>each m
    _=(m₁*B)*(jac*∑m:↥sites,phi (siteOffset d z (center m))):=by simp only [Finset.mul_sum]
    _≤(m₁*B)*gridFee:=mul_le_mul_of_nonneg_left summed nn
    _=d^k*price:=by dsimp only [B,value₀,m₁,price];ring

end ReachedPositivePacketSampling

end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
