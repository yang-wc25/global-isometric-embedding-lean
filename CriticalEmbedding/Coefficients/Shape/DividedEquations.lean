import CriticalEmbedding.Coefficients.Shape.SpatialAmplitude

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
section PlacedFiniteMaterialTables
open Endpoint GaussianPrimary MeasureTheory Metric
open scoped ENNReal NNReal
variable {L : Type*} [Fintype L] {h : ℕ}
  {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {idx : L} {x₀ : M}
  {j₀ : S₀≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {g₁ : S₀≃L[ℝ] StrongDual ℝ S₀} {H : Type*}
  {laws : H→∀ k,Measure (NativeMarkSource 96 k)} {bounds : H→∀ k,Set (NativeMarkSource 96 k)}
  {r : ℝ} (R : OriginalSpatialSiteRoom (h:=h) site idx j₀ g₁ laws bounds r x₀)
variable (part₀ : (CriticalEmbedding.E n)→ℝ) (regular : ContDiff ℝ ∞ part₀) (cc : HasCompactSupport part₀)
  (inside : tsupport part₀⊆R.active)
local notation "Nₚ" => R.allocatedNormal part₀ regular cc inside
local notation "Aₚ" => R.allocatedCover part₀ regular cc inside

/-- The allocated equation in the normalization used by
`NormalGridMeanMaterial`. Only its two differential certificates need
transport. In particular the stress metric, row and frame are unchanged. -/
def OriginalSpatialSiteRoom.dividedEquation : NormalMeanChart S₀ h site.G (site.chart idx) site.slope where
  domain:=(Nₚ).domain
  openDomain:=(Nₚ).openDomain
  inside:=(Nₚ).inside
  support:=(Nₚ).support
  compact:=(Nₚ).compact
  buffered:=(Nₚ).buffered
  stress:=(Nₚ).stress
  metric:=(Nₚ).metric
  row:=(Nₚ).row
  frame:=(Nₚ).frame
  forcing:=(Nₚ).forcing
  metricSmooth:=(Nₚ).metricSmooth
  rowSmooth:=(Nₚ).rowSmooth
  frameSmooth:=(Nₚ).frameSmooth
  forcingSmooth:=(Nₚ).forcingSmooth
  positive:=(Nₚ).positive
  onto:=(Nₚ).onto
  vanishes:=(Nₚ).vanishes
  normal:=by
    intro z hz b
    change (Nₚ).frame z b∈firstJetNormal (fderiv ℝ (site.G ∘ ((site.chart idx).symm:Model→M)) z)
    rw [(mixed_chart_divided_jets (site:=site) (idx:=idx) z ((Nₚ).inside hz)).1]
    exact (Nₚ).normal z hz b
  shape:=by
    intro z hz u v
    let e := site.chart idx
    let B := site.G ∘ (e.symm:Model→M)
    let F := site.reference ∘ (e.symm:Model→M)
    have jets := mixed_chart_divided_jets (site:=site) (idx:=idx) z ((Nₚ).inside hz)
    change (Nₚ).row z ((Nₚ).stress.symm (symmetricSquareProduct Model u v))=
      site.slope⁻¹ • ((Nₚ).frame z).adjoint
        ((firstJetNormal (fderiv ℝ B z)).starProjection (fderiv ℝ (fderiv ℝ B) z u v))
    rw [(Nₚ).shape z hz u v,jets.1,jets.2 u v]
    change ((site.scale:ℝ)*site.slope)⁻¹ • _=_
    simp only [map_smul,smul_smul,mul_inv_rev]

local notation "Nd" => R.dividedEquation part₀ regular cc inside

/-- Every menu uses the same angular data and unchanged Gram projection
in the divided chart. Both the chosen multipliers and their integrals
are therefore the original ones. -/
def OriginalSpatialSiteRoom.dividedCover (z : (Nd).domain) :
    PhysicalMeanCover Nd z.val z.property R.packet.commonBody where
  count:=(Aₚ z).count
  menu:=fun i=>
    { count:=((Aₚ z).menu i).count,count_pos:=((Aₚ z).menu i).count_pos,
      dim:=((Aₚ z).menu i).dim,coordinates:=((Aₚ z).menu i).coordinates,
      law:=((Aₚ z).menu i).law,mark:=((Aₚ z).menu i).mark,
      integrable:=((Aₚ z).menu i).integrable }
  signed:=(Aₚ z).signed
  mask:=(Aₚ z).mask
  guard:=(Aₚ z).guard
  partition:=(Aₚ z).partition

local notation "Ad" => R.dividedCover part₀ regular cc inside

def OriginalSpatialSiteRoom.dividedGaussian (order:ℕ) :
    SpatialGaussianFamily (site:=site) (i:=idx) Ad (Fin R.packet.count) :=
  let G := R.gaussian part₀ regular cc inside order
  { labels:=G.labels,haar:=G.haar,additiveHaar:=G.additiveHaar,compactAngle:=G.compactAngle,
    weights:=G.weights,weightsContinuous:=G.weightsContinuous,law:=G.law,jacobian:=G.jacobian,
    nonzeroJacobian:=G.nonzeroJacobian,transport:=G.transport,menu:=G.menu,
    measurableDamping:=G.measurableDamping,positiveDamping:=G.positiveDamping,centers:=G.centers,
    offsets:=G.offsets,radius:=G.radius,plan:=G.plan,shrink:=G.shrink,order:=G.order }


/-- The two frequencies are evaluated on the same mark of the same divided
Gaussian family. Both transition derivatives appear because the chart can
move between the physical lattice site and the registered reference. -/
theorem OriginalSpatialSiteRoom.divided_draw_frequency_difference
    (order:ℕ) (j:Fin R.packet.count) (θ:R.packet.commonBody)
    (v:{s:ℝ//0<s}) (J:ℕ) (first:1≤J) (rate value fee:ℝ)
    (values:R.packet.PolynomialGaussianBounds r rate value)
    (K:Set Model) (compact:IsCompact K) (conv:Convex ℝ K) (insideK:K⊆R.active)
    (paid:R.packet.JointCoefficientPrice J v K fee) (d:ℝ)
    {c z:Model} (hc:c∈K) (hz:z∈K) (C Z:Model→L[ℝ]Model) :
    let G:=R.dividedGaussian part₀ regular cc inside order
    let atSite:=((G.menu j).mark θ (d,c)).frequency
    let atRef:=((G.menu j).mark θ (d,z)).frequency
    ‖atSite.comp C-atRef.comp Z‖≤
      ((fee/(v:ℝ))*_root_.Dist.dist c z)*‖C‖+value*‖C-Z‖ := by
  intro G atSite atRef
  let P:=R.packet
  let bare:=fun x:Model=>(P.original j).frequency
    (x,(P.original j).offset x+P.samplingRadius • (P.key j θ).val)
  have eqn(x:Model)(hx:x∈K):((G.menu j).mark θ (d,x)).frequency=bare x:=by
    change R.ground.gate x • bare x=bare x
    rw [(R.ground.plateau x (subset_closure (insideK hx))).eq_of_nhds,one_smul]
  have variation:=P.fixed_sheet_frequency_variation j R.compact v J first fee K compact conv
    (insideK.trans R.subset) paid (P.key j θ) z c hz hc
  have diff:‖atSite-atRef‖≤(fee/(v:ℝ))*_root_.Dist.dist c z:=by
    dsimp only [atSite,atRef]
    rw [eqn c hc,eqn z hz,dist_eq_norm]
    exact variation
  have full:=(R.gaussian_mark_bounds part₀ regular cc inside order rate value values j θ
    ⟨z,insideK hz⟩ d).2
  have bound:‖atRef‖≤value:=(le_max_left _ _).trans full
  have algebra:atSite.comp C-atRef.comp Z=(atSite-atRef).comp C+atRef.comp (C-Z):=by
    ext x
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [algebra]
  exact (norm_add_le _ _).trans (add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right diff (norm_nonneg _)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right bound (norm_nonneg _))))

#print axioms OriginalSpatialSiteRoom.divided_draw_frequency_difference

/-- Read the registered frequency at its physical lattice site and transport it to the
uncut frequency at the reference. The cutoff only needs to equal one at the site. -/
theorem OriginalSpatialSiteRoom.divided_draw_frequency_to_window
    (order:ℕ) (j:Fin R.packet.count) (θ:R.packet.commonBody)
    (v:{s:ℝ//0<s}) (J:ℕ) (first:1≤J) (rate value fee:ℝ)
    (values:R.packet.PolynomialGaussianBounds r rate value)
    (K:Set Model) (compact:IsCompact K) (conv:Convex ℝ K) (subset:K⊆R.packet.window)
    (paid:R.packet.JointCoefficientPrice J v K fee) (d:ℝ)
    {c z:Model} (active:c∈R.active) (hc:c∈K) (hz:z∈K) (C Z:Model→L[ℝ]Model) :
    let G:=R.dividedGaussian part₀ regular cc inside order
    let atSite:=((G.menu j).mark θ (d,c)).frequency
    let field:=R.packet.original j
    let atRef:=field.frequency (z,field.offset z+R.packet.samplingRadius • (R.packet.key j θ).val)
    ‖atSite.comp C-atRef.comp Z‖≤
      (fee/(v:ℝ)*_root_.Dist.dist c z)*‖C‖+value*‖C-Z‖ := by
  intro G atSite field atRef
  let bare:=fun x:Model=>field.frequency (x,field.offset x+R.packet.samplingRadius • (R.packet.key j θ).val)
  have siteEq:atSite=bare c:=by
    change R.ground.gate c • bare c=bare c
    rw [(R.ground.plateau c (subset_closure active)).eq_of_nhds,one_smul]
  have moved:=R.packet.fixed_sheet_frequency_variation j R.compact v J first fee
    K compact conv subset paid (R.packet.key j θ) z c hz hc
  have diff:‖atSite-atRef‖≤fee/(v:ℝ)*_root_.Dist.dist c z:=by
    rw [siteEq,dist_eq_norm]
    exact moved
  let point:Model×NativeMarkSource 96 (R.packet.arity j):=
    (z,field.offset z+R.packet.samplingRadius • (R.packet.key j θ).val)
  let polynomial:=R.packet.sheetPolynomial j 1 point d
  have tuple:=values z (subset hz) j R.packet.samplingRadius
    ⟨R.packet.radius_pos.le,R.sample_eq.le⟩ (R.packet.key j θ) d
  have bounded:‖polynomial.frequency‖≤value:=(le_max_left _ _).trans tuple.2
  have bound:‖atRef‖≤value:=by
    simpa only [polynomial,MaterialHaarRoom.sheetPolynomial,one_smul] using bounded
  have algebra:atSite.comp C-atRef.comp Z=(atSite-atRef).comp C+atRef.comp (C-Z):=by
    ext u
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [algebra]
  exact (norm_add_le _ _).trans (add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right diff (norm_nonneg _)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right bound (norm_nonneg _))))

#print axioms OriginalSpatialSiteRoom.divided_draw_frequency_to_window


/-- The divided-normal equation uses the same source columns as the
purchased joint Haar template. In particular a repeated numerical
column retains its own original label and product-law projection. -/
def OriginalSpatialSiteRoom.divided_template_readings {m₀:ℕ} (slots:Fin m₀≃Fin R.packet.count)
    (order:ℕ) : R.packet.FamilyReadings slots (R.dividedGaussian part₀ regular cc inside order) where
  coordinate z := (R.packet.menu z.val (R.subset z.property)).coordinates
  enumeration _ _ := slots
  label _ _ := rfl
  column z a j := ((R.packet.templateRaw_columns slots z.val (R.subset z.property) a j).1).trans
    (R.packet.common_column R.haar R.compact z.val (R.subset z.property) (slots j)).symm
  read z a := (R.packet.templateRaw_columns slots z.val (R.subset z.property) a a).2.2.1
  mask _ _ := rfl
  guard _ _ := rfl

theorem OriginalSpatialSiteRoom.dividedEnergy (order:ℕ) (j:Fin R.packet.count) :
    let G := R.dividedGaussian part₀ regular cc inside order
    GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j) :=
  let pol := R.polarization part₀ regular cc inside order j
  ⟨pol.active,pol.leading⟩

/-- Buy the radial source before choosing any Gaussian plan. On every
later allocated table its first frequency and its damping and chirp are
read at the same original sheet point and the same radial coordinate. -/
theorem OriginalSpatialSiteRoom.purchaseRadialFirstBall {y : Model}
    (N : NormalMeanChart S₀ h site.reference (site.chart idx) site.σ)
    (P : MaterialHaarRoom laws bounds N y)
    (back : (site.chart idx).symm y=x₀) (stress : N.stress=j₀) (metric : N.metric=fun _=>g₁)
    (sample : P.samplingRadius=r) (agree : EqOn N.forcing
      ((integerFeedbackStressRead j₀) ∘ chartTensorField (site.chart idx) site.demand.val) P.window)
    (haar : ∀j k,(laws j k).IsAddHaarMeasure) (compact : ∀j k,IsCompact (bounds j k))
    (t : ℝ) (ht : 0<t) (window : P.window=Metric.ball y t)
    (source : Metric.closedBall y (t/2)⊆CenteredGaussianMenu.sourceInterior site idx)
    (signed : ∀z,∀hz:z∈P.window,(P.menu z hz).Signed) (keepWindow : Bool := false) :
    ∃ R : OriginalSpatialSiteRoom (h:=h) site idx j₀ g₁
        (nativeRadialLaws laws) (nativeRadialBodies bounds) r x₀,
      ∃ labels : Fin P.count ≃ Fin R.packet.count,
        R.center=y ∧ R.normal=N ∧ R.radius=t/4 ∧ R.active=Metric.ball y (t/4) ∧
        R.ground.cut=(⟨1,2,one_pos,by norm_num⟩:ContDiffBump (0:Model)) ∧
        P.RadialGaussianReadings R.packet labels ∧ R.packet.window=P.window ∧
        (∀j,R.packet.arity (labels j)=P.arity j+1 ∧ R.packet.sheet (labels j)=P.sheet j) ∧
        (∀ m (slots : Fin m≃Fin P.count),
          EqOn (R.packet.templateRaw (slots.trans labels)) (P.templateRaw slots) P.window) ∧
        (∀ m (slots : Fin m≃Fin P.count) J v scalar price keep,
          P.PhysicalMeanPrice slots site idx J v scalar price keep →
          R.packet.PhysicalMeanPrice (slots.trans labels) site idx J v scalar price keep) ∧
        ∀ j,∃ read : nativeRadialBody (bounds (P.sheet j) (P.arity j)) ≃ᵐ
              nativeRadialBodies bounds (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
          MeasurePreserving read
            (compactMaterialHaar (nativeRadialBody (bounds (P.sheet j) (P.arity j)))
              (nativeRadialLaw (laws (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) ∧
          MeasurePreserving ((nativeRadialAngularKey _) ∘ read.symm)
            (R.packet.sheetLaw (labels j)) (P.sheetLaw j) ∧
          MaterialEstimateWithRows keepWindow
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
            mark.chirp=markHessianForm (α • old.angular.hessian p) coords Complex.reCLM := by
  classical
  letI (j : H) (k : ℕ) : (laws j k).IsAddHaarMeasure := haar j k
  obtain ⟨P',labels,parameters,win,radii,originalBasis,_,_,layout,columns,raw,prices,field⟩ := P.radial_purchase_with_parameters haar compact
  have newHaar (j : H) : ∀ k,(nativeRadialLaws laws j k).IsAddHaarMeasure
    | 0 => haar j 0
    | k+1 => nativeRadialLaw_haar (laws j k)
  have newCompact (j : H) : ∀ k,IsCompact (nativeRadialBodies bounds j k)
    | 0 => compact j 0
    | k+1 => nativeRadialBody_compact (compact j k)
  have signed' (z : Model) (hz : z∈P'.window) : (P'.menu z hz).Signed := by
    have old : z∈P.window := win ▸ hz
    intro u hu
    obtain ⟨j,hj⟩ := signed z old u hu
    exact ⟨labels j,by rwa [←P'.vector_eq z hz,(columns z old j).2,P.vector_eq z old]⟩
  let R := OriginalSpatialSiteRoom.ofFirstBall (site:=site) (i:=idx) N P' back stress metric
    (radii.trans sample) (win.symm ▸ agree) (fun j=>newHaar _ _) (fun j=>newCompact _ _)
    t ht (win.trans window) source signed'
  refine ⟨R,labels,rfl,rfl,rfl,rfl,rfl,parameters,win,layout,raw,fun m slots=>prices m slots L site idx,?_⟩
  intro j
  obtain ⟨read,pres,atDraw⟩ := field j
  refine ⟨read,pres,?_,?_,?_⟩
  · let K:=bounds (P.sheet j) (P.arity j)
    let μ₀:=laws (P.sheet j) (P.arity j)
    have back : MeasurePreserving read.symm (R.packet.sheetLaw (labels j))
        (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ₀)) := by
      refine ⟨read.symm.measurable,?_⟩
      rw [←pres.map_eq,Measure.map_map read.symm.measurable read.measurable,
        show (read.symm : _→_) ∘ read=id from funext read.symm_apply_apply,Measure.map_id]
    have angular : MeasurePreserving (nativeRadialAngularKey K)
        (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ₀)) (P.sheetLaw j) :=
      ⟨(nativeRadialAngularKey_continuous _).measurable,nativeRadialLaw_angular μ₀ K (compact _ _)⟩
    exact angular.comp back
  · apply MaterialEstimateWithRows.of_pair
    · intro z hz θ
      have same:=(atDraw z hz (read.symm θ)).2.2.2
      simpa only [read.apply_symm_apply] using same
    · refine ⟨originalBasis,?_⟩
      intro z hz θ
      have same:=(atDraw z hz (read.symm θ)).1
      simpa only [read.apply_symm_apply] using same
  intro part reg cc inside order z θ d mark draw key old p α coords
  have hz : z.val∈P.window := win ▸ R.subset z.property
  have h := atDraw z.val hz draw
  dsimp only at h
  rw [show read draw=R.packet.key (labels j) θ from read.apply_symm_apply _] at h
  let fresh := P'.original (labels j)
  let pt := (z.val,fresh.offset z.val+P'.samplingRadius • (R.packet.key (labels j) θ).val)
  have gate := (R.ground.plateau z.val (subset_closure z.property)).eq_of_nhds
  change R.ground.gate z.val • fresh.frequency pt=_ ∧
    R.ground.gate z.val • markHessianForm (fresh.angular.hessian pt) coords Complex.imCLM=_ ∧
    R.ground.gate z.val • markHessianForm (fresh.angular.hessian pt) coords Complex.reCLM=_
  rw [gate,one_smul,one_smul,one_smul]
  exact ⟨h.1,congrArg (fun A=>markHessianForm A coords Complex.imCLM) h.2.1,
    congrArg (fun A=>markHessianForm A coords Complex.reCLM) h.2.1⟩

/-- The original radial key fixes the material angle at the frozen site and the
common reference. The physical Gaussian frequency is the first slot of the same
mark that supplies the damping and the chirp. -/
theorem OriginalSpatialSiteRoom.purchaseRadialFirstBall_at_reference {y : Model}
    (N : NormalMeanChart S₀ h site.reference (site.chart idx) site.σ)
    (P : MaterialHaarRoom laws bounds N y)
    (back : (site.chart idx).symm y=x₀) (stress : N.stress=j₀) (metric : N.metric=fun _=>g₁)
    (sample : P.samplingRadius=r) (agree : EqOn N.forcing
      ((integerFeedbackStressRead j₀) ∘ chartTensorField (site.chart idx) site.demand.val) P.window)
    (haar : ∀j k,(laws j k).IsAddHaarMeasure) (compact : ∀j k,IsCompact (bounds j k))
    (t : ℝ) (ht : 0<t) (window : P.window=Metric.ball y t)
    (source : Metric.closedBall y (t/2)⊆CenteredGaussianMenu.sourceInterior site idx)
    (signed : ∀z,∀hz:z∈P.window,(P.menu z hz).Signed) (keepWindow : Bool := false) :
    ∃ R : OriginalSpatialSiteRoom (h:=h) site idx j₀ g₁
        (nativeRadialLaws laws) (nativeRadialBodies bounds) r x₀,
      ∃ labels : Fin P.count ≃ Fin R.packet.count,
        R.center=y ∧ R.normal=N ∧ R.radius=t/4 ∧ R.active=Metric.ball y (t/4) ∧
        R.ground.cut=(⟨1,2,one_pos,by norm_num⟩:ContDiffBump (0:Model)) ∧
        P.RadialGaussianReadings R.packet labels ∧ R.packet.window=P.window ∧
        (∀j,R.packet.arity (labels j)=P.arity j+1 ∧ R.packet.sheet (labels j)=P.sheet j) ∧
        (∀ m (slots : Fin m≃Fin P.count),
          EqOn (R.packet.templateRaw (slots.trans labels)) (P.templateRaw slots) P.window) ∧
        (∀ m (slots : Fin m≃Fin P.count) J v scalar price keep,
          P.PhysicalMeanPrice slots site idx J v scalar price keep →
          R.packet.PhysicalMeanPrice (slots.trans labels) site idx J v scalar price keep) ∧
        ∀ j,∃ read : nativeRadialBody (bounds (P.sheet j) (P.arity j)) ≃ᵐ
              nativeRadialBodies bounds (R.packet.sheet (labels j)) (R.packet.arity (labels j)),
          MeasurePreserving read
            (compactMaterialHaar (nativeRadialBody (bounds (P.sheet j) (P.arity j)))
              (nativeRadialLaw (laws (P.sheet j) (P.arity j)))) (R.packet.sheetLaw (labels j)) ∧
          MeasurePreserving ((nativeRadialAngularKey _) ∘ read.symm)
            (R.packet.sheetLaw (labels j)) (P.sheetLaw j) ∧
          MaterialEstimateWithRows keepWindow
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
                (1+P.samplingRadius)*((fee/(v:ℝ))*_root_.Dist.dist z.val zref)*‖transition‖ := by
  obtain ⟨R,labels,center,normal,rad,active,cut,readings,sameWindow,layout,table,mean,fields⟩ :=
    OriginalSpatialSiteRoom.purchaseRadialFirstBall N P back stress metric sample agree haar compact t ht
      window source signed (keepWindow:=keepWindow)
  refine ⟨R,labels,center,normal,rad,active,cut,readings,sameWindow,layout,table,mean,?_⟩
  intro j
  obtain ⟨read,measure,angular,ratio,evaluates⟩:=fields j
  refine ⟨read,measure,angular,ratio,?_⟩
  intro part reg cc inside order z θ d mark draw key old pt α coords
  have original:=evaluates part reg cc inside order z θ d
  have interval : (nativeRadialSourceSplit (P.arity j) draw.val).2∈nativeRadialInterval :=
    draw.property.2
  have range : α∈Icc (1:ℝ) (1+P.samplingRadius):=by
    have nonnegative:0≤(nativeRadialSourceSplit (P.arity j) draw.val).2+1/2:=by linarith [interval.1]
    have small:(nativeRadialSourceSplit (P.arity j) draw.val).2+1/2≤1:=by linarith [interval.2]
    exact ⟨le_add_of_nonneg_right (mul_nonneg P.radius_pos.le nonnegative),
      add_le_add_left (mul_le_of_le_one_right P.radius_pos.le small) 1⟩
  refine ⟨original.1,original.2.1,original.2.2,range,?_⟩
  intro K kc kv inWindow v J first fee paid zref href atSite transition target
  let bare:=fun a:Model=>old.frequency (a,old.offset a+P.samplingRadius • key.val)
  have moved:=P.fixed_sheet_frequency_variation j (fun l=>compact _ _) v J first fee K kc kv
    inWindow paid key zref z.val href atSite
  have eqn : mark.frequency.comp transition-target.comp transition=
      (α • (bare z.val-bare zref)).comp transition:=by
    change mark.frequency.comp transition-(α • bare zref).comp transition=_
    rw [show mark.frequency=α • bare z.val from original.1,smul_sub]
    rfl
  rw [eqn]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le range.1),dist_eq_norm]
  exact mul_le_mul range.2 moved (norm_nonneg _) (zero_le_one.trans (range.1.trans range.2))

open GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- Evaluate the prepaid mean primitive on the exact divided table and
polarization of this source room. -/
theorem OriginalSpatialSiteRoom.divided_material_price {m₀:ℕ} (slots:Fin m₀≃Fin R.packet.count)
    (order J:ℕ) (v:{t:ℝ // 0<t}) (scalar price:ℝ)
    (paid:R.packet.PhysicalMeanPrice slots site idx J v scalar price) :
    let G:=R.dividedGaussian part₀ regular cc inside order
    let pol:=R.dividedEnergy part₀ regular cc inside order
    ForcingJet J v (Nd).domain ((Nd).domain∩site.obs idx)
      ((Nd).materialMeanDifference Ad (G.table pol) site.demand scalar 0) price ∧
    (∀ z:(Nd).domain,z.val∈site.obs idx→∀ j:Fin R.packet.count,
      (Ad z).guard (G.labels z j).1=1→0<(Ad z).selected 0 scalar
        ((Nd).readGlobalMeanTensor site.demand z.val) (G.labels z j).1 (G.labels z j).2) ∧
    price≤price*site.δ^(-1:ℝ) := by
  intro G pol
  exact paid h Nd rfl R.subset _ R.packet.commonBody Ad G pol
    (R.divided_template_readings part₀ regular cc inside slots order)

open GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
theorem OriginalSpatialSiteRoom.divided_material_price_with_floor {m₀:ℕ} (slots:Fin m₀≃Fin R.packet.count)
    (order J:ℕ) (v:{t:ℝ // 0<t}) (scalar price:ℝ)
    (paid:R.packet.PhysicalMeanPrice slots site idx J v scalar price (keepFloor:=true)) :
    let G:=R.dividedGaussian part₀ regular cc inside order
    let pol:=R.dividedEnergy part₀ regular cc inside order
    ForcingJet J v (Nd).domain ((Nd).domain∩site.obs idx)
      ((Nd).materialMeanDifference Ad (G.table pol) site.demand scalar 0) price ∧
    (∀ z:(Nd).domain,z.val∈site.obs idx→∀ j:Fin R.packet.count,
      (Ad z).guard (G.labels z j).1=1→1≤(Ad z).selected 0 scalar
        ((Nd).readGlobalMeanTensor site.demand z.val) (G.labels z j).1 (G.labels z j).2) ∧
    price≤price*site.δ^(-1:ℝ) := by
  intro G pol
  exact paid h Nd rfl R.subset _ R.packet.commonBody Ad G pol
    (R.divided_template_readings part₀ regular cc inside slots order)

/-- For every intensity and every degree the transformed table reads
the very same operator. This identifies the full triangular recurrence
and the selected stress difference in the normalization used for the
mixed-site block. -/
theorem OriginalSpatialSiteRoom.divided_table_reads (order:ℕ) (C₀:ℝ) :
    let G := R.dividedGaussian part₀ regular cc inside order
    let pol := R.dividedEnergy part₀ regular cc inside order
    let T := G.table pol
    let old := R.table part₀ regular cc inside order
    (∀ z:(Nd).domain,∀ k B,(Ad z).selected k C₀ B=(Aₚ z).selected k C₀ B) ∧
    (∀ k (t:MeanIntensityField Ad),T.operator k t=old.operator k t) ∧
    ∀ k,(Nd).materialMeanDifference Ad T site.demand C₀ k =
      (Nₚ).materialMeanDifference Aₚ old site.demand C₀ k := by
  intro G pol T old
  refine ⟨fun _ _ _=>rfl,fun _ _=>rfl,?_⟩
  intro k
  rfl

/-- The same jointly smooth polynomial mark, signed density, and compact
center buffer certify the coefficient of the divided family. -/
def OriginalSpatialSiteRoom.dividedCoefficient (order:ℕ) (j:Fin R.packet.count)
    (t:MeanIntensityField Aₚ) (E₁:(R.gaussian part₀ regular cc inside order).Coefficients j t) :
    (R.dividedGaussian part₀ regular cc inside order).Coefficients j t where
  buffer:=E₁.buffer
  openBuffer:=E₁.openBuffer
  centers:=E₁.centers
  inside:=E₁.inside
  placed:=E₁.placed
  raw:=E₁.raw
  smooth:=E₁.smooth
  marks:=E₁.marks
  density:=E₁.density
  smoothDensity:=E₁.smoothDensity
  certified:=E₁.certified
  compactCenters:=E₁.compactCenters
  compact:=E₁.compact
  contains:=E₁.contains
  definite:=E₁.definite

theorem OriginalSpatialSiteRoom.divided_stage_coefficients (order:ℕ) (C₀:ℝ) :
    let G := R.dividedGaussian part₀ regular cc inside order
    let pol := R.dividedEnergy part₀ regular cc inside order
    let T := G.table pol
    let target := fun z:(Nd).domain=>(Nd).readGlobalMeanTensor site.demand z.val
    ∀ k,∃ E₁:∀ j,G.Coefficients j (constructedMeanGrade Ad target C₀ T.operator k).2,
      ∀ j,closure (Nd).domain⊆interior (E₁ j).compactCenters := by
  intro G pol T target k
  obtain ⟨E,thick⟩ := (R.recursive_intensities part₀ regular cc inside order C₀ k).2
  exact ⟨fun j=>R.dividedCoefficient part₀ regular cc inside order j _ (E j),thick⟩

/-- In the chart used by the mixed-site estimates, the exact selected
grade-zero density is strictly positive simultaneously on all labels
once the physical target bound has been inserted in the amplitude. -/
theorem OriginalSpatialSiteRoom.divided_positive_price (order:ℕ) :
    let G := R.dividedGaussian part₀ regular cc inside order
    ∃ rate>0,∀ bound C₀:ℝ,0≤bound→rate*(1+bound)≤C₀→∀ z:(Nd).domain,
      ∀ j:Fin R.packet.count,∀ H₁:StrongDual ℝ S₀,‖H₁‖≤bound →
        0<(Ad z).selected 0 C₀ H₁ (G.labels z j).1 (G.labels z j).2 :=
  R.positive_intensity part₀ regular cc inside order

end PlacedFiniteMaterialTables


section GlobalReachedGaussianTables

open Endpoint GaussianPrimary MeasureTheory Metric CriticalEmbedding.Convergence Convergence.Smoothing
open scoped ENNReal NNReal

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)}
  {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)

local notation:max "chartOf" x:arg => site.chart (owner x)
local notation:max "activeOf" x:arg => (R x).active
local notation:max "coreOf" x:arg => (R x).center

/-- The finite set of original material points and the one physical
partition used in every later Gaussian table. The Euclidean weights are
the zero extensions from these same charts. -/
structure ReachedGaussianPartition where
  labels : Finset M
  width : M→ℝ
  gap : ℝ
  positiveGap : 0<gap
  buffer : ∀ x,0<width x ∧ Metric.closedBall (coreOf x) (width x)⊆activeOf x ∩ (chartOf x).target
  gap_le : ∀ x∈labels,gap≤width x/2
  covers : ∀ p:M,∃ x∈labels,p∈(chartOf x).source ∩ (chartOf x) ⁻¹' Metric.ball (coreOf x) (width x/2)
  part : SmoothPartitionOfUnity ↥labels IM M (univ:Set M)
  subordinate : part.IsSubordinate (fun i => (chartOf i.val).source ∩
    (chartOf i.val) ⁻¹' Metric.ball (coreOf i.val) (width i.val/2))
  sum : ∀ p:M,∑ i,part i p=1
  charts : ∀ i:↥labels,let f₀ := materialChartPart (chartOf i.val) (part i)
    ContDiff ℝ ∞ f₀ ∧ HasCompactSupport f₀ ∧ tsupport f₀⊆activeOf i.val ∧
    EqOn f₀ ((part i:M→ℝ) ∘ ((chartOf i.val).symm:Model→M)) (chartOf i.val).target ∧
    (∀ z,f₀ z∈Icc (0:ℝ) 1) ∧
    (∀ z∈(chartOf i.val).target,∀ k:ℕ,iteratedFDeriv ℝ k f₀ z=
      iteratedFDeriv ℝ k ((part i:M→ℝ) ∘ ((chartOf i.val).symm:Model→M)) z) ∧
    ∀ k:ℕ,tsupport (iteratedFDeriv ℝ k f₀)⊆activeOf i.val
  prices : ∀ J:ℕ,∃ b>0,∀ i:↥labels,∀ k≤J,∀ z:Model,
    ‖iteratedFDeriv ℝ k (materialChartPart (chartOf i.val) (part i)) z‖≤b

  amplitudeBase : SmoothPartitionOfUnity ↥labels IM M (univ:Set M)
  squares : part=materialSquarePartition amplitudeBase

theorem original_mixed_chart_maximal (i : L) :
    site.chart i∈IsManifold.maximalAtlas IM ∞ M :=
  nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale

/-- Select the finite physical cover using half of each purchased source
radius. Compactness selects labels and does not decrease their radii. -/
theorem exists_reached_gaussian_partition_with_width :
    ∃F₀:ReachedGaussianPartition R,F₀.width=(fun x=>(R x).radius/2) := by
  classical
  let width:=fun x:M=>(R x).radius/2
  have buffer (x:M):0<width x ∧ Metric.closedBall (coreOf x) (width x)⊆activeOf x ∩ (chartOf x).target:=by
    have hr:0<(R x).radius:=(R x).positive
    refine ⟨half_pos hr,?_⟩
    intro z hz
    have h:z∈activeOf x:=Metric.closedBall_subset_ball (half_lt_self hr) hz
    exact ⟨h,(R x).normal.inside ((R x).packet.inDomain ((R x).subset h))⟩
  let B:=fun x:M=>(chartOf x).source∩(chartOf x) ⁻¹' Metric.ball (coreOf x) (width x/2)
  have bo (x:M):IsOpen (B x):=(chartOf x).continuousOn.isOpen_inter_preimage (chartOf x).open_source Metric.isOpen_ball
  have all:(univ:Set M)⊆⋃x,B x:=by
    intro x _
    have target:(coreOf x)∈(chartOf x).target:=(R x).normal.inside (R x).inside
    refine mem_iUnion.mpr ⟨x,?_,?_⟩
    · simpa only [(R x).material] using (chartOf x).map_target target
    · have same:(chartOf x) x=coreOf x:=
        (congrArg (fun z:M=>(chartOf x) z) (R x).material.symm).trans ((chartOf x).right_inv target)
      change (chartOf x) x∈Metric.ball (coreOf x) (width x/2)
      rw [same]
      exact Metric.mem_ball_self (half_pos (buffer x).1)
  obtain ⟨I,chosen⟩:=isCompact_univ.elim_finite_subcover B bo all
  have cover (z:M):∃x∈I,z∈B x:=mem_iUnion₂.mp (chosen (mem_univ z))
  let rad:=insert 1 (I.image (fun x=>width x/2))
  have present:rad.Nonempty:=⟨1,Finset.mem_insert_self _ _⟩
  let gap:=rad.min' present
  have pos:0<gap:=by
    have hg:=rad.min'_mem present
    rcases Finset.mem_insert.mp hg with h|h
    · change 0<rad.min' present
      rw [h] <;> exact one_pos
    · obtain ⟨x,_,eq⟩:=Finset.mem_image.mp h
      change 0<rad.min' present
      rw [←eq]
      exact half_pos (buffer x).1
  have floor (x) (hx:x∈I):gap≤width x/2:=
    rad.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
  have coverI:(univ:Set M)⊆⋃i:↥I,B i.val:=by
    intro z _
    obtain ⟨x,hx,hit⟩:=cover z
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hit⟩
  obtain ⟨p,sub⟩:=SmoothPartitionOfUnity.exists_isSubordinate IM isClosed_univ
    (fun i:↥I=>B i.val) (fun i=>bo i.val) coverI
  let q := materialSquarePartition p
  have subq : q.IsSubordinate (fun i:↥I => (chartOf i.val).source ∩
      (chartOf i.val) ⁻¹' Metric.ball (coreOf i.val) (width i.val/2)) :=
    materialSquarePartition_subordinate p sub
  have collar (i:↥I) : Metric.closedBall (coreOf i.val) (width i.val)⊆
      (chartOf i.val).target ∩ activeOf i.val :=
    fun _ hz => ⟨((buffer i.val).2 hz).2,((buffer i.val).2 hz).1⟩
  obtain ⟨each,_,price⟩ := finite_euclidean_material_partition q (fun i:↥I=>chartOf i.val)
    (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val)) (fun i=>coreOf i.val)
    (fun i=>width i.val) (fun i=>activeOf i.val) (fun i=>subq i) collar
  refine ⟨⟨I,width,gap,pos,buffer,floor,cover,q,subq,?_,?_,price,p,rfl⟩,rfl⟩
  · intro x
    exact materialSquareAmplitude_sum_sq p x
  · intro i
    obtain ⟨reg,compact,_,support,range,jets,interiorSupport⟩ := each i
    exact ⟨reg,compact,support,materialChartPart_on_target (chartOf i.val) (q i),range,jets,interiorSupport⟩


/-- This number depends on the original finite chart index and dimension.
The reached centers, root width and global Gaussian tables come later. -/
def physicalMaterialOverlap (M₀:Type*) [TopologicalSpace M₀] [ChartedSpace Model M₀]
    [T2Space M₀] [IsManifold IM ∞ M₀] [BoundarylessManifold IM M₀] [CompactSpace M₀]
    (L₀:Type*) [Fintype L₀] : ℕ :=
  (exists_quantitative_material_partition (n:=n) (M:=M₀) (L₀:=L₀)).choose

/-- Certificates for the bumps actually used by the partition of a
reached Gaussian family, in the same chart and at the same center. -/
def ReachedGaussianPartition.PhysicalBumps (E₀:ReachedGaussianPartition R) (w:ℝ) : Prop :=
  ∃ hw:0<w,w≤1 ∧
    let scale:{s:ℝ//0<s}:=⟨w,hw⟩
    let bump:=fun i:↥E₀.labels=>materialPhysicalBump (chartOf i.val) (coreOf i.val) scale
    (∀i:↥E₀.labels,Metric.closedBall (coreOf i.val) (4*w)⊆activeOf i.val∩(chartOf i.val).target) ∧
    (∀p:M,∃i:↥E₀.labels,bump i p=1) ∧
    (∀p:M,(Finset.univ.filter (fun i:↥E₀.labels=>p∈tsupport (bump i))).card≤
      physicalMaterialOverlap (n:=n) M L) ∧
    (∀i:↥E₀.labels,tsupport (E₀.amplitudeBase i:M→ℝ)=tsupport (bump i)) ∧
    ∀i p,materialSquareAmplitude E₀.amplitudeBase i p=bump i p*(Real.sqrt (∑ j,(bump j p)^2))⁻¹

/-- Choose the labels before the Gaussian plans are built. Their amplitudes
are the normalized fixed-profile bumps of the original common flight scale. -/
theorem exists_reached_gaussian_partition_on_flight (w:ℝ) (hw:0<w) (small:w≤1)
    (room:∀x:M,(R x).radius=32*w) :
    ∃E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
      E₀.PhysicalBumps R w := by
  classical
  let scale:{s:ℝ//0<s}:=⟨w,hw⟩
  let width:=fun x:M=>(R x).radius/2
  have centerTarget (x:M):coreOf x∈(chartOf x).target:=(R x).normal.inside (R x).inside
  have full (x:M):0<width x ∧ Metric.closedBall (coreOf x) (width x)⊆activeOf x∩(chartOf x).target:=by
    have positive:0<(R x).radius:=(R x).positive
    refine ⟨half_pos positive,?_⟩
    intro z hz
    have here:z∈activeOf x:=Metric.closedBall_subset_ball (half_lt_self positive) hz
    exact ⟨here,(R x).normal.inside ((R x).packet.inDomain ((R x).subset here))⟩
  have buf (x:M):Metric.closedBall (coreOf x) (4*w)⊆activeOf x∩(chartOf x).target:=by
    apply (Metric.closedBall_subset_closedBall ?_).trans (full x).2
    dsimp [width]
    rw [room x]
    linarith
  obtain ⟨I,p,cover,sub,support,overlap,chart,actual⟩ :=
    (exists_quantitative_material_partition (n:=n) (M:=M) (L₀:=L)).choose_spec
      site.chart (fun l=>original_mixed_chart_maximal (site:=site) l)
      owner (fun x=>coreOf x) centerTarget (fun x=>(R x).material) scale
      (fun x=>(buf x).trans inter_subset_right)
  have eight (x:M):width x/2=8*w:=by dsimp [width]; rw [room x]; ring
  have covered (x:M):∃y∈I,x∈(chartOf y).source∩(chartOf y) ⁻¹' Metric.ball (coreOf y) (width y/2):=by
    obtain ⟨y,hy,src,«near»⟩:=cover x
    refine ⟨y,hy,src,?_⟩
    change _root_.Dist.dist ((chartOf y) x) (coreOf y)<width y/2
    rw [eight]
    change _root_.Dist.dist ((chartOf y) x) (coreOf y)<2*w at «near»
    linarith only [«near»,hw]
  have subp:p.IsSubordinate (fun i:↥I=>(chartOf i.val).source∩
      (chartOf i.val) ⁻¹' Metric.ball (coreOf i.val) (width i.val/2)):=by
    simpa only [eight] using sub
  let q:=materialSquarePartition p
  have subq:=materialSquarePartition_subordinate p subp
  have collar (i:↥I):Metric.closedBall (coreOf i.val) (width i.val)⊆(chartOf i.val).target∩activeOf i.val:=
    fun _ hz=>⟨((full i.val).2 hz).2,((full i.val).2 hz).1⟩
  obtain ⟨each,_,prices⟩:=finite_euclidean_material_partition q (fun i:↥I=>chartOf i.val)
    (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val))
    (fun i=>coreOf i.val) (fun i=>width i.val) (fun i=>activeOf i.val) (fun i=>subq i) collar
  let E₀:ReachedGaussianPartition R:=
    ⟨I,width,8*w,by positivity,full,(fun x _=>(eight x).ge),covered,q,subq,
      materialSquareAmplitude_sum_sq p,(fun i=>by
        obtain ⟨reg,cc,_,subt,range,jets,supported⟩:=each i
        exact ⟨reg,cc,subt,materialChartPart_on_target (chartOf i.val) (q i),range,jets,supported⟩),
      prices,p,rfl⟩
  refine ⟨E₀,rfl,hw,small,fun i=>buf i.val,?_,overlap,support,actual⟩
  intro x
  obtain ⟨y,hy,src,«near»⟩:=cover x
  exact ⟨⟨y,hy⟩,materialPhysicalBump_one _ _ scale src «near».le⟩

theorem exists_reached_gaussian_partition : Nonempty (ReachedGaussianPartition R) :=
  ⟨(exists_reached_gaussian_partition_with_width R).choose⟩

variable (E₀ : ReachedGaussianPartition R)

/-- This is the physical oscillatory amplitude. On every chart its square
is precisely the mask consumed by the two-position Gaussian table. -/
def ReachedGaussianPartition.amplitude (i : ↥E₀.labels) : M→ℝ :=
  materialSquareAmplitude E₀.amplitudeBase i


/-- The transition and amplitude constants are fixed by the original
unscaled atlas, compact material windows, and requested order. -/
def materialNativeAmplitudePrice {L₀:Type*} [Fintype L₀] (base:BufferedScalarAtlas L₀ n M)
    (geometry:MixedPriceGeometry base) (J:ℕ) : ℝ :=
  let transitions:=compact_material_native_transition_price base.chart base.smoothChart geometry.window
    (fun j=>(geometry.closed j).isCompact) geometry.inside J
  (quantitative_material_amplitude_observer_prices (n:=n) (M:=M) J
    (physicalMaterialOverlap (n:=n) M L₀) transitions.choose transitions.choose_spec.1).choose

/-- An observer pays only the actual overlap: its material point and
the active bump both lie in the corresponding original compact chart
windows. The fee is independent of scale and of the chosen centers. -/
theorem ReachedGaussianPartition.physical_amplitude_observer (w:ℝ)
    (bumps:E₀.PhysicalBumps R w) (scaleSmall:(site.scale:ℝ)≤1) (J:ℕ) (o:L)
    (Z:Set Model) (observed:Z⊆CenteredGaussianMenu.sourceInterior site o) :
    ∃pos:0<w,∀i:↥E₀.labels,WeightedJetBound J (⟨w,pos⟩:{s:ℝ//0<s}) Z
      ((E₀.amplitude R i) ∘ ((site.chart o).symm:Model→M))
      (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ J) := by
  obtain ⟨hw,small,inner,covered,overlap,_,amplitude⟩:=bumps
  let scale:{s:ℝ//0<s}:=⟨w,hw⟩
  let shape:=fun i:↥E₀.labels=>materialPhysicalBump (chartOf i.val) (coreOf i.val) scale
  let trans:=compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun l=>(site.closed l).isCompact) site.inside J
  let A:=trans.choose
  have one:1≤A:=trans.choose_spec.1
  let cost:=quantitative_material_amplitude_observer_prices (n:=n) (M:=M) J
    (physicalMaterialOverlap (n:=n) M L) A one
  refine ⟨hw,?_⟩
  apply cost.choose_spec.2 (fun i:↥E₀.labels=>chartOf i.val)
    (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val)) (fun i=>coreOf i.val)
    scale small (fun i=>(inner i).trans inter_subset_right) covered overlap E₀.amplitudeBase amplitude
    (site.chart o) (original_mixed_chart_maximal (site:=site) o) Z
    (fun z hz=>(interior_subset (observed hz)).1)
  intro i z hz live k positive enough
  let x:=(site.chart o).symm z
  have atObserver:z∈(site.chart o).target ∧ x∈site.window o:=interior_subset (observed hz)
  have inOwner:=materialPhysicalBump_support_read (chartOf i.val) (coreOf i.val) scale
    ((inner i).trans inter_subset_right) live
  have active:(chartOf i.val) x∈activeOf i.val:=(inner i (Metric.mem_closedBall.mpr inOwner.2)).1
  have gain:(chartOf i.val) x∈CenteredGaussianMenu.sourceInterior site (owner i.val):=
    (R i.val).source (subset_closure active)
  have member:(chartOf i.val).symm ((chartOf i.val) x)∈site.window (owner i.val):=(interior_subset gain).2
  rw [(chartOf i.val).left_inv inOwner.1] at member
  exact trans.choose_spec.2 (owner i.val) o (site.center (owner i.val)) (site.center o) site.scale
    scaleSmall k positive enough z atObserver.1 ⟨member,atObserver.2⟩

theorem ReachedGaussianPartition.amplitude_data :
    (∀ i,(ContMDiff IM 𝓘(ℝ,ℝ) ∞ (E₀.amplitude R i)) ∧
      (∀ x,(E₀.amplitude R i x)∈Icc (0:ℝ) 1) ∧
      tsupport (E₀.amplitude R i)=tsupport (E₀.part i : M→ℝ) ∧
      ∀ x,E₀.part i x=(E₀.amplitude R i x)^2) ∧
    (∀ x:M,∑ i,(E₀.amplitude R i x)^2=1) ∧
    let a := fun i : ↥E₀.labels => materialChartPart (chartOf i.val) (E₀.amplitude R i)
    (∀ i,ContDiff ℝ ∞ (a i) ∧ HasCompactSupport (a i) ∧ tsupport (a i)⊆activeOf i.val ∧
      materialChartPart (chartOf i.val) (E₀.part i)=(fun z=>(a i z)^2)) ∧
      ∀ J:ℕ,∃ C>0,∀ i,∀ k≤J,∀ z:Model,‖iteratedFDeriv ℝ k (a i) z‖≤C := by
  classical
  let p := E₀.amplitudeBase
  have same (i:↥E₀.labels) : tsupport (E₀.part i : M→ℝ)=tsupport (p i : M→ℝ) := by
    rw [E₀.squares]
    exact materialSquarePartition_tsupport p i
  have ownerSupport (i:↥E₀.labels) : tsupport (p i : M→ℝ)⊆(chartOf i.val).source := by
    rw [←same i]
    exact (E₀.subordinate i).trans inter_subset_left
  obtain ⟨each,_,price⟩ := materialSquarePartition_chart p (fun i:↥E₀.labels=>chartOf i.val)
    (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val)) ownerSupport
  refine ⟨?_,materialSquareAmplitude_sum_sq p,?_,price⟩
  · intro i
    refine ⟨materialSquareAmplitude_contMDiff p i,
      fun x=>⟨materialSquareAmplitude_nonneg p i x,materialSquareAmplitude_le_one p i x⟩,
      (materialSquareAmplitude_tsupport p i).trans (same i).symm,?_⟩
    intro x
    exact congrArg (fun q : SmoothPartitionOfUnity ↥E₀.labels IM M (univ:Set M) => q i x) E₀.squares
  · intro i
    obtain ⟨reg,cc,image,square⟩ := each i
    refine ⟨reg,cc,?_,?_⟩
    · rw [image,←same i]
      rintro _ ⟨x,hx,rfl⟩
      have half := (E₀.subordinate i hx).2
      have full := Metric.mem_closedBall.mpr
        ((Metric.mem_ball.mp half).le.trans (half_le_self (E₀.buffer i.val).1.le))
      exact ((E₀.buffer i.val).2 full).1
    · rw [E₀.squares]
      exact square

abbrev ReachedGaussianPartition.equation (i : ↥E₀.labels) :=
  (R i.val).allocatedNormal (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1

abbrev ReachedGaussianPartition.cover (i : ↥E₀.labels) :=
  (R i.val).allocatedCover (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1

abbrev ReachedGaussianPartition.gaussian (order : ℕ) (i : ↥E₀.labels) :=
  (R i.val).gaussian (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order

abbrev ReachedGaussianPartition.energy (order : ℕ) (i : ↥E₀.labels) :=
  (R i.val).polarization (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order

abbrev ReachedGaussianPartition.table (order : ℕ) (i : ↥E₀.labels) :=
  (E₀.gaussian R order i).table (E₀.energy R order i)

/-- For each later order the exact physical Gaussian tables, with their
native mother positions, are used both for the finite mean and its placed
correction. One choice of all local fields realizes the target in every
observer and for every observer derivative. -/
theorem ReachedGaussianPartition.place_tables (order : ℕ) (intensity : ℝ) :
    let eqn := E₀.equation R
    let cov := E₀.cover R
    let tab := E₀.table R order
    let Δ := fun i => (eqn i).materialMeanDifference (cov i) (tab i) site.demand intensity 0
    let lead := fun i => (eqn i).primaryMeanLeadingOnChart (cov i) (tab i) site.demand intensity
    let K := fun i : ↥E₀.labels => Metric.closedBall (coreOf i.val) (E₀.width i.val)
    (∀ J:ℕ,∃ B≥0,∀ i,∀ k≤J,∀ z∈K i,‖iteratedFDeriv ℝ k (Δ i) z‖≤B) ∧
    ∃ fields : ↥E₀.labels→QuarticMeanField n M,(∀ i,tsupport (fields i).field⊆tsupport (E₀.part i)) ∧
      ∀ (j : S≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back := fun i : ↥E₀.labels => ((chartOf i.val):M→Model) ∘ (obs.symm:Model→M)
        let loss := fun z => integerFeedbackStressRead j (chartTensorField obs site.demand.val z) -
          integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) site.σ
            site.reference (finiteNormalMean Finset.univ fields).field) z)
        let paid := fun z => ∑ i,(E₀.part i (obs.symm z)) • ((lead i (back i z)).comp
          (meanObserverStressMap j (eqn i).stress (fderiv ℝ (back i) z)))
        EqOn loss paid obs.target ∧ ∀ k:ℕ,EqOn (iteratedFDerivWithin ℝ k loss obs.target)
          (iteratedFDerivWithin ℝ k paid obs.target) obs.target := by
  classical
  intro eqn cov tab Δ lead K
  have inside (i : ↥E₀.labels) : K i⊆(eqn i).domain := (E₀.buffer i.val).2.trans inter_subset_left
  have compact (i : ↥E₀.labels) : IsCompact (K i) := isCompact_closedBall _ _
  have smooth (i : ↥E₀.labels) : ContDiffOn ℝ ∞ (Δ i) (eqn i).domain :=
    (R i.val).table_smooth (materialChartPart (chartOf i.val) (E₀.part i))
      (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order intensity
  have buffers (i : ↥E₀.labels) : tsupport (E₀.part i)⊆(chartOf i.val).source ∩ (chartOf i.val) ⁻¹' K i := by
    intro p hp
    obtain ⟨src,half⟩ := E₀.subordinate i hp
    exact ⟨src,Metric.mem_closedBall.mpr ((Metric.mem_ball.mp half).le.trans
      (half_le_self (E₀.buffer i.val).1.le))⟩
  constructor
  · intro J
    obtain ⟨B,positive,buy⟩ := exists_compact_coefficient_jet_price K compact Δ
      (fun i z hz=>(smooth i).contDiffAt ((eqn i).openDomain.mem_nhds (inside i hz))) 0 J
    exact ⟨B,positive,fun i k hk z hz=>by simpa only [Nat.add_zero] using buy i k hk z hz⟩
  · have scale : site.σ≠0 := mul_ne_zero site.scale.property.ne' site.slope_ne
    obtain ⟨fields,support,_,read⟩ := finite_placed_material_table_zero site.reference site.σ site.smooth
      scale site.demand intensity (fun i:↥E₀.labels=>chartOf i.val)
      (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val)) eqn
      (fun i:↥E₀.labels=>(R i.val).packet.commonBody) cov tab smooth E₀.part K compact inside buffers
    exact ⟨fields,support,read⟩


/-- For each positive grade a single finite normal displacement cancels
the true diagonal of the table in every observing chart. Its weights are
the squares of the already chosen physical amplitudes. The estimates are
bought after the local site is known and hold for every smaller width. -/
theorem ReachedGaussianPartition.place_positive_tables (order : ℕ) (intensity : ℝ) :
    let N := E₀.equation R
    let A := E₀.cover R
    let tab := E₀.table R order
    let delta := fun k i => (N i).materialMeanDifference (A i) (tab i) site.demand intensity (k+1)
    let rows := fun k i => materialPositiveTableRow (N i) (A i) (tab i) site.demand intensity k
    (∀ K J:ℕ,∃ B≥0,∃ cost:Fin (K+1)→↥E₀.labels→ℝ,
      ∀ k i,0≤cost k i ∧ cost k i≤B ∧
        ∀ v:{w:ℝ//0<w},(v:ℝ)≤1→WeightedJetBound J v (N i).domain (delta k.val i) (cost k i)) ∧
    ∃ fields : ℕ→↥E₀.labels→QuarticMeanField n M,
      (∀ k i,tsupport (fields k i).field⊆tsupport (E₀.amplitude R i)) ∧
      ∀ (k:ℕ) (j:S≃ₗ[ℝ] SymmetricSquare Model) (obs:OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back := fun i : ↥E₀.labels => ((chartOf i.val):M→Model) ∘ (obs.symm:Model→M)
        let complete := fun y => integerFeedbackStressRead j (chartTensorField obs
          (linearStrain (I:=IM) site.σ site.reference (finiteNormalMean Finset.univ (fields k)).field) y) +
          ∑ i,(E₀.amplitude R i (obs.symm y))^2 • ((rows k i (back i y)).comp
            (meanObserverStressMap j (N i).stress (fderiv ℝ (back i) y)))
        EqOn complete 0 obs.target ∧ ∀ l:ℕ,EqOn (iteratedFDerivWithin ℝ l complete obs.target)
          (iteratedFDerivWithin ℝ l (0:Model→StrongDual ℝ S) obs.target) obs.target := by
  classical
  intro N A tab delta rows
  have buy (J k:ℕ) (i:↥E₀.labels) :
      ContDiffOn ℝ ∞ (delta k i) (N i).domain ∧ ∃ cost≥0,∀ v:{w:ℝ//0<w},(v:ℝ)≤1→
        WeightedJetBound J v (N i).domain (delta k i) cost :=
    (R i.val).positive_grade_price (materialChartPart (chartOf i.val) (E₀.part i))
      (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order intensity k J
  constructor
  · intro K J
    choose cost nonneg price using fun (k:Fin (K+1)) (i:↥E₀.labels) => (buy J k.val i).2
    let B := ∑ k,∑ i,cost k i
    have line (k:Fin (K+1)) : 0≤∑ i,cost k i := Finset.sum_nonneg (fun i _=>nonneg k i)
    refine ⟨B,Finset.sum_nonneg (fun k _ => line k),cost,?_⟩
    intro k i
    exact ⟨nonneg k i,(Finset.single_le_sum (fun u _=>nonneg k u) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun u _=>line u) (Finset.mem_univ k)),price k i⟩
  · let K (i:↥E₀.labels) := Metric.closedBall (coreOf i.val) (E₀.width i.val)
    have inside (i:↥E₀.labels) : K i⊆(N i).domain := (E₀.buffer i.val).2.trans inter_subset_left
    have cover (i:↥E₀.labels) : tsupport (E₀.part i)⊆(chartOf i.val).source ∩ (chartOf i.val) ⁻¹' K i := by
      intro x hx
      obtain ⟨src,half⟩ := E₀.subordinate i hx
      exact ⟨src,Metric.mem_closedBall.mpr ((Metric.mem_ball.mp half).le.trans
        (half_le_self (E₀.buffer i.val).1.le))⟩
    have scale : site.σ≠0 := mul_ne_zero site.scale.property.ne' site.slope_ne
    choose F support germ observed using fun (k:ℕ) (i:↥E₀.labels) =>
      placed_material_table_succ (N i) (A i) (tab i) site.demand intensity k (buy 0 k i).1
        (K i) (isCompact_closedBall _ _) (inside i) (E₀.part i) (E₀.part i).contMDiff
        (original_mixed_chart_maximal (site:=site) (owner i.val)) (cover i) site.smooth scale
    have amplitude := (E₀.amplitude_data R).1
    refine ⟨F,fun k i=>(support k i).trans (amplitude i).2.2.1.ge,?_⟩
    intro k j obs atlas back complete
    have identity : EqOn complete 0 obs.target := by
      intro y hy
      let linear := fun i : ↥E₀.labels => integerFeedbackStressRead j (chartTensorField obs
        (linearStrain (I:=IM) site.σ site.reference (F k i).field) y)
      let diagonal := fun i : ↥E₀.labels => (E₀.amplitude R i (obs.symm y))^2 •
        (rows k i (back i y)).comp (meanObserverStressMap j (N i).stress (fderiv ℝ (back i) y))
      have each (i:↥E₀.labels) : linear i+diagonal i=0 := by
        have read := (observed k i j obs atlas).1 hy
        change linear i+E₀.part i (obs.symm y) • _=0 at read
        rw [(amplitude i).2.2.2] at read
        exact read
      change integerFeedbackStressRead j (chartTensorField obs
        (linearStrain (I:=IM) site.σ site.reference (finiteNormalMean Finset.univ (F k)).field) y)+∑ i,diagonal i=0
      rw [finite_placed_tensor_read site.reference site.σ (F k) j obs y]
      change (∑ i,linear i)+(∑ i,diagonal i)=0
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_eq_zero (fun i _=>each i)
    exact ⟨identity,fun l=>identity.iteratedFDerivWithin (𝕜:=ℝ) l⟩

/-- The closed ball is an actual compact support certificate for the
divided equation. It contains the smaller ball supporting the squared
material amplitude, and it lies inside the original normal domain. -/
def ReachedGaussianPartition.collarEquation (i : ↥E₀.labels) :
    NormalMeanChart S h site.G (chartOf i.val) site.slope := by
  let D₀ := (R i.val).dividedEquation (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
  let K := Metric.closedBall (coreOf i.val) (E₀.width i.val)
  have source : tsupport (E₀.part i : M→ℝ)⊆(chartOf i.val).source :=
    (E₀.subordinate i).trans inter_subset_left
  have support : D₀.support⊆K := by
    change tsupport (materialChartPart (chartOf i.val) (E₀.part i))⊆K
    rw [materialChartPart_tsupport (chartOf i.val) (E₀.part i) source]
    rintro _ ⟨p,hp,rfl⟩
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (E₀.subordinate i hp).2).le.trans
      (half_le_self (E₀.buffer i.val).1.le))
  exact {D₀ with
    support:=K,compact:=isCompact_closedBall _ _,
    buffered:=(E₀.buffer i.val).2.trans inter_subset_left,
    vanishes:=fun z hz off=>D₀.vanishes z hz (fun h=>off (support h))}

/-- One mesh size serves all the original buffered atlas charts on this
reached site. Every occupied grid cell, including its whole closed
material support, is sent by the actual chart transition into a single
purchased normal room. -/
theorem ReachedGaussianPartition.occupied_material_cells :
    ∃ η>0,∀ (o:L→Model) (b:{w:ℝ//0<w}),2*materialGridRadius n b≤η→
      ∀ (i:L) (index:Fin n→ℤ),
        let e := site.chart i
        let B := physicalGridSourceBody site.atlas site.center site.scale o b i index
        B.Nonempty → ∃ j:↥E₀.labels,
          let own := chartOf j.val
          let D₀ := E₀.collarEquation R j
          let back := (own:M→Model) ∘ (e.symm:Model→M)
          B⊆e.target ∩ (e.symm:Model→M) ⁻¹' own.source ∧
          MapsTo back B (Metric.ball (coreOf j.val) (E₀.width j.val/2)) ∧
          MapsTo back B D₀.support ∧ MapsTo back B D₀.domain := by
  classical
  let W (j:↥E₀.labels) := (chartOf j.val).source ∩
    (chartOf j.val) ⁻¹' Metric.ball (coreOf j.val) (E₀.width j.val/2)
  have openW (j:↥E₀.labels) : IsOpen (W j) :=
    (chartOf j.val).continuousOn.isOpen_inter_preimage (chartOf j.val).open_source Metric.isOpen_ball
  let U (i:L) (j:↥E₀.labels) := (site.chart i).target ∩ ((site.chart i).symm:Model→M) ⁻¹' W j
  have openU (i:L) (j:↥E₀.labels) : IsOpen (U i j) :=
    (site.chart i).isOpen_inter_preimage_symm (openW j)
  let K (i:L) := (site.chart i) '' tsupport (site.atlas.part i)
  have compact (i:L) : IsCompact (K i) :=
    (isClosed_tsupport (site.atlas.part i)).isCompact.image_of_continuousOn
      ((site.chart i).continuousOn.mono (site.atlas.subordinate i))
  have cover (i:L) : K i⊆⋃ j:↥E₀.labels,U i j := by
    rintro _ ⟨p,hp,rfl⟩
    let e := site.chart i
    have src : p∈e.source := site.atlas.subordinate i hp
    obtain ⟨j,member,active⟩ := E₀.covers p
    apply mem_iUnion.mpr
    refine ⟨⟨j,member⟩,e.map_source src,?_⟩
    change e.symm (e p)∈W ⟨j,member⟩
    rw [e.left_inv src]
    exact active
  choose δ pos room using fun i:L=>lebesgue_number_lemma_of_metric (compact i) (openU i) (cover i)
  have «near» : ∀ᶠ η in 𝓝[>] (0:ℝ),∀ i:L,η<δ i :=
    eventually_all.mpr (fun i=>(eventually_lt_nhds (pos i)).filter_mono nhdsWithin_le_nhds)
  have positive : ∀ᶠ η in 𝓝[>] (0:ℝ),0<η := self_mem_nhdsWithin
  obtain ⟨η,etaPos,small⟩ := (positive.and «near»).exists
  refine ⟨η,etaPos,?_⟩
  intro o b price i index e B occupied
  obtain ⟨anchor,hit⟩ := occupied
  have body : B⊆K i := Set.image_mono (physicalGridMask_tsupport site.atlas site.center site.scale o b i index)
  obtain ⟨j,chosen⟩ := room i anchor (body hit)
  let center := nativeGridCenter (o i) b index
  have ball : B⊆Metric.ball center (materialGridRadius n b) := physicalGridSourceBody_ball site o b i index
  have backCenter : _root_.Dist.dist center anchor<materialGridRadius n b := by
    rw [dist_comm]
    exact Metric.mem_ball.mp (ball hit)
  have all (z:Model) (hz:z∈B) : z∈U i j := by
    apply chosen
    apply Metric.mem_ball.mpr
    calc
      _root_.Dist.dist z anchor ≤ _root_.Dist.dist z center+_root_.Dist.dist center anchor := dist_triangle _ _ _
      _ < materialGridRadius n b+materialGridRadius n b := add_lt_add (Metric.mem_ball.mp (ball hz)) backCenter
      _ = 2*materialGridRadius n b := (two_mul _).symm
      _ ≤ η := price
      _ < δ i := small i
  refine ⟨j,fun z hz=>⟨(all z hz).1,(all z hz).2.1⟩,fun z hz=>(all z hz).2.2,?_,?_⟩
  · intro z hz
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (all z hz).2.2).le.trans
      (half_le_self (E₀.buffer j.val).1.le))
  · intro z hz
    have closed := Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (all z hz).2.2).le.trans
      (half_le_self (E₀.buffer j.val).1.le))
    exact ((E₀.buffer j.val).2 closed).1


/-- One shared tensor is fitted in every physical room. Higher stages have no
positive broad offset. The placed field and the actual zero-width Gaussian
operator pay the target in every overlap using the one squared partition. -/
def ReachedGaussianPartition.PlacedMaterialGerms (order grade : ℕ) (C : ℝ)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (P : ↥E₀.labels → QuarticMeanField n M) : Prop :=
  ∀ (i : ↥E₀.labels) (z : Model), z ∈ (E₀.equation R i).domain →
    let e := chartOf i.val
    let N := E₀.equation R i
    let broad := if grade = 0 then C else 0
    let delta := N.materialMeanDifference (E₀.cover R i) (E₀.table R order i) T broad 0
    (P i).field ∘ (e.symm : Model → M) =ᶠ[𝓝 z] fun v : Model =>
      N.frame v ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
        ((-1/2 : ℝ) • metricRowCoefficient (N.metric v) (N.row v)
          (-((E₀.part i (e.symm v)) • delta v))))

theorem ReachedGaussianPartition.place_common_tensor_with_germs (order grade : ℕ) (C₀ : ℝ)
    (T₀ : SymmetricTensorSection (I:=IM) (M:=M))
    (regular : ∀ i:↥E₀.labels,ContDiffOn ℝ ∞ (chartTensorField (chartOf i.val) T₀.val)
      (E₀.equation R i).domain) :
    let N := E₀.equation R
    let A := E₀.cover R
    let table := E₀.table R order
    let selected := fun i:↥E₀.labels => fitMeanField (A i) grade C₀
      (fun z:(N i).domain => (N i).readGlobalMeanTensor T₀ z.val)
    let leading := fun (i:↥E₀.labels) (z:Model) =>
      if hz:z∈(N i).domain then (table i).operator 0 (selected i) ⟨z,hz⟩ else 0
    ∃ P:↥E₀.labels→QuarticMeanField n M,(∀ i,tsupport (P i).field⊆tsupport (E₀.amplitude R i)) ∧
      E₀.PlacedMaterialGerms R order grade C₀ T₀ P ∧
      ∀ (j:S≃ₗ[ℝ] SymmetricSquare Model) (obs:OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back := fun i:↥E₀.labels => (chartOf i.val:M→Model) ∘ (obs.symm:Model→M)
        let left := fun y => integerFeedbackStressRead j (chartTensorField obs T₀.val y) -
          integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) site.σ
            site.reference (finiteNormalMean Finset.univ P).field) y)
        let right := fun y => ∑ i,(E₀.amplitude R i (obs.symm y))^2 •
          ((leading i (back i y)).comp (meanObserverStressMap j (N i).stress (fderiv ℝ (back i) y)))
        EqOn left right obs.target ∧ ∀ k:ℕ,EqOn (iteratedFDerivWithin ℝ k left obs.target)
          (iteratedFDerivWithin ℝ k right obs.target) obs.target := by
  classical
  intro N A table selected leading
  let broad := if grade=0 then C₀ else 0
  have equalSelection (i:↥E₀.labels) : selected i =
      fitMeanField (A i) 0 broad (fun z:(N i).domain=>(N i).readGlobalMeanTensor T₀ z.val) := by
    funext z v j
    change (A i z).selected grade C₀ _ v j = (A i z).selected 0 broad _ v j
    by_cases eq:grade=0 <;> simp [PhysicalMeanCover.selected,broad,eq]
  have stage (i:↥E₀.labels) :
      (N i).primaryMeanLeadingOnChart (A i) (table i) T₀ broad = leading i := by
    funext y
    by_cases hy:y∈(N i).domain
    · rw [NormalMeanChart.primaryMeanLeadingOnChart,dif_pos hy]
      dsimp only [leading]
      rw [dif_pos hy,(constructedMeanGrade_initial (A i)
        (fun z:(N i).domain=>(N i).readGlobalMeanTensor T₀ z.val) broad (table i).operator).2,
        equalSelection i]
    · simp only [NormalMeanChart.primaryMeanLeadingOnChart,leading,dif_neg hy]
  have smooth (i:↥E₀.labels) :
      ContDiffOn ℝ ∞ ((N i).materialMeanDifference (A i) (table i) T₀ broad 0) (N i).domain := by
    let p := materialChartPart (chartOf i.val) (E₀.part i)
    let R₁ := R i.val
    have named := R₁.packet.spatial_table_selected_field (site:=site) (i:=owner i.val)
      R₁.haar R₁.compact R₁.active Metric.isOpen_ball R₁.subset p (E₀.charts i).1
      (E₀.charts i).2.1 (E₀.charts i).2.2.1 R₁.signed (table i) T₀ broad
    exact (R₁.packet.selected_table_zero_price (N i) (A i) (table i) T₀ broad
      R₁.subset R₁.signed (regular i) named).2.1
  let K := fun i:↥E₀.labels => Metric.closedBall (coreOf i.val) (E₀.width i.val)
  have inside (i:↥E₀.labels) : K i⊆(N i).domain := (E₀.buffer i.val).2.trans inter_subset_left
  have buffers (i:↥E₀.labels) : tsupport (E₀.part i)⊆(chartOf i.val).source ∩ (chartOf i.val) ⁻¹' K i := by
    intro x hx
    obtain ⟨src,dist⟩ := E₀.subordinate i hx
    exact ⟨src,Metric.mem_closedBall.mpr ((Metric.mem_ball.mp dist).le.trans
      (half_le_self (E₀.buffer i.val).1.le))⟩
  have scale : site.σ≠0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  obtain ⟨P,support,germs,read⟩ := finite_placed_material_table_zero site.reference site.σ site.smooth scale
    T₀ broad (fun i:↥E₀.labels => chartOf i.val)
    (fun i=>original_mixed_chart_maximal (site:=site) (owner i.val)) N
    (fun i:↥E₀.labels=>(R i.val).packet.commonBody) A table smooth E₀.part K
    (fun i=>isCompact_closedBall _ _) inside buffers
  have amp := (E₀.amplitude_data R).1
  refine ⟨P,fun i=>by simpa only [(amp i).2.2.1] using support i,?_,?_⟩
  · intro i z hz
    exact germs i z hz
  · intro j obs atlas back left right
    have actual := (read j obs atlas).1
    have equal : EqOn left right obs.target := by
      intro y hy
      apply (actual hy).trans
      apply Finset.sum_congr rfl
      intro i _
      rw [(amp i).2.2.2,stage i]
    exact ⟨equal,fun k=>equal.iteratedFDerivWithin (𝕜:=ℝ) k⟩

theorem ReachedGaussianPartition.place_common_tensor (order grade : ℕ) (C₀ : ℝ)
    (T₀ : SymmetricTensorSection (I:=IM) (M:=M))
    (regular : ∀ i:↥E₀.labels,ContDiffOn ℝ ∞ (chartTensorField (chartOf i.val) T₀.val)
      (E₀.equation R i).domain) :
    let N := E₀.equation R
    let A := E₀.cover R
    let table := E₀.table R order
    let selected := fun i:↥E₀.labels => fitMeanField (A i) grade C₀
      (fun z:(N i).domain => (N i).readGlobalMeanTensor T₀ z.val)
    let leading := fun (i:↥E₀.labels) (z:Model) =>
      if hz:z∈(N i).domain then (table i).operator 0 (selected i) ⟨z,hz⟩ else 0
    ∃ P:↥E₀.labels→QuarticMeanField n M,(∀ i,tsupport (P i).field⊆tsupport (E₀.amplitude R i)) ∧
      ∀ (j:S≃ₗ[ℝ] SymmetricSquare Model) (obs:OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back := fun i:↥E₀.labels => (chartOf i.val:M→Model) ∘ (obs.symm:Model→M)
        let left := fun y => integerFeedbackStressRead j (chartTensorField obs T₀.val y) -
          integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) site.σ
            site.reference (finiteNormalMean Finset.univ P).field) y)
        let right := fun y => ∑ i,(E₀.amplitude R i (obs.symm y))^2 •
          ((leading i (back i y)).comp (meanObserverStressMap j (N i).stress (fderiv ℝ (back i) y)))
        EqOn left right obs.target ∧ ∀ k:ℕ,EqOn (iteratedFDerivWithin ℝ k left obs.target)
          (iteratedFDerivWithin ℝ k right obs.target) obs.target := by
  classical
  intro N A table selected leading
  obtain ⟨P,support,_,paid⟩ :=
    E₀.place_common_tensor_with_germs R order grade C₀ T₀ regular
  exact ⟨P,support,paid⟩


/-- A shared material target, together with actual smooth coordinate
representatives of its readings on the already selected rooms. -/
structure ReachedGaussianTarget where
  tensorField : SymmetricTensorSection (I:=IM) (M:=M)
  chartRead : ↥E₀.labels → Model → StrongDual ℝ S
  smooth : ∀ i,ContDiff ℝ ∞ (chartRead i)
  same : ∀ i,EqOn (chartRead i) ((E₀.equation R i).readGlobalMeanTensor tensorField) (activeOf i.val)

/-- Start with the given prescribed tensor of the physical site. -/
def ReachedGaussianPartition.initialTarget : ReachedGaussianTarget R E₀ where
  tensorField := site.demand
  chartRead i := (R i.val).targetExtension
  smooth i := (R i.val).targetExtension_smooth
  same i := (R i.val).targetExtension_read (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1

end GlobalReachedGaussianTables
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
