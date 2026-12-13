import CriticalEmbedding.Coefficients.Shape.DividedEquations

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
variable (E₀ : ReachedGaussianPartition R)

/-- Read the same newly formed global tensor back into every old chart
through its own buffer. Each buffer equals one on that entire room. -/
def ReachedGaussianPartition.readTarget (T:SymmetricTensorSection (I:=IM) (M:=M))
    (reg:∀ (e:OpenPartialHomeomorph M Model),e∈IsManifold.maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField e T.val) e.target) : ReachedGaussianTarget R E₀ where
  tensorField := T
  chartRead i z := (R i.val).ground.gate z • (E₀.equation R i).readGlobalMeanTensor T z
  smooth i := by
    let R₁ := R i.val
    let N := E₀.equation R i
    have valid : R₁.packet.window⊆(chartOf i.val).target := R₁.packet.inDomain.trans R₁.normal.inside
    have read : ContDiffOn ℝ ∞ (N.readGlobalMeanTensor T) R₁.packet.window := by
      rw [N.readGlobalMeanTensor_eq_fixedStressRead]
      exact (integerFeedbackStressRead N.stress).contDiff.comp_contDiffOn
        ((reg _ (original_mixed_chart_maximal (site:=site) (owner i.val))).mono valid)
    exact ground_cut_extension R₁.packet.window R₁.packet.openWindow _ read
      R₁.ground.gate R₁.ground.smoothGate R₁.ground.gateSupport
  same i z hz := by
    rw [((R i.val).ground.plateau z (subset_closure hz)).eq_of_nhds,one_smul]

variable (H₁:ReachedGaussianTarget R E₀)

theorem ReachedGaussianTarget.chart_regular (i:↥E₀.labels) :
    ContDiffOn ℝ ∞ (chartTensorField (chartOf i.val) H₁.tensorField.val) (E₀.equation R i).domain := by
  let N := E₀.equation R i
  have smooth := ((covectorChartForm N.stress).contDiff.comp (H₁.smooth i)).contDiffOn
  apply smooth.congr
  intro z hz
  ext u v
  change quarticPacketComponent (chartOf i.val) u v H₁.tensorField.val z=
    covectorChartForm N.stress (H₁.chartRead i z) u v
  rw [covectorChartForm_apply,H₁.same i hz,N.readGlobalMeanTensor_slot]

def ReachedGaussianTarget.intensities (k:ℕ) (C:ℝ) (i:↥E₀.labels) :
    MeanIntensityField (E₀.cover R i) :=
  fitMeanField (E₀.cover R i) k C (fun z=>(E₀.equation R i).readGlobalMeanTensor H₁.tensorField z.val)

def ReachedGaussianTarget.coefficient (order k:ℕ) (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    (E₀.gaussian R order i).Coefficients a (H₁.intensities R E₀ k C i) := by
  let R₁ := R i.val
  let part := materialChartPart (chartOf i.val) (E₀.part i)
  let geo := R₁.selectedGeometry part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a
  let unit := (R₁.gaussian_unit_with_prices part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose
  apply unit.of_unit (H₁.intensities R E₀ k C i) (geo.extendedSelected k C (H₁.chartRead i))
    (geo.extendedSelected_smooth k C (H₁.chartRead i) (H₁.smooth i))
  intro z
  rw [geo.extendedSelected_same k C (H₁.chartRead i) z,H₁.same i z.property]
  rfl

theorem ReachedGaussianTarget.thick (order k:ℕ) (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    closure (E₀.equation R i).domain⊆interior (H₁.coefficient R E₀ order k C i a).compactCenters :=
  ((R i.val).gaussian_unit_with_prices (materialChartPart (chartOf i.val) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose_spec.1

def ReachedGaussianTarget.nativeExtension (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels) :
    Model→StrongDual ℝ S :=
  (buffered_spatial_operator (E₀.gaussian R order i) (E₀.energy R order i)
    (H₁.intensities R E₀ k C i) grade (R i.val).ground.compactCenter
    (H₁.coefficient R E₀ order k C i) (H₁.thick R E₀ order k C i)).choose

theorem ReachedGaussianTarget.nativeExtension_read (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels) :
    ContDiff ℝ ∞ (H₁.nativeExtension R E₀ order k grade C i) ∧
      ∀ z:(E₀.equation R i).domain,H₁.nativeExtension R E₀ order k grade C i z.val =
        (E₀.table R order i).operator grade (H₁.intensities R E₀ k C i) z :=
  (buffered_spatial_operator (E₀.gaussian R order i) (E₀.energy R order i)
    (H₁.intensities R E₀ k C i) grade (R i.val).ground.compactCenter
    (H₁.coefficient R E₀ order k C i) (H₁.thick R E₀ order k C i)).choose_spec

def ReachedGaussianTarget.localPrimary (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels) (z:Model) :
    ChartForm Model :=
  let α := materialChartPart (chartOf i.val) (E₀.amplitude R i)
  α z ^ 2 • covectorChartForm (E₀.equation R i).stress (H₁.nativeExtension R E₀ order k grade C i z) +
    materialSlotForm (materialAmplitudeCorrectionSlots (E₀.gaussian R order i)
      (H₁.coefficient R E₀ order k C i) α grade z)

theorem ReachedGaussianTarget.localPrimary_symmetric (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels)
    (z u v:Model) :
    H₁.localPrimary R E₀ order k grade C i z u v=H₁.localPrimary R E₀ order k grade C i z v u := by
  dsimp only [ReachedGaussianTarget.localPrimary]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,covectorChartForm_apply]
  rw [symmetricSquareProduct_comm Model u v,materialSlotForm_symmetric _
    (materialAmplitudeCorrectionSlots_symmetric _ _ _ grade z) u v]

private theorem amplitudeCorrection_zero {Θ L' I : Type*} [Fintype L'] [Fintype I]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {Kθ:Set Θ} {site':MixedPhysicalSite (ℕ⊕ℕ) L' n M} {index:L'} {σ':ℝ}
    {F':M→CriticalEmbedding.E (criticalDim n)} {N':NormalMeanChart S h F' (site'.chart index) σ'}
    {A':(z:N'.domain)→PhysicalMeanCover N' z.val z.property Kθ}
    (G:SpatialGaussianFamily (site:=site') (i:=index) A' I) {t:MeanIntensityField A'}
    (c:∀a,G.Coefficients a t) (α:Model→ℝ) (grade:ℕ) (z:Model) (vanish:α=ᶠ[𝓝 z] 0) :
    materialSlotForm (materialAmplitudeCorrectionSlots G c α grade z)=0 := by
  have der : fderiv ℝ α z=0 := by rw [vanish.fderiv_eq (𝕜:=ℝ)]; simp
  have zero (i j:Fin n) : materialAmplitudeCorrectionSlots G c α grade z (i,j)=0 := by
    simp [materialAmplitudeCorrectionSlots,der,vanish.eq_of_nhds]
  simp [materialSlotForm,zero]

theorem ReachedGaussianTarget.localPrimary_regular (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels) :
    ContDiff ℝ ∞ (H₁.localPrimary R E₀ order k grade C i) := by
  let α := materialChartPart (chartOf i.val) (E₀.amplitude R i)
  let G := E₀.gaussian R order i
  let c := H₁.coefficient R E₀ order k C i
  have a := (E₀.amplitude_data R).2.2.1 i
  have reg := (H₁.nativeExtension_read R E₀ order k grade C i).1
  have core := (((a.1.pow 2).smul ((covectorChartForm (E₀.equation R i).stress).contDiff.comp reg)).contDiffOn).add
    (materialAmplitudeCorrection_regular G c α a.1 grade (H₁.thick R E₀ order k C i))
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x∈tsupport α
  · exact core.contDiffAt ((E₀.equation R i).openDomain.mem_nhds (a.2.2.1 hx))
  · have openOff := (isClosed_tsupport α).isOpen_compl.mem_nhds hx
    have dead : H₁.localPrimary R E₀ order k grade C i =ᶠ[𝓝 x] 0 := by
      filter_upwards [openOff] with y hy
      have gone : α=ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
      change α y^2 • _ + materialSlotForm (materialAmplitudeCorrectionSlots G c α grade y)=0
      rw [amplitudeCorrection_zero G c α grade y gone,gone.eq_of_nhds]
      simp
    exact contDiffAt_const.congr_of_eventuallyEq dead

theorem ReachedGaussianTarget.localPrimary_off (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels)
    (z:Model) (hz:z∈(chartOf i.val).target) (off:(chartOf i.val).symm z∉tsupport (E₀.amplitude R i)) :
    H₁.localPrimary R E₀ order k grade C i z=0 := by
  let e := chartOf i.val
  let α := materialChartPart e (E₀.amplitude R i)
  have src : tsupport (E₀.amplitude R i)⊆e.source := by
    rw [((E₀.amplitude_data R).1 i).2.2.1]
    exact (E₀.subordinate i).trans inter_subset_left
  have non : z∉tsupport α := by
    rw [show tsupport α=e '' tsupport (E₀.amplitude R i) from materialChartPart_tsupport e _ src]
    rintro ⟨x,hx,eq⟩
    have same : e.symm z=x := eq ▸ e.left_inv (src hx)
    exact off (same.symm ▸ hx)
  have gone : α=ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp non
  dsimp only [ReachedGaussianTarget.localPrimary]
  rw [amplitudeCorrection_zero _ _ α grade z gone]
  change α z^2 • _ + 0=0
  rw [gone.eq_of_nhds]
  simp


def materialTensorSum {I : Type*} [Fintype I] (c:ℝ)
    (fields:I→SymmetricTensorSection (I:=IM) (M:=M)) : SymmetricTensorSection (I:=IM) (M:=M) := by
  classical
  refine ⟨fun x => c • ∑ i,(fields i).val x,?_⟩
  intro x
  constructor
  intro u v
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  exact congrArg (c*·) (Finset.sum_congr rfl (fun i _=>(fields i).property x |>.eq u v))

theorem materialTensorSum_chart {I : Type*} [Fintype I] (c:ℝ)
    (fields:I→SymmetricTensorSection (I:=IM) (M:=M)) (ob:OpenPartialHomeomorph M Model) (y:Model) :
    chartTensorField ob (materialTensorSum c fields).val y = c • ∑ i,chartTensorField ob (fields i).val y := by
  classical
  ext u v
  change (c • ∑ i,(fields i).val (ob.symm y)) (inverseChartTangent ob y u) (inverseChartTangent ob y v) = _
  simp only [LinearMap.smul_apply, LinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,smul_eq_mul]
  all_goals rfl

private theorem materialTensorSum_regular {I : Type*} [Fintype I] (c:ℝ)
    (fields:I→SymmetricTensorSection (I:=IM) (M:=M)) (ob:OpenPartialHomeomorph M Model)
    (smooth:∀ i,ContDiffOn ℝ ∞ (chartTensorField ob (fields i).val) ob.target) :
    ContDiffOn ℝ ∞ (chartTensorField ob (materialTensorSum c fields).val) ob.target := by
  exact ((ContDiffOn.sum (s:=Finset.univ) (fun i _=>smooth i)).const_smul c).congr
    (fun y _=>materialTensorSum_chart c fields ob y)

/-- The complete coefficient, from a prior intensity, is placed with both
of its actual cotangent slots in the owner's chart. -/
def ReachedGaussianTarget.contribution (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels) :
    SymmetricTensorSection (I:=IM) (M:=M) :=
  materialPatchTensor (chartOf i.val) (H₁.localPrimary R E₀ order k grade C i)
    (H₁.localPrimary_symmetric R E₀ order k grade C i)

theorem ReachedGaussianTarget.contribution_regular (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels)
    (obs:OpenPartialHomeomorph M Model) (atlas:obs∈IsManifold.maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (chartTensorField obs (H₁.contribution R E₀ order k grade C i).val) obs.target := by
  apply materialPatchTensor_regular (chartOf i.val) (original_mixed_chart_maximal (site:=site) _) _ _
    (H₁.localPrimary_regular R E₀ order k grade C i).contDiffOn (tsupport (E₀.amplitude R i))
    (isClosed_tsupport _) _ (H₁.localPrimary_off R E₀ order k grade C i) obs atlas
  rw [((E₀.amplitude_data R).1 i).2.2.1]
  exact (E₀.subordinate i).trans inter_subset_left

/-- Both native matrix slots see the original Gaussian table coefficient
and the amplitude moment with its third- and fourth-order shifts. -/
theorem ReachedGaussianTarget.contribution_slot (order k grade:ℕ) (C:ℝ) (i:↥E₀.labels)
    (z:(E₀.equation R i).domain) (a b:Fin n) :
    let e := chartOf i.val
    let u := nativeSlotBasis n a
    let v := nativeSlotBasis n b
    let α := materialChartPart e (E₀.amplitude R i)
    let h₀ := (E₀.table R order i).operator grade (H₁.intensities R E₀ k C i) z
    chartTensorField e (H₁.contribution R E₀ order k grade C i).val z.val u v =
      α z.val^2 * h₀ ((E₀.equation R i).stress.symm (symmetricSquareProduct Model u v)) +
      materialAmplitudeCorrectionSlots (E₀.gaussian R order i)
        (H₁.coefficient R E₀ order k C i) α grade z.val (a,b) := by
  intro e u v α h₀
  have target : z.val∈e.target := (E₀.equation R i).inside z.property
  have e_reg : e∈IsManifold.maximalAtlas IM ∞ M := original_mixed_chart_maximal (site:=site) _
  have chart := materialPatchTensor_observed e e e_reg e_reg
    (H₁.localPrimary R E₀ order k grade C i) (H₁.localPrimary_symmetric R E₀ order k grade C i)
    target (e.map_target target)
  have germ : (e:M→Model) ∘ (e.symm:Model→M) =ᶠ[𝓝 z.val] id :=
    eventuallyEq_of_mem (e.open_target.mem_nhds target) (fun y hy=>e.right_inv hy)
  change chartTensorField e (materialPatchTensor e _ _).val z.val u v=_
  rw [chart,germ.fderiv_eq (𝕜:=ℝ),fderiv_id,e.right_inv target]
  change (α z.val)^2 * covectorChartForm (E₀.equation R i).stress
    (H₁.nativeExtension R E₀ order k grade C i z.val) u v + materialSlotForm _ u v=_
  rw [covectorChartForm_apply,(H₁.nativeExtension_read R E₀ order k grade C i).2 z,materialSlotForm_read]

def ReachedGaussianTarget.totalCoefficient (order k grade:ℕ) (C:ℝ) :
    SymmetricTensorSection (I:=IM) (M:=M) :=
  materialTensorSum 1 (H₁.contribution R E₀ order k grade C)

theorem ReachedGaussianTarget.total_regular (order k grade:ℕ) (C:ℝ)
    (ob:OpenPartialHomeomorph M Model) (atlas:ob∈IsManifold.maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (chartTensorField ob (H₁.totalCoefficient R E₀ order k grade C).val) ob.target :=
  materialTensorSum_regular 1 _ ob (fun i=>H₁.contribution_regular R E₀ order k grade C i ob atlas)

private def materialResidualStep (order:ℕ) (C:ℝ) (k:ℕ)
    (previous:(m:ℕ)→m<k→ReachedGaussianTarget R E₀) : ReachedGaussianTarget R E₀ :=
  if hk:k=0 then E₀.initialTarget R else
    let lower := fun j:Fin k=>k-(j.val+1)
    let prev := fun j:Fin k=>previous (lower j) (by dsimp only [lower]; have := j.isLt; omega)
    let terms := fun j:Fin k=>(prev j).totalCoefficient R E₀ order (lower j) (j.val+1) C
    E₀.readTarget R (materialTensorSum (-1) terms) (fun e atlas=>
      materialTensorSum_regular (-1) terms e (fun j=>(prev j).total_regular R E₀ order (lower j) (j.val+1) C e atlas))

/-- The single global triangular recursion. Every earlier stage contributes
a full intrinsic tensor first. All current rooms read the negative of this
one sum, including its mixed and square-amplitude derivatives. -/
def ReachedGaussianPartition.sharedTargets (order:ℕ) (C:ℝ) (k:ℕ) : ReachedGaussianTarget R E₀ :=
  Nat.strongRecOn k (materialResidualStep R E₀ order C)

theorem ReachedGaussianPartition.sharedTargets_zero (order:ℕ) (C:ℝ) :
    (E₀.sharedTargets R order C 0).tensorField = site.demand := by
  rw [ReachedGaussianPartition.sharedTargets,Nat.strongRecOn_eq]
  simp only [materialResidualStep,dif_pos rfl,ReachedGaussianPartition.initialTarget]

theorem ReachedGaussianPartition.sharedTargets_succ (order k:ℕ) (C:ℝ) :
    let stages := E₀.sharedTargets R order C
    (stages (k+1)).tensorField = materialTensorSum (-1) (fun j:Fin (k+1) =>
      let lower := (k+1)-(j.val+1)
      (stages lower).totalCoefficient R E₀ order lower (j.val+1) C) := by
  intro stages
  change (Nat.strongRecOn (k+1) (materialResidualStep R E₀ order C)).tensorField=_
  rw [Nat.strongRecOn_eq]
  simp only [materialResidualStep,Nat.succ_ne_zero,dif_neg,ReachedGaussianPartition.readTarget] <;> rfl

/-- At every global stage one actual, compactly supported normal field
per old room pays the new tensor, and the power-series density on that
room is exactly the one sent to its later spatial moments. -/
theorem ReachedGaussianPartition.sharedTargets_placed_with_germs (order k:ℕ) (C:ℝ) :
    let stage := E₀.sharedTargets R order C k
    let lead := fun (i:↥E₀.labels) (z:Model) => if hz:z∈(E₀.equation R i).domain then
      (E₀.table R order i).operator 0 (stage.intensities R E₀ k C i) ⟨z,hz⟩ else 0
    ∃ fields:↥E₀.labels→QuarticMeanField n M,
      (∀ i,tsupport (fields i).field⊆tsupport (E₀.amplitude R i)) ∧
      E₀.PlacedMaterialGerms R order k C stage.tensorField fields ∧
      ∀ (j:S≃ₗ[ℝ] SymmetricSquare Model) (obs:OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back:=fun i:↥E₀.labels=>(chartOf i.val:M→Model) ∘ (obs.symm:Model→M)
        let lhs:=fun y=>integerFeedbackStressRead j (chartTensorField obs stage.tensorField.val y) -
          integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) site.σ
            site.reference (finiteNormalMean Finset.univ fields).field) y)
        let rhs:=fun y=>∑ i,(E₀.amplitude R i (obs.symm y))^2 •
          ((lead i (back i y)).comp (meanObserverStressMap j (E₀.equation R i).stress (fderiv ℝ (back i) y)))
        EqOn lhs rhs obs.target ∧ ∀ m:ℕ,EqOn (iteratedFDerivWithin ℝ m lhs obs.target)
          (iteratedFDerivWithin ℝ m rhs obs.target) obs.target := by
  intro stage lead
  exact E₀.place_common_tensor_with_germs R order k C stage.tensorField (stage.chart_regular R E₀)

theorem ReachedGaussianPartition.sharedTargets_placed (order k:ℕ) (C:ℝ) :
    let stage := E₀.sharedTargets R order C k
    let lead := fun (i:↥E₀.labels) (z:Model) => if hz:z∈(E₀.equation R i).domain then
      (E₀.table R order i).operator 0 (stage.intensities R E₀ k C i) ⟨z,hz⟩ else 0
    ∃ fields:↥E₀.labels→QuarticMeanField n M,
      (∀ i,tsupport (fields i).field⊆tsupport (E₀.amplitude R i)) ∧
      ∀ (j:S≃ₗ[ℝ] SymmetricSquare Model) (obs:OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back:=fun i:↥E₀.labels=>(chartOf i.val:M→Model) ∘ (obs.symm:Model→M)
        let lhs:=fun y=>integerFeedbackStressRead j (chartTensorField obs stage.tensorField.val y) -
          integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) site.σ
            site.reference (finiteNormalMean Finset.univ fields).field) y)
        let rhs:=fun y=>∑ i,(E₀.amplitude R i (obs.symm y))^2 •
          ((lead i (back i y)).comp (meanObserverStressMap j (E₀.equation R i).stress (fderiv ℝ (back i) y)))
        EqOn lhs rhs obs.target ∧ ∀ m:ℕ,EqOn (iteratedFDerivWithin ℝ m lhs obs.target)
          (iteratedFDerivWithin ℝ m rhs obs.target) obs.target := by
  intro stage lead
  obtain ⟨F,support,_,paid⟩ := E₀.sharedTargets_placed_with_germs R order k C
  exact ⟨F,support,paid⟩


private theorem compact_positive_density (K:Set Model) (compactK:IsCompact K)
    (v:ℕ→Model→ℝ) (reg:∀ k,ContDiff ℝ ∞ (v k))
    (lead:∀x∈K,0<v 0 x) (upper:ℝ) (positive:0<upper) (N:ℕ) :
    ∃ cap>0,cap≤1 ∧ cap≤upper ∧ ∀ d∈Icc (0:ℝ) cap,∀ x∈K,0<∑ k:Fin (N+1),d^k.val*v k.val x := by
  classical
  by_cases present : K.Nonempty
  · obtain ⟨x,hx,lo⟩ := compactK.exists_isMinOn present (reg 0).continuous.continuousOn
    let floor := v 0 x
    have hp : 0<floor := lead x hx
    let tail := fun p:Model=>∑ k:Fin N,|v (k.val+1) p|
    have smoothTail : Continuous tail := continuous_finset_sum _ fun k _=>(reg (k.val+1)).continuous.abs
    obtain ⟨U,hU⟩ := compactK.bddAbove_image smoothTail.continuousOn
    let gain := 1+max U 0
    have gainPos : 0<gain := by dsimp [gain]; positivity
    let cap := min (min 1 upper) (floor/(2*gain))
    have first : 0<min 1 upper := lt_min zero_lt_one positive
    have positiveCap : 0<cap := lt_min first (div_pos hp (by positivity))
    have one : cap≤1 := (min_le_left _ _).trans (min_le_left _ _)
    refine ⟨cap,positiveCap,one,(min_le_left _ _).trans (min_le_right _ _),?_⟩
    intro d hd y hy
    have oneD := hd.2.trans one
    have paid : d*(2*gain)≤floor :=
      (le_div_iff₀ (by positivity : 0<2*gain)).mp (hd.2.trans (min_le_right _ _))
    have each (k:Fin N) :
        -(d * |v (k.val+1) y|)≤d^(k.val+1)*v (k.val+1) y := by
      have power : d^k.val ≤ 1 := pow_le_one₀ hd.1 oneD
      have bounded : |d^k.val * v (k.val+1) y| ≤ |v (k.val+1) y| := by
        rw [abs_mul,abs_of_nonneg (pow_nonneg hd.1 _)]
        exact (mul_le_mul_of_nonneg_right power (abs_nonneg _)).trans_eq (one_mul _)
      have low := (abs_le.mp bounded).1
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left low hd.1]
    have sumLow : -(d*tail y) ≤ ∑ k:Fin N,d^(k.val+1)*v (k.val+1) y := by
      calc
        -(d*tail y)=∑ k:Fin N,-(d*|v (k.val+1) y|) := by
          dsimp only [tail]
          rw [Finset.mul_sum,Finset.sum_neg_distrib]
        _ ≤ _ := Finset.sum_le_sum (fun k _=>each k)
    have tailBound : tail y≤gain := (hU ⟨y,hy,rfl⟩).trans ((le_max_left _ _).trans (by dsimp [gain]; linarith))
    have leadBound : floor≤v 0 y := lo hy
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
    nlinarith only [sumLow,paid,leadBound,hp,mul_le_mul_of_nonneg_left tailBound hd.1]
  · exact ⟨min 1 upper,lt_min zero_lt_one positive,
      min_le_left _ _,min_le_right _ _,fun _ _ x hx=>False.elim (present ⟨x,hx⟩)⟩


def ReachedGaussianTarget.densityRead (order k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) : Model→ℝ :=
  ((R i.val).selectedGeometry (materialChartPart (chartOf i.val) (E₀.part i)) (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).extendedSelected k C (H₁.chartRead i)

theorem ReachedGaussianTarget.densityRead_spec (order k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) :
    let G := E₀.gaussian R order i
    ContDiff ℝ ∞ (H₁.densityRead R E₀ order k C i a) ∧ ∀z:(E₀.equation R i).domain,
      H₁.densityRead R E₀ order k C i a z.val=(H₁.intensities R E₀ k C i z)
        ((G.labels z a).1) ((G.labels z a).2) := by
  intro G
  let geo := (R i.val).selectedGeometry (materialChartPart (chartOf i.val) (E₀.part i)) (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a
  refine ⟨geo.extendedSelected_smooth k C _ (H₁.smooth i),?_⟩
  intro z
  change geo.extendedSelected k C (H₁.chartRead i) z.val=_
  rw [geo.extendedSelected_same k C _ z,H₁.same i z.property]
  rfl

/-- Positivity of the zeroth density for the already fixed scalar C
buys a positive width for its full finite intensity history. -/
theorem ReachedGaussianPartition.sharedTargets_positive_of_initial (order : ℕ) (C : ℝ) :
    let N := E₀.equation R
    let G := E₀.gaussian R order
    let K := fun i : ↥E₀.labels => Metric.closedBall (coreOf i.val) (E₀.width i.val)
    let stages := E₀.sharedTargets R order C
    (∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : (N i).domain), z.val ∈ K i →
      0 < (stages 0).intensities R E₀ 0 C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    ∀ p : ℕ,
      let density := fun (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : (N i).domain) (d : ℝ) =>
        ∑ k : Fin (p+1), d^k.val * (stages k.val).intensities R E₀ k.val C i z
          ((G i).labels z a).1 ((G i).labels z a).2
      ∃ η > 0, η ≤ 1 ∧ (∀ i a, η ≤ ((G i).plan a).cap) ∧
        ∀ d ∈ Icc (0 : ℝ) η, ∀ i a (z : (N i).domain), z.val ∈ K i → 0 < density i a z d := by
  classical
  intro N G K stages initial p density
  let v := fun (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (k : ℕ) =>
    (stages k).densityRead R E₀ order k C i a
  have spec (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (k : ℕ) :=
    (stages k).densityRead_spec R E₀ order k C i a
  have lead (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) : ∀ y ∈ K i, 0 < v i a 0 y := by
    intro y hy
    let z : (N i).domain := ⟨y, ((E₀.buffer i.val).2 hy).1⟩
    exact (initial i a z hy).trans_eq ((spec i a 0).2 z).symm
  choose cap hcap one plan good using fun (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) =>
    compact_positive_density (K i) (isCompact_closedBall _ _) (v i a) (fun k => (spec i a k).1)
      (lead i a) ((G i).plan a).cap ((G i).plan a).positive p
  have all : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i : ↥E₀.labels, ∀ a : Fin (R i.val).packet.count, δ < cap i a :=
    eventually_all.mpr (fun i => eventually_all.mpr fun a =>
      (eventually_lt_nhds (hcap i a)).filter_mono nhdsWithin_le_nhds)
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,lo⟩ := (pos.and all).exists
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, min_le_left _ _,
    fun i a => (min_le_right _ _).trans ((lo i a).le.trans (plan i a)), ?_⟩
  intro d hd i a z hz
  have below : d ≤ cap i a := hd.2.trans ((min_le_right _ _).trans (lo i a).le)
  apply (good i a d ⟨hd.1,below⟩ z.val hz).trans_eq
  exact Finset.sum_congr rfl fun k _ => congrArg (fun b : ℝ => d^k.val*b) ((spec i a k.val).2 z)

/-- All labels and all rooms use one positive width cap for the density
of the shared tensor recurrence. The broad constant is paid from the
zeroth target and is fixed before the truncation degree. -/
theorem ReachedGaussianPartition.sharedTargets_positive (order:ℕ) :
    let N := E₀.equation R
    let G := E₀.gaussian R order
    let K := fun i:↥E₀.labels=>Metric.closedBall (coreOf i.val) (E₀.width i.val)
    ∃ minimum>0,∀ C:ℝ,minimum≤C→∀ p:ℕ,
      let stages := E₀.sharedTargets R order C
      let density := fun (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (z:(N i).domain) (d:ℝ) =>
        ∑ k:Fin (p+1),d^k.val*(stages k.val).intensities R E₀ k.val C i z
          ((G i).labels z a).1 ((G i).labels z a).2
      ∃ η>0,η≤1 ∧ (∀ i a,η≤((G i).plan a).cap) ∧
        ∀ d∈Icc (0:ℝ) η,∀ i a (z:(N i).domain),z.val∈K i→0<density i a z d := by
  classical
  intro N G K
  have body (i:↥E₀.labels) : K i⊆(N i).domain := (E₀.buffer i.val).2.trans inter_subset_left
  choose rate positive buy using fun i:↥E₀.labels=> (R i.val).positive_intensity
    (materialChartPart (chartOf i.val) (E₀.part i)) (E₀.charts i).1 (E₀.charts i).2.1
    (E₀.charts i).2.2.1 order
  have bounded (i:↥E₀.labels) : ∃ B≥0,∀ z∈K i,‖(R i.val).targetExtension z‖≤B := by
    obtain ⟨c,bd⟩ := (isCompact_closedBall (coreOf i.val) (E₀.width i.val)).bddAbove_image
      (R i.val).targetExtension_smooth.continuous.norm.continuousOn
    exact ⟨max c 0,le_max_right _ _,fun z hz=>(bd ⟨z,hz,rfl⟩).trans (le_max_left _ _)⟩
  choose B nonnegative limit using bounded
  let need := fun i:↥E₀.labels=>rate i*(1+B i)
  have plus (i:↥E₀.labels) : 0<need i := mul_pos (positive i) (by linarith [nonnegative i])
  let minimum := 1+∑ i,need i
  have zero : 0≤∑ i,need i := Finset.sum_nonneg (fun i _=>(plus i).le)
  have compare (i:↥E₀.labels) : need i≤minimum :=
    (Finset.single_le_sum (fun j _=>(plus j).le) (Finset.mem_univ i)).trans (by dsimp [minimum]; linarith)
  refine ⟨minimum,by dsimp [minimum]; linarith,?_⟩
  intro C enough
  refine E₀.sharedTargets_positive_of_initial R order C ?_
  intro i a point hx
  change 0 < ((E₀.cover R i) point).selected 0 C
    ((N i).readGlobalMeanTensor ((E₀.sharedTargets R order C 0).tensorField) point.val)
      ((G i).labels point a).1 ((G i).labels point a).2
  rw [E₀.sharedTargets_zero R order C, ← (R i.val).targetExtension_read
    (materialChartPart (chartOf i.val) (E₀.part i)) (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 point.property]
  exact buy i (B i) C (nonnegative i) ((compare i).trans enough) point a _ (limit i point.val hx)

/-- Reweight the actual masked two-position mother at an occupied center.
The positive square root is constant in the observation variable; every
material derivative of the physical amplitude remains in the kernel. -/
theorem ReachedGaussianPartition.sharedTargets_primaries (order:ℕ) :
    let G := E₀.gaussian R order
    let N := E₀.equation R
    ∃ minimum>0,∀ C:ℝ,minimum≤C→∀ p:ℕ,∃ η>0,∀ d∈Ioc (0:ℝ) η,
      ∀ (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (point:(N i).domain),
        point.val∈Metric.closedBall (coreOf i.val) (E₀.width i.val) →
        let stages := E₀.sharedTargets R order C
        let density := ∑ k:Fin (p+1),d^k.val*(stages k.val).intensities R E₀ k.val C i point
          ((G i).labels point a).1 ((G i).labels point a).2
        let P := (G i).plan a
        let V := P.family d point.val
        let α := E₀.amplitude R i
        let pair := (materialAmplitudePrimary V α ((E₀.amplitude_data R).1 i).1).reweight (fun _=>density)
        0<density ∧
        ∀ θ y u v,let e:=chartOf i.val
          let z:=point.val+d • y
          let m:=((G i).menu a).mark θ (d,point.val)
          let c:=m.chartAmplitude ((G i).menu a).cutoff ((G i).menu a).coordinate
            ((G i).menu a).grade ((G i).menu a).multi true
          z∈e.target →
            pair.realPosition θ (e.symm z)=Real.sqrt density • (α (e.symm z) • V.realPosition θ (e.symm z)) ∧
            pair.imagPosition θ (e.symm z)=Real.sqrt density • (α (e.symm z) • V.imagPosition θ (e.symm z)) ∧
            pair.chartMean e θ z u v = density * spatialAmplitudeKernel m.frequency
              (c false ((G i).radius a d)) (c true ((G i).radius a d)) d y (α (e.symm z))
              (fderiv ℝ (α ∘ (e.symm:Model→M)) z) u v := by
  intro G N
  obtain ⟨minimum,hmin,buy⟩:=E₀.sharedTargets_positive R order
  refine ⟨minimum,hmin,?_⟩
  intro C hc p
  obtain ⟨η,hη,_,plans,good⟩:=buy C hc p
  refine ⟨η,hη,?_⟩
  intro d hd i a point hx stages density P V α pair
  have positive : 0<density:=good d ⟨hd.1.le,hd.2⟩ i a point hx
  refine ⟨positive,?_⟩
  intro θ y u v e z m c hit
  refine ⟨rfl,rfl,?_⟩
  let masked:=materialAmplitudePrimary V α ((E₀.amplitude_data R).1 i).1
  have weight:=masked.chartMean_reweight (fun _=>density) (fun _=>positive.le) e θ z
  change pair.chartMean e θ z u v=density*_
  rw [weight]
  change density*masked.chartMean e θ z u v=_
  exact congrArg (density*·) (materialAmplitudePrimary_gaussian P α ((E₀.amplitude_data R).1 i).1
    ⟨hd.1,hd.2.trans (plans i a)⟩ (P.tube.centers (subset_closure point.property)) θ y u v hit)

end GlobalReachedGaussianTables

section MovingCenterTaylor

open Endpoint GaussianPrimary CriticalEmbedding.Convergence

private def smoothParameterFunctions : Submodule ℝ ((ℝ × ℝ) → ℝ) where
  carrier := {g | ContDiff ℝ ∞ g}
  zero_mem' := contDiff_const
  add_mem' := fun ha hb => ha.add hb
  smul_mem' := fun c _ ha => ha.const_smul c

private def parameterDerivation (v : ℝ × ℝ) : Module.End ℝ smoothParameterFunctions where
  toFun f := ⟨fun p => fderiv ℝ f.val p v,
    (f.property.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    apply Subtype.ext
    funext p
    change (fderiv ℝ (f.val+g.val) p) v = fderiv ℝ f.val p v + fderiv ℝ g.val p v
    rw [fderiv_add (f.property.differentiable (by simp) p) (g.property.differentiable (by simp) p)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (c • f.val) p v = c • fderiv ℝ f.val p v
    rw [fderiv_const_smul (f.property.differentiable (by simp) p) c]
    rfl

private theorem parameterDerivation_add (v w : ℝ × ℝ) :
    parameterDerivation (v+w) = parameterDerivation v+parameterDerivation w := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext p
  exact map_add (fderiv ℝ f.val p) v w

private theorem parameterDerivation_commute (v w : ℝ × ℝ) :
    Commute (parameterDerivation v) (parameterDerivation w) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext p
  have smooth : ContDiff ℝ ∞ (fderiv ℝ f.val) := f.property.fderiv_right (by simp)
  have second (a b : ℝ × ℝ) :
      fderiv ℝ (fun t => fderiv ℝ f.val t b) p a = fderiv ℝ (fderiv ℝ f.val) p a b := by
    simp only [fderiv_clm_apply (smooth.differentiable (by simp) p)
      (differentiableAt_const (c:=b)),fderiv_fun_const,ContinuousLinearMap.comp_zero,zero_add,
      ContinuousLinearMap.flip_apply]
  change fderiv ℝ (fun t => fderiv ℝ f.val t w) p v =
    fderiv ℝ (fun t => fderiv ℝ f.val t v) p w
  rw [second,second]
  exact (f.property.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

private theorem parameterDerivation_line (v : ℝ × ℝ) (f : smoothParameterFunctions)
    (base : ℝ × ℝ) (j : ℕ) (s : ℝ) :
    ((parameterDerivation v ^ j) f).val (base+s • v) =
      iteratedDeriv j (fun t : ℝ => f.val (base+t • v)) s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    let h := ((parameterDerivation v ^ j) f)
    have eq : (fun t : ℝ => h.val (base+t • v)) =
        iteratedDeriv j (fun t : ℝ => f.val (base+t • v)) := funext ih
    rw [pow_succ',Module.End.mul_apply,iteratedDeriv_succ,←eq]
    exact ((h.property.differentiable (by simp) _).deriv_comp_add_smul
      (x:=base) (t:=s) (y:=v)).symm

/-- The moving-center derivative contains every width/center split.
The two differentiations commute on the actual two-parameter function.
Their binomial multiplicities cancel the factorial of the joint order. -/
theorem movingCenterTaylor_coefficient (g : ℝ × ℝ → ℝ) (reg : ContDiff ℝ ∞ g) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * iteratedDeriv k (fun d : ℝ => g (d,d)) 0 =
      ∑ j : Fin (k+1), ((k-j.val).factorial:ℝ)⁻¹ *
        iteratedDeriv (k-j.val) (fun t : ℝ =>
          (j.val.factorial:ℝ)⁻¹ * iteratedDeriv j.val (fun s : ℝ => g (s,t)) 0) 0 := by
  classical
  let f : smoothParameterFunctions := ⟨g,reg⟩
  let a : ℝ × ℝ := (1,0)
  let b : ℝ × ℝ := (0,1)
  let A := parameterDerivation a
  let B := parameterDerivation b
  let read : Module.End ℝ smoothParameterFunctions →ₗ[ℝ] ℝ :=
    { toFun := fun U => (U f).val (0,0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have commute : Commute A B := parameterDerivation_commute _ _
  have diag : read ((A+B)^k) = iteratedDeriv k (fun t : ℝ => g (t,t)) 0 := by
    change (((parameterDerivation a+parameterDerivation b)^k) f).val (0,0)=_
    rw [←parameterDerivation_add]
    simpa [a,b,f,Prod.smul_mk] using parameterDerivation_line (a+b) f 0 k 0
  have split (j r : ℕ) :
      read (A^j*B^r) = iteratedDeriv r (fun t : ℝ =>
        iteratedDeriv j (fun s : ℝ => g (s,t)) 0) 0 := by
    rw [(commute.pow_pow j r).eq]
    have width (t : ℝ) : ((A^j) f).val (0,t) = iteratedDeriv j (fun s : ℝ => g (s,t)) 0 := by
      simpa [A,a,f,Prod.smul_mk] using parameterDerivation_line a f (0,t) j 0
    have center := parameterDerivation_line b ((A^j) f) 0 r 0
    change ((B ^ r) ((A ^ j) f)).val (0,0) = _
    simpa [B,b,Prod.smul_mk,width] using center
  have count := congrArg read (commute.add_pow' k)
  rw [map_sum] at count
  simp_rw [map_nsmul, nsmul_eq_mul,split] at count
  rw [Nat.sum_antidiagonal_eq_sum_range_succ] at count
  rw [←diag,count,Finset.mul_sum,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have le : j.val≤k := by omega
  have choice : (k.choose j.val:ℝ)*(j.val.factorial:ℝ)*((k-j.val).factorial:ℝ)=(k.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have fac : (k.factorial:ℝ)⁻¹*(k.choose j.val:ℝ)=
      ((k-j.val).factorial:ℝ)⁻¹*(j.val.factorial:ℝ)⁻¹ := by
    field_simp
    nlinarith only [choice]
  rw [iteratedDeriv_const_mul_field]
  change (k.factorial:ℝ)⁻¹*((k.choose j.val:ℝ)*_) = ((k-j.val).factorial:ℝ)⁻¹*((j.val.factorial:ℝ)⁻¹*_)
  rw [←mul_assoc,fac,mul_assoc]


/-- Reading the signed spatial moment along its defining straight line
uses the original offset twice, in the fixed last slot and in the
direction of the center translation. -/
private theorem signedSpatialMoment_line (h : Model × Model → ℝ) (smooth : ContDiff ℝ ∞ h)
    (r : ℕ) (z y : Model) :
    signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) r h (z,y) =
      (r.factorial:ℝ)⁻¹ * iteratedDeriv r (fun t : ℝ => h (z-t•y,y)) 0 := by
  let base : Model × Model := (z,y)
  let v : Model × Model := (-y,0)
  let line := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have translated (t : ℝ) : base+line t=(z-t•y,y) := by
    simp [base,line,v,Prod.smul_mk,sub_eq_add_neg]
  have jets:=material_affine_slice_jet h smooth base line 0 r
  simp only [translated] at jets
  rw [iteratedDeriv_eq_iteratedFDeriv,jets]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,line,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul,zero_smul,sub_zero]
  rfl

/-- At a fixed native offset and an original material parameter, the
Taylor coefficient along the actual moving center is the complete sum
of the material width coefficients and signed center moments. -/
theorem moving_native_coefficient {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : (Z × (ℝ × Model)) × Model → ℝ) (sf : ContDiff ℝ ∞ F)
    (θ : Z) (z y : Model) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * iteratedDeriv k (fun d : ℝ => F ((θ,(d,z-d•y)),y)) 0 =
      ∑ j : Fin (k+1), signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) (k-j.val)
        (fun p : Model × Model => materialWidthCoefficient j.val F ((θ,p.1),p.2)) (z,y) := by
  let g := fun w : ℝ × ℝ => F ((θ,(w.1,z-w.2•y)),y)
  have smooth : ContDiff ℝ ∞ g := sf.comp (by dsimp; fun_prop)
  rw [movingCenterTaylor_coefficient g smooth k]
  apply Finset.sum_congr rfl
  intro j _
  have sub : ContDiff ℝ ∞ (fun p : Model × Model => materialWidthCoefficient j.val F ((θ,p.1),p.2)) :=
    (materialWidthCoefficient_smooth _ F sf).comp (by fun_prop)
  rw [signedSpatialMoment_line _ sub]
  congr 2
  funext t
  simpa only [smul_eq_mul,g] using
    (materialWidthCoefficient_apply j.val F sf θ (z-t•y) y).symm

/-- This is the coefficient of the physical Gaussian mass or of its
offset derivative, in the same velocity direction used in the mixed
term. The statement applies to each original quadrature angle. -/
theorem positionMassRead_moving_coefficient {Z J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [Fintype J] (A : GrowingPrimaryMenu J (Z × (ℝ × Model)) n)
    (flat : ∀ y:Model, ‖y‖<1 → A.cutoff y=1) (test : Fin n) (dir : Option Model)
    (θ : Z) (z y : Model) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * iteratedDeriv k (fun d : ℝ => positionMassRead A dir ((θ,(d,z-d•y)),y)) 0 =
      ∑ j : Fin (k+1), signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) (k-j.val)
        (fun p : Model × Model => materialWidthCoefficient j.val (positionMassRead A dir) ((θ,p.1),p.2)) (z,y) :=
  moving_native_coefficient (positionMassRead A dir) (positionMassRead_price A flat test dir 0).1 θ z y k


end MovingCenterTaylor

section OriginalAngularTaylor

open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory

variable {Ω θSpace : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
  [MetricSpace θSpace] [MeasurableSpace θSpace] [BorelSpace θSpace] [CompactSpace θSpace]

theorem compactAngle_deriv {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (μ : Measure θSpace) [IsFiniteMeasure μ]
    (key : θSpace → Ω) (ck : Continuous key) (f : Ω × ℝ → B) (sf : ContDiff ℝ ∞ f)
    (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun t => ∫ θ, f (key θ,t) ∂μ) x =
      ∫ θ, iteratedDeriv j (fun t : ℝ => f (key θ,t)) x ∂μ := by
  let L := ContinuousLinearMap.inr ℝ Ω ℝ
  have slice (p : Ω) (u : ℝ) (k : ℕ) :
      iteratedFDeriv ℝ k (fun t : ℝ => f (p,t)) u =
        (iteratedFDeriv ℝ k f (p,u)).compContinuousLinearMap (fun _ => L) := by
    have same (t : ℝ) : (p,(0:ℝ))+L t=(p,t) := by simp [L]
    simpa only [same] using material_affine_slice_jet f sf (p,0) L u k
  let obs : NativeMeanObservation θSpace ℝ B j :=
    { domain:=univ
      openDomain:=isOpen_univ
      window:=∅
      compact:=isCompact_empty
      inside:=empty_subset _
      field θ t:=f (key θ,t)
      regular θ:=(sf.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      joint k _:=by
        let pull := ContinuousMultilinearMap.compContinuousLinearMapL (F:=B) (fun _ : Fin k=>L)
        have reg := (sf.iteratedFDeriv_right (m:=∞) (i:=k) (by simp)).continuous
        have c : Continuous (fun w : ℝ × θSpace => (key w.2,w.1)) :=
          (ck.comp continuous_snd).prodMk continuous_fst
        exact (pull.continuous.comp (reg.comp c)).continuousOn.congr (fun t _=>slice _ _ _) }
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j=>ℝ) B (fun _=>1)
  have jet := obs.mean_jet μ j (by omega) (Set.mem_univ x)
  have hi := obs.jet_integrable μ j (by omega) (Set.mem_univ x)
  simp_rw [iteratedDeriv_eq_iteratedFDeriv]
  change ev (iteratedFDeriv ℝ j (obs.mean μ) x) = ∫ θ,ev (obs.jet j x θ) ∂μ
  rw [jet]
  exact (ev.integral_comp_comm hi).symm

/-- The mixed Taylor formula survives averaging with the original angle
law. All derivatives still act at the actual translated center before
the spatial Gaussian is integrated. -/
theorem angular_moving_native_coefficient (μ : Measure θSpace) [IsFiniteMeasure μ]
    (key : θSpace → Ω) (ck : Continuous key)
    (F : (Ω × (ℝ × Model)) × Model → ℝ) (sf : ContDiff ℝ ∞ F)
    (z y : Model) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * iteratedDeriv k
      (fun d : ℝ => ∫ θ,F ((key θ,(d,z-d•y)),y) ∂μ) 0 =
      ∑ j : Fin (k+1), signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) (k-j.val)
        (angularIntegral μ key (materialWidthCoefficient j.val F)) (z,y) := by
  let g := fun w : ℝ × ℝ => angularIntegral μ key F ((w.1,z-w.2•y),y)
  have sd : ContDiff ℝ ∞ g :=
    (angularIntegral_smooth μ key ck F sf).comp (by dsimp; fun_prop)
  change (k.factorial:ℝ)⁻¹ * iteratedDeriv k (fun d : ℝ=>g (d,d)) 0=_
  rw [movingCenterTaylor_coefficient g sd k]
  apply Finset.sum_congr rfl
  intro j _
  let V:=materialWidthCoefficient j.val F
  have smooth := angularIntegral_smooth μ key ck V (materialWidthCoefficient_smooth j.val F sf)
  rw [signedSpatialMoment_line _ smooth]
  have field : (fun t : ℝ => (j.val.factorial:ℝ)⁻¹ *
      iteratedDeriv j.val (fun d:ℝ=>g (d,t)) 0) =
      fun t : ℝ => angularIntegral μ key V (z-t•y,y) := by
    funext t
    let a := fun p : Ω × ℝ => F ((p.1,(p.2,z-t•y)),y)
    have ha : ContDiff ℝ ∞ a := sf.comp (by dsimp; fun_prop)
    change (j.val.factorial:ℝ)⁻¹ * iteratedDeriv j.val (fun d:ℝ=>∫ θ,a (key θ,d) ∂μ) 0 =
      ∫ θ,V ((key θ,z-t•y),y) ∂μ
    rw [compactAngle_deriv μ key ck a ha,← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall (fun θ=>by simpa only [V,a,smul_eq_mul] using
      (materialWidthCoefficient_apply j.val F sf (key θ) (z-t•y) y).symm)
  rw [field]

end OriginalAngularTaylor


section OriginalIntegratedTaylor

open Endpoint GaussianPrimary CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing MeasureTheory
open scoped NNReal ENNReal

variable {Ω J : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {Kθ : Set Ω} [Fintype J]

private theorem integrated_moving_coefficient (μ : Measure ↥Kθ) [IsFiniteMeasure μ]
    (compactAngle : IsCompact Kθ) (A : GrowingPrimaryMenu J (Ω × (ℝ × Model)) n)
    (flat : ∀ y:Model,‖y‖<1→A.cutoff y=1) (test:Fin n) (dir:Option Model)
    (k:ℕ) (O:Set Model) (op:IsOpen O)
    (admitted:∀θ:Kθ,∀x∈O,(θ.val,((0:ℝ),x))∈A.parameters) (z:Model) (hz:z∈O) :
    (∫ y:Model,(k.factorial:ℝ)⁻¹ * iteratedDeriv k
      (fun d:ℝ=>∫ θ:Kθ,positionMassRead A dir ((θ.val,(d,z-d•y)),y) ∂μ) 0) =
      ∑ j:Fin (k+1),sampledPositionMoment μ A dir j.val (k-j.val) z := by
  classical
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp compactAngle
  let U:=positionMassRead A dir
  have smooth : ContDiff ℝ ∞ U := (positionMassRead_price A flat test dir 0).1
  let term := fun (j:Fin (k+1)) (y:Model) =>
    signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) (k-j.val)
       (angularIntegral μ ((↑):Kθ→Ω) (materialWidthCoefficient j.val U)) (z,y)
  have existsIntegral (j:Fin (k+1)) : Integrable (term j) := by
    obtain ⟨row⟩ := sampledPositionMoment_rows μ compactAngle A flat test dir j.val
      (k-j.val) O op admitted 0
    exact row.value_integrable hz
  calc
    _ = ∫ y:Model,∑ j:Fin (k+1),term j y := by
      apply integral_congr_ae
      exact .of_forall (fun y=>angular_moving_native_coefficient μ ((↑):Kθ→Ω)
        continuous_subtype_val U smooth z y k)
    _ = ∑ j:Fin (k+1),∫ y:Model,term j y := integral_finsetSum _ (fun j _=>existsIntegral j)
    _ = _ := rfl

variable {L I : Type*} [Fintype L] [Fintype I]
  {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {index:L}
  {S:Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h:ℕ}
  {F:M→CriticalEmbedding.E (criticalDim n)} {σ:ℝ} {N:NormalMeanChart S h F (site.chart index) σ}
  {A:(z:N.domain)→PhysicalMeanCover N z.val z.property Kθ}
  (G:SpatialGaussianFamily (site:=site) (i:=index) A I) {t:MeanIntensityField A}

/-- The original parameter, signed density, and moving center are
retained before averaging. There is no spatial center change in the
outer integration variable. -/
def originalMovingPositionRead (a:I) (c:G.Coefficients a t) (dir:Option Model)
    (θ:Kθ) (d:ℝ) (z y:Model) : ℝ :=
  positionMassRead (originalPositionMenu G a c) dir ((θ.val,(d,z-d•y)),y)

/-- Each term used by the global residual recursion is the integrated
Taylor coefficient of its original angle-averaged position mass or
mixed velocity. The center is translated before differentiation, and
the integral of every summand in the finite expansion exists. -/
theorem nativePositionCoefficient_moving_read (coeff:∀a,G.Coefficients a t) (dir:Option Model)
    (k:ℕ) (test:Fin n) (thick:∀a,closure N.domain⊆interior (coeff a).compactCenters)
    (z:N.domain) :
    nativePositionCoefficient G coeff dir k z.val =
      ∑ a,∫ y:Model,(k.factorial:ℝ)⁻¹ * iteratedDeriv k (fun d:ℝ =>
        ∫ θ:Kθ,originalMovingPositionRead G a (coeff a) dir θ d z.val y ∂G.law₀) 0 := by
  classical
  letI := G.law₀_finite
  apply Finset.sum_congr rfl
  intro a _
  apply Eq.symm
  apply integrated_moving_coefficient G.law₀ G.compactAngle (originalPositionMenu G a (coeff a))
    (G.menu a).plateau test dir k (interior (coeff a).compactCenters) isOpen_interior _
    z.val (thick a (subset_closure z.property))
  intro θ u hu
  exact ⟨θ.property,by simp,interior_subset hu⟩

end OriginalIntegratedTaylor

section JointMaterialPrimary

open Endpoint GaussianPrimary CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open GlobalEmbedding.Offline IsManifold MeasureTheory

local notation "PhysicalTarget" => CriticalEmbedding.E (criticalDim n)

variable {P Θ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Θ]

/-- The angle is held fixed only in the spatial derivative. Its value
remains a continuous parameter of the entire multilinear derivative. -/
private theorem joint_spatial_derivative {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (H : P × X → Y) (O : Set X) (op : IsOpen O)
    (smooth : ContDiffOn ℝ ∞ H (univ ×ˢ O)) (key : Θ→P) (ck : Continuous key) (k:ℕ) :
    ContinuousOn (fun q:X×Θ=>iteratedFDeriv ℝ k (fun z:X=>H (key q.2,z)) q.1) (O ×ˢ univ) := by
  let U : Set (P×X):=univ ×ˢ O
  have ou : IsOpen U:=isOpen_univ.prod op
  let L:=ContinuousLinearMap.inr ℝ P X
  let pull := ContinuousMultilinearMap.compContinuousLinearMapL (F:=Y) (fun _ : Fin k=>L)
  have cont : ContinuousOn (iteratedFDeriv ℝ k H) U :=
    (smooth.continuousOn_iteratedFDerivWithin (m:=k) (by simp) ou.uniqueDiffOn).congr
      (fun x hx=>(iteratedFDerivWithin_of_isOpen k ou hx).symm)
  have slice (p:P) (z:X) (hz:z∈O) :
      iteratedFDeriv ℝ k (fun a:X=>H (p,a)) z =
        pull (iteratedFDeriv ℝ k H (p,z)) := by
    let trans:=fun q:P×X=>(p,(0:X))+q
    have tr : ContDiffOn ℝ ∞ trans U := (contDiff_const.add contDiff_id).contDiffOn
    have reg : ContDiffOn ℝ ∞ (H ∘ trans) U := smooth.comp tr (fun q hq=>by simpa [trans,U] using hq)
    have zL : L z ∈ U := by simpa [L,U] using hz
    have eq := L.iteratedFDerivWithin_comp_right reg ou.uniqueDiffOn
      ((ou.preimage L.continuous).uniqueDiffOn) zL (i:=k) (by simp)
    rw [iteratedFDerivWithin_of_isOpen k (ou.preimage L.continuous) zL,
      iteratedFDerivWithin_of_isOpen k ou zL] at eq
    have same : (H ∘ trans) ∘ L = (fun a:X=>H (p,a)) := by funext a; simp [trans,L]
    rw [same] at eq
    change _ = (iteratedFDeriv ℝ k H (p,z)).compContinuousLinearMap (fun _=>L)
    rw [eq]
    change (iteratedFDeriv ℝ k (fun q : P×X=>H ((p,(0:X))+q)) (L z)).compContinuousLinearMap _=_
    rw [iteratedFDeriv_comp_add_left]
    simp [L]
  have read : Continuous (fun q:X×Θ=>(key q.2,q.1)) := (ck.comp continuous_snd).prodMk continuous_fst
  apply ((pull.continuous.comp_continuousOn (cont.comp read.continuousOn
    (fun q hq=>⟨mem_univ _,hq.1⟩)))).congr
  exact fun q hq=>slice _ _ hq.1

private theorem smooth_masked_chart_position
    (e ob:OpenPartialHomeomorph M Model) (he:e∈maximalAtlas IM ∞ M) (ho:ob∈maximalAtlas IM ∞ M)
    (α:M→ℝ) (hα:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (support:tsupport α⊆e.source)
    (φ:P×Model→PhysicalTarget) (reg:ContDiff ℝ ∞ φ) (b:ℝ) :
    ContDiffOn ℝ ∞ (fun q:P×Model=>b • (α (ob.symm q.2) • φ (q.1,e (ob.symm q.2))))
      (univ ×ˢ ob.target) := by
  intro q hq
  have target := hq.2
  have obs := contMDiffAt_symm_of_mem_maximalAtlas ho target
  by_cases hit:ob.symm q.2∈e.source
  · have a : ContDiffAt ℝ ∞ (fun u:Model=>α (ob.symm u)) q.2 :=
      ((hα (ob.symm q.2)).comp q.2 obs).contDiffAt
    have back : ContDiffAt ℝ ∞ (fun u:Model=>e (ob.symm u)) q.2 :=
      ((contMDiffAt_of_mem_maximalAtlas he hit).comp q.2 obs).contDiffAt
    exact (((a.comp q contDiffAt_snd).smul
      (reg.contDiffAt.comp q (contDiffAt_fst.prodMk (back.comp q contDiffAt_snd)))).const_smul b).contDiffWithinAt
  · have out : ob.symm q.2∉tsupport α := fun h=>hit (support h)
    have «near» : ∀ᶠ u in 𝓝 q.2,ob.symm u∉tsupport α :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds target)).preimage_mem_nhds
        ((isClosed_tsupport α).isOpen_compl.mem_nhds out)
    have zero : (fun t:P×Model=>b • (α (ob.symm t.2) • φ (t.1,e (ob.symm t.2)))) =ᶠ[𝓝 q] fun _=>0 :=
      (continuousAt_snd.preimage_mem_nhds «near»).mono fun t ht=>by rw [image_eq_zero_of_notMem_tsupport ht,
        zero_smul,smul_zero]
    exact (contDiffAt_const.congr_of_eventuallyEq zero).contDiffWithinAt

theorem chartForm_eq_of_slots {F G : ChartForm Model}
    (same:∀i j,F (nativeSlotBasis n i) (nativeSlotBasis n j)=G (nativeSlotBasis n i) (nativeSlotBasis n j)) :
    F=G := by
  have line (i:Fin n) : F (nativeSlotBasis n i)=G (nativeSlotBasis n i) := by
    have h : (F (nativeSlotBasis n i)).toLinearMap=(G (nativeSlotBasis n i)).toLinearMap :=
      (nativeSlotBasis n).ext (fun j=>same i j)
    exact ContinuousLinearMap.ext fun v=>DFunLike.congr_fun h v
  have h : F.toLinearMap=G.toLinearMap := (nativeSlotBasis n).ext line
  exact ContinuousLinearMap.ext fun v=>DFunLike.congr_fun h v

private theorem whole_pair_joint_jets (V : GlobalSamplingPrimary Θ n M)
    (ob : OpenPartialHomeomorph M Model) (ho : ob∈maximalAtlas IM ∞ M)
    (key : Θ→P) (ck : Continuous key) (u v : P×Model→PhysicalTarget)
    (su : ContDiffOn ℝ ∞ u (univ ×ˢ ob.target)) (sv : ContDiffOn ℝ ∞ v (univ ×ˢ ob.target))
    (realEq : ∀θ z,z∈ob.target→V.realPosition θ (ob.symm z)=u (key θ,z))
    (imagEq : ∀θ z,z∈ob.target→V.imagPosition θ (ob.symm z)=v (key θ,z)) (k:ℕ) :
    ContinuousOn (fun q:Model×Θ=>iteratedFDeriv ℝ k (V.chartMean ob q.2) q.1) (ob.target ×ˢ univ) := by
  let U : Set (P×Model):=univ ×ˢ ob.target
  have ou : IsOpen U:=isOpen_univ.prod ob.open_target
  let dir:=fun (w:P×Model→PhysicalTarget) (i:Fin n) (q:P×Model)=>
    fderiv ℝ w q ((0:P),nativeSlotBasis n i)
  let coeff:=fun (q:P×Model) (ij:Fin n×Fin n)=>(1/2:ℝ)*
    (inner ℝ (dir u ij.1 q) (dir u ij.2 q)+inner ℝ (dir v ij.1 q) (dir v ij.2 q))
  let H:=fun q:P×Model=>materialSlotForm (coeff q)
  have regDir (w:P×Model→PhysicalTarget) (sw:ContDiffOn ℝ ∞ w U) (i:Fin n) :
      ContDiffOn ℝ ∞ (dir w i) U :=
    (sw.fderiv_of_isOpen ou (m:=∞) (by simp)).clm_apply contDiffOn_const
  have reg : ContDiffOn ℝ ∞ H U := by
    unfold H materialSlotForm
    refine ContDiffOn.sum (fun i _=>ContDiffOn.sum (fun j _=>?_))
    have real := (regDir u su i).inner ℝ (regDir u su j)
    have imag := (regDir v sv i).inner ℝ (regDir v sv j)
    exact ((real.add imag).const_smul (1/2:ℝ)).smul contDiffOn_const
  have read (θ:Θ) : EqOn (V.chartMean ob θ) (fun z=>H (key θ,z)) ob.target := by
    intro z hz
    have jet (w:P×Model→PhysicalTarget) (sw:ContDiffOn ℝ ∞ w U)
        (f:M→PhysicalTarget) (sf:ContMDiff IM 𝓘(ℝ,PhysicalTarget) ∞ f)
        (same:∀x∈ob.target,f (ob.symm x)=w (key θ,x)) (i:Fin n) :
        weightChartVelocity ob f z (nativeSlotBasis n i) = dir w i (key θ,z) := by
      have «near» : (f ∘ (ob.symm:Model→M)) =ᶠ[𝓝 z] (fun x=>w (key θ,x)) :=
        (ob.open_target.mem_nhds hz).mono (fun x hx=>same x hx)
      have st : DifferentiableAt ℝ w (key θ,z) := (sw.contDiffAt (ou.mem_nhds ⟨trivial,hz⟩)).differentiableAt (by simp)
      have ins : HasFDerivAt (fun x:Model=>(key θ,x)) (ContinuousLinearMap.inr ℝ P Model) z := hasFDerivAt_prodMk_right _ _
      have deriv := (st.hasFDerivAt.comp z ins).fderiv
      rw [←fderiv_chart_repr_apply f ob ho hz (sf.contMDiffAt.mdifferentiableAt (by simp)),
        «near».fderiv_eq (𝕜:=ℝ),deriv]
      rfl
    apply chartForm_eq_of_slots
    intro i j
    change (1/2:ℝ)*(inner ℝ (weightChartVelocity ob (V.realPosition θ) z _) (weightChartVelocity ob (V.realPosition θ) z _) +
      inner ℝ (weightChartVelocity ob (V.imagPosition θ) z _) (weightChartVelocity ob (V.imagPosition θ) z _)) =
      materialSlotForm (coeff (key θ,z)) (nativeSlotBasis n i) (nativeSlotBasis n j)
    rw [materialSlotForm_read,jet _ su _ (V.realSmooth θ) (realEq θ) i,jet _ su _ (V.realSmooth θ) (realEq θ) j,
      jet _ sv _ (V.imagSmooth θ) (imagEq θ) i,jet _ sv _ (V.imagSmooth θ) (imagEq θ) j]
  apply (joint_spatial_derivative H ob.target ob.open_target reg key ck k).congr
  intro q hq
  exact ((read q.2).eventuallyEq_of_mem (ob.open_target.mem_nhds hq.1)).iteratedFDeriv ℝ k |>.eq_of_nhds


private def markedPositionPair {J : Type*} [Fintype J]
    (m : P→PolynomialMark J n (criticalDim n)) (χ:Model→ℝ)
    (coord : Fin n→Model→L[ℝ]ℝ) (grade:J→ℕ) (multi:J→Fin n→ℕ)
    (ρ d:ℝ) (x:Model) (b:Bool) (q:P×Model) : PhysicalTarget :=
  let M₀:=m q.1
  let amp:=M₀.chartAmplitude χ coord grade multi true
  if b then imagPosition M₀.frequency (amp false ρ) (amp true ρ) x d q.2
  else realPosition M₀.frequency (amp false ρ) (amp true ρ) x d q.2

private theorem markedPositionPair_smooth {J : Type*} [Fintype J]
    [FiniteDimensional ℝ P] (m:P→PolynomialMark J n (criticalDim n)) (sm:PolynomialMarkSmooth m)
    (χ:Model→ℝ) (sχ:ContDiff ℝ ∞ χ) (coord:Fin n→Model→L[ℝ]ℝ)
    (grade:J→ℕ) (multi:J→Fin n→ℕ) (ρ d:ℝ) (x:Model) (b:Bool) :
    ContDiff ℝ ∞ (markedPositionPair m χ coord grade multi ρ d x b) := by
  let arg:=fun q:P×Model=>offset x d q.2
  have sa : ContDiff ℝ ∞ arg := (contDiff_snd.sub contDiff_const).const_smul d⁻¹
  let angle:=fun q:P×Model=>phase (m q.1).frequency x q.2 / d^2
  have sc : ContDiff ℝ ∞ angle := ((sm.frequency.comp contDiff_fst).clm_apply
    (contDiff_snd.sub contDiff_const)).div_const _
  let amp := fun (b:Bool) (q:P×Model)=>positionAmplitude
    ((m q.1).chartAmplitude χ coord grade multi true b ρ) x d q.2
  have shp (c:Bool) : ContDiff ℝ ∞ (amp c) := by
    have core := (GaussianPrimary.chartAmplitude_joint m sm χ sχ coord grade multi
      (fun _=>ρ) contDiff_const c).comp (contDiff_fst.prodMk sa)
    exact (((envelope_smooth.comp sa).smul core).const_smul (d^2))
  cases b
  · have eq : markedPositionPair m χ coord grade multi ρ d x false = fun q => Real.cos (angle q) • amp false q - Real.sin (angle q) • amp true q :=
      funext (fun q=>(position_rotation _ _ _ _ _ _).1)
    rw [eq]
    exact ((Real.contDiff_cos.comp sc).smul (shp false)).sub ((Real.contDiff_sin.comp sc).smul (shp true))
  · have eq : markedPositionPair m χ coord grade multi ρ d x true = fun q => Real.sin (angle q) • amp false q + Real.cos (angle q) • amp true q :=
      funext (fun q=>(position_rotation _ _ _ _ _ _).2)
    rw [eq]
    exact ((Real.contDiff_sin.comp sc).smul (shp false)).add ((Real.contDiff_cos.comp sc).smul (shp true))

/-- Both actual indicator positions of a placed packet have joint
spatial jets on every observer, including the chart boundary. On the
complement of the original amplitude support the two positions vanish
in one neighborhood simultaneously for all angles. -/
theorem gaussian_amplitude_observer_jets {L:Type*} [Fintype L] {P:Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {Kθ:Set P}
    {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {a:L} {G:CenteredGaussianMenu Kθ n}
    {K W:Set Model} {ρ:ℝ→ℝ} (plan:GaussianSourcePlan G site a K W ρ)
    {d:ℝ} (hd:d∈Ioc 0 plan.cap) {x:Model} (hx:x∈plan.tube.centerWindow)
    (mark:P→PolynomialMark (Fin G.size) n (criticalDim n)) (sm:PolynomialMarkSmooth mark)
    (atMark:∀θ:Kθ,mark θ.val=G.mark θ (d,x))
    (α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (supp:tsupport α⊆(site.chart a).source)
    (density:ℝ) (ob:OpenPartialHomeomorph M Model) (ho:ob∈maximalAtlas IM ∞ M) (k:ℕ) :
    let pair:=(materialAmplitudePrimary (plan.family d x) α reg).reweight (fun _=>density)
    ContinuousOn (fun q:Model×Kθ=>iteratedFDeriv ℝ k (pair.chartMean ob q.2) q.1)
      (ob.target ×ˢ univ) := by
  intro pair
  let e:=site.chart a
  have he : e∈maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  let φ:=markedPositionPair mark G.cutoff G.coordinate G.grade G.multi (ρ d) d x
  let h:=fun (b:Bool) (q:P×Model)=>Real.sqrt density • (α (ob.symm q.2) • φ b (q.1,e (ob.symm q.2)))
  have smooth (b:Bool) : ContDiffOn ℝ ∞ (h b) (univ ×ˢ ob.target) :=
    smooth_masked_chart_position e ob he ho α reg supp _ (markedPositionPair_smooth mark sm _ G.regularCutoff
      _ _ _ _ _ _ b) _
  apply whole_pair_joint_jets pair ob ho ((↑):Kθ→P) continuous_subtype_val
    (h false) (h true) (smooth false) (smooth true) _ _ k
  · intro θ z hz
    by_cases hit:ob.symm z∈e.source
    · obtain ⟨rr,_⟩ := plan.family_chart_germs hd hx θ (e.map_source hit)
      have same := rr.eq_of_nhds
      simp only [Function.comp_apply,e.left_inv hit] at same
      change Real.sqrt density • (α (ob.symm z) • (plan.family d x).realPosition θ (ob.symm z)) = _
      dsimp only [h,φ,markedPositionPair,Bool.false_eq_true,if_false]
      rw [atMark θ,same]
    · have zero:=image_eq_zero_of_notMem_tsupport (fun hα=>hit (supp hα))
      change Real.sqrt density • (α (ob.symm z) • _) = Real.sqrt density • (α (ob.symm z) • _)
      rw [zero,zero_smul,zero_smul]
  · intro θ z hz
    by_cases hit:ob.symm z∈e.source
    · obtain ⟨_,ii⟩ := plan.family_chart_germs hd hx θ (e.map_source hit)
      have same := ii.eq_of_nhds
      simp only [Function.comp_apply,e.left_inv hit] at same
      change Real.sqrt density • (α (ob.symm z) • (plan.family d x).imagPosition θ (ob.symm z)) = _
      dsimp only [h,φ,markedPositionPair,if_true]
      rw [atMark θ,same]
    · have zero:=image_eq_zero_of_notMem_tsupport (fun hα=>hit (supp hα))
      change Real.sqrt density • (α (ob.symm z) • _) = Real.sqrt density • (α (ob.symm z) • _)
      rw [zero,zero_smul,zero_smul]


def finiteRoomObservations {T : Type*} [TopologicalSpace T] {jCount labelCount:ℕ}
    (P₀:Fin labelCount→GlobalSamplingPrimary T n M) (obs:Fin jCount→OpenPartialHomeomorph M Model)
    (atlas:∀j,obs j∈maximalAtlas IM ∞ M) (windows:Fin jCount→Set Model)
    (comp:∀j,IsCompact (windows j)) (inside:∀j,windows j⊆(obs j).target) (m:ℕ)
    (paid:∀u j k,ContinuousOn (fun q:Model×T=>iteratedFDeriv ℝ k ((P₀ u).chartMean (obs j) q.2) q.1)
      ((obs j).target ×ˢ univ)) : GlobalPrimaryObservations (Fin labelCount) (Fin jCount) T n M m where
  primary:=P₀
  chart:=obs
  maximal:=atlas
  window:=windows
  compact:=comp
  inside:=inside
  jets:=fun u j k _=>paid u j k
  joint:=by
    intro j k _ q hq
    have z : q.1.2∈(obs j).target := inside j hq.1.2
    have get : Continuous (fun t:(Fin labelCount × Model) × T => (t.1.2,t.2)) :=
      (continuous_snd.comp continuous_fst).prodMk continuous_snd
    have localReg := ((paid q.1.1 j k).continuousAt
      (((obs j).open_target.prod isOpen_univ).mem_nhds ⟨z,trivial⟩)).comp q get.continuousAt
    have same : ∀ᶠ t : (Fin labelCount × Model) × T in 𝓝 q, t.1.1=q.1.1 :=
      ((continuous_fst.comp continuous_fst).continuousAt.preimage_mem_nhds
        ((isOpen_discrete ({q.1.1}:Set (Fin labelCount))).mem_nhds rfl))
    exact (localReg.congr_of_eventuallyEq (same.mono (fun t eq=>by rw [eq]))).continuousWithinAt

private theorem centerWidthBuffer {X:Type*} [TopologicalSpace X]
    {K:Set X} (hK:IsCompact K) (U:Set (ℝ×X)) (op:IsOpen U)
    (atZero:∀x∈K,((0:ℝ),x)∈U) : ∃v>0,∀d∈Icc (0:ℝ) v,∀x∈K,(d,x)∈U := by
  have prod : ({(0:ℝ)}:Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨d,x⟩ ⟨hd,hx⟩
    obtain rfl : d=0 := hd
    exact atZero x hx
  obtain ⟨A,B,hA,_,center,allX,sub⟩ := generalized_tube_lemma isCompact_singleton hK op prod
  have zero : (0:ℝ)∈A:=center (mem_singleton 0)
  obtain ⟨v,pos,small⟩:=Metric.mem_nhds_iff.mp (hA.mem_nhds zero)
  refine ⟨v/2,half_pos pos,?_⟩
  intro d hd x hx
  apply sub
  refine ⟨small ?_,allX hx⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hd.1]
  linarith [hd.2]


end JointMaterialPrimary

section ElectedAngularObservations

open Endpoint GaussianPrimary MeasureTheory Metric IsManifold
open scoped ENNReal NNReal

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)}
  {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

local notation:max "coreOf" x:arg => (R x).center

/-- The scale is bought for all original occupied collars before the
mesh is specified. On every subsequently selected finite list of
centers and labels, the actual globally placed two-position family is
a simultaneous observation of all its spatial jets in any finite
list of maximal charts. Its positive density is the truncation of the
single global recursion, with the original angular coordinates. -/
theorem ReachedGaussianPartition.sharedTargets_observations (order:ℕ) :
    let N:=E₀.equation R
    let G:=E₀.gaussian R order
    ∃minimum>0,∀C:ℝ,minimum≤C→∀p:ℕ,
      let stages:=E₀.sharedTargets R order C
      let K:=fun i:↥E₀.labels=>Metric.closedBall (coreOf i.val) (E₀.width i.val)
      let value:=fun (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (z:(N i).domain) (d:ℝ)=>
        ∑ j:Fin (p+1),d^j.val*(stages j.val).intensities R E₀ j.val C i z
          ((G i).labels z a).1 ((G i).labels z a).2
      ∃η>0,∀d∈Ioc (0:ℝ) η,∀(i:↥E₀.labels) (m points observers:ℕ)
        (slot:Fin points→Fin (R i.val).packet.count) (x:Fin points→(N i).domain),
        (∀l,(x l).val∈K i) →
        ∀ (ob:Fin observers→OpenPartialHomeomorph M Model) (_:∀b,ob b∈maximalAtlas IM ∞ M)
          (W:Fin observers→Set Model) (_:∀b,IsCompact (W b)) (_:∀b,W b⊆(ob b).target),
        (∀l,0<value i (slot l) (x l) d * ((R i.val).packet.density (slot l):ℝ)) ∧
        ∃A:GlobalPrimaryObservations (Fin points) (Fin observers) (R i.val).packet.commonBody n M m,
          A.primary=(fun l=>(materialAmplitudePrimary (((G i).plan (slot l)).family d (x l).val)
            (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1).reweight
              (fun _=>value i (slot l) (x l) d * ((R i.val).packet.density (slot l):ℝ))) ∧ A.chart=ob ∧ A.window=W ∧
          ∀vmax ε:ℝ,0≤vmax→0<ε→∃Q:OriginalAngularAtoms (G i).law₀,
            (∀j,0<Real.sqrt (Q.weight j)) ∧ (∑j,(Real.sqrt (Q.weight j))^2=(G i).law₀.real univ) ∧
            (∀l b,∀z∈W b,∀k≤m,∀v,0≤v→v≤vmax→
              v^k*‖iteratedFDeriv ℝ k (Q.diagonal (A.primary l) (ob b)-A.continuum (G i).law₀ l b) z‖ < ε) ∧
            ∀l (wave:Fin Q.count→ℝ) (carrier:WeightCarrierTable (Q.weightField (A.primary l) wave)),
              ∀ b z u w,(∑j:Fin (Q.weightField (A.primary l) wave).count,
                fourierHermitianPair (weightFourierVelocity (Q.weightField (A.primary l) wave) carrier.phase
                  (ob b) (some j) z u) (weightFourierVelocity (Q.weightField (A.primary l) wave) carrier.phase
                  (ob b) (some j) z w))=Q.diagonal (A.primary l) (ob b) z u w := by
  classical
  intro N G
  obtain ⟨minimum,hmin,paid⟩:=E₀.sharedTargets_positive R order
  refine ⟨minimum,hmin,?_⟩
  intro C enough p stages K value
  obtain ⟨v,hv,_,plans,positive⟩:=paid C enough p
  let cert:=fun (i:↥E₀.labels) (a:Fin (R i.val).packet.count)=>(stages 0).coefficient R E₀ order 0 C i a
  have housed (i:↥E₀.labels) : K i⊆(N i).domain := (E₀.buffer i.val).2.trans inter_subset_left
  choose cap hp covers using fun (i:↥E₀.labels) (a:Fin (R i.val).packet.count)=>
    centerWidthBuffer (isCompact_closedBall (coreOf i.val) (E₀.width i.val))
      (cert i a).buffer (cert i a).openBuffer (fun x hx=>(cert i a).centers x (housed i hx))
  have small : ∀ᶠ b in 𝓝[>] (0:ℝ),∀i:↥E₀.labels,∀a:Fin (R i.val).packet.count,b<cap i a :=
    eventually_all.mpr (fun i=>eventually_all.mpr fun a=>(eventually_lt_nhds (hp i a)).filter_mono nhdsWithin_le_nhds)
  have pos : ∀ᶠ b in 𝓝[>] (0:ℝ),0<b := self_mem_nhdsWithin
  obtain ⟨v',hv',all⟩:=(pos.and small).exists
  refine ⟨min v v',lt_min hv hv',?_⟩
  intro d hd i m points observers slot x hits ob atlas W compact inside
  have below : d≤v:=hd.2.trans (min_le_left _ _)
  refine ⟨fun l=>mul_pos (positive d ⟨hd.1.le,below⟩ i (slot l) (x l) (hits l))
    ((R i.val).packet.density_strict (R i.val).haar (R i.val).compact (slot l)),?_⟩
  let prim:=fun l:Fin points=>(materialAmplitudePrimary (((G i).plan (slot l)).family d (x l).val)
    (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1).reweight (fun _=>value i (slot l) (x l) d * ((R i.val).packet.density (slot l):ℝ))
  have jets (l:Fin points) (b:Fin observers) (k:ℕ) :
      ContinuousOn (fun q:Model×(R i.val).packet.commonBody=>iteratedFDeriv ℝ k ((prim l).chartMean (ob b) q.2) q.1)
        ((ob b).target ×ˢ univ) := by
    let a:=slot l
    let E₁:=cert i a
    have inBuf : (d,(x l).val)∈E₁.buffer :=
      covers i a d ⟨hd.1.le,hd.2.trans ((min_le_right _ _).trans (all i a).le)⟩ _ (hits l)
    let Q:=fun θ=>E₁.raw (θ,(d,(x l).val))
    have sr : PolynomialMarkSmooth Q := by
      let φ:=fun θ : ((j:Fin (R i.val).packet.count)→NativeMarkSource 96 ((R i.val).packet.arity j))=> (θ,(d,(x l).val))
      have sf : ContDiff ℝ ∞ φ:=contDiff_id.prodMk contDiff_const
      exact ⟨E₁.smooth.width.comp sf,E₁.smooth.weight.comp sf,E₁.smooth.frequency.comp sf,
        E₁.smooth.damping.comp sf,E₁.smooth.chirp.comp sf,
        fun u=>(E₁.smooth.realCoeff u).comp sf,fun u=>(E₁.smooth.imagCoeff u).comp sf⟩
    have footprint : tsupport (E₀.amplitude R i)⊆(site.chart (owner i.val)).source := by
      rw [((E₀.amplitude_data R).1 i).2.2.1]
      exact (E₀.subordinate i).trans inter_subset_left
    exact gaussian_amplitude_observer_jets ((G i).plan a) ⟨hd.1,below.trans (plans i a)⟩ (E₁.placed _ inBuf)
      Q sr (E₁.marks _ inBuf) (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 footprint
      (value i a (x l) d * ((R i.val).packet.density a:ℝ)) (ob b) (atlas b) k
  let V:=finiteRoomObservations prim ob atlas W compact inside m jets
  letI : CompactSpace (R i.val).packet.commonBody := isCompact_iff_compactSpace.mp (G i).compactAngle
  letI := (G i).law₀_finite
  exact ⟨V,rfl,rfl,rfl,fun vmax ε hmax he=>exists_positive_global_primary_weight V (G i).law₀ vmax ε hmax he⟩

end ElectedAngularObservations

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
