import CriticalEmbedding.Coefficients.Shape.ChargedSites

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

section FixedSiteMomentPacket

variable (R₀:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (fun _ k=>(volume:Measure (NativeMarkSource 96 k))) (fun _ k=>nativeSamplingUnitBall k) r xm)
    (E₁:ReachedGaussianPartition R₀)

/-- The selected polynomial rule is an atom table for precisely the Haar law used by
the original Gaussian sheet, including its total mass. -/
abbrev ReachedGaussianPartition.fixedSiteMomentAtoms (order degree slots:ℕ) (i:↥E₁.labels)
    (P:NativeFixedMomentPacket (R₀ i.val).packet.arity degree slots) :
    OriginalAngularAtoms (E₁.gaussian R₀ order i).law₀ := P.atoms

/-- The early coefficient for two named cotangent slots, before choosing a
room, a point of the lattice or the angles at that point. -/
def physicalMomentBasisFee (degree N:ℕ) (rate value ν amplitude mass cost coord:ℝ)
    (positive:0<rate) (hν:0<ν) (b:Fin n×Fin n) : ℝ :=
  let u:=nativeSlotBasis n b.1
  let v:=nativeSlotBasis n b.2
  let scale:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amplitude*amplitude)
  ∑s:Fin 4,2^N*scale*(∑k:Fin (N+1),|groundAngularSlotFee rate value positive ν hν
    b.1 (maskedMomentSlot u v s) degree k.val mass (max 1 mass) cost coord|)

/-- The joint angular and spatial error uses the original atlas and an upper bound for the occupied sheets. -/
def physicalMomentObserverFee {L₀:Type*} [Fintype L₀] (base:BufferedScalarAtlas L₀ n M)
    (geometry:MixedPriceGeometry base) (p N degree count:ℕ) (rate value ν mass cost coord:ℝ)
    (positive:0<rate) (hν:0<ν) (fees:ℕ→ℝ×ℝ) : ℝ :=
  let amp:=materialNativeAmplitudePrice base geometry (N+1)
  let A:=(compact_material_native_transition_price base.chart base.smoothChart geometry.window
    (fun l=>(geometry.closed l).isCompact) geometry.inside (N+1)).choose
  let lattice:=(exists_original_physical_gaussian_lattice_mass n (rate/2) (half_pos positive)).choose
  let basisFee:=physicalMomentBasisFee degree N rate value ν amp mass cost coord positive hν
  let localFee:=physicalDensityPolynomialFee p 0 fees*(‖materialSlotAssembler (n:=n)‖*∑b:Fin n×Fin n,|basisFee b|)
  (physicalMaterialOverlap (n:=n) M L₀:ℝ)*(materialTensorPullbackPrice N A*((count:ℝ)*localFee*lattice))

def physicalMomentPairFee {L₀:Type*} [Fintype L₀] (base:BufferedScalarAtlas L₀ n M)
    (geometry:MixedPriceGeometry base) (p N degree count:ℕ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (rate value mass cost coord:ℝ) (positive:0<rate) (fees:ℕ→ℝ×ℝ) : ℝ :=
  let fee:=fun x (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)=>
    physicalMomentObserverFee base geometry p N degree count rate value (2*par.β/x) mass cost coord
      positive (physical_band_radius par band).1 fees
  max 1 (max (fee _ (Or.inl rfl)) (fee _ (Or.inr rfl)))

private theorem frozen_slot_price_mono (degree k:ℕ) (rate value ν μ gain mass cost coord:ℝ)
    (positive:0<rate) (hν:0<ν) (test:Fin n) (s:(Model×Model)⊕Option Model)
    (μpos:0≤μ) (μle:μ≤mass) (gainPos:0≤gain) (gainLe:gain≤max 1 mass) :
    |groundAngularSlotFee rate value positive ν hν test s degree k μ gain cost coord|≤
    |groundAngularSlotFee rate value positive ν hν test s degree k mass (max 1 mass) cost coord| := by
  let base:=groundAngularSlotFee rate value positive ν hν test s degree k 1 1 cost coord
  have fact (a b:ℝ):groundAngularSlotFee rate value positive ν hν test s degree k a b cost coord=a*b*base:=by
    dsimp only [base,groundAngularSlotFee]
    ring
  rw [fact μ gain,fact mass (max 1 mass),abs_mul,abs_mul,
    abs_of_nonneg (mul_nonneg μpos gainPos),abs_of_nonneg (mul_nonneg (μpos.trans μle)
      (zero_le_one.trans (le_max_left _ _)))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul μle gainLe gainPos (μpos.trans μle)) (abs_nonneg _)

private theorem angular_norm_from_slots (F:Model→ChartForm Model) (U:Set Model) (opened:IsOpen U)
    (smooth:ContDiffOn ℝ ∞ F U) (z:Model) (hz:z∈U) (δ:{t:ℝ//0<t}) (N:ℕ) (factor:ℝ) (nn:0≤factor)
    (fee:Fin n×Fin n→ℝ)
    (slot:∀b:Fin n×Fin n,∀k≤N,(δ:ℝ)^k*‖iteratedFDeriv ℝ k
      (fun q=>F q (nativeSlotBasis n b.1) (nativeSlotBasis n b.2)) z‖≤factor*|fee b|) :
    ∀k≤N,(δ:ℝ)^k*‖iteratedFDeriv ℝ k F z‖≤factor*(‖materialSlotAssembler (n:=n)‖*∑b,|fee b|) := by
  let read:=fun (b:Fin n×Fin n) (q:Model)=>F q (nativeSlotBasis n b.1) (nativeSlotBasis n b.2)
  have reg(b:Fin n×Fin n):ContDiffOn ℝ ∞ (read b) U:=(smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  let B:=factor*∑b:Fin n×Fin n,|fee b|
  have hB:0≤B:=mul_nonneg nn (Finset.sum_nonneg fun _ _=>abs_nonneg _)
  have each(b:Fin n×Fin n):WeightedJetBound N δ ({z}:Set Model) (read b) B:=by
    refine ⟨hB,?_⟩
    intro k hk t ht
    rw [Set.mem_singleton_iff.mp ht]
    exact (slot b k hk).trans (mul_le_mul_of_nonneg_left
      (material_fee_le_sum (fun j=>|fee j|) (fun _=>abs_nonneg _) b) nn)
  have inside:({z}:Set Model)⊆U:=Set.singleton_subset_iff.mpr hz
  have family:=weighted_jet_finite_family read opened reg inside δ N B hB each
  have all:=weighted_jet_linear_image materialSlotAssembler (fun q b=>read b q) opened
    (contDiffOn_pi.mpr reg) inside δ N le_rfl family
  have combine:(materialSlotAssembler (n:=n)) ∘ (fun q b=>read b q)=F:=by
    funext q
    apply chartForm_eq_of_slots
    intro a b
    exact materialSlotForm_read _ a b
  rw [combine] at all
  intro k hk
  exact (all.2 k hk z (mem_singleton z)).trans_eq (by dsimp only [B];ring)

/-- For any separately corrected rule at each actual lattice site, the complete
observed angular error is bounded by the original angular radius to the prescribed
power. All factors on the other side are independent of the spatial grid. -/
private theorem ReachedGaussianPartition.observer_moment_price_from_charged_sites
    (order p N J degree count:ℕ) (fit:p≤J) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀)
    (rate value mass cost coord:ℝ) (positive:0<rate) (rr:0≤r)
    (counted:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (lawMass:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass)
    (sheetMass:∀i:↥E₀.labels,∀a,((R i.val).packet.density a:ℝ)≤mass)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (step:{s:ℝ//0<s}) (within:Real.sqrt (h₀^x)≤(w:ℝ)) (one:(w:ℝ)≤1)
    (fine:(step:ℝ)≤Real.sqrt (h₀^x)) (admitted:∀i a,E₀.admitsBand R order par x h₀ i a)
    (fee:ℕ→ℝ×ℝ) (source:∀i:↥E₀.labels,∀a,∀k≤p,WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^k • (E₀.sharedTargets R order C k).densityRead R E₀ order k C i a z) (fee k).2)
    (floor:∀i:↥E₀.labels,∀a,∀z:(E₀.equation R i).domain,
      (1/2:ℝ)≤E₀.actualStrength R order p C i a (Real.sqrt (h₀^x)) z.val)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (paid:
      let d:=Real.sqrt (h₀^x)
      let ν:=2*par.β/x
      let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
      ∀i:↥E₀.labels,∀l:Fin (Fintype.card (E₀.chargedGridIndex R i step)),
        let key:=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
        let a:=key.1
        let P:=(R i.val).packet
        let μ:=(E₀.gaussian R order i).law₀
        let c:=physicalLatticeSite (step:ℝ) key.2.val
        let e:=site.chart (owner i.val)
        let jac:=((step:ℝ)/d)^n
        let U:=E₀.chargedBandPrimary R order p C par band i a d jac c
        c∈(E₀.equation R i).domain → ∀b:Fin n×Fin n,
          let u:=nativeSlotBasis n b.1
          let v:=nativeSlotBasis n b.2
          let msk:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
          let price:=fun s:Fin 4=>fun k:Fin (N+1)=>groundAngularSlotFee rate value positive ν
            (physical_band_radius par band).1 b.1 (maskedMomentSlot u v s) degree k.val (μ.real univ)
            (max 1 (P.density a:ℝ)) cost coord
          let Broom:=∑s:Fin 4,2^N*msk*∑j:Fin (N+1),|price s j|
          let err:=fun y:Model=>(atoms i l).read (fun θ=>U.chartMean e θ y u v)-∫θ,U.chartMean e θ y u v ∂μ
          ∀Y:Model,c+d•Y∈e.target → ∀k≤N,
            (h₀^x)^k*‖iteratedFDeriv ℝ k err (c+d•Y)‖≤
              d^k*(jac*max 0 (E₀.actualStrength R order p C i a d c)*Broom*r^(degree+1)*
                Real.exp (-(rate/2)*‖Y‖^2))) :
    let d:=Real.sqrt (h₀^x)
    let δ:{t:ℝ//0<t}:=⟨h₀^x,Real.rpow_pos_of_pos hp _⟩
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
    let lattice:=(exists_original_physical_gaussian_lattice_mass n (rate/2) (half_pos positive)).choose
    let basisFee:=physicalMomentBasisFee degree N rate value (2*par.β/x) amp mass cost coord positive (physical_band_radius par band).1
    let localFee:=physicalDensityPolynomialFee p 0 fee*(‖materialSlotAssembler (n:=n)‖*∑b:Fin n×Fin n,|basisFee b|)
    let total:=(physicalMaterialOverlap (n:=n) M L:ℝ)*(materialTensorPullbackPrice N A*((count:ℝ)*localFee*lattice))
    let prim:=fun i:↥E₀.labels=>E₀.chargedGridPrimary R order p C par band i d step
    ∀o:L,let ob:=site.chart o
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let grid:=fun z=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p C par band i d step ob z
      WeightedJetBound N δ (CenteredGaussianMenu.sourceInterior site o) (sampled-grid) (r^(degree+1)*total) := by
  classical
  intro d δ amp A lattice basisFee localFee total prim
  have dd:0<d:=Real.sqrt_pos.mpr δ.property
  have dOne:d≤1:=within.trans one
  have δone:(δ:ℝ)≤1:=by
    change h₀^x≤1
    rw [←Real.sq_sqrt δ.property.le]
    exact pow_le_one₀ dd.le dOne
  let rhoFee:=physicalDensityPolynomialFee p 0 fee
  have rhoNN:0≤rhoFee:=Finset.sum_nonneg fun _ _=>mul_nonneg (pow_nonneg (pow_nonneg (by norm_num:0≤(2:ℝ)) _) _) (abs_nonneg _)
  have priceNN:0≤localFee:=mul_nonneg rhoNN (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _=>abs_nonneg _))
  let phi:=fun Y:Model=>Real.exp (-(rate/2)*‖Y‖^2)
  have each(i:↥E₀.labels)(l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))
      (z:Model)(inside:z∈ball (R i.val).center (E₀.width i.val/2)) :
      let c:=physicalLatticeSite (step:ℝ) (((Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l).2.val)
      ∀k≤N,(h₀^x)^k*‖iteratedFDeriv ℝ k (chargedAngularDifference (atoms i l) (prim i l)
        (site.chart (owner i.val))) z‖≤((step:ℝ)/d)^n*(r^(degree+1)*localFee)*phi (siteOffset d z c) := by
    intro c
    let key:=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let a:=key.1
    let P:=(R i.val).packet
    let μ:=(E₀.gaussian R order i).law₀
    let e:=site.chart (owner i.val)
    let U:=prim i l
    let F:=chargedAngularDifference (atoms i l) U e
    let Y:=siteOffset d z c
    let jac:=((step:ℝ)/d)^n
    have jacNN:0≤jac:=pow_nonneg (div_nonneg step.property.le dd.le) _
    have hc:c∈(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp key.2.property)
    have hz:z∈e.target:=(E₀.equation R i).inside (((E₀.buffer i.val).2
      (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall inside))).1)
    have zEq:c+d • Y=z:=by dsimp only [Y,siteOffset];rw [smul_smul,mul_inv_cancel₀ dd.ne',one_smul];abel
    have sm:=E₀.charged_site_quadrature_regular R order p C par band hp i (admitted i) step l (atoms i l) e
      (original_mixed_chart_maximal (site:=site) _)
    have rho:=E₀.actualStrength_sqrt_jet R order p 0 J (by omega) C i a w fee ({d}:Set ℝ)
      (fun t ht=>by rw [Set.mem_singleton_iff.mp ht,abs_of_pos dd];exact within) (source i a)
      (fun t ht z=>by rw [Set.mem_singleton_iff.mp ht];exact floor i a z)
    have top:max 0 (E₀.actualStrength R order p C i a d c)≤rhoFee:=by
      rw [max_eq_right ((by norm_num:(0:ℝ)≤1/2).trans (floor i a ⟨c,hc⟩))]
      exact (le_abs_self _).trans (by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using rho.2.2.1.2 0 le_rfl (d,c) ⟨Set.mem_singleton _,hc⟩)
    let factor:=jac*r^(degree+1)*phi Y*rhoFee
    have factorNN:0≤factor:=by dsimp only [factor,phi]; positivity
    have slotsPaid (b:Fin n×Fin n)(k:ℕ)(hk:k≤N):
        (δ:ℝ)^k*‖iteratedFDeriv ℝ k (fun q=>F q (nativeSlotBasis n b.1) (nativeSlotBasis n b.2)) z‖≤
        factor*|basisFee b| := by
      let u:=nativeSlotBasis n b.1
      let v:=nativeSlotBasis n b.2
      let ν:=2*par.β/x
      let msk:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
      let localPrice:=fun s:Fin 4=>fun k:Fin (N+1)=>groundAngularSlotFee rate value positive ν
        (physical_band_radius par band).1 b.1 (maskedMomentSlot u v s) degree k.val (μ.real univ) (max 1 (P.density a:ℝ)) cost coord
      let Broom:=∑s:Fin 4,2^N*msk*∑j:Fin (N+1),|localPrice s j|
      let err:=fun y:Model=>(atoms i l).read (fun θ=>U.chartMean e θ y u v)-∫θ,U.chartMean e θ y u v ∂μ
      have straight:(fun y=>F y u v)=ᶠ[𝓝 z] err:=by
        filter_upwards [e.open_target.mem_nhds hz] with y hy
        exact chargedAngularDifference_read (atoms i l) U e y u v
          (E₀.charged_site_angle_integrable R order p C par band hp i (admitted i) step l e
            (original_mixed_chart_maximal (site:=site) _) y hy)
      have actual:=paid i l hc b Y (zEq.symm ▸ hz) k hk
      rw [zEq] at actual
      have maskNN:0≤2^N*msk:=by
        change 0≤(2:ℝ)^N*((max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp))
        rw [mul_assoc (2^N) amp amp,←sq amp]
        positivity
      have Bpos:0≤Broom:=Finset.sum_nonneg fun _ _=>mul_nonneg maskNN (Finset.sum_nonneg fun _ _=>abs_nonneg _)
      have Bfit:Broom≤|basisFee b|:=by
        apply le_trans _ (le_abs_self _)
        apply Finset.sum_le_sum
        intro s _
        apply mul_le_mul_of_nonneg_left _ maskNN
        apply Finset.sum_le_sum
        intro j _
        exact frozen_slot_price_mono degree j.val rate value ν (μ.real univ) (max 1 (P.density a:ℝ)) mass cost coord
          positive (physical_band_radius par band).1 b.1 (maskedMomentSlot u v s) ENNReal.toReal_nonneg
          (lawMass i) (zero_le_one.trans (le_max_left _ _)) (max_le_max_left _ (sheetMass i a))
      change (δ:ℝ)^k*‖iteratedFDeriv ℝ k err z‖≤
        d^k*(jac*max 0 (E₀.actualStrength R order p C i a d c)*Broom*r^(degree+1)*phi Y) at actual
      rw [(straight.iteratedFDeriv ℝ k).eq_of_nhds]
      apply actual.trans
      have replacement:=mul_le_mul top Bfit Bpos rhoNN
      have common:0≤jac*r^(degree+1)*phi Y:=mul_nonneg (mul_nonneg jacNN (pow_nonneg rr _)) (Real.exp_pos _).le
      calc
        _≤(1:ℝ)*(jac*max 0 (E₀.actualStrength R order p C i a d c)*Broom*r^(degree+1)*phi Y):=
          mul_le_mul_of_nonneg_right (pow_le_one₀ dd.le dOne) (by positivity)
        _=(jac*r^(degree+1)*phi Y)*(max 0 (E₀.actualStrength R order p C i a d c)*Broom):=by ring
        _≤(jac*r^(degree+1)*phi Y)*(rhoFee*|basisFee b|):=mul_le_mul_of_nonneg_left replacement common
        _=factor*|basisFee b|:=by dsimp only [factor];ring
    have assembled:=angular_norm_from_slots F e.target e.open_target sm z hz δ N factor factorNN basisFee slotsPaid
    intro k hk
    exact (assembled k hk).trans_eq (by dsimp only [factor,localFee,rhoFee]; ring)
  have totalBound:=E₀.fixed_moment_observer_jets R order p N C par band hp admitted w bumps siteSmall δone
    step fine count counted (rate/2) (r^(degree+1)*localFee) (half_pos positive)
    (mul_nonneg (pow_nonneg rr _) priceNN) atoms each
  intro o
  simpa only [total,mul_assoc,mul_comm,mul_left_comm] using totalBound o

theorem ReachedGaussianPartition.fixed_site_moment_observer_error
    (order p N J degree slots count:ℕ) (fit:p≤J) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀)
    (rate value mass cost coord:ℝ) (positive:0<rate) (rr:0≤r)
    (counted:∀i:↥E₁.labels,(R₀ i.val).packet.count≤count)
    (cut:∀i:↥E₁.labels,(R₀ i.val).ground.cut=physicalGroundCutoff n)
    (early:∀i:↥E₁.labels,(R₀ i.val).packet.PolynomialGaussianBounds r rate value)
    (lawMass:∀i:↥E₁.labels,(E₁.gaussian R₀ order i).law₀.real univ≤mass)
    (sheetMass:∀i:↥E₁.labels,∀a,((R₀ i.val).packet.density a:ℝ)≤mass)
    (responses:∀i:↥E₁.labels,∀m≤N,(R₀ i.val).packet.FrozenMomentResponses degree m cost coord)
    (w:{t:ℝ//0<t}) (bumps:E₁.PhysicalBumps R₀ w) (siteSmall:(site.scale:ℝ)≤1)
    (step:{s:ℝ//0<s}) (within:Real.sqrt (h₀^x)≤(w:ℝ)) (one:(w:ℝ)≤1)
    (fine:(step:ℝ)≤Real.sqrt (h₀^x)) (admitted:∀i a,E₁.admitsBand R₀ order par x h₀ i a)
    (fee:ℕ→ℝ×ℝ) (source:∀i:↥E₁.labels,∀a,∀k≤p,WeightedJetBound (J-k) w (E₁.equation R₀ i).domain
      (fun z=>(w:ℝ)^k • (E₁.sharedTargets R₀ order C k).densityRead R₀ E₁ order k C i a z) (fee k).2)
    (floor:∀i:↥E₁.labels,∀a,∀z:(E₁.equation R₀ i).domain,
      (1/2:ℝ)≤E₁.actualStrength R₀ order p C i a (Real.sqrt (h₀^x)) z.val)
    (packets:∀i:↥E₁.labels,Fin (Fintype.card (E₁.chargedGridIndex R₀ i step))→
      NativeFixedMomentPacket (R₀ i.val).packet.arity degree slots) :
    let d:=Real.sqrt (h₀^x)
    let δ:{t:ℝ//0<t}:=⟨h₀^x,Real.rpow_pos_of_pos hp _⟩
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
    let lattice:=(exists_original_physical_gaussian_lattice_mass n (rate/2) (half_pos positive)).choose
    let basisFee:=physicalMomentBasisFee degree N rate value (2*par.β/x) amp mass cost coord positive (physical_band_radius par band).1
    let localFee:=physicalDensityPolynomialFee p 0 fee*(‖materialSlotAssembler (n:=n)‖*∑b:Fin n×Fin n,|basisFee b|)
    let total:=(physicalMaterialOverlap (n:=n) M L:ℝ)*(materialTensorPullbackPrice N A*((count:ℝ)*localFee*lattice))
    let prim:=fun i:↥E₁.labels=>E₁.chargedGridPrimary R₀ order p C par band i d step
    let atoms:=fun i l=>E₁.fixedSiteMomentAtoms R₀ order degree slots i (packets i l)
    ∀o:L,let ob:=site.chart o
      let sampled:=fun z=>∑i:↥E₁.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let grid:=fun z=>∑i:↥E₁.labels,E₁.chargedGridObserverMean R₀ order p C par band i d step ob z
      WeightedJetBound N δ (CenteredGaussianMenu.sourceInterior site o) (sampled-grid) (r^(degree+1)*total) := by
  classical
  let atoms:=fun i l=>E₁.fixedSiteMomentAtoms R₀ order degree slots i (packets i l)
  refine E₁.observer_moment_price_from_charged_sites R₀ order p N J degree count fit C par band hp
    rate value mass cost coord positive rr counted lawMass sheetMass w bumps siteSmall step within one
    fine admitted fee source floor atoms ?_
  dsimp only
  intro i l hc b Y target k hk
  let key:=(Fintype.equivFin (E₁.chargedGridIndex R₀ i step)).symm l
  let c:=physicalLatticeSite (step:ℝ) key.2.val
  let d:=Real.sqrt (h₀^x)
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have actual:=E₁.charged_site_fixed_moment_error R₀ order p C i key.1 (cut i) rate value positive
    (by simpa only [(R₀ i.val).sample_eq] using early i) (fun θ=>θ.property)
    par band hp (admitted i key.1) b.1 (nativeSlotBasis n b.1) (nativeSlotBasis n b.2)
    degree slots N cost coord (responses i) (packets i l) w within bumps siteSmall
    (((step:ℝ)/d)^n) (pow_nonneg (div_nonneg step.property.le dd.le) _) c hc Y target k hk
  simpa only [(R₀ i.val).sample_eq] using actual


/-- Apply the original two-component return to the independently corrected nodes of every charged lattice site. -/
theorem ReachedGaussianPartition.fixed_site_moment_primary_return
    (order p N J degree slots count:ℕ) (fit:p≤J) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀)
    (rate value mass cost coord:ℝ) (positive:0<rate) (rr:0≤r)
    (counted:∀i:↥E₁.labels,(R₀ i.val).packet.count≤count)
    (cut:∀i:↥E₁.labels,(R₀ i.val).ground.cut=physicalGroundCutoff n)
    (early:∀i:↥E₁.labels,(R₀ i.val).packet.PolynomialGaussianBounds r rate value)
    (lawMass:∀i:↥E₁.labels,(E₁.gaussian R₀ order i).law₀.real univ≤mass)
    (sheetMass:∀i:↥E₁.labels,∀a,((R₀ i.val).packet.density a:ℝ)≤mass)
    (responses:∀i:↥E₁.labels,∀m≤N,(R₀ i.val).packet.FrozenMomentResponses degree m cost coord)
    (w:{t:ℝ//0<t}) (bumps:E₁.PhysicalBumps R₀ w) (siteSmall:(site.scale:ℝ)≤1)
    (step:{s:ℝ//0<s}) (within:Real.sqrt (h₀^x)≤(w:ℝ)) (one:(w:ℝ)≤1)
    (fine:(step:ℝ)≤Real.sqrt (h₀^x)) (admitted:∀i a,E₁.admitsBand R₀ order par x h₀ i a)
    (fee:ℕ→ℝ×ℝ) (source:∀i:↥E₁.labels,∀a,∀k≤p,WeightedJetBound (J-k) w (E₁.equation R₀ i).domain
      (fun z=>(w:ℝ)^k • (E₁.sharedTargets R₀ order C k).densityRead R₀ E₁ order k C i a z) (fee k).2)
    (floor:∀i:↥E₁.labels,∀a,∀z:(E₁.equation R₀ i).domain,
      (1/2:ℝ)≤E₁.actualStrength R₀ order p C i a (Real.sqrt (h₀^x)) z.val)
    (observed:∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o)
    (angular leftFee rightFee:ℝ)
    (reserve:r^(degree+1)*physicalMomentPairFee site.atlas ⟨site.window,site.closed,site.inside⟩
      p N degree count par rate value mass cost coord positive fee≤angular)
    (transfer:E₁.SitewisePrimaryReturn R₀ order p N C par band h₀ (Real.sqrt (h₀^x)) step angular leftFee rightFee)
    (packets:∀i:↥E₁.labels,Fin (Fintype.card (E₁.chargedGridIndex R₀ i step))→
      NativeFixedMomentPacket (R₀ i.val).packet.arity degree slots) :
    let d:=Real.sqrt (h₀^x)
    let prim:=fun i:↥E₁.labels=>E₁.chargedGridPrimary R₀ order p C par band i d step
    let atoms:=fun i l=>E₁.fixedSiteMomentAtoms R₀ order degree slots i (packets i l)
    ∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₁.labels,chartTensorField ob (E₁.integratedRoomTensor R₀ order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₁.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₁.triangleMean R₀ order p C d).field)
      ∀z∈site.obs o,∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h₀^x) (leftFee*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h₀^x) (rightFee*(‖u‖*‖v‖))) := by
  classical
  intro d prim atoms
  apply transfer atoms
  intro o ob sampled grid z hz k hk
  have row:=E₁.fixed_site_moment_observer_error R₀ order p N J degree slots count fit C par band hp rate value mass
    cost coord positive rr counted cut early lawMass sheetMass responses w bumps siteSmall step within one fine admitted fee source floor packets o
  apply (row.2 k hk z (observed o hz)).trans
  apply le_trans _ reserve
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg rr _)
  change physicalMomentObserverFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N degree count rate value (2*par.β/x)
    mass cost coord positive (physical_band_radius par band).1 fee≤_
  unfold physicalMomentPairFee
  rcases band with h|h <;> subst x
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- Select the angular nodes inside the original moment strata, with a separate excluded
set at each actual center, sheet and node. The node count and mass budget were fixed
before the finite register. The resulting physical cover uses these same positions. -/
theorem ReachedGaussianPartition.charged_grid_fixed_moment_cover [DecidableEq L]
    (order p degree slots sheets:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s})
    (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (bumps:E₁.PhysicalBumps R₀ w)
    (sheetBound:∀i:↥E₁.labels,(R₀ i.val).packet.count≤sheets)
    (admitted:∀i a,E₁.admitsBand R₀ order par x site.amplitude i a)
    (rejection:ℝ)
    (strata:∀i:↥E₁.labels,NativeMomentStrataAt (R₀ i.val).packet.arity degree slots rejection) :
    let sites:=fun i=>Fin (Fintype.card (E₁.chargedGridIndex R₀ i step))
    let shape:=fun i:↥E₁.labels=>(R₀ i.val).packet.arity
    ∀bad:∀i:↥E₁.labels,sites i→Fin slots→Set (nativeMomentBody (shape i)),
      (∀i l j,nativeMomentHaar (shape i) (bad i l j)≤ENNReal.ofReal rejection) →
      ∃packet:∀i:↥E₁.labels,sites i→NativeFixedMomentPacket (shape i) degree slots,
        (∀i l j,(packet i l).rule.node j∉bad i l j) ∧
        ∀waves:(Σj:(Σi:↥E₁.labels,sites i),Fin slots)→ℝ,
          let atoms:=fun i l=>E₁.fixedSiteMomentAtoms R₀ order degree slots i (packet i l)
          let prim:=fun i=>E₁.chargedGridPrimary R₀ order p C par band i (Real.sqrt (site.amplitude^x)) step
          let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
          let rate:=primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2
          ∃cover:MixedPrimaryCover site U,cover.countRate=rate.coefficient ∧
            cover.loss=rate.loss*⟨par.β,par.beta_pos.le⟩ ∧
            ∀a,cover.body a⊆(site.chart (cover.source a)).target := by
  classical
  intro sites shape bad «near»
  have buy (i:↥E₁.labels) (l:sites i) :
      ∃P:NativeFixedMomentPacket (shape i) degree slots,∀j,P.rule.node j∉bad i l j := by
    obtain ⟨windows,_,avoid,correct⟩:=strata i
    choose node inside outside using fun j=>avoid j (bad i l j) («near» i l j)
    obtain ⟨P,same⟩:=correct node inside
    refine ⟨P,?_⟩
    rw [same]
    exact outside
  choose packet misses using buy
  refine ⟨packet,misses,?_⟩
  intro waves atoms prim U rate
  exact E₁.charged_grid_sitewise_primary_cover R₀ order p C par band small step spacing w bumps
    sheets slots sheetBound admitted atoms (fun _ _=>le_rfl) waves

/-- Choose in the real order of a finite register. At a new slot only the
preceding, already accepted nodes enter the exceptional set. -/
private theorem ordered_window_selection {A : Type*} (rank : A → ℕ) (Θ : A → Type*)
    (window : ∀a, Set (Θ a)) (fallback : ∀a, Θ a)
    (bad : ∀a, ((b:A) → rank b < rank a → Θ b) → Set (Θ a))
    (buy : ∀a (prev : (b:A) → rank b < rank a → Θ b),
      (∀b (hb:rank b < rank a), prev b hb ∈ window b ∧
        prev b hb ∉ bad b (fun c hc => prev c (hc.trans hb))) →
      ∃ t ∈ window a, t ∉ bad a prev) :
    ∃node:∀a, Θ a, ∀a, node a ∈ window a ∧ node a ∉ bad a (fun b _ => node b) := by
  classical
  let rel:=measure rank
  let step (a:A) (prev:(b:A)→rel.rel b a→Θ b) : Θ a :=
    if valid : ∀b (hb:rank b<rank a), prev b hb∈window b ∧
        prev b hb∉bad b (fun c hc=>prev c (hc.trans hb))
    then (buy a prev valid).choose else fallback a
  let node:=rel.wf.fix (C:=Θ) step
  refine ⟨node,?_⟩
  intro a
  induction a using rel.wf.induction with
  | h a ih =>
    have valid : ∀b (hb:rank b<rank a), node b∈window b ∧ node b∉bad b (fun c _=>node c) :=
      fun b hb=>ih b hb
    have same : node a = step a (fun b _=>node b) := WellFounded.fix_eq _ _ _
    have bought := (buy a (fun b _=>node b) valid).choose_spec
    rwa [same,show step a (fun b _=>node b)=(buy a (fun b _=>node b) valid).choose from
      dif_pos valid]

/-- The strata are chosen before the exclusions. Each exceptional set may see the
actual nodes in earlier rooms, sheets or sites. Moment correction at each site keeps
all these nodes, so the final packet still avoids each exceptional set at its own prefix. -/
theorem ReachedGaussianPartition.ordered_fixed_moment_sites (step:{s:ℝ//0<s})
    (degree slots:ℕ) {rejection:ℝ}
    (strata:∀i:↥E₁.labels,NativeMomentStrataAt (R₀ i.val).packet.arity degree slots rejection) :
    let SiteIx:=fun i=>Fin (Fintype.card (E₁.chargedGridIndex R₀ i step))
    let Slot:=Σq:(Σi:↥E₁.labels,SiteIx i),Fin slots
    let rank:=fun a:Slot=>((Fintype.equivFin Slot) a).val
    let Θ:=fun a:Slot=> ↥(nativeMomentBody (R₀ a.1.1.val).packet.arity)
    let μ:=fun a:Slot=> nativeMomentHaar (R₀ a.1.1.val).packet.arity
    ∃window:∀a,Set (Θ a), (∀a,IsOpen (window a) ∧ 0<μ a (window a)) ∧
      ∀bad:∀a,((b:Slot)→rank b<rank a→Θ b)→Set (Θ a),
        (∀a prev,(∀b (hb:rank b<rank a),prev b hb∈window b ∧
          prev b hb∉bad b (fun c hc=>prev c (hc.trans hb)))→μ a (bad a prev)≤ENNReal.ofReal rejection) →
        ∃P:∀i:↥E₁.labels,SiteIx i→NativeFixedMomentPacket (R₀ i.val).packet.arity degree slots,
          let node:=fun a:Slot=>(P a.1.1 a.1.2).rule.node a.2
          ∀a,node a∈window a ∧ node a∉bad a (fun b _=>node b) := by
  classical
  intro SiteIx Slot rank Θ μ
  choose U opened chooseOne correct using strata
  let window (a:Slot):Set (Θ a):=U a.1.1 a.2
  refine ⟨window,fun a=>opened a.1.1 a.2,?_⟩
  intro bad budget
  have empty (a:Slot):μ a ∅≤ENNReal.ofReal rejection:=by simp
  let fallback (a:Slot):Θ a:=(chooseOne a.1.1 a.2 ∅ (empty a)).choose
  have buy (a:Slot) (prev:(b:Slot)→rank b<rank a→Θ b)
      (prior:∀b (hb:rank b<rank a),prev b hb∈window b ∧
        prev b hb∉bad b (fun c hc=>prev c (hc.trans hb))) :
      ∃t∈window a,t∉bad a prev :=
    chooseOne a.1.1 a.2 (bad a prev) (budget a prev prior)
  obtain ⟨node,picked⟩:=ordered_window_selection rank Θ window fallback bad buy
  have rows (i:↥E₁.labels) (l:SiteIx i) :
      ∃P:NativeFixedMomentPacket (R₀ i.val).packet.arity degree slots,
        P.rule.node=(fun j=>node ⟨⟨i,l⟩,j⟩) :=
    correct i (fun j=>node ⟨⟨i,l⟩,j⟩) (fun j=>(picked ⟨⟨i,l⟩,j⟩).1)
  choose P same using rows
  refine ⟨P,?_⟩
  intro realized
  have equal : realized=node := by
    funext a
    rcases a with ⟨⟨i,l⟩,j⟩
    exact congrFun (same i l) j
  rw [equal]
  exact picked

/-- A finite net on the unit model scale counts selected rooms meeting an enlarged
cluster, even when the cluster meets different bumps at different material points. -/
private theorem fixed_cluster_room_net {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    ∃ net : Finset X, ∀ origin x : X, ∀ w : ℝ, 0<w → _root_.Dist.dist x origin≤17*w →
      ∃ b∈net, _root_.Dist.dist (origin+w • b) x≤w := by
  classical
  obtain ⟨net,cover⟩ := (isCompact_closedBall (0:X) 17).elim_finite_subcover
    (fun x:X=>Metric.ball x 1) (fun _=>Metric.isOpen_ball) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self zero_lt_one⟩)
  refine ⟨net,?_⟩
  intro origin x w positive close
  let u:=w⁻¹ • (x-origin)
  have unit : u∈Metric.closedBall (0:X) 17 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    dsimp only [u]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos positive,←dist_eq_norm]
    calc
      _ ≤ w⁻¹*(17*w) := mul_le_mul_of_nonneg_left close (inv_nonneg.mpr positive.le)
      _ = 17 := by field_simp [positive.ne']
  obtain ⟨b,hb,inside⟩:=Set.mem_iUnion₂.mp (cover unit)
  have restore : w • u=x-origin := by simp [u,smul_smul,positive.ne']
  have diff : (origin+w • b)-x=w • (b-u) := by rw [smul_sub,restore]; abel
  refine ⟨b,hb,?_⟩
  rw [dist_eq_norm,diff,norm_smul,Real.norm_eq_abs,abs_of_pos positive,←dist_eq_norm,dist_comm b u]
  exact mul_le_of_le_one_right positive.le (Metric.mem_ball.mp inside).le

/-- The local room count depends on the fixed unit ball cover, the original
atlas cardinality and its purchased bump overlap. -/
noncomputable def materialClusterRoomPrice (M₀:Type*) [TopologicalSpace M₀] [ChartedSpace Model M₀]
    [T2Space M₀] [IsManifold IM ∞ M₀] [BoundarylessManifold IM M₀] [CompactSpace M₀]
    (L₀:Type*) [Fintype L₀] : ℕ :=
  (Fintype.card L₀*(fixed_cluster_room_net (X:=Model)).choose.card)*
    physicalMaterialOverlap (n:=n) M₀ L₀


/-- Both the number of sheets and the physical bump overlap are charged. The search
window may be centered anywhere in each original chart. Its radius is at most the
fixed material bump scale. -/
theorem ReachedGaussianPartition.enlarged_cluster_grid_count [DecidableEq L] :
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    ∀ w:ℝ,E₀.PhysicalBumps R w → (∀x,E₀.width x≤16*w) →
    ∀ (sheets slots:ℕ), (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
    ∀ (step:{s:ℝ//0<s}) (origin:L→Model) (halo:ℝ),0≤halo→halo≤w →
      let labels:=Σi:↥E₀.labels,E₀.chargedGridIndex R i step × Fin slots
      let center:=fun a:labels=>physicalLatticeSite (step:ℝ) a.2.1.2.val
      let neighbors:Finset labels:=Finset.univ.filter (fun a=>_root_.Dist.dist (center a) (origin (owner a.1.val))≤halo)
      (neighbors.card:ℝ)≤((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step:ℝ))+5)^n := by
  classical
  intro roomCap
  let net:Finset Model:=(fixed_cluster_room_net (X:=Model)).choose
  have netCover:=(fixed_cluster_room_net (X:=Model)).choose_spec
  let K:=physicalMaterialOverlap (n:=n) M L
  intro w bumps widths sheets slots sheetBound step origin halo haloNN haloSmall labels center neighbors
  obtain ⟨hw,_,body,_,overlap,_,_⟩:=bumps
  let atTile (a:L×↥net):M := (site.chart a.1).symm (origin a.1+w • a.2.val)
  let tiles (a:L×↥net):Finset ↥E₀.labels := Finset.univ.filter (fun i =>
    atTile a∈tsupport (materialPhysicalBump (site.chart (owner i.val)) (R i.val).center ⟨w,hw⟩))
  let kept:=Finset.univ.biUnion tiles
  have cap : kept.card≤(Fintype.card L*net.card)*K := by
    have bound : kept.card ≤ (Finset.univ : Finset (L×↥net)).card*K := by
      apply Finset.card_biUnion_le_card_mul
      intro a _
      exact overlap (atTile a)
    simpa only [kept,Finset.card_univ,Fintype.card_prod,Fintype.card_coe] using bound
  have present (a:labels) (ha:a∈neighbors) : a.1∈kept := by
    let i:=a.1
    let own:=owner i.val
    have hc:=((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp a.2.1.2.property)
    have range : _root_.Dist.dist (R i.val).center (origin own)≤17*w :=
      (dist_triangle _ (center a) _).trans (by
        have c:_root_.Dist.dist (center a) (R i.val).center≤E₀.width i.val:=Metric.mem_closedBall.mp hc
        have aClose:= (Finset.mem_filter.mp ha).2
        rw [dist_comm (R i.val).center]
        change _root_.Dist.dist (center a) (origin own)≤halo at aClose
        linarith only [c,aClose,widths i.val,haloSmall])
    obtain ⟨b,hb,close⟩:=netCover (origin own) (R i.val).center w hw range
    let tile:L×↥net:=(own,⟨b,hb⟩)
    let z:=origin own+w • b
    have target:z∈(site.chart own).target :=
      (body i (Metric.mem_closedBall.mpr (by linarith only [close,hw] : _root_.Dist.dist z (R i.val).center≤4*w))).2
    have one:materialPhysicalBump (site.chart own) (R i.val).center ⟨w,hw⟩ (atTile tile)=1 := by
      apply materialPhysicalBump_one _ _ _ ((site.chart own).map_target target)
      change _root_.Dist.dist ((site.chart own) ((site.chart own).symm z)) (R i.val).center≤2*w
      rw [(site.chart own).right_inv target]
      linarith
    refine Finset.mem_biUnion.mpr ⟨tile,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    apply subset_tsupport
    exact one.trans_ne one_ne_zero
  let idx (a:labels):Fin n→ℤ:= -a.2.1.2.val
  have inj : Function.Injective (fun a:labels=>(a.1,a.2.1.1.val,a.2.2.val,idx a)) := by
    rintro ⟨i,⟨sh,m⟩,j⟩ ⟨i',⟨sh',m'⟩,j'⟩ eqn
    have pair : i=i' := congrArg Prod.fst eqn
    subst i'
    have shEq : sh=sh' := Fin.ext (congrArg (fun p=>p.2.1) eqn)
    have jEq : j=j' := Fin.ext (congrArg (fun p=>p.2.2.1) eqn)
    have mEq : m=m' := Subtype.ext (neg_injective (congrArg (fun p=>p.2.2.2) eqn))
    subst sh';subst m';subst j';rfl
  let coord:=fun i:↥E₀.labels=>fun k:Fin n=>((step:ℝ)⁻¹ • (origin (owner i.val)-(0:Model))) k
  apply active_gaussian_grid_count neighbors kept Sigma.fst (fun a=>a.2.1.1.val) (fun a=>a.2.2.val)
    idx inj _ sheets slots cap present (fun a _=>a.2.1.1.isLt.trans_le (sheetBound a.1))
    (fun a _=>a.2.2.isLt) coord (div_nonneg haloNN step.property.le)
  intro a ha k
  apply primaryGrid_coordinate_bound (0:Model) (origin (owner a.1.val)) step (idx a) _ k
  intro j
  rw [←show center a=nativeGridCenter (0:Model) step (idx a) from physicalLatticeSite_original step _]
  have close : _root_.Dist.dist (center a) (origin (owner a.1.val))≤halo := (Finset.mem_filter.mp ha).2
  have norm : ‖origin (owner a.1.val)-center a‖≤halo := by rw [←dist_eq_norm,dist_comm];exact close
  calc
    _ ≤ ‖origin (owner a.1.val)-center a‖ := PiLp.norm_apply_le _ _
    _ ≤ halo := norm
    _ = (step:ℝ)*(halo/(step:ℝ)) := by field_simp [step.property.ne']

/-- All signs through quartic weight, including a repeated or a deleted leaf.
The `none` tag is the one-label ordinary test. -/
abbrev QuarticStratumTest (Key : Type*) := Option (Fin 4 → Fin 3) × (Fin 4 → Key)

private def quarticStratumLeaves {Key : Type*} (e : QuarticStratumTest Key) : Finset Key :=
  Finset.univ.image e.2

/-- The deterministic reference and the allowed cluster only restrict which tests
are needed. After fixing one leaf, every other leaf lies in its original local menu. -/
private theorem incident_quartic_stratum_tests {Key : Type*} [Fintype Key]
    (tests : Finset (QuarticStratumTest Key)) (zone : Key → Finset Key)
    (within : ∀ e ∈ tests, ∀ j k, e.2 k ∈ zone (e.2 j)) (a : Key) :
    (tests.filter (fun e => a ∈ quarticStratumLeaves e)).card ≤
      Fintype.card (Option (Fin 4 → Fin 3)) * (zone a).card ^ 4 := by
  classical
  let hits := tests.filter (fun e => a ∈ quarticStratumLeaves e)
  have localLeaf (e : ↥hits) (k : Fin 4) : e.val.2 k ∈ zone a := by
    have he := Finset.mem_filter.mp e.property
    obtain ⟨j, _, eqn⟩ := Finset.mem_image.mp he.2
    exact eqn ▸ within e.val he.1 j k
  let encode (e : ↥hits) : Option (Fin 4 → Fin 3) × (Fin 4 → ↥(zone a)) :=
    (e.val.1, fun k => ⟨e.val.2 k, localLeaf e k⟩)
  have inj : Function.Injective encode := by
    intro e f eqn
    apply Subtype.ext
    refine Prod.ext (congrArg Prod.fst eqn) ?_
    funext k
    exact congrArg (fun v : Option (Fin 4 → Fin 3) × (Fin 4 → ↥(zone a)) => (v.2 k).val) eqn
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective encode inj

/-- Joint avoidance on the independent raw strata. A test may read the same raw point
more than once. Only its distinct labels enter the dependency graph. -/
theorem quartic_stratum_joint_avoidance {Key : Type*} [Fintype Key]
    (Θ : Key → Type*) [∀ a, MeasurableSpace (Θ a)]
    (law : ∀ a, Measure (Θ a)) [∀ a, IsProbabilityMeasure (law a)]
    (tests : Finset (QuarticStratumTest Key)) (zone : Key → Finset Key)
    (within : ∀ e ∈ tests, ∀ j k, e.2 k ∈ zone (e.2 j))
    (m : ℕ) (localCount : ∀ a, (zone a).card ≤ m)
    (bad : (e : QuarticStratumTest Key) → Set ((j : Fin 4) → Θ (e.2 j)))
    (meas : ∀ e ∈ tests, MeasurableSet (bad e)) (p : ℝ)
    (marginal : ∀ e ∈ tests, (Measure.pi law).real
      {outcome | (fun j => outcome (e.2 j)) ∈ bad e} ≤ p)
    (small : Real.exp 1 * p *
      ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * m^4) : ℕ) + 1 : ℝ) < 1) :
    ∃ outcome : (a : Key) → Θ a, ∀ e ∈ tests, (fun j => outcome (e.2 j)) ∉ bad e := by
  classical
  let Ω := (a : Key) → Θ a
  let mu := Measure.pi law
  let source (a : Key) : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun outcome : Ω => outcome a) inferInstance
  let leaves := @quarticStratumLeaves Key
  let hits (a : Key) := tests.filter (fun e => a ∈ leaves e)
  let A (e : QuarticStratumTest Key) : Set Ω := {outcome | (fun j => outcome (e.2 j)) ∈ bad e}
  have sourceMeas (a : Key) : source a ≤ inferInstance :=
    (measurable_iff_comap_le.mp (measurable_pi_apply a))
  have independent : ProbabilityTheory.iIndep source mu :=
    (ProbabilityTheory.iIndepFun_iff_iIndep _ _ _).mp
      (ProbabilityTheory.iIndepFun_pi (μ:=law) (X:=fun a => (id : Θ a → Θ a))
        (fun _ => measurable_id.aemeasurable))
  have readable (e : QuarticStratumTest Key) (he : e ∈ tests) :
      MeasurableSet[⨆ a ∈ (leaves e : Set Key), source a] (A e) := by
    let Z := ⨆ a ∈ (leaves e : Set Key), source a
    have single (a : Key) (ha : a ∈ leaves e) :
        @Measurable Ω (Θ a) Z inferInstance (fun outcome => outcome a) :=
      measurable_iff_comap_le.mpr (le_iSup₂_of_le a ha le_rfl)
    have tuple : @Measurable Ω ((j : Fin 4) → Θ (e.2 j)) Z inferInstance
        (fun outcome j => outcome (e.2 j)) :=
      measurable_pi_iff.mpr (fun j => single _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    exact tuple (meas e he)
  have bounded (e : QuarticStratumTest Key) : (leaves e).card ≤ 4 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin 4))) (f := e.2))
  let c := Fintype.card (Option (Fin 4 → Fin 3)) * m^4
  have incidence (e : QuarticStratumTest Key) (he : e ∈ tests) (a : Key) (ha : a ∈ leaves e) :
      e ∈ hits a ∧ (hits a).card ≤ c + 1 := by
    refine ⟨Finset.mem_filter.mpr ⟨he,ha⟩,?_⟩
    exact (incident_quartic_stratum_tests tests zone within a).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (localCount a) _)).trans (Nat.le_succ c))
  have mass := CompactParametrix.finite_local_lemma_avoidance_of_coordinate_incidence
    mu source sourceMeas independent tests A leaves hits 4 c p readable
    (fun e _ => bounded e) incidence marginal small
  have nz : mu (⋂ e ∈ tests, (A e)ᶜ) ≠ 0 := by
    intro zero
    rw [MeasureTheory.measureReal_def, zero, ENNReal.toReal_zero] at mass
    exact (not_le_of_gt (Real.exp_pos _)) mass
  obtain ⟨outcome, good⟩ := nonempty_of_measure_ne_zero nz
  exact ⟨outcome, fun e he => (Set.mem_iInter₂.mp good) e he⟩

/-- Normalize the original joint Haar measure on one of its chosen open strata. -/
noncomputable def nativeMomentStratumLaw {k : ℕ} (arity : Fin k → ℕ)
    (U : Set (nativeMomentBody arity)) : Measure U :=
  samplingProbability ((nativeMomentHaar arity).comap ((↑) : U → nativeMomentBody arity))

theorem nativeMomentStratumLaw_probability {k : ℕ} (arity : Fin k → ℕ)
    (U : Set (nativeMomentBody arity)) (opened:IsOpen U) (positive:0<nativeMomentHaar arity U) :
    IsProbabilityMeasure (nativeMomentStratumLaw arity U) := by
  let μ:=nativeMomentHaar arity
  let fiber:=μ.comap ((↑) : U → nativeMomentBody arity)
  have on : fiber Set.univ=μ U := by
    rw [show fiber Set.univ = μ (Subtype.val '' (Set.univ:Set U)) from
      Measure.comap_subtype_coe_apply opened.measurableSet μ Set.univ]
    simp
  have compact : IsCompact (nativeMomentBody arity) :=
    isCompact_univ_pi (fun j => nativeSamplingUnitBall_compact (arity j))
  letI : IsFiniteMeasure μ := (compactMaterialHaar_spec _ _ compact).1
  letI : IsFiniteMeasure fiber := ⟨by rw [on];exact measure_lt_top μ U⟩
  exact samplingProbability_univ fiber (on.trans_ne positive.ne')

/-- One product probability law and one tuple elect both physical meshes. The
determinant and ratio tests see only the four named raw coordinates. Their input
probabilities are measured before the positive moment weights are fitted. -/
theorem ReachedGaussianPartition.joint_fixed_moment_grids [DecidableEq L]
    (w : ℝ) (bumps : E₁.PhysicalBumps R₀ w) (widths:∀x,E₁.width x≤16*w)
    (step : Fin 2 → {s:ℝ//0<s}) (degree slots sheets:ℕ) {rejection:ℝ}
    (sheetBound:∀i:↥E₁.labels,(R₀ i.val).packet.count≤sheets)
    (strata:∀i:↥E₁.labels,NativeMomentStrataAt (R₀ i.val).packet.arity degree slots rejection) :
    let Sites:=fun t:Fin 2=>Σi:↥E₁.labels,E₁.chargedGridIndex R₀ i (step t)
    let Bank:=fun t:Fin 2=>Σi:↥E₁.labels,E₁.chargedGridIndex R₀ i (step t) × Fin slots
    let Key:=Σt:Fin 2,Bank t
    let Θ:=fun (a:Key)=>nativeMomentBody (R₀ a.2.1.val).packet.arity
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    ∃ windows:∀a:Key,Set (Θ a),
      (∀a,IsOpen (windows a) ∧ 0 < nativeMomentHaar (R₀ a.2.1.val).packet.arity (windows a) ∧
        ENNReal.ofReal rejection<nativeMomentHaar (R₀ a.2.1.val).packet.arity (windows a)) ∧
      (∀a,IsProbabilityMeasure (nativeMomentStratumLaw (R₀ a.2.1.val).packet.arity (windows a))) ∧
      ∀(origin:Key→L→Model) (halo:ℝ),0≤halo→halo≤w →
      let centers:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
      let zone:=fun a:Key=>Finset.univ.filter (fun b:Key =>
        _root_.Dist.dist (centers b) (origin a (owner b.2.1.val))≤halo)
      let localBound:=∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n
      let m:=⌈localBound⌉₊
      (∀a,(zone a).card≤m) ∧
      ∀tests:Finset (QuarticStratumTest Key),
      (∀e∈tests,∀j k, e.2 k∈zone (e.2 j)) →
      let law:=fun a:Key=>nativeMomentStratumLaw (R₀ a.2.1.val).packet.arity (windows a)
      ∀ (bad:(e:QuarticStratumTest Key)→Set ((j:Fin 4)→↥(windows (e.2 j)))),
        (∀e∈tests,MeasurableSet (bad e)) → ∀ p:ℝ,
        (∀e∈tests,(Measure.pi law).real {outcome|(fun j=>outcome (e.2 j))∈bad e}≤p) →
        Real.exp 1*p*((4*(Fintype.card (Option (Fin 4→Fin 3))*m^4):ℕ)+1:ℝ)<1 →
        ∃packet:∀t:Fin 2,∀v:Sites t,NativeFixedMomentPacket (R₀ v.1.val).packet.arity degree slots,
          ∃raw:∀a:Key,↥(windows a),
          (∀a,(packet a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2=(raw a).val) ∧
          ∀e∈tests,(fun j=>raw (e.2 j))∉bad e := by
  classical
  intro Sites Bank Key Θ roomCap
  have grid:=E₁.enlarged_cluster_grid_count R₀
  choose U opened reject correct using strata
  let windows (a:Key):Set (Θ a):=U a.2.1 a.2.2.2
  have win (a:Key):IsOpen (windows a) ∧
      0<nativeMomentHaar (R₀ a.2.1.val).packet.arity (windows a) ∧
      ENNReal.ofReal rejection<nativeMomentHaar (R₀ a.2.1.val).packet.arity (windows a) := by
    refine ⟨(opened _ _).1,(opened _ _).2,lt_of_not_ge (fun limited=>?_)⟩
    obtain ⟨v,within,out⟩:=reject a.2.1 a.2.2.2 (windows a) limited
    exact out within
  let law (a:Key):Measure ↥(windows a):=nativeMomentStratumLaw _ (windows a)
  letI prob : ∀a:Key,IsProbabilityMeasure (law a) := fun a=>
    nativeMomentStratumLaw_probability _ (windows a) (win a).1 (win a).2.1
  refine ⟨windows,win,prob,?_⟩
  intro origin halo nonneg small centers zone localBound m
  have bound (a:Key):(zone a).card≤m := by
    let row (t:Fin 2):Finset (Bank t):=Finset.univ.filter (fun b:Bank t=>
      _root_.Dist.dist (centers ⟨t,b⟩) (origin a (owner b.1.val))≤halo)
    have equal : zone a = (Finset.univ:Finset (Fin 2)).sigma row := by
      ext z
      rcases z with ⟨t,b⟩
      simp [zone,row]
    have count (t:Fin 2) : ((row t).card:ℝ)≤
        ((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n :=
      grid w bumps widths sheets slots sheetBound (step t) (origin a) halo nonneg small
    apply Nat.cast_le.mp (α:=ℝ)
    calc
      _ = ∑t:Fin 2,((row t).card:ℝ) := by simp only [equal,Finset.card_sigma,Nat.cast_sum]
      _ ≤ localBound := Finset.sum_le_sum (fun t _=>count t)
      _ ≤ (m:ℝ) := Nat.le_ceil _
  refine ⟨bound,?_⟩
  intro tests within laws bad meas p marginal numeric
  obtain ⟨x, avoids⟩:=quartic_stratum_joint_avoidance (fun a:Key=>↥(windows a)) law
    tests zone within m bound bad meas p marginal numeric
  have solve (t:Fin 2) (v:Sites t):∃Q:NativeFixedMomentPacket (R₀ v.1.val).packet.arity degree slots,
      Q.rule.node=(fun j=>(x ⟨t,⟨v.1,v.2,j⟩⟩).val) :=
    correct v.1 _ (fun j=>(x ⟨t,⟨v.1,v.2,j⟩⟩).property)
  choose packet points using solve
  refine ⟨packet,x,?_,avoids⟩
  rintro ⟨t,i,l,j⟩
  exact congrFun (points t ⟨i,l⟩) j

/-- The coordinate change used by the physical grid is fixed by the
first radial arity election. Its individual coordinates still are the
original angular-radial samples of the moment rule. -/
def radialMomentCommonRead {k:ℕ} {H₀:Type*} (sheet:Fin k→H₀) (actual old:Fin k→ℕ)
    (selected:actual=fun j=>old j+1) :
    radialMomentBody old≃ᵐmaterialProductBody actual (fun j=>
      nativeRadialBodies (fun (_:H₀) k=>nativeSamplingUnitBall k) (sheet j) (actual j)) := by
  subst actual
  exact MeasurableEquiv.refl _

theorem radialMomentCommonRead_coordinate {k:ℕ} {H₀:Type*} (sheet:Fin k→H₀) (actual old:Fin k→ℕ)
    (selected:actual=fun j=>old j+1) (θ:radialMomentBody old) (j:Fin k) :
    ((radialMomentCommonRead sheet actual old selected θ).val j)=
      cast (congrArg (NativeMarkSource 96) (congrFun selected j).symm) (θ.val j) := by
  subst actual
  rfl

theorem radialMomentCommonRead_law {k:ℕ} {H₀:Type*} (sheet:Fin k→H₀) (actual old:Fin k→ℕ)
    (selected:actual=fun j=>old j+1) :
    let law:=nativeRadialLaws (H:=H₀) (fun _ k=>(volume:Measure (NativeMarkSource 96 k)))
    let K:=materialProductBody actual (fun j=>
      nativeRadialBodies (fun (_:H₀) k=>nativeSamplingUnitBall k) (sheet j) (actual j))
    MeasurePreserving (radialMomentCommonRead sheet actual old selected) (radialMomentHaar old)
      (compactMaterialHaar K (Measure.pi (fun j=>law (sheet j) (actual j)))) := by
  subst actual
  exact MeasurePreserving.id _

/-- Reading the original purchased sheet succession preserves the entire product
measure, including the independent radial interval in each selected sheet. -/
theorem radial_product_law_read {k:ℕ} {H₀:Type*} (sheet:Fin k→H₀) (actual old:Fin k→ℕ)
    (selected:actual=fun j=>old j+1) :
    let law:=nativeRadialLaws (H:=H₀) (fun _ k=>(volume:Measure (NativeMarkSource 96 k)))
    let body:=nativeRadialBodies (H:=H₀) (fun _ k=>nativeSamplingUnitBall k)
    let K:=materialProductBody actual (fun j=>body (sheet j) (actual j))
    ∃read:radialMomentBody old≃ᵐK,MeasurePreserving read (radialMomentHaar old)
      (compactMaterialHaar K (Measure.pi (fun j=>law (sheet j) (actual j)))) := by
  subst actual
  exact ⟨radialMomentCommonRead sheet _ old rfl,radialMomentCommonRead_law sheet _ old rfl⟩

noncomputable def radialMomentStratumLaw {k:ℕ} (arity:Fin k→ℕ)
    (U:Set (radialMomentBody arity)) : Measure U :=
  samplingProbability ((radialMomentHaar arity).comap ((↑):U→radialMomentBody arity))

theorem radialMomentStratumLaw_probability {k:ℕ} (arity:Fin k→ℕ)
    (U:Set (radialMomentBody arity)) (opened:IsOpen U) (positive:0<radialMomentHaar arity U) :
    IsProbabilityMeasure (radialMomentStratumLaw arity U) := by
  let μ:=radialMomentHaar arity
  let fiber:=μ.comap ((↑):U→radialMomentBody arity)
  have on:fiber univ=μ U:=by
    rw [show fiber univ=μ (Subtype.val '' (univ:Set U)) from
      Measure.comap_subtype_coe_apply opened.measurableSet μ univ]
    simp
  have compact:IsCompact (radialMomentBody arity):=isCompact_univ_pi
    (fun j=>nativeRadialBody_compact (nativeSamplingUnitBall_compact (arity j)))
  letI:IsFiniteMeasure μ:=(compactMaterialHaar_spec _ _ compact).1
  letI:IsFiniteMeasure fiber:=⟨by rw [on];exact measure_lt_top μ U⟩
  exact samplingProbability_univ fiber (on.trans_ne positive.ne')

variable (Rᵣ:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
    (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) r xm)
    (Eᵣ:ReachedGaussianPartition Rᵣ)

/-- At one charged site the actual radial cubature and its original Gaussian family
have the same angular law. All observation derivatives keep the selected nodes fixed. -/
theorem ReachedGaussianPartition.unit_radial_moment_slot
    (order:ℕ) (i:↥Eᵣ.labels) (a:Fin (Rᵣ i.val).packet.count)
    (cut:(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:(Rᵣ i.val).packet.PolynomialGaussianBounds (Rᵣ i.val).packet.samplingRadius rate value)
    (arity:Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:(Rᵣ i.val).packet.arity=fun j=>arity j+1)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:Eᵣ.admitsBand Rᵣ order par x h i a) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (degree slots m:ℕ) (cost coord:ℝ)
    (paid:(Rᵣ i.val).packet.FrozenAngularJets (degree+1+m) cost)
    (one:1≤coord)
    (forward:‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖≤coord)
    (rule:RadialFixedMomentPacket arity degree slots) :
    let P:=(Rᵣ i.val).packet
    let read:=radialMomentCommonRead P.sheet P.arity arity selected
    let G:=Eᵣ.gaussian Rᵣ order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (Eᵣ.unitPacket Rᵣ order i a)
    let actual:=originalPositionMenu Q a unit
    let d:=Real.sqrt (h^x)
    let J:=degree+1+m
    let gain:=max 1 (P.density a:ℝ)
    let profile:=2*gain*groundParameterPrice rate value positive ν (physical_band_radius par band).1 test slot J 0
    let fee:=(radialMomentHaar arity).real univ*
      (2*(m.factorial:ℝ)*((J.factorial:ℝ)*profile*(max 1 cost)^J*coord^J)*
        coord^(degree+1)/(degree.factorial:ℝ))
    ∀c∈(Eᵣ.equation Rᵣ i).domain,∀Y:Model,
      let observed:=fun θ:P.commonBody=>iteratedFDeriv ℝ m
        (fun z:Model=>cutTranslatedPacketSlot actual slot (h^par.β) ((θ.val,(d,c)),d⁻¹ • (z-c))) (c+d • Y)
      (h^x)^m*‖rule.atoms.read (fun θ=>observed (read θ))-∫θ,observed θ ∂G.law₀‖≤
        d^m*(fee*P.samplingRadius^(degree+1)*Real.exp (-(rate/2)*‖Y‖^2)) := by
  classical
  intro P read G ν Q unit actual d J gain profile fee c hc Y observed
  have sameLaw:MeasurePreserving read (radialMomentHaar arity) G.law₀ :=
    radialMomentCommonRead_law P.sheet P.arity arity selected
  have coordinate (θ:radialMomentBody arity) :
      radialMomentSheetProjection a (congrFun selected a) θ.val=(read θ).val a :=
    (radialMomentSheet_cast a (congrFun selected a) θ.val).trans
      (radialMomentCommonRead_coordinate P.sheet P.arity arity selected θ a).symm
  let jets:=fun θ:radialMomentBody arity=>observed (read θ)
  rw [←sameLaw.integral_comp' observed]
  change (h^x)^m*‖rule.atoms.read jets-∫θ,jets θ ∂(radialMomentHaar arity)‖≤_
  let density:ℝ:=P.density a
  have gp:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have legal:d∈Ioc (0:ℝ) 1:=⟨dd,admitted.1⟩
  have window:c∈P.window:=(Rᵣ i.val).subset hc
  let response:=groundFixedWidthSlot rate value positive slot (d^ν) d density gain
  obtain ⟨smooth,pricePos,charged⟩:=groundFixedWidthSlot_prices rate value positive
    ν (physical_band_radius par band).1 test slot J d legal density gain gp
  let tail:=Real.exp (-(rate/2)*‖Y‖^2)
  have densityBound:|density|≤gain:=by rw [abs_of_nonneg (P.density a).property];exact le_max_right _ _
  have price (θ:radialMomentBody arity) (t:ℝ) (ht:t∈Icc (0:ℝ) P.samplingRadius) (k:ℕ) (hk:k≤J):
      let mark:=P.sheetPolynomial a 1 (c,(P.original a).offset c+t • (read θ).val a) d
      ‖iteratedFDeriv ℝ k response ((mark.frequency,(mark.damping,(mark.chirp,
        (mark.realCoeff 0,mark.imagCoeff 0)))),Y)‖≤profile*tail:=by
    intro mark
    obtain ⟨floor,size⟩:=early c window a t ht ⟨(read θ).val a,(read θ).property a (mem_univ a)⟩ d
    let marked:PolynomialMark (Fin 1) n (criticalDim n):={mark with weight:=density}
    have member:=normalizedGroundParameter_mem gain rate value marked gp
      (by change |d|≤1;rw [abs_of_pos dd];exact legal.2) densityBound size floor
    exact charged _ member Y k hk
  let marked:=fun θ:radialMomentBody arity=>P.sheetPolynomial a 1
    (c,(P.original a).offset c+P.samplingRadius • (read θ).val a) d
  let offsetJets:=fun θ:radialMomentBody arity=>
    let g:=marked θ
    iteratedFDeriv ℝ m (fun u:Model=>response ((g.frequency,(g.damping,(g.chirp,
      (g.realCoeff 0,g.imagCoeff 0)))),u)) Y
  have cubature:=paid.radial_moment_response rule a (congrFun selected a)
    (fun _ hθ=>hθ) c window d coord one forward backward response smooth Y (profile*tail)
    (mul_nonneg pricePos.le (Real.exp_pos _).le)
    (fun θ t ht k hk=>by simpa only [coordinate] using price θ t ht k hk)
  simp only [coordinate] at cubature
  change ‖rule.atoms.read offsetJets-∫θ,offsetJets θ ∂(radialMomentHaar arity)‖≤_ at cubature
  have step:=Eᵣ.sharedTargets Rᵣ order 0 0
  let row:=step.coefficient Rᵣ Eᵣ order 0 0 i a
  have thick:c∈row.compactCenters:=interior_subset ((step.thick Rᵣ Eᵣ order 0 0 i a) (subset_closure hc))
  have rad:d^ν=h^par.β:=((physical_band_radius par band).2.2 h hp).1
  have equal (θ:radialMomentBody arity) :
      (fun u:Model=>cutTranslatedPacketSlot actual slot (h^par.β) (((read θ).val,(d,c)),u)) =
        fun u:Model=>let g:=marked θ
          response ((g.frequency,(g.damping,(g.chirp,(g.realCoeff 0,g.imagCoeff 0)))),u) := by
    let p:=((read θ).val,(d,c))
    let name:=actual.mark p
    have raw:=((step.coefficient_original_parameters Rᵣ Eᵣ order 0 0 i a).1 (read θ) c thick d).eq_of_nhds
    have wid:name.width=d:=congrArg PolynomialMark.width raw
    have wt₀:(unit.raw p).weight=1:=congrArg PolynomialMark.weight raw
    have wt:name.weight=density:=by
      change (Eᵣ.unitPacket Rᵣ order i a).density p*(unit.raw p).weight=density
      rw [(Eᵣ.unitPacket_cylinder Rᵣ order i a).2,wt₀,mul_one]
    have tuple:(name.frequency,(name.damping,(name.chirp,(name.realCoeff 0,name.imagCoeff 0))))=
        ((marked θ).frequency,((marked θ).damping,((marked θ).chirp,
          ((marked θ).realCoeff 0,(marked θ).imagCoeff 0)))):=by
      exact congrArg (fun g:PolynomialMark (Fin 1) n (criticalDim n)=>
        (g.frequency,(g.damping,(g.chirp,(g.realCoeff 0,g.imagCoeff 0))))) raw
    have parEq:normalizedGroundParameter gain name=
        ((d,density/gain),((marked θ).frequency,((marked θ).damping,((marked θ).chirp,
          ((marked θ).realCoeff 0,(marked θ).imagCoeff 0))))) :=by
      change ((name.width,name.weight/gain),_)=_;rw [wid,wt,tuple]
    funext u
    rw [←rad,ground_parameter_cut_slot actual rate value positive gain gp cut rfl rfl rfl
      test slot (d^ν) p u,parEq]
    rfl
  have move (θ:radialMomentBody arity):jets θ=(d⁻¹)^m • offsetJets θ:=by
    let f:=fun u:Model=>cutTranslatedPacketSlot actual slot (h^par.β) (((read θ).val,(d,c)),u)
    have regular:ContDiff ℝ ∞ f:=(cutTranslatedPacketSlot_regular actual test slot _).comp
      (contDiff_const.prodMk contDiff_id)
    change iteratedFDeriv ℝ m (fun z:Model=>f (d⁻¹ • (z-c))) (c+d • Y)=_
    rw [fixed_center_observer_jet_eq f regular c Y d dd m,show f=_ from equal θ]
  have moveAll:rule.atoms.read jets-∫θ,jets θ ∂(radialMomentHaar arity)=
      (d⁻¹)^m • (rule.atoms.read offsetJets-∫θ,offsetJets θ ∂(radialMomentHaar arity)):=by
    rw [smul_sub]
    congr 1
    · rw [funext move]
      exact rule.atoms.read_smul ((d⁻¹)^m) offsetJets
    · simp only [move,integral_smul]
  have square:d^2=h^x:=Real.sq_sqrt (Real.rpow_nonneg hp.le _)
  rw [moveAll,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr dd.le) _),
    ←mul_assoc,←square,←mul_pow,show d^2*d⁻¹=d from by field_simp [dd.ne'] <;> ring]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg dd.le _)
  exact cubature.trans_eq (by dsimp only [fee];ring)

/-- The four masked Hermitian terms of the original physical pair use the corrected
radial nodes of this center and the full product law of its first Gaussian family. -/
theorem ReachedGaussianPartition.charged_site_radial_moment_error
    (order p:ℕ) (C:ℝ) (i:↥Eᵣ.labels) (a:Fin (Rᵣ i.val).packet.count)
    (cut:(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:(Rᵣ i.val).packet.PolynomialGaussianBounds (Rᵣ i.val).packet.samplingRadius rate value)
    (arity:Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:(Rᵣ i.val).packet.arity=fun j=>arity j+1)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:Eᵣ.admitsBand Rᵣ order par x h i a) (test:Fin n) (u v:Model)
    (degree slots N:ℕ) (cost coord:ℝ) (paid:∀m≤N,(Rᵣ i.val).packet.FrozenAngularJets (degree+1+m) cost)
    (one:1≤coord)
    (forward:‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖≤coord)
    (rule:RadialFixedMomentPacket arity degree slots)
    (w:{t:ℝ//0<t}) (within:Real.sqrt (h^x)≤(w:ℝ))
    (bumps:Eᵣ.PhysicalBumps Rᵣ w) (siteSmall:(site.scale:ℝ)≤1) (space:ℝ) (snn:0≤space) :
    let P:=(Rᵣ i.val).packet
    let read:=radialMomentCommonRead P.sheet P.arity arity selected
    let d:=Real.sqrt (h^x)
    let ν:=2*par.β/x
    let strength:=Eᵣ.actualStrength Rᵣ order p C i a d
    let amplitude:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amplitude*amplitude)
    let μ:=radialMomentHaar arity
    let per:=fun (s:Fin 4)(k:ℕ)=>groundAngularSlotFee rate value positive ν (physical_band_radius par band).1
      test (maskedMomentSlot u v s) degree k (μ.real univ) (max 1 (P.density a:ℝ)) cost coord
    let B:=∑s:Fin 4,2^N*mask*(∑k:Fin (N+1),|per s k.val|)
    ∀c∈(Eᵣ.equation Rᵣ i).domain,∀Y:Model,c+d • Y∈(site.chart (owner i.val)).target →
      let U:=Eᵣ.chargedBandPrimary Rᵣ order p C par band i a d space c
      let e:=site.chart (owner i.val)
      let error:=fun z:Model=>rule.atoms.read (fun θ=>U.chartMean e (read θ) z u v)-
        ∫θ:P.commonBody,U.chartMean e θ z u v ∂(Eᵣ.gaussian Rᵣ order i).law₀
      ∀k≤N,(h^x)^k*‖iteratedFDeriv ℝ k error (c+d • Y)‖≤
        d^k*(space*max 0 (strength c)*B*P.samplingRadius^(degree+1)*Real.exp (-(rate/2)*‖Y‖^2)) := by
  classical
  let P:=(Rᵣ i.val).packet
  let read:=radialMomentCommonRead P.sheet P.arity arity selected
  let μ:=radialMomentHaar arity
  have compactBody:IsCompact (radialMomentBody arity):=isCompact_univ_pi
    (fun j=>nativeRadialBody_compact (nativeSamplingUnitBall_compact (arity j)))
  letI : CompactSpace (radialMomentBody arity):=isCompact_iff_compactSpace.mp compactBody
  letI : IsFiniteMeasure μ:=(compactMaterialHaar_spec _ _ compactBody).1
  have sameLaw:MeasurePreserving read μ (Eᵣ.gaussian Rᵣ order i).law₀ :=
    radialMomentCommonRead_law P.sheet P.arity arity selected
  have keyContinuous:Continuous (fun θ:radialMomentBody arity=>(read θ).val) := by
    apply continuous_pi
    intro j
    have equal:(fun θ:radialMomentBody arity=>(read θ).val j)=
        (fun θ=>radialMomentSheetProjection j (congrFun selected j) θ.val) := by
      funext θ
      exact (radialMomentCommonRead_coordinate P.sheet P.arity arity selected θ j).trans
        (radialMomentSheet_cast j (congrFun selected j) θ.val).symm
    rw [equal]
    exact (radialMomentSheetProjection j (congrFun selected j)).continuous.comp continuous_subtype_val
  have four:=Eᵣ.charged_site_error_of_slot_prices Rᵣ order p C i a rate value positive
    μ rule.atoms read keyContinuous par band hp admitted test u v degree N cost coord
    (by
      dsimp only
      intro c hc Y s k hk
      have slot:=Eᵣ.unit_radial_moment_slot Rᵣ order i a cut rate value positive early arity selected
        par band hp admitted test (maskedMomentSlot u v s) degree slots k cost coord (paid k hk)
        one forward backward rule c hc Y
      dsimp only at slot ⊢
      rw [←sameLaw.integral_comp'] at slot
      exact slot) w within bumps siteSmall space snn
  intro P' read' d ν strength amplitude mask measure per B c hc Y point U e error
  have center:=four c hc Y point
  have integrals (z:Model) :
      (∫θ:radialMomentBody arity,U.chartMean e (read θ) z u v ∂μ)=
        ∫θ:P.commonBody,U.chartMean e θ z u v ∂(Eᵣ.gaussian Rᵣ order i).law₀ :=
    sameLaw.integral_comp' (fun θ=>U.chartMean e θ z u v)
  have identical:error=(fun z:Model=>rule.atoms.read (fun θ=>U.chartMean e (read θ) z u v)-
      ∫θ:radialMomentBody arity,U.chartMean e (read θ) z u v ∂μ):=by
    funext z
    exact congrArg (fun x:ℝ=>rule.atoms.read (fun θ=>U.chartMean e (read θ) z u v)-x) (integrals z).symm
  rw [identical]
  exact center

/-- The actual radial nodes as labels of the elected sheet-product law.
The arity equality changes only how the angular vectors are indexed. -/
def ReachedGaussianPartition.radialSiteMomentAtoms
    (order:ℕ) (i:↥Eᵣ.labels) (arity:Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:(Rᵣ i.val).packet.arity=fun j=>arity j+1) {degree slots:ℕ}
    (packet:RadialFixedMomentPacket arity degree slots) :
    OriginalAngularAtoms (Eᵣ.gaussian Rᵣ order i).law₀ := by
  let P:=(Rᵣ i.val).packet
  let read:=radialMomentCommonRead P.sheet P.arity arity selected
  have same:MeasurePreserving read (radialMomentHaar arity) (Eᵣ.gaussian Rᵣ order i).law₀ :=
    radialMomentCommonRead_law P.sheet P.arity arity selected
  refine ⟨packet.atoms.count,fun l=>read (packet.atoms.point l),packet.atoms.weight,packet.atoms.positive,
    packet.atoms.mass.trans ?_⟩
  change ((radialMomentHaar arity) univ).toReal=(((Eᵣ.gaussian Rᵣ order i).law₀) univ).toReal
  rw [←same.map_eq,Measure.map_apply same.measurable MeasurableSet.univ,Set.preimage_univ]

/-- The finite register of a chosen band embeds into the very product on
which the two-mesh tests were made. The Gaussian menu and the physical
letter read exactly the corrected node in that product. -/
theorem ReachedGaussianPartition.radial_grid_register_keys
    (order:ℕ) (step:Fin 2→{u:ℝ//0<u}) (band:Fin 2)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    {degree slots:ℕ} (d:ℝ)
    (packets:∀t:Fin 2,∀p:Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t),
      RadialFixedMomentPacket (arity p.1) degree slots) :
    let index:=fun (i:↥Eᵣ.labels)=>(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step band))).symm
    let atoms:=fun i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i)
      (packets band ⟨i,index i l⟩)
    let layout:=Σp:(Σi:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step band)))),
      Fin 1×Fin slots
    let key:=fun ℓ:Fin (Fintype.card layout)=>
      let e:layout:=(Fintype.equivFin layout).symm ℓ
      (⟨band,e.1.1,(index e.1.1 e.1.2,e.2.2)⟩:
        Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots)
    Function.Injective key ∧ ∀ℓ:Fin (Fintype.card layout),
      let e:layout:=(Fintype.equivFin layout).symm ℓ
      let i:=e.1.1
      let k:=key ℓ
      let node:radialMomentBody (arity i):=(packets band ⟨i,index i e.1.2⟩).rule.node k.2.2.2
      let P:=(Rᵣ i.val).packet
      let θ:=radialMomentCommonRead P.sheet P.arity (arity i) (selected i) node
      let c:=physicalLatticeSite (step band:ℝ) (index i e.1.2).2.val
      Eᵣ.chargedGridPhaseData Rᵣ order (step band) d atoms ℓ=
        (owner i.val,c,(((Eᵣ.gaussian Rᵣ order i).menu (index i e.1.2).1).mark θ (d,c)).frequency) ∧
      (atoms i e.1.2).weight k.2.2.2=
        (radialMomentHaar (arity i)).real univ*(packets band ⟨i,index i e.1.2⟩).rule.weight k.2.2.2 := by
  classical
  intro index atoms layout key
  constructor
  · let decode: (Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots) →
        Option (Fin (Fintype.card layout)) := fun ⟨t,i,p,j⟩=>by
      by_cases eq:t=band
      · subst t
        exact some (Fintype.equivFin layout ⟨⟨i,Fintype.equivFin _ p⟩,0,j⟩)
      · exact none
    have recover (l:Fin (Fintype.card layout)):decode (key l)=some l:=by
      obtain ⟨⟨⟨i,k⟩,z,a⟩,rfl⟩:=(Fintype.equivFin layout).surjective l
      have hz:z=0:=Subsingleton.elim _ _
      subst z
      simp [decode,key,index]
    intro l m same
    exact Option.some.inj ((recover l).symm.trans ((congrArg decode same).trans (recover m)))
  · intro ℓ e i k node P θ c
    exact ⟨rfl,rfl⟩

#print axioms ReachedGaussianPartition.radial_grid_register_keys


/-- Every observation chart reads the same corrected radial rule at each site.
The original overlap and Gaussian lattice mass pay for the finite spatial sums. -/
theorem ReachedGaussianPartition.radial_site_moment_observer_error
    (order p N J degree slots count:ℕ) (fit:p≤J) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀)
    (rate value mass cost coord:ℝ) (positive:0<rate) (rr:0≤r)
    (counted:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤count)
    (cut:∀i:↥Eᵣ.labels,(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds r rate value)
    (lawMass:∀i:↥Eᵣ.labels,(Eᵣ.gaussian Rᵣ order i).law₀.real univ≤mass)
    (sheetMass:∀i:↥Eᵣ.labels,∀a,((Rᵣ i.val).packet.density a:ℝ)≤mass)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (responses:∀i:↥Eᵣ.labels,∀m≤N,(Rᵣ i.val).packet.FrozenAngularJets (degree+1+m) cost)
    (oneCoord:1≤coord)
    (forward:∀i,‖(nativeMomentEuclidean (fun j=>arity i j+1)).toContinuousLinearMap‖≤coord)
    (backward:∀i,‖(nativeMomentEuclidean (fun j=>arity i j+1)).symm.toContinuousLinearMap‖≤coord)
    (w:{t:ℝ//0<t}) (bumps:Eᵣ.PhysicalBumps Rᵣ w) (siteSmall:(site.scale:ℝ)≤1)
    (step:{s:ℝ//0<s}) (within:Real.sqrt (h₀^x)≤(w:ℝ)) (one:(w:ℝ)≤1)
    (fine:(step:ℝ)≤Real.sqrt (h₀^x)) (admitted:∀i a,Eᵣ.admitsBand Rᵣ order par x h₀ i a)
    (fee:ℕ→ℝ×ℝ) (source:∀i:↥Eᵣ.labels,∀a,∀k≤p,WeightedJetBound (J-k) w (Eᵣ.equation Rᵣ i).domain
      (fun z=>(w:ℝ)^k • (Eᵣ.sharedTargets Rᵣ order C k).densityRead Rᵣ Eᵣ order k C i a z) (fee k).2)
    (floor:∀i:↥Eᵣ.labels,∀a,∀z:(Eᵣ.equation Rᵣ i).domain,
      (1/2:ℝ)≤Eᵣ.actualStrength Rᵣ order p C i a (Real.sqrt (h₀^x)) z.val)
    (packets:∀i:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i step))→
      RadialFixedMomentPacket (arity i) degree slots) :
    let d:=Real.sqrt (h₀^x)
    let δ:{t:ℝ//0<t}:=⟨h₀^x,Real.rpow_pos_of_pos hp _⟩
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
    let lattice:=(exists_original_physical_gaussian_lattice_mass n (rate/2) (half_pos positive)).choose
    let basisFee:=physicalMomentBasisFee degree N rate value (2*par.β/x) amp mass cost coord positive (physical_band_radius par band).1
    let localFee:=physicalDensityPolynomialFee p 0 fee*(‖materialSlotAssembler (n:=n)‖*∑b:Fin n×Fin n,|basisFee b|)
    let total:=(physicalMaterialOverlap (n:=n) M L:ℝ)*(materialTensorPullbackPrice N A*((count:ℝ)*localFee*lattice))
    let prim:=fun i:↥Eᵣ.labels=>Eᵣ.chargedGridPrimary Rᵣ order p C par band i d step
    let atoms:=fun i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets i l)
    ∀o:L,let ob:=site.chart o
      let sampled:=fun z=>∑i:↥Eᵣ.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let grid:=fun z=>∑i:↥Eᵣ.labels,Eᵣ.chargedGridObserverMean Rᵣ order p C par band i d step ob z
      WeightedJetBound N δ (CenteredGaussianMenu.sourceInterior site o) (sampled-grid) (r^(degree+1)*total) := by
  classical
  let atoms:=fun i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets i l)
  refine Eᵣ.observer_moment_price_from_charged_sites Rᵣ order p N J degree count fit C par band hp
    rate value mass cost coord positive rr counted lawMass sheetMass w bumps siteSmall step within one
    fine admitted fee source floor atoms ?_
  dsimp only
  intro i l hc b Y target k hk
  let P:=(Rᵣ i.val).packet
  let read:=radialMomentCommonRead P.sheet P.arity (arity i) (selected i)
  let G:=Eᵣ.gaussian Rᵣ order i
  have same:MeasurePreserving read (radialMomentHaar (arity i)) G.law₀ :=
    radialMomentCommonRead_law P.sheet P.arity (arity i) (selected i)
  have massEq:(radialMomentHaar (arity i)).real univ=G.law₀.real univ := by
    change ((radialMomentHaar (arity i)) univ).toReal=(G.law₀ univ).toReal
    rw [←same.map_eq,Measure.map_apply same.measurable MeasurableSet.univ,Set.preimage_univ]
  let key:=(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i step)).symm l
  let c:=physicalLatticeSite (step:ℝ) key.2.val
  let d:=Real.sqrt (h₀^x)
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have actual:=Eᵣ.charged_site_radial_moment_error Rᵣ order p C i key.1 (cut i) rate value positive
    (by simpa only [(Rᵣ i.val).sample_eq] using early i) (arity i) (selected i)
    par band hp (admitted i key.1) b.1 (nativeSlotBasis n b.1) (nativeSlotBasis n b.2)
    degree slots N cost coord (responses i) oneCoord (forward i) (backward i) (packets i l)
    w within bumps siteSmall (((step:ℝ)/d)^n) (pow_nonneg (div_nonneg step.property.le dd.le) _)
    c hc Y target k hk
  simpa only [(Rᵣ i.val).sample_eq,massEq] using actual

/-- Both physical return components use the same radial atoms and the same charged grid. -/
theorem ReachedGaussianPartition.radial_site_moment_primary_return
    (order p N J degree slots count:ℕ) (fit:p≤J) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀)
    (rate value mass cost coord:ℝ) (positive:0<rate) (rr:0≤r)
    (counted:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤count)
    (cut:∀i:↥Eᵣ.labels,(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds r rate value)
    (lawMass:∀i:↥Eᵣ.labels,(Eᵣ.gaussian Rᵣ order i).law₀.real univ≤mass)
    (sheetMass:∀i:↥Eᵣ.labels,∀a,((Rᵣ i.val).packet.density a:ℝ)≤mass)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (responses:∀i:↥Eᵣ.labels,∀m≤N,(Rᵣ i.val).packet.FrozenAngularJets (degree+1+m) cost)
    (oneCoord:1≤coord)
    (forward:∀i,‖(nativeMomentEuclidean (fun j=>arity i j+1)).toContinuousLinearMap‖≤coord)
    (backward:∀i,‖(nativeMomentEuclidean (fun j=>arity i j+1)).symm.toContinuousLinearMap‖≤coord)
    (w:{t:ℝ//0<t}) (bumps:Eᵣ.PhysicalBumps Rᵣ w) (siteSmall:(site.scale:ℝ)≤1)
    (step:{s:ℝ//0<s}) (within:Real.sqrt (h₀^x)≤(w:ℝ)) (one:(w:ℝ)≤1)
    (fine:(step:ℝ)≤Real.sqrt (h₀^x)) (admitted:∀i a,Eᵣ.admitsBand Rᵣ order par x h₀ i a)
    (fee:ℕ→ℝ×ℝ) (source:∀i:↥Eᵣ.labels,∀a,∀k≤p,WeightedJetBound (J-k) w (Eᵣ.equation Rᵣ i).domain
      (fun z=>(w:ℝ)^k • (Eᵣ.sharedTargets Rᵣ order C k).densityRead Rᵣ Eᵣ order k C i a z) (fee k).2)
    (floor:∀i:↥Eᵣ.labels,∀a,∀z:(Eᵣ.equation Rᵣ i).domain,
      (1/2:ℝ)≤Eᵣ.actualStrength Rᵣ order p C i a (Real.sqrt (h₀^x)) z.val)
    (observed:∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o)
    (angular leftFee rightFee:ℝ)
    (reserve:r^(degree+1)*physicalMomentPairFee site.atlas ⟨site.window,site.closed,site.inside⟩
      p N degree count par rate value mass cost coord positive fee≤angular)
    (transfer:Eᵣ.SitewisePrimaryReturn Rᵣ order p N C par band h₀ (Real.sqrt (h₀^x)) step angular leftFee rightFee)
    (packets:∀i:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i step))→
      RadialFixedMomentPacket (arity i) degree slots) :
    let d:=Real.sqrt (h₀^x)
    let prim:=fun i:↥Eᵣ.labels=>Eᵣ.chargedGridPrimary Rᵣ order p C par band i d step
    let atoms:=fun i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets i l)
    ∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥Eᵣ.labels,chartTensorField ob (Eᵣ.integratedRoomTensor Rᵣ order p C par band i d).val z
      let sampled:=fun z=>∑i:↥Eᵣ.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (Eᵣ.triangleMean Rᵣ order p C d).field)
      ∀z∈site.obs o,∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h₀^x) (leftFee*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h₀^x) (rightFee*(‖u‖*‖v‖))) := by
  classical
  intro d prim atoms
  apply transfer atoms
  intro o ob sampled grid z hz k hk
  have row:=Eᵣ.radial_site_moment_observer_error Rᵣ order p N J degree slots count fit C par band hp rate value mass
    cost coord positive rr counted cut early lawMass sheetMass arity selected responses oneCoord forward backward w bumps siteSmall step within one fine admitted fee source floor packets o
  apply (row.2 k hk z (observed o hz)).trans
  apply le_trans _ reserve
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg rr _)
  change physicalMomentObserverFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N degree count rate value (2*par.β/x)
    mass cost coord positive (physical_band_radius par band).1 fee≤_
  unfold physicalMomentPairFee
  rcases band with h|h <;> subst x
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The two physical grids use the conditioned angular-radial product laws of the
first elected rooms. The positive moment rules retain the actual successful draws. -/
theorem ReachedGaussianPartition.joint_radial_moment_grids [DecidableEq L]
    (w : ℝ) (bumps : Eᵣ.PhysicalBumps Rᵣ w) (widths:∀x,Eᵣ.width x≤16*w)
    (step : Fin 2 → {s:ℝ//0<s}) (degree slots sheets:ℕ) {rejection:ℝ}
    (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count → ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1) (positive:0<rejection)
    (strata:∀i:↥Eᵣ.labels,RadialMomentStrata (arity i) degree slots rejection) :
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Bank:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t) × Fin slots
    let Key:=Σt:Fin 2,Bank t
    let Θ:=fun (a:Key)=>radialMomentBody (arity a.2.1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    (∀i:↥Eᵣ.labels,∃read:radialMomentBody (arity i)≃ᵐ(Rᵣ i.val).packet.commonBody,
      MeasurePreserving read (radialMomentHaar (arity i)) (Eᵣ.gaussian Rᵣ 0 i).law₀) ∧
    ∃ windows:∀a:Key,Set (Θ a),
      (∀a,IsOpen (windows a) ∧ 0 < radialMomentHaar (arity a.2.1) (windows a) ∧
        ENNReal.ofReal rejection≤radialMomentHaar (arity a.2.1) (windows a)) ∧
      (∀a,IsProbabilityMeasure (radialMomentStratumLaw (arity a.2.1) (windows a))) ∧
      ∀(origin:Key→L→Model) (halo:ℝ),0≤halo→halo≤w →
      let centers:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
      let zone:=fun a:Key=>Finset.univ.filter (fun b:Key =>
        _root_.Dist.dist (centers b) (origin a (owner b.2.1.val))≤halo)
      let localBound:=∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n
      let m:=⌈localBound⌉₊
      (∀a,(zone a).card≤m) ∧
      ∀tests:Finset (QuarticStratumTest Key),
      (∀e∈tests,∀j k, e.2 k∈zone (e.2 j)) →
      let law:=fun a:Key=>radialMomentStratumLaw (arity a.2.1) (windows a)
      ∀ (bad:(e:QuarticStratumTest Key)→Set ((j:Fin 4)→↥(windows (e.2 j)))),
        (∀e∈tests,MeasurableSet (bad e)) → ∀ p:ℝ,
        (∀e∈tests,(Measure.pi law).real {outcome|(fun j=>outcome (e.2 j))∈bad e}≤p) →
        Real.exp 1*p*((4*(Fintype.card (Option (Fin 4→Fin 3))*m^4):ℕ)+1:ℝ)<1 →
        ∃packet:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots,
          ∃raw:∀a:Key,↥(windows a),
          (∀a,(packet a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2=(raw a).val) ∧
          ∀e∈tests,(fun j=>raw (e.2 j))∉bad e := by
  classical
  intro Sites Bank Key Θ roomCap
  have grid:=Eᵣ.enlarged_cluster_grid_count Rᵣ
  refine ⟨fun i=>radial_product_law_read (Rᵣ i.val).packet.sheet _ _ (selected i),?_⟩
  choose U lower correct using strata
  let windows (a:Key):Set (Θ a):=U a.2.1 a.2.2.2
  have win (a:Key):IsOpen (windows a) ∧
      0<radialMomentHaar (arity a.2.1) (windows a) ∧
      ENNReal.ofReal rejection≤radialMomentHaar (arity a.2.1) (windows a) := by
    have room:=lower a.2.1 a.2.2.2
    exact ⟨room.1,(ENNReal.ofReal_pos.mpr positive).trans_le room.2,room.2⟩
  let law (a:Key):Measure ↥(windows a):=radialMomentStratumLaw _ (windows a)
  letI prob : ∀a:Key,IsProbabilityMeasure (law a) := fun a=>
    radialMomentStratumLaw_probability _ (windows a) (win a).1 (win a).2.1
  refine ⟨windows,win,prob,?_⟩
  intro origin halo nonneg small centers zone localBound m
  have bound (a:Key):(zone a).card≤m := by
    let row (t:Fin 2):Finset (Bank t):=Finset.univ.filter (fun b:Bank t=>
      _root_.Dist.dist (centers ⟨t,b⟩) (origin a (owner b.1.val))≤halo)
    have equal : zone a = (Finset.univ:Finset (Fin 2)).sigma row := by
      ext z
      rcases z with ⟨t,b⟩
      simp [zone,row]
    have count (t:Fin 2) : ((row t).card:ℝ)≤
        ((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n :=
      grid w bumps widths sheets slots sheetBound (step t) (origin a) halo nonneg small
    apply Nat.cast_le.mp (α:=ℝ)
    calc
      _ = ∑t:Fin 2,((row t).card:ℝ) := by simp only [equal,Finset.card_sigma,Nat.cast_sum]
      _ ≤ localBound := Finset.sum_le_sum (fun t _=>count t)
      _ ≤ (m:ℝ) := Nat.le_ceil _
  refine ⟨bound,?_⟩
  intro tests within laws bad meas p marginal numeric
  obtain ⟨x, avoids⟩:=quartic_stratum_joint_avoidance (fun a:Key=>↥(windows a)) law
    tests zone within m bound bad meas p marginal numeric
  have solve (t:Fin 2) (v:Sites t):∃Q:RadialFixedMomentPacket (arity v.1) degree slots,
      Q.rule.node=(fun j=>(x ⟨t,⟨v.1,v.2,j⟩⟩).val) :=
    correct v.1 _ (fun j=>(x ⟨t,⟨v.1,v.2,j⟩⟩).property)
  choose packet points using solve
  refine ⟨packet,x,?_,avoids⟩
  rintro ⟨t,i,l,j⟩
  exact congrFun (points t ⟨i,l⟩) j

#print axioms ReachedGaussianPartition.joint_radial_moment_grids
#print axioms ReachedGaussianPartition.unit_radial_moment_slot
#print axioms ReachedGaussianPartition.charged_site_radial_moment_error
#print axioms ReachedGaussianPartition.radial_site_moment_observer_error
#print axioms ReachedGaussianPartition.radial_site_moment_primary_return

/-- The enlarged cluster and the two physical meshes share one amplitude ceiling.
The spatial packing and all rounded incidence counts are paid before choosing
any of the grid points. -/
theorem exists_quartic_cluster_sampling_entry {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (c:ℝ) (dv roomCap sheets slots:ℕ) (span ordinary mixed:ℝ≥0)
    (gap:12*(n:ℝ)*(par.β+par.β+par.β)<min (par.η-par.β) (c*par.η-2*(dv:ℝ)*par.β)) :
    let e:=blockExponent stage
    ∃ entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry→
      let halo:=(span:ℝ)*h^(e/2-par.β)
      let w:=33*h^(e/2-e/640)/128
      let exponent:=fun t:Fin 2=>if t=0 then e else e+2*par.β
      let step:=fun t:Fin 2=>Real.sqrt (h^(exponent t))*h^par.β
      let localBound:=∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/step t)+5)^n
      let m:=⌈localBound⌉₊
      let p:=(ordinary:ℝ)*h^(par.η-par.β)+(mixed:ℝ)*h^(c*par.η-2*(dv:ℝ)*par.β)
      0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧ Real.exp 1*p*
        ((4*(Fintype.card (Option (Fin 4→Fin 3))*m^4):ℕ)+1:ℝ)<1 := by
  intro e
  let tags:ℕ:=roomCap*sheets*slots
  let shapes:ℕ:=Fintype.card (Option (Fin 4→Fin 3))
  let C:ℝ≥0:=2*(tags:ℝ≥0)*(2*span+5)^n+1
  let dependenceBound:ℝ≥0:=4*shapes*C ^ 4
  let weight:ℝ≥0:=⟨Real.exp 1,(Real.exp_pos _).le⟩
  obtain ⟨cap,pos,small,paid⟩:=exists_sampling_power_cap par c dv gap (weight*ordinary) (weight*mixed) dependenceBound
  have gain:0<e/640-par.β:=by
    have bounds:=par.fine_width
    have ep:=blockExponent_pos stage
    dsimp only [e]
    linarith only [bounds,ep]
  let flight:=fixedSourceThreshold (128*(span:ℝ)) (e/640-par.β) 33
  have bought:=fixedSourceThreshold_spec (show 0≤128*(span:ℝ) by positivity) gain (by norm_num:(0:ℝ)<33)
  refine ⟨min cap flight,lt_min pos bought.1,(min_le_left _ _).trans small.le,?_⟩
  intro h hp under halo w exponent step localBound m p
  have h1:h≤1 := (under.trans (min_le_left _ _)).trans small.le
  have first:=bought.2.2 h 1 hp (under.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl
    (128*(span:ℝ)) (by positivity) le_rfl
  have absorb:h^(e/640-par.β)*(128*(span:ℝ))≤33:=by simpa only [mul_one,one_mul,pow_one] using first
  have splitPower : h^(e/2-par.β)=h^(e/640-par.β)*h^(e/2-e/640):=by
    rw [←Real.rpow_add hp];congr 1;ring
  have haloSmall:halo≤w:=by
    dsimp only [halo,w]
    rw [splitPower]
    nlinarith only [mul_le_mul_of_nonneg_right absorb (Real.rpow_nonneg hp.le (e/2-e/640))]
  have stepEq(t:Fin 2):step t=h^(exponent t/2+par.β):=by
    dsimp only [step]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le,←Real.rpow_add hp]
    congr 1
    ring
  have stepPos(t:Fin 2):0<step t:=by rw [stepEq];exact Real.rpow_pos_of_pos hp _
  let A:=h^(-(par.β+par.β+par.β))
  have Aone:1≤A:=by
    simpa only [A,Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h1
      (show -(par.β+par.β+par.β)≤0 by linarith only [par.beta_pos])
  have ratio (t:Fin 2):halo/step t≤(span:ℝ)*A:=by
    rw [stepEq]
    change (span:ℝ)*h^(e/2-par.β)/h^(exponent t/2+par.β)≤_
    rw [mul_div_assoc,←Real.rpow_sub hp]
    apply mul_le_mul_of_nonneg_left _ span.property
    apply Real.rpow_le_rpow_of_exponent_ge hp h1
    by_cases ht:t=0 <;> dsimp only [exponent] <;> simp only [ht,if_true,if_false] <;> linarith only [par.beta_pos]
  have sNN(t:Fin 2):0≤2*(halo/step t)+5:=by
    have hp₀:0≤halo:=mul_nonneg span.property (Real.rpow_nonneg hp.le _)
    have hs : 0 < step t := stepPos t
    positivity
  have size:localBound≤2*(tags:ℝ)*(2*(span:ℝ)+5)^n*A^n:=by
    calc
      _ ≤ ∑ _t:Fin 2,(tags:ℝ)*((2*(span:ℝ)+5)*A)^n := Finset.sum_le_sum (by
        intro t _
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg tags)
        apply pow_le_pow_left₀ (sNN t) _ n
        nlinarith only [ratio t,Aone])
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow];ring
  have localNN:0≤localBound:=Finset.sum_nonneg (fun t _=>mul_nonneg (Nat.cast_nonneg tags) (pow_nonneg (sNN t) n))
  have An:1≤A^n:=one_le_pow₀ Aone
  have integer:(m:ℝ)≤(C:ℝ)*A^n:=by
    have upper: (m:ℝ)<localBound+1:=Nat.ceil_lt_add_one localNN
    dsimp only [C]
    push_cast
    linarith only [upper.le,size,An]
  have coarse:(A^n)^4≤(A^n)^12:=pow_le_pow_right₀ An (by norm_num)
  have power:(A^n)^12=h^(-(12*(n:ℝ)*(par.β+par.β+par.β))):=by
    dsimp only [A]
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le];congr 1;push_cast;ring
  have neighbor:((4*(shapes*m^4):ℕ):ℝ)≤(dependenceBound:ℝ)*h^(-(12*(n:ℝ)*(par.β+par.β+par.β))):=by
    have lift:=pow_le_pow_left₀ (Nat.cast_nonneg m) integer 4
    rw [mul_pow] at lift
    rw [←power]
    dsimp only [dependenceBound]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left
      (lift.trans (mul_le_mul_of_nonneg_left coarse (pow_nonneg C.property _)))
      (show 0≤4*(shapes:ℝ) by positivity)]
  refine ⟨mul_nonneg span.property (Real.rpow_nonneg hp.le _),haloSmall,stepPos,?_⟩
  have nonneg:0≤p:=add_nonneg (mul_nonneg ordinary.property (Real.rpow_nonneg hp.le _))
    (mul_nonneg mixed.property (Real.rpow_nonneg hp.le _))
  have reserve:=paid h hp (under.trans (min_le_left _ _))
  have spend : Real.exp 1*p*(1+(dependenceBound:ℝ)*h^(-(12*(n:ℝ)*(par.β+par.β+par.β))))≤1/4:=by
    calc
      _ = (((weight*ordinary:ℝ≥0):ℝ)*h^(par.η-par.β)+
          ((weight*mixed:ℝ≥0):ℝ)*h^(c*par.η-2*(dv:ℝ)*par.β))*
          (1+(dependenceBound:ℝ)*h^(-(12*(n:ℝ)*(par.β+par.β+par.β)))) := by
        dsimp only [p,weight]; push_cast; ring
      _ ≤ 1/4 := reserve
  apply lt_of_le_of_lt _ (by norm_num:(1/4:ℝ)<1)
  refine (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le nonneg)).trans spend
  simpa only [add_comm] using add_le_add_right neighbor 1

/-- On the distinguished coordinates, undoing the normalization of the
chosen strata recovers precisely the restriction of the original product law. -/
theorem raw_stratum_product_measure {I:Type*} [Fintype I]
    (X:I→Type*) [∀i,MeasurableSpace (X i)] (μ:∀i,Measure (X i)) [∀i,IsFiniteMeasure (μ i)]
    (U:∀i,Set (X i)) (meas:∀i,MeasurableSet (U i)) (positive:∀i,0<μ i (U i)) :
    let fiber:=fun i=>(μ i).comap ((↑):U i→X i)
    let law:=fun i=>samplingProbability (fiber i)
    let read:((i:I)→↥(U i))→((i:I)→X i):=fun x i=>(x i).val
    (∏i,μ i (U i)) • (Measure.pi law).map read =
      (Measure.pi μ).restrict (Set.univ.pi U) := by
  classical
  intro fiber law read
  have total (i:I):fiber i univ=μ i (U i) := by
    rw [show fiber i univ=μ i (Subtype.val '' (univ:Set (U i))) from
      Measure.comap_subtype_coe_apply (meas i) (μ i) univ]
    simp
  letI (i:I):IsFiniteMeasure (fiber i):=⟨(total i).trans_lt (measure_lt_top (μ i) (U i))⟩
  letI (i:I):IsProbabilityMeasure (law i):=samplingProbability_univ (fiber i) ((total i).trans_ne (positive i).ne')
  have hread:Measurable read:=measurable_pi_lambda _ (fun i=>measurable_subtype_coe.comp (measurable_pi_apply i))
  rw [Measure.restrict_pi_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hread (MeasurableSet.univ_pi hs)]
  have pre:read ⁻¹' (Set.univ.pi s)=Set.univ.pi (fun i=>((↑):U i→X i) ⁻¹' s i) := rfl
  rw [pre,Measure.pi_pi,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change μ i (U i)*(((fiber i univ)⁻¹ • fiber i) (((↑):U i→X i) ⁻¹' s i))=_
  rw [Measure.smul_apply,smul_eq_mul,total i,←mul_assoc,ENNReal.mul_inv_cancel (positive i).ne'
    (measure_ne_top _ _),one_mul,Measure.restrict_apply (hs i)]
  simpa only [fiber,Subtype.range_coe] using (MeasurableEmbedding.subtype_coe (meas i)).comap_preimage (μ i) (s i)

/-- A stratum intersected with a bad section can lose its full mass once per
distinguished coordinate. Dependence between the angular and radial entries
of any single sampled point is allowed. -/
theorem raw_stratum_rectangle_bound {I:Type*} [Fintype I] (X:I→Type*) [∀i,MeasurableSpace (X i)]
    (μ:∀i,Measure (X i)) [∀i,IsFiniteMeasure (μ i)] (U:∀i,Set (X i))
    (meas:∀i,MeasurableSet (U i)) (reserve:ℝ≥0) (rp:0<reserve)
    (floor:∀i,(reserve:ℝ≥0∞)≤μ i (U i)) (A:Set ((i:I)→X i)) (ha:MeasurableSet A) :
    let law:=fun i=>samplingProbability ((μ i).comap ((↑):U i→X i))
    let read:((i:I)→↥(U i))→((i:I)→X i):=fun x i=>(x i).val
    (Measure.pi law).real (read ⁻¹' A) ≤ (Measure.pi μ).real A/(reserve:ℝ)^Fintype.card I := by
  classical
  intro law read
  have hr:(0:ℝ≥0∞)<reserve:=by exact_mod_cast rp
  have hp (i:I):0<μ i (U i):=hr.trans_le (floor i)
  have eqn:=raw_stratum_product_measure X μ U meas hp
  have hread:Measurable read:=measurable_pi_lambda _ (fun i=>measurable_subtype_coe.comp (measurable_pi_apply i))
  have price:(reserve:ℝ≥0∞)^Fintype.card I*(Measure.pi law) (read ⁻¹' A) ≤ (Measure.pi μ) A := by
    have counted:(reserve:ℝ≥0∞)^Fintype.card I ≤∏i,μ i (U i) := by
      simpa only [Finset.prod_const,Finset.card_univ] using
        (Finset.prod_le_prod (s:=Finset.univ) (fun i _=>floor i))
    calc
      _ ≤ (∏i,μ i (U i))*(Measure.pi law) (read ⁻¹' A) := mul_le_mul_of_nonneg_right counted zero_le
      _ = ((∏i,μ i (U i)) • (Measure.pi law).map read) A := by
        rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hread ha]
      _ = ((Measure.pi μ).restrict (Set.univ.pi U)) A := congrArg (fun ν:Measure ((i:I)→X i)=>ν A) eqn
      _ ≤ (Measure.pi μ) A := by rw [Measure.restrict_apply ha]; exact measure_mono inter_subset_left
  have realPrice:=ENNReal.toReal_mono (measure_ne_top (Measure.pi μ) A) price
  rw [le_div_iff₀ (pow_pos (by exact_mod_cast rp) _)]
  simpa only [MeasureTheory.measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,mul_comm]
    using realPrice

/-- Integrate over every untouched original stratum. Only the nominated raw
coordinates enter the section estimate, also when several tree leaves use one draw. -/
theorem joint_sampled_section_bound {Key:Type*} [Fintype Key]
    (X:Key→Type*) [∀i,MeasurableSpace (X i)] (law:∀i,Measure (X i)) [∀i,IsProbabilityMeasure (law i)]
    (S:Finset Key) [DecidablePred (·∈S)] (bad:Set ((i:Key)→X i)) (meas:MeasurableSet bad) (price:ℝ≥0)
    (bound:let e:=MeasurableEquiv.piEquivPiSubtypeProd X (·∈S)
      ∀y:(i:{j:Key//j∉S})→X i.val,(Measure.pi (fun i:↥S=>law i.val)).real
        {x | e.symm (x,y)∈bad} ≤ (price:ℝ)) :
    (Measure.pi law).real bad≤price := by
  classical
  let e:=MeasurableEquiv.piEquivPiSubtypeProd X (·∈S)
  let inner:=Measure.pi (fun i:↥S=>law i.val)
  let outer:=Measure.pi (fun i:{j:Key//j∉S}=>law i.val)
  let event:=e.symm ⁻¹' bad
  have eventMeas:MeasurableSet event:=e.symm.measurable meas
  have map:MeasurePreserving e (Measure.pi law) (inner.prod outer):=
    measurePreserving_piEquivPiSubtypeProd law (·∈S)
  have pair:(Measure.pi law) bad=(inner.prod outer) event:=by
    rw [←map.map_eq,Measure.map_apply e.measurable eventMeas]
    congr 1
    ext x
    simp only [event,Set.mem_preimage,e.symm_apply_apply]
  have priceBound:(Measure.pi law) bad≤(price:ℝ≥0∞):=by
    rw [pair,Measure.prod_apply_symm eventMeas]
    calc
      _ ≤ ∫⁻ _y, (price:ℝ≥0∞) ∂outer := lintegral_mono (fun y=>by
        have cost:=ENNReal.ofReal_le_ofReal (bound y)
        rwa [ofReal_measureReal,ENNReal.ofReal_coe_nnreal] at cost)
      _ = _ := by simp [outer]
  simpa only [measureReal_def,ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top priceBound

end FixedSiteMomentPacket
end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
