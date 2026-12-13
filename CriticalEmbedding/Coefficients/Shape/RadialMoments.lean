import CriticalEmbedding.Coefficients.Shape.ChargedMesh
import CriticalEmbedding.Coefficients.Shape.FixedSiteMoments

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
variable (Rᵣ:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
    (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) r xm)
    (Eᵣ:ReachedGaussianPartition Rᵣ)

/-- Pay an ordinary or a mixed test from its unconditioned physical section
bound. The remaining nodes retain their actual independent stratum laws. -/
theorem actual_raw_strata_sections {Key:Type*} [Fintype Key] (X:Key→Type*) [∀i,MeasurableSpace (X i)]
    (μ:∀i,Measure (X i)) [∀i,IsFiniteMeasure (μ i)] (U:∀i,Set (X i))
    (meas:∀i,MeasurableSet (U i)) (reserve:ℝ≥0) (rp:0<reserve)
    (floor:∀i,(reserve:ℝ≥0∞)≤μ i (U i)) (S:Finset Key) [DecidablePred (·∈S)]
    (B:Set ((i:Key)→X i)) (badMeas:MeasurableSet B) (price:ℝ≥0)
    (sections:let e:=MeasurableEquiv.piEquivPiSubtypeProd X (·∈S)
      ∀y:(i:{j:Key//j∉S})→↥(U i.val), (Measure.pi (fun i:↥S=>μ i.val)).real
        {x | e.symm (x,fun i=>(y i).val)∈B}≤price) :
    let law:=fun i=>samplingProbability ((μ i).comap ((↑):U i→X i))
    (Measure.pi law).real {x|(fun i=>(x i).val)∈B}≤(price:ℝ)/(reserve:ℝ)^S.card := by
  classical
  intro law
  let fiber (i:Key):=(μ i).comap ((↑):U i→X i)
  have total (i:Key):fiber i univ=μ i (U i) := by
    rw [show fiber i univ=μ i (Subtype.val '' (univ:Set (U i))) from
      Measure.comap_subtype_coe_apply (meas i) (μ i) univ]
    simp
  letI (i:Key):IsFiniteMeasure (fiber i):=⟨(total i).trans_lt (measure_lt_top (μ i) (U i))⟩
  have hr:(0:ℝ≥0∞)<reserve:=by exact_mod_cast rp
  letI (i:Key):IsProbabilityMeasure (law i):=samplingProbability_univ (fiber i)
    ((total i).trans_ne ((hr.trans_le (floor i)).ne'))
  let e:=MeasurableEquiv.piEquivPiSubtypeProd X (·∈S)
  let eU:=MeasurableEquiv.piEquivPiSubtypeProd (fun i=>↥(U i)) (·∈S)
  let read:((i:Key)→↥(U i))→((i:Key)→X i):=fun x i=>(x i).val
  have hread:Measurable read:=measurable_pi_lambda _ (fun i=>measurable_subtype_coe.comp (measurable_pi_apply i))
  have bound := joint_sampled_section_bound (fun i=>↥(U i)) law S (read ⁻¹' B)
    (hread badMeas) (price/reserve^S.card)
  apply bound
  intro y
  let test:Set ((i:↥S)→X i.val):={x | e.symm (x,fun i=>(y i).val)∈B}
  have testMeas:MeasurableSet test:=(e.symm.measurable.comp (measurable_id.prodMk measurable_const)) badMeas
  have fromRaw:=raw_stratum_rectangle_bound (fun i:↥S=>X i.val) (fun i=>μ i.val)
    (fun i=>U i.val) (fun i=>meas i.val) reserve rp (fun i=>floor i.val) test testMeas
  have rule:(fun x:(i:↥S)→↥(U i.val)=>read (eU.symm (x,y))) =
      (fun x=>(e.symm (fun i=>(x i).val,fun i=>(y i).val))) := by
    funext x j
    by_cases hj:j∈S <;> simp [read,eU,e,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,hj]
  change (Measure.pi (fun i:↥S=>law i.val)).real ((fun x=>read (eU.symm (x,y))) ⁻¹' B)≤_
  rw [rule]
  simpa only [NNReal.coe_div,NNReal.coe_pow,Fintype.card_coe] using
    fromRaw.trans (div_le_div_of_nonneg_right (sections y) (pow_nonneg reserve.property _))

/-- The two independent radii lie in the augmented first-purchase intervals.
The full degree of the determinant removes all tail variables from its top
coefficient, and the fastest wavelength factor cancels before taking powers. -/
theorem genuine_radial_pair_remez {k n i j:ℕ} (Q:MvPolynomial (Fin (k+2)) ℝ)
    (degree:Q.totalDegree≤n) (top:j+i=n) (dim:0<n) {h η ρ a r κ gain:ℝ}
    (hp:0<h) (scale:0<ρ) (positive:0<a) (small:a≤r)
    (floor:0<κ) (nonneg:0≤gain)
    (coefficient:κ*ρ^n*h^(η/2)≤
      |((CriticalEmbedding.NewBatch07.Sublevel.partialEvalBivariate Q (RingHom.id ℝ)
        (0:Fin k→ℝ)).coeff j).coeff i|) (tail:Fin k→ℝ) :
    let α:=fun t:ℝ=>1+a*(t+1/2)
    let ν:Measure ℝ:=volume.restrict nativeRadialInterval
    let C:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    let t:=gain*ρ^n*h^η
    (ν.prod ν) {z:ℝ×ℝ| |MvPolynomial.eval (Fin.cons (α z.2) (Fin.cons (α z.1) tail)) Q|≤t} ≤
      ENNReal.ofReal (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ)))) := by
  classical
  intro α ν C t
  let R:=1+r
  let u:=(((2*n:ℕ):ℝ)⁻¹)
  let mass:=volume.prod (volume:Measure ℝ)
  let box:=nativeRadialInterval ×ˢ nativeRadialInterval
  let F:=fun z:ℝ×ℝ=>MvPolynomial.eval (Fin.cons z.2 (Fin.cons z.1 tail)) Q
  let event: Set (ℝ×ℝ):={z|z∈Icc (-R) R ×ˢ Icc (-R) R ∧ |F z|≤t}
  have rPos:0<R:=by dsimp [R];linarith
  have coeffPos:0<κ*ρ^n*h^(η/2):=mul_pos (mul_pos floor (pow_pos scale _)) (Real.rpow_pos_of_pos hp _)
  have tnn:0≤t:=mul_nonneg (mul_nonneg nonneg (pow_nonneg scale.le _)) (Real.rpow_nonneg hp.le _)
  have broad:=CriticalEmbedding.NewBatch07.Sublevel.volume_partialEvalBivariate_sublevel_le_uniform
    Q degree top dim rPos rPos coeffPos coefficient tail t tnn
  have cpos:0<C:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant_pos n rPos rPos
  have factor:(C/(κ*ρ^n*h^(η/2)))^u*t^u=(C*gain/κ)^u*h^(η/(4*(n:ℝ))):=by
    have split:h^η=h^(η/2)*h^(η/2):=by rw [←Real.rpow_add hp];congr 1;ring
    rw [←Real.mul_rpow (div_nonneg cpos.le coeffPos.le) tnn]
    have ratio:C/(κ*ρ^n*h^(η/2))*t=(C*gain/κ)*h^(η/2):=by
      dsimp only [t]
      rw [split]
      field_simp [floor.ne',(pow_pos scale n).ne',(Real.rpow_pos_of_pos hp (η/2)).ne']
      <;> ring
    rw [ratio,Real.mul_rpow (div_nonneg (mul_nonneg cpos.le nonneg) floor.le) (Real.rpow_nonneg hp.le _),
      ←Real.rpow_mul hp.le]
    congr 2
    dsimp [u]
    push_cast
    field_simp [(by exact_mod_cast dim.ne':(n:ℝ)≠0)]
    <;> ring
  have bound:mass event≤ENNReal.ofReal ((C*gain/κ)^u*h^(η/(4*(n:ℝ)))):=by
    change mass event≤_
    simpa only [←factor] using broad
  let shift:ℝ×ℝ:=(1+a/2,1+a/2)
  let move:=fun t:ℝ×ℝ=>shift+a • t
  have value(z:ℝ×ℝ):move z=(α z.1,α z.2):=by apply Prod.ext <;> change 1+a/2+a*_=1+a*(_+1/2) <;> ring
  have hF:Continuous F:=by
    let P:=CriticalEmbedding.NewBatch07.Sublevel.partialEvalBivariate Q (RingHom.id ℝ) tail
    exact (CriticalEmbedding.NewBatch07.Sublevel.continuous_bivariatePolynomialEval P).congr
      (fun z=>CriticalEmbedding.NewBatch07.Sublevel.eval_partialEvalBivariate Q (RingHom.id ℝ) tail z.1 z.2)
  have me:MeasurableSet event:=(measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_le hF.abs.measurable measurable_const)
  have moveMeas:Measurable move:=by dsimp [move];fun_prop
  have reg : (mass.restrict box).map move≤(ENNReal.ofReal (a⁻¹^2)) • mass:=by
    have price:=CriticalEmbedding.NewBatch07.Sublevel.map_restrict_withDensity_affine_le mass box
      (fun _=>1) (1:ℝ≥0) (by exact Filter.Eventually.of_forall (fun _=>by simp)) shift positive.ne'
    have dimension:Module.finrank ℝ (ℝ×ℝ)=2:=by simp
    simpa [move,dimension,abs_of_pos (inv_pos.mpr (pow_pos positive 2)),inv_pow] using price
  let smallSet:Set (ℝ×ℝ):={z| |F (move z)|≤t}
  have ms:MeasurableSet smallSet:=measurableSet_le (hF.abs.measurable.comp moveMeas) measurable_const
  have range (b:ℝ) (hb:b∈nativeRadialInterval):α b∈Icc (-R) R:=by
    have lower:=hb.1
    have upper:=hb.2
    change -(1/2:ℝ)≤b at lower
    change b≤(1/2:ℝ) at upper
    dsimp only [R,α]
    constructor <;> nlinarith only [small,positive,mul_le_mul_of_nonneg_left lower positive.le,
      mul_le_mul_of_nonneg_left upper positive.le]
  have same:smallSet∩box=(move ⁻¹' event)∩box:=by
    ext z
    constructor
    · intro hz
      exact ⟨⟨by rw [value];exact ⟨range _ hz.2.1,range _ hz.2.2⟩,hz.1⟩,hz.2⟩
    · intro hz
      exact ⟨hz.1.2,hz.2⟩
  have recast:{z:ℝ×ℝ| |MvPolynomial.eval (Fin.cons (α z.2) (Fin.cons (α z.1) tail)) Q|≤t}=smallSet:=by
    ext z; change _ ↔ |F (move z)|≤t;rw [value]
  change _≤_
  rw [recast,show ν.prod ν=mass.restrict box from Measure.prod_restrict _ _ _ _,
    Measure.restrict_apply ms,same,←Measure.restrict_apply (moveMeas me),←Measure.map_apply moveMeas me]
  calc
    _ ≤ ((ENNReal.ofReal (a⁻¹^2)) • mass) event := reg event
    _ ≤ ENNReal.ofReal (a⁻¹^2) * ENNReal.ofReal ((C*gain/κ)^u*h^(η/(4*(n:ℝ)))) :=
      mul_le_mul_right bound _
    _ = _ := by rw [←ENNReal.ofReal_mul (sq_nonneg _)];congr 1;ring

/-- The radial test in the actual registered material determinant has the same
bound for every fixed interference covector. The two surviving letter coefficients
may have distinct wavelengths and signs. -/
theorem registered_radial_determinant_price {I V S:Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j:S ≃ₗ[ℝ] SymmetricSquare V) (β:I→StrongDual ℝ V) (rows:I→S)
    (two:2≤Fintype.card I) (u v shift:StrongDual ℝ V) (c₁ c₂:ℝ)
    {h η ρ a r κ gain:ℝ} (hp:0<h) (scale:0<ρ) (positive:0<a) (small:a≤r)
    (floor:0<κ) (nonneg:0≤gain) (first:ρ≤|c₁|) (second:ρ≤|c₂|) :
    let n:=Fintype.card I
    let p:=fun ξ=>(nativeRegisteredPencilMatrix j β rows ξ).det
    2*κ*h^(η/2)≤|(fderiv ℝ (fderiv ℝ p) u v) v| →
    let α:=fun t:ℝ=>1+a*(t+1/2)
    let law:Measure ℝ:=volume.restrict nativeRadialInterval
    let C:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    (law.prod law) {z:ℝ×ℝ | |p (shift+(α z.1*c₁) • u+(α z.2*c₂) • v)|≤gain*ρ^n*h^η} ≤
      ENNReal.ofReal (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ)))) := by
  classical
  intro n p hessian α law C
  let mat:=nativeRegisteredPencilMatrix j β rows
  let Q:=nativeRadialDetPolynomial (c₁ • mat u) (c₂ • mat v) (mat shift)
  have nz:c₁≠0:=abs_pos.mp (scale.trans_le first)
  obtain ⟨degree,read,top⟩:=nativeRegisteredPencilMatrix_two_radii j β rows two u v shift c₁ c₂ nz
  have coeff:κ*ρ^n*h^(η/2)≤
      |((CriticalEmbedding.NewBatch07.Sublevel.partialEvalBivariate Q (RingHom.id ℝ)
        (0:Fin 1→ℝ)).coeff 2).coeff (n-2)| := by
    rw [top (0:Fin 1→ℝ),abs_mul,abs_mul,abs_div,abs_pow,abs_pow]
    rw [show |(2:ℝ)|=2 by norm_num]
    have products:ρ^n≤|c₁| ^ (n-2)*|c₂| ^ 2:=by
      calc
        _ = ρ^(n-2)*ρ^2 := by rw [←pow_add,Nat.sub_add_cancel two]
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ scale.le first _) (pow_le_pow_left₀ scale.le second _)
          (sq_nonneg _) (pow_nonneg (abs_nonneg _) _)
    have lower:κ*h^(η/2)≤|(fderiv ℝ (fderiv ℝ p) u v) v|/2:=by linarith only [hessian]
    calc
      _ = ρ^n*(κ*h^(η/2)) := by ring
      _ ≤ _ := mul_le_mul products lower (mul_nonneg floor.le (Real.rpow_nonneg hp.le _))
        (mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _))
  have test:=genuine_radial_pair_remez (n:=n) (i:=n-2) (j:=2) Q degree
    (by omega) (by omega) hp scale positive small floor nonneg coeff (fun _:Fin 1=>1)
  have eval (x y:ℝ):MvPolynomial.eval (Fin.cons y (Fin.cons x (fun _:Fin 1=>1))) Q=
      p (shift+(x*c₁) • u+(y*c₂) • v):=by
    convert read x y using 2
    funext a
    fin_cases a <;> rfl
  simpa only [eval] using test

/-- Choose the exponent from the determinant calibration, then the augmented
Haar layouts. The same exponent and first amplitude ceiling pay the finite
local graph after the true number of nodes and first-mean costs are inserted. -/
theorem calibrated_joint_radial_stage_entry {Test BIdx F₁:Type*}
    [Fintype Test] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {codim₁:ℕ} (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal:Module.Basis BIdx ℝ F₁)
    (base:BufferedScalarAtlas L n M) (geometry:MixedPriceGeometry base)
    (stage grade sheets arityCap:ℕ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (dimension:Test→ℕ) (exponent:Test→{s:ℝ//0<s}) (required:ℝ) :
    let early:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal base geometry stage grade rates
      (calibratedSpatialMomentGaussianSeedCosts costs base geometry stage grade 1 1 dimension exponent 1 1 1 1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    ∃degree>0,required<((degree+1:ℕ):ℝ)*early.β ∧ ∃slots>0,∃reserve>0,∃velocity>0,
      (∀k≤sheets,∀arity:Fin k→ℕ,(∀j,arity j≤arityCap)→RadialMomentStrata arity degree slots reserve ∧
       Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt slots≤velocity) ∧
      ∀(order:ℕ) (source position speed mass intensity shape frequency span:ℝ≥0)
        (fraction:{s:ℝ//0<s}) (oneDraw twoDraw:Test→ℝ≥0),
      let charged:=originalFirstMeanSeedCosts costs order source position speed
      let raw:=calibratedSpatialMomentGaussianSeedCosts charged base geometry stage grade
        (physicalMaterialOverlap (n:=n) M L*sheets) slots dimension exponent mass intensity shape frequency
      let par:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal base geometry stage grade rates raw
      par=early ∧ ∃cap>0,cap≤pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=codim₁)
        tensor dual normal base geometry stage grade rates raw fraction ∧ cap≤1 ∧
        ∀h:ℝ,0<h→h≤cap→∀j:Test,
        let e:=blockExponent stage
        let halo:=(span:ℝ)*h^(e/2-par.β)
        let w:=33*h^(e/2-e/640)/128
        let x:=fun t:Fin 2=>if t=0 then e else e+2*par.β
        let step:=fun t:Fin 2=>Real.sqrt (h^(x t))*h^par.β
        let m:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/step t)+5)^n⌉₊
        let p:=(oneDraw j:ℝ)/reserve*h^(par.η-par.β)+(twoDraw j:ℝ)/reserve^2*
          h^((exponent j:ℝ)*par.η-2*(dimension j:ℝ)*par.β)
        0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧ Real.exp 1*p*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*m^4):ℕ)+1:ℝ)<1 := by
  classical
  intro early roomCap
  obtain ⟨degree,positive,enough,same⟩:=original_calibrated_moment_degree_before_count
    (Key₁:=ℕ⊕ℕ) (codim₁:=codim₁) tensor dual normal base geometry stage grade rates costs dimension exponent required
  obtain ⟨slots,slotsPos,reserve,room,velocity,velocityPos,layouts⟩:=
    finite_radial_moment_layouts sheets arityCap degree
  refine ⟨degree,positive,enough,slots,slotsPos,reserve,room,velocity,velocityPos,layouts,?_⟩
  intro order source position speed mass intensity shape frequency span fraction oneDraw twoDraw charged raw par
  let count:=physicalMaterialOverlap (n:=n) M L*sheets
  let baseCap:=pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=codim₁)
    tensor dual normal base geometry stage grade rates raw fraction
  have bp:=pricedGridAmplitudeCap_spec (κ:=ℕ⊕ℕ) (q:=codim₁)
    tensor dual normal base geometry stage grade rates raw fraction
  have gap:=original_calibrated_spatial_moment_window (Key₁:=ℕ⊕ℕ) (codim₁:=codim₁)
    tensor dual normal base geometry stage grade rates charged count slots dimension exponent mass intensity shape frequency
  let denom:ℝ≥0:=⟨reserve,room.le⟩
  choose entry hEntry small spend using fun j:Test=>
    exists_quartic_cluster_sampling_entry par (exponent j) (dimension j) roomCap sheets slots
      span (oneDraw j/denom) (twoDraw j/denom^2) (gap.2.2.2.2 j)
  obtain ⟨joint,jpos,below⟩:=positive_floor_on_finset entry hEntry Finset.univ
  refine ⟨same order count slots source position speed mass intensity shape frequency,
    min baseCap (min 1 joint),lt_min bp.1 (lt_min one_pos jpos),min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),?_⟩
  intro h hp within j
  simpa only [NNReal.coe_div,NNReal.coe_pow,denom] using
    spend j h hp (((within.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (below j (Finset.mem_univ j)))

theorem calibrated_joint_radial_cell_entry {Test BIdx F₁:Type*}
    [Fintype Test] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {codim₁:ℕ} (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal:Module.Basis BIdx ℝ F₁)
    (base:BufferedScalarAtlas L n M) (geometry:MixedPriceGeometry base)
    (stage grade sheets arityCap:ℕ) (inverse:Fin 3→MixedInverseRates) (kernel:Fin 3→MaterialGridKernelCosts)
    (costs:NativeGridSeedCosts)
    (dimension:Test→ℕ) (exponent:Test→{s:ℝ//0<s}) (required:ℝ) :
    let rates:=fun i=>MaterialGridKernelCosts.rates normal (inverse i)
    let spectral:=commonMaterialSpectralFraction (fun i=>(kernel i).spectralFraction tensor dual normal (inverse i))
    let early:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal base geometry stage grade rates
      (calibratedSpatialMomentGaussianSeedCosts costs base geometry stage grade 1 1 dimension exponent 1 1 1 1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    ∃degree>0,required<((degree+1:ℕ):ℝ)*early.β ∧ ∃slots>0,∃reserve>0,∃velocity>0,
      (∀k≤sheets,∀arity:Fin k→ℕ,(∀j,arity j≤arityCap)→RadialMomentStrata arity degree slots reserve ∧
       Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt slots≤velocity) ∧
      ∀(order:ℕ) (source position speed mass intensity shape frequency span:ℝ≥0)
        (fraction:{s:ℝ//0<s}) (oneDraw twoDraw:Test→ℝ≥0),
      let charged:=originalFirstMeanSeedCosts costs order source position speed
      let raw:=calibratedSpatialMomentGaussianSeedCosts charged base geometry stage grade
        (physicalMaterialOverlap (n:=n) M L*sheets) slots dimension exponent mass intensity shape frequency
      let par:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal base geometry stage grade rates raw
      par=early ∧ ∃cap>0,cap≤pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=codim₁)
        tensor dual normal base geometry stage grade rates raw fraction ∧ cap≤1 ∧
        ∀h:ℝ,∀hp:0<h,h≤cap→
        OriginalChargedRadialMeshAt base geometry par spectral (commonMaterialDeterminantPrice raw.determinant) h hp ∧
        ∀j:Test,
        let e:=blockExponent stage
        let halo:=(span:ℝ)*h^(e/2-par.β)
        let w:=33*h^(e/2-e/640)/128
        let x:=fun t:Fin 2=>if t=0 then e else e+2*par.β
        let step:=fun t:Fin 2=>Real.sqrt (h^(x t))*h^par.β
        let m:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/step t)+5)^n⌉₊
        let p:=(oneDraw j:ℝ)/reserve*h^(par.η-par.β)+(twoDraw j:ℝ)/reserve^2*
          h^((exponent j:ℝ)*par.η-2*(dimension j:ℝ)*par.β)
        0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧ Real.exp 1*p*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*m^4):ℕ)+1:ℝ)<1 := by
  classical
  intro rates spectral early roomCap
  obtain ⟨degree,hd,enough,slots,hs,reserve,hr,velocity,hv,layout,buy⟩:=
    calibrated_joint_radial_stage_entry (tensor:=tensor) (codim₁:=codim₁) dual normal base geometry
      stage grade sheets arityCap rates costs dimension exponent required
  refine ⟨degree,hd,enough,slots,hs,reserve,hr,velocity,hv,layout,?_⟩
  intro order source position speed mass intensity shape frequency span fraction oneDraw twoDraw charged raw par
  obtain ⟨same,joint,positive,rawCap,one,use⟩:=
    buy order source position speed mass intensity shape frequency span fraction oneDraw twoDraw
  obtain ⟨entry,ep,_,mesh⟩:=exists_original_charged_radial_mesh_entry base geometry par spectral
    (commonMaterialDeterminantPrice raw.determinant)
  refine ⟨same,min joint entry,lt_min positive ep,(min_le_left _ _).trans rawCap,(min_le_left _ _).trans one,?_⟩
  intro h hp bounded
  exact ⟨mesh h hp (bounded.trans (min_le_right _ _)),use h hp (bounded.trans (min_le_left _ _))⟩

/-- Buy the calibrated radial cell tests at the same first installed amplitude.
Only the zeroth request is capped. Every later exit budget with the same zeroth
entry keeps this amplitude, including the budgets of the installed quartic. -/
theorem calibrated_initial_joint_radial_cells {Test BIdx F₁:Type*}
    [Fintype Test] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {codim₁:ℕ} (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal:Module.Basis BIdx ℝ F₁)
    (base:BufferedScalarAtlas L n M) (geometry:MixedPriceGeometry base)
    (grade sheets arityCap:ℕ) (inverse:Fin 3→MixedInverseRates) (kernel:Fin 3→MaterialGridKernelCosts)
    (costs:NativeGridSeedCosts)
    (dimension:Test→ℕ) (exponent:Test→{s:ℝ//0<s}) (required:ℝ) :
    let rates:=fun i=>MaterialGridKernelCosts.rates normal (inverse i)
    let spectral:=commonMaterialSpectralFraction (fun i=>(kernel i).spectralFraction tensor dual normal (inverse i))
    let early:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal base geometry 0 grade rates
      (calibratedSpatialMomentGaussianSeedCosts costs base geometry 0 grade 1 1 dimension exponent 1 1 1 1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    ∃degree>0,required<((degree+1:ℕ):ℝ)*early.β ∧ ∃slots>0,∃reserve>0,∃velocity>0,
      (∀k≤sheets,∀arity:Fin k→ℕ,(∀j,arity j≤arityCap)→RadialMomentStrata arity degree slots reserve ∧
       Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt slots≤velocity) ∧
      ∀(order:ℕ) (source position speed mass intensity shape frequency span:ℝ≥0)
        (fraction:{s:ℝ//0<s}) (oneDraw twoDraw:Test→ℝ≥0),
      let charged:=originalFirstMeanSeedCosts costs order source position speed
      let raw:=calibratedSpatialMomentGaussianSeedCosts charged base geometry 0 grade
        (physicalMaterialOverlap (n:=n) M L*sheets) slots dimension exponent mass intensity shape frequency
      let par:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal base geometry 0 grade rates raw
      par=early ∧ ∃cap>0,cap≤pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=codim₁)
        tensor dual normal base geometry 0 grade rates raw fraction ∧ cap≤1 ∧
        ∀(blocks:PhysicalTransferBlocks base) (request:ℕ→ℝ), (∀k,0<request k) →
        ∀(mc guard:ℝ),(0<mc)→∀hg:0<guard,
        let ask:=fun k:ℕ=>if k=0 then min (request 0) cap else request k
        let initial:=weightInitialAllowance ask mc
        let h₀:=installedQuarticAmplitude base blocks initial guard hg
        0<h₀ ∧ h₀≤request 0 ∧ h₀≤cap ∧
        (∀k:ℕ,k≠0→ask k=request k) ∧
        (∀budget:ℕ→ℝ,budget 0=initial 0→installedQuarticAmplitude base blocks budget guard hg=h₀) ∧
        ∀h:ℝ,∀hp:0<h,h≤h₀→
        OriginalChargedRadialMeshAt base geometry par spectral (commonMaterialDeterminantPrice raw.determinant) h hp ∧
        ∀j:Test,
        let e:=blockExponent 0
        let halo:=(span:ℝ)*h^(e/2-par.β)
        let w:=33*h^(e/2-e/640)/128
        let x:=fun t:Fin 2=>if t=0 then e else e+2*par.β
        let step:=fun t:Fin 2=>Real.sqrt (h^(x t))*h^par.β
        let m:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/step t)+5)^n⌉₊
        let p:=(oneDraw j:ℝ)/reserve*h^(par.η-par.β)+(twoDraw j:ℝ)/reserve^2*
          h^((exponent j:ℝ)*par.η-2*(dimension j:ℝ)*par.β)
        0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧ Real.exp 1*p*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*m^4):ℕ)+1:ℝ)<1 := by
  classical
  intro rates spectral early roomCap
  obtain ⟨degree,hd,enough,slots,hs,reserve,hr,velocity,hv,layout,buy⟩:=
    calibrated_joint_radial_cell_entry (tensor:=tensor) (codim₁:=codim₁) dual normal base geometry
      0 grade sheets arityCap inverse kernel costs dimension exponent required
  refine ⟨degree,hd,enough,slots,hs,reserve,hr,velocity,hv,layout,?_⟩
  intro order source position speed mass intensity shape frequency span fraction oneDraw twoDraw charged raw par
  obtain ⟨same,cap,cp,capGrid,capOne,receipts⟩:=
    buy order source position speed mass intensity shape frequency span fraction oneDraw twoDraw
  refine ⟨same,cap,cp,capGrid,capOne,?_⟩
  intro blocks request positive mc guard mcPos hg ask initial h₀
  have askPos:∀k,0<ask k:=by
    intro k
    by_cases first:k=0
    · simpa [ask,first] using lt_min (positive 0) cp
    · simpa [ask,first] using positive k
  have first:=installedQuarticAmplitude_spec base blocks initial (weightInitialAllowance_pos askPos mcPos) guard hg
  have below:h₀≤initial 0:=
    first.2.2.trans ((finiteExitCap_le_uniform base blocks initial guard hg 0).trans
      (physicalUniformThreshold_spec base blocks.block initial guard hg (weightInitialAllowance_pos askPos mcPos) 0).2.2.1)
  have firstRequest:initial 0≤ask 0:=min_le_left _ _
  have ceiling:h₀≤min (request 0) cap:=by simpa only [ask,if_pos rfl] using below.trans firstRequest
  refine ⟨first.1,ceiling.trans (min_le_left _ _),ceiling.trans (min_le_right _ _),?_,?_,?_⟩
  · intro k hk
    simp only [ask,if_neg hk]
  · intro budget equal
    exact installedQuarticAmplitude_initial_congr base blocks budget initial guard hg equal
  · intro h hp paid
    exact receipts h hp ((paid.trans ceiling).trans (min_le_right _ _))

/-- Split the nominal mixed event on the original angular pair. On the
good angular section the two true radial coordinates have their independent
unit interval laws. Only this unconditioned computation uses that product. -/
theorem registered_mixed_angular_radial_bound {X Y I V S:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j:S ≃ₗ[ℝ] SymmetricSquare V) (β:I→StrongDual ℝ V) (rows:I→S)
    (two:2≤Fintype.card I) (u:X→StrongDual ℝ V) (v:Y→StrongDual ℝ V)
    (shift:StrongDual ℝ V) (c₁ c₂:ℝ) {h η ρ a r κ gain:ℝ} (hp:0<h)
    (scale:0<ρ) (positive:0<a) (small:a≤r) (floor:0<κ) (nonneg:0≤gain)
    (first:ρ≤|c₁|) (second:ρ≤|c₂|) (angularPrice:ℝ≥0∞) :
    let n:=Fintype.card I
    let p:=fun ξ=>(nativeRegisteredPencilMatrix j β rows ξ).det
    let weak:Set (X×Y):={z | |(fderiv ℝ (fderiv ℝ p) (u z.1) (v z.2)) (v z.2)| < 2*κ*h^(η/2)}
    let α:=fun t:ℝ=>1+a*(t+1/2)
    let radial:Measure ℝ:=volume.restrict nativeRadialInterval
    let event:Set ((X×Y)×(ℝ×ℝ)):= {z | |p (shift + (α z.2.1*c₁) • u z.1.1 +
        (α z.2.2*c₂) • v z.1.2)|≤gain*ρ^n*h^η}
    let C:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    MeasurableSet weak→MeasurableSet event→(∀ᵐ x ∂μ,ν (Prod.mk x ⁻¹' weak)≤angularPrice) →
    ((μ.prod ν).prod (radial.prod radial)) event ≤ μ univ*angularPrice+
      ((μ univ)*(ν univ))*ENNReal.ofReal
        (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ)))) := by
  classical
  intro n p weak α radial event C weakMeas eventMeas irregular
  letI : IsProbabilityMeasure radial:=⟨by
    change volume.restrict nativeRadialInterval univ=1
    rw [Measure.restrict_apply_univ,nativeRadialInterval_mass]⟩
  let spectral:=ENNReal.ofReal (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ))))
  let firstEvent:=weak ×ˢ (univ:Set (ℝ×ℝ))
  let secondEvent:=event∩(Prod.fst ⁻¹' weak)ᶜ
  have cover:event⊆firstEvent∪secondEvent:=by
    intro z hz
    by_cases thin:z.1∈weak
    · exact Or.inl ⟨thin,Set.mem_univ _⟩
    · exact Or.inr ⟨hz,thin⟩
  have one:((μ.prod ν).prod (radial.prod radial)) firstEvent ≤ μ univ*angularPrice:=by
    dsimp only [firstEvent]
    rw [Measure.prod_prod,measure_univ,mul_one,Measure.prod_apply weakMeas]
    calc
      _ ≤ ∫⁻ _x,angularPrice ∂μ := lintegral_mono_ae irregular
      _ = _ := by simp [mul_comm]
  have twoPrice:((μ.prod ν).prod (radial.prod radial)) secondEvent ≤ ((μ univ)*(ν univ))*spectral:=by
    rw [Measure.prod_apply (eventMeas.inter (measurable_fst weakMeas).compl)]
    calc
      _ ≤ ∫⁻ _z,spectral ∂(μ.prod ν) := by
        apply lintegral_mono
        intro z
        by_cases thin:z∈weak
        · have none:Prod.mk z ⁻¹' secondEvent=∅:=by
            apply Set.eq_empty_iff_forall_notMem.mpr
            exact fun _ hz=>hz.2 thin
          simp only [none,measure_empty,zero_le]
        · have hessian:2*κ*h^(η/2)≤|(fderiv ℝ (fderiv ℝ p) (u z.1) (v z.2)) (v z.2)|:=le_of_not_gt thin
          have sub:Prod.mk z ⁻¹' secondEvent⊆Prod.mk z ⁻¹' event:=fun _ hz=>hz.1
          exact (measure_mono sub).trans
            (registered_radial_determinant_price j β rows two (u z.1) (v z.2) shift c₁ c₂ hp
              scale positive small floor nonneg first second hessian)
      _ = _ := by simp [Measure.prod_apply, mul_comm]
  exact (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add one twoPrice))

/-- Two named sheets from two distinct raw labels carry two independent
radial coordinates even when those labels belong to a common moment rule.
The exact unnormalised directional Haar masses are retained. -/
theorem native_radial_pair_read {k l:ℕ}
    (μ:Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure]
    (ν:Measure (NativeMarkSource 96 l)) [ν.IsAddHaarMeasure]
    (K:Set (NativeMarkSource 96 k)) (L₁:Set (NativeMarkSource 96 l))
    (kc:IsCompact K) (lc:IsCompact L₁) :
    let oldX:=μ.restrict K
    let oldY:=ν.restrict L₁
    let radial:Measure ℝ:=volume.restrict nativeRadialInterval
    let input:Measure (nativeRadialBody K × nativeRadialBody L₁):=
      (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)).prod
        (compactMaterialHaar (nativeRadialBody L₁) (nativeRadialLaw ν))
    MeasurePreserving (fun z:nativeRadialBody K×nativeRadialBody L₁=>
      let x:=nativeRadialSourceSplit k z.1.val
      let y:=nativeRadialSourceSplit l z.2.val
      ((x.1,y.1),(x.2,y.2))) input ((oldX.prod oldY).prod (radial.prod radial)) := by
  intro oldX oldY radial input
  letI hx : IsFiniteMeasure oldX:=⟨by change μ.restrict K univ<∞;rw [Measure.restrict_apply_univ];exact kc.measure_lt_top⟩
  letI hy : IsFiniteMeasure oldY:=⟨by change ν.restrict L₁ univ<∞;rw [Measure.restrict_apply_univ];exact lc.measure_lt_top⟩
  letI hr : IsProbabilityMeasure radial:=⟨by
    change volume.restrict nativeRadialInterval univ=1
    rw [Measure.restrict_apply_univ,nativeRadialInterval_mass]⟩
  letI:=nativeRadialLaw_haar μ
  letI:=nativeRadialLaw_haar ν
  letI:= (compactMaterialHaar_spec _ (nativeRadialLaw μ) (nativeRadialBody_compact kc)).1
  letI:= (compactMaterialHaar_spec _ (nativeRadialLaw ν) (nativeRadialBody_compact lc)).1
  have px:MeasurePreserving (fun z:nativeRadialBody K=>nativeRadialSourceSplit k z.val)
      (compactMaterialHaar _ (nativeRadialLaw μ)) (oldX.prod radial):=
    ⟨(nativeRadialSourceSplit k).continuous.measurable.comp measurable_subtype_coe,nativeRadialLaw_joint μ K kc⟩
  have py:MeasurePreserving (fun z:nativeRadialBody L₁=>nativeRadialSourceSplit l z.val)
      (compactMaterialHaar _ (nativeRadialLaw ν)) (oldY.prod radial):=
    ⟨(nativeRadialSourceSplit l).continuous.measurable.comp measurable_subtype_coe,nativeRadialLaw_joint ν L₁ lc⟩
  have sw:MeasurePreserving Prod.swap (radial.prod oldY) (oldY.prod radial):=Measure.measurePreserving_swap
  have x1:=measurePreserving_prodAssoc oldX radial (oldY.prod radial)
  have x2:=(MeasurePreserving.id oldX).prod
    ((measurePreserving_prodAssoc radial oldY radial).symm MeasurableEquiv.prodAssoc)
  have x3:=(MeasurePreserving.id oldX).prod (sw.prod (MeasurePreserving.id radial))
  have x4:=(MeasurePreserving.id oldX).prod (measurePreserving_prodAssoc oldY radial radial)
  have x5:=(measurePreserving_prodAssoc oldX oldY (radial.prod radial)).symm MeasurableEquiv.prodAssoc
  exact x5.comp (x4.comp (x3.comp (x2.comp (x1.comp (px.prod py)))))

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
private theorem native_hessian_quadratic_scale {V W:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (Q:QuadraticForm ℝ V) (chart:(ℝ×W)→ₗ[ℝ]V) (s:ℝ) :
    homogeneousCoefficientNorm ((s • Q).comp chart)=|s| * homogeneousCoefficientNorm (Q.comp chart) := by
  let B:=(homogeneousCoordinateEquiv W).symm.toLinearEquiv.toLinearMap
  have q : ((s • Q).comp chart).comp B=s • ((Q.comp chart).comp B) := by
    ext z
    rfl
  change ‖quadraticCoefficientFunctional (((s • Q).comp chart).comp B)‖=
    |s| * ‖quadraticCoefficientFunctional ((Q.comp chart).comp B)‖
  rw [q]
  change ‖quadraticCoefficientLinearMap _ (s • _)‖=_
  rw [map_smul,norm_smul,Real.norm_eq_abs] <;> rfl

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- The registered determinant pays for both true augmented sheets. The
directional estimate uses the second sheet's original quadratic sublevel
law. Interference and the signs of the two labels stay arbitrary. -/
theorem native_registered_mixed_sheet_price {V W S I:Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {k l:ℕ} (μ:Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure]
    (ν:Measure (NativeMarkSource 96 l)) [ν.IsAddHaarMeasure]
    (K:Set (NativeMarkSource 96 k)) (L₁:Set (NativeMarkSource 96 l)) (kc:IsCompact K) (lc:IsCompact L₁)
    (j:S≃ₗ[ℝ]SymmetricSquare V) (basis:I→StrongDual ℝ V) (rows:I→S) (two:2≤Fintype.card I)
    (u:NativeMarkSource 96 k→StrongDual ℝ V) (v:NativeMarkSource 96 l→StrongDual ℝ V)
    (hu:Measurable u) (hv:Measurable v) (chart:(ℝ×W)≃L[ℝ]StrongDual ℝ V)
    (shift:StrongDual ℝ V) (c₁ c₂:ℝ) {h η ρ a r κ gain:ℝ} (hp:0<h)
    (scale:0<ρ) (positive:0<a) (small:a≤r) (floor:0<κ) (nonneg:0≤gain)
    (first:ρ≤|c₁|) (second:ρ≤|c₂|) {C ε:ℝ} {order:ℕ} (tested:h^(η/2)<ε)
    (quadratics:∀Q:QuadraticForm ℝ (StrongDual ℝ V),homogeneousCoefficientNorm (Q.comp chart.toLinearMap)=1 →
      ∀t:ℝ,0<t→t<ε→ν {y∈L₁ | |Q (v y)|≤t} ≤
        ENNReal.ofReal ((a^finrank ℝ (NativeMarkSource 96 l))⁻¹)*ENNReal.ofReal (C*t^((order:ℝ)⁻¹))) :
    let p:=fun ξ=>(nativeRegisteredPencilMatrix j basis rows ξ).det
    (∀x∈K,2*κ≤homogeneousCoefficientNorm
      ((LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ p) (u x)).toLinearMap₁₂).comp chart.toLinearMap)) →
    let α:=fun t:ℝ=>1+a*(t+1/2)
    let law₁:=compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)
    let law₂:=compactMaterialHaar (nativeRadialBody L₁) (nativeRadialLaw ν)
    let C₁:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant
      (Fintype.card I) (1+r) (1+r)
    (law₁.prod law₂) {z:nativeRadialBody K×nativeRadialBody L₁ |
      let x:=nativeRadialSourceSplit k z.1.val
      let y:=nativeRadialSourceSplit l z.2.val
      |p (shift+(α x.2*c₁) • u x.1+(α y.2*c₂) • v y.1)|≤gain*ρ^(Fintype.card I)*h^η} ≤
      μ K*(ENNReal.ofReal ((a^finrank ℝ (NativeMarkSource 96 l))⁻¹)*
          ENNReal.ofReal (C*(h^(η/2))^((order:ℝ)⁻¹)))+
      (μ K*ν L₁)*ENNReal.ofReal (a⁻¹^2*(C₁*gain/κ)^(((2*Fintype.card I:ℕ):ℝ)⁻¹)*
        h^(η/(4*(Fintype.card I:ℝ)))) := by
  classical
  intro p normed α law₁ law₂ C₁
  let X:=NativeMarkSource 96 k
  let Y:=NativeMarkSource 96 l
  let weak:Set (X×Y):={z | |(fderiv ℝ (fderiv ℝ p) (u z.1) (v z.2)) (v z.2)|<2*κ*h^(η/2)}
  let event:Set ((X×Y)×(ℝ×ℝ)):={z | |p (shift+(α z.2.1*c₁) • u z.1.1+
      (α z.2.2*c₂) • v z.1.2)|≤gain*ρ^(Fintype.card I)*h^η}
  let angularFee:=ENNReal.ofReal ((a^finrank ℝ Y)⁻¹)*ENNReal.ofReal (C*(h^(η/2))^((order:ℝ)⁻¹))
  have sm:ContDiff ℝ ∞ p:=by
    dsimp [p,nativeRegisteredPencilMatrix,Matrix.det_apply']
    simp only [coordinatePencilOperator_apply,mixedStressCovector,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    fun_prop
  have hes:Continuous (fderiv ℝ (fderiv ℝ p)):=
    ((sm.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuous
  have weakMeas:MeasurableSet weak:=by
    apply measurableSet_lt _ measurable_const
    let Cov₁:=StrongDual ℝ V
    have read:Continuous (fun z:((Cov₁→L[ℝ]Cov₁→L[ℝ]ℝ)×Cov₁)=>(z.1 z.2) z.2):=
      (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
    exact (read.measurable.comp ((hes.measurable.comp (hu.comp measurable_fst)).prodMk
      (hv.comp measurable_snd))).abs
  have eventMeas:MeasurableSet event:=by
    apply measurableSet_le _ measurable_const
    apply Measurable.abs
    apply sm.continuous.measurable.comp
    dsimp [α]
    fun_prop
  have conditioned:∀ᵐ x ∂μ.restrict K,ν.restrict L₁ (Prod.mk x ⁻¹' weak)≤angularFee:=by
    filter_upwards [ae_restrict_mem kc.measurableSet] with x hx
    let Q:QuadraticForm ℝ (StrongDual ℝ V):=LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ p) (u x)).toLinearMap₁₂
    let normQ:=homogeneousCoefficientNorm (Q.comp chart.toLinearMap)
    have above:2*κ≤normQ:=normed x hx
    have normPos:0<normQ:=(mul_pos (by norm_num) floor).trans_le above
    have normalized:homogeneousCoefficientNorm ((normQ⁻¹ • Q).comp chart.toLinearMap)=1:=by
      rw [native_hessian_quadratic_scale,abs_of_pos (inv_pos.mpr normPos)]
      exact inv_mul_cancel₀ normPos.ne'
    have smallEvent: (Prod.mk x ⁻¹' weak)∩L₁ ⊆ {y∈L₁ | |(normQ⁻¹ • Q) (v y)|≤h^(η/2)}:=by
      rintro y ⟨inside,hL⟩
      refine ⟨hL,?_⟩
      have vsmall:|Q (v y)|<2*κ*h^(η/2):=inside
      change |normQ⁻¹*Q (v y)|≤_
      rw [abs_mul,abs_of_pos (inv_pos.mpr normPos),←div_eq_inv_mul]
      exact (div_le_iff₀ normPos).mpr
        (by nlinarith only [vsmall.le,mul_le_mul_of_nonneg_right above (Real.rpow_nonneg hp.le (η/2))])
    rw [Measure.restrict_apply ((measurable_const.prodMk measurable_id) weakMeas)]
    exact (measure_mono smallEvent).trans (quadratics _ normalized _ (Real.rpow_pos_of_pos hp _) tested)
  letI : IsFiniteMeasure (μ.restrict K):=⟨by rw [Measure.restrict_apply_univ];exact kc.measure_lt_top⟩
  letI : IsFiniteMeasure (ν.restrict L₁):=⟨by rw [Measure.restrict_apply_univ];exact lc.measure_lt_top⟩
  let radial:Measure ℝ:=volume.restrict nativeRadialInterval
  have total:=registered_mixed_angular_radial_bound (μ.restrict K) (ν.restrict L₁)
    j basis rows two u v shift c₁ c₂ hp scale positive small floor nonneg first second angularFee
    weakMeas eventMeas conditioned
  let read:=fun z:nativeRadialBody K×nativeRadialBody L₁=>
    let x:=nativeRadialSourceSplit k z.1.val
    let y:=nativeRadialSourceSplit l z.2.val
    ((x.1,y.1),(x.2,y.2))
  have pres:=native_radial_pair_read μ ν K L₁ kc lc
  change (law₁.prod law₂) (read ⁻¹' event)≤_
  rw [←Measure.map_apply pres.measurable eventMeas,pres.map_eq]
  simpa only [Measure.restrict_apply_univ] using total

/-- Both raw angular losses are paid on the original radius `r*h^β₀`.
The first arm carries the dimension of the unaugmented sheet, and the
second carries the two true radial Jacobians. -/
theorem mixed_radial_sublevel_power {m n dim dv:ℕ} (order:0<m) (spatial:0<n)
    (covered:dim≤dv) (dimension:0<dv) {h r β₀ η A B c:ℝ}
    (hp:0<h) (small:h≤1) (rp:0<r) (beta:0≤β₀) (eta:0≤η)
    (first:0≤A) (second:0≤B) (angular:c≤1/(2*(m:ℝ))) (radial:c≤1/(4*(n:ℝ))) :
    let a:=r*h^β₀
    (a^dim)⁻¹*A*(h^(η/2))^((m:ℝ)⁻¹) + a⁻¹^2*B*h^(η/(4*(n:ℝ))) ≤
      ((r^dim)⁻¹*A+r⁻¹^2*B)*h^(c*η-2*(dv:ℝ)*β₀) := by
  intro a
  let exponent:=c*η-2*(dv:ℝ)*β₀
  have id (k:ℕ) (s:ℝ) : (a^k)⁻¹*h^s=(r^k)⁻¹*h^(s-(k:ℝ)*β₀):=by
    dsimp only [a]
    rw [mul_pow,mul_inv_rev,←Real.rpow_mul_natCast hp.le,←Real.rpow_neg hp.le,
      show s-(k:ℝ)*β₀= -(β₀*(k:ℝ))+s by ring,Real.rpow_add hp]
    ring
  have d:((dim:ℝ)*β₀)≤2*(dv:ℝ)*β₀:=mul_le_mul_of_nonneg_right
    (by have hcast:(dim:ℝ)≤dv:=by exact_mod_cast covered
        linarith [show (0:ℝ)≤dv by positivity]) beta
  have two:(2:ℝ)*β₀≤2*(dv:ℝ)*β₀:=mul_le_mul_of_nonneg_right
    (by have hcast:(1:ℝ)≤dv:=by exact_mod_cast dimension
        linarith) beta
  have aexp:exponent≤(η/2)*(m:ℝ)⁻¹-(dim:ℝ)*β₀:=by
    have e:=mul_le_mul_of_nonneg_right angular eta
    have rearrange:1/(2*(m:ℝ))*η=(η/2)*(m:ℝ)⁻¹:=by simp only [div_eq_mul_inv,mul_inv_rev,one_mul];ring
    rw [rearrange] at e
    dsimp only [exponent]
    linarith only [e,d]
  have bexp:exponent≤η/(4*(n:ℝ))-2*β₀:=by
    have e:=mul_le_mul_of_nonneg_right radial eta
    dsimp only [exponent]
    rw [show 1/(4*(n:ℝ))*η=η/(4*(n:ℝ)) by ring] at e
    linarith only [e,two]
  rw [add_mul]
  apply add_le_add
  · calc
      _ = ((r^dim)⁻¹*A)*h^((η/2)*(m:ℝ)⁻¹-(dim:ℝ)*β₀) := by
        rw [←Real.rpow_mul hp.le,show (a^dim)⁻¹*A*h^((η/2)*(m:ℝ)⁻¹)=
          A*((a^dim)⁻¹*h^((η/2)*(m:ℝ)⁻¹)) by ring,id];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small aexp)
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg rp.le _)) first)
  · calc
      _ = (r⁻¹^2*B)*h^(η/(4*(n:ℝ))-2*β₀) := by
        rw [←inv_pow,show (a^2)⁻¹*B*h^(η/(4*(n:ℝ)))=B*((a^2)⁻¹*h^(η/(4*(n:ℝ)))) by ring,id]
        norm_num only [Nat.cast_ofNat]
        rw [inv_pow];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small bexp)
        (mul_nonneg (sq_nonneg _) second)

/-- Read a fixed sheet of a full augmented moment node. Its angular and
radial labels are projected together. Other sheet masses are left visible. -/
def radialMomentSheet {k:ℕ} (arity:Fin k→ℕ) (j:Fin k) :
    radialMomentBody arity→nativeRadialBody (nativeSamplingUnitBall (arity j)) :=
  materialSheetKey (fun l=>arity l+1) (fun l=>nativeRadialBody (nativeSamplingUnitBall (arity l))) j

noncomputable def radialOtherSheetMass {k:ℕ} (arity:Fin k→ℕ) (j:Fin k):ℝ≥0∞:=
  ∏l∈Finset.univ.erase j,nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity l)))
    (nativeRadialBody (nativeSamplingUnitBall (arity l)))

theorem radialMomentSheet_law {k:ℕ} (arity:Fin k→ℕ) (j:Fin k) :
    let K:=nativeSamplingUnitBall (arity j)
    let μ:Measure (NativeMarkSource 96 (arity j)):=volume
    (radialMomentHaar arity).map (radialMomentSheet arity j)=
      radialOtherSheetMass arity j • compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ) := by
  intro K μ
  let law:=fun i:Fin k=>nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity i)))
  letI (i:Fin k):(law i).IsAddHaarMeasure:=nativeRadialLaw_haar volume
  exact materialProduct_marginal (fun i=>arity i+1) law _ (fun i=>
    nativeRadialBody_compact (nativeSamplingUnitBall_compact (arity i))) j

theorem radialMomentSheet_pair_law {k l:ℕ} (arity:Fin k→ℕ) (other:Fin l→ℕ) (i:Fin k) (j:Fin l)
    (event:Set (nativeRadialBody (nativeSamplingUnitBall (arity i))×
      nativeRadialBody (nativeSamplingUnitBall (other j)))) (meas:MeasurableSet event) :
    let μ:=compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (arity i)))
      (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity i))))
    let ν:=compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (other j)))
      (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (other j))))
    ((radialMomentHaar arity).prod (radialMomentHaar other))
      (Prod.map (radialMomentSheet arity i) (radialMomentSheet other j) ⁻¹' event)=
      (radialOtherSheetMass arity i*radialOtherSheetMass other j)*((μ.prod ν) event) := by
  intro μ ν
  have finite {k:ℕ}(b:Fin k→ℕ):IsFiniteMeasure (radialMomentHaar b):=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi (fun i=>
      nativeRadialBody_compact (nativeSamplingUnitBall_compact (b i))))).1
  letI:=finite arity
  letI:=finite other
  letI:=nativeRadialLaw_haar (volume:Measure (NativeMarkSource 96 (arity i)))
  letI:=nativeRadialLaw_haar (volume:Measure (NativeMarkSource 96 (other j)))
  letI:IsFiniteMeasure μ:=(compactMaterialHaar_spec _ _ (nativeRadialBody_compact
    (nativeSamplingUnitBall_compact (arity i)))).1
  letI:IsFiniteMeasure ν:=(compactMaterialHaar_spec _ _ (nativeRadialBody_compact
    (nativeSamplingUnitBall_compact (other j)))).1
  have hi:Measurable (radialMomentSheet arity i):=(materialSheetKey_continuous _ _ i).measurable
  have hj:Measurable (radialMomentSheet other j):=(materialSheetKey_continuous _ _ j).measurable
  rw [←Measure.map_apply (hi.prodMap hj) meas,
    ←Measure.map_prod_map _ _ hi hj,radialMomentSheet_law,radialMomentSheet_law,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.smul_apply,smul_eq_mul]

/-- An event on a physical sheet is measured in the original product
moment law, including every complementary sheet mass. Outer-measurable
bounds suffice because the corresponding measurable hull has the same
mass on the sheet. -/
theorem radialMomentSheet_event_price {k:ℕ} (arity:Fin k→ℕ) (j:Fin k)
    {Y:Type*} [MeasurableSpace Y] (μ:Measure Y) [IsFiniteMeasure μ]
    (read:nativeRadialBody (nativeSamplingUnitBall (arity j))→Y)
    (paid:MeasurePreserving read (compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (arity j)))
      (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity j))))) μ) (B:Set Y) :
    (radialMomentHaar arity).real ((read ∘ radialMomentSheet arity j) ⁻¹' B)≤
      (radialOtherSheetMass arity j).toReal*μ.real B := by
  let «hull»:=toMeasurable μ B
  let proj:=radialMomentSheet arity j
  have mp:Measurable proj:=(materialSheetKey_continuous _ _ j).measurable
  letI:IsFiniteMeasure (radialMomentHaar arity):=(compactMaterialHaar_spec _ _
    (isCompact_univ_pi (fun l=>nativeRadialBody_compact (nativeSamplingUnitBall_compact (arity l))))).1
  apply (measureReal_mono (Set.preimage_mono (f:=read ∘ proj) (subset_toMeasurable μ B))).trans_eq
  rw [measureReal_def,←Measure.map_apply (paid.measurable.comp mp) (measurableSet_toMeasurable _ _),
    ←Measure.map_map paid.measurable mp,radialMomentSheet_law,Measure.map_smul _ paid.measurable.aemeasurable,paid.map_eq,
    Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,measure_toMeasurable]
  rfl

/-- The unconditioned pair cost entering the local lemma. The two draws
are distinct coordinates; they may have the same room, arity or sheet.
Their remaining angular coordinates are integrated with their actual mass. -/
theorem radialMomentSheet_pair_price {k l:ℕ} (arity:Fin k→ℕ) (other:Fin l→ℕ) (i:Fin k) (j:Fin l)
    (E:Set (nativeRadialBody (nativeSamplingUnitBall (arity i))×nativeRadialBody (nativeSamplingUnitBall (other j)))) :
    let μ:=compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (arity i)))
      (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity i))))
    let ν:=compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (other j)))
      (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (other j))))
    ((radialMomentHaar arity).prod (radialMomentHaar other)).real
      (Prod.map (radialMomentSheet arity i) (radialMomentSheet other j) ⁻¹' E)≤
      ((radialOtherSheetMass arity i).toReal*(radialOtherSheetMass other j).toReal)*(μ.prod ν).real E := by
  intro μ ν
  have finite {k:ℕ}(b:Fin k→ℕ):IsFiniteMeasure (radialMomentHaar b):=(compactMaterialHaar_spec _ _
    (isCompact_univ_pi (fun j=>nativeRadialBody_compact (nativeSamplingUnitBall_compact (b j))))).1
  letI:=finite arity
  letI:=finite other
  let «hull»:=toMeasurable (μ.prod ν) E
  apply (measureReal_mono (Set.preimage_mono (f:=Prod.map (radialMomentSheet arity i) (radialMomentSheet other j))
    (subset_toMeasurable (μ.prod ν) E))).trans_eq
  simp only [measureReal_def,radialMomentSheet_pair_law arity other i j «hull» (measurableSet_toMeasurable _ _),
    ENNReal.toReal_mul,«hull»,measure_toMeasurable]

/-- Complementary masses and the two distinguished sheet masses have a
finite joint upper bound before the state and both spatial grids. -/
theorem finite_radial_sheet_masses (count arityCap:ℕ) :
    ∃fee:ℝ,1≤fee ∧ ∀{k:ℕ},∀arity:Fin k→ℕ,k≤count→(∀j,arity j≤arityCap)→∀ i,
      (radialOtherSheetMass arity i).toReal≤fee ∧
      (volume:Measure (NativeMarkSource 96 (arity i))).real (nativeSamplingUnitBall (arity i))≤fee := by
  classical
  let v (d:ℕ):ℝ:=(volume:Measure (NativeMarkSource 96 d)).real (nativeSamplingUnitBall d)
  let w (d:ℕ):ℝ:=(nativeRadialLaw (volume:Measure (NativeMarkSource 96 d))).real
    (nativeRadialBody (nativeSamplingUnitBall d))
  let A:=1+∑d:Fin (arityCap+1),(v d.val+w d.val)
  have nn(d:ℕ):0≤v d+w d:=add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have one:1≤A:=le_add_of_nonneg_right (Finset.sum_nonneg (fun d _=>nn d.val))
  have term(d:ℕ)(hd:d≤arityCap):v d≤A ∧ w d≤A:=by
    let t:Fin (arityCap+1):=⟨d,Nat.lt_succ_of_le hd⟩
    have all:=Finset.single_le_sum (f:=fun d:Fin (arityCap+1)=>v d.val+w d.val) (fun d _=>nn d.val)
      (Finset.mem_univ t)
    dsimp only [A]
    have hv:0≤v d:=ENNReal.toReal_nonneg
    have hw:0≤w d:=ENNReal.toReal_nonneg
    exact ⟨by linarith only [all,hw],by linarith only [all,hv]⟩
  refine ⟨max A (A^count),one.trans (le_max_left _ _),?_⟩
  intro k arity kc hc i
  refine ⟨?_,(term _ (hc i)).1.trans (le_max_left _ _)⟩
  let F:Finset (Fin k):=Finset.univ.erase i
  have card:F.card≤count:=(Finset.card_le_univ F).trans (by simpa only [Fintype.card_fin] using kc)
  change (∏j∈F,(nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity j))))
    (nativeRadialBody (nativeSamplingUnitBall (arity j)))).toReal≤_
  rw [ENNReal.toReal_prod]
  calc
    _ ≤ ∏_j∈F,A:=Finset.prod_le_prod₀ (fun _ _=>ENNReal.toReal_nonneg) (fun j _=>(term _ (hc j)).2)
    _ = A^F.card:=by simp only [Finset.prod_const]
    _ ≤ A^count:=pow_le_pow_right₀ one card
    _ ≤ _:=le_max_right _ _

/-- All centers in a physical quartic cluster may use the same deterministic
material reference. On the purchased flight scale their possible first-order
motion is smaller than the actual two-band determinant allowance. -/
theorem exists_registered_cluster_transfer_entry {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (span markFee tolerance ε₀:ℝ) (spanNN:0≤span) (feeNN:0≤markFee)
    (target:0<tolerance) (testWindow:0<ε₀):
    ∃entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry→
      let e:=blockExponent stage
      let w:=33*h^(e/2-e/640)/128
      let diam:=span*h^(e/2-par.β)
      let ρ:=h^(2*par.β)
      h^(par.η/2)<ε₀ ∧
      ∀ b:ℝ,0≤b→b≤diam→markFee*(b/w)≤tolerance*ρ^n*h^par.η := by
  let e:=blockExponent stage
  let cost:=128*markFee*span/33
  let gap:=e/640-par.β-(2*(n:ℝ)*par.β+par.η)
  have gp:0<gap:=by
    have det:=par.determinant_loss
    dsimp only [physicalFeedbackMargin] at det
    dsimp only [gap,e]
    linarith only [det,par.fine_width,blockExponent_pos stage]
  have cNN:0≤cost:=by dsimp only [cost];positivity
  have bound:=fixedSourceThreshold_spec cNN gp target
  have thin:=fixedSourceThreshold_spec (by norm_num:0≤(1:ℝ)) (half_pos par.eta_pos) (half_pos testWindow)
  let cap:=min (fixedSourceThreshold cost gap tolerance) (fixedSourceThreshold 1 (par.η/2) (ε₀/2))
  refine ⟨min 1 cap,lt_min one_pos (lt_min bound.1 thin.1),min_le_left _ _,?_⟩
  intro h hp under e₁ w diam ρ
  have small:=under.trans (min_le_right _ _)
  have move:=bound.2.2 h 1 hp (small.trans (min_le_left _ _)) one_pos le_rfl 1 le_rfl cost cNN le_rfl
  have sub:=thin.2.2 h 1 hp (small.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl 1 zero_le_one le_rfl
  simp only [one_mul,mul_one,pow_one] at move sub
  refine ⟨sub.trans_lt (half_lt_self testWindow),?_⟩
  intro b _ size
  have wp:0<w:=by dsimp only [w];positivity
  have rr:ρ^n*h^par.η=h^(2*(n:ℝ)*par.β+par.η):=by
    dsimp only [ρ]
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
    congr 1;ring
  have ratio:markFee*(diam/w)=cost*h^(e/640-par.β):=by
    have pp:0<h^(e/2-e/640):=Real.rpow_pos_of_pos hp _
    have powEq:h^(e/2-par.β)=h^(e/640-par.β)*h^(e/2-e/640):=by
      rw [←Real.rpow_add hp];congr 1;ring
    change markFee*(span*h^(e/2-par.β)/(33*h^(e/2-e/640)/128))=_
    rw [powEq]
    dsimp only [cost]
    field_simp [pp.ne']
    <;> ring
  calc
    _ ≤ markFee*(diam/w):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right size wp.le) feeNN
    _ = (h^gap*cost)*(ρ^n*h^par.η):=by
      rw [ratio,rr,show e/640-par.β=gap+(2*(n:ℝ)*par.β+par.η) by dsimp [gap];ring,Real.rpow_add hp]
      ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right move
        (mul_nonneg (pow_nonneg (Real.rpow_nonneg hp.le _) _) (Real.rpow_nonneg hp.le _))


/-- The fixed flight width pays the row oscillation on either receiver band.
The entry is chosen from the determinant price and the stage parameters,
before the actual determinant value or the state amplitude is supplied. -/
theorem exists_charged_grid_row_entry {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (C:{s:ℝ // 0<s}) :
    ∃ entry:ℝ,0<entry ∧ entry≤1 ∧ ∀ h:ℝ,0<h → h≤entry →
      let e:=blockExponent stage
      let w:=33*h^(e/2-e/640)/128
      ∀ Δ x:ℝ,h^par.detLoss≤(C:ℝ)*Δ → (x=e ∨ x=e+2*par.β) →
        0<w ∧ w≤1 ∧ Real.sqrt (h^x)≤w ∧ Real.sqrt (h^x)/w≤Δ/2 := by
  let e:=blockExponent stage
  let gain:=e/640-par.detLoss
  have gp:0<gain:=by
    have bound:par.detLoss≤physicalFeedbackMargin stage/4:=par.determinant_loss
    dsimp only [physicalFeedbackMargin] at bound
    dsimp only [gain,e]
    linarith only [blockExponent_pos stage,bound]
  let K:ℝ:=256*(C:ℝ)/33
  have nn:0≤K:=by dsimp [K];positivity
  let target:=min 1 (C:ℝ)
  have pos:0<target:=lt_min one_pos C.property
  let entry:=fixedSourceThreshold K gain target
  have fee:=fixedSourceThreshold_spec nn gp pos
  refine ⟨entry,fee.1,fee.2.1.le,?_⟩
  intro h hp small e' w Δ x reserve band
  have smallH : h ≤ 1 := small.trans fee.2.1.le
  have epos:=blockExponent_pos stage
  have expPos:0≤e/2-e/640:=by dsimp only [e];linarith only [epos]
  have floorPos:0≤par.detLoss:=by
    dsimp only [PhysicalFeedbackParameters.detLoss]
    exact add_nonneg par.eta_pos.le (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le)
  have powNN:=Real.rpow_nonneg hp.le par.detLoss
  have powOne:=Real.rpow_le_one hp.le smallH floorPos
  have wp:0<w:=by dsimp only [w];positivity
  have wone:w≤1:=by
    have p:=Real.rpow_le_one hp.le smallH expPos
    change 33*h^(e/2-e/640)/128≤1
    linarith only [p]
  have below:e≤x:=by rcases band with eqn|eqn <;> rw [eqn] <;> dsimp [e,e'] <;> linarith only [par.beta_pos]
  have compare:Real.sqrt (h^x)≤h^(e/2):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp smallH
    linarith only [below]
  have moved:=fee.2.2 h 1 hp small one_pos le_rfl 1 le_rfl K nn le_rfl
  have table:h^gain*K≤target:=by simpa only [one_mul,mul_one,pow_one] using moved
  have decomp:h^(e/2)=h^(e/2-e/640)*h^gain*h^par.detLoss:=by
    rw [←Real.rpow_add hp,←Real.rpow_add hp]
    congr 1;dsimp only [gain];ring
  have scaled:(2*(C:ℝ))*(h^(e/2)/w)=(h^gain*K)*h^par.detLoss:=by
    have nz:0<h^(e/2-e/640):=Real.rpow_pos_of_pos hp _
    change (2*(C:ℝ))*(h^(e/2)/(33*h^(e/2-e/640)/128))=_
    rw [decomp];dsimp only [K]
    field_simp [nz.ne'];ring
  have first:(2*(C:ℝ))*(Real.sqrt (h^x)/w)≤target*h^par.detLoss:=
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right compare wp.le)
      (mul_nonneg (by norm_num) C.property.le)).trans_eq scaled).trans
        (mul_le_mul_of_nonneg_right table powNN)
  have atOne:(2*(C:ℝ))*(Real.sqrt (h^x)/w)≤C:=
    first.trans ((mul_le_of_le_one_right pos.le powOne).trans (min_le_right _ _))
  have atDelta:(2*(C:ℝ))*(Real.sqrt (h^x)/w)≤(C:ℝ)*Δ:=
    first.trans ((mul_le_of_le_one_left powNN (min_le_left _ _)).trans reserve)
  have half:Real.sqrt (h^x)/w≤1/2:=by
    apply (mul_le_mul_iff_of_pos_left C.property).mp
    nlinarith only [atOne]
  have relative:Real.sqrt (h^x)/w≤Δ/2:=by
    apply (mul_le_mul_iff_of_pos_left C.property).mp
    nlinarith only [atDelta]
  exact ⟨wp,wone,(div_le_one wp).mp (half.trans (by norm_num)),relative⟩

#print axioms exists_charged_grid_row_entry

noncomputable def originalChargedGridRowCap {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (C:{s:ℝ // 0<s}) : ℝ := (exists_charged_grid_row_entry par C).choose

theorem originalChargedGridRowCap_spec {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (C:{s:ℝ // 0<s}) :
    let entry:=originalChargedGridRowCap par C
    0<entry ∧ entry≤1 ∧ ∀h:ℝ,0<h → h≤entry →
      let e:=blockExponent stage
      let w:=33*h^(e/2-e/640)/128
      ∀ Δ x:ℝ,h^par.detLoss≤(C:ℝ)*Δ → (x=e ∨ x=e+2*par.β) →
        0<w ∧ w≤1 ∧ Real.sqrt (h^x)≤w ∧ Real.sqrt (h^x)/w≤Δ/2 :=
  (exists_charged_grid_row_entry par C).choose_spec

#print axioms originalChargedGridRowCap_spec

end FixedSiteMomentPacket
end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
