import CriticalEmbedding.Coefficients.Shape.PhysicalCoefficients
import CriticalEmbedding.Coefficients.Shape.TrackCaps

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

theorem ReachedGaussianTarget.paid_integrated_source_from_center (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (massCap weightFee jointFee:ℝ) (positiveCap:1≤massCap) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ closedBall c w)
    let N₀:=J+(q+1)
    let ν:=2*P.β/x
    let B:=(max 1 (massCap*weightFee))*((N₀.factorial:ℝ)*groundParameterPrice rate value positive ν
      (physical_band_radius P band).1 test slot N₀ (q+1)*(max 1 jointFee)^N₀)
    G.law₀.real univ≤massCap → (packet.density a:ℝ)≤massCap →
    WeightedJetBound N₀ v (closedBall c w) (H₁.densityRead R E₀ order j C i a) weightFee →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K jointFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a →
    let d:=Real.sqrt (h₀^x)
    let f:=fun z:Model=>(∫y:Model,movingCutAngularSlot G a row slot d (h₀^P.β) z y)-
      ∑l∈Finset.range (q+1),d^l*((l.factorial:ℝ)⁻¹*
        ∫y:Model,iteratedDeriv l (movingAngularSlot G a row slot z y) 0)
    ContDiffOn ℝ J f (ball c (w/2)) ∧ ∀z∈ball c (w/2),∀k≤J,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k f z‖≤(d/(v:ℝ))^(q+1)*
        ((1+massCap)*B*materialTaylorOffsetFactor ν rate q)*
          ∫y:Model,Real.exp (-(rate/16)*‖y‖^2) := by
  intro G packet row c w Z N₀ ν B massBound densityBound weight joint h₀ hh bandAdmitted d f
  have weighted:=H₁.coefficient_density_spatial_price R E₀ order j C i a N₀ v (closedBall c w) weightFee weight
  have density:WeightedJetBound N₀ v Z row.density (massCap*weightFee):=
    ⟨mul_nonneg (zero_le_one.trans positiveCap) weight.1,fun k hk p hp=>
      (weighted.2 k hk p hp).trans (mul_le_mul_of_nonneg_right densityBound weight.1)⟩
  obtain ⟨regular,bd⟩:=H₁.paid_integrated_source R E₀ order j C i a cut P band rate value positive early
    test slot J q v one (massCap*weightFee) jointFee density joint h₀ hh bandAdmitted
  refine ⟨regular,?_⟩
  intro z hz k hk
  apply (bd z hz k hk).trans
  have pprice:0≤groundParameterPrice rate value positive ν (physical_band_radius P band).1 test slot N₀ (q+1):=
    (ground_parameter_slot_prices rate value positive ν (physical_band_radius P band).1 test slot N₀ (q+1)).choose_spec.1.le
  have bnn:0≤B:=by dsimp only [B]; positivity
  have fnn:0≤materialTaylorOffsetFactor ν rate q:=by dsimp only [materialTaylorOffsetFactor]; positivity
  have intnn:0≤∫y:Model,Real.exp (-(rate/16)*‖y‖^2):=integral_nonneg (fun _=>(Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left massBound 1) bnn) fnn) (by positivity)) intnn



/-- The true Taylor row used to build the next shared tensor is paid at
the same center and with the same signed density. Each width derivative
uses one power of the purchased observation length, independently of
the number of spatial derivatives. -/
theorem ReachedGaussianTarget.paid_taylor_row (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J l:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (O:Set Model) (openO:IsOpen O) (inside:O⊆(E₀.equation R i).domain)
    (mass density joint:ℝ) (mpos:1≤mass) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let N₀:=J+l
    let B:=max 1 (mass*density)*((N₀.factorial:ℝ)*
      groundParameterPrice rate value positive (1/2) (by norm_num) test slot N₀ 0*(max 1 joint)^N₀)
    G.law₀.real univ≤mass → (packet.density a:ℝ)≤mass →
    WeightedJetBound N₀ v O (H₁.densityRead R E₀ order j C i a) density →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K joint) →
    ContDiffOn ℝ J (originalMovingSlotCoefficient G a row slot l) O ∧
      WeightedJetBound J v O (originalMovingSlotCoefficient G a row slot l)
        (((1+mass)*B*Real.exp (1+1/rate)*∫y:Model,Real.exp (-(rate/4)*‖y‖^2))/(v:ℝ)^l) := by
  intro G packet row N₀ B hMass hDensity weight raw
  let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ O)
  have fits:O⊆row.compactCenters:=inside.trans
    (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  have actual:=H₁.coefficient_density_spatial_price R E₀ order j C i a N₀ v O density weight
  have dd:WeightedJetBound N₀ v Z row.density (mass*density):=
    ⟨mul_nonneg (zero_le_one.trans mpos) weight.1,fun k hk z hz=>
      (actual.2 k hk z hz).trans (mul_le_mul_of_nonneg_right hDensity weight.1)⟩
  have all:=H₁.paid_ground_slot R E₀ order j C i a cut rate value positive early (1/2) (by norm_num)
    test slot N₀ 0 v one (mass*density) joint Z
    (fun p hp=>⟨hp.1,abs_le.mpr hp.2.1,fits hp.2.2⟩) dd raw
  have core:0<groundParameterPrice rate value positive (1/2) (by norm_num) test slot N₀ 0:=
    (ground_parameter_slot_prices rate value positive (1/2) (by norm_num) test slot N₀ 0).choose_spec.1
  have bpos:0<B:=by dsimp only [B]; positivity
  have atWidth:=integrated_width_coefficient_price G a row test slot J l v one O openO rate B positive bpos
    (fun θ hθ z hz y k hk=>(all (θ,(0,z)) ⟨hθ,by norm_num,hz⟩ y k hk).1)
  have massTerm:0≤∫y:Model,Real.exp (-(rate/4)*‖y‖^2):=integral_nonneg fun _=>(Real.exp_pos _).le
  have greater:=div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add_left hMass 1) bpos.le) (Real.exp_pos _).le) massTerm)
    (pow_nonneg v.property.le l)
  exact ⟨atWidth.1,atWidth.2.1.trans greater,fun k hk z hz=>(atWidth.2.2 k hk z hz).trans greater⟩

/-- The actual elected partition supplies the four scaled product-rule
coefficients on the entire original ground domain. The scale inside the
differential factors remains the bump width even for a smaller observer. -/
theorem ReachedGaussianPartition.selected_mask_prices (i:↥E₀.labels)
    (w v:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (within:(v:ℝ)≤w)
    (siteSmall:(site.scale:ℝ)≤1) (u₀ u₁:Model) (J:ℕ) :
    let e:=site.chart (owner i.val)
    let O:=(E₀.equation R i).domain
    let α:=materialChartPart e (E₀.amplitude R i)
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    let L:=max 1 (max ‖u₀‖ ‖u₁‖)
    ∀s:Fin 4,WeightedJetBound J v O (scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s)
      (L^2*(2^J*A*A)) := by
  intro e O α A L s
  have openO:IsOpen O:=(E₀.equation R i).openDomain
  have orig:O⊆CenteredGaussianMenu.sourceInterior site (owner i.val):=
    subset_closure.trans (R i.val).source
  obtain ⟨_,pr⟩:=E₀.physical_amplitude_observer R (w:ℝ) bumps siteSmall (J+1) (owner i.val) O orig
  have on:EqOn α ((E₀.amplitude R i) ∘ (e.symm:Model→M)) e.target:=
    fun _ hz=>materialChartPart_on_target e (E₀.amplitude R i) hz
  have native:WeightedJetBound (J+1) w O α A:=by
    refine ⟨(pr i).1,?_⟩
    intro k hk z hz
    have h:e.target∈𝓝 z:=e.open_target.mem_nhds ((E₀.equation R i).inside hz)
    have «near»:α=ᶠ[𝓝 z] ((E₀.amplitude R i) ∘ (e.symm:Model→M)):=eventuallyEq_of_mem h on
    rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds]
    exact (pr i).2 k hk z hz
  have smooth:ContDiff ℝ ∞ α:=((E₀.amplitude_data R).2.2.1 i).1
  have L1:1≤L:=le_max_left _ _
  have Lpos:0<L:=zero_lt_one.trans_le L1
  let b₀:=L⁻¹ • u₀
  let b₁:=L⁻¹ • u₁
  have unit (u:Model) (hu:‖u‖≤L):‖L⁻¹ • u‖≤1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos Lpos,←div_eq_inv_mul]
    exact (div_le_one Lpos).2 hu
  have b₀one:‖b₀‖≤1:=unit _ ((le_max_left _ _).trans (le_max_right _ _))
  have b₁one:‖b₁‖≤1:=unit _ ((le_max_right _ _).trans (le_max_right _ _))
  have input:=scaledMaterialMaskWeight_price α openO smooth.contDiffOn Subset.rfl w J native b₀ b₁ b₀one b₁one s
  let normField:=fun z=>scaledMaterialMaskWeights α (w:ℝ) b₀ b₁ z s
  have price:=weighted_jet_scale_comparison normField O w v J input (le_refl (1:ℝ))
    (by simpa only [one_mul] using within)
  have hprice:WeightedJetBound J v O normField (2^J*A*A):=by simpa only [one_pow,one_mul] using price
  have regular:ContDiffOn ℝ ∞ normField O:=
    scaledMaterialMaskWeights_smooth α openO smooth.contDiffOn w b₀ b₁ s
  have eqn:scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s=(fun z=>L^(maskedCutDerivativeCount s) • normField z):=by
    funext z
    fin_cases s <;> simp [normField,scaledMaskedMultiplier,maskedMomentMultiplier,maskedCutDerivativeCount,
      scaledMaterialMaskWeights,b₀,b₁,map_smul,smul_eq_mul] <;> field_simp [Lpos.ne'] <;> ring
  have amplified:=weighted_jet_fixed_scalar normField openO regular Subset.rfl v J hprice (L^(maskedCutDerivativeCount s))
  have less:|L^(maskedCutDerivativeCount s)| * (2^J*A*A)≤L^2*(2^J*A*A):=by
    rw [abs_of_nonneg (pow_nonneg Lpos.le _)]
    apply mul_le_mul_of_nonneg_right _ hprice.1
    apply pow_le_pow_right₀ L1
    fin_cases s <;> decide
  rw [eqn]
  exact ⟨amplified.1.trans less,fun k hk z hz=>(amplified.2 k hk z hz).trans less⟩

/-- The Gaussian integral and the finite-dimensional parameter price in
the unmasked width coefficient, without its inverse observation length. -/
def physicalWidthCoefficientFee (mass density joint rate value:ℝ) (positive:0<rate)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J l:ℕ) : ℝ :=
  let N:=J+l
  let B:=max 1 (mass*density)*((N.factorial:ℝ)*
    groundParameterPrice rate value positive (1/2) (by norm_num) test slot N 0*(max 1 joint)^N)
  (1+mass)*B*Real.exp (1+1/rate)*∫y:Model,Real.exp (-(rate/4)*‖y‖^2)

private theorem widthCoefficientFee_nonneg (mass density joint rate value:ℝ)
    (m:1≤mass) (positive:0<rate) (test:Fin n) (slot:(Model×Model)⊕Option Model) (J l:ℕ) :
    0≤physicalWidthCoefficientFee mass density joint rate value positive test slot J l := by
  have math:0≤groundParameterPrice rate value positive (1/2) (by norm_num) test slot (J+l) 0:=
    (ground_parameter_slot_prices rate value positive (1/2) (by norm_num) test slot _ _).choose_spec.1.le
  have integ:0≤∫y:Model,Real.exp (-(rate/4)*‖y‖^2):=integral_nonneg fun _=>(Real.exp_pos _).le
  dsimp only [physicalWidthCoefficientFee]
  positivity

/-- A fixed entry of the intrinsic tensor used to choose the next target.
After normalization by the actual observation length to the width degree,
the estimate only charges the early maximum number of sheets and four
Gaussian integrals. The room and the signed history are the original ones. -/
theorem ReachedGaussianTarget.paid_contribution_slot (order j k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (count:ℕ) (counted:(R i.val).packet.count≤count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (p₀ p₁:Fin n) (J:ℕ) (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1)
    (O:Set Model) (openO:IsOpen O) (inside:O⊆(E₀.equation R i).domain)
    (mass density joint maskFee:ℝ) (mpos:1≤mass) :
    let e:=site.chart (owner i.val)
    let G:=E₀.gaussian R order i
    let α:=materialChartPart e (E₀.amplitude R i)
    let u₀:=nativeSlotBasis n p₀
    let u₁:=nativeSlotBasis n p₁
    let cost:=fun s:Fin 4=>physicalWidthCoefficientFee mass density joint rate value positive
      p₀ (maskedMomentSlot u₀ u₁ s) J (k-maskedMomentDegree s)
    G.law₀.real univ≤mass → (∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀a,WeightedJetBound (J+k) v O (H₁.densityRead R E₀ order j C i a) density) →
    (∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (J+k) v K joint) →
    (∀s:Fin 4,WeightedJetBound J v O (scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s) maskFee) →
    JetBudget J v O O (fun z=>(v:ℝ)^k*
        chartTensorField e (H₁.contribution R E₀ order j k C i).val z u₀ u₁)
      ((count:ℝ)*∑s:Fin 4,2^J*maskFee*cost s) := by
  classical
  intro e G α u₀ u₁ cost lawMass sheetMass weights gaussian mask
  let coeff:=H₁.coefficient R E₀ order j C i
  let f:=fun a z=>(v:ℝ)^k*originalMaskedCoefficient G a (coeff a) α u₀ u₁ k z
  let bound:=∑s:Fin 4,2^J*maskFee*cost s
  have pos (s:Fin 4):0≤cost s:=widthCoefficientFee_nonneg _ _ _ _ _ mpos positive _ _ _ _
  have nn:0≤bound:=Finset.sum_nonneg (fun s _=>mul_nonneg (mul_nonneg (by positivity) (mask s).1) (pos s))
  have per (a:Fin (R i.val).packet.count):JetBudget J v O O (f a) bound:=by
    apply normalized_masked_material_coefficient G a (coeff a) α ((E₀.amplitude_data R).2.2.1 i).1
      u₀ u₁ J k w v within one O openO maskFee cost pos mask
    intro s eligible
    let l:=k-maskedMomentDegree s
    have enough:J+l≤J+k:=Nat.add_le_add_left (Nat.sub_le _ _) J
    have w₁:WeightedJetBound (J+l) v O (H₁.densityRead R E₀ order j C i a) density:=
      ⟨(weights a).1,fun n hn=>(weights a).2 n (hn.trans enough)⟩
    have g₁:∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (J+l) v K joint:=by
      intro K hK b size co reads u
      have h:=gaussian K hK b size co reads u
      exact ⟨h.1,fun n hn=>h.2 n (hn.trans enough)⟩
    exact H₁.paid_taylor_row R E₀ order j C i a cut rate value positive early p₀ (maskedMomentSlot u₀ u₁ s)
      J l v one O openO inside mass density joint mpos lawMass (sheetMass a) w₁ g₁
  have all:=sum_material_jets openO f (fun _=>bound) per
  let field:=fun z=>(v:ℝ)^k*chartTensorField e (H₁.contribution R E₀ order j k C i).val z u₀ u₁
  have same:EqOn field (∑a,f a) O:=by
    intro z hz
    let zz:(E₀.equation R i).domain:=⟨z,inside hz⟩
    have each:=material_table_masked_coefficient G (E₀.energy R order i) coeff α p₀ p₁
      (H₁.thick R E₀ order j C i) k zz
    have original:=H₁.contribution_slot R E₀ order j k C i zz p₀ p₁
    change (v:ℝ)^k*chartTensorField e (H₁.contribution R E₀ order j k C i).val z u₀ u₁=_
    rw [show chartTensorField e (H₁.contribution R E₀ order j k C i).val z u₀ u₁=
      ∑a,originalMaskedCoefficient G a (coeff a) α u₀ u₁ k z from original.trans each.symm,Finset.mul_sum]
    rfl
  have less:(∑_a:Fin (R i.val).packet.count,bound)≤(count:ℝ)*bound:=by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (mul_le_mul_of_nonneg_right (show ((R i.val).packet.count:ℝ)≤count by exact_mod_cast counted) nn)
  refine ⟨all.1.congr same,all.2.1.trans less,?_⟩
  intro k₀ hk₀ z hz
  have germ:field=ᶠ[𝓝 z] ∑a,f a:=eventuallyEq_of_mem (openO.mem_nhds hz) same
  change (v:ℝ)^k₀*‖iteratedFDeriv ℝ k₀ field z‖≤_
  rw [(germ.iteratedFDeriv ℝ k₀).eq_of_nhds]
  exact (all.2.2 k₀ hk₀ z hz).trans less

def materialSlotAssembler : (Fin n×Fin n→ℝ)→L[ℝ]ChartForm Model :=
  LinearMap.toContinuousLinearMap {
    toFun:=materialSlotForm
    map_add':=by
      intro a b
      apply chartForm_eq_of_slots
      intro i j
      simp only [ContinuousLinearMap.add_apply,materialSlotForm_read,Pi.add_apply]
    map_smul':=by
      intro c a
      apply chartForm_eq_of_slots
      intro i j
      simp only [RingHom.id_apply,ContinuousLinearMap.smul_apply,materialSlotForm_read,Pi.smul_apply,
        smul_eq_mul] }

theorem ReachedGaussianTarget.own_tensor_chart (order j k:ℕ) (C:ℝ) (i:↥E₀.labels)
    {z:Model} (hz:z∈(site.chart (owner i.val)).target) :
    chartTensorField (site.chart (owner i.val)) (H₁.contribution R E₀ order j k C i).val z=
      H₁.localPrimary R E₀ order j k C i z := by
  let e:=site.chart (owner i.val)
  have maximal:=original_mixed_chart_maximal (site:=site) (owner i.val)
  have read:=materialPatchTensor_observed e e maximal maximal (H₁.localPrimary R E₀ order j k C i)
    (H₁.localPrimary_symmetric R E₀ order j k C i) hz (e.map_target hz)
  have «near»:(e:M→Model) ∘ (e.symm:Model→M)=ᶠ[𝓝 z] id:=
    eventuallyEq_of_mem (e.open_target.mem_nhds hz) (fun y hy=>e.right_inv hy)
  change chartTensorField e (materialPatchTensor e _ _).val z=_
  rw [read,«near».fderiv_eq (𝕜:=ℝ),fderiv_id,e.right_inv hz]
  rfl

/-- Price the whole bilinear coefficient in its physical chart. All
spatial derivatives of the two native slots are assembled by one
fixed continuous linear map. The finite sum in the fee uses only n. -/
theorem ReachedGaussianTarget.paid_native_tensor (order j k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (count:ℕ) (counted:(R i.val).packet.count≤count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (J:ℕ) (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1)
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass density joint:ℝ) (mpos:1≤mass) :
    let G:=E₀.gaussian R order i
    let O:=(E₀.equation R i).domain
    let ampFee:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    let b:=nativeSlotBasis n
    let bill:=fun a:Fin n×Fin n=>
      let L:=max 1 (max ‖b a.1‖ ‖b a.2‖)
      (count:ℝ)*∑s:Fin 4,2^J*(L^2*(2^J*ampFee*ampFee))*
        physicalWidthCoefficientFee mass density joint rate value positive a.1
          (maskedMomentSlot (b a.1) (b a.2) s) J (k-maskedMomentDegree s)
    G.law₀.real univ≤mass → (∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀a,WeightedJetBound (J+k) v O (H₁.densityRead R E₀ order j C i a) density) →
    (∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (J+k) v K joint) →
    WeightedJetBound J v O (fun z=>(v:ℝ)^k • H₁.localPrimary R E₀ order j k C i z)
      (‖materialSlotAssembler (n:=n)‖*∑a:Fin n×Fin n,bill a) := by
  classical
  intro G O ampFee b bill lawMass sheetMass weights gaussian
  let e:=site.chart (owner i.val)
  let orig:=H₁.localPrimary R E₀ order j k C i
  let f:Fin n×Fin n→Model→ℝ:=fun a z=>(v:ℝ)^k*orig z (b a.1) (b a.2)
  have reg:=H₁.localPrimary_regular R E₀ order j k C i
  have opened:IsOpen O:=(E₀.equation R i).openDomain
  have regular (a:Fin n×Fin n):ContDiffOn ℝ ∞ (f a) O:=
    (contDiff_const.mul ((reg.clm_apply contDiff_const).clm_apply contDiff_const)).contDiffOn
  have per (a:Fin n×Fin n):WeightedJetBound J v O (f a) (bill a):=by
    let rad:=max 1 (max ‖b a.1‖ ‖b a.2‖)
    have mask:=E₀.selected_mask_prices R i w v bumps within siteSmall (b a.1) (b a.2) J
    have p:=H₁.paid_contribution_slot R E₀ order j k C i count counted cut rate value positive early
      a.1 a.2 J w v within one O opened Subset.rfl mass density joint (rad^2*(2^J*ampFee*ampFee))
      mpos lawMass sheetMass weights gaussian mask
    refine ⟨p.2.1,?_⟩
    intro l hl z hz
    have eqn:f a=ᶠ[𝓝 z] (fun x=>(v:ℝ)^k*
      chartTensorField e (H₁.contribution R E₀ order j k C i).val x (b a.1) (b a.2)):=by
      filter_upwards [opened.mem_nhds hz] with x hx
      rw [H₁.own_tensor_chart R E₀ order j k C i ((E₀.equation R i).inside hx)]
    rw [(eqn.iteratedFDeriv ℝ l).eq_of_nhds]
    exact p.2.2 l hl z hz
  have nn (a):0≤bill a:=(per a).1
  have sumPos:0≤∑a,bill a:=Finset.sum_nonneg (fun a _=>nn a)
  have all:=weighted_jet_finite_family f opened regular Subset.rfl v J (∑a,bill a) sumPos (fun a=>
    ⟨sumPos,fun l hl z hz=>((per a).2 l hl z hz).trans (material_fee_le_sum bill nn a)⟩)
  let slots:=fun z a=>f a z
  have same:(fun z=>(v:ℝ)^k • orig z)=(materialSlotAssembler (n:=n)) ∘ slots:=by
    funext z
    apply chartForm_eq_of_slots
    intro p q
    change (v:ℝ)^k*(orig z (b p) (b q))=materialSlotForm (slots z) (b p) (b q)
    rw [materialSlotForm_read]
  rw [same]
  exact weighted_jet_linear_image materialSlotAssembler slots opened (contDiffOn_pi.mpr regular)
    Subset.rfl v J le_rfl all

/-- The fee at unit density is a function of the physical dimension,
fixed Gaussian and atlas data, number of earlier sheets and two finite
grades. It can be evaluated before the reached center and its widths. -/
def nativeMaterialCoefficientPrice (n count J k:ℕ) (ampFee mass joint rate value:ℝ) (positive:0<rate) : ℝ :=
  let b:=nativeSlotBasis n
  ‖materialSlotAssembler (n:=n)‖*∑a:Fin n×Fin n,
    (count:ℝ)*∑s:Fin 4,2^J*((max 1 (max ‖b a.1‖ ‖b a.2‖))^2*(2^J*ampFee*ampFee))*
      physicalWidthCoefficientFee mass 0 joint rate value positive a.1
        (maskedMomentSlot (b a.1) (b a.2) s) J (k-maskedMomentDegree s)

theorem nativeMaterialCoefficientPrice_nonneg (n count J k:ℕ) (A mass joint rate value:ℝ)
    (hm:1≤mass) (p:0<rate) : 0≤nativeMaterialCoefficientPrice n count J k A mass joint rate value p := by
  unfold nativeMaterialCoefficientPrice
  dsimp only
  apply mul_nonneg (norm_nonneg _) (Finset.sum_nonneg ?_)
  intro ij _
  apply mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg ?_)
  intro s _
  apply mul_nonneg _ (widthCoefficientFee_nonneg _ _ _ _ _ hm p _ _ _ _)
  have nA:0≤(2:ℝ)^J*A*A:=by rw [mul_assoc]; exact mul_nonneg (by positivity) (mul_self_nonneg _)
  positivity

/-- A normalized earlier density pays the corresponding power of the
next actual tensor. The additive unit in the Gaussian envelope only
costs one, since the actual observation length is at most one. -/
theorem ReachedGaussianTarget.normalized_native_tensor_at_degree (order degree j k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (count:ℕ) (counted:(R i.val).packet.count≤count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (J:ℕ) (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1)
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass density joint:ℝ) (mpos:1≤mass) (dn:0≤density) :
    let O:=(E₀.equation R i).domain
    let G:=E₀.gaussian R order i
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    G.law₀.real univ≤mass → (∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀a,WeightedJetBound (J+k) v O (H₁.densityRead R E₀ order degree C i a) (density/(v:ℝ)^j)) →
    (∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (J+k) v K joint) →
    WeightedJetBound J v O (fun z=>(v:ℝ)^(j+k) • H₁.localPrimary R E₀ order degree k C i z)
      ((1+mass*density)*nativeMaterialCoefficientPrice n count J k A mass joint rate value positive) := by
  classical
  intro O G A lawMass sheetMass weights gaussian
  let S₀:=nativeMaterialCoefficientPrice n count J k A mass joint rate value positive
  let gain:=(v:ℝ)^j
  let F:=fun z=>(v:ℝ)^k • H₁.localPrimary R E₀ order degree k C i z
  have zeroGain:0<gain:=pow_pos v.property j
  have unitGain:gain≤1:=pow_le_one₀ v.property.le one
  have bb:=H₁.paid_native_tensor R E₀ order degree k C i count counted cut rate value positive early J w v within
    one bumps siteSmall mass (density/gain) joint mpos lawMass sheetMass weights gaussian
  have piece (test:Fin n) (slot:(Model×Model)⊕Option Model) (l:ℕ) :
      physicalWidthCoefficientFee mass (density/gain) joint rate value positive test slot J l=
        max 1 (mass*(density/gain))*physicalWidthCoefficientFee mass 0 joint rate value positive test slot J l:=by
    simp only [physicalWidthCoefficientFee,mul_zero,max_eq_left zero_le_one]
    ring
  let am:=max 1 (mass*(density/gain))
  let b:=nativeSlotBasis n
  let B:=fun ij:Fin n×Fin n=>(max 1 (max ‖b ij.1‖ ‖b ij.2‖))^2*(2^J*A*A)
  let supply:=fun (d:ℝ) (ij:Fin n×Fin n) (s:Fin 4)=>
    physicalWidthCoefficientFee mass d joint rate value positive ij.1
      (maskedMomentSlot (b ij.1) (b ij.2) s) J (k-maskedMomentDegree s)
  let term:=fun (d:ℝ) (ij:Fin n×Fin n)=>(count:ℝ)*∑s:Fin 4,2^J*B ij*supply d ij s
  have peel (ij:Fin n×Fin n):term (density/gain) ij=am*term 0 ij:=by
    have inner (s:Fin 4):2^J*B ij*supply (density/gain) ij s=am*(2^J*B ij*supply 0 ij s):=by
      rw [show supply (density/gain) ij s=am*supply 0 ij s from piece _ _ _]
      ring
    dsimp only [term]
    simp_rw [inner]
    rw [←Finset.mul_sum]
    ring
  change WeightedJetBound J v O F (‖materialSlotAssembler (n:=n)‖*∑ij,term (density/gain) ij) at bb
  have paid:WeightedJetBound J v O F (max 1 (mass*(density/gain))*S₀):=by
    change WeightedJetBound J v O F (am*(‖materialSlotAssembler (n:=n)‖*∑ij,term 0 ij))
    have eqn:‖materialSlotAssembler (n:=n)‖*(∑ij,term (density/gain) ij)=
        am*(‖materialSlotAssembler (n:=n)‖*∑ij,term 0 ij):=by
      simp_rw [peel]
      rw [←Finset.mul_sum]
      ring
    rwa [eqn] at bb
  have smooth:ContDiffOn ℝ ∞ F O:=
    ((H₁.localPrimary_regular R E₀ order degree k C i).contDiffOn).const_smul _
  have res:=weighted_jet_fixed_scalar F (E₀.equation R i).openDomain smooth Subset.rfl v J paid gain
  have nnS:0≤S₀:=nativeMaterialCoefficientPrice_nonneg _ _ _ _ _ _ _ _ _ mpos positive
  have factor:gain*max 1 (mass*(density/gain))≤1+mass*density:=by
    rw [mul_max_of_nonneg _ _ zeroGain.le,mul_one]
    apply max_le
    · exact unitGain.trans (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans mpos) dn))
    · rw [show gain*(mass*(density/gain))=mass*density by field_simp [zeroGain.ne']]
      linarith
  have less:|gain| * (max 1 (mass*(density/gain))*S₀)≤(1+mass*density)*S₀:=by
    rw [abs_of_pos zeroGain,←mul_assoc]
    exact mul_le_mul_of_nonneg_right factor nnS
  have actual:(fun z=>(v:ℝ)^(j+k) • H₁.localPrimary R E₀ order degree k C i z)=(fun z=>gain • F z):=by
    funext z
    simp only [F,gain,pow_add,smul_smul]
  rw [actual]
  exact ⟨res.1.trans less,fun l hl z hz=>(res.2 l hl z hz).trans less⟩

theorem ReachedGaussianTarget.normalized_native_tensor (order j k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (count:ℕ) (counted:(R i.val).packet.count≤count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (J:ℕ) (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1)
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass density joint:ℝ) (mpos:1≤mass) (dn:0≤density) :
    let O:=(E₀.equation R i).domain
    let G:=E₀.gaussian R order i
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    G.law₀.real univ≤mass → (∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀a,WeightedJetBound (J+k) v O (H₁.densityRead R E₀ order j C i a) (density/(v:ℝ)^j)) →
    (∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (J+k) v K joint) →
    WeightedJetBound J v O (fun z=>(v:ℝ)^(j+k) • H₁.localPrimary R E₀ order j k C i z)
      ((1+mass*density)*nativeMaterialCoefficientPrice n count J k A mass joint rate value positive) :=
  H₁.normalized_native_tensor_at_degree R E₀ order j j k C i count counted cut rate value positive early
    J w v within one bumps siteSmall mass density joint mpos dn


/-- In any true observing chart an original contribution vanishes on a
neighborhood of every material point outside its amplitude support. -/
theorem ReachedGaussianTarget.observer_off_amplitude (order j k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (observer:L) (z:Model) (hz:z∈(site.chart observer).target)
    (off:(site.chart observer).symm z∉tsupport (E₀.amplitude R i)) :
    chartTensorField (site.chart observer) (H₁.contribution R E₀ order j k C i).val=ᶠ[𝓝 z] 0 := by
  let e:=site.chart (owner i.val)
  let ob:=site.chart observer
  have far:∀ᶠ y in 𝓝 z,ob.symm y∉tsupport (E₀.amplitude R i):=
    (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds off)
  filter_upwards [far,ob.open_target.mem_nhds hz] with y gone target
  by_cases hit:ob.symm y∈e.source
  · change chartTensorField ob (materialPatchTensor e _ _).val y=0
    rw [materialPatchTensor_observed e ob (original_mixed_chart_maximal (site:=site) _)
      (original_mixed_chart_maximal (site:=site) _) _ _ target hit]
    rw [H₁.localPrimary_off R E₀ order j k C i (e (ob.symm y)) (e.map_source hit)
      (by simpa only [e.left_inv hit] using gone)]
    ext u v
    rfl
  · ext u v
    change (if ob.symm y∈e.source then forgetScalarForm _ else 0)
      (inverseChartTangent ob y u) (inverseChartTangent ob y v)=0
    simp [hit]

/-- Sum the actual earlier room tensors in a fixed observing chart, with
the early packing multiplicity in place of the number of centers.
The only pointwise estimates needed are those on closed, active supports. -/
theorem ReachedGaussianTarget.sum_observed_contributions (order j k:ℕ) (C:ℝ) (observer:L)
    (w v:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (gain:ℝ) (J:ℕ)
    (Z:Set Model) (inside:Z⊆(site.chart observer).target) (fee:ℝ) (nn:0≤fee)
    (per:∀i:↥E₀.labels,∀x∈Z,(site.chart observer).symm x∈tsupport (E₀.amplitude R i) →
      ∀l≤J,(v:ℝ)^l*‖iteratedFDeriv ℝ l (fun y=>gain • chartTensorField (site.chart observer)
        (H₁.contribution R E₀ order j k C i).val y) x‖≤fee) :
    WeightedJetBound J v Z (fun z=>∑i:↥E₀.labels,gain • chartTensorField (site.chart observer)
      (H₁.contribution R E₀ order j k C i).val z) ((physicalMaterialOverlap (n:=n) M L:ℝ)*fee) := by
  classical
  let ob:=site.chart observer
  let field:=fun (i:↥E₀.labels) (z:Model)=>gain • chartTensorField ob
    (H₁.contribution R E₀ order j k C i).val z
  have vanishes (i:↥E₀.labels) (x:Model) (hx:x∈Z) (off:ob.symm x∉tsupport (E₀.amplitude R i)) :
      field i=ᶠ[𝓝 x] 0:=by
    have «near»:=H₁.observer_off_amplitude R E₀ order j k C i observer x (inside hx) off
    filter_upwards [«near»] with y hy
    simp only [field,hy,Pi.zero_apply,smul_zero]
  have each (i:↥E₀.labels):WeightedJetBound J v Z (field i) fee:=by
    refine ⟨nn,?_⟩
    intro l hl x hx
    by_cases live:ob.symm x∈tsupport (E₀.amplitude R i)
    · exact per i x hx live l hl
    · have jet:iteratedFDeriv ℝ l (field i) x=0:=by
        simpa only [iteratedFDeriv_zero,Pi.zero_apply] using ((vanishes i x hx live).iteratedFDeriv ℝ l).eq_of_nhds
      rw [jet,norm_zero,mul_zero]
      exact nn
  obtain ⟨hw,small,inner,covered,overlap,support,form⟩:=bumps
  apply weighted_jet_sum_overlap field ob.open_target
    (fun i=>(H₁.contribution_regular R E₀ order j k C i ob
      (original_mixed_chart_maximal (site:=site) observer)).const_smul gain)
    inside v J (physicalMaterialOverlap (n:=n) M L) each nn
  intro x hx
  let patches:=fun i:↥E₀.labels=>materialPhysicalBump (site.chart (owner i.val)) (R i.val).center
    (⟨(w:ℝ),hw⟩:{s:ℝ//0<s})
  have subset:Finset.univ.filter (fun i:↥E₀.labels=>x∈tsupport (field i))⊆
      Finset.univ.filter (fun i:↥E₀.labels=>ob.symm x∈tsupport (patches i)):=by
    intro i hi
    have trueSupport:ob.symm x∈tsupport (E₀.amplitude R i):=by
      by_contra off
      exact (notMem_tsupport_iff_eventuallyEq.mpr (vanishes i x hx off)) (Finset.mem_filter.mp hi).2
    have names:tsupport (E₀.amplitude R i)=tsupport (patches i):=
      (materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (support i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,names ▸ trueSupport⟩
  exact (Finset.card_le_card subset).trans (overlap (ob.symm x))

/-- The next target reads the negative of the same transported tensor
sum. All chart changes in the hypothesis refer to precisely the earlier
summands that entered the global recursion and to their actual supports. -/
theorem ReachedGaussianPartition.feedback_from_observed_rows (order j:ℕ) (C:ℝ)
    (i:↥E₀.labels) (w v:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (J:ℕ)
    (fee:Fin (j+1)→ℝ) (nn:∀b,0≤fee b) :
    let O:=(E₀.equation R i).domain
    let ob:=site.chart (owner i.val)
    let read:=integerFeedbackStressRead (E₀.equation R i).stress
    let stages:=E₀.sharedTargets R order C
    let before:=fun b:Fin (j+1)=>(j+1)-(b.val+1)
    let gain:=(v:ℝ)^(j+1)
    (∀b:Fin (j+1),∀l:↥E₀.labels,∀z∈O,ob.symm z∈tsupport (E₀.amplitude R l) →
      ∀p≤J,(v:ℝ)^p*‖iteratedFDeriv ℝ p (fun y=>gain • chartTensorField ob
        ((stages (before b)).contribution R E₀ order (before b) (b.val+1) C l).val y) z‖≤fee b) →
    WeightedJetBound J v O (fun z=>gain • (stages (j+1)).chartRead i z)
      (‖read‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*∑b,fee b)) := by
  classical
  intro O ob read stages before gain per
  let K:=physicalMaterialOverlap (n:=n) M L
  let row:=fun (b:Fin (j+1)) (z:Model)=>∑l:↥E₀.labels,gain • chartTensorField ob
    ((stages (before b)).contribution R E₀ order (before b) (b.val+1) C l).val z
  have openO:IsOpen O:=(E₀.equation R i).openDomain
  have into:O⊆ob.target:=(E₀.equation R i).inside
  have smooth (b:Fin (j+1)):ContDiffOn ℝ ∞ (row b) O:=by
    apply ContDiffOn.sum (s:=Finset.univ)
    intro l _
    exact (((stages (before b)).contribution_regular R E₀ order (before b) (b.val+1) C l ob
      (original_mixed_chart_maximal (site:=site) _)).mono into).const_smul gain
  have each (b):JetBudget J v O O (row b) ((K:ℝ)*fee b):=
    ⟨(smooth b).of_le (by simp),(stages (before b)).sum_observed_contributions R E₀ order (before b)
      (b.val+1) C (owner i.val) w v bumps gain J O into (fee b) (nn b) (per b)⟩
  have total:=sum_material_jets openO row (fun b=>(K:ℝ)*fee b) each
  let all:=fun z=>∑b,row b z
  have cost:WeightedJetBound J v O all ((K:ℝ)*∑b,fee b):=by
    simpa only [all,Finset.sum_apply,Finset.mul_sum] using total.2
  have reg:ContDiffOn ℝ ∞ all O:=ContDiffOn.sum (s:=Finset.univ) (fun b _=>smooth b)
  let negRead:ChartForm Model→L[ℝ]StrongDual ℝ S:=-read
  have lc:‖negRead‖≤‖read‖:=by simp only [negRead,norm_neg,le_refl]
  have charged:=weighted_jet_linear_image negRead all openO reg Subset.rfl v J lc cost
  refine ⟨charged.1,?_⟩
  intro p hp z hz
  have «near»:(fun y=>gain • (stages (j+1)).chartRead i y)=ᶠ[𝓝 z] negRead ∘ all:=by
    filter_upwards [openO.mem_nhds hz] with y hy
    rw [E₀.succ_read_previous R order j C i hy]
    simp only [ReachedGaussianPartition.previousMaterialRows,Function.comp_apply,read,negRead,all,
      row,before,stages,map_sum,map_smul,ContinuousLinearMap.neg_apply,Finset.smul_sum,smul_neg]
  rw [(«near».iteratedFDeriv ℝ p).eq_of_nhds]
  exact charged.2 p hp z hz


/-- The actual native-coordinate transition at every active support
point belongs to the fixed compact overlap of the two original charts. -/
theorem ReachedGaussianTarget.active_pullback_price (order j k:ℕ) (C:ℝ) (i:↥E₀.labels)
    (o:L) (w v:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (small:(v:ℝ)≤1)
    (gain:ℝ) (J:ℕ) (fee:ℝ)
    (price:WeightedJetBound J v (E₀.equation R i).domain
      (fun z=>gain • H₁.localPrimary R E₀ order j k C i z) fee)
    (z:Model) (hz:z∈CenteredGaussianMenu.sourceInterior site o)
    (live:(site.chart o).symm z∈tsupport (E₀.amplitude R i)) :
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (J+1)).choose
    WeightedJetBound J v ({z}:Set Model)
      (fun y=>gain • chartTensorField (site.chart o) (H₁.contribution R E₀ order j k C i).val y)
      (materialTensorPullbackPrice J A*fee) := by
  intro A
  obtain ⟨hw,_,buffers,_,_,support,_⟩:=bumps
  let e:=site.chart (owner i.val)
  let ob:=site.chart o
  let g:Model→Model:=(e:M→Model) ∘ (ob.symm:Model→M)
  let base:=H₁.localPrimary R E₀ order j k C i
  let F:=fun y=>gain • base y
  let Ω:=ob.target ∩ (ob.symm:Model→M) ⁻¹' e.source
  have opened:IsOpen Ω:=ob.isOpen_inter_preimage_symm e.open_source
  have good:(ob.symm z)∈tsupport (materialPhysicalBump e (R i.val).center w):=by
    rw [←support i,←materialSquareAmplitude_tsupport E₀.amplitudeBase i]
    exact live
  have active:=materialPhysicalBump_support_read e (R i.val).center w
    ((buffers i).trans inter_subset_right) good
  have here:z∈Ω:=⟨(interior_subset hz).1,active.1⟩
  have inRoom:g z∈(E₀.equation R i).domain:=(buffers i (Metric.mem_closedBall.mpr active.2)).1
  have src:= (R i.val).source (subset_closure inRoom)
  have inCore:ob.symm z∈site.window (owner i.val):=by
    have h:e.symm (e (ob.symm z))∈site.window (owner i.val):=(interior_subset src).2
    rwa [e.left_inv active.1] at h
  let trans:=compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun l=>(site.closed l).isCompact) site.inside (J+1)
  have pr (l:ℕ) (lo:1≤l) (hi:l≤J+1):‖iteratedFDeriv ℝ l g z‖≤A^l:=
    trans.choose_spec.2 (owner i.val) o (site.center (owner i.val)) (site.center o) site.scale
      siteSmall l lo hi z here.1 ⟨inCore,(interior_subset hz).2⟩
  have sf:ContDiff ℝ ∞ F:=(H₁.localPrimary_regular R E₀ order j k C i).const_smul gain
  have sg:ContDiffOn ℝ ∞ g Ω:=maximalTransition_contDiffOn
    (original_mixed_chart_maximal (site:=site) (owner i.val)) (original_mixed_chart_maximal (site:=site) o)
  have atSource:WeightedJetBound J v ({g z}:Set Model) F fee:=by
    refine ⟨price.1,?_⟩
    intro l hl y hy
    have eqn:y=g z:=mem_singleton_iff.mp hy
    simpa only [eqn] using price.2 l hl (g z) inRoom
  have pulled:=material_tensor_pullback_point_price g F opened isOpen_univ sg sf.contDiffOn z here (mem_univ _)
    v small J trans.choose_spec.1 atSource pr
  refine ⟨pulled.1,?_⟩
  intro l hl y hy
  have equal:y=z:=mem_singleton_iff.mp hy
  subst y
  have «near»:(fun y=>gain • chartTensorField ob (H₁.contribution R E₀ order j k C i).val y)=ᶠ[𝓝 z]
      (fun y=>(F (g y)).bilinearComp (fderiv ℝ g y) (fderiv ℝ g y)):=by
    filter_upwards [opened.mem_nhds here] with y hy
    change gain • chartTensorField ob (materialPatchTensor e _ _).val y=_
    rw [materialPatchTensor_observed e ob (original_mixed_chart_maximal (site:=site) _)
      (original_mixed_chart_maximal (site:=site) _) _ _ hy.1 hy.2]
    ext u t
    rfl
  rw [(«near».iteratedFDeriv ℝ l).eq_of_nhds]
  exact pulled.2 l hl z (mem_singleton z)


theorem ReachedGaussianTarget.degree_zero_in_observer (order j:ℕ) (C:ℝ)
    (i:↥E₀.labels) (o:L) {z:Model} (hz:z∈(site.chart o).target) :
    let N:=E₀.equation R i
    let T:=H₁.contribution R E₀ order j 0 C i
    let α:=E₀.amplitude R i
    let back:Model→Model:=(site.chart (owner i.val):M→Model) ∘ ((site.chart o).symm:Model→M)
    let lead:=if h:back z∈N.domain then
      (E₀.table R order i).operator 0 (H₁.intensities R E₀ j C i) ⟨back z,h⟩ else 0
    integerFeedbackStressRead tensor (chartTensorField (site.chart o) T.val z)=
      (α ((site.chart o).symm z))^2 •
        (lead.comp (meanObserverStressMap tensor N.stress (fderiv ℝ back z))) := by
  classical
  intro N T α back lead
  let e:=site.chart (owner i.val)
  let x: M:=(site.chart o).symm z
  by_cases live:x∈tsupport α
  · have hp:x∈tsupport (E₀.part i : M→ℝ):=by
      rwa [←((E₀.amplitude_data R).1 i).2.2.1]
    have whereX:=E₀.subordinate i hp
    have ez:back z∈e.target:=e.map_source whereX.1
    have same:e.symm (back z)=x:=e.left_inv whereX.1
    have hzN:back z∈N.domain:=((E₀.buffer i.val).2 (closedBall_subset_closedBall
      (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall whereX.2))).1
    have sq:(materialChartPart e α (back z))^2=(α x)^2:=by
      calc
        _=materialChartPart e (E₀.part i) (back z):=(congrFun
          (((E₀.amplitude_data R).2.2.1 i).2.2.2) (back z)).symm
        _=(E₀.part i) (e.symm (back z)):=(E₀.charts i).2.2.2.1 ez
        _=_:=by rw [same,((E₀.amplitude_data R).1 i).2.2.2 x]
    have leading:lead=H₁.nativeExtension R E₀ order j 0 C i (back z):=by
      dsimp only [lead]
      rw [dif_pos hzN]
      exact ((H₁.nativeExtension_read R E₀ order j 0 C i).2 ⟨back z,hzN⟩).symm
    have slot (u v:Model) : chartTensorField (site.chart o) T.val z u v=(α x)^2*
        lead (N.stress.symm (symmetricSquareProduct Model (fderiv ℝ back z u) (fderiv ℝ back z v))) := by
      have pull:=materialPatchTensor_observed e (site.chart o) (original_mixed_chart_maximal (site:=site) _)
        (original_mixed_chart_maximal (site:=site) _) (H₁.localPrimary R E₀ order j 0 C i)
        (H₁.localPrimary_symmetric R E₀ order j 0 C i) hz whereX.1
      change chartTensorField _ (materialPatchTensor e _ _).val _ _ _=_
      rw [pull,leading]
      change H₁.localPrimary R E₀ order j 0 C i (back z) _ _=_
      simp only [ReachedGaussianTarget.localPrimary,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul,covectorChartForm_apply]
      rw [sq]
      simp [materialAmplitudeCorrectionSlots,materialSlotForm]
    apply mean_stress_read_ext tensor
    intro u v
    rw [integerFeedbackStressRead_product,slot u v,slot v u,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply,mean_observer_stress_product,
      symmetricSquareProduct_comm Model (fderiv ℝ back z v) (fderiv ℝ back z u)]
    change (_+_)/2=(_*_); ring
  · have dead:α x=0:=by
      by_contra nonzero
      exact live (subset_tsupport α nonzero)
    have zero:chartTensorField (site.chart o) T.val z=0:=
      (H₁.observer_off_amplitude R E₀ order j 0 C i o z hz live).eq_of_nhds
    change _=(α x)^2 • _
    simp [zero,dead]

/-- One set of real normal placements per grade gives triangular cancellation
in every original observing chart, including its full stress coordinates.
The order-zero term is the prescribed intrinsic demand. -/
theorem ReachedGaussianPartition.physical_diagonal_placement_with_germs (order:ℕ) (C:ℝ) :
    let stages:=E₀.sharedTargets R order C
    ∃P:ℕ→↥E₀.labels→QuarticMeanField n M,
      (∀k i,tsupport (P k i).field⊆tsupport (E₀.amplitude R i)) ∧
      (∀k,E₀.PlacedMaterialGerms R order k C (stages k).tensorField (P k)) ∧
      ∀ (k:ℕ) (o:L),
        let ob:=site.chart o
        let read:=fun (T:TensorSection (I:=IM) (M:=M)) (z:Model)=>
          integerFeedbackStressRead tensor (chartTensorField ob T z)
        let strain:=linearStrain (I:=IM) site.σ site.reference (finiteNormalMean Finset.univ (P k)).field
        let diagonal:=fun z=>∑l:Fin (k+1),∑i:↥E₀.labels,read
          ((stages (k-l.val)).contribution R E₀ order (k-l.val) l.val C i).val z
        let lhs:=fun z=>read strain z+diagonal z
        let rhs:=fun z=>if k=0 then read site.demand.val z else 0
        EqOn lhs rhs ob.target ∧ ∀m:ℕ,EqOn (iteratedFDerivWithin ℝ m lhs ob.target)
          (iteratedFDerivWithin ℝ m rhs ob.target) ob.target := by
  classical
  intro stages
  choose P support germs field using fun k=>E₀.sharedTargets_placed_with_germs R order k C
  refine ⟨P,support,germs,?_⟩
  intro k o ob read strain diagonal lhs rhs
  have eqn:EqOn lhs rhs ob.target:=by
    intro z hz
    let F:=fun j l=>∑i:↥E₀.labels,read ((stages j).contribution R E₀ order j l C i).val z
    have place:read strain z+F k 0=read (stages k).tensorField.val z:=by
      have placed:=((field k) tensor ob (original_mixed_chart_maximal (site:=site) o)).1 hz
      apply eq_of_sub_eq_zero
      have sub:read (stages k).tensorField.val z-read strain z=F k 0:=by
        apply placed.trans
        exact Finset.sum_congr rfl (fun i _=>((stages k).degree_zero_in_observer R E₀ order k C i o hz).symm)
      rw [←sub]
      abel
    change read strain z+(∑l:Fin (k+1),F (k-l.val) l.val)=if k=0 then read site.demand.val z else 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ]
    rw [←add_assoc,place]
    cases k with
    | zero =>
      simp [stages,E₀.sharedTargets_zero R order C]
    | succ k =>
      have target:read (stages (k+1)).tensorField.val z=
          -(∑l:Fin (k+1),F (k+1-(l.val+1)) (l.val+1)):=by
        dsimp only [stages,read]
        rw [E₀.sharedTargets_succ R order k C,materialTensorSum_chart]
        simp only [ReachedGaussianTarget.totalCoefficient,materialTensorSum_chart,
          neg_one_smul,one_smul,map_neg,map_sum,F,read,stages]
      rw [target]
      simp
  exact ⟨eqn,fun m=>eqn.iteratedFDerivWithin (𝕜:=ℝ) m⟩

theorem ReachedGaussianPartition.physical_diagonal_placement (order:ℕ) (C:ℝ) :
    let stages:=E₀.sharedTargets R order C
    ∃P:ℕ→↥E₀.labels→QuarticMeanField n M,
      (∀k i,tsupport (P k i).field⊆tsupport (E₀.amplitude R i)) ∧
      ∀ (k:ℕ) (o:L),
        let ob:=site.chart o
        let read:=fun (T:TensorSection (I:=IM) (M:=M)) (z:Model)=>
          integerFeedbackStressRead tensor (chartTensorField ob T z)
        let strain:=linearStrain (I:=IM) site.σ site.reference (finiteNormalMean Finset.univ (P k)).field
        let diagonal:=fun z=>∑l:Fin (k+1),∑i:↥E₀.labels,read
          ((stages (k-l.val)).contribution R E₀ order (k-l.val) l.val C i).val z
        let lhs:=fun z=>read strain z+diagonal z
        let rhs:=fun z=>if k=0 then read site.demand.val z else 0
        EqOn lhs rhs ob.target ∧ ∀m:ℕ,EqOn (iteratedFDerivWithin ℝ m lhs ob.target)
          (iteratedFDerivWithin ℝ m rhs ob.target) ob.target := by
  intro stages
  obtain ⟨P,support,_,paid⟩ := E₀.physical_diagonal_placement_with_germs R order C
  exact ⟨P,support,paid⟩

theorem material_triangle_by_degree {Y:Type*} [AddCommMonoid Y]
    (p:ℕ) (f:ℕ→ℕ→Y) :
    (∑j:Fin (p+1),∑l:Fin (p-j.val+1),f j.val l.val)=
      ∑k:Fin (p+1),∑l:Fin (k.val+1),f (k.val-l.val) l.val := by
  classical
  let I:=Σj:Fin (p+1),Fin (p-j.val+1)
  let O:=Σk:Fin (p+1),Fin (k.val+1)
  let perm:I≃O:={
    toFun:=fun i=>⟨⟨i.1.val+i.2.val,by have a:=i.1.isLt; have b:=i.2.isLt; omega⟩,
      ⟨i.2.val,by omega⟩⟩
    invFun:=fun i=>⟨⟨i.1.val-i.2.val,by have a:=i.1.isLt; omega⟩,
      ⟨i.2.val,by have a:=i.1.isLt; have b:=i.2.isLt; omega⟩⟩
    left_inv:=by
      rintro ⟨⟨j,hj⟩,⟨l,hl⟩⟩
      simp only [Nat.add_sub_cancel_right]
    right_inv:=by
      rintro ⟨⟨k,hk⟩,⟨l,hl⟩⟩
      have leq:l≤k:=by omega
      simp only [Nat.sub_add_cancel leq] }
  let out:=fun i:O=>f (i.1.val-i.2.val) i.2.val
  have row:(fun i:I=>f i.1.val i.2.val)=out ∘ perm:=by
    funext i
    obtain ⟨⟨j,hj⟩,⟨l,hl⟩⟩:=i
    simp [out,perm]
  calc
    _=∑i:I,f i.1.val i.2.val:=by rw [Fintype.sum_sigma]
    _=∑i:O,out i:=by
      change (∑i:I,(fun a:I=>f a.1.val a.2.val) i)=_
      rw [row]
      exact perm.sum_comp out
    _=_:=by rw [Fintype.sum_sigma]

def materialScaledMean (b:ℝ) (P:QuarticMeanField n M) : QuarticMeanField n M :=
  ⟨b • P.field,P.smooth.const_smul b⟩

private theorem material_scaled_strain (b:ℝ) (P:QuarticMeanField n M)
    (ob:OpenPartialHomeomorph M Model) (z:Model) :
    chartTensorField ob (linearStrain (I:=IM) site.σ site.reference (materialScaledMean b P).field) z=
      b • chartTensorField ob (linearStrain (I:=IM) site.σ site.reference P.field) z := by
  let x:=ob.symm z
  have vel:actualVelocity (I:=IM) (materialScaledMean b P).field x=
      b • actualVelocity (I:=IM) P.field x:=
    const_smul_mfderiv (P.smooth.mdifferentiable (by simp) x) b
  ext u v
  change site.σ⁻¹*(inner ℝ _ (actualVelocity (I:=IM) (materialScaledMean b P).field x
    (inverseChartTangent ob z v)) + inner ℝ (actualVelocity (I:=IM) (materialScaledMean b P).field x
    (inverseChartTangent ob z u)) _)=b*(_*(_+_))
  rw [vel]
  simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  ring

private theorem ReachedGaussianTarget.scaled_placed_forcing_read (order k : ℕ) (C gain : ℝ)
    (i : ↥E₀.labels) :
    let N := E₀.equation R i
    let e := site.chart (owner i.val)
    let δ₀ := N.materialMeanDifference (E₀.cover R i) (E₀.table R order i)
      H₁.tensorField (if k=0 then C else 0) 0
    ∀ z ∈ N.domain, gain • (-(E₀.part i (e.symm z) • δ₀ z)) =
      (E₀.part i (e.symm z)) • (gain • H₁.chartRead i z) -
        integerFeedbackStressRead N.stress (gain • H₁.localPrimary R E₀ order k 0 C i z) := by
  classical
  intro N e δ₀ z hz
  let a := materialChartPart e (E₀.amplitude R i)
  let A := E₀.cover R i
  let tab := E₀.table R order i
  let H := fun p : N.domain => N.readGlobalMeanTensor H₁.tensorField p.val
  let b := if k=0 then C else 0
  let p : N.domain := ⟨z,hz⟩
  let lead := tab.operator 0 (H₁.intensities R E₀ k C i) p
  have selected : H₁.intensities R E₀ k C i = fitMeanField A 0 b H := by
    funext x v j
    change (A x).selected k C _ v j = (A x).selected 0 b _ v j
    by_cases eq : k=0 <;> simp [PhysicalMeanCover.selected,b,eq]
  have difference : δ₀ z = lead - H₁.chartRead i z := by
    rw [H₁.same i hz]
    change N.materialMeanDifference A tab H₁.tensorField b 0 z = _
    rw [NormalMeanChart.materialMeanDifference,dif_pos hz]
    change tab.operator 0 (constructedMeanGrade A H b tab.operator 0).2 p -
      (constructedMeanGrade A H b tab.operator 0).1 p =
        tab.operator 0 (H₁.intensities R E₀ k C i) p - H p
    have init := constructedMeanGrade_initial A H b tab.operator
    rw [init.1,init.2,selected]
  have sq : a z ^ 2 = E₀.part i (e.symm z) := by
    change (materialChartPart e (E₀.amplitude R i) z)^2 = _
    rw [materialChartPart_on_target e (E₀.amplitude R i) (N.inside hz)]
    exact (((E₀.amplitude_data R).1 i).2.2.2 (e.symm z)).symm
  have cb : integerFeedbackStressRead N.stress (covectorChartForm N.stress lead) = lead := by
    apply mean_stress_read_ext N.stress
    intro u v
    rw [integerFeedbackStressRead_product,covectorChartForm_apply,covectorChartForm_apply,
      symmetricSquareProduct_comm Model v u]
    ring
  have leading : integerFeedbackStressRead N.stress (H₁.localPrimary R E₀ order k 0 C i z) =
      E₀.part i (e.symm z) • lead := by
    have off : materialSlotForm (materialAmplitudeCorrectionSlots (E₀.gaussian R order i)
        (H₁.coefficient R E₀ order k C i) a 0 z) = 0 := by
      simp [materialAmplitudeCorrectionSlots,materialSlotForm]
    change integerFeedbackStressRead N.stress (a z ^ 2 • covectorChartForm N.stress
      (H₁.nativeExtension R E₀ order k 0 C i z) + _) = _
    rw [off,add_zero,sq,(H₁.nativeExtension_read R E₀ order k 0 C i).2 p,map_smul,cb]
  rw [map_smul,leading,difference]
  ext Q
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sub_apply,smul_eq_mul]
  ring

theorem ReachedGaussianTarget.scaled_placed_forcing_price (order k J : ℕ) (C gain : ℝ)
    (i : ↥E₀.labels) (w v : {s : ℝ // 0<s}) (within : (v:ℝ)≤w)
    (bumps : E₀.PhysicalBumps R w) (siteSmall : (site.scale:ℝ)≤1) (Dₜ Dₙ : ℝ) :
    let N := E₀.equation R i
    let e := site.chart (owner i.val)
    let A := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    let δ₀ := N.materialMeanDifference (E₀.cover R i) (E₀.table R order i)
      H₁.tensorField (if k=0 then C else 0) 0
    WeightedJetBound J v N.domain (fun z => gain • H₁.chartRead i z) Dₜ →
    WeightedJetBound J v N.domain (fun z => gain • H₁.localPrimary R E₀ order k 0 C i z) Dₙ →
    ForcingJet J v N.domain N.domain (fun z => gain • (-(E₀.part i (e.symm z) • δ₀ z)))
      ((2:ℝ)^J*(2^J*A*A)*Dₜ + ‖integerFeedbackStressRead N.stress‖*Dₙ) := by
  intro N e A δ₀ targetPrice nativePrice
  let a := materialChartPart e (E₀.amplitude R i)
  have ra : ContDiff ℝ ∞ a := ((E₀.amplitude_data R).2.2.1 i).1
  have hp : WeightedJetBound J v N.domain (fun z : Model => (a z)^2) ((2:ℝ)^J*A*A) := by
    simpa [scaledMaskedMultiplier,maskedCutDerivativeCount,maskedMomentMultiplier,a,A] using
      E₀.selected_mask_prices R i w v bumps within siteSmall (0:Model) 0 J (0:Fin 4)
  have mp : ForcingJet J v N.domain N.domain (fun z : Model => (a z)^2) ((2:ℝ)^J*A*A) :=
    ⟨(ra.pow 2).contDiffOn,(ra.pow 2).contDiffOn.of_le (by simp),hp⟩
  have tc : ContDiffOn ℝ ∞ (fun z => gain • H₁.chartRead i z) N.domain :=
    ((H₁.smooth i).const_smul gain).contDiffOn
  have nc : ContDiffOn ℝ ∞ (fun z => gain • H₁.localPrimary R E₀ order k 0 C i z) N.domain :=
    ((H₁.localPrimary_regular R E₀ order k 0 C i).const_smul gain).contDiffOn
  have tj : ForcingJet J v N.domain N.domain (fun z => gain • H₁.chartRead i z) Dₜ :=
    ⟨tc,tc.of_le (by simp),targetPrice⟩
  have nj : ForcingJet J v N.domain N.domain (fun z => gain • H₁.localPrimary R E₀ order k 0 C i z) Dₙ :=
    ⟨nc,nc.of_le (by simp),nativePrice⟩
  apply ForcingJet.congr N.openDomain Subset.rfl (ForcingJet.sub N.openDomain Subset.rfl
    (ForcingJet.product N.openDomain Subset.rfl mp tj)
    (ForcingJet.linear N.openDomain Subset.rfl (integerFeedbackStressRead N.stress) nj))
  intro z hz
  have square : (a z)^2 = E₀.part i (e.symm z) := by
    change (materialChartPart e (E₀.amplitude R i) z)^2 = _
    rw [materialChartPart_on_target e (E₀.amplitude R i) (N.inside hz)]
    exact (((E₀.amplitude_data R).1 i).2.2.2 (e.symm z)).symm
  change gain • (-(E₀.part i (e.symm z) • δ₀ z)) = (a z)^2 • _ - _
  rw [square]
  exact H₁.scaled_placed_forcing_read R E₀ order k C gain i z hz

theorem ReachedGaussianTarget.placed_native_from_scaled (order k J : ℕ) (C gain : ℝ)
    (pos : 0<gain) (i : ↥E₀.labels) (v : {s:ℝ // 0<s})
    (F : ↥E₀.labels → QuarticMeanField n M)
    (germ : E₀.PlacedMaterialGerms R order k C H₁.tensorField F)
    (upper lower frame B : ℝ) (row : Fin h → ℝ) (hl : 0<lower) :
    let N := E₀.equation R i
    let e := site.chart (owner i.val)
    let Fc := site.G ∘ (e.symm : Model→M)
    let cols := fun j : Fin h => fun z : Model => N.frame z (EuclideanSpace.single j 1)
    let delta := N.materialMeanDifference (E₀.cover R i) (E₀.table R order i)
      H₁.tensorField (if k=0 then C else 0) 0
    let force := fun z => -(E₀.part i (e.symm z) • delta z)
    (∀ j,ContDiffOn ℝ ∞ (normalizedNormalShapeRow site.slope Fc (cols j)) N.domain) →
    (∀ z∈N.domain,normalRowEntryMap site.slope Fc cols z ∈ FirstJetClass.firstJets upper lower) →
    (∀ j,WeightedJetBound (J+1) v N.domain (normalizedNormalShapeRow site.slope Fc (cols j)) (row j)) →
    JetBudget (J+1) v N.domain N.domain N.frame frame →
    ForcingJet (J+1) v N.domain N.domain (fun z=>gain • force z) B →
    ForcingJet J v N.domain N.domain (fderiv ℝ ((F i).field ∘ (e.symm : Model→M)))
      ((normalMeanGeometryPrice n J lower (∑ j,row j) frame *
        (‖normalMeanStressReader N.stress‖*(gain⁻¹*B)))/(v:ℝ)) := by
  intro N e Fc cols delta force shape guard rows fr scaled
  have plain : ForcingJet (J+1) v N.domain N.domain force (gain⁻¹*B) := by
    have a := ForcingJet.scale N.openDomain (Subset.rfl : N.domain⊆N.domain) gain⁻¹ scaled
    rw [abs_of_pos (inv_pos.mpr pos)] at a
    apply ForcingJet.congr N.openDomain Subset.rfl a
    intro z _
    change force z = gain⁻¹ • (gain • force z)
    rw [smul_smul,inv_mul_cancel₀ pos.ne',one_smul]
  let «D» := E₀.collarEquation R i
  let Q : NormalMeanChart S h site.G e site.slope := {«D» with
    forcing := force
    forcingSmooth := plain.smooth
    vanishes := by
      intro z hz off
      have no : E₀.part i (e.symm z)=0 := by
        by_contra nz
        have h := (E₀.subordinate i (subset_tsupport (E₀.part i : M→ℝ) nz)).2
        rw [e.right_inv (N.inside hz)] at h
        exact off (Metric.mem_closedBall.mpr
          ((Metric.mem_ball.mp h).le.trans (half_le_self (E₀.buffer i.val).1.le)))
      change -(E₀.part i (e.symm z) • delta z)=0
      rw [no,zero_smul,neg_zero] }
  let read := normalMeanStressReader N.stress
  have sf := ForcingJet.neg N.openDomain (Subset.rfl : N.domain⊆N.domain)
    (ForcingJet.linear N.openDomain (Subset.rfl : N.domain⊆N.domain) read plain)
  let cost : RealizedNormalMean.SourcePrices Q J v := {
    upper:=upper, lower:=lower, forcing:=‖read‖*(gain⁻¹*B), frame:=frame, row:=row,
    positive:=hl, shape:=shape, classBound:=guard, rowJets:=rows,
    forcingJets:=sf.budget.2, frameJets:=fr }
  have kills (z:Model) (hz:z∈Q.domain) (a:S) (ha:a∈(Q.row z).ker) : Q.forcing z a=0 := by
    change -(E₀.part i (e.symm z)*delta z a)=0
    rw [show delta z a=0 from N.materialMeanDifference_kills_kernel (E₀.cover R i)
      (E₀.table R order i) H₁.tensorField (if k=0 then C else 0) 0 z hz a ha,mul_zero,neg_zero]
  have jet := RealizedNormalMean.placed_native_velocity Q cost (F i) kills (fun z hz=>germ i z hz)
  rw [normalMean_positionPrice_eq Q cost] at jet
  exact jet

private theorem material_real_strain_symmetric (P:QuarticMeanField n M)
    (ob:OpenPartialHomeomorph M Model) (z u v:Model) :
    chartTensorField ob (linearStrain (I:=IM) site.σ site.reference P.field) z u v=
      chartTensorField ob (linearStrain (I:=IM) site.σ site.reference P.field) z v u := by
  let a:=actualVelocity (I:=IM) site.reference (ob.symm z)
  let b:=actualVelocity (I:=IM) P.field (ob.symm z)
  let s:=inverseChartTangent ob z u
  let t:=inverseChartTangent ob z v
  change site.σ⁻¹*(inner ℝ (a s) (b t)+inner ℝ (b s) (a t))=
    site.σ⁻¹*(inner ℝ (a t) (b s)+inner ℝ (b t) (a s))
  apply congrArg (fun z : ℝ => site.σ⁻¹ * z)
  exact (add_comm _ _).trans (congrArg₂ (· + ·) (real_inner_comm (a t) (b s))
    (real_inner_comm (b t) (a s)))

private theorem material_symmetric_stress_injective (tensor:S≃ₗ[ℝ]SymmetricSquare Model)
    {A B:ChartForm Model} (a:∀u v,A u v=A v u) (b:∀u v,B u v=B v u)
    (same:integerFeedbackStressRead tensor A=integerFeedbackStressRead tensor B) : A=B := by
  ext u v
  have h:=congrArg (fun c:StrongDual ℝ S=>c (tensor.symm (symmetricSquareProduct Model u v))) same
  simp only [integerFeedbackStressRead_product,a v u,b v u] at h
  linarith

/-- The triangle is the original demand minus the strain of one finite
family of physical normal fields. The same family works in every observing
chart and for every subsequent width. -/
theorem ReachedGaussianPartition.triangular_physical_leading_with_germs (order p:ℕ) (C:ℝ) :
    let stages:=E₀.sharedTargets R order C
    ∃P:Fin (p+1)→↥E₀.labels→QuarticMeanField n M,
      (∀j i,tsupport (P j i).field⊆tsupport (E₀.amplitude R i)) ∧
      (∀j,E₀.PlacedMaterialGerms R order j.val C (stages j.val).tensorField (P j)) ∧
      ∀ (d:ℝ) (o:L),
        let ob:=site.chart o
        let means:=fun j:Fin (p+1)=>materialScaledMean (d^j.val) (finiteNormalMean Finset.univ (P j))
        let target:=chartTensorField ob site.demand.val
        let strain:=chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
          (finiteNormalMean Finset.univ means).field)
        let tri:=fun z=>∑j:Fin (p+1),d^j.val • ∑l∈Finset.range (p-j.val+1),d^l •
          ∑i:↥E₀.labels,chartTensorField ob ((stages j.val).contribution R E₀ order j.val l C i).val z
        EqOn (target-strain) tri ob.target ∧ ∀k:ℕ,EqOn (iteratedFDerivWithin ℝ k (target-strain) ob.target)
          (iteratedFDerivWithin ℝ k tri ob.target) ob.target := by
  classical
  intro stages
  obtain ⟨P,support,germs,placed⟩:=E₀.physical_diagonal_placement_with_germs R order C
  refine ⟨fun j=>P j.val,fun j=>support j.val,fun j=>germs j.val,?_⟩
  intro d o ob means target strain tri
  have equal:EqOn (target-strain) tri ob.target:=by
    intro z hz
    let T:=target z
    let U:=fun k:ℕ=>finiteNormalMean Finset.univ (P k)
    let S₁:=fun k:ℕ=>chartTensorField ob (linearStrain (I:=IM) site.σ site.reference (U k).field) z
    let F:=fun (j l:ℕ)=>∑i:↥E₀.labels,chartTensorField ob
      ((stages j).contribution R E₀ order j l C i).val z
    have diag (k:ℕ):S₁ k+(∑l:Fin (k+1),F (k-l.val) l.val)=if k=0 then T else 0:=by
      apply material_symmetric_stress_injective tensor
      · intro u v
        simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply]
        rw [material_real_strain_symmetric (site:=site) (U k) ob z u v]
        congr 1
        apply Finset.sum_congr rfl
        intro l _
        simp only [F,ContinuousLinearMap.sum_apply]
        exact Finset.sum_congr rfl (fun i _=>(((stages _).contribution R E₀ order _ _ C i).property _).eq (inverseChartTangent ob z u) (inverseChartTangent ob z v))
      · intro u v
        split_ifs
        · exact (site.demand.property _).eq _ _
        · rfl
      · have law:=(placed k o).1 hz
        by_cases hk:k=0
        · simpa only [map_add,map_sum,F,S₁,U,T,stages,if_pos hk,Function.comp_apply] using law
        · simpa only [map_add,map_sum,map_zero,F,S₁,U,T,stages,if_neg hk,Function.comp_apply] using law
    have total:strain z=∑k:Fin (p+1),d^k.val • S₁ k.val:=by
      ext u v
      have law:=(finite_normal_mean_strain Finset.univ means site.reference site.σ).2
        (ob.symm z) (inverseChartTangent ob z u) (inverseChartTangent ob z v)
      apply law.trans
      simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (fun b:ChartForm Model=>b u v) (material_scaled_strain (site:=site)
        (d^k.val) (U k.val) ob z)
    have triangle:tri z=∑k:Fin (p+1),d^k.val • ∑l:Fin (k.val+1),F (k.val-l.val) l.val:=by
      let f:=fun j l:ℕ=>d^(j+l) • F j l
      calc
        _=∑j:Fin (p+1),∑l:Fin (p-j.val+1),f j.val l.val:=by
          apply Finset.sum_congr rfl
          intro j _
          rw [Fin.sum_univ_eq_sum_range,Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro l _
          simp only [f,pow_add,smul_smul]
        _=∑k:Fin (p+1),∑l:Fin (k.val+1),f (k.val-l.val) l.val:=material_triangle_by_degree p f
        _=_:=by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro l _
          have eqn:k.val-l.val+l.val=k.val:=Nat.sub_add_cancel (by have :=l.isLt; omega)
          simp only [f,eqn]
    change target z-strain z=_
    apply sub_eq_iff_eq_add.mpr
    rw [total,triangle,←Finset.sum_add_distrib]
    have paid:∀k:Fin (p+1),d^k.val • (∑l:Fin (k.val+1),F (k.val-l.val) l.val)+d^k.val • S₁ k.val=
        (if k.val=0 then T else 0):=by
      intro k
      rw [←smul_add,add_comm,diag]
      by_cases zero:k.val=0 <;> simp [zero]
    simp only [paid]
    rw [Fin.sum_univ_succ]
    simp [T]
  exact ⟨equal,fun k=>equal.iteratedFDerivWithin (𝕜:=ℝ) k⟩

theorem ReachedGaussianPartition.triangular_physical_leading (order p:ℕ) (C:ℝ) :
    let stages:=E₀.sharedTargets R order C
    ∃P:Fin (p+1)→↥E₀.labels→QuarticMeanField n M,
      (∀j i,tsupport (P j i).field⊆tsupport (E₀.amplitude R i)) ∧
      ∀ (d:ℝ) (o:L),
        let ob:=site.chart o
        let means:=fun j:Fin (p+1)=>materialScaledMean (d^j.val) (finiteNormalMean Finset.univ (P j))
        let target:=chartTensorField ob site.demand.val
        let strain:=chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
          (finiteNormalMean Finset.univ means).field)
        let tri:=fun z=>∑j:Fin (p+1),d^j.val • ∑l∈Finset.range (p-j.val+1),d^l •
          ∑i:↥E₀.labels,chartTensorField ob ((stages j.val).contribution R E₀ order j.val l C i).val z
        EqOn (target-strain) tri ob.target ∧ ∀k:ℕ,EqOn (iteratedFDerivWithin ℝ k (target-strain) ob.target)
          (iteratedFDerivWithin ℝ k tri ob.target) ob.target := by
  intro stages
  obtain ⟨P,support,_,paid⟩ := E₀.triangular_physical_leading_with_germs R order p C
  exact ⟨P,support,paid⟩

/-- Transferring a normalized material field back to its unscaled
physical coordinates preserves every derivative with the reciprocal
constant. The multiplier is a single positive real on the entire chart. -/
theorem unscale_material_source {V₀:Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    {J:ℕ} {O:Set Model} (op:IsOpen O) (F:Model→V₀) (smooth:ContDiffOn ℝ ∞ F O)
    (v:{s:ℝ//0<s}) (k:ℕ) (B:ℝ)
    (price:WeightedJetBound J v O (fun z=>(v:ℝ)^k • F z) B) :
    WeightedJetBound J v O F (B/(v:ℝ)^k) := by
  have positive:0<(v:ℝ)^k:=pow_pos v.property k
  refine ⟨div_nonneg price.1 positive.le,?_⟩
  intro l hl z hz
  have equal:=price.2 l hl z hz
  rw [iteratedFDeriv_const_smul_apply' ((smooth.contDiffAt (op.mem_nhds hz)).of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_pos positive] at equal
  apply (le_div_iff₀ positive).2
  simpa only [mul_comm,mul_left_comm,mul_assoc] using equal

/-- A single step of the physical triangular recursion in normalized
coordinates. The previous density in degree j−b contributes to width
degree b+1. The two exponents add to j+1 before moving either slot
to the observing chart. -/
theorem ReachedGaussianPartition.feedback_from_native_densities (order j J:ℕ) (C:ℝ)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (count:ℕ) (rate value mass joint:ℝ) (positive:0<rate) (mpos:1≤mass)
    (counts:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (density:Fin (j+1)→ℝ) (nn:∀b,0≤density b) :
    let o:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let stages:=E₀.sharedTargets R order C
    let prev:=fun b:Fin (j+1)=>(j+1)-(b.val+1)
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (J+1)).choose
    let ampFee:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    let bill:=fun b:Fin (j+1)=>materialTensorPullbackPrice J A*((1+mass*density b)*
      nativeMaterialCoefficientPrice n count J (b.val+1) ampFee mass joint rate value positive)
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(b:Fin (j+1)) (i:↥E₀.labels) a,WeightedJetBound (J+(b.val+1)) v (o i)
      (fun z=>(v:ℝ)^(prev b) • (stages (prev b)).densityRead R E₀ order (prev b) C i a z) (density b)) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice (J+(j+1)) v K joint) →
    ∀i:↥E₀.labels,WeightedJetBound J v (o i)
      (fun z=>(v:ℝ)^(j+1) • (stages (j+1)).chartRead i z)
      (‖integerFeedbackStressRead tensor‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*∑b,bill b)) := by
  classical
  intro o stages prev A ampFee bill lawMass sheetMass weights gauss observer
  have trans:1≤A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart
    site.window (fun l=>(site.closed l).isCompact) site.inside (J+1)).choose_spec.1
  have T:0≤materialTensorPullbackPrice J A:=by
    have np:0≤A:=zero_le_one.trans trans
    dsimp only [materialTensorPullbackPrice]
    positivity
  have cost (b:Fin (j+1)):0≤bill b:=mul_nonneg T
    (mul_nonneg (by have m:0≤mass:=zero_le_one.trans mpos; have d:=nn b; positivity)
      (nativeMaterialCoefficientPrice_nonneg _ _ _ _ _ _ _ _ _ mpos positive))
  have stress:(E₀.equation R observer).stress=tensor:=(R observer.val).tensor_eq
  have read:‖integerFeedbackStressRead tensor‖=‖integerFeedbackStressRead (E₀.equation R observer).stress‖:=
    congrArg (fun t:S≃ₗ[ℝ]SymmetricSquare Model=>‖integerFeedbackStressRead t‖) stress.symm
  rw [read]
  apply E₀.feedback_from_observed_rows R order j C observer w v bumps J bill cost
  intro b i z hz live p hp
  let Hᵢ:=stages (prev b)
  let k:=b.val+1
  have deg:k≤j+1:=b.isLt
  have sum:prev b+k=j+1:=Nat.sub_add_cancel deg
  have fees (a:Fin (R i.val).packet.count):WeightedJetBound (J+k) v (o i)
      (Hᵢ.densityRead R E₀ order (prev b) C i a) (density b/(v:ℝ)^(prev b)):=
    unscale_material_source (E₀.equation R i).openDomain _ (Hᵢ.densityRead_spec R E₀ order (prev b) C i a).1.contDiffOn
      v _ _ (weights b i a)
  have gaussian:∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (J+k) v K joint:=by
    intro K fits a size co same l
    have r:=gauss i K fits a size co same l
    exact ⟨r.1,fun m hm=>r.2 m (hm.trans (Nat.add_le_add_left deg J))⟩
  have native:=Hᵢ.normalized_native_tensor R E₀ order (prev b) k C i count (counts i) (cut i)
    rate value positive (damping i) J w v within one bumps siteSmall mass (density b) joint mpos (nn b)
    (lawMass i) (sheetMass i) fees gaussian
  rw [sum] at native
  have obs:z∈CenteredGaussianMenu.sourceInterior site (owner observer.val):=
    (R observer.val).source (subset_closure hz)
  have result:=Hᵢ.active_pullback_price R E₀ order (prev b) k C i (owner observer.val) w v bumps
    siteSmall one ((v:ℝ)^(j+1)) J _ native z obs live
  exact result.2 p hp z (mem_singleton z)

end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
