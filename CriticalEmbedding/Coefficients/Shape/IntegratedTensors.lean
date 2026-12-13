import CriticalEmbedding.Coefficients.Shape.PaddedBand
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

theorem ReachedGaussianPartition.positive_mean_symmetric (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (d:ℝ) (z u v:Model) :
    E₀.positiveBandMean R order p C par band i a u v d z =
      E₀.positiveBandMean R order p C par band i a v u d z := by
  apply integral_congr_ae
  filter_upwards [] with y
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [reachedPositiveHermitianRead_scale,reachedPositiveHermitianRead_scale]
  apply congrArg (_ * ·)
  dsimp only [materialPlanHermitianRead]
  apply congrArg (_ * ·)
  change (1/2:ℝ)*(inner ℝ _ _+inner ℝ _ _)=(1/2:ℝ)*(inner ℝ _ _+inner ℝ _ _)
  apply congrArg ((1/2:ℝ) * ·)
  exact congrArg₂ (·+·) (real_inner_comm _ _) (real_inner_comm _ _)

theorem ReachedGaussianPartition.positive_mean_off (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (d:ℝ) (z u v:Model)
    (hz:z∈(site.chart (owner i.val)).target)
    (off:(site.chart (owner i.val)).symm z∉tsupport (E₀.amplitude R i)) :
    E₀.positiveBandMean R order p C par band i a u v d z=0 := by
  let e:=site.chart (owner i.val)
  let α:=E₀.amplitude R i
  let sm:=((E₀.amplitude_data R).1 i).1
  have zero:α (e.symm z)=0:=image_eq_zero_of_notMem_tsupport off
  have germ:α ∘ (e.symm:Model→M)=ᶠ[𝓝 z] (0:Model→ℝ):=by
    have «near»:∀ᶠ t in 𝓝 z,e.symm t∉tsupport α:=
      (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hz)).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds off)
    exact «near».mono fun _ ht=>image_eq_zero_of_notMem_tsupport ht
  have dz:fderiv ℝ (α ∘ (e.symm:Model→M)) z=0:=by rw [germ.fderiv_eq (𝕜:=ℝ)]; simp
  have cut {Θ:Type} (V:GlobalSamplingPrimary Θ n M) (θ:Θ) :
      (materialAmplitudePrimary V α sm).chartMean e θ z u v=0:=by
    rw [materialAmplitudePrimary_mean V α sm e (original_mixed_chart_maximal (site:=site) _) θ hz]
    simp [zero,dz]
  unfold ReachedGaussianPartition.positiveBandMean
  simp_rw [reachedPositiveHermitianRead_scale,materialPlanHermitianRead,cut]
  simp

/-- The continuous positive primary in one physical room, reconstructed
from both native basis slots of the original angular and volume integral. -/
def ReachedGaussianPartition.integratedRoomForm (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (d:ℝ) (z:Model) : ChartForm Model :=
  materialSlotForm (fun ab:Fin n×Fin n=>∑a,E₀.positiveBandMean R order p C par band i a
    (nativeSlotBasis n ab.1) (nativeSlotBasis n ab.2) d z)

/-- Evaluation on arbitrary directions commutes with both integrals forming
the native positive tensor. The scalar integrals are evaluated on precisely
the same occupied centers and the same angular law as the physical plan. -/
theorem ReachedGaussianPartition.integrated_room_directions (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (admitted:∀a,E₀.admitsBand R order par x h i a)
    (paid:∀a,∀c∈closedBall (R i.val).center (E₀.width i.val),0≤E₀.actualStrength R order p C i a (Real.sqrt (h^x)) c)
    (z:Model) (inside:z∈ball (R i.val).center (E₀.width i.val/2)) (u v:Model) :
    let d:=Real.sqrt (h^x)
    E₀.integratedRoomForm R order p C par band i d z u v=
      ∑a,E₀.positiveBandMean R order p C par band i a u v d z := by
  classical
  intro d
  by_cases occupied:Nonempty (Fin n)
  · let test:=Classical.choice occupied
    let e:=site.chart (owner i.val)
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let P:=(R i.val).packet
    let α:=E₀.amplitude R i
    let sm:=((E₀.amplitude_data R).1 i).1
    let b:=nativeSlotBasis n
    letI : CompactSpace P.commonBody:=isCompact_iff_compactSpace.mp Q.compactAngle
    letI := Q.law₀_finite
    let packet:=fun (a:Fin P.count) (c:Model) (θ:P.commonBody)=>
      let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
        (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
      let y:=siteOffset d z c
      let center:=z-d•y
      let V:=materialAmplitudePrimary ((Q.plan a).family d center) α sm
      let strength:=E₀.actualStrength R order p C i a d
      (unit.density (θ.val,(d,center))*((Q.menu a).mark θ (d,center)).weight) •
        (V.reweight (fun _=>max 0 (strength center))).chartMean e θ z
    let H:=fun (a:Fin P.count) (c:Model)=>∫θ: P.commonBody,packet a c θ ∂Q.law₀
    let total:=fun a:Fin P.count=>(d^n)⁻¹ • ∫c in K,H a c
    have assemble (F:ChartForm Model):materialSlotAssembler (fun ab:Fin n×Fin n=>F (b ab.1) (b ab.2))=F:=by
      apply chartForm_eq_of_slots
      intro l m
      exact materialSlotForm_read _ l m
    have angle (a:Fin P.count) (c:Model) (hc:c∈K):Integrable (packet a c) Q.law₀:=by
      have mapped:Continuous (fun θ:P.commonBody=>fun ab:Fin n×Fin n=>packet a c θ (b ab.1) (b ab.2)):=by
        apply continuous_pi
        intro ab
        exact (E₀.positiveBandMean_center_receipt R order p C par band hh i a (admitted a) test
          (b ab.1) (b ab.2) (paid a)).2.1 z inside c hc
      have same:(packet a c)=materialSlotAssembler (n:=n) ∘
          (fun θ:P.commonBody=>fun ab:Fin n×Fin n=>packet a c θ (b ab.1) (b ab.2)):=
        funext fun θ=>(assemble (packet a c θ)).symm
      rw [same]
      exact (materialSlotAssembler.continuous.comp mapped).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
    have angle_read (a:Fin P.count) (c:Model) (hc:c∈K) (U V:Model):
        H a c U V=∫θ,packet a c θ U V ∂Q.law₀:=
      (materialBasisSlot U V).integral_comp_comm (angle a c hc)
    have centers (a:Fin P.count):IntegrableOn (H a) K:=by
      have mapped:ContinuousOn (fun c=>fun ab:Fin n×Fin n=>H a c (b ab.1) (b ab.2)) K:=by
        apply continuousOn_pi.mpr
        intro ab
        have reg:=(E₀.positiveBandMean_center_receipt R order p C par band hh i a (admitted a) test
          (b ab.1) (b ab.2) (paid a)).2.2.1 z inside
        exact reg.congr (fun c hc=>angle_read a c hc (b ab.1) (b ab.2))
      have same:H a=materialSlotAssembler (n:=n) ∘
          (fun c=>fun ab:Fin n×Fin n=>H a c (b ab.1) (b ab.2)):=
        funext fun c=>(assemble (H a c)).symm
      rw [same]
      exact ((materialSlotAssembler.continuous.comp_continuousOn mapped).integrableOn_compact
        (isCompact_closedBall _ _))
    have read (a:Fin P.count) (U V:Model):total a U V=E₀.positiveBandMean R order p C par band i a U V d z:=by
      have value:=(E₀.positiveBandMean_center_receipt R order p C par band hh i a (admitted a) test U V
        (paid a)).1 z inside
      rw [value]
      change (d^n)⁻¹*((∫c in K,H a c) U V)=_
      rw [show (∫c in K,H a c) U V=∫c in K,H a c U V from
        (materialBasisSlot U V).integral_comp_comm (centers a)]
      apply congrArg ((d^n)⁻¹ * ·)
      apply setIntegral_congr_fun (isClosed_closedBall.measurableSet)
      intro c hc
      exact angle_read a c hc U V
    have matrix:E₀.integratedRoomForm R order p C par band i d z=∑a,total a:=by
      apply chartForm_eq_of_slots
      intro l m
      change materialSlotForm _ (b l) (b m)=_
      rw [materialSlotForm_read]
      simp only [ContinuousLinearMap.sum_apply,read]
    rw [matrix]
    simp only [ContinuousLinearMap.sum_apply,read]
  · letI:IsEmpty (Fin n):=⟨fun k=>occupied ⟨k⟩⟩
    have zero:u=0:=by simpa using ((nativeSlotBasis n).sum_repr u).symm
    subst u
    simp [ReachedGaussianPartition.positiveBandMean,reachedPositiveHermitianRead]


theorem ReachedGaussianPartition.integrated_room_symmetric (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (d:ℝ) (z u v:Model) :
    E₀.integratedRoomForm R order p C par band i d z u v=E₀.integratedRoomForm R order p C par band i d z v u := by
  apply materialSlotForm_symmetric
  intro a b
  exact Finset.sum_congr rfl (fun k _=>E₀.positive_mean_symmetric R order p C par band i k d z _ _)

/-- The integrated room has both original tangent slots and is extended
by zero outside the source of its physical chart. -/
def ReachedGaussianPartition.integratedRoomTensor (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (d:ℝ) : SymmetricTensorSection (I:=IM) (M:=M) :=
  materialPatchTensor (site.chart (owner i.val)) (E₀.integratedRoomForm R order p C par band i d)
    (E₀.integrated_room_symmetric R order p C par band i d)

theorem ReachedGaussianPartition.integrated_room_off (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (d:ℝ) (z:Model) (hz:z∈(site.chart (owner i.val)).target)
    (off:(site.chart (owner i.val)).symm z∉tsupport (E₀.amplitude R i)) :
    E₀.integratedRoomForm R order p C par band i d z=0 := by
  apply chartForm_eq_of_slots
  intro a b
  change materialSlotForm _ _ _=0
  rw [materialSlotForm_read]
  exact Finset.sum_eq_zero (fun k _=>E₀.positive_mean_off R order p C par band i k d z _ _ hz off)

theorem ReachedGaussianPartition.integrated_room_smooth (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (admitted:∀a,E₀.admitsBand R order par x h i a)
    (paid:∀a,∀c∈closedBall (R i.val).center (E₀.width i.val),0≤E₀.actualStrength R order p C i a (Real.sqrt (h^x)) c) :
    let d:=Real.sqrt (h^x)
    let V:=ball (R i.val).center (E₀.width i.val/2)
    ContDiffOn ℝ ∞ (E₀.integratedRoomForm R order p C par band i d) V ∧
      ContDiffOn ℝ ∞ (E₀.integratedRoomForm R order p C par band i d) (site.chart (owner i.val)).target := by
  intro d V
  let e:=site.chart (owner i.val)
  let α:=E₀.amplitude R i
  have localSmooth:ContDiffOn ℝ ∞ (E₀.integratedRoomForm R order p C par band i d) V:=by
    apply materialSlotForm_smooth
    intro a b
    exact ContDiffOn.sum (s:=Finset.univ) (fun k _=>(E₀.positiveBandMean_center_jets R order p C par
      band hh i k (admitted k) a (nativeSlotBasis n a) (nativeSlotBasis n b) (paid k)).1)
  refine ⟨localSmooth,?_⟩
  intro z hz
  by_cases live:e.symm z∈tsupport α
  · have h:=E₀.subordinate i (by rwa [←((E₀.amplitude_data R).1 i).2.2.1])
    have inside:z∈V:=by simpa only [e.right_inv hz] using h.2
    exact (localSmooth.contDiffAt (isOpen_ball.mem_nhds inside)).contDiffWithinAt
  · have gone:∀ᶠ t in 𝓝 z,e.symm t∉tsupport α:=
      (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hz)).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds live)
    have field:E₀.integratedRoomForm R order p C par band i d=ᶠ[𝓝 z] 0:=by
      filter_upwards [gone,e.open_target.mem_nhds hz] with y off inside
      exact E₀.integrated_room_off R order p C par band i d y inside off
    exact (contDiffAt_const.congr_of_eventuallyEq field).contDiffWithinAt


def physicalTriangleBasisFee (p N count:ℕ) (u₀ u₁:Fin n) (A mass joint rate value ν:ℝ)
    (hr:0<rate) (hν:0<ν) (prices:ℕ→ℝ) : ℝ :=
  let u:=nativeSlotBasis n u₀
  let v:=nativeSlotBasis n u₁
  let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*A*A)
  (count:ℝ)*(∑j:Fin (p+1),|physicalPaddedTaylorPrice N (p-j.val) u v u₀ mask mass
    (prices j.val) joint rate value ν hr hν|)+
    ∑j:Fin (p+1),∑b:Fin 4,‖materialBasisSlot u v‖*((1+mass*|prices j.val|)*
      nativeMaterialCoefficientPrice n count N (p-j.val+1+b.val) A mass joint rate value hr)

/-- Price of one continuous positive-primary band in all the material
observing charts of a fixed atlas. It uses the template label count and
the original observation windows and can be evaluated before a state is selected. -/
def physicalPositivePrimaryFee {L₀:Type*} [Fintype L₀] (base:BufferedScalarAtlas L₀ n M)
    (geometry:MixedPriceGeometry base) (p N count:ℕ) (mass joint rate value ν:ℝ)
    (hr:0<rate) (hν:0<ν) (prices:ℕ→ℝ) : ℝ :=
  let amp:=materialNativeAmplitudePrice base geometry (N+1)
  let A:=(compact_material_native_transition_price base.chart base.smoothChart geometry.window
    (fun l=>(geometry.closed l).isCompact) geometry.inside (N+1)).choose
  let basisFee:=fun ab:Fin n×Fin n=>physicalTriangleBasisFee p N count ab.1 ab.2 amp mass joint
    rate value ν hr hν prices
  (physicalMaterialOverlap (n:=n) M L₀:ℝ)*materialTensorPullbackPrice N A*
    (‖materialSlotAssembler (n:=n)‖*∑ab,|basisFee ab|)

/-- One fee for both prescribed powers, with a unit margin that also
controls the ratio of the positive wavelength to the material chart scale. -/
def physicalPositivePrimaryPairFee {L₀:Type*} [Fintype L₀] (base:BufferedScalarAtlas L₀ n M)
    (geometry:MixedPriceGeometry base) (p N count:ℕ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (mass joint rate value:ℝ) (positive:0<rate) (prices:ℕ→ℝ) : ℝ :=
  let fee:=fun x (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)=>
    physicalPositivePrimaryFee base geometry p N count mass joint rate value (2*par.β/x)
      positive (physical_band_radius par band).1 prices
  max 1 (max (fee _ (Or.inl rfl)) (fee _ (Or.inr rfl)))

theorem physicalPositivePrimaryFee_le_pair {L₀:Type*} [Fintype L₀] (base:BufferedScalarAtlas L₀ n M)
    (geometry:MixedPriceGeometry base) (p N count:ℕ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (mass joint rate value:ℝ) (positive:0<rate) (prices:ℕ→ℝ) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) :
    physicalPositivePrimaryFee base geometry p N count mass joint rate value (2*par.β/x)
      positive (physical_band_radius par band).1 prices ≤
      physicalPositivePrimaryPairFee base geometry p N count par mass joint rate value positive prices := by
  rcases band with rfl|rfl
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The room error as a bilinear form. Its polynomial has exactly the
indices used in the physical strain equation. -/
def ReachedGaussianPartition.roomTriangleError (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (d:ℝ) (z:Model) : ChartForm Model :=
  let stages:=E₀.sharedTargets R order C
  E₀.integratedRoomForm R order p C par band i d z-
    ∑j:Fin (p+1),d^j.val • ∑l∈Finset.range (p-j.val+1),d^l •
      (stages j.val).localPrimary R E₀ order j.val l C i z

private theorem ReachedGaussianPartition.room_triangle_regular (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (admitted:∀a,E₀.admitsBand R order par x h i a)
    (paid:∀a,∀c∈closedBall (R i.val).center (E₀.width i.val),0≤E₀.actualStrength R order p C i a (Real.sqrt (h^x)) c) :
    ContDiffOn ℝ ∞ (E₀.roomTriangleError R order p C par band i (Real.sqrt (h^x))) (site.chart (owner i.val)).target := by
  apply ((E₀.integrated_room_smooth R order p C par band hh i admitted paid).2).sub
  apply ContDiffOn.sum (s:=Finset.univ)
  intro j _
  apply ContDiffOn.const_smul
  apply ContDiffOn.sum
  intro l _
  exact (((E₀.sharedTargets R order C j.val).localPrimary_regular R E₀ order j.val l C i).contDiffOn).const_smul _

/-- A single physical chart price controls the entire integrated two-slot
error. The finite constant uses only the native tangent basis and the
prepaid label bound. -/
theorem ReachedGaussianPartition.room_tensor_triangle_price (order p N J:ℕ) (orderPaid:N+p+5≤J)
    (C:ℝ) (i:↥E₀.labels) (count:ℕ) (counted:(R i.val).packet.count≤count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (hh:0<h) (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass joint:ℝ) (mpos:1≤mass) (prices:ℕ→ℝ) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    let c:=(R i.val).center
    let width:=E₀.width i.val
    let O:=(E₀.equation R i).domain
    let V:=ball c (width/2)
    let d:=Real.sqrt (h^x)
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let ν:=2*P.β/x
    let fee:=fun ab:Fin n×Fin n=>physicalTriangleBasisFee p N count ab.1 ab.2 A mass joint
      rate value ν positive (physical_band_radius P band).1 prices
    G.law₀.real univ≤mass → (∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀j≤p,∀a,WeightedJetBound (J-j) w O (fun z=>(w:ℝ)^j •
      (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    (∀a,E₀.admitsBand R order P x h i a)→d≤w →
    (∀a,∀z∈closedBall c width,0≤E₀.actualStrength R order p C i a d z) →
    WeightedJetBound N w V (E₀.roomTriangleError R order p C P band i d)
      ((d/(w:ℝ))^(p+1)*(‖materialSlotAssembler (n:=n)‖*∑ab,|fee ab|)) := by
  classical
  intro G stages c width O V d A ν fee lawMass sheetMass gaussian weights bandAdmitted within floor
  let g:=E₀.roomTriangleError R order p C P band i d
  let e:=site.chart (owner i.val)
  let slots:=fun (ab:Fin n×Fin n) (z:Model)=>g z (nativeSlotBasis n ab.1) (nativeSlotBasis n ab.2)
  let t:=d/(w:ℝ)
  have tn:0≤t:=div_nonneg (Real.sqrt_nonneg _) w.property.le
  have sub:V⊆e.target:=fun z hz=>((E₀.buffer i.val).2 (closedBall_subset_closedBall
    (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))).2
  have reg:=E₀.room_triangle_regular R order p C P band hh i bandAdmitted floor
  have regular (ab:Fin n×Fin n):ContDiffOn ℝ ∞ (slots ab) V:=
    (((reg.mono sub).clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  let total:=t^(p+1)*∑ab:Fin n×Fin n,|fee ab|
  have nonneg:0≤total:=mul_nonneg (pow_nonneg tn _) (Finset.sum_nonneg (fun ab _=>abs_nonneg _))
  have per (ab:Fin n×Fin n):WeightedJetBound N w V (slots ab) total:=by
    let u:=nativeSlotBasis n ab.1
    let v:=nativeSlotBasis n ab.2
    let raw:=fun z=> (∑a,E₀.positiveBandMean R order p C P band i a u v d z)-
      ∑j:Fin (p+1),d^j.val*∑l∈Finset.range (p-j.val+1),d^l*
        chartTensorField e ((stages j.val).contribution R E₀ order j.val l C i).val z u v
    have paid:WeightedJetBound N w V raw (t^(p+1)*fee ab):=
      (E₀.triangular_positive_band R order p N J orderPaid C i count counted cut P band rate value
        positive early ab.1 ab.2 w one bumps siteSmall mass joint mpos prices lawMass sheetMass
        gaussian weights h hh bandAdmitted within floor).2
    have eqn:EqOn (slots ab) raw V:=by
      intro z hz
      have charts (j:Fin (p+1)) (l:ℕ):=
        (stages j.val).own_tensor_chart R E₀ order j.val l C i (sub hz)
      simp only [slots,g,ReachedGaussianPartition.roomTriangleError,
        ReachedGaussianPartition.integratedRoomForm,materialSlotForm_read,raw,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,charts,u,v,stages,e]
    have less:=mul_le_mul_of_nonneg_left ((le_abs_self (fee ab)).trans
      (material_fee_le_sum (fun j=>|fee j|) (fun _=>abs_nonneg _) ab)) (pow_nonneg tn _)
    refine ⟨nonneg,?_⟩
    intro k hk z hz
    rw [((eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) eqn).iteratedFDeriv ℝ k).eq_of_nhds]
    exact (paid.2 k hk z hz).trans less
  have many:=weighted_jet_finite_family slots isOpen_ball regular (Subset.rfl : V⊆V) w N total nonneg per
  have all:=weighted_jet_linear_image materialSlotAssembler (fun z ab=>slots ab z) isOpen_ball
    (contDiffOn_pi.mpr regular) (Subset.rfl : V⊆V) w N le_rfl many
  have actual:g=materialSlotAssembler (n:=n) ∘ (fun z ab=>slots ab z):=by
    funext z
    apply chartForm_eq_of_slots
    intro a b
    change g z (nativeSlotBasis n a) (nativeSlotBasis n b)=materialSlotForm (fun ab=>slots ab z) _ _
    rw [materialSlotForm_read]
  rw [show E₀.roomTriangleError R order p C P band i d=g from rfl,actual]
  simpa only [total,mul_left_comm,mul_comm,mul_assoc] using all


def ReachedGaussianPartition.observedRoomTriangle (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (o:L) (d:ℝ) (z:Model) : ChartForm Model :=
  let ob:=site.chart o
  let stages:=E₀.sharedTargets R order C
  chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z-
    ∑j:Fin (p+1),d^j.val • ∑l∈Finset.range (p-j.val+1),d^l •
      chartTensorField ob ((stages j.val).contribution R E₀ order j.val l C i).val z

private theorem ReachedGaussianPartition.observed_triangle_read (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (o:L) (d:ℝ) (z:Model) (hz:z∈(site.chart o).target)
    (active:(site.chart o).symm z∈(site.chart (owner i.val)).source) :
    let g:Model→Model:=(site.chart (owner i.val):M→Model) ∘ ((site.chart o).symm:Model→M)
    E₀.observedRoomTriangle R order p C par band i o d z=
      (E₀.roomTriangleError R order p C par band i d (g z)).bilinearComp (fderiv ℝ g z) (fderiv ℝ g z) := by
  intro g
  let e:=site.chart (owner i.val)
  let ob:=site.chart o
  let stages:=E₀.sharedTargets R order C
  have read (F:Model→ChartForm Model) (sym:∀x u v,F x u v=F x v u):=
    materialPatchTensor_observed e ob (original_mixed_chart_maximal (site:=site) _)
      (original_mixed_chart_maximal (site:=site) _) F sym hz active
  have poly (j:Fin (p+1)) (l:ℕ):
      chartTensorField ob ((stages j.val).contribution R E₀ order j.val l C i).val z=
        ((stages j.val).localPrimary R E₀ order j.val l C i (g z)).bilinearComp (fderiv ℝ g z) (fderiv ℝ g z):=
    read _ ((stages j.val).localPrimary_symmetric R E₀ order j.val l C i)
  have actual:chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z=
      (E₀.integratedRoomForm R order p C par band i d (g z)).bilinearComp (fderiv ℝ g z) (fderiv ℝ g z):=
    read _ (E₀.integrated_room_symmetric R order p C par band i d)
  change chartTensorField ob _ z-∑j:Fin (p+1),d^j.val • ∑l∈Finset.range (p-j.val+1),d^l •
    chartTensorField ob ((stages j.val).contribution R E₀ order j.val l C i).val z=_
  rw [actual]
  simp_rw [poly]
  ext u v
  change _ = (E₀.roomTriangleError R order p C par band i d (g z)) (fderiv ℝ g z u) (fderiv ℝ g z v)
  simp only [ReachedGaussianPartition.roomTriangleError,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply] <;> rfl

theorem ReachedGaussianPartition.observed_triangle_off (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (o:L) (d:ℝ) (z:Model) (hz:z∈(site.chart o).target)
    (off:(site.chart o).symm z∉tsupport (E₀.amplitude R i)) :
    E₀.observedRoomTriangle R order p C par band i o d=ᶠ[𝓝 z] 0 := by
  let e:=site.chart (owner i.val)
  let ob:=site.chart o
  let stages:=E₀.sharedTargets R order C
  have far:∀ᶠ y in 𝓝 z,ob.symm y∉tsupport (E₀.amplitude R i):=
    (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds off)
  filter_upwards [far,ob.open_target.mem_nhds hz] with y gone target
  have actual:chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val y=0:=by
    by_cases hit:ob.symm y∈e.source
    · change chartTensorField ob (materialPatchTensor e _ _).val y=0
      rw [materialPatchTensor_observed e ob (original_mixed_chart_maximal (site:=site) _)
        (original_mixed_chart_maximal (site:=site) _) _ _ target hit]
      rw [E₀.integrated_room_off R order p C par band i d (e (ob.symm y)) (e.map_source hit)
        (by simpa only [e.left_inv hit] using gone)]
      ext u v
      rfl
    · ext u v
      change (if ob.symm y∈e.source then forgetScalarForm _ else 0)
        (inverseChartTangent ob y u) (inverseChartTangent ob y v)=0
      simp [hit]
  have poly (j:Fin (p+1)) (l:ℕ):chartTensorField ob
      ((stages j.val).contribution R E₀ order j.val l C i).val y=0:=
    ((stages j.val).observer_off_amplitude R E₀ order j.val l C i o y target gone).eq_of_nhds
  change chartTensorField ob _ y-∑j:Fin (p+1),d^j.val • ∑l∈Finset.range (p-j.val+1),d^l •
    chartTensorField ob ((stages j.val).contribution R E₀ order j.val l C i).val y=0
  simp [actual,poly]

theorem ReachedGaussianPartition.observed_triangle_regular (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (o:L) (admitted:∀a,E₀.admitsBand R order par x h i a)
    (paid:∀a,∀c∈closedBall (R i.val).center (E₀.width i.val),0≤E₀.actualStrength R order p C i a (Real.sqrt (h^x)) c) :
    ContDiffOn ℝ ∞ (E₀.observedRoomTriangle R order p C par band i o (Real.sqrt (h^x))) (site.chart o).target := by
  let d:=Real.sqrt (h^x)
  let ob:=site.chart o
  let e:=site.chart (owner i.val)
  let F:=E₀.integratedRoomForm R order p C par band i d
  have support:tsupport (E₀.amplitude R i)⊆e.source:=by
    rw [((E₀.amplitude_data R).1 i).2.2.1]
    exact (E₀.subordinate i).trans inter_subset_left
  have actual:=materialPatchTensor_regular e (original_mixed_chart_maximal (site:=site) _) F
    (E₀.integrated_room_symmetric R order p C par band i d)
    (E₀.integrated_room_smooth R order p C par band hh i admitted paid).2 (tsupport (E₀.amplitude R i))
    (isClosed_tsupport _) support (E₀.integrated_room_off R order p C par band i d)
    ob (original_mixed_chart_maximal (site:=site) o)
  apply actual.sub
  apply ContDiffOn.sum (s:=Finset.univ)
  intro j _
  apply ContDiffOn.const_smul
  apply ContDiffOn.sum
  intro l _
  exact ((E₀.sharedTargets R order C j.val).contribution_regular R E₀ order j.val l C i ob
    (original_mixed_chart_maximal (site:=site) o)).const_smul _

theorem ReachedGaussianPartition.observed_triangle_at (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (o:L) (w:{s:ℝ//0<s}) (small:(w:ℝ)≤1)
    (siteSmall:(site.scale:ℝ)≤1) (N:ℕ) (fee:ℝ)
    (admitted:∀a,E₀.admitsBand R order par x h i a)
    (paid:∀a,∀c∈closedBall (R i.val).center (E₀.width i.val),0≤E₀.actualStrength R order p C i a (Real.sqrt (h^x)) c)
    (native:WeightedJetBound N w (ball (R i.val).center (E₀.width i.val/2))
      (E₀.roomTriangleError R order p C par band i (Real.sqrt (h^x))) fee)
    (z:Model) (hz:z∈CenteredGaussianMenu.sourceInterior site o)
    (live:(site.chart o).symm z∈tsupport (E₀.amplitude R i)) :
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
    WeightedJetBound N w ({z}:Set Model) (E₀.observedRoomTriangle R order p C par band i o (Real.sqrt (h^x)))
      (materialTensorPullbackPrice N A*fee) := by
  intro A
  let d:=Real.sqrt (h^x)
  let e:=site.chart (owner i.val)
  let ob:=site.chart o
  let g:Model→Model:=(e:M→Model) ∘ (ob.symm:Model→M)
  let F:=E₀.roomTriangleError R order p C par band i d
  let Ω:=ob.target∩(ob.symm:Model→M) ⁻¹' e.source
  have opened:IsOpen Ω:=ob.isOpen_inter_preimage_symm e.open_source
  have active:=E₀.subordinate i (by rwa [←((E₀.amplitude_data R).1 i).2.2.1])
  have here:z∈Ω:=⟨(interior_subset hz).1,active.1⟩
  have inRoom:g z∈(E₀.equation R i).domain:=((E₀.buffer i.val).2
    (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall active.2))).1
  have src:=(R i.val).source (subset_closure inRoom)
  have inCore:ob.symm z∈site.window (owner i.val):=by
    have h:e.symm (e (ob.symm z))∈site.window (owner i.val):=(interior_subset src).2
    rwa [e.left_inv active.1] at h
  let trans:=compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun l=>(site.closed l).isCompact) site.inside (N+1)
  have pr (l:ℕ) (lo:1≤l) (hi:l≤N+1):‖iteratedFDeriv ℝ l g z‖≤A^l:=
    trans.choose_spec.2 (owner i.val) o (site.center (owner i.val)) (site.center o) site.scale
      siteSmall l lo hi z here.1 ⟨inCore,(interior_subset hz).2⟩
  have sg:ContDiffOn ℝ ∞ g Ω:=maximalTransition_contDiffOn
    (original_mixed_chart_maximal (site:=site) (owner i.val)) (original_mixed_chart_maximal (site:=site) o)
  have atSource:WeightedJetBound N w ({g z}:Set Model) F fee:=by
    refine ⟨native.1,?_⟩
    intro l hl y hy
    have eqn:y=g z:=mem_singleton_iff.mp hy
    simpa only [eqn] using native.2 l hl (g z) active.2
  have pull:=material_tensor_pullback_point_price g F opened e.open_target sg
    (E₀.room_triangle_regular R order p C par band hh i admitted paid) z here (e.map_source active.1)
    w small N trans.choose_spec.1 atSource pr
  have «near»:E₀.observedRoomTriangle R order p C par band i o d=ᶠ[𝓝 z]
      (fun y=>(F (g y)).bilinearComp (fderiv ℝ g y) (fderiv ℝ g y)):=by
    filter_upwards [opened.mem_nhds here] with y hy
    exact E₀.observed_triangle_read R order p C par band i o d y hy.1 hy.2
  refine ⟨pull.1,?_⟩
  intro l hl y hy
  have eqn:y=z:=mem_singleton_iff.mp hy
  subst y
  rw [(«near».iteratedFDeriv ℝ l).eq_of_nhds]
  exact pull.2 l hl z (mem_singleton z)

/-- The placed normal fields are fixed before the width and the choice of
band. Both degree expansions use these same fields. -/
noncomputable def ReachedGaussianPartition.triangleFields (order p:ℕ) (C:ℝ) :
    Fin (p+1)→↥E₀.labels→QuarticMeanField n M :=
  (E₀.triangular_physical_leading_with_germs R order p C).choose


/-- The canonical fields retain the local formula of the same normal
placement used in their tensor identity. No second existential choice is made. -/
theorem ReachedGaussianPartition.triangleFields_germs (order p:ℕ) (C:ℝ) :
    ∀ j:Fin (p+1), E₀.PlacedMaterialGerms R order j.val C
      (E₀.sharedTargets R order C j.val).tensorField (E₀.triangleFields R order p C j) :=
  (E₀.triangular_physical_leading_with_germs R order p C).choose_spec.2.1

theorem ReachedGaussianPartition.triangleFields_support (order p:ℕ) (C:ℝ) :
    ∀ (j:Fin (p+1)) i,tsupport (E₀.triangleFields R order p C j i).field ⊆
      tsupport (E₀.amplitude R i) :=
  (E₀.triangular_physical_leading_with_germs R order p C).choose_spec.1

noncomputable def ReachedGaussianPartition.triangleMean (order p:ℕ) (C d:ℝ) :
    QuarticMeanField n M :=
  finiteNormalMean Finset.univ (fun j:Fin (p+1)=>materialScaledMean (d^j.val)
    (finiteNormalMean Finset.univ (E₀.triangleFields R order p C j)))

private def spatialGradeSum {I : Type*} [Fintype I] (p : ℕ) (d : ℝ)
    (F : Fin (p+1) → I → QuarticMeanField n M) : QuarticMeanField n M :=
  finiteNormalMean Finset.univ fun j : Fin (p+1) =>
    let V := finiteNormalMean Finset.univ (F j)
    ⟨(d^j.val) • V.field, V.smooth.const_smul (d^j.val)⟩

theorem ReachedGaussianPartition.placed_observed_grade (J : ℕ) (v w : {s:ℝ // 0<s})
    (one : (v:ℝ)≤1) (bumps : E₀.PhysicalBumps R w)
    (F : ↥E₀.labels → QuarticMeanField n M) (fee:ℝ) (nn:0≤fee)
    (supp : ∀ i,tsupport (F i).field ⊆ tsupport (E₀.amplitude R i))
    (native : ∀ i,ForcingJet J v (E₀.equation R i).domain (E₀.equation R i).domain
      (fderiv ℝ ((F i).field ∘ ((site.chart (owner i.val)).symm:Model→M))) fee)
    (b:L) (z:Model) (hz:z∈site.obs b) (t:ℕ) (ht:t≤J) :
    (v:ℝ)^t * ‖iteratedFDeriv ℝ (t+1) ((finiteNormalMean Finset.univ F).field ∘
      ((site.chart b).symm : Model→M)) z‖ ≤
      (physicalMaterialOverlap (n:=n) M L:ℝ)*((normalMeanChartPrice site J:ℝ)*fee) := by
  classical
  let ob := site.chart b
  let x := ob.symm z
  let f := fun i : ↥E₀.labels => (F i).field ∘ (ob.symm:Model→M)
  let B := (normalMeanChartPrice site J:ℝ)*fee
  have Bnn : 0≤B := mul_nonneg (normalMeanChartPrice site J).2 nn
  have target : z∈ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  have regular (i:↥E₀.labels) : ContDiffAt ℝ (t+1:ℕ) (f i) z :=
    (((F i).smooth.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas
      (original_mixed_chart_maximal (site:=site) b) target)).contDiffAt).of_le (by simp)
  have each (i:↥E₀.labels) : (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1) (f i) z‖ ≤
      if x∈tsupport (E₀.amplitude R i) then B else 0 := by
    by_cases live : x∈tsupport (E₀.amplitude R i)
    · rw [if_pos live]
      let «D» := E₀.collarEquation R i
      let e := site.chart (owner i.val)
      have within : e.symm '' «D».support ⊆ site.window (owner i.val) := by
        rintro _ ⟨y,hy,rfl⟩
        have h := ((E₀.buffer i.val).2 hy).1
        exact (interior_subset ((R i.val).source (subset_closure h))).2
      have body : tsupport (F i).field ⊆ e.symm '' «D».support := by
        intro u hu
        have ha := supp i hu
        rw [((E₀.amplitude_data R).1 i).2.2.1] at ha
        have loc := E₀.subordinate i ha
        exact ⟨e u,Metric.mem_closedBall.mpr
          ((Metric.mem_ball.mp loc.2).le.trans (half_le_self (E₀.buffer i.val).1.le)),e.left_inv loc.1⟩
      exact placedNormalMean_observed site (owner i.val) «D» (F i) one within body (native i) b z hz t ht
    · rw [if_neg live,show iteratedFDeriv ℝ (t+1) (f i) z=0 from
        placedNormalMean_zero_off site (F i) b z hz (fun h => live (supp i h)) t,norm_zero,mul_zero]
  have orig : (finiteNormalMean Finset.univ F).field ∘ (ob.symm:Model→M) = ∑ i,f i := by
    funext y
    simp only [finiteNormalMean,Function.comp_apply,Finset.sum_apply,f]
  have count : (Finset.univ.filter (fun i:↥E₀.labels => x∈tsupport (E₀.amplitude R i))).card ≤
      physicalMaterialOverlap (n:=n) M L := by
    obtain ⟨hw,_,_,_,«over»,support,_⟩ := bumps
    have eqn (i:↥E₀.labels) :=
      (materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (support i)
    change (Finset.univ.filter
      (fun i:↥E₀.labels => x∈tsupport (materialSquareAmplitude E₀.amplitudeBase i))).card≤_
    simp_rw [eqn]
    exact «over» x
  change (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1)
    ((finiteNormalMean Finset.univ F).field ∘ (ob.symm:Model→M)) z‖≤_
  rw [orig,iteratedFDeriv_sum_apply (fun i _ => regular i)]
  calc
    _ ≤ (v:ℝ)^t*∑ i,‖iteratedFDeriv ℝ (t+1) (f i) z‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le _)
    _ = ∑ i,(v:ℝ)^t*‖iteratedFDeriv ℝ (t+1) (f i) z‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ i : ↥E₀.labels,if x∈tsupport (E₀.amplitude R i) then B else 0 :=
      Finset.sum_le_sum (fun i _ => each i)
    _ = ((Finset.univ.filter
        (fun i:↥E₀.labels => x∈tsupport (E₀.amplitude R i))).card:ℝ)*B := by
      rw [←Finset.sum_filter]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) Bnn

theorem ReachedGaussianPartition.spatialGradeSum_observed (p J : ℕ) (d : ℝ) (hd : 0≤d)
    (v w : {s:ℝ // 0<s}) (one : (v:ℝ)≤1) (bumps : E₀.PhysicalBumps R w)
    (F : Fin (p+1) → ↥E₀.labels → QuarticMeanField n M) (K : Fin (p+1) → ℝ) (nn : ∀ j,0≤K j)
    (supp : ∀ j i,tsupport (F j i).field⊆tsupport (E₀.amplitude R i))
    (native : ∀ j i,ForcingJet J v (E₀.equation R i).domain (E₀.equation R i).domain
      (fderiv ℝ ((F j i).field ∘ ((site.chart (owner i.val)).symm:Model→M))) (K j/(v:ℝ)^(j.val+1)))
    (b:L) (z:Model) (hz:z∈site.obs b) (t:ℕ) (ht:t≤J) :
    (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1)
      ((spatialGradeSum p d F).field ∘ ((site.chart b).symm:Model→M)) z‖ ≤
      (((physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site J:ℝ))/(v:ℝ)) *
        ∑ j : Fin (p+1),(d/(v:ℝ))^j.val*K j := by
  classical
  let ob := site.chart b
  let V := fun j : Fin (p+1) => finiteNormalMean Finset.univ (F j)
  let f := fun j : Fin (p+1) => (V j).field ∘ (ob.symm:Model→M)
  let Y := fun (j:Fin (p+1)) (x:Model) => d^j.val • f j x
  let tariff := (physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site J:ℝ)
  have target : z∈ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  have reg (j:Fin (p+1)) : ContDiffAt ℝ (t+1:ℕ) (f j) z :=
    (((V j).smooth.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas
      (original_mixed_chart_maximal (site:=site) b) target)).contDiffAt).of_le (by simp)
  have eqn : (spatialGradeSum p d F).field ∘ (ob.symm:Model→M) = ∑ j,Y j := by
    funext x
    simp only [spatialGradeSum,finiteNormalMean,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,Y,f,V]
  have each (j:Fin (p+1)) : (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1) (Y j) z‖ ≤
      (tariff/(v:ℝ))*((d/(v:ℝ))^j.val*K j) := by
    have unit := E₀.placed_observed_grade R J v w one bumps (F j) (K j/(v:ℝ)^(j.val+1))
      (div_nonneg (nn j) (pow_nonneg v.property.le _)) (supp j) (native j) b z hz t ht
    change _*‖iteratedFDeriv ℝ (t+1) (fun x => d^j.val • f j x) z‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (reg j),norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hd _)]
    calc
      _ = d^j.val*((v:ℝ)^t*‖iteratedFDeriv ℝ (t+1) (f j) z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left unit (pow_nonneg hd _)
      _ = (tariff/(v:ℝ))*((d/(v:ℝ))^j.val*K j) := by
        dsimp only [tariff]
        simp only [div_pow,pow_succ]
        field_simp [v.property.ne'] <;> ring
  change _*‖iteratedFDeriv ℝ (t+1)
    ((spatialGradeSum p d F).field ∘ (ob.symm:Model→M)) z‖≤_
  rw [eqn,iteratedFDeriv_sum_apply (fun j _ => (reg j).const_smul (d^j.val))]
  calc
    _ ≤ (v:ℝ)^t*∑ j,‖iteratedFDeriv ℝ (t+1) (Y j) z‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le _)
    _ = ∑ j,(v:ℝ)^t*‖iteratedFDeriv ℝ (t+1) (Y j) z‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin (p+1),(tariff/(v:ℝ))*((d/(v:ℝ))^j.val*K j) :=
      Finset.sum_le_sum (fun j _ => each j)
    _ = _ := (Finset.mul_sum _ _ _).symm

private theorem ReachedGaussianPartition.triangleMean_observed (order p J:ℕ) (C d:ℝ) (hd:0≤d)
    (v w:{s:ℝ // 0<s}) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (K:Fin (p+1)→ℝ) (nn:∀j,0≤K j)
    (native:∀ (j:Fin (p+1)) (i:↥E₀.labels),
      ForcingJet J v (E₀.equation R i).domain (E₀.equation R i).domain
        (fderiv ℝ ((E₀.triangleFields R order p C j i).field ∘
          ((site.chart (owner i.val)).symm:Model→M))) (K j/(v:ℝ)^(j.val+1)))
    (o:L) (z:Model) (hz:z∈site.obs o) (t:ℕ) (ht:t≤J) :
    (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1)
      ((E₀.triangleMean R order p C d).field ∘ ((site.chart o).symm:Model→M)) z‖ ≤
       (((physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site J:ℝ))/(v:ℝ)) *
         ∑ j:Fin (p+1),(d/(v:ℝ))^j.val*K j := by
  exact E₀.spatialGradeSum_observed R p J d hd v w one bumps
    (E₀.triangleFields R order p C) K nn
    (E₀.triangular_physical_leading_with_germs R order p C).choose_spec.1 native o z hz t ht

/-- This is the price of the actual row, frame and metric right inverse.
It contains no late room count and no derivative of the placed field. -/
def originalMeanGeometryFee (stress : S≃ₗ[ℝ] SymmetricSquare Model) (J:ℕ)
    (rowFee frameFee inverseFee:ℝ) : ℝ :=
  normalMeanGeometryPrice n J (1+‖materialEntryDecode stress‖*inverseFee)⁻¹
    (∑ i:Fin h,‖physicalNormalColumnRead stress i‖*rowFee) frameFee *
      ‖normalMeanStressReader stress‖

/-- Actual source and geometry prices pay the derivative of the same
canonical normal mean that appears in the physical primary balance.
All room sums use the original physical support multiplicity. -/
theorem ReachedGaussianPartition.triangleMean_observed_of_material_prices
    (order p J ν:ℕ) (C d:ℝ) (hd:0≤d)
    (v w:{s:ℝ // 0<s}) (one:(v:ℝ)≤1) (within:(v:ℝ)≤w)
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (rowFee frameFee inverseFee:ℝ) (inverseNonnegative:0≤inverseFee)
    (targetFee primaryFee K:Fin (p+1)→ℝ) (nonnegative:∀j,0≤K j)
    (rows:∀i:↥E₀.labels,WeightedJetBound (J+1) v (E₀.equation R i).domain
      (E₀.equation R i).row rowFee)
    (frames:∀i:↥E₀.labels,WeightedJetBound (J+1) v (E₀.equation R i).domain
      (E₀.equation R i).frame frameFee)
    (inverses:∀i:↥E₀.labels,∀z∈(E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) ν inverseFee ((E₀.equation R i).row z))
    (targets:∀ (j:Fin (p+1)) (i:↥E₀.labels),
      WeightedJetBound (J+1) v (E₀.equation R i).domain
        (fun z=>(v:ℝ)^j.val • (E₀.sharedTargets R order C j.val).chartRead i z) (targetFee j))
    (primary:∀ (j:Fin (p+1)) (i:↥E₀.labels),
      WeightedJetBound (J+1) v (E₀.equation R i).domain
        (fun z=>(v:ℝ)^j.val •
          (E₀.sharedTargets R order C j.val).localPrimary R E₀ order j.val 0 C i z) (primaryFee j))
    (charge:let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+2)
      ∀ (j:Fin (p+1)) (i:↥E₀.labels),
        originalMeanGeometryFee (h:=h) (E₀.equation R i).stress J rowFee frameFee inverseFee *
          ((2:ℝ)^(J+1)*(2^(J+1)*A*A)*targetFee j+
            ‖integerFeedbackStressRead (E₀.equation R i).stress‖*primaryFee j)≤K j)
    (o:L) (z:Model) (hz:z∈site.obs o) (t:ℕ) (ht:t≤J) :
    (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1)
      ((E₀.triangleMean R order p C d).field ∘ ((site.chart o).symm:Model→M)) z‖ ≤
      (((physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site J:ℝ))/(v:ℝ)) *
        ∑ j:Fin (p+1),(d/(v:ℝ))^j.val*K j := by
  apply E₀.triangleMean_observed R order p J C d hd v w one bumps K nonnegative
  · intro j i
    let N:=E₀.equation R i
    let «D»:=E₀.collarEquation R i
    let H₁:=E₀.sharedTargets R order C j.val
    let gain:=(v:ℝ)^j.val
    let row:=fun a:Fin h=>‖physicalNormalColumnRead N.stress a‖*rowFee
    let upper:=‖bilinearEntries n‖*∑a,row a
    let lower:=(1+‖materialEntryDecode N.stress‖*inverseFee)⁻¹
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+2)
    let B:=(2:ℝ)^(J+1)*(2^(J+1)*A*A)*targetFee j+
      ‖integerFeedbackStressRead N.stress‖*primaryFee j
    let geometry:=normalMeanGeometryPrice n J lower (∑a,row a) frameFee
    have data:=actual_normal_nb09_fields «D» J ν v rowFee frameFee inverseFee
      inverseNonnegative (rows i) (frames i) (inverses i)
    obtain ⟨lowerPositive,shape,guard,rowJets,frameJets⟩:=data
    have force:ForcingJet (J+1) v N.domain N.domain
        (fun z=>gain • (-(E₀.part i ((site.chart (owner i.val)).symm z) •
          N.materialMeanDifference (E₀.cover R i) (E₀.table R order i)
            H₁.tensorField (if j.val=0 then C else 0) 0 z))) B :=
      H₁.scaled_placed_forcing_price R E₀ order j.val (J+1) C gain i w v within bumps siteSmall
        (targetFee j) (primaryFee j) (targets j i) (primary j i)
    have native:=H₁.placed_native_from_scaled R E₀ order j.val J C gain
      (pow_pos v.property _) i v (E₀.triangleFields R order p C j)
      (E₀.triangleFields_germs R order p C j) upper lower frameFee B row lowerPositive
      shape guard rowJets frameJets force
    have price:
        (geometry*(‖normalMeanStressReader N.stress‖*(gain⁻¹*B)))/(v:ℝ) =
          (originalMeanGeometryFee (h:=h) N.stress J rowFee frameFee inverseFee*B)/
            (v:ℝ)^(j.val+1) := by
      dsimp only [originalMeanGeometryFee,geometry,row,lower,gain]
      rw [pow_succ]
      field_simp [v.property.ne'] <;> ring
    have paid:
        (geometry*(‖normalMeanStressReader N.stress‖*(gain⁻¹*B)))/(v:ℝ) ≤
          K j/(v:ℝ)^(j.val+1) := by
      rw [price]
      exact div_le_div_of_nonneg_right (charge j i) (pow_nonneg v.property.le _)
    refine ⟨native.smooth,native.budget.1,
      div_nonneg (nonnegative j) (pow_nonneg v.property.le _),?_⟩
    intro k hk x hx
    exact (native.budget.2.2 k hk x hx).trans paid
  · exact hz
  · exact ht

/-- The localized chart is built from the original material row and forcing.
Its support is the actual partition support, and its position is the given
canonical field multiplied by the physical triangular coefficient. -/
theorem ReachedGaussianTarget.scaled_room_normal_source (order k J ν:ℕ) (C gain a:ℝ)
    (positive:0<gain) (nonnegative:0≤a) (i:↥E₀.labels) (v:{s:ℝ // 0<s})
    (F:↥E₀.labels→QuarticMeanField n M)
    (germ:E₀.PlacedMaterialGerms R order k C H₁.tensorField F)
    (support:tsupport (F i).field⊆tsupport (E₀.amplitude R i))
    (rowFee frameFee inverseFee B:ℝ) (inverseNonnegative:0≤inverseFee)
    (rows:WeightedJetBound (J+1) v (E₀.equation R i).domain
      (E₀.equation R i).row rowFee)
    (frames:WeightedJetBound (J+1) v (E₀.equation R i).domain
      (E₀.equation R i).frame frameFee)
    (inverses:∀z∈(E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) ν inverseFee ((E₀.equation R i).row z))
    (forcing:ForcingJet (J+1) v (E₀.equation R i).domain (E₀.equation R i).domain
      (fun z=>gain • (-(E₀.part i ((site.chart (owner i.val)).symm z) •
        (E₀.equation R i).materialMeanDifference (E₀.cover R i) (E₀.table R order i)
          H₁.tensorField (if k=0 then C else 0) 0 z))) B) :
    ∃ «D»:NormalMeanChart S h site.G (site.chart (owner i.val)) site.slope,
      ∃ cost:RealizedNormalMean.SourcePrices «D» J v,
        (site.chart (owner i.val)).symm '' «D».support=tsupport (E₀.amplitude R i) ∧
        (site.chart (owner i.val)).symm '' «D».support⊆site.window (owner i.val) ∧
        tsupport (materialScaledMean a (F i)).field⊆(site.chart (owner i.val)).symm '' «D».support ∧
        (∀z∈«D».domain,∀b∈(«D».row z).ker,«D».forcing z b=0) ∧
        (∀z∈«D».domain,(materialScaledMean a (F i)).field ∘
          ((site.chart (owner i.val)).symm:Model→M)=ᶠ[𝓝 z] «D».position) ∧
        cost.positionPrice «D»=(a/gain)*
          (originalMeanGeometryFee (h:=h) (E₀.equation R i).stress J rowFee frameFee inverseFee*B) := by
  classical
  let N:=E₀.equation R i
  let D₀:=E₀.collarEquation R i
  let e:=site.chart (owner i.val)
  let α:=E₀.amplitude R i
  let cut:=materialChartPart e α
  let δ:=N.materialMeanDifference (E₀.cover R i) (E₀.table R order i)
    H₁.tensorField (if k=0 then C else 0) 0
  let force:=fun z=>-(E₀.part i (e.symm z) • δ z)
  have data:=actual_normal_nb09_fields D₀ J ν v rowFee frameFee inverseFee
    inverseNonnegative rows frames inverses
  obtain ⟨lowerPositive,shape,guard,rowJets,frameJets⟩:=data
  have scaled:ForcingJet (J+1) v N.domain N.domain (fun z=>a • force z) ((a/gain)*B):=by
    have bought:=ForcingJet.scale N.openDomain (Subset.rfl:N.domain⊆N.domain) (a/gain) forcing
    rw [abs_of_nonneg (div_nonneg nonnegative positive.le)] at bought
    apply ForcingJet.congr N.openDomain Subset.rfl bought
    intro z _
    change a • force z=(a/gain) • (gain • force z)
    rw [smul_smul,div_mul_cancel₀ _ positive.ne']
  have source:tsupport α⊆e.source:=by
    rw [show tsupport α=tsupport (E₀.part i:M→ℝ) from ((E₀.amplitude_data R).1 i).2.2.1]
    exact (E₀.subordinate i).trans inter_subset_left
  have cutData:=((E₀.amplitude_data R).2.2.1 i)
  have image:e.symm '' tsupport cut=tsupport α:=by
    rw [materialChartPart_tsupport e α source]
    ext x
    constructor
    · rintro ⟨y,⟨u,hu,rfl⟩,rfl⟩
      simpa only [e.left_inv (source hu)] using hu
    · intro hx
      exact ⟨e x,⟨x,hx,rfl⟩,e.left_inv (source hx)⟩
  let «D»:NormalMeanChart S h site.G e site.slope:={D₀ with
    support:=tsupport cut
    compact:=cutData.2.1
    buffered:=cutData.2.2.1
    forcing:=fun z=>a • force z
    forcingSmooth:=scaled.smooth
    vanishes:=by
      intro z hz off
      have zero:cut z=0:=(notMem_tsupport_iff_eventuallyEq.mp off).eq_of_nhds
      have apart:α (e.symm z)=0:=by
        rwa [show cut z=α (e.symm z) from materialChartPart_on_target e α (N.inside hz)] at zero
      have part:E₀.part i (e.symm z)=0:=by
        rw [((E₀.amplitude_data R).1 i).2.2.2,apart,zero_pow (by decide : (2:ℕ)≠0)]
      change a • (-(E₀.part i (e.symm z) • δ z))=0
      rw [part,zero_smul,neg_zero,smul_zero]}
  let reader:=normalMeanStressReader N.stress
  have signed:=ForcingJet.neg N.openDomain (Subset.rfl:N.domain⊆N.domain)
    (ForcingJet.linear N.openDomain (Subset.rfl:N.domain⊆N.domain) reader scaled)
  let cost:RealizedNormalMean.SourcePrices «D» J v:={
    upper:=‖bilinearEntries n‖*∑b:Fin h,‖physicalNormalColumnRead N.stress b‖*rowFee
    lower:=(1+‖materialEntryDecode N.stress‖*inverseFee)⁻¹
    forcing:=‖reader‖*((a/gain)*B)
    frame:=frameFee
    row:=fun b:Fin h=>‖physicalNormalColumnRead N.stress b‖*rowFee
    positive:=lowerPositive
    shape:=shape
    classBound:=guard
    rowJets:=rowJets
    forcingJets:=signed.budget.2
    frameJets:=frameJets}
  refine ⟨«D»,cost,image,?_,?_,?_,?_,?_⟩
  · rw [image]
    intro x hx
    have part:x∈tsupport (E₀.part i):=by
      rwa [←((E₀.amplitude_data R).1 i).2.2.1]
    obtain ⟨src,inBall⟩:=E₀.subordinate i part
    have domain:e x∈N.domain:=(E₀.buffer i.val).2.trans inter_subset_left
      (Metric.mem_closedBall.mpr
        ((Metric.mem_ball.mp inBall).le.trans (half_le_self (E₀.buffer i.val).1.le)))
    have inside:=(interior_subset ((R i.val).source (subset_closure domain))).2
    simpa only [e.left_inv src] using inside
  · rw [image]
    apply (closure_minimal (s:=Function.support (materialScaledMean a (F i)).field)
      ?_ (isClosed_tsupport (F i).field)).trans support
    intro x hx
    apply subset_tsupport
    intro zero
    apply hx
    change a • (F i).field x=0
    rw [zero,smul_zero]
  · intro z hz b hb
    change a*(-(E₀.part i (e.symm z)*δ z b))=0
    rw [show δ z b=0 from N.materialMeanDifference_kills_kernel (E₀.cover R i)
      (E₀.table R order i) H₁.tensorField (if k=0 then C else 0) 0 z hz b hb,
      mul_zero,neg_zero,mul_zero]
  · intro z hz
    filter_upwards [germ i z hz] with y hy
    change a • (F i).field (e.symm y)=«D».position y
    have coeff:metricRowCoefficient (N.metric y) (N.row y) (a • force y)=
        a • metricRowCoefficient (N.metric y) (N.row y) (force y):=by
      ext b
      simp only [metricRowCoefficient,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply]
    change a • (F i).field (e.symm y)=
      N.frame y ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
        ((-1/2:ℝ) • metricRowCoefficient (N.metric y) (N.row y) (a • force y)))
    rw [coeff,smul_comm (-1/2:ℝ) a,map_smul,map_smul]
    exact congrArg (a • ·) hy
  · rw [normalMean_positionPrice_eq]
    change normalMeanGeometryPrice n J ((1+‖materialEntryDecode N.stress‖*inverseFee)⁻¹)
      (∑b:Fin h,‖physicalNormalColumnRead N.stress b‖*rowFee) frameFee*
      (‖reader‖*((a/gain)*B))=_
    dsimp only [originalMeanGeometryFee,reader]
    ring

/-- The sum is over the original closed partition supports. Its tariff is
independent of the number of reached room centers. -/
private theorem ReachedGaussianPartition.normal_source_overlap (p:ℕ)
    (w:{s:ℝ // 0<s}) (bumps:E₀.PhysicalBumps R w)
    (cost:Fin (p+1)→↥E₀.labels→ℝ) (fee:Fin (p+1)→ℝ)
    (nonnegative:∀j,0≤fee j) (priced:∀j i,cost j i≤fee j) (x:M) :
    let I₁:=Fin (p+1)×↥E₀.labels
    let enum:Fin (Fintype.card I₁)≃I₁:=(Fintype.equivFin I₁).symm
    (∑a:Fin (Fintype.card I₁),normalMeanOccupiedPrice
      (tsupport (E₀.amplitude R (enum a).2)) x (cost (enum a).1 (enum a).2)) ≤
      (physicalMaterialOverlap (n:=n) M L:ℝ)*∑j:Fin (p+1),fee j := by
  classical
  intro I₁ enum
  have count:(Finset.univ.filter
      (fun i:↥E₀.labels=>x∈tsupport (E₀.amplitude R i))).card≤
      physicalMaterialOverlap (n:=n) M L:=by
    obtain ⟨hw,_,_,_,«over»,support,_⟩:=bumps
    have same (i:↥E₀.labels):=
      (materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (support i)
    change (Finset.univ.filter
      (fun i:↥E₀.labels=>x∈tsupport (materialSquareAmplitude E₀.amplitudeBase i))).card≤_
    simp_rw [same]
    exact «over» x
  let f:=fun a:I₁=>normalMeanOccupiedPrice (tsupport (E₀.amplitude R a.2)) x (cost a.1 a.2)
  change (∑a,f (enum a))≤_
  rw [enum.sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change (∑i,normalMeanOccupiedPrice (tsupport (E₀.amplitude R i)) x (cost j i))≤_
  calc
    _≤∑i:↥E₀.labels,if x∈tsupport (E₀.amplitude R i) then fee j else 0:=by
      apply Finset.sum_le_sum
      intro i _
      unfold normalMeanOccupiedPrice
      split_ifs <;> first | exact priced j i | exact le_rfl
    _=((Finset.univ.filter
        (fun i:↥E₀.labels=>x∈tsupport (E₀.amplitude R i))).card:ℝ)*fee j:=by
      rw [←Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul]
    _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast count) (nonnegative j)

/-- Construct the source object used by the first material mean from the
original row, inverse, frame and scaled target/primary prices. No normal
chart for an already aggregated room sum is supplied as a hypothesis. -/
theorem ReachedGaussianPartition.triangle_normal_sources_of_material_prices
    {q:ℕ} {BIdx F₀:Type*} [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (βbasis:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₀)
    (phase:(ℕ⊕ℕ)→M→ℝ) (wavelength:(ℕ⊕ℕ)→ℝ)
    (stage m order p ν:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (raw:NativeGridSeedCosts)
    (w:{s:ℝ // 0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (rowFee frameFee inverseFee:ℝ) (inverseNonnegative:0≤inverseFee)
    (targetFee primaryFee fee:Fin (p+1)→ℝ) (nonnegative:∀j,0≤fee j) :
    let J:=quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc+2
    let v:{s:ℝ // 0<s}:=⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d:=Real.sqrt site.δ
    let I₁:=Fin (p+1)×↥E₀.labels
    let enum:Fin (Fintype.card I₁)≃I₁:=(Fintype.equivFin I₁).symm
    let means:=fun a:Fin (Fintype.card I₁)=>materialScaledMean (d^(enum a).1.val)
      (E₀.triangleFields R order p C (enum a).1 (enum a).2)
    (v:ℝ)≤w → d≤v → site.δ≤1 → (raw.mean 0).loss=0 →
    (∀i:↥E₀.labels,WeightedJetBound (J+1) v (E₀.equation R i).domain
      (E₀.equation R i).row rowFee) →
    (∀i:↥E₀.labels,WeightedJetBound (J+1) v (E₀.equation R i).domain
      (E₀.equation R i).frame frameFee) →
    (∀i:↥E₀.labels,∀z∈(E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) ν inverseFee ((E₀.equation R i).row z)) →
    (∀(j:Fin (p+1))(i:↥E₀.labels),WeightedJetBound (J+1) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^j.val • (E₀.sharedTargets R order C j.val).chartRead i z) (targetFee j)) →
    (∀(j:Fin (p+1))(i:↥E₀.labels),WeightedJetBound (J+1) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^j.val •
        (E₀.sharedTargets R order C j.val).localPrimary R E₀ order j.val 0 C i z) (primaryFee j)) →
    (let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+2)
      ∀(j:Fin (p+1))(i:↥E₀.labels),
        originalMeanGeometryFee (h:=h) (E₀.equation R i).stress J rowFee frameFee inverseFee*
          ((2:ℝ)^(J+1)*(2^(J+1)*A*A)*targetFee j+
            ‖integerFeedbackStressRead (E₀.equation R i).stress‖*primaryFee j)≤fee j) →
    (physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site J:ℝ)*
      (∑j:Fin (p+1),fee j)≤((raw.mean 0).coefficient:ℝ) →
    Nonempty (SpatialNormalMeanSources (q:=q) tensor βbasis basis site phase wavelength stage m rates raw
      (0:Fin 2).castSucc (Fintype.card I₁) means 0) := by
  classical
  intro J v d I₁ enum means within fit small loss rows frames inverses targets primary charge bought
  have made (j:Fin (p+1)) (i:↥E₀.labels) :
      ∃«D»:NormalMeanChart S h site.G (site.chart (owner i.val)) site.slope,
        ∃cost:RealizedNormalMean.SourcePrices «D» J v,
          (site.chart (owner i.val)).symm '' «D».support=tsupport (E₀.amplitude R i) ∧
          (site.chart (owner i.val)).symm '' «D».support⊆site.window (owner i.val) ∧
          tsupport (materialScaledMean (d^j.val) (E₀.triangleFields R order p C j i)).field⊆
            (site.chart (owner i.val)).symm '' «D».support ∧
          (∀z∈«D».domain,∀b∈(«D».row z).ker,«D».forcing z b=0) ∧
          (∀z∈«D».domain,(materialScaledMean (d^j.val) (E₀.triangleFields R order p C j i)).field ∘
            ((site.chart (owner i.val)).symm:Model→M)=ᶠ[𝓝 z] «D».position) ∧
          cost.positionPrice «D»≤fee j := by
    let N:=E₀.equation R i
    let T:=E₀.sharedTargets R order C j.val
    let gain:=(v:ℝ)^j.val
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+2)
    let B:=(2:ℝ)^(J+1)*(2^(J+1)*A*A)*targetFee j+
      ‖integerFeedbackStressRead N.stress‖*primaryFee j
    have force:=T.scaled_placed_forcing_price R E₀ order j.val (J+1) C gain i w v within
      bumps siteSmall (targetFee j) (primaryFee j) (targets j i) (primary j i)
    obtain ⟨«D»,cost,body,window,support,kernel,germ,price⟩:=
      T.scaled_room_normal_source R E₀ order j.val J ν C gain (d^j.val) (pow_pos v.property _)
        (pow_nonneg (Real.sqrt_nonneg _) _) i v (E₀.triangleFields R order p C j)
        (E₀.triangleFields_germs R order p C j) (E₀.triangleFields_support R order p C j i)
        rowFee frameFee inverseFee B inverseNonnegative (rows i) (frames i) (inverses i) force
    refine ⟨«D»,cost,body,window,support,kernel,germ,?_⟩
    rw [price]
    change (d^j.val/(v:ℝ)^j.val)*_≤fee j
    rw [←div_pow]
    apply (mul_le_mul_of_nonneg_left (charge j i)
      (pow_nonneg (div_nonneg (Real.sqrt_nonneg _) v.property.le) _)).trans
    exact mul_le_of_le_one_left (nonnegative j)
      (pow_le_one₀ (div_nonneg (Real.sqrt_nonneg _) v.property.le) ((div_le_one v.property).mpr fit))
  choose chart cost body window support kernel germ priced using made
  refine ⟨{
    owner:=fun a=>owner (enum a).2.val
    rank:=fun _=>h
    chart:=fun a=>chart (enum a).1 (enum a).2
    body:=fun a=>window (enum a).1 (enum a).2
    support:=fun a=>support (enum a).1 (enum a).2
    kernel:=fun a=>kernel (enum a).1 (enum a).2
    germ:=fun a=>germ (enum a).1 (enum a).2
    source:=fun a=>cost (enum a).1 (enum a).2
    price:=?_}⟩
  intro b z hz
  let tariff:ℝ:=normalMeanChartPrice site J
  have sumPrice:=E₀.normal_source_overlap R p w bumps
    (fun j i=>tariff*(cost j i).positionPrice (chart j i)) (fun j=>tariff*fee j)
    (fun j=>mul_nonneg (normalMeanChartPrice site J).2 (nonnegative j))
    (fun j i=>mul_le_mul_of_nonneg_left (priced j i) (normalMeanChartPrice site J).2)
    ((site.chart b).symm z)
  have actual:
      (∑a:Fin (Fintype.card I₁),normalMeanOccupiedPrice
        ((site.chart (owner (enum a).2.val)).symm '' (chart (enum a).1 (enum a).2).support)
        ((site.chart b).symm z) (tariff*(cost (enum a).1 (enum a).2).positionPrice
          (chart (enum a).1 (enum a).2))) ≤
        (physicalMaterialOverlap (n:=n) M L:ℝ)*tariff*(∑j:Fin (p+1),fee j):=by
    simp_rw [body]
    have eqn:(physicalMaterialOverlap (n:=n) M L:ℝ)*
        (∑j:Fin (p+1),tariff*fee j)=
        (physicalMaterialOverlap (n:=n) M L:ℝ)*tariff*(∑j:Fin (p+1),fee j):=by
      rw [←Finset.mul_sum]
      ring
    exact sumPrice.trans_eq eqn
  apply actual.trans
  apply bought.trans
  change ((raw.mean 0).coefficient:ℝ)≤
    ((raw.mean 0).coefficient:ℝ)*
      site.amplitude^(-((raw.mean 0).loss:ℝ)*
        ((pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor βbasis basis site.atlas
          ⟨site.window,site.closed,site.inside⟩ stage m rates raw).β+
         (pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor βbasis basis site.atlas
          ⟨site.window,site.closed,site.inside⟩ stage m rates raw).η))*
      site.δ^(-1:ℝ)
  rw [loss]
  simp only [NNReal.coe_zero,zero_mul,neg_zero,Real.rpow_zero,mul_one,Real.rpow_neg_one]
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos site.positive _)).mpr
  exact mul_le_of_le_one_right (raw.mean 0).coefficient.2 small


/-- The purchased source order prices the same triangular fields and their
native derivatives, including the actual zeroth order local formula. -/
theorem ReachedGaussianPartition.triangle_material_source_pair
    (order p J depth:ℕ) (enough:J+1+p≤depth) (C:ℝ)
    (i:↥E₀.labels) (j:Fin (p+1)) (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1)
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (count:ℕ) (counted:(R i.val).packet.count≤count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n) (rate value mass joint:ℝ)
    (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (mpos:1≤mass) (fee:ℕ→ℝ×ℝ) :
    let N:=E₀.equation R i
    let T:=E₀.sharedTargets R order C j.val
    let gain:=(w:ℝ)^j.val
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1+1)
    let Dₙ:=(1+mass*|(fee j.val).2|)*nativeMaterialCoefficientPrice n count (J+1) 0
      A mass joint rate value positive
    (E₀.gaussian R order i).law₀.real univ≤mass →
    (∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀Z⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice depth w Z joint) →
    (WeightedJetBound (depth-j.val) w N.domain (fun z=>gain • T.chartRead i z) (fee j.val).1 ∧
      ∀a,WeightedJetBound (depth-j.val) w N.domain
        (fun z=>gain • T.densityRead R E₀ order j.val C i a z) (fee j.val).2) →
    WeightedJetBound (J+1) w N.domain (fun z=>gain • T.chartRead i z) (fee j.val).1 ∧
    WeightedJetBound (J+1) w N.domain (fun z=>gain • T.localPrimary R E₀ order j.val 0 C i z) Dₙ := by
  intro N T gain A Dₙ lawMass sheetMass gaussian paid
  have leJ:J+1≤depth-j.val := by have hj:=j.isLt; omega
  refine ⟨⟨paid.1.1,fun k hk=>paid.1.2 k (hk.trans leJ)⟩,?_⟩
  have absPrice (a:Fin (R i.val).packet.count) :
      WeightedJetBound (J+1) w N.domain
        (fun z=>gain • T.densityRead R E₀ order j.val C i a z) |(fee j.val).2| :=
    ⟨abs_nonneg _,fun k hk z hz=>((paid.2 a).2 k (hk.trans leJ) z hz).trans (le_abs_self _)⟩
  have get (a:Fin (R i.val).packet.count) := unscale_material_source N.openDomain _
    (T.densityRead_spec R E₀ order j.val C i a).1.contDiffOn w j.val _ (absPrice a)
  have gg:∀Z⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (J+1+0) w Z joint:=by
    intro Z fits a size field same ix
    have h₀:=gaussian Z fits a size field same ix
    exact ⟨h₀.1,fun k hk=>h₀.2 k (hk.trans (by omega))⟩
  exact T.normalized_native_tensor R E₀ order j.val 0 C i count counted cut rate value positive early
    (J+1) w w le_rfl one bumps siteSmall mass |(fee j.val).2| joint mpos (abs_nonneg _)
    lawMass sheetMass get gg

theorem ReachedGaussianPartition.triangleField_native_from_room (order p J : ℕ) (C : ℝ)
    (i:↥E₀.labels) (j:Fin (p+1)) (w:{s:ℝ//0<s})
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (B K Dₜ Dₙ:ℝ) (hK:0≤K)
    (row:WeightedJetBound (J+1) w (R i.val).active (R i.val).normal.row B)
    (fr:WeightedJetBound (J+1) w (R i.val).active (R i.val).normal.frame 2)
    (full:∀z∈(R i.val).active,FullMetricRowJetPrice metric 0 K ((R i.val).normal.row z)) :
    let N:=E₀.equation R i
    let T:=E₀.sharedTargets R order C j.val
    let gain:=(w:ℝ)^j.val
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1+1)
    let Q:=(2:ℝ)^(J+1)*(2^(J+1)*amp*amp)*Dₜ+‖integerFeedbackStressRead tensor‖*Dₙ
    let Rcol:=fun l:Fin h=>‖physicalNormalColumnRead tensor l‖*B
    let lower:=(1+‖materialEntryDecode tensor‖*K)⁻¹
    let Kgeo:=normalMeanGeometryPrice n J lower (∑l,Rcol l) 2
    WeightedJetBound (J+1) w N.domain (fun z=>gain • T.chartRead i z) Dₜ →
    WeightedJetBound (J+1) w N.domain (fun z=>gain • T.localPrimary R E₀ order j.val 0 C i z) Dₙ →
    (∀z∈N.domain,‖(E₀.triangleFields R order p C j i).field ((site.chart (owner i.val)).symm z)‖≤
      K*Q/(w:ℝ)^j.val) ∧
    ForcingJet J w N.domain N.domain
      (fderiv ℝ ((E₀.triangleFields R order p C j i).field ∘ ((site.chart (owner i.val)).symm:Model→M)))
      ((Kgeo*(‖normalMeanStressReader tensor‖*Q))/(w:ℝ)^(j.val+1)) := by
  intro N T gain amp Q Rcol lower Kgeo target localPaid
  let «D»:=E₀.collarEquation R i
  have stressD:«D».stress=tensor:=(R i.val).tensor_eq
  have stressN:N.stress=tensor:=(R i.val).tensor_eq
  have invD (z) (hz):FullMetricRowJetPrice («D».metric z) 0 K («D».row z):=by
    change FullMetricRowJetPrice ((R i.val).normal.metric z) 0 K ((R i.val).normal.row z)
    rw [(R i.val).metric_eq]
    exact full z hz
  obtain ⟨pos,shape,classBound,rows,frame⟩:=actual_normal_nb09_fields «D» J 0 w B 2 K hK row fr invD
  simp only [stressD] at pos classBound rows
  have paid:=T.scaled_placed_forcing_price R E₀ order j.val (J+1) C gain i w w le_rfl bumps siteSmall Dₜ Dₙ target localPaid
  let force:=fun z:Model=>-(E₀.part i ((site.chart (owner i.val)).symm z) •
    N.materialMeanDifference (E₀.cover R i) (E₀.table R order i) T.tensorField (if j.val=0 then C else 0) 0 z)
  change ForcingJet (J+1) w N.domain N.domain (fun z=>gain • force z)
    ((2:ℝ)^(J+1)*(2^(J+1)*amp*amp)*Dₜ+‖integerFeedbackStressRead N.stress‖*Dₙ) at paid
  rw [stressN] at paid
  have valueAt (z:Model) (hz:z∈N.domain) :
      ‖(E₀.triangleFields R order p C j i).field ((site.chart (owner i.val)).symm z)‖≤
        (K*Q)/(w:ℝ)^j.val := by
    let A:=metricRowRightInverse (N.metric z) (N.row z)
    have ai:‖A‖≤K:=(invD z hz).2.2.1
    have nf:‖N.frame z‖≤2:=by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using fr.2 0 (Nat.zero_le _) z hz
    have gp:0<gain:=pow_pos w.property _
    have fq:‖force z‖≤Q/gain:=by
      apply (le_div_iff₀ gp).2
      rw [mul_comm]
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,norm_smul,Real.norm_eq_abs,abs_of_pos gp] using
        paid.budget.2.2 0 (Nat.zero_le _) z hz
    have non:0≤Q/gain:=(norm_nonneg (force z)).trans fq
    have pair:‖(force z).comp A‖≤(Q/gain)*K :=
      ((force z).opNorm_comp_le A).trans (mul_le_mul fq ai (norm_nonneg _) non)
    let c:=(-1/2:ℝ) • (force z).comp A
    let sharp:=(InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
    have cm:‖sharp c‖≤(1/2:ℝ)*((Q/gain)*K) := by
      rw [sharp.norm_map]
      change ‖(-1/2:ℝ) • (force z).comp A‖≤_
      rw [norm_smul,show ‖(-1/2:ℝ)‖=1/2 by norm_num]
      exact mul_le_mul_of_nonneg_left pair (by norm_num)
    have same:=(E₀.triangleFields_germs R order p C j i z hz).eq_of_nhds
    change (E₀.triangleFields R order p C j i).field ((site.chart (owner i.val)).symm z)=N.frame z (sharp c) at same
    rw [same]
    calc
      _≤‖N.frame z‖*‖sharp c‖:=(N.frame z).le_opNorm _
      _≤2*((1/2:ℝ)*((Q/gain)*K)):=mul_le_mul nf cm (norm_nonneg _) (by norm_num)
      _=_:=by dsimp only [gain]; ring
  refine ⟨valueAt,?_⟩
  have rawJet:=T.placed_native_from_scaled R E₀ order j.val J C gain (pow_pos w.property _) i w
    (E₀.triangleFields R order p C j) (E₀.triangleFields_germs R order p C j)
    (‖bilinearEntries n‖*∑l,Rcol l) lower 2 Q Rcol pos shape classBound rows frame paid
  change ForcingJet J w N.domain N.domain _
    ((Kgeo*(‖normalMeanStressReader N.stress‖*(gain⁻¹*Q)))/(w:ℝ)) at rawJet
  rw [stressN] at rawJet
  have eqPrice:((Kgeo*(‖normalMeanStressReader tensor‖*(gain⁻¹*Q)))/(w:ℝ))=
      Kgeo*(‖normalMeanStressReader tensor‖*Q)/(w:ℝ)^(j.val+1) := by
    dsimp only [gain]
    rw [pow_succ]
    field_simp [w.property.ne'] <;> ring
  rwa [eqPrice] at rawJet

end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
