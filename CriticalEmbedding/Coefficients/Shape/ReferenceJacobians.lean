import CriticalEmbedding.Coefficients.Shape.MaterialGrids
import CriticalEmbedding.Coefficients.Shape.MeasuredGridJets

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

/-- Move a registered determinant from the common sheet point to a cell center in the
same observing chart. The weighted first derivative is spent over their actual
distance. The target kernel uses its own isometric coordinates and the measured
right inverse of exactly the target row. -/
theorem material_grid_det_on_measured_ball
    {H : Type} {F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] (tensor : H ≃ₗ[ℝ] SymmetricSquare Model)
    (β : Module.Basis Idx ℝ (StrongDual ℝ Model)) (u : Module.Basis Idx ℝ F) (cap : ℝ) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ (h : ℕ) (map₀ : M → CriticalEmbedding.E (criticalDim n))
      (ob : OpenPartialHomeomorph M Model) (σ : ℝ) (N₀ : NormalMeanChart H h map₀ ob σ),
      N₀.stress = tensor →
      ∀ (y z : Model) (s : ℝ), 0 ≤ s → z ∈ Metric.closedBall y s → Metric.closedBall y s ⊆ N₀.domain →
      ∀ (w : {t : ℝ // 0 < t}) (R K : ℝ), WeightedJetBound 1 w (Metric.closedBall y s) N₀.row R →
        FullMetricRowJetPrice (N₀.metric z) 0 K (N₀.row z) →
      let motion := K * ((R / (w : ℝ)) * ‖z-y‖)
      motion ≤ 1 → ∀ (e₀ : (N₀.row y).ker ≃ₗᵢ[ℝ] F) (e₁ : (N₀.row z).ker ≃ₗᵢ[ℝ] F)
        (ξ₀ ξ₁ : StrongDual ℝ Model), ‖ξ₀‖ ≤ cap → ‖ξ₁‖ ≤ cap → ∀ Δ : ℝ,
        fee * (2*Δ + motion + ‖ξ₀-ξ₁‖) ≤ |(materialGridCenterMatrix N₀.stress β u (N₀.row y) e₀ ξ₀).det| →
        2*Δ ≤ |(materialGridCenterMatrix N₀.stress β u (N₀.row z) e₁ ξ₁).det| := by
  /- The determinant cost only uses the two fixed coordinate spaces and bases;
  apply the row argument in that ambient space, independently of the output dimension. -/
  obtain ⟨D₀,hD,lip⟩ := material_pencil_det_lipschitz tensor β u cap
  obtain ⟨V,hV,coord⟩ := material_registered_basis_det_price u 2
  refine ⟨max D₀ V,hD.trans (le_max_left _ _),?_⟩
  intro h map₀ ob σ N₀ stress y z s hs hz inside w R K row right motion small e₀ e₁ ξ₀ ξ₁ p₀ p₁ Δ gap
  let inv := metricRowRightInverse (N₀.metric z) (N₀.row z)
  have hK : 0 ≤ K := (norm_nonneg inv).trans right.2.2.1
  have derivative (p : Model) (hp : p ∈ Metric.closedBall y s) : ‖fderiv ℝ N₀.row p‖ ≤ R / (w : ℝ) := by
    apply (le_div_iff₀ w.property).mpr
    simpa only [pow_one,norm_iteratedFDeriv_one,mul_comm] using row.2 1 le_rfl p hp
  have drift := (convex_closedBall y s).norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (N₀.rowSmooth.contDiffAt (N₀.openDomain.mem_nhds (inside hp))).differentiableAt (by simp))
    derivative (Metric.mem_closedBall_self hs) hz
  have moved : ‖inv‖*‖N₀.row z - N₀.row y‖ ≤ motion :=
    mul_le_mul right.2.2.1 drift (norm_nonneg _) hK
  have upper := material_pencil_det_at_two_rows tensor β u cap D₀ V hD lip coord
    (N₀.row y) (N₀.row z) inv right.2.1 e₀ e₁ ξ₀ ξ₁ p₀ p₁ (moved.trans small)
  rw [stress] at gap ⊢
  have feePos : 0 < max D₀ V := zero_lt_one.trans_le (hD.trans (le_max_left _ _))
  by_contra! fails
  have bad : |(materialGridCenterMatrix tensor β u (N₀.row z) e₁ ξ₁).det| +
      ‖inv‖ * ‖N₀.row z - N₀.row y‖ + ‖ξ₀-ξ₁‖ < 2*Δ + motion + ‖ξ₀-ξ₁‖ := by
    linarith only [fails,moved]
  exact (not_lt_of_ge (gap.trans upper)) (mul_lt_mul_of_pos_left bad feePos)

#print axioms material_grid_det_in_purchased_atlas
#print axioms material_grid_det_on_measured_ball

/-- An owner-chart test at the registered reference point pays the final grid
center in the observer chart. The atlas factor and the row perturbation factor
are fixed together before the native scale, row fields, nodes and gap. -/
theorem material_grid_det_from_registered_reference
    {H : Type} {F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx L₁ : Type*} [Fintype Idx] [DecidableEq Idx] [Fintype L₁]
    (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (β : Module.Basis Idx ℝ (StrongDual ℝ Model))
    (u : Module.Basis Idx ℝ F) (atlas : BufferedScalarAtlas L₁ n M) (windows : MixedPriceGeometry atlas) (cap : ℝ) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ (c : L₁ → Model) (s : {t : ℝ // 0 < t}), (s : ℝ) ≤ 1 →
      ∀ (o i : L₁), let ob := atlas.nativeCharts c s o
      let own := atlas.nativeCharts c s i
      let f : Model → Model := (own : M → Model) ∘ (ob.symm : Model → M)
      ∀ y ∈ atlas.observationSet c s o, ob.symm y ∈ windows.window i →
      ∀ (map₀ : M → CriticalEmbedding.E (criticalDim n)), ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ map₀ →
      ∀ (h : ℕ) (σ : ℝ) (N₀ : NormalMeanChart H h map₀ ob σ) (C : NormalMeanChart H h map₀ own σ),
      N₀.stress = tensor → C.stress = tensor → f y ∈ C.domain →
      finrank ℝ (CriticalEmbedding.E (criticalDim n)) = finrank ℝ Model + finrank ℝ (CriticalEmbedding.E h) →
      Injective (fderiv ℝ (map₀ ∘ (own.symm : Model → M)) (f y)) →
      ∀ (z : Model) (a : ℝ), 0 ≤ a → z ∈ Metric.closedBall y a → Metric.closedBall y a ⊆ N₀.domain →
      ∀ (w : {t : ℝ // 0 < t}) (R K : ℝ), WeightedJetBound 1 w (Metric.closedBall y a) N₀.row R →
        FullMetricRowJetPrice (N₀.metric z) 0 K (N₀.row z) →
      let motion := K * ((R / (w : ℝ)) * ‖z-y‖)
      motion ≤ 1 → ∀ (eOwn : (C.row (f y)).ker ≃ₗᵢ[ℝ] F)
        (eRef : (N₀.row y).ker ≃ₗᵢ[ℝ] F) (eGrid : (N₀.row z).ker ≃ₗᵢ[ℝ] F)
        (ξ ξGrid : StrongDual ℝ Model), let ξRef := ξ.comp (fderiv ℝ f y)
      ‖ξRef‖ ≤ cap → ‖ξGrid‖ ≤ cap → ∀ Δ : ℝ,
      fee*(2*Δ + motion + ‖ξRef-ξGrid‖) ≤ |(materialGridCenterMatrix tensor β u (C.row (f y)) eOwn ξ).det| →
      2*Δ ≤ |(materialGridCenterMatrix tensor β u (N₀.row z) eGrid ξGrid).det| := by
  obtain ⟨A,ha,atlasPrice⟩ := material_grid_det_in_purchased_atlas tensor β u atlas windows
  obtain ⟨B,hb,ballPrice⟩ := material_grid_det_on_measured_ball (M := M) tensor β u cap
  have apos : 0 < A := zero_lt_one.trans_le ha
  refine ⟨A*B,ha.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb apos.le),?_⟩
  intro c s small o i ob own f y seen visit map₀ reg h σ N₀ C stress stressC inC dim imm z a nn
    inBall inDomain w R K row right motion fits eOwn eRef eGrid ξ ξGrid ξRef cap₀ cap₁ Δ gap
  have center := inDomain (Metric.mem_closedBall_self nn)
  have compare := atlasPrice c s small o i y seen visit map₀ reg h σ N₀ C stress stressC center inC dim imm
    eOwn eRef ξ
  have target := ballPrice h map₀ ob σ N₀ stress y z a nn inBall inDomain w R K row right fits
    eRef eGrid ξRef ξGrid cap₀ cap₁ Δ
  rw [stress] at target
  apply target
  by_contra! less
  have wrong := mul_lt_mul_of_pos_left less apos
  rw [←mul_assoc] at wrong
  exact (not_lt_of_ge (gap.trans compare)) wrong

#print axioms material_grid_det_from_registered_reference

/-- Move a determinant inside the purchased material chart and then read it at
the grid center in the actual transported frame. The middle frame is constructed
from the two surjective rows of the same normal chart. -/
theorem purchased_grid_det_from_owner_reference
    {H : Type} {F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (dual : Module.Basis Idx ℝ (StrongDual ℝ Model))
    (basis : Module.Basis Idx ℝ F) (atlasBound cap : ℝ) :
    ∃ chartFee : ℝ, 1 ≤ chartFee ∧ ∃ rowFee : ℝ, 1 ≤ rowFee ∧
    ∀ (map₀ : M → Target), ContMDiff IM 𝓘(ℝ,Target) ∞ map₀ →
      ∀ (ob own : OpenPartialHomeomorph M Model), ob ∈ IsManifold.maximalAtlas IM ∞ M →
        own ∈ IsManifold.maximalAtlas IM ∞ M → ∀ (h : ℕ) (σ : ℝ) (N : NormalMeanChart H h map₀ own σ),
        N.stress = tensor → ∀ (met : H ≃L[ℝ] StrongDual ℝ H) (J : ℕ) (room : Set Model)
          (t R K : ℝ), 0 < t → PurchasedNormalRowBounds N met J room t R K →
        ∀ (v : Model) (rad : ℝ), Metric.closedBall v rad ⊆ room → Metric.closedBall v rad ⊆ N.domain →
        ∀ y ∈ Metric.closedBall v rad, ∀ z ∈ ob.target, ob.symm z ∈ own.source →
        let back : Model → Model := (own : M → Model) ∘ (ob.symm : Model → M)
        let inv : Model → Model := (ob : M → Model) ∘ (own.symm : Model → M)
        let row := physicalMaterialShapeRow tensor σ (map₀ ∘ (ob.symm : Model → M)) (N.frame ∘ back)
          (fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) z
        back z ∈ Metric.closedBall v rad → ‖fderiv ℝ back z‖ ≤ atlasBound →
          ‖fderiv ℝ inv (back z)‖ ≤ atlasBound →
        let motion := K*(R*‖back z-y‖)
        motion ≤ 1 → ∀ (oldBasis : (N.row y).ker ≃ₗᵢ[ℝ] F) (gridBasis : row.ker ≃ₗᵢ[ℝ] F)
          (ξ η : StrongDual ℝ Model), ‖ξ‖ ≤ cap → ‖η‖ ≤ cap → ∀ Δ : ℝ,
        rowFee*(chartFee*(2*Δ) + motion + ‖ξ-η‖) ≤
          |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis ξ).det| →
        2*Δ ≤ |(materialGridCenterMatrix tensor dual basis row gridBasis (η.comp (fderiv ℝ back z))).det| := by
  obtain ⟨A,hA,chart⟩ := material_registered_kernel_det_price tensor tensor dual basis atlasBound
  obtain ⟨B,hB,lip⟩ := material_pencil_det_lipschitz tensor dual basis cap
  obtain ⟨V,_,coord⟩ := material_registered_basis_det_price basis 2
  obtain ⟨_,_,same⟩ := measured_row_in_observer_chart (M:=M) tensor atlasBound
  let fee := max B V
  have feePositive : 0 < fee := zero_lt_one.trans_le (hB.trans (le_max_left _ _))
  refine ⟨A,hA,fee,hB.trans (le_max_left _ _),?_⟩
  intro map₀ sm ob own hOb hOwn h σ N ht met J room t R K positive prices v rad within inside
    y hy z hz source back inv row hz' forward backward motion small oldBasis gridBasis ξ η hξ hη Δ gap
  let atY := N.row y
  let atZ := N.row (back z)
  let middle : atZ.ker ≃ₗᵢ[ℝ] F := (physicalKernelEuclideanRead atZ (N.onto _ (inside hz'))).trans
    ((physicalKernelEuclideanRead atY (N.onto _ (inside hy))).symm.trans oldBasis)
  have rows := prices.unweighted_first positive within
  have derivative (b : Model) (hb : b ∈ Metric.closedBall v rad) : ‖fderiv ℝ N.row b‖ ≤ R := by
    simpa only [one_pow,one_mul,norm_iteratedFDeriv_one] using rows.2 1 le_rfl b hb
  have drift := (convex_closedBall v rad).norm_image_sub_le_of_norm_fderiv_le
    (fun b hb ↦ (N.rowSmooth.contDiffAt (N.openDomain.mem_nhds (inside hb))).differentiableAt (by simp))
    derivative hy hz'
  let sec := metricRowRightInverse met atZ
  obtain ⟨right,sectionBound⟩ := prices.section_at (within hz')
  have hK : 0 ≤ K := (norm_nonneg sec).trans sectionBound
  have move : ‖sec‖*‖atZ-atY‖ ≤ motion := mul_le_mul sectionBound drift (norm_nonneg _) hK
  have owner := material_pencil_det_at_two_rows tensor dual basis cap B V hB lip coord
    atY atZ sec right oldBasis middle ξ η hξ hη (move.trans small)
  have common := (same map₀ sm ob own hOb hOwn σ N ht z hz source (inside hz')).1
  have cancel := material_chart_jacobian_right_inverse ob own hOb hOwn z hz source
  have stress := measured_stress_chart_right_inverse tensor tensor _ _ cancel
  have transfer (Q : H) (hQ : Q ∈ atZ.ker) :
      meanObserverStressMap tensor tensor (fderiv ℝ inv (back z)) Q ∈ row.ker := by
    change row _ = 0
    rw [common,ContinuousLinearMap.comp_apply,stress]
    exact hQ
  have measured := chart (fderiv ℝ back z) (fderiv ℝ inv (back z)) cancel forward backward
    atZ.ker row.ker middle gridBasis transfer η
  have identified : |(materialGridCenterMatrix tensor dual basis atZ middle η).det| ≤
      A*|(materialGridCenterMatrix tensor dual basis row gridBasis (η.comp (fderiv ℝ back z))).det| := by
    simpa only [materialGridCenterMatrix_registered] using measured
  by_contra! fails
  have first := lt_of_le_of_lt identified (mul_lt_mul_of_pos_left fails (zero_lt_one.trans_le hA))
  have strict : |(materialGridCenterMatrix tensor dual basis atZ middle η).det| +
      ‖sec‖*‖atZ-atY‖ + ‖ξ-η‖ < A*(2*Δ) + motion + ‖ξ-η‖ := by
    linarith only [first,move]
  exact (not_lt_of_ge (gap.trans owner)) (mul_lt_mul_of_pos_left strict feePositive)

#print axioms purchased_grid_det_from_owner_reference

/-- The center recorded by this source register is the original lattice point
in its selected compact room, independently of the angle at that site. -/
theorem ReachedGaussianPartition.charged_grid_phase_center_mem (order : ℕ) (step : {s:ℝ//0<s}) (d : ℝ)
    (atoms : ∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    let Layout := Σq:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms q.1 q.2).count
    ∀ a:Fin (Fintype.card Layout),
      let i:=E₀.chargedGridRoom R order step atoms a
      (E₀.chargedGridPhaseData R order step d atoms a).2.1 ∈
        Metric.closedBall (R i.val).center (E₀.width i.val) := by
  classical
  intro Layout a i
  let key := (Fintype.equivFin Layout).symm a
  let label := key.1.2
  let pick := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm label
  exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp pick.2.property

#print axioms ReachedGaussianPartition.charged_grid_phase_center_mem

/-- At an occupied cell, use the original lattice center of a selected
letter as its fixed material reference. Its compact cutoff and the palette
diameter pay the full movement to the actual physical cell center. -/
theorem ReachedGaussianPartition.charged_grid_det_from_first_center [DecidableEq L]
    {F₁ Idx:Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [Fintype Idx] [DecidableEq Idx]
    (dual:Module.Basis Idx ℝ (StrongDual ℝ Model)) (basis:Module.Basis Idx ℝ F₁) (cap:ℝ) :
    ∃ chartFee:ℝ, 1≤chartFee ∧ ∃ rowFee:ℝ, 1≤rowFee ∧
    ∀ {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (ph:(ℕ⊕ℕ)→M→ℝ) (wv:(ℕ⊕ℕ)→ℝ)
      (cover:MixedPrimaryCover (site.withMaterialPhases ph wv) U) (src:Fin U.weight.count→FixedGaussianMaterial site)
      (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels),
      E₀.ChargedBufferedLayout R cover src geometry room →
    ∀ (w:{s:ℝ//0<s}), E₀.PhysicalBumps R w → (∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val) →
    ∀ (δ A:ℝ), 1≤A → ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A →
      (∀o:L,tsupport (site.atlas.part o)⊆site.window o) →
    ∀ (origins:L→Model) (b:{s:ℝ//0<s}) (o:L) (idx:Fin n→ℤ),
      let diameter:=(2*(n+1:ℝ))*(b:ℝ)
      (site.scale:ℝ)*diameter≤δ → A*diameter≤4*(w:ℝ) →
    ∀ (a:Fin U.weight.count), (∃z∈nativeGridPaletteWindow site origins b o idx,
      (site.chart o).symm z∈(site.chart (cover.source a)).symm '' cover.body a) →
      (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
      2*materialGridRadius n b≤site.atlas.radius →
      let i:=room a
      let own:=site.chart (owner i.val)
      let obs:=site.chart o
      let back:Model→Model:=(own:M→Model) ∘ (obs.symm:Model→M)
      let N:=(R i.val).normal
      let y:=(src a).center
      let z:=nativeGridCenter (origins o) b idx
      let row:=physicalMaterialShapeRow tensor site.slope (site.G ∘ (obs.symm:Model→M)) (N.frame ∘ back)
        (fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) z
      y∈Metric.closedBall (R i.val).center (E₀.width i.val) →
    ∀ (cut t R₀ K:ℝ) (J:ℕ), cover.body a⊆Metric.closedBall y cut → 0<t →
      PurchasedNormalRowBounds N metric J (R i.val).packet.window t R₀ K →
      let motion:=K*(R₀*(A*diameter+cut))
      motion≤1 → ∀ (oldBasis:(N.row y).ker ≃ₗᵢ[ℝ] F₁) (gridBasis:row.ker ≃ₗᵢ[ℝ] F₁)
        (ξ η:StrongDual ℝ Model), ‖ξ‖≤cap → ‖η‖≤cap → ∀ Δ:ℝ,
      rowFee*(chartFee*(2*Δ)+motion+‖ξ-η‖) ≤
        |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis ξ).det| →
      2*Δ ≤ |(materialGridCenterMatrix tensor dual basis row gridBasis (η.comp (fderiv ℝ back z))).det| := by
  let windows:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
  obtain ⟨A₀,_,transitions⟩:=measured_grid_transition_jets site.atlas windows 0
  obtain ⟨U₀,hU,V₀,hV,transfer⟩:=purchased_grid_det_from_owner_reference (M:=M) tensor dual basis A₀ cap
  refine ⟨U₀,hU,V₀,hV,?_⟩
  intro U ph wv cover src geometry room layout w bumps wide δ A hA compare carried origins b o idx diameter
    collar mesh a hit occupied seen i own obs back N y z row start cut t R₀ K J body ht prices motion small
    oldBasis gridBasis ξ η cap₁ cap₂ Δ gap
  have resident:z∈Metric.closedBall z (materialGridRadius n b):=Metric.mem_closedBall_self (materialGridRadius_pos n b).le
  obtain ⟨source,srcBody,_⟩:=E₀.charged_buffered_closed_ball_letter R ph wv cover src geometry room layout
    w bumps wide δ A hA compare carried origins b o idx collar mesh a hit occupied seen z resident
  obtain ⟨sourceEq,bodyEq,_⟩:=layout.2 a
  have inChart:obs.symm z∈own.source:=by simpa only [FixedGaussianMaterial.chart,sourceEq,own,i] using source
  have finish:back z∈Metric.closedBall (R i.val).center (E₀.width i.val):=by
    simpa only [bodyEq,FixedGaussianMaterial.chart,sourceEq,back,own,i,Function.comp_apply] using srcBody
  let interior:=(R i.val).packet.window
  have roomIn:Metric.closedBall (R i.val).center (E₀.width i.val)⊆interior:=fun q hq ↦
    (R i.val).subset (((E₀.buffer i.val).2 hq).1)
  have domain:interior⊆N.domain:=(R i.val).packet.inDomain
  have distance:=E₀.charged_buffered_closed_ball_lattice_distance R ph wv cover src geometry room layout
    w bumps wide δ A hA compare carried origins b o idx collar mesh a hit occupied seen z resident cut body
  have bounded:‖back z-y‖≤A*diameter+cut:=by
    simpa only [FixedGaussianMaterial.chart,sourceEq,back,own,i,y,dist_eq_norm,Function.comp_apply] using distance
  have visit:obs.symm z∈site.window (owner i.val):=by
    have temp:= (interior_subset ((R i.val).source (subset_closure (((E₀.buffer i.val).2 finish).1)))).2
    simpa only [back,own,Function.comp_apply,own.left_inv inChart] using temp
  have visible:z∈site.obs o:=physicalGrid_closedBall_observed site origins b o idx occupied seen resident
  have target:z∈obs.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ visible
  have trans:=transitions site.center site.scale site.smallScale o (owner i.val) z visible target visit
  have forward:‖fderiv ℝ back z‖≤A₀:=by
    simpa only [norm_iteratedFDeriv_one,pow_one] using trans.1 1 le_rfl (by decide)
  have smooth:ContMDiff IM 𝓘(ℝ,Target) ∞ site.G:=
    (show ContDiff ℝ ∞ (fun u:Target=>(site.scale:ℝ)⁻¹ • u) from contDiff_id.const_smul _).contMDiff.comp site.smooth
  let Nd:=E₀.collarEquation R i
  have lower:0≤R₀:=(prices.unweighted_first ht roomIn).1
  have kNN:0≤K:=(norm_nonneg _).trans (prices.section_at (roomIn finish)).2
  have move:K*(R₀*‖back z-y‖)≤motion:=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bounded lower) kNN
  have read:=transfer site.G smooth obs own (original_mixed_chart_maximal (site:=site) o)
    (original_mixed_chart_maximal (site:=site) (owner i.val)) h site.slope Nd (R i.val).tensor_eq metric
    J _ t R₀ K ht prices (R i.val).center (E₀.width i.val) roomIn (roomIn.trans domain)
    y start z target inChart finish forward trans.2 (move.trans small) oldBasis gridBasis ξ η cap₁ cap₂ Δ
  apply read
  exact (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_left move _) _) (zero_le_one.trans hV)).trans gap

#print axioms ReachedGaussianPartition.charged_grid_det_from_first_center

/-- At an occupied cell the footprint gives two distinct distances.
One is to the center of the flight room and the other is to the
registered lattice point. -/
structure ChargedLatticeLetterAt (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (i:L) (roomCenter latticeCenter:Model) (w step cut:ℝ) (p:M) : Prop where
  ownerWindow : p∈site.window i
  centerTarget : latticeCenter∈(site.chart i).target
  toRoom : _root_.Dist.dist (site.chart i p) roomCenter≤step+4*w
  toLattice : _root_.Dist.dist (site.chart i p) latticeCenter≤step+cut

theorem ReachedGaussianPartition.charged_lattice_letter_at [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (phase:(ℕ⊕ℕ)→M→ℝ) (wave:(ℕ⊕ℕ)→ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (src:Fin U.weight.count→FixedGaussianMaterial site) (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model)
    (room:Fin U.weight.count→↥E₀.labels) (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ))
    (a:Fin U.weight.count) (hit:∃y∈nativeGridPaletteWindow site origins b o idx,
      (site.chart o).symm y∈(site.chart (cover.source a)).symm '' cover.body a)
    (liveCell:(physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation:2*materialGridRadius n b≤site.atlas.radius)
    (z:Model) (inBall:z∈Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b))
    (cut:ℝ) (smallBody:cover.body a⊆Metric.closedBall (src a).center cut)
    (atCenter:(src a).center∈Metric.closedBall (R (room a).val).center (E₀.width (room a).val)) :
    ChargedLatticeLetterAt site (owner (room a).val) (R (room a).val).center (src a).center
      (w:ℝ) (A*((2*(n+1:ℝ))*(b:ℝ))) cut ((site.chart o).symm z) := by
  let i:=room a
  let own:=site.chart (owner i.val)
  let p:=(site.chart o).symm z
  obtain ⟨srcEq,bodyEq,supported⟩:=layout.2 a
  have anchor:=E₀.charged_buffered_closed_ball_support_anchor R phase wave cover src geometry room layout
    w bumps wide δ A hA compare carried origins b o idx collar mesh a hit liveCell observation z inBall
  have visible:p∈own.source:=by simpa only [p,i,own,FixedGaussianMaterial.chart,srcEq] using anchor.1
  have inRoom:own p∈Metric.closedBall (R i.val).center (E₀.width i.val):=by
    simpa only [p,i,own,bodyEq,FixedGaussianMaterial.chart,srcEq] using anchor.2.1
  have window:p∈site.window (owner i.val):=by
    have h:= (interior_subset ((R i.val).source (subset_closure (((E₀.buffer i.val).2 inRoom).1)))).2
    change own.symm (own p)∈site.window (owner i.val) at h
    rwa [own.left_inv visible] at h
  have centerTarget:(src a).center∈own.target:=((E₀.buffer i.val).2 atCenter).2
  obtain ⟨v,hv,nearPoint⟩:=anchor.2.2.2
  have step:_root_.Dist.dist (own p) v≤A*((2*(n+1:ℝ))*(b:ℝ)):=by
    simpa only [own,p,i,FixedGaussianMaterial.chart,srcEq] using nearPoint
  have vTarget:v∈own.target:=by
    have access:=(src a).target ((layout.1 a).2.2.2.2 hv)
    simpa only [own,i,FixedGaussianMaterial.chart,srcEq] using access
  have support:own.symm v∈tsupport (E₀.amplitude R i):=by
    apply supported
    exact ⟨v,hv,by simp only [own,i,FixedGaussianMaterial.chart,srcEq]⟩
  obtain ⟨_,_,inner,_,_,supports,_⟩:=bumps
  have used:own.symm v∈tsupport (materialPhysicalBump own (R i.val).center w):=by
    rw [←supports i,←materialSquareAmplitude_tsupport E₀.amplitudeBase i]
    exact support
  have four:=(materialPhysicalBump_support_read own (R i.val).center w
    ((inner i).trans inter_subset_right) used).2
  rw [own.right_inv vTarget] at four
  exact ⟨window,centerTarget,(dist_triangle (own p) v _).trans (add_le_add step four),
    (dist_triangle (own p) v _).trans (add_le_add step (Metric.mem_closedBall.mp (smallBody hv)))⟩

/-- Choose the first label's physical lattice point once, independently of
the observing cell. Each other letter which meets that cell can be evaluated
there in its own original chart. -/
theorem ChargedLatticeLetterAt.common_reference
    {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {p:M} {i j:L} {y₁ y₂ c₁ c₂:Model}
    {w t₁ t₂ cut₁ cut₂ δ A:ℝ} (first:ChargedLatticeLetterAt site i y₁ c₁ w t₁ cut₁ p)
    (second:ChargedLatticeLetterAt site j y₂ c₂ w t₂ cut₂ p)
    (hA:0≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (collar:(site.scale:ℝ)*(t₁+cut₁)≤δ) (fit:A*(t₁+cut₁)+t₂≤4*w) :
    let ref:=(site.chart i).symm c₁
    ref∈(site.chart j).source ∧ (site.chart j) ref∈Metric.closedBall y₂ (8*w) ∧
      _root_.Dist.dist ((site.chart j) ref) ((site.chart j) p)≤A*(t₁+cut₁) ∧
      _root_.Dist.dist ((site.chart j) ref) c₂≤A*(t₁+cut₁)+t₂+cut₂ := by
  intro ref
  let ob:=site.chart i
  let own:=site.chart j
  have pSource:p∈ob.source:=site.inside i first.ownerWindow
  have refSource:ref∈ob.source:=ob.map_target first.centerTarget
  have pin:ob ref=c₁:=ob.right_inv first.centerTarget
  have d:_root_.Dist.dist (ob ref) (ob p)≤t₁+cut₁:=by rw [pin,dist_comm]; exact first.toLattice
  have nonneg:0≤t₁+cut₁:=(dist_nonneg : 0≤_root_.Dist.dist (ob p) c₁).trans first.toLattice
  have δnonneg:0≤δ:=(mul_nonneg site.scale.property.le nonneg).trans collar
  have same:(site.scale:ℝ)*_root_.Dist.dist (ob p) (ob p)≤δ:=by simpa only [dist_self,mul_zero] using δnonneg
  obtain ⟨visible,jump⟩:=compare site.center site.scale i j p p ref second.ownerWindow
    first.ownerWindow refSource pSource same ((mul_le_mul_of_nonneg_left d site.scale.property.le).trans collar)
  have moved:_root_.Dist.dist (own ref) (own p)≤A*(t₁+cut₁):=jump.trans (mul_le_mul_of_nonneg_left d hA)
  have toRoom:_root_.Dist.dist (own ref) y₂≤A*(t₁+cut₁)+(t₂+4*w):=
    (dist_triangle _ (own p) _).trans (add_le_add moved second.toRoom)
  have toCenter:_root_.Dist.dist (own ref) c₂≤A*(t₁+cut₁)+(t₂+cut₂):=
    (dist_triangle _ (own p) _).trans (add_le_add moved second.toLattice)
  exact ⟨visible,Metric.mem_closedBall.mpr (by linarith only [toRoom,fit]),moved,
    by simpa only [add_assoc] using toCenter⟩

theorem ReachedGaussianPartition.charged_lattice_reference_window
    {p:M} {i:L} {j:↥E₀.labels} {y c₁ c₂:Model} {w t₁ t₂ cut₁ cut₂ δ A:ℝ}
    (first:ChargedLatticeLetterAt site i y c₁ w t₁ cut₁ p)
    (second:ChargedLatticeLetterAt site (owner j.val) (R j.val).center c₂ w t₂ cut₂ p)
    (hA:0≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (collar:(site.scale:ℝ)*(t₁+cut₁)≤δ) (fit:A*(t₁+cut₁)+t₂≤4*w) (wide:8*w≤E₀.width j.val) :
    let ref:=(site.chart i).symm c₁
    let y₀:=(site.chart (owner j.val)) ref
    ref∈(site.chart (owner j.val)).source ∧
      y₀∈Metric.closedBall (R j.val).center (E₀.width j.val) ∧
      y₀∈(R j.val).active ∧ y₀∈(R j.val).packet.window ∧ y₀∈(R j.val).normal.domain ∧
      _root_.Dist.dist y₀ c₂≤A*(t₁+cut₁)+t₂+cut₂ := by
  intro ref y₀
  obtain ⟨visible,inner,_,motion⟩:=first.common_reference second hA compare collar fit
  have hK:y₀∈Metric.closedBall (R j.val).center (E₀.width j.val):=Metric.closedBall_subset_closedBall wide inner
  have active:=((E₀.buffer j.val).2 hK).1
  have inWindow:=(R j.val).subset active
  exact ⟨visible,hK,active,inWindow,(R j.val).packet.inDomain inWindow,motion⟩

#print axioms ReachedGaussianPartition.charged_lattice_letter_at
#print axioms ReachedGaussianPartition.charged_lattice_reference_window

/-- The two finite-atlas bounds used by the reference calculation are chosen
before the chart origins, scale, occupied solving cell and Gaussian labels. -/
def chargedReferenceJacobianPrice {L₁:Type*} [Fintype L₁]
    (atlas:BufferedScalarAtlas L₁ n M) (windows:MixedPriceGeometry atlas) : ℝ :=
  max (measured_grid_transition_jets atlas windows 0).choose
    (compact_material_native_transition_price atlas.chart atlas.smoothChart windows.window
      (fun i=>(windows.closed i).isCompact) windows.inside 2).choose

/-- Freeze the change between the two owners at the first registered center.
The observer-to-first-owner map is evaluated at its actual point. The Hessian
of the change between owners is paid along the segment inside both original
material windows. -/
theorem ReachedGaussianPartition.charged_reference_jacobians
    (o:L) (z:Model) (seen:z∈site.obs o)
    (i j:↥E₀.labels) {c₁ c₂:Model} {w t₁ t₂ cut₁ cut₂ δ A:ℝ}
    (first:ChargedLatticeLetterAt site (owner i.val) (R i.val).center c₁ w t₁ cut₁
      ((site.chart o).symm z))
    (second:ChargedLatticeLetterAt site (owner j.val) (R j.val).center c₂ w t₂ cut₂
      ((site.chart o).symm z))
    (center:c₁∈Metric.closedBall (R i.val).center (E₀.width i.val))
    (wide:∀k:↥E₀.labels,8*w≤E₀.width k.val) (step:t₁≤4*w)
    (hA:0≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (collar:(site.scale:ℝ)*(t₁+cut₁)≤δ) (fit:A*(t₁+cut₁)+t₂≤4*w) :
    let B:=chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let ob:=site.chart o
    let e₁:=site.chart (owner i.val)
    let e₂:=site.chart (owner j.val)
    let firstLeg:Model→Model:=(e₁:M→Model) ∘ (ob.symm:Model→M)
    let cross:Model→Model:=(e₂:M→Model) ∘ (e₁.symm:Model→M)
    let direct:Model→Model:=(e₂:M→Model) ∘ (ob.symm:Model→M)
    let C:=fderiv ℝ direct z
    let Z:=(fderiv ℝ cross c₁).comp (fderiv ℝ firstLeg z)
    1≤B ∧ ‖C‖≤B ∧ ‖C-Z‖≤B^3*(t₁+cut₁) ∧
      ∀ξ η:StrongDual ℝ Model,‖ξ.comp C-η.comp Z‖≤
        ‖ξ-η‖*B+‖η‖*(B^3*(t₁+cut₁)) := by
  intro B ob e₁ e₂ firstLeg cross direct C Z
  let windows:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
  let survey:=measured_grid_transition_jets site.atlas windows 0
  let ownerJets:=compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart
    windows.window (fun k=>(windows.closed k).isCompact) windows.inside 2
  have b₁:survey.choose≤B:=le_max_left _ _
  have b₂:ownerJets.choose≤B:=le_max_right _ _
  have bpos:1≤B:=survey.choose_spec.1.trans b₁
  let p:=ob.symm z
  let x:=e₁ p
  have hz:z∈ob.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
  have ps₁:p∈e₁.source:=site.inside _ first.ownerWindow
  have maxOb:=original_mixed_chart_maximal (site:=site) o
  have max₁:=original_mixed_chart_maximal (site:=site) (owner i.val)
  have max₂:=original_mixed_chart_maximal (site:=site) (owner j.val)
  have fcost:‖fderiv ℝ firstLeg z‖≤B:=by
    have q:=survey.choose_spec.2 site.center site.scale site.smallScale o (owner i.val)
      z seen hz first.ownerWindow
    exact (by simpa only [norm_iteratedFDeriv_one,pow_one] using q.1 1 le_rfl (by decide) :
      ‖fderiv ℝ firstLeg z‖≤survey.choose).trans b₁
  have dcost:‖C‖≤B:=by
    have q:=survey.choose_spec.2 site.center site.scale site.smallScale o (owner j.val)
      z seen hz second.ownerWindow
    exact (by simpa only [norm_iteratedFDeriv_one,pow_one] using q.1 1 le_rfl (by decide) :
      ‖C‖≤survey.choose).trans b₁
  let K:=Metric.closedBall (R i.val).center (E₀.width i.val) ∩ Metric.closedBall x (t₁+cut₁)
  have nonneg:0≤t₁+cut₁:=dist_nonneg.trans first.toLattice
  have startDist:_root_.Dist.dist x (R i.val).center≤8*w:=first.toRoom.trans (by linarith only [step])
  have hx:x∈K:=⟨Metric.mem_closedBall.mpr (startDist.trans (wide i)),
    Metric.mem_closedBall_self nonneg⟩
  have hc:c₁∈K:=⟨center,Metric.mem_closedBall.mpr (by simpa only [dist_comm c₁ x] using first.toLattice)⟩
  have hhδ:0≤δ:=(mul_nonneg site.scale.property.le nonneg).trans collar
  let Ω:=e₁.target∩(e₁.symm:Model→M) ⁻¹' e₂.source
  have op:IsOpen Ω:=e₁.isOpen_inter_preimage_symm e₂.open_source
  have paid (q:Model) (hq:q∈K) :
      q∈Ω ∧ e₁.symm q∈site.window (owner j.val)∩site.window (owner i.val) := by
    have inner:= (E₀.buffer i.val).2 hq.1
    have initial:=interior_subset ((R i.val).source (subset_closure inner.1))
    have d:_root_.Dist.dist (e₁ (e₁.symm q)) (e₁ p)≤t₁+cut₁:=by
      rw [e₁.right_inv inner.2]
      exact Metric.mem_closedBall.mp hq.2
    obtain ⟨visible,small⟩:=compare site.center site.scale (owner i.val) (owner j.val) p p (e₁.symm q)
      second.ownerWindow first.ownerWindow (e₁.map_target inner.2) ps₁
      (by simpa only [dist_self,mul_zero] using hhδ)
      ((mul_le_mul_of_nonneg_left d site.scale.property.le).trans collar)
    have move:_root_.Dist.dist (e₂ (e₁.symm q)) (e₂ p)≤A*(t₁+cut₁):=
      small.trans (mul_le_mul_of_nonneg_left d hA)
    have room:_root_.Dist.dist (e₂ (e₁.symm q)) (R j.val).center≤8*w:=
      (dist_triangle _ (e₂ p) _).trans ((add_le_add move second.toRoom).trans (by linarith only [fit]))
    have secondInner:=(E₀.buffer j.val).2 (Metric.mem_closedBall.mpr (room.trans (wide j)))
    have secondWindow:=(interior_subset ((R j.val).source (subset_closure secondInner.1))).2
    change e₂.symm (e₂ (e₁.symm q))∈site.window (owner j.val) at secondWindow
    rw [e₂.left_inv visible] at secondWindow
    exact ⟨⟨inner.2,visible⟩,secondWindow,initial.2⟩
  have sc:ContDiffOn ℝ ∞ cross Ω:=maximalTransition_contDiffOn max₂ max₁
  have ds:=sc.fderiv_of_isOpen op (m:=∞) (by simp)
  have hess (q:Model) (hq:q∈K) : ‖fderiv ℝ (fderiv ℝ cross) q‖≤B^2:=by
    have iq:=paid q hq
    have secondJet:=ownerJets.choose_spec.2 (owner j.val) (owner i.val)
      (site.center _) (site.center _) site.scale site.smallScale 2 (by decide) le_rfl q iq.1.1 iq.2
    have eq:‖fderiv ℝ (fderiv ℝ cross) q‖=‖iteratedFDeriv ℝ 2 cross q‖:=by
      rw [←norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact eq.trans_le (secondJet.trans (pow_le_pow_left₀ (zero_le_one.trans ownerJets.choose_spec.1) b₂ 2))
  have cv:Convex ℝ K:=(convex_closedBall _ _).inter (convex_closedBall _ _)
  have move:=cv.norm_image_sub_le_of_norm_fderiv_le
    (fun q hq=>(ds.contDiffAt (op.mem_nhds (paid q hq).1)).differentiableAt (by simp)) hess hc hx
  have changeJ:‖fderiv ℝ cross x-fderiv ℝ cross c₁‖≤B^2*(t₁+cut₁):=
    move.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using first.toLattice)
      (sq_nonneg B))
  let O:=ob.target∩(ob.symm:Model→M) ⁻¹' e₁.source
  have openO:IsOpen O:=ob.isOpen_inter_preimage_symm e₁.open_source
  have reg:ContDiffOn ℝ ∞ firstLeg O:=maximalTransition_contDiffOn max₁ maxOb
  have agrees:direct=ᶠ[𝓝 z] cross ∘ firstLeg:=by
    filter_upwards [openO.mem_nhds (show z∈O from ⟨hz,ps₁⟩)] with v hv
    change e₂ (ob.symm v)=e₂ (e₁.symm (e₁ (ob.symm v)))
    rw [e₁.left_inv hv.2]
  have chain:C=(fderiv ℝ cross x).comp (fderiv ℝ firstLeg z):=agrees.fderiv_eq.trans
    (fderiv_comp z ((sc.contDiffAt (op.mem_nhds (paid x hx).1)).differentiableAt (by simp))
      ((reg.contDiffAt (openO.mem_nhds (show z∈O from ⟨hz,ps₁⟩))).differentiableAt (by simp)))
  have actual:(C-Z)=(fderiv ℝ cross x-fderiv ℝ cross c₁).comp (fderiv ℝ firstLeg z):=by
    rw [chain]
    ext u
    rfl
  have drift:‖C-Z‖≤B^3*(t₁+cut₁):=by
    rw [actual]
    calc
      _≤_:=ContinuousLinearMap.opNorm_comp_le _ _
      _≤(B^2*(t₁+cut₁))*B:=mul_le_mul changeJ fcost (norm_nonneg _) (mul_nonneg (sq_nonneg B) nonneg)
      _=_:=by ring
  refine ⟨bpos,dcost,drift,?_⟩
  intro ξ η
  have sep:ξ.comp C-η.comp Z=(ξ-η).comp C+η.comp (C-Z):=by
    ext u
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [sep]
  exact (norm_add_le _ _).trans (add_le_add
    (((ξ-η).opNorm_comp_le C).trans (mul_le_mul_of_nonneg_left dcost (norm_nonneg _)))
    ((η.opNorm_comp_le (C-Z)).trans (mul_le_mul_of_nonneg_left drift (norm_nonneg _))))

#print axioms ReachedGaussianPartition.charged_reference_jacobians

theorem ReachedGaussianPartition.charged_registered_lattice_letters [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val

    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let price:=primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let wave:=chargedWaveRegister U.weight.count d later
      ∃cover:MixedPrimaryCover (site.withMaterialPhases phase wave) U,cover.countRate=price.coefficient ∧
        cover.loss=price.loss*⟨par.β,par.beta_pos.le⟩ ∧
        E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) room ∧
      (∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee) ∧
        ∀(wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val) (δ A:ℝ),1≤A →
          ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A →
          (∀o:L,tsupport (site.atlas.part o)⊆site.window o) →
        ∀(origins:L→Model) (b:{u:ℝ//0<u}) (o:L) (idx:Fin n→ℤ),
          let diam:=(2*(n+1:ℝ))*(b:ℝ)
          (site.scale:ℝ)*diam≤δ → A*diam≤4*(w:ℝ) →
          (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
          2*materialGridRadius n b≤site.atlas.radius →
        ∀(a:Fin U.weight.count),(∃y∈nativeGridPaletteWindow site origins b o idx,
          (site.chart o).symm y∈(site.chart (cover.source a)).symm '' cover.body a) →
        ∀z∈Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b),
          (src a).center=center a ∧ ChargedLatticeLetterAt site (owner (room a).val)
            (R (room a).val).center (center a) (w:ℝ) (A*diam)
            (Real.sqrt (n:ℝ)*((d:ℝ)*(2/site.amplitude^par.β))) ((site.chart o).symm z) := by
  classical
  intro d prim U layout enum room pick center jac magnitude tariff price
  obtain ⟨rawCover,countEq,lossEq,src,receipt,smallBody,rows⟩ :=
    E₀.charged_sitewise_native_velocities_with_center_radius R order p N sheets angles C par band
      small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted atoms angleBound other later
  refine ⟨src,?_⟩
  intro phase wave
  let cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U :=
    ⟨rawCover.source,rawCover.body,rawCover.primary,rawCover.closed,rawCover.realBody,rawCover.imagBody,
      rawCover.label,rawCover.countRate,rawCover.loss,rawCover.count⟩
  refine ⟨cover,countEq,lossEq,receipt,rows,?_⟩
  intro wide δ A hA compare carried origins b o idx diam collar mesh live observation a hit z hz
  have centerEq : (src a).center=center a := (rows a).2.2.1
  have atCenter : center a∈Metric.closedBall (R (room a).val).center (E₀.width (room a).val) :=
    E₀.charged_grid_phase_center_mem R order step d atoms a
  have registered:=E₀.charged_lattice_letter_at R phase wave cover src (E₀.chargedGridPhaseData R order step d atoms)
    room receipt w bumps wide δ A hA compare carried origins b o idx collar mesh a hit live observation z hz
    (Real.sqrt (n:ℝ)*((d:ℝ)*(2/site.amplitude^par.β)))
    (by rw [centerEq];exact smallBody a) (by rw [centerEq];exact atCenter)
  exact ⟨centerEq,centerEq ▸ registered⟩

#print axioms ReachedGaussianPartition.charged_registered_lattice_letters

/-- The actual coarse solving mesh and the actual cutoff of each of the
two bands have a common entry. The displacement of the second lattice
center, divided by its flight width, retains the determinant power. -/
theorem exists_charged_lattice_reference_entry_with_span {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (A δ fee tolerance:ℝ) (hA:1≤A) (hδ:0<δ) (feeNN:0≤fee) (tol:0<tolerance) :
    ∃entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry→
      let e:=blockExponent stage
      let w:=33*h^(e/2-e/640)/128
      let diam:=(2*(n+1:ℝ))*Real.sqrt (h^e)
      let step:=A*diam
      let cut:=fun x:ℝ=>Real.sqrt (n:ℝ)*(Real.sqrt (h^x)*(2/h^par.β))
      ∀s:ℝ,0≤s→s≤1→∀x y:ℝ,(x=e ∨ x=e+2*par.β)→(y=e ∨ y=e+2*par.β)→
        ((A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ)))*h^(e/2-par.β)≤w ∧
        A*(step+cut x)+step+cut y≤((A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ)))*h^(e/2-par.β) ∧
        s*diam≤δ ∧ step≤4*w ∧ s*(step+cut x)≤δ ∧ A*(step+cut x)+step≤4*w ∧
        fee*((A*(step+cut x)+step+cut y)/w)≤tolerance*(h^(2*par.β))^n*h^par.η := by
  let base:=A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ)
  let span:=(A+1)*base
  have nn:0≤A:=zero_le_one.trans hA
  have mon:0≤base:=by dsimp only [base];positivity
  have spanNN:0≤span:=mul_nonneg (by linarith only [hA]) mon
  let target:=min δ (min 1 tolerance)
  have positive:0<target:=lt_min hδ (lt_min one_pos tol)
  let cost:=max 1 fee
  have costOne:1≤cost:=le_max_left _ _
  obtain ⟨entry,pos,one,paid⟩:=exists_registered_cluster_transfer_entry par span cost target 1
    spanNN (zero_le_one.trans costOne) positive one_pos
  refine ⟨entry,pos,one,?_⟩
  intro h hp low e w diam step cut s hs ss x y xb yb
  let u:=h^(e/2-par.β)
  have small:=low.trans one
  have hβ:0<h^par.β:=Real.rpow_pos_of_pos hp _
  have hu:0≤u:=Real.rpow_nonneg hp.le _
  have wp:0<w:=by dsimp only [w];positivity
  have wone:w≤1:=by
    have p:=Real.rpow_le_one hp.le small (show 0≤e/2-e/640 by dsimp only [e];linarith only [blockExponent_pos stage])
    change 33*h^(e/2-e/640)/128≤1
    linarith only [p]
  have uratio:h^(e/2)/h^par.β=u:=by dsimp only [u];rw [Real.rpow_sub hp]
  have sqrtBound (x:ℝ) (band:x=e ∨ x=e+2*par.β):Real.sqrt (h^x)≤h^(e/2):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    rcases band with eq|eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have widen:h^(e/2)≤u:=Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [par.beta_pos])
  have dBound:diam≤(2*(n+1:ℝ))*u:=
    mul_le_mul_of_nonneg_left ((sqrtBound e (Or.inl rfl)).trans widen) (by positivity)
  have cutBound (a:ℝ) (band:a=e ∨ a=e+2*par.β):cut a≤(2*Real.sqrt (n:ℝ))*u:=by
    calc
      cut a = (2*Real.sqrt (n:ℝ))*(Real.sqrt (h^a)/h^par.β) := by dsimp only [cut]; ring
      _ ≤ (2*Real.sqrt (n:ℝ))*(h^(e/2)/h^par.β) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sqrtBound a band) hβ.le) (by positivity)
      _ = _ := by rw [uratio]
  have leg (a:ℝ) (band:a=e ∨ a=e+2*par.β):step+cut a≤base*u:=by
    have bound:=add_le_add (mul_le_mul_of_nonneg_left dBound nn) (cutBound a band)
    dsimp only [step,base]
    linarith only [bound]
  have total:A*(step+cut x)+step+cut y≤span*u:=by
    have bound:=add_le_add (mul_le_mul_of_nonneg_left (leg x xb) nn) (leg y yb)
    dsimp only [span]
    linarith only [bound]
  have diamNN:0≤diam:=by dsimp only [diam];positivity
  have stepNN:0≤step:=mul_nonneg nn diamNN
  have cutNN (a:ℝ):0≤cut a:=by dsimp only [cut];positivity
  have firstNN:=add_nonneg stepNN (cutNN x)
  have bigNN:0≤span*u:=mul_nonneg spanNN hu
  have weight:(h^(2*par.β))^n*h^par.η≤1:= by
    have v:=Real.rpow_le_one hp.le small (mul_nonneg (by norm_num:0≤(2:ℝ)) par.beta_pos.le)
    calc
      _ ≤ 1*1 := mul_le_mul (pow_le_one₀ (Real.rpow_nonneg hp.le _) v)
        (Real.rpow_le_one hp.le small par.eta_pos.le) (Real.rpow_nonneg hp.le _) zero_le_one
      _ = _ := one_mul _
  have shrunk:=((paid h hp low).2 (span*u) bigNN le_rfl)
  have ratio:span*u/w≤target:=by
    have unit:span*u/w≤cost*(span*u/w):=le_mul_of_one_le_left (div_nonneg bigNN wp.le) costOne
    have tar:target*(h^(2*par.β))^n*h^par.η≤target:=by
      rw [mul_assoc]
      exact mul_le_of_le_one_right positive.le weight
    exact unit.trans (shrunk.trans tar)
  have cap:span*u≤target:=((div_le_iff₀ wp).mp ratio).trans (mul_le_of_le_one_right positive.le wone)
  have tδ:target≤δ:=min_le_left _ _
  have tOne:target≤1:=(min_le_right _ _).trans (min_le_left _ _)
  have budget:span*u≤w:=(div_le_one wp).mp (ratio.trans tOne)
  have scaleMotion:s*(step+cut x)≤δ:=by
    have enlarge:step+cut x≤A*(step+cut x):=le_mul_of_one_le_left firstNN hA
    have sBound:step+cut x≤target:=by linarith only [enlarge,total,cap,stepNN,cutNN y]
    exact (mul_le_of_le_one_left firstNN ss).trans (sBound.trans tδ)
  have diamStep:diam≤step:=le_mul_of_one_le_left diamNN hA
  have smallDiagram:s*diam≤δ:=(mul_le_mul_of_nonneg_left
    (diamStep.trans (le_add_of_nonneg_right (cutNN x))) hs).trans scaleMotion
  have full:A*(step+cut x)+step≤w:=by linarith only [total,budget,cutNN y]
  refine ⟨budget,total,smallDiagram,by linarith only [full,mul_nonneg nn firstNN,wp],scaleMotion,
    by linarith only [full,wp],?_⟩
  calc
    _ ≤ cost*(span*u/w) := mul_le_mul (le_max_right 1 fee) (div_le_div_of_nonneg_right total wp.le)
      (div_nonneg (by linarith only [mul_nonneg nn firstNN,stepNN,cutNN y]) wp.le) (zero_le_one.trans costOne)
    _ ≤ target*(h^(2*par.β))^n*h^par.η := shrunk
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (pow_nonneg (Real.rpow_nonneg hp.le _) _))
      (Real.rpow_nonneg hp.le _)


theorem exists_charged_lattice_reference_entry {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (A δ fee tolerance:ℝ) (hA:1≤A) (hδ:0<δ) (feeNN:0≤fee) (tol:0<tolerance) :
    ∃entry>0,entry≤1 ∧ ∀h:ℝ,0<h→h≤entry→
      let e:=blockExponent stage
      let w:=33*h^(e/2-e/640)/128
      let diam:=(2*(n+1:ℝ))*Real.sqrt (h^e)
      let step:=A*diam
      let cut:=fun x:ℝ=>Real.sqrt (n:ℝ)*(Real.sqrt (h^x)*(2/h^par.β))
      ∀s:ℝ,0≤s→s≤1→∀x y:ℝ,(x=e ∨ x=e+2*par.β)→(y=e ∨ y=e+2*par.β)→
        s*diam≤δ ∧ step≤4*w ∧ s*(step+cut x)≤δ ∧ A*(step+cut x)+step≤4*w ∧
        fee*((A*(step+cut x)+step+cut y)/w)≤tolerance*(h^(2*par.β))^n*h^par.η := by
  obtain ⟨entry,hp,one,works⟩:=exists_charged_lattice_reference_entry_with_span par A δ fee tolerance
    hA hδ feeNN tol
  refine ⟨entry,hp,one,?_⟩
  intro h hh low e w diam step cut s hs ss x y xb yb
  exact (works h hh low s hs ss x y xb yb).2.2

#print axioms exists_charged_lattice_reference_entry

/-- Read the word of an occupied solving cell on the two actual primary
registers. The first point is the fixed lattice center of its letter.
Every letter of that word sees this point in its own packet window. -/
theorem ReachedGaussianPartition.charged_visible_radial_cell_words [DecidableEq L]
    (order p N sheets degree slots:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (widthEq:(w:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (within:∀t,Real.sqrt (site.amplitude^(x t))≤(w:ℝ))
    (bumps:Eᵣ.PhysicalBumps Rᵣ w) (wide:∀i:↥Eᵣ.labels,8*(w:ℝ)≤Eᵣ.width i.val)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (cut:∀i:↥Eᵣ.labels,(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀t i a,Eᵣ.admitsBand Rᵣ order par (x t) site.amplitude i a)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (A δ fee tolerance:ℝ) (hA:1≤A) (hδ:0<δ) (feeNN:0≤fee) (tol:0<tolerance)
    (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o) :
    let entry:=(exists_charged_lattice_reference_entry_with_span par A δ fee tolerance hA hδ feeNN tol).choose
    let e:=blockExponent stage
    let h₀:=site.amplitude
    let span:=(A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    let halo:=span*h₀^(e/2-par.β)
    let b:{s:ℝ//0<s}:=⟨Real.sqrt (h₀^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d:=fun t:Fin 2=>(⟨Real.sqrt (h₀^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Key:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let center:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone:=chargedVisibleClusterZone site.chart (fun a:Key=>owner a.2.1.val) center
      (fun a:Key=>(Rᵣ a.2.1.val).packet.window) halo
    h₀≤entry → 0≤halo ∧ halo≤(w:ℝ) ∧
    ∀ (packets:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots)
      (other:Fin 2→(ℕ⊕ℕ)→M→ℝ) (later:Fin 2→(ℕ⊕ℕ)→ℝ),
      let index:=fun (t:Fin 2) (i:↥Eᵣ.labels)=>(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step t))).symm
      let atoms:=fun t i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets t ⟨i,index t i l⟩)
      let prim:=fun t i=>Eᵣ.chargedGridPrimary Rᵣ order p C par (band t) i (d t) (step t)
      let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
      let lay:=fun t:Fin 2=>Σp:(Σi:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))),
        Fin 1×Fin slots
      let room:=fun (t:Fin 2) (l:Fin (U t).weight.count)=>((Fintype.equivFin (lay t)).symm l).1.1
      let ticket:=fun a:Key=>Fintype.equivFin (lay a.1)
        ⟨⟨a.2.1,Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ a.2.1 (step a.1)) a.2.2.1⟩,0,a.2.2.2⟩
      ∃(src:∀t:Fin 2,Fin (U t).weight.count→FixedGaussianMaterial site)
        (cover:∀t:Fin 2,MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister (src t) (other t))
          (chargedWaveRegister (U t).weight.count (d t) (later t))) (U t)),
        (∀t,(cover t).countRate=(primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2).coefficient ∧
          (cover t).loss=(primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2).loss*
            ⟨par.β,par.beta_pos.le⟩ ∧ Eᵣ.ChargedBufferedLayout Rᵣ (cover t) (src t)
              (Eᵣ.chargedGridPhaseData Rᵣ order (step t) (d t) (atoms t)) (room t)) ∧
        ∀(origins:L→Model) (o:L) (idx:Fin n→ℤ),
          (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
          2*materialGridRadius n b≤site.atlas.radius →
          let occupied:=Finset.univ.filter fun a:Key=>∃z∈nativeGridPaletteWindow site origins b o idx,
            (site.chart o).symm z∈(site.chart ((cover a.1).source (ticket a))).symm '' (cover a.1).body (ticket a)
          ∀m:Key→₀ℤ,m∈integerPrimaryWords occupied 4 →
            (∀a∈m.support,∀l∈m.support,l∈zone a) ∧
            (2≤m.support.card → ∃sign:Fin 4→Fin 3,∃ℓ:Fin 4→Key,
              (some sign,ℓ)∈registeredClusterTests zone ∧ quarticOccurrenceWord sign ℓ=m ∧ ∀j,ℓ j∈m.support) := by
  classical
  intro entry e h₀ span halo b d Sites Key center zone low
  have spec:=(exists_charged_lattice_reference_entry_with_span par A δ fee tolerance hA hδ feeNN tol).choose_spec
  have small:=low.trans spec.2.1
  have paid:=spec.2.2 h₀ site.positive low (site.scale:ℝ) site.scale.property.le siteSmall
  have base:=paid e e (Or.inl rfl) (Or.inl rfl)
  have nonneg:0≤halo:=by dsimp only [halo,span]; positivity
  refine ⟨nonneg,(by rw [widthEq]; exact base.1),?_⟩
  intro packets other later index atoms prim U lay room ticket
  have buy (t:Fin 2):=Eᵣ.charged_registered_lattice_letters Rᵣ order p N sheets slots C par (band t)
    small (step t) (spacing t) w (within t) bumps siteSmall sheetBound cut rate value positive early
    (admitted t) (atoms t) (fun _ _=>le_rfl) (other t) (later t)
  let src:=fun t:Fin 2=> (buy t).choose
  let cover:=fun t:Fin 2=> (buy t).choose_spec.choose
  have result (t:Fin 2):=(buy t).choose_spec.choose_spec
  refine ⟨src,cover,fun t=>⟨(result t).1,(result t).2.1,(result t).2.2.1⟩,?_⟩
  intro origins o idx active observation occupied m hm
  let z:=nativeGridCenter (origins o) b idx
  let diameter:=(2*(n+1:ℝ))*(b:ℝ)
  let leg:=A*diameter
  let reach:=fun t:Fin 2=>Real.sqrt (n:ℝ)*((d t:ℝ)*(2/h₀^par.β))
  have mesh:leg≤4*(w:ℝ):=by rw [widthEq]; exact base.2.2.2.1
  have hits (a:Key) (ha:a∈occupied) :
      ChargedLatticeLetterAt site (owner a.2.1.val) (Rᵣ a.2.1.val).center (center a)
        (w:ℝ) leg (reach a.1) ((site.chart o).symm z) := by
    obtain ⟨t,i,k,j⟩:=a
    let a:Key:=⟨t,i,k,j⟩
    have hit:∃q∈nativeGridPaletteWindow site origins b o idx,
        (site.chart o).symm q∈(site.chart ((cover t).source (ticket a))).symm '' (cover t).body (ticket a):=
      (Finset.mem_filter.mp ha).2
    have found:=(result t).2.2.2.2 wide δ A hA compare carried origins b o idx base.2.2.1 mesh
      active observation (ticket a) hit z (Metric.mem_closedBall_self (materialGridRadius_pos n b).le)
    simpa only [ticket,a,lay,index,Equiv.symm_apply_apply,center,reach,leg,diameter] using found.2
  obtain ⟨inside,mass⟩:=integerPrimaryWords_support_mass hm
  have close (a:Key) (ha:a∈m.support) (l:Key) (hl:l∈m.support):l∈zone a:=by
    have gates:=paid (x a.1) (x l.1) (band a.1) (band l.1)
    have fit:A*(leg+reach a.1)+leg≤4*(w:ℝ):=by rw [widthEq]; exact gates.2.2.2.2.2.1
    obtain ⟨source,_,_,window,_,motion⟩:=Eᵣ.charged_lattice_reference_window Rᵣ
      (hits a (inside ha)) (hits l (inside hl)) (zero_le_one.trans hA) compare gates.2.2.2.2.1 fit (wide l.2.1)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,source,window,?_⟩
    rw [dist_comm]
    exact motion.trans gates.2.1
  exact ⟨close,fun mixed=>registeredClusterTests_complete zone m mixed mass close⟩

#print axioms ReachedGaussianPartition.charged_visible_radial_cell_words



#print axioms native_registered_mixed_sheet_price
#print axioms mixed_radial_sublevel_power
#print axioms radialMomentSheet_pair_law

#print axioms calibrated_joint_radial_stage_entry
#print axioms actual_raw_strata_sections
#print axioms registered_radial_determinant_price

#print axioms exists_quartic_cluster_sampling_entry
#print axioms quartic_stratum_joint_avoidance
#print axioms ReachedGaussianPartition.enlarged_cluster_grid_count
#print axioms ReachedGaussianPartition.joint_fixed_moment_grids

end FixedSiteMomentPacket

end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
