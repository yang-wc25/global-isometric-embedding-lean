import CriticalEmbedding.Coefficients.Shape.RadialMoments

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

/-- The determinant cap of the physical row comes from the initial
calibrated inventory. The later counts, first mean coefficients, Gaussian
prices and three inverse estimates all use the same feedback parameters
and the same determinant prices. -/
theorem charged_row_entry_before_grid_prices {Test BIdx F₁:Type*}
    [Fintype Test] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {codim₁:ℕ} (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₁)
    (base:BufferedScalarAtlas L n M) (geom:MixedPriceGeometry base)
    (stage grade:ℕ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (dimension:Test→ℕ) (exponent:Test→{s:ℝ//0<s}) :
    let orig:=calibratedSpatialMomentGaussianSeedCosts costs base geom stage grade 1 1 dimension exponent 1 1 1 1
    let early:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual basis base geom stage grade rates orig
    let entry:=originalChargedGridRowCap early (commonMaterialDeterminantPrice costs.determinant)
    0<entry ∧ entry≤1 ∧ ∀ (later:Fin 3→MixedInverseRates) (order mult slots:ℕ)
      (source position speed mass intensity shape frequency:ℝ≥0),
      let charged:=originalFirstMeanSeedCosts costs order source position speed
      let raw:=calibratedSpatialMomentGaussianSeedCosts charged base geom stage grade mult slots dimension exponent
        mass intensity shape frequency
      let par:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual basis base geom stage grade later raw
      par=early ∧ raw.determinant=costs.determinant ∧ ∀h,0<h→h≤entry →
        let e:=blockExponent stage
        let w:=33*h^(e/2-e/640)/128
        ∀(i:Fin 3) (Δ x:ℝ),h^par.detLoss≤(raw.det i:ℝ)*Δ →
          (x=e ∨ x=e+2*par.β) → 0<w ∧ w≤1 ∧ Real.sqrt (h^x)≤w ∧ Real.sqrt (h^x)/w≤Δ/2 := by
  intro orig early entry
  obtain ⟨hp,h1,applyAt⟩:=originalChargedGridRowCap_spec early (commonMaterialDeterminantPrice costs.determinant)
  refine ⟨hp,h1,?_⟩
  intro later order mult slots source position speed mass intensity shape frequency charged raw par
  have eqP:par=early:=by
    unfold par early pricedGridParameters
    apply original_native_grid_parameters_of_losses (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=codim₁) (Manifold₁:=M)
      tensor dual basis stage grade
    · intro i; rfl
    · rfl
    · rfl
    · intro i; rfl
  have det:raw.determinant=costs.determinant:=rfl
  refine ⟨eqP,det,?_⟩
  intro h hh small e w i Δ x reserve band
  have hpΔ:0<Δ:=pos_of_mul_pos_right ((Real.rpow_pos_of_pos hh _).trans_le reserve) (raw.det i).2.le
  have common:h^par.detLoss≤(commonMaterialDeterminantPrice costs.determinant:ℝ)*Δ:=by
    rw [←det]
    exact reserve.trans (mul_le_mul_of_nonneg_right (le_commonMaterialDeterminantPrice raw.determinant i) hpΔ.le)
  rw [eqP] at common band
  exact applyAt h hh small Δ x common band

#print axioms charged_row_entry_before_grid_prices

/-- The three values encode one negative occurrence, a zero padding
slot, and one positive occurrence of an actual registered letter. -/
def quarticOccurrenceSign (s:Fin 3):ℤ:=(s.val:ℤ)-1

def quarticOccurrenceWord {Key:Type*} [DecidableEq Key] (s:Fin 4→Fin 3) (letter:Fin 4→Key):Key→₀ℤ:=
  ∑i:Fin 4,Finsupp.single (letter i) (quarticOccurrenceSign (s i))

theorem quarticOccurrenceWord_support {Key:Type*} [DecidableEq Key] (s:Fin 4→Fin 3) (letter:Fin 4→Key) :
    (quarticOccurrenceWord s letter).support⊆Finset.univ.image letter := by
  classical
  intro a active
  by_contra absent
  have different(i:Fin 4):letter i≠a:=fun eqn=>absent (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eqn⟩)
  apply (Finsupp.mem_support_iff.mp active)
  simp [quarticOccurrenceWord,Finsupp.finsetSum_apply,Finsupp.single_apply,different]

/-- Every nonzero integer word of total multiplicity at most
four has an encoding using its original registered labels. Repetitions
are genuine occurrences. Zero padding uses a label already present. -/
theorem quarticOccurrenceWord_of_mass {Key:Type*} [DecidableEq Key] (m:Key→₀ℤ) (nz:m≠0)
    (mass:(∑a∈m.support,|(m a:ℝ)|)≤4) :
    ∃s:Fin 4→Fin 3,∃letter:Fin 4→Key,quarticOccurrenceWord s letter=m ∧
      ∀i,letter i∈m.support := by
  classical
  obtain ⟨base,inside⟩:=Finsupp.support_nonempty_iff.mpr nz
  let Occ:=Σa:↥m.support,Fin (m a.val).natAbs
  let card:=Fintype.card Occ
  let number:=Fintype.equivFin Occ
  have length:card≤4:=by
    have val:(card:ℝ)=∑a∈m.support,|(m a:ℝ)|:=by
      simp only [card,Occ,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
      rw [Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      intro i _
      exact_mod_cast Int.natCast_natAbs (m i)
    exact_mod_cast (val.trans_le mass)
  let embed:Fin card ↪ Fin 4:=⟨Fin.castLE length,fun a b h=>Fin.ext (congrArg Fin.val h)⟩
  let key (i:Fin 4):Key:=if h:i.val<card then (number.symm ⟨i.val,h⟩).1.val else base
  let signOf(a:Key):Fin 3:=if 0≤m a then 2 else 0
  let s (i:Fin 4):Fin 3:=if i.val<card then signOf (key i) else 1
  let term (x:Occ):Key→₀ℤ:=Finsupp.single x.1.val (quarticOccurrenceSign (signOf x.1.val))
  have encoded:quarticOccurrenceWord s key=∑b:Occ,term b:=by
    have on (b:Fin card):Finsupp.single (key (embed b)) (quarticOccurrenceSign (s (embed b)))=
        term (number.symm b):=by simp [s,key,embed,term,b.isLt]
    have off (b:Fin 4) (_:b∈Finset.univ) (absent:b∉Finset.univ.map embed):
        Finsupp.single (key b) (quarticOccurrenceSign (s b))=0:=by
      have h:¬b.val<card:=fun hb=>absent
        (Finset.mem_map.mpr ⟨⟨b.val,hb⟩,Finset.mem_univ _,Fin.ext rfl⟩)
      simp [s,h,quarticOccurrenceSign]
    unfold quarticOccurrenceWord
    rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.map embed)) off,Finset.sum_map]
    simp only [on]
    exact number.symm.sum_comp term
  refine ⟨s,key,encoded.trans ?_,?_⟩
  · ext a
    rw [Finsupp.finsetSum_apply]
    simp only [Fintype.sum_sigma,term,Finsupp.single_apply]
    by_cases ha:a∈m.support
    · let x:↥m.support:=⟨a,ha⟩
      rw [Finset.sum_eq_single x]
      · dsimp [x]
        simp only [if_pos rfl,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        by_cases positive:0≤m a
        · simp [signOf,positive,quarticOccurrenceSign,Int.natCast_natAbs,abs_of_nonneg positive]
        · simp [signOf,positive,quarticOccurrenceSign,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge positive)]
      · intro b _ hn
        have ne:b.val≠a:=fun eqn=>hn (Subtype.ext eqn)
        simp [ne]
      · simp
    · have every(b:↥m.support):b.val≠a:=fun eqn=>ha (eqn ▸ b.property)
      simp [every,Finsupp.notMem_support_iff.mp ha]
  · intro i
    dsimp only [key]
    split_ifs <;> first | exact (number.symm _).1.property | exact inside

/-- A selected physical word is either a nonzero harmonic at its own
anchor, with the ordinary ratio bought at that same draw, or it is tested
by the determinant at two distinct surviving labels. Keep the actual
nonzero folded forcing in both cases. -/
theorem selected_return_spectral_cases {Key:Type*} [DecidableEq Key]
    (palette:Finset Key) {order:ℕ} (low:order≤4) (body:Set Model)
    (source:Model→Model→Model→((Key→₀ℤ)→₀ℝ)×((Key→₀ℤ)→₀ℝ))
    (m:Key→₀ℤ) (selected:m∈Convergence.selectedReturnWordSet palette order body source)
    (Θ:Key→Type*) (draw:(a:Key)→Θ a) (ratio:(a:Key)→Θ a→ℝ) (ordinary mixed:ℝ) (test:QuarticStratumTest Key→ℝ)
    (ordinaryPaid:∀a∈m.support,draw a∉Endpoint.spectralFailure (ratio a) ordinary)
    (mixedPaid:2≤m.support.card→∃s:Fin 4→Fin 3,∃l:Fin 4→Key,
      quarticOccurrenceWord s l=m ∧ mixed < |test (some s,l)|) :
    (∃z∈body,∃u v,Convergence.foldedIntegerSource (source u v z) m≠0) ∧
      ((∃a∈palette,∃k:ℤ,k≠0 ∧ |(k:ℝ)|≤4 ∧ m=Finsupp.single a k ∧
        Endpoint.SpectralSeparated (ratio a (draw a)) ordinary) ∨
       (2≤m.support.card ∧ ∃s:Fin 4→Fin 3,∃l:Fin 4→Key,
         quarticOccurrenceWord s l=m ∧ mixed < |test (some s,l)|)) := by
  classical
  obtain ⟨nonzero,used,mass,active⟩:=Convergence.selectedReturnWordSet_spec selected
  refine ⟨active,?_⟩
  by_cases multi:2≤m.support.card
  · exact Or.inr ⟨multi,mixedPaid multi⟩
  have count:0<m.support.card:=Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr nonzero)
  obtain ⟨a,only⟩:=Finset.card_eq_one.mp (show m.support.card=1 by omega)
  have member:a∈m.support:=only ▸ Finset.mem_singleton_self a
  have bound:|(m a:ℝ)|≤(order:ℝ):=by simpa only [only,Finset.sum_singleton] using mass
  refine Or.inl ⟨a,used member,m a,Finsupp.mem_support_iff.mp member,
    bound.trans (by exact_mod_cast low),?_,Endpoint.spectralSeparated_of_not_failure (ordinaryPaid a member)⟩
  ext b
  by_cases same:a=b
  · subst b
    simp
  · rw [Finsupp.single_eq_of_ne same]
    apply Finsupp.notMem_support_iff.mp
    simpa only [only,Finset.mem_singleton] using Ne.symm same


/-- Each surviving integer coefficient is attached to the fastest
wavelength among the actual surviving labels. Its modulus is bounded
below by the ratio of the two band wavelengths. -/
theorem quartic_fastest_coefficients {Key:Type*} [DecidableEq Key] (m:Key→₀ℤ) (fine:Key→Bool)
    {h e β₀:ℝ} (hp:0<h) (small:h≤1) (nonneg:0≤β₀)
    (mass:(∑a∈m.support,|(m a:ℝ)|)≤4) :
    let fast:=decide (∃a∈m.support,fine a=true)
    let width:=fun t:Bool=>if t then h^(e+2*β₀) else h^e
    let coeff:=fun a=>(m a:ℝ)*(width fast/width (fine a))
    ∀a∈m.support,h^(2*β₀)≤|coeff a| ∧ |coeff a|≤4 := by
  classical
  intro fast width coeff a active
  have lower:1≤|(m a:ℝ)|:=by
    have nz:=Finsupp.mem_support_iff.mp active
    rcases lt_or_gt_of_ne nz with neg|pos
    · rw [abs_of_neg (by exact_mod_cast neg)]
      exact_mod_cast (show 1≤ -(m a) by omega)
    · rw [abs_of_pos (by exact_mod_cast pos)]
      exact_mod_cast (show 1≤m a by omega)
  have upper:|(m a:ℝ)|≤4:=(Finset.single_le_sum (f:=fun i:Key=>|(m i:ℝ)|)
    (fun i _=>abs_nonneg _) active).trans mass
  have ratio:h^(e+2*β₀)/h^e=h^(2*β₀):=by
    rw [Real.rpow_add hp];field_simp [(Real.rpow_pos_of_pos hp e).ne']
  have smallRatio:=Real.rpow_le_one hp.le small (mul_nonneg (by norm_num:0≤(2:ℝ)) nonneg)
  have ratioNN:=Real.rpow_nonneg hp.le (2*β₀)
  by_cases seen:fine a=true
  · have has:fast=true:=decide_eq_true ⟨a,active,seen⟩
    simpa [coeff,width,has,seen,(Real.rpow_pos_of_pos hp (e+2*β₀)).ne'] using And.intro (smallRatio.trans lower) upper
  · have coarse:fine a=false:=Bool.eq_false_iff.mpr seen
    cases r:fast with
    | false =>
      simpa [coeff,width,r,coarse,(Real.rpow_pos_of_pos hp e).ne'] using And.intro (smallRatio.trans lower) upper
    | true =>
      simp only [coeff,width,r,coarse,if_true,if_false,ratio,abs_mul,abs_of_nonneg ratioNN]
      exact ⟨le_mul_of_one_le_left ratioNN lower,(mul_le_of_le_one_right (abs_nonneg _) smallRatio).trans upper⟩



/-- The nominal mixed covector is the signed sum in the same physical
wavelengths as the registered word. At diagonal draws all occurrences of
one raw label use its one selected coordinate. -/
theorem quarticOccurrenceWord_read {Key V:Type*} [DecidableEq Key] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s:Fin 4→Fin 3) (letter:Fin 4→Key) (field:Key→V) :
    let m:=quarticOccurrenceWord s letter
    ∑a∈m.support,(m a:ℝ) • field a=∑i:Fin 4,((quarticOccurrenceSign (s i):ℤ):ℝ) • field (letter i) := by
  classical
  intro m
  have move:=congrArg (Finsupp.linearCombination ℤ field)
    (show m=∑i:Fin 4,Finsupp.single (letter i) (quarticOccurrenceSign (s i)) from rfl)
  rw [map_sum] at move
  simp only [Finsupp.linearCombination_single] at move
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Int.cast_smul_eq_zsmul] using move

/-- The one-label event is failure of the measured ordinary ratio.
For a mixed word only distinct surviving labels count as carriers. Its
determinant uses the actual material pencil at the designated reference.
The event still has the original four slots, including cancellations. -/
def registeredQuarticFailure {Key V S I:Type*} [DecidableEq Key] [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (Θ:Key→Type*) (tensor:S≃ₗ[ℝ]SymmetricSquare V)
    (basis:QuarticStratumTest Key→I→StrongDual ℝ V) (rows:QuarticStratumTest Key→I→S)
    (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Key,∀a,Θ a→StrongDual ℝ V)
    (wave:Key→ℝ) (fast:QuarticStratumTest Key→ℝ) (ordinary mixed:ℝ) (e:QuarticStratumTest Key)
    (ordinarySet:∀a,Set (Θ a):=fun a=>spectralFailure (ratio a) ordinary) :
    Set ((i:Fin 4)→Θ (e.2 i)) :=
  match e.1 with
  | none => {t|t 0∈ordinarySet (e.2 0)}
  | some s => {t| 2≤(quarticOccurrenceWord s e.2).support.card ∧
      |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
        (∑i:Fin 4,((quarticOccurrenceSign (s i):ℝ)*(fast e/wave (e.2 i))) •
          freq e (e.2 i) (t i))).det|≤mixed}

theorem registeredQuarticFailure_word {Key V S I:Type*} [DecidableEq Key] [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (Θ:Key→Type*) (tensor:S≃ₗ[ℝ]SymmetricSquare V)
    (basis:QuarticStratumTest Key→I→StrongDual ℝ V) (rows:QuarticStratumTest Key→I→S)
    (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Key,∀a,Θ a→StrongDual ℝ V)
    (wave:Key→ℝ) (fast:QuarticStratumTest Key→ℝ) (ordinary mixed:ℝ)
    (s:Fin 4→Fin 3) (letter:Fin 4→Key) (raw:∀a,Θ a) :
    let e:QuarticStratumTest Key:=(some s,letter)
    let m:=quarticOccurrenceWord s letter
    (fun i=>raw (letter i))∈registeredQuarticFailure Θ tensor basis rows ratio freq wave fast ordinary mixed e ↔
      2≤m.support.card ∧ |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
        (∑l∈m.support,((m l:ℝ)*(fast e/wave l)) • freq e l (raw l))).det|≤mixed := by
  intro e m
  have identity:=quarticOccurrenceWord_read s letter (fun l=>(fast e/wave l) • freq e l (raw l))
  dsimp only at identity
  simp only [smul_smul] at identity
  change _ ∧ _ ↔ _ ∧ _
  rw [←identity]

/-- A deterministic set of local words for both physical grids. Ordinary
events have one named label, independently of the padding convention.
Every signed mixed occurrence has all four original leaves in the cluster. -/
noncomputable def registeredClusterTests {Key:Type*} [Fintype Key] [DecidableEq Key] (zone:Key→Finset Key) :
    Finset (QuarticStratumTest Key) := by
  classical
  exact Finset.univ.filter fun e =>
    (∀i j,e.2 j∈zone (e.2 i)) ∧
    match e.1 with
    | none => ∀i,e.2 i=e.2 0
    | some s => 2≤(quarticOccurrenceWord s e.2).support.card

theorem registeredClusterTests_complete {Key:Type*} [Fintype Key] [DecidableEq Key] (zone:Key→Finset Key)
    (m:Key→₀ℤ) (mixed:2≤m.support.card) (mass:(∑a∈m.support,|(m a:ℝ)|)≤4)
    (nearby:∀a∈m.support,∀b∈m.support,b∈zone a):
    ∃s:Fin 4→Fin 3,∃letter:Fin 4→Key,(some s,letter)∈registeredClusterTests zone ∧
      quarticOccurrenceWord s letter=m ∧ ∀i,letter i∈m.support := by
  classical
  have nz:m≠0:=by rintro rfl;simpa using mixed
  obtain ⟨s,letter,same,keep⟩:=quarticOccurrenceWord_of_mass m nz mass
  refine ⟨s,letter,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i j=>nearby _ (keep i) _ (keep j),?_⟩,
    same,keep⟩
  simpa only [same] using mixed



private def twoRawLabels {Key:Type*} [DecidableEq Key] (a b:Key) (ne:a≠b):
    Fin 2≃↥({a,b}:Finset Key) :=
  Equiv.ofBijective (Fin.cases (⟨a,by simp⟩:↥({a,b}:Finset Key))
    (fun _=>⟨b,by simp⟩)) (by
    constructor
    · intro i j eqn
      fin_cases i <;> fin_cases j <;> first | rfl | exact (ne (congrArg Subtype.val eqn)).elim |
        exact (ne (congrArg Subtype.val eqn).symm).elim
    · rintro ⟨x,hx⟩
      rcases Finset.mem_insert.mp hx with h|h
      · exact ⟨0,Subtype.ext h.symm⟩
      · exact ⟨1,Subtype.ext (Finset.mem_singleton.mp h).symm⟩)

private theorem two_raw_labels_law {Key:Type*} [DecidableEq Key] (X:Key→Type*) [∀a,MeasurableSpace (X a)]
    (μ:∀a,Measure (X a)) [∀a,IsFiniteMeasure (μ a)] (a b:Key) (ne:a≠b) :
    let S:Finset Key:={a,b}
    MeasurePreserving (fun f:(x:↥S)→X x.val=>
      (f ⟨a,by simp [S]⟩, f ⟨b,by simp [S]⟩))
      (Measure.pi (fun x:↥S=>μ x.val)) ((μ a).prod (μ b)) := by
  intro S
  let name:Fin 2≃↥S:=twoRawLabels a b ne
  let Y:=fun j:↥S=>X j.val
  let reindex:=MeasurableEquiv.piCongrLeft Y name
  have h₁:=measurePreserving_piCongrLeft (fun i:↥S=>μ i.val) name
  have h₂:=measurePreserving_piFinTwo (fun i:Fin 2=>μ (name i).val)
  have read (f:(x:↥S)→X x.val) (k:Fin 2):reindex.symm f k=f (name k):=by
    have value:=MeasurableEquiv.piCongrLeft_apply_apply name (reindex.symm f) k
    change reindex (reindex.symm f) (name k)=_ at value
    rw [reindex.apply_symm_apply] at value
    exact value.symm
  have exactRead:(fun f:(x:↥S)→X x.val=>(f ⟨a,by simp [S]⟩,f ⟨b,by simp [S]⟩))=
      (MeasurableEquiv.piFinTwo (fun j:Fin 2=>Y (name j))) ∘ reindex.symm := by
    funext f
    exact Prod.ext (read f 0).symm (read f 1).symm
  rw [exactRead]
  exact h₂.comp (h₁.symm reindex)

private theorem registered_pair_raw_section {Key V I S₀:Type*} [Fintype Key] [DecidableEq Key]
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (Θ:Key→Type*) [∀a,MeasurableSpace (Θ a)] (μ:∀a,Measure (Θ a)) [∀a,IsFiniteMeasure (μ a)]
    (U:∀a,Set (Θ a)) (openU:∀a,MeasurableSet (U a)) (reserve:ℝ≥0) (rp:0<reserve)
    (floor:∀a,(reserve:ℝ≥0∞)≤μ a (U a))
    (tensor:S₀≃ₗ[ℝ]SymmetricSquare V) (basis:I→StrongDual ℝ V) (rows:I→S₀)
    (m:Key→₀ℤ) (c:Key→ℝ) (freq:∀a,Θ a→StrongDual ℝ V) (meas:∀a,Measurable (freq a))
    (a b:Key) (ha:a∈m.support) (hb:b∈m.support) (ne:a≠b) (tol:ℝ) (cost:ℝ≥0)
    (pair:∀shift:StrongDual ℝ V,((μ a).prod (μ b)).real {p:Θ a×Θ b |
      |(nativeRegisteredPencilMatrix tensor basis rows (shift+c a • freq a p.1+c b • freq b p.2)).det|≤tol}
        ≤cost) :
    let law:=fun i=>samplingProbability ((μ i).comap ((↑):U i→Θ i))
    (Measure.pi law).real {v|(abs (nativeRegisteredPencilMatrix tensor basis rows
      (∑i∈m.support,c i • freq i (v i).val)).det)≤tol}≤(cost:ℝ)/(reserve:ℝ)^2 := by
  classical
  intro law
  let p:=fun ξ=>(nativeRegisteredPencilMatrix tensor basis rows ξ).det
  have smooth:ContDiff ℝ ∞ p:=by
    dsimp [p,nativeRegisteredPencilMatrix,Matrix.det_apply']
    simp only [coordinatePencilOperator_apply,mixedStressCovector,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    fun_prop
  let bad:Set ((i:Key)→Θ i):={v | |p (∑i∈m.support,c i • freq i (v i))|≤tol}
  have measurableBad:MeasurableSet bad:=by
    apply measurableSet_le _ measurable_const
    apply Measurable.abs
    exact smooth.continuous.measurable.comp (Finset.measurable_sum _ (fun i _=>
      (meas i).comp (measurable_pi_apply i) |>.const_smul (c i)))
  let S:Finset Key:={a,b}
  let e:=MeasurableEquiv.piEquivPiSubtypeProd Θ (·∈S)
  have res:=actual_raw_strata_sections Θ μ U openU reserve rp floor S bad measurableBad cost
  have card:S.card=2:=by simp [S,ne]
  rw [card] at res
  apply res
  intro y
  let tail:= (m.support.erase a).erase b
  have irrelevant(i:Key)(hi:i∈tail):i∉S:=by
    have del:=Finset.mem_erase.mp hi
    have old:=Finset.mem_erase.mp del.2
    simp [S,del.1,old.1]
  let shift:=∑i∈tail.attach,c i.val • freq i.val (y ⟨i.val,irrelevant _ i.property⟩).val
  let read:=fun x:(i:↥S)→Θ i.val=>(x ⟨a,by simp [S]⟩,x ⟨b,by simp [S]⟩)
  let tested:Set (Θ a×Θ b):={z | |p (shift+c a • freq a z.1+c b • freq b z.2)|≤tol}
  have tm:MeasurableSet tested:=by
    apply measurableSet_le _ measurable_const
    exact (smooth.continuous.measurable.comp
      ((measurable_const.add (((meas a).comp measurable_fst).const_smul (c a))).add
         (((meas b).comp measurable_snd).const_smul (c b)))).abs
  have coordinates (x:(i:↥S)→Θ i.val):
      (∑i∈m.support,c i • freq i ((e.symm (x,fun i=>(y i).val)) i))=
        shift+c a • freq a (read x).1+c b • freq b (read x).2:=by
    let f:=fun i=>c i • freq i ((e.symm (x,fun i=>(y i).val)) i)
    have ha':a∈S:=by simp [S]
    have hb':b∈S:=by simp [S]
    have haRead:f a=c a • freq a (read x).1:=by
      simp [f,e,read,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,ha']
    have hbRead:f b=c b • freq b (read x).2:=by
      simp [f,e,read,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,hb']
    have ht:(∑i∈tail,f i)=shift:=by
      rw [←Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro i _
      simp [f,e,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,irrelevant i.val i.property]
    have hba:b∈m.support.erase a:=Finset.mem_erase.mpr ⟨ne.symm,hb⟩
    have s₀:=Finset.sum_erase_add _ f ha
    have s₁:=Finset.sum_erase_add _ f hba
    change (∑i∈m.support,f i)=_
    rw [←s₀,←s₁]
    change (∑i∈tail,f i)+f b+f a=_
    rw [ht,haRead,hbRead];abel
  have same:{x:(i:↥S)→Θ i.val | e.symm (x,fun i=>(y i).val)∈bad}=read ⁻¹' tested:=by
    ext x
    change |p _|≤tol ↔ |p _|≤tol
    rw [coordinates x]
  have pres:=two_raw_labels_law Θ μ a b ne
  rw [same,MeasureTheory.measureReal_def,←Measure.map_apply pres.measurable tm,pres.map_eq]
  exact pair shift



private theorem registered_single_raw_section {Key:Type*} [Fintype Key] [DecidableEq Key]
    (Θ:Key→Type*) [∀a,MeasurableSpace (Θ a)] (μ:∀a,Measure (Θ a)) [∀a,IsFiniteMeasure (μ a)]
    (U:∀a,Set (Θ a)) (opened:∀a,MeasurableSet (U a)) (reserve:ℝ≥0) (rp:0<reserve)
    (floor:∀a,(reserve:ℝ≥0∞)≤μ a (U a)) (a:Key) (B:Set (Θ a)) (meas:MeasurableSet B)
    (cost:ℝ≥0) (unrestricted:(μ a).real B≤cost):
    let law:=fun i=>samplingProbability ((μ i).comap ((↑):U i→Θ i))
    (Measure.pi law).real {x|(x a).val∈B}≤(cost:ℝ)/reserve := by
  classical
  intro law
  let S:Finset Key:={a}
  letI singleton:Unique ↥S:=⟨⟨⟨a,Finset.mem_singleton_self a⟩⟩,fun i=>Subtype.ext
    (Finset.mem_singleton.mp i.property)⟩
  let allBad:=Function.eval a ⁻¹' B
  have hm:MeasurableSet allBad:=(measurable_pi_apply a) meas
  have bound:=actual_raw_strata_sections Θ μ U opened reserve rp floor S allBad hm cost
  have card:S.card=1:=Finset.card_singleton _
  rw [card,pow_one] at bound
  apply bound
  intro y
  let read:=MeasurableEquiv.piUnique (fun i:↥S=>Θ i.val)
  have pres:=measurePreserving_piUnique (fun i:↥S=>μ i.val)
  have same:{x:(i:↥S)→Θ i.val | (MeasurableEquiv.piEquivPiSubtypeProd Θ (·∈S)).symm
      (x,fun j=>(y j).val)∈allBad}=read ⁻¹' B:=by
    ext x
    simp [allBad,Function.eval,MeasurableEquiv.piEquivPiSubtypeProd,
      Equiv.piEquivPiSubtypeProd,read,MeasurableEquiv.piUnique,Equiv.piUnique,S,singleton]
  rw [same,measureReal_def,←Measure.map_apply pres.measurable meas,pres.map_eq]
  exact unrestricted

/-- The marginals needed by the local lemma come from the ordinary raw
sheet and two different surviving labels. All the other coordinates keep
their normalized moment-stratum laws. -/
theorem registered_quartic_test_prices {Key V I S₀:Type*} [Fintype Key] [DecidableEq Key]
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (Θ:Key→Type*) [∀a,MeasurableSpace (Θ a)] (μ:∀a,Measure (Θ a)) [∀a,IsFiniteMeasure (μ a)]
    (U:∀a,Set (Θ a)) (opened:∀a,MeasurableSet (U a)) (reserve:ℝ≥0) (rp:0<reserve)
    (floor:∀a,(reserve:ℝ≥0∞)≤μ a (U a))
    (tensor:S₀≃ₗ[ℝ]SymmetricSquare V) (basis:QuarticStratumTest Key→I→StrongDual ℝ V)
    (rows:QuarticStratumTest Key→I→S₀) (ratio:∀a,Θ a→ℝ)
    (freq:∀e:QuarticStratumTest Key,∀a,Θ a→StrongDual ℝ V)
    (wave:Key→ℝ) (fast:QuarticStratumTest Key→ℝ) (ord tol:ℝ) (zone:Key→Finset Key)
    (mf:∀e a,Measurable (freq e a))
    (single pair:ℝ≥0) (ordinary:∀a,(μ a).real (spectralFailure (ratio a) ord)≤single)
    (mixed:∀(s:Fin 4→Fin 3)(letters:Fin 4→Key), (some s,letters)∈registeredClusterTests zone →
      let e:QuarticStratumTest Key:=(some s,letters)
      let m:=quarticOccurrenceWord s letters
      let c:=fun i=>(m i:ℝ)*(fast e/wave i)
      ∃a∈m.support,∃b∈m.support,a≠b ∧ ∀shift:StrongDual ℝ V,
        ((μ a).prod (μ b)).real {x:Θ a×Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
          (shift+c a • freq e a x.1+c b • freq e b x.2)).det|≤tol}≤pair) :
    let law:=fun i=>samplingProbability ((μ i).comap ((↑):U i→Θ i))
    let bad:=fun e:QuarticStratumTest Key=> (fun x:(i:Fin 4)→↥(U (e.2 i))=>fun i=>(x i).val) ⁻¹'
      registeredQuarticFailure Θ tensor basis rows ratio freq wave fast ord tol e
        (fun a=>toMeasurable (μ a) (spectralFailure (ratio a) ord))
    (∀e,MeasurableSet (bad e)) ∧ ∀e∈registeredClusterTests zone,
      (Measure.pi law).real {outcome|(fun i=>outcome (e.2 i))∈bad e} ≤ (single:ℝ)/reserve+(pair:ℝ)/(reserve:ℝ)^2 := by
  classical
  intro law bad
  have smooth(e:QuarticStratumTest Key):ContDiff ℝ ∞ (fun ξ=>(nativeRegisteredPencilMatrix
      tensor (basis e) (rows e) ξ).det):=by
    dsimp [nativeRegisteredPencilMatrix,Matrix.det_apply']
    simp only [coordinatePencilOperator_apply,mixedStressCovector,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    fun_prop
  constructor
  · rintro ⟨tag,letters⟩
    cases tag with
    | none => exact (measurable_subtype_coe.comp (measurable_pi_apply 0)) (measurableSet_toMeasurable _ _)
    | some s =>
      let e:QuarticStratumTest Key:=(some s,letters)
      change MeasurableSet {v:(i:Fin 4)→↥(U (letters i)) | _ ∧ _}
      by_cases enough:2≤(quarticOccurrenceWord s letters).support.card
      · simp only [enough,true_and]
        apply measurableSet_le _ measurable_const
        exact ((smooth e).continuous.measurable.comp (Finset.measurable_sum _ (fun i _=>
          ((mf e (letters i)).comp (measurable_subtype_coe.comp (measurable_pi_apply i))).const_smul _))).abs
      · simp [enough]
  · rintro ⟨tag,letters⟩ inside
    cases tag with
    | none =>
      have price:(μ (letters 0)).real (toMeasurable (μ (letters 0)) (spectralFailure (ratio (letters 0)) ord))≤single:=by
        simpa only [measureReal_def,measure_toMeasurable] using ordinary (letters 0)
      exact (registered_single_raw_section Θ μ U opened reserve rp floor (letters 0) _
        (measurableSet_toMeasurable _ _) single price).trans (le_add_of_nonneg_right
          (div_nonneg pair.property (sq_nonneg _)))
    | some s =>
      let e:QuarticStratumTest Key:=(some s,letters)
      let m:=quarticOccurrenceWord s letters
      let c:=fun i=>(m i:ℝ)*(fast e/wave i)
      obtain ⟨a,ha,b,hb,ne,price⟩:=mixed s letters inside
      have charged:=registered_pair_raw_section Θ μ U opened reserve rp floor tensor (basis e) (rows e)
        m c (freq e) (mf e) a b ha hb ne tol pair price
      have subset:{x:(i:Key)→↥(U i) | (fun l=>x (letters l))∈bad e} ⊆
          {x | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (∑l∈m.support,c l • freq e l (x l).val)).det|≤tol}:=by
        intro x hit
        exact ((registeredQuarticFailure_word Θ tensor basis rows ratio freq wave fast ord tol s letters
          (fun i=>(x i).val)).mp hit).2
      have finite (i:Key):IsFiniteMeasure ((μ i).comap ((↑):U i→Θ i)):=by
        constructor
        rw [Measure.comap_subtype_coe_apply (opened i) _ univ]
        exact measure_lt_top _ _
      letI (i:Key):IsProbabilityMeasure (law i):=by
        letI:=finite i
        apply samplingProbability_univ
        rw [Measure.comap_subtype_coe_apply (opened i) _ univ]
        simpa using ((show (0:ℝ≥0∞)<reserve by exact_mod_cast rp).trans_le (floor i)).ne'
      exact (measureReal_mono subset).trans (charged.trans
        (le_add_of_nonneg_left (div_nonneg single.property reserve.property)))

/-- On the two registered spatial meshes a single choice of positive
moment rules meets every ordinary test and every local mixed signed
word. The inputs concerning probability are estimates on one original
sheet or on an original pair with a fixed interference covector. -/
private theorem ReachedGaussianPartition.registered_radial_moment_subzones [DecidableEq L] {I:Type*}
    [Fintype I] [DecidableEq I] (w:ℝ) (bumps:Eᵣ.PhysicalBumps Rᵣ w) (widths:∀x,Eᵣ.width x≤16*w)
    (step:Fin 2→{s:ℝ//0<s}) (degree slots sheets:ℕ) (reserve:ℝ≥0)
    (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1) (positive:0<reserve)
    (strata:∀i:↥Eᵣ.labels,RadialMomentStrata (arity i) degree slots reserve) :
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Key:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let Θ:=fun a:Key=>radialMomentBody (arity a.2.1)
    let μ:=fun a:Key=>radialMomentHaar (arity a.2.1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    let centers:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    ∀(origin:Key→L→Model) (halo:ℝ),0≤halo→halo≤w →
    let parent:=fun a:Key=>Finset.univ.filter (fun b:Key=>_root_.Dist.dist (centers b) (origin a (owner b.2.1.val))≤halo)
    ∀(zone:Key→Finset Key), (∀a,zone a⊆parent a) →
    let cap:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n⌉₊
    ∀(basis:QuarticStratumTest Key→I→StrongDual ℝ Model) (rows:QuarticStratumTest Key→I→S)
      (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Key,∀a,Θ a→StrongDual ℝ Model)
      (wave:Key→ℝ) (fast:QuarticStratumTest Key→ℝ) (ordinary mixed:ℝ) (one two:ℝ≥0),
      (∀e a,Measurable (freq e a)) →
      (∀a,(μ a).real (spectralFailure (ratio a) ordinary)≤one) →
      (∀(s:Fin 4→Fin 3)(l:Fin 4→Key),(some s,l)∈registeredClusterTests zone→
        let e:QuarticStratumTest Key:=(some s,l)
        let m:=quarticOccurrenceWord s l
        let c:=fun i=>(m i:ℝ)*(fast e/wave i)
        ∃a∈m.support,∃b∈m.support,a≠b ∧ ∀shift:StrongDual ℝ Model,
          ((μ a).prod (μ b)).real {x:Θ a×Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (shift+c a • freq e a x.1+c b • freq e b x.2)).det|≤mixed}≤two) →
      Real.exp 1*((one:ℝ)/reserve+(two:ℝ)/(reserve:ℝ)^2)*
        ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ)<1 →
      ∃packet:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots,
        let draw:=fun a:Key=>(packet a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
        (∀a,a∈zone a→draw a∉spectralFailure (ratio a) ordinary) ∧
        (∀(s:Fin 4→Fin 3)(l:Fin 4→Key),(some s,l)∈registeredClusterTests zone →
          let e:QuarticStratumTest Key:=(some s,l)
          let m:=quarticOccurrenceWord s l
          mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (∑a∈m.support,((m a:ℝ)*(fast e/wave a)) • freq e a (draw a))).det|) ∧
        ∀m:Key→₀ℤ,2≤m.support.card→(∑a∈m.support,|(m a:ℝ)|)≤4 →
          (∀a∈m.support,∀b∈m.support,b∈zone a) →
          ∃s:Fin 4→Fin 3,∃l:Fin 4→Key,quarticOccurrenceWord s l=m ∧
            let e:QuarticStratumTest Key:=(some s,l)
            mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
              (∑a∈m.support,((m a:ℝ)*(fast e/wave a)) • freq e a (draw a))).det| := by
  classical
  intro Sites Key Θ μ roomCap centers origin halo zero small parent zone sub cap basis rows ratio freq wave fast ordinary
    mixed one two freqMeas ordPaid mixedPaid numeric
  have program:=Eᵣ.joint_radial_moment_grids Rᵣ w bumps widths step degree slots sheets sheetBound
    arity selected (show 0<(reserve:ℝ) by exact_mod_cast positive) strata
  obtain ⟨U,openU,prob,localGrid⟩:=program.2
  let law:=fun a:Key=>radialMomentStratumLaw (arity a.2.1) (U a)
  letI (a:Key):IsProbabilityMeasure (law a):=prob a
  letI (a:Key):IsFiniteMeasure (μ a):=(compactMaterialHaar_spec _ _
    (isCompact_univ_pi (fun j=>nativeRadialBody_compact (nativeSamplingUnitBall_compact (arity a.2.1 j))))).1
  have floor (a:Key):(reserve:ℝ≥0∞)≤μ a (U a):=by
    simpa only [ENNReal.ofReal_coe_nnreal] using (openU a).2.2
  let tests:=registeredClusterTests zone
  let bad:=fun e:QuarticStratumTest Key=> (fun x:(j:Fin 4)→↥(U (e.2 j))=>fun j=>(x j).val) ⁻¹'
    registeredQuarticFailure Θ tensor basis rows ratio freq wave fast ordinary mixed e
      (fun a=>toMeasurable (μ a) (spectralFailure (ratio a) ordinary))
  have within:∀e∈tests,∀j k,e.2 k∈parent (e.2 j):=fun e he j k=>
    sub _ ((Finset.mem_filter.mp he).2.1 j k)
  have prices:=registered_quartic_test_prices Θ μ U (fun a=>(openU a).1.measurableSet) reserve positive
    floor tensor basis rows ratio freq wave fast ordinary mixed zone freqMeas one two ordPaid mixedPaid
  obtain ⟨packet,raw,nodes,avoid⟩:=(localGrid origin halo zero small).2 tests within bad
    (fun e _=>prices.1 e) _ prices.2 numeric
  refine ⟨packet,?_⟩
  intro draw
  have same (a:Key):draw a=(raw a).val:=nodes a
  have passed (s:Fin 4→Fin 3) (l:Fin 4→Key) (tested:(some s,l)∈tests) :
      let e:QuarticStratumTest Key:=(some s,l)
      let m:=quarticOccurrenceWord s l
      mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
        (∑a∈m.support,((m a:ℝ)*(fast e/wave a)) • freq e a (draw a))).det| := by
    intro e m
    apply lt_of_not_ge
    intro failure
    apply avoid e tested
    apply (registeredQuarticFailure_word Θ tensor basis rows ratio freq wave fast ordinary mixed s l
      (fun a=>(raw a).val)).mpr
    refine ⟨(Finset.mem_filter.mp tested).2.2,?_⟩
    simpa only [same] using failure
  refine ⟨?_,passed,?_⟩
  · intro a self failure
    let e:QuarticStratumTest Key:=(none,fun _=>a)
    have tested:e∈tests:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fun _ _=>self),fun _=>rfl⟩
    exact avoid e tested ((subset_toMeasurable _ _) (by simpa only [same] using failure))
  · intro m multiple mass nearby
    obtain ⟨s,l,contained,eqn,_⟩:=registeredClusterTests_complete zone m multiple mass nearby
    exact ⟨s,l,eqn,by simpa only [eqn] using passed s l contained⟩

theorem ReachedGaussianPartition.registered_radial_moment_grids [DecidableEq L] {I:Type*}
    [Fintype I] [DecidableEq I] (w:ℝ) (bumps:Eᵣ.PhysicalBumps Rᵣ w) (widths:∀x,Eᵣ.width x≤16*w)
    (step:Fin 2→{s:ℝ//0<s}) (degree slots sheets:ℕ) (reserve:ℝ≥0)
    (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1) (positive:0<reserve)
    (strata:∀i:↥Eᵣ.labels,RadialMomentStrata (arity i) degree slots reserve) :
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Key:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let Θ:=fun a:Key=>radialMomentBody (arity a.2.1)
    let μ:=fun a:Key=>radialMomentHaar (arity a.2.1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    ∀(origin:Key→L→Model) (halo:ℝ),0≤halo→halo≤w →
    let centers:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone:=fun a:Key=>Finset.univ.filter (fun b:Key=>_root_.Dist.dist (centers b) (origin a (owner b.2.1.val))≤halo)
    let cap:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n⌉₊
    ∀(basis:QuarticStratumTest Key→I→StrongDual ℝ Model) (rows:QuarticStratumTest Key→I→S)
      (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Key,∀a,Θ a→StrongDual ℝ Model)
      (wave:Key→ℝ) (fast:QuarticStratumTest Key→ℝ) (ordinary mixed:ℝ) (one two:ℝ≥0),
      (∀e a,Measurable (freq e a)) →
      (∀a,(μ a).real (spectralFailure (ratio a) ordinary)≤one) →
      (∀(s:Fin 4→Fin 3)(l:Fin 4→Key),(some s,l)∈registeredClusterTests zone→
        let e:QuarticStratumTest Key:=(some s,l)
        let m:=quarticOccurrenceWord s l
        let c:=fun i=>(m i:ℝ)*(fast e/wave i)
        ∃a∈m.support,∃b∈m.support,a≠b ∧ ∀shift:StrongDual ℝ Model,
          ((μ a).prod (μ b)).real {x:Θ a×Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (shift+c a • freq e a x.1+c b • freq e b x.2)).det|≤mixed}≤two) →
      Real.exp 1*((one:ℝ)/reserve+(two:ℝ)/(reserve:ℝ)^2)*
        ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ)<1 →
      ∃packet:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots,
        let draw:=fun a:Key=>(packet a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
        (∀a,a∈zone a→draw a∉spectralFailure (ratio a) ordinary) ∧
        (∀(s:Fin 4→Fin 3)(l:Fin 4→Key),(some s,l)∈registeredClusterTests zone →
          let e:QuarticStratumTest Key:=(some s,l)
          let m:=quarticOccurrenceWord s l
          mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (∑a∈m.support,((m a:ℝ)*(fast e/wave a)) • freq e a (draw a))).det|) ∧
        ∀m:Key→₀ℤ,2≤m.support.card→(∑a∈m.support,|(m a:ℝ)|)≤4 →
          (∀a∈m.support,∀b∈m.support,b∈zone a) →
          ∃s:Fin 4→Fin 3,∃l:Fin 4→Key,quarticOccurrenceWord s l=m ∧
            let e:QuarticStratumTest Key:=(some s,l)
            mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
              (∑a∈m.support,((m a:ℝ)*(fast e/wave a)) • freq e a (draw a))).det| := by
  classical
  intro Sites Key Θ μ roomCap origin halo zero small centers zone
  exact Eᵣ.registered_radial_moment_subzones Rᵣ w bumps widths step degree slots sheets reserve
    sheetBound arity selected positive strata origin halo zero small zone (fun _ _ hb=>hb)

/-- The first lattice point must be visible in the second owner's chart,
and the point read in that chart must belong to the second packet's original
window. Both conditions are determined before sampling the angles. -/
noncomputable def chargedVisibleClusterZone {Key:Type*} [Fintype Key]
    (charts:L→OpenPartialHomeomorph M Model) (chartIndex:Key→L) (center:Key→Model)
    (window:Key→Set Model) (halo:ℝ) (a:Key) : Finset Key :=
  Finset.univ.filter fun b=>
    let p:=(charts (chartIndex a)).symm (center a)
    p∈(charts (chartIndex b)).source ∧ (charts (chartIndex b)) p∈window b ∧
      _root_.Dist.dist (center b) ((charts (chartIndex b)) p)≤halo

/-- A single joint draw produces the two positive moment tables. The tests
use the visible subzones of the original geometric packing, so their joint
dependency count is bounded by exactly the same fourth power. -/
theorem ReachedGaussianPartition.registered_visible_radial_moment_grids [DecidableEq L] {I:Type*}
    [Fintype I] [DecidableEq I] (w:ℝ) (bumps:Eᵣ.PhysicalBumps Rᵣ w) (widths:∀x,Eᵣ.width x≤16*w)
    (step:Fin 2→{s:ℝ//0<s}) (degree slots sheets:ℕ) (reserve:ℝ≥0)
    (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1) (positive:0<reserve)
    (strata:∀i:↥Eᵣ.labels,RadialMomentStrata (arity i) degree slots reserve) :
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Key:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let Θ:=fun a:Key=>radialMomentBody (arity a.2.1)
    let μ:=fun a:Key=>radialMomentHaar (arity a.2.1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    let centers:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    ∀(halo:ℝ),0≤halo→halo≤w →
    let zone:=chargedVisibleClusterZone site.chart (fun a:Key=>owner a.2.1.val)
      centers (fun a:Key=>(Rᵣ a.2.1.val).packet.window) halo
    let cap:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n⌉₊
    ∀(basis:QuarticStratumTest Key→I→StrongDual ℝ Model) (rows:QuarticStratumTest Key→I→S)
      (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Key,∀a,Θ a→StrongDual ℝ Model)
      (wave:Key→ℝ) (fast:QuarticStratumTest Key→ℝ) (ordinary mixed:ℝ) (one two:ℝ≥0),
      (∀e a,Measurable (freq e a)) →
      (∀a,(μ a).real (spectralFailure (ratio a) ordinary)≤one) →
      (∀(s:Fin 4→Fin 3)(l:Fin 4→Key),(some s,l)∈registeredClusterTests zone→
        let e:QuarticStratumTest Key:=(some s,l)
        let m:=quarticOccurrenceWord s l
        let c:=fun i=>(m i:ℝ)*(fast e/wave i)
        ∃a∈m.support,∃b∈m.support,a≠b ∧ ∀shift:StrongDual ℝ Model,
          ((μ a).prod (μ b)).real {x:Θ a×Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (shift+c a • freq e a x.1+c b • freq e b x.2)).det|≤mixed}≤two) →
      Real.exp 1*((one:ℝ)/reserve+(two:ℝ)/(reserve:ℝ)^2)*
        ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ)<1 →
      ∃packet:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots,
        let draw:=fun a:Key=>(packet a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
        (∀a,a∈zone a→draw a∉spectralFailure (ratio a) ordinary) ∧
        (∀(s:Fin 4→Fin 3)(l:Fin 4→Key),(some s,l)∈registeredClusterTests zone →
          let e:QuarticStratumTest Key:=(some s,l)
          let m:=quarticOccurrenceWord s l
          mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (∑a∈m.support,((m a:ℝ)*(fast e/wave a)) • freq e a (draw a))).det|) ∧
        ∀m:Key→₀ℤ,2≤m.support.card→(∑a∈m.support,|(m a:ℝ)|)≤4 →
          (∀a∈m.support,∀b∈m.support,b∈zone a) →
          ∃s:Fin 4→Fin 3,∃l:Fin 4→Key,quarticOccurrenceWord s l=m ∧
            let e:QuarticStratumTest Key:=(some s,l)
            mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
              (∑a∈m.support,((m a:ℝ)*(fast e/wave a)) • freq e a (draw a))).det| := by
  classical
  intro Sites Key Θ μ roomCap centers halo nonnegative small zone
  let origin (a:Key) (l:L):=site.chart l ((site.chart (owner a.2.1.val)).symm (centers a))
  apply Eᵣ.registered_radial_moment_subzones Rᵣ w bumps widths step degree slots sheets reserve
    sheetBound arity selected positive strata origin halo nonnegative small zone
  intro a b hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb).2.2.2⟩

#print axioms ReachedGaussianPartition.registered_visible_radial_moment_grids

end FixedSiteMomentPacket
end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
