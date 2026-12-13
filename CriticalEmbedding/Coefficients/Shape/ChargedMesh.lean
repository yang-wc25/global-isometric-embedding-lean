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
section ChargedPhaseObservation
variable {U : MixedPhysicalWeight (ℕ⊕ℕ) n M} {layoutSite : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {cover : MixedPrimaryCover layoutSite U} {src : Fin U.weight.count → FixedGaussianMaterial site}
    {geometry : Fin U.weight.count → L × (CriticalEmbedding.E n) × StrongDual ℝ (CriticalEmbedding.E n)}

/-- On one selected band the normalized physical pencil has exactly one factor
of the receiver/source wavelength ratio in each row of the original determinant. -/
theorem ChargedPhaseLayout.band_word_determinant {F₁ BIdx : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [Fintype BIdx] [DecidableEq BIdx] {q₁ : ℕ} (layout : ChargedPhaseLayout cover src geometry)
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (kernel : Module.Basis BIdx ℝ F₁)
    (other : (ℕ⊕ℕ)→M→ℝ) (later : (ℕ⊕ℕ)→ℝ) (d : ℝ) (o : L) {z : Model}
    (hz:z∈(site.chart o).target) (m:(ℕ⊕ℕ)→₀ℤ) (degree:ℕ)
    (admissible:m∈integerPrimaryWords (integerObservedPrimaries site.chart cover.source cover.body
      (fun a=>Sum.inl a.val) o z) degree) :
    let ob:=site.chart o
    let wave:=chargedWaveRegister U.weight.count d later
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) wave
    let V:=∑l∈m.support,(m l:ℝ) • chargedObservedFrequency site.chart geometry other ob z l
    ∀(patch:MaterialWordPatch installed tensor o F₁ q₁) (O:Set Model) (w:ℝ),
      let word:=patch.cell m O
      word.xi w z=(w/d^2) • V ∧
        word.kernelDet tensor dual kernel w z=|w/d^2| ^ (Fintype.card BIdx)*
          |Matrix.det (fun i l=>coordinatePencilOperator tensor V (ContinuousLinearMap.id ℝ S)
             (dual l) (patch.kernel.inclusion z (kernel i)))| := by
  classical
  intro ob wave installed V patch O w word
  obtain ⟨active,_⟩:=charged_primary_word_support cover site.chart o z degree m admissible
  have frequency:=(layout.material_word (tensor:=tensor) other later d o m hz active patch O w).2.2
  have inRegister:=(integerPrimaryWords_support_mass admissible).1
  have scaled : word.xi w z=(w/d^2) • V := by
    rw [frequency]
    change _ = (w/d^2) • ∑l∈m.support,(m l:ℝ) • _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨a,_,equal⟩:=Finset.mem_image.mp (inRegister hl)
    have live : wave l=d^2 := by
      rw [←equal]
      simp only [wave,chargedWaveRegister,if_pos a.isLt]
    rw [live,smul_smul,mul_comm]
  refine ⟨scaled,?_⟩
  let A : Matrix BIdx BIdx ℝ := fun i l=>coordinatePencilOperator tensor V (ContinuousLinearMap.id ℝ S)
    (dual l) (patch.kernel.inclusion z (kernel i))
  have matrix : (fun i l=>coordinatePencilOperator tensor (word.xi w z) (ContinuousLinearMap.id ℝ S)
      (dual l) (word.kernel.inclusion z (kernel i)) : Matrix BIdx BIdx ℝ)=(w/d^2) • A := by
    rw [scaled]
    ext i l
    rfl
  change |Matrix.det _|=|w/d^2| ^ Fintype.card BIdx*|Matrix.det A|
  simp only [matrix,Matrix.det_smul,smul_eq_mul,abs_mul,abs_pow]

/-- The support of the physical amplitude stays in the inner part of the original
flight room.  The outer ball is available for extending one phase per lattice mark. -/
theorem ReachedGaussianPartition.charged_flight_phase_balls
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (i:↥E₀.labels)
    (flight:(R i.val).radius=32*(w:ℝ)) :
    let e:=site.chart (owner i.val)
    let x:=(R i.val).center
    Metric.closedBall x (8*(w:ℝ))⊆(E₀.equation R i).domain∩e.target ∧
      ∀y∈tsupport (E₀.amplitude R i),y∈e.source ∧ _root_.Dist.dist (e y) x≤4*(w:ℝ) := by
  intro e x
  obtain ⟨hw,_,inside,_,_,support,_⟩:=bumps
  have outer:Metric.closedBall x (8*(w:ℝ))⊆(E₀.equation R i).domain∩e.target:=by
    intro z hz
    have hdist:=Metric.mem_closedBall.mp hz
    have nearPoint:_root_.Dist.dist z x<(R i.val).radius:=by rw [flight];linarith [w.property]
    have live:z∈Metric.ball (R i.val).center (R i.val).radius:=Metric.mem_ball.mpr nearPoint
    exact ⟨live,(R i.val).normal.inside ((R i.val).packet.inDomain ((R i.val).subset live))⟩
  refine ⟨outer,?_⟩
  intro y hy
  have hit:y∈tsupport (materialPhysicalBump e x w):=by
    rw [←support i,←materialSquareAmplitude_tsupport E₀.amplitudeBase i]
    exact hy
  exact materialPhysicalBump_support_read e x w ((inside i).trans inter_subset_right) hit

/-- A single global phase for a lattice mark, extended from the entire outer
flight ball of its original chart.  The compact Gaussian packet keeps its original
center even when it differs from the center of this chart ball. -/
def ReachedGaussianPartition.chargedFlightPhase
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (i:↥E₀.labels)
    (flight:(R i.val).radius=32*(w:ℝ)) (c:Model) (ξ:StrongDual ℝ Model) : LocalMaterialPhase n M where
  chart:=site.chart (owner i.val)
  smoothChart:=original_mixed_chart_maximal (site:=site) (owner i.val)
  domain:=(site.chart (owner i.val)).target
  openDomain:=(site.chart (owner i.val)).open_target
  inChart:=Subset.rfl
  body:=Metric.closedBall (R i.val).center (8*(w:ℝ))
  compactBody:=isCompact_closedBall _ _
  bodyIn:=(E₀.charged_flight_phase_balls R w bumps i flight).1.trans inter_subset_right
  phase:=GaussianPrimary.phase ξ c
  regular:=(ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn

/-- Reuse the original real and imaginary positions, profiles, price, wavelength
and small material body. The new global phase reads the elected frequency across
the outer flight ball, for every observer and every point in that ball. -/
theorem ReachedGaussianPartition.sampled_on_charged_flight
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (i:↥E₀.labels)
    (flight:(R i.val).radius=32*(w:ℝ)) (K:Set Model) (g₁ g₂:M→Target) (φ:Model→ℝ) («λ₀»:ℝ) (N:ℕ)
    (old:SampledGaussianMaterial (site.chart (owner i.val)) K g₁ g₂ φ «λ₀» N)
    (supported:(site.chart (owner i.val)).symm '' K⊆tsupport (E₀.amplitude R i)) :
    let e:=site.chart (owner i.val)
    let loc:=E₀.chargedFlightPhase R w bumps i flight old.center old.frequency
    let extn:=extendMaterialPhase loc
    ∃newData:SampledGaussianMaterial e K g₁ g₂ (extn.phase ∘ (e.symm:Model→M)) «λ₀» N,
      newData.center=old.center ∧ newData.frequency=old.frequency ∧
      newData.spatial=old.spatial ∧ newData.profile=old.profile ∧
      newData.realShape=old.realShape ∧ newData.imagShape=old.imagShape ∧
      ∀(ob:OpenPartialHomeomorph M Model) (z:Model),z∈ob.target → ob.symm z∈e.source →
        _root_.Dist.dist (e (ob.symm z)) (R i.val).center≤8*(w:ℝ) →
        extn.phase ∘ (ob.symm:Model→M) =ᶠ[𝓝 z]
          fun y=>old.frequency (e (ob.symm y)-old.center) := by
  intro e loc extn
  have inner:=E₀.charged_flight_phase_balls R w bumps i flight
  have inBall:K⊆loc.body:=by
    intro y hy
    have target:y∈e.target:=old.target (old.marked hy)
    have hit:=inner.2 (e.symm y) (supported (Set.mem_image_of_mem _ hy))
    have small:_root_.Dist.dist y (R i.val).center≤4*(w:ℝ):=by simpa only [e.right_inv target] using hit.2
    exact Metric.mem_closedBall.mpr (small.trans (by linarith [w.property]))
  let newData:SampledGaussianMaterial e K g₁ g₂ (extn.phase ∘ (e.symm:Model→M)) «λ₀» N:=
    { center:=old.center, frequency:=old.frequency, spatial:=old.spatial, width:=old.width
      realShape:=old.realShape, imagShape:=old.imagShape
      native:=old.native∩extn.buffer, normalized:=old.normalized
      openNative:=old.openNative.inter extn.openBuffer, openNormalized:=old.openNormalized
      marked:=fun _ hy=>⟨old.marked hy,extn.bodyIn (inBall hy)⟩
      target:=fun _ hy=>old.target hy.1, maps:=fun _ hy=>old.maps hy.1
      phase:=fun y hy=>extn.agrees hy.2
      realPosition:=fun y hy=>old.realPosition hy.1, imagPosition:=fun y hy=>old.imagPosition hy.1
      profile:=old.profile, realJets:=old.realJets, imagJets:=old.imagJets }
  refine ⟨newData,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro ob z visible src bound
  exact (extn.observed_germ ob visible src (Metric.mem_closedBall.mpr bound)).symm

/-- Uniform first-order comparison on the original compact chart footprints.
Only one endpoint is required to lie in the source footprint.  The other endpoint
lies in the observer footprint, so both ends can approach its boundary. -/
private theorem charged_base_chart_comparison
    (ob own:OpenPartialHomeomorph M Model)
    (ho:ob∈maximalAtlas IM ∞ M) (hs:own∈maximalAtlas IM ∞ M)
    (O S₀:Set M) (co:IsCompact O) (cs:IsCompact S₀) (io:O⊆ob.source) (isrc:S₀⊆own.source) :
    ∃δ>0,∃A:ℝ,1≤A ∧ ∀p∈S₀,∀x∈O,∀y∈ob.source,p∈ob.source →
      _root_.Dist.dist (ob x) (ob p)≤δ → _root_.Dist.dist (ob y) (ob p)≤δ →
      y∈own.source ∧ _root_.Dist.dist (own y) (own p)≤A*_root_.Dist.dist (ob y) (ob p) := by
  let V:=ob '' O
  have vc:IsCompact V:=co.image_of_continuousOn (ob.continuousOn.mono io)
  have vi:V⊆ob.target:=by rintro _ ⟨x,hx,rfl⟩;exact ob.map_source (io hx)
  obtain ⟨u,up,uIn⟩:=vc.exists_cthickening_subset_open ob.open_target vi
  let W:=Metric.cthickening u V
  have wc:IsCompact W:=vc.cthickening
  let foot:=ob.symm '' W
  have fc:IsCompact foot:=wc.image_of_continuousOn (ob.symm.continuousOn.mono uIn)
  have fi:foot⊆ob.source:=by rintro _ ⟨z,hz,rfl⟩;exact ob.map_target (uIn hz)
  let overlap:=ob '' (S₀∩foot)
  have k:IsCompact overlap:=(cs.inter_right fc.isClosed).image_of_continuousOn
    (ob.continuousOn.mono (inter_subset_right.trans fi))
  let Ω:=ob.target∩(ob.symm:Model→M) ⁻¹' own.source
  have opened:IsOpen Ω:=ob.isOpen_inter_preimage_symm own.open_source
  have contained:overlap⊆Ω:=by
    rintro _ ⟨p,hp,rfl⟩
    have good:=fi hp.2
    exact ⟨ob.map_source good,by simpa only [Set.mem_preimage,ob.left_inv good] using isrc hp.1⟩
  obtain ⟨t,tp,tIn⟩:=k.exists_cthickening_subset_open opened contained
  let tube:=Metric.cthickening t overlap
  have tc:IsCompact tube:=k.cthickening
  let g:Model→Model:=(own:M→Model) ∘ (ob.symm:Model→M)
  have smooth:ContDiffOn ℝ ∞ g Ω:=maximalTransition_contDiffOn hs ho
  obtain ⟨C,_,bound⟩:=GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    tc opened tIn g smooth
  refine ⟨min u t,lt_min up tp,max 1 (C 1),le_max_left _ _,?_⟩
  intro p hp x hx y yobs pobs originClose close
  have pt:ob p∈W:=Metric.mem_cthickening_of_dist_le _ _ _ _ (Set.mem_image_of_mem ob hx)
    (by rw [dist_comm];exact originClose.trans (min_le_left _ _))
  have pfoot:p∈foot:=⟨ob p,pt,ob.left_inv pobs⟩
  have pin:ob p∈overlap:=Set.mem_image_of_mem ob ⟨hp,pfoot⟩
  have ball:Metric.closedBall (ob p) t⊆tube:=
    fun z hz=>Metric.mem_cthickening_of_dist_le _ _ _ _ pin (Metric.mem_closedBall.mp hz)
  have yball:ob y∈Metric.closedBall (ob p) t:=Metric.mem_closedBall.mpr (close.trans (min_le_right _ _))
  have access:ob.symm (ob y)∈own.source:=(tIn (ball yball)).2
  have grad (z:Model) (hz:z∈Metric.closedBall (ob p) t) : ‖fderiv ℝ g z‖≤max 1 (C 1):=by
    have h₁:=bound 1 z (ball hz)
    rw [norm_iteratedFDeriv_one] at h₁
    exact h₁.trans (le_max_right _ _)
  have variation:=(convex_closedBall (ob p) t).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>(smooth.contDiffAt (opened.mem_nhds (tIn (ball hz)))).differentiableAt (by simp))
    grad (Metric.mem_closedBall_self tp.le) yball
  exact ⟨by simpa only [ob.left_inv yobs] using access,
    by simpa only [dist_eq_norm,g,Function.comp_apply,ob.left_inv yobs,ob.left_inv pobs] using variation⟩

def ChargedAtlasComparison (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) (δ A:ℝ) : Prop :=
  ∀(centers:L→Model) (s:{v:ℝ//0<v}) (o i:L) (p y:M),
      let ob:=atlas.nativeCharts centers s o
      let own:=atlas.nativeCharts centers s i
      p∈windows.window i → y∈windows.window o → p∈ob.source →
      (s:ℝ)*_root_.Dist.dist (ob y) (ob p)≤δ →
      y∈own.source ∧ _root_.Dist.dist (own y) (own p)≤A*_root_.Dist.dist (ob y) (ob p)

def ChargedAtlasComparisonNear (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) (δ A:ℝ) : Prop :=
  ∀(centers:L→Model) (s:{v:ℝ//0<v}) (o i:L) (p x y:M),
      let ob:=atlas.nativeCharts centers s o
      let own:=atlas.nativeCharts centers s i
      p∈windows.window i → x∈windows.window o → y∈ob.source → p∈ob.source →
      (s:ℝ)*_root_.Dist.dist (ob x) (ob p)≤δ →
      (s:ℝ)*_root_.Dist.dist (ob y) (ob p)≤δ →
      y∈own.source ∧ _root_.Dist.dist (own y) (own p)≤A*_root_.Dist.dist (ob y) (ob p)

/-- The collar and the comparison constant precede all chart centers and dilations,
all later Gaussian rooms, the lattice mesh, and the angular marks. -/
theorem original_charged_chart_displacement_near
    (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) :
    ∃δ>0,∃A:ℝ,1≤A ∧ ChargedAtlasComparisonNear atlas windows δ A := by
  classical
  choose tol htol fee hfee paid using fun (o i:L)=>charged_base_chart_comparison
    (atlas.chart o) (atlas.chart i) (atlas.smoothChart o) (atlas.smoothChart i)
    (windows.window o) (windows.window i) (windows.closed o).isCompact
    (windows.closed i).isCompact (windows.inside o) (windows.inside i)
  have all:∀ᶠ t in 𝓝[>] (0:ℝ),∀o i:L,t<tol o i:=
    eventually_all.mpr (fun o=>eventually_all.mpr (fun i=>(eventually_lt_nhds (htol o i)).filter_mono nhdsWithin_le_nhds))
  have positive:∀ᶠ t in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  obtain ⟨δ,dp,smaller⟩:=(positive.and all).exists
  let A:=1+∑o:L,∑i:L,fee o i
  have nn (o i:L):0≤fee o i:=(by norm_num : (0:ℝ)≤1).trans (hfee o i)
  have pos (o:L):0≤∑i:L,fee o i:=Finset.sum_nonneg fun i _=>nn o i
  have size (o i:L):fee o i≤A:=by
    have h₁:=Finset.single_le_sum (s:=Finset.univ) (f:=fun j:L=>fee o j) (fun j _=>nn o j) (Finset.mem_univ i)
    have h₂:=Finset.single_le_sum (s:=Finset.univ) (f:=fun j:L=>∑k:L,fee j k) (fun j _=>pos j) (Finset.mem_univ o)
    dsimp only [A]; linarith
  refine ⟨δ,dp,A,le_add_of_nonneg_right (Finset.sum_nonneg (fun o _=>pos o)),?_⟩
  intro centers s o i p x y ob own hp hx yobs pobs originClose close
  have resc (j:L) (y:M) : _root_.Dist.dist (atlas.chart j y) (atlas.chart j p)=
      (s:ℝ)*_root_.Dist.dist (atlas.nativeCharts centers s j y) (atlas.nativeCharts centers s j p):=by
    change _root_.Dist.dist _ _=(s:ℝ)*_root_.Dist.dist ((s:ℝ)⁻¹ • (atlas.chart j y-centers j)) ((s:ℝ)⁻¹ • (atlas.chart j p-centers j))
    have subEq:(atlas.chart j y-centers j)-(atlas.chart j p-centers j)=atlas.chart j y-atlas.chart j p:=by abel
    rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.property),
      subEq,←mul_assoc,mul_inv_cancel₀ s.property.ne',one_mul]
  have closeBase:_root_.Dist.dist (atlas.chart o y) (atlas.chart o p)≤tol o i:=
    (resc o y).trans_le (close.trans (smaller o i).le)
  have originBase:_root_.Dist.dist (atlas.chart o x) (atlas.chart o p)≤tol o i:=
    (resc o x).trans_le (originClose.trans (smaller o i).le)
  obtain ⟨good,move⟩:=paid o i p hp x hx y yobs pobs originBase closeBase
  refine ⟨good,le_of_not_gt (fun bad=>?_ )⟩
  apply not_le_of_gt (mul_lt_mul_of_pos_left bad s.property)
  calc
    (s:ℝ)*_root_.Dist.dist (own y) (own p)=_root_.Dist.dist (atlas.chart i y) (atlas.chart i p):=(resc i y).symm
    _≤fee o i*_root_.Dist.dist (atlas.chart o y) (atlas.chart o p):=move
    _≤A*((s:ℝ)*_root_.Dist.dist (ob y) (ob p)):=by rw [←resc o y]; exact mul_le_mul_of_nonneg_right (size o i) dist_nonneg
    _=(s:ℝ)*(A*_root_.Dist.dist (ob y) (ob p)):=by ring

theorem original_charged_chart_displacement
    (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) :
    ∃δ>0,∃A:ℝ,1≤A ∧ ChargedAtlasComparison atlas windows δ A := by
  obtain ⟨δ,positive,A,one,paid⟩:=original_charged_chart_displacement_near atlas windows
  refine ⟨δ,positive,A,one,?_⟩
  intro centers s o i p y ob own hp hy pobs close
  exact paid centers s o i p y y hp hy (windows.inside o hy) pobs close close

/-- Both points can lie in the larger palette window, including an endpoint
outside the current physical support. Its coordinate diameter is still at most
twice the original mesh times a dimension constant. -/
theorem original_charged_palette_center_radius (installed:MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (origins:L→Model) (b:{v:ℝ//0<v}) (i:L) (m:Fin n→ℤ) {p:Model}
    (hp:p∈nativeGridPaletteWindow installed origins b i m) :
    _root_.Dist.dist p (nativeGridCenter (origins i) b m)≤(n+1:ℝ)*(b:ℝ) := by
  let e:=installed.chart i
  let c:=nativeGridCenter (origins i) b m
  let v:=nativeChart e c b (e.symm p)
  have q (j:Fin n):|v j|≤1:=(hp.2.2 j).le
  have sq:‖v‖^2≤(n:ℝ):=by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑j:Fin n,‖v j‖^2 ≤ ∑_j:Fin n,(1:ℝ)^2:=by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using q j) _
      _=(n:ℝ):=by simp
  have vBound:‖v‖≤(n+1:ℝ):=by
    by_contra! bad
    have large:=mul_self_lt_mul_self (show 0≤(n+1:ℝ) by positivity) bad
    nlinarith [sq_nonneg (n:ℝ)]
  have iden:p-c=(b:ℝ) • v:=by
    change p-c=(b:ℝ) • ((b:ℝ)⁻¹ • (e (e.symm p)-c))
    rw [e.right_inv hp.1,smul_smul,mul_inv_cancel₀ b.property.ne',one_smul]
  rw [dist_eq_norm,iden,norm_smul,Real.norm_eq_abs,abs_of_pos b.property,mul_comm (n+1:ℝ)]
  exact mul_le_mul_of_nonneg_left vBound b.property.le

theorem original_charged_palette_diameter (installed:MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (origins:L→Model) (b:{v:ℝ//0<v}) (i:L) (m:Fin n→ℤ) {y z:Model}
    (hy:y∈nativeGridPaletteWindow installed origins b i m)
    (hz:z∈nativeGridPaletteWindow installed origins b i m) : _root_.Dist.dist y z≤(2*(n+1:ℝ))*(b:ℝ) := by
  let c:=nativeGridCenter (origins i) b m
  have side (p:Model) (hp:p∈nativeGridPaletteWindow installed origins b i m) :
      _root_.Dist.dist p c≤(n+1:ℝ)*(b:ℝ):=original_charged_palette_center_radius installed origins b i m hp
  calc
    _root_.Dist.dist y z ≤ _root_.Dist.dist y c+_root_.Dist.dist c z:=dist_triangle _ _ _
    _≤(n+1:ℝ)*(b:ℝ)+(n+1:ℝ)*(b:ℝ):=add_le_add (side y hy) (by simpa only [dist_comm c z] using side z hz)
    _=_:=by ring

/-- At the coarse solving mesh the base-chart collar and the whole flight room can
both be paid before the amplitude is selected.  The extra exponent is exactly
the margin in the fixed flight and is independent of the Gaussian angular law. -/
theorem exists_original_charged_mesh_cap (stage:ℕ) (δ A:ℝ) (positive:0<δ) (one:1≤A) :
    ∃cap>0,cap≤1 ∧ ∀h:ℝ,0<h → h≤cap →
      let b:=Real.sqrt (h^blockExponent stage)
      let w:=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
      (2*(n+1:ℝ))*b≤δ ∧ A*((2*(n+1:ℝ))*b)≤4*w := by
  let e:=blockExponent stage
  let B:ℝ:=2*(n+1)
  have nn:0≤B:=by dsimp only [B];positivity
  have ann:0≤A:=(by norm_num : (0:ℝ)≤1).trans one
  have small:=fixedSourceThreshold_spec nn (half_pos (blockExponent_pos stage)) positive
  have relative:=fixedSourceThreshold_spec (mul_nonneg ann nn)
    (div_pos (blockExponent_pos stage) (by norm_num : (0:ℝ)<640)) zero_lt_one
  let cap:=min 1 (min (fixedSourceThreshold B (e/2) δ) (fixedSourceThreshold (A*B) (e/640) 1))
  refine ⟨cap,lt_min zero_lt_one (lt_min small.1 relative.1),min_le_left _ _,?_⟩
  intro h hp bought b w
  have a:=small.2.2 h 1 hp (bought.trans ((min_le_right _ _).trans (min_le_left _ _))) one_pos le_rfl 1 le_rfl B nn le_rfl
  have t:=relative.2.2 h 1 hp (bought.trans ((min_le_right _ _).trans (min_le_right _ _))) one_pos le_rfl 1 le_rfl (A*B) (mul_nonneg ann nn) le_rfl
  have difference:b=h^(e/2):=by
    rw [show b=Real.sqrt (h^e) from rfl,Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    congr 1;ring
  have absolute:h^(e/2)*B≤δ:=by simpa only [one_mul,mul_one,pow_one] using a
  have ab:B*b≤δ:=by rw [difference,mul_comm];exact absolute
  have atMost:h^(e/640)*(A*B)≤1:=by simpa only [one_mul,mul_one,pow_one] using t
  refine ⟨ab,?_⟩
  let tail:=h^(e/2-e/640)
  have split:b=h^(e/640)*tail:=by dsimp only [tail];rw [difference,←Real.rpow_add hp];congr 1;ring
  have tailNN:0≤tail:=Real.rpow_nonneg hp.le _
  change A*(B*b)≤4*((1+32:ℝ)*tail/128)
  calc
    A*(B*b)=(h^(e/640)*(A*B))*tail:=by rw [split];ring
    _≤1*tail:=mul_le_mul_of_nonneg_right atMost tailNN
    _≤_:=by linarith

noncomputable def originalChargedClosedBallCap (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) (stage:ℕ) : ℝ :=
  let chart:=original_charged_chart_displacement_near atlas windows
  (exists_original_charged_mesh_cap (n:=n) stage chart.choose chart.choose_spec.2.choose
    chart.choose_spec.1 chart.choose_spec.2.choose_spec.1).choose

theorem originalChargedClosedBallCap_spec (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) (stage:ℕ) :
    let compare:=original_charged_chart_displacement_near atlas windows
    let δ:=compare.choose
    let A:=compare.choose_spec.2.choose
    let cap:=originalChargedClosedBallCap atlas windows stage
    0<cap ∧ cap≤1 ∧ ChargedAtlasComparisonNear atlas windows δ A ∧ ∀h:ℝ,0<h → h≤cap →
      let b:=Real.sqrt (h^blockExponent stage)
      let w:=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
      (2*(n+1:ℝ))*b≤δ ∧ A*((2*(n+1:ℝ))*b)≤4*w := by
  intro compare δ A cap
  have paid:=(exists_original_charged_mesh_cap (n:=n) stage δ A compare.choose_spec.1 compare.choose_spec.2.choose_spec.1).choose_spec
  exact ⟨paid.1,paid.2.1,compare.choose_spec.2.choose_spec.2,paid.2.2⟩

noncomputable def originalChargedMeshCap (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) (stage:ℕ) : ℝ :=
  let chart:=original_charged_chart_displacement atlas windows
  min (originalChargedClosedBallCap atlas windows stage) ((exists_original_charged_mesh_cap (n:=n) stage chart.choose chart.choose_spec.2.choose
    chart.choose_spec.1 chart.choose_spec.2.choose_spec.1).choose)

theorem originalChargedMeshCap_le_closed_ball (atlas:BufferedScalarAtlas L n M)
    (windows:MixedPriceGeometry atlas) (stage:ℕ) :
    originalChargedMeshCap atlas windows stage≤originalChargedClosedBallCap atlas windows stage :=
  min_le_left _ _

theorem originalChargedMeshCap_spec (atlas:BufferedScalarAtlas L n M) (windows:MixedPriceGeometry atlas) (stage:ℕ) :
    let compare:=original_charged_chart_displacement atlas windows
    let δ:=compare.choose
    let A:=compare.choose_spec.2.choose
    let cap:=originalChargedMeshCap atlas windows stage
    0<cap ∧ cap≤1 ∧ ChargedAtlasComparison atlas windows δ A ∧ ∀h:ℝ,0<h → h≤cap →
      let b:=Real.sqrt (h^blockExponent stage)
      let w:=(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
      (2*(n+1:ℝ))*b≤δ ∧ A*((2*(n+1:ℝ))*b)≤4*w := by
  intro compare δ A cap
  have paid:=(exists_original_charged_mesh_cap (n:=n) stage δ A compare.choose_spec.1 compare.choose_spec.2.choose_spec.1).choose_spec
  exact ⟨lt_min (originalChargedClosedBallCap_spec atlas windows stage).1 paid.1,
    (min_le_right _ _).trans paid.2.1,compare.choose_spec.2.choose_spec.2,
    fun h hp bought=>paid.2.2 h hp (bought.trans (min_le_right _ _))⟩

/-- The first mesh uses the coarse receiver's actual radius.  The fine receiver,
the closed observation ball and each determinant-dependent spectral ball fit that same mesh. -/
def OriginalChargedRadialMeshAt (atlas:BufferedScalarAtlas L n M) (geometry:MixedPriceGeometry atlas)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (spectral detPrice:{s:ℝ//0<s})
    (height:ℝ) (positive:0<height) : Prop :=
  let cmp:=original_charged_chart_displacement_near atlas geometry
  let mesh:{s:ℝ//0<s}:=⟨Real.sqrt (height^(blockExponent stage)),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos positive _)⟩
  let width:=33*height^(blockExponent stage/2-blockExponent stage/640)/128
  (mesh:ℝ)≤1 ∧ (2*(n+1:ℝ))*(mesh:ℝ)≤cmp.choose ∧
    cmp.choose_spec.2.choose*((2*(n+1:ℝ))*(mesh:ℝ))≤4*width ∧
    2*materialGridRadius n mesh≤atlas.radius ∧
    (∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β)→Real.sqrt (height^x)≤mesh) ∧
    ∀Δ:ℝ,height^par.detLoss≤(detPrice:ℝ)*Δ → 0<Δ ∧ materialGridRadius n mesh≤(spectral:ℝ)*Δ

theorem exists_original_charged_radial_mesh_entry (atlas:BufferedScalarAtlas L n M)
    (geometry:MixedPriceGeometry atlas) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (spectral detPrice:{s:ℝ//0<s}) :
    ∃cap>0,cap≤1 ∧ ∀h:ℝ,∀hp:0<h,h≤cap→OriginalChargedRadialMeshAt atlas geometry par spectral detPrice h hp := by
  let e:=blockExponent stage
  let K:=Real.sqrt (n:ℝ)+1
  have nonnegative : 0≤K := add_nonneg (Real.sqrt_nonneg _) zero_le_one
  have margin : 0<e/2-par.detLoss := by
    have bound:par.detLoss≤physicalFeedbackMargin stage/4:=par.determinant_loss
    dsimp only [physicalFeedbackMargin] at bound
    dsimp only [e]
    linarith only [bound,blockExponent_pos stage]
  have collar:=fixedSourceThreshold_spec (mul_nonneg (by norm_num : (0:ℝ)≤2) nonnegative)
    (half_pos (blockExponent_pos stage)) atlas.radius_pos
  have spectralBound:=fixedSourceThreshold_spec (mul_nonneg nonnegative detPrice.property.le) margin spectral.property
  let cap:=min (originalChargedMeshCap atlas geometry stage) (min
    (fixedSourceThreshold (2*K) (e/2) atlas.radius)
    (fixedSourceThreshold (K*(detPrice:ℝ)) (e/2-par.detLoss) (spectral:ℝ)))
  have meshCap:=originalChargedMeshCap_spec atlas geometry stage
  refine ⟨cap,lt_min meshCap.1 (lt_min collar.1 spectralBound.1),(min_le_left _ _).trans meshCap.2.1,?_⟩
  intro h hp paid
  let b:{s:ℝ//0<s}:=⟨Real.sqrt (h^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
  have meshPaid : h≤originalChargedMeshCap atlas geometry stage :=paid.trans (min_le_left _ _)
  have small:h≤1:=meshPaid.trans meshCap.2.1
  have full:=originalChargedClosedBallCap_spec atlas geometry stage
  have baseFit:=full.2.2.2 h hp (meshPaid.trans (originalChargedMeshCap_le_closed_ball atlas geometry stage))
  have eqb:(b:ℝ)=h^(e/2):=by
    change Real.sqrt (h^e)=_
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    congr 1;ring
  have inner:=collar.2.2 h 1 hp
    (paid.trans ((min_le_right _ _).trans (min_le_left _ _))) one_pos le_rfl
    1 le_rfl (2*K) (mul_nonneg (by norm_num) nonnegative) le_rfl
  have ratio:=spectralBound.2.2 h 1 hp
    (paid.trans ((min_le_right _ _).trans (min_le_right _ _))) one_pos le_rfl
    1 le_rfl (K*(detPrice:ℝ)) (mul_nonneg nonnegative detPrice.property.le) le_rfl
  have observation : 2*materialGridRadius n b≤atlas.radius :=by
    change 2*(K*(b:ℝ))≤_
    rw [eqb,←mul_assoc,mul_comm]
    simpa only [one_mul,mul_one,pow_one] using inner
  have bound : h^(e/2-par.detLoss)*(K*(detPrice:ℝ))≤(spectral:ℝ) :=by
    simpa only [one_mul,mul_one,pow_one] using ratio
  have bsmall : (b:ℝ)≤1:=by rw [eqb];exact Real.rpow_le_one hp.le small (half_pos (blockExponent_pos stage)).le
  refine ⟨bsmall,baseFit.1,by simpa only [show (1+32:ℝ)=33 by norm_num] using baseFit.2,observation,?_,?_⟩
  · intro x band
    have below:e≤x:=by rcases band with rfl|rfl <;> dsimp only [e] <;> linarith only [par.beta_pos]
    exact Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge hp small below)
  · intro Δ floor
    have positive:=pos_of_mul_pos_right ((Real.rpow_pos_of_pos hp _).trans_le floor) detPrice.property.le
    refine ⟨positive,le_of_not_gt ?_⟩
    intro larger
    apply (not_le_of_gt (mul_lt_mul_of_pos_right larger detPrice.property))
    calc
      materialGridRadius n b*(detPrice:ℝ) =
          (h^(e/2-par.detLoss)*(K*(detPrice:ℝ)))*h^par.detLoss :=by
        change K*(b:ℝ)*(detPrice:ℝ)=_
        rw [eqb,show h^(e/2)=h^(e/2-par.detLoss)*h^par.detLoss by
          rw [←Real.rpow_add hp];congr 1;ring]
        ring
      _ ≤ (spectral:ℝ)*h^par.detLoss:=mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg hp.le _)
      _ ≤ (spectral:ℝ)*((detPrice:ℝ)*Δ):=mul_le_mul_of_nonneg_left floor spectral.property.le
      _ = ((spectral:ℝ)*Δ)*(detPrice:ℝ):=by ring

/-- The common coarse spacing and a single original truncation purchase the three
physical solving-ball stages for their actual selected palettes and spectra. -/
theorem original_coarse_mesh_selected_cells {q₁:ℕ} {BIdx F₁:Type*}
    [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [DecidableEq L]
    (site:MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₁)
    (inverse:Fin 3→MixedInverseRates) (kernel:Fin 3→MaterialGridKernelCosts)
    (raw:NativeGridSeedCosts) (stage grade:ℕ) (par:PhysicalFeedbackParameters n stage)
    (paid:OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩ par
      (commonMaterialSpectralFraction (fun i=>(kernel i).spectralFraction tensor dual basis (inverse i)))
      (commonMaterialDeterminantPrice raw.determinant) site.amplitude site.positive) :
    let b:{s:ℝ//0<s}:=⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (b:ℝ)≤1 ∧
    (∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β)→Real.sqrt (site.amplitude^x)≤b) ∧
    ∀o:L→Model,∃box:Finset (Fin n→ℤ),∃stencil:∀a z,z∈tsupport (site.atlas.part a)→
      gridCardinalStencil (nativeChart (site.chart a) (o a) b z)⊆box,
      ∀i:Fin 3,PhysicalGridSelectedPurchase (q:=q₁) site o b box tensor dual basis (inverse i) (kernel i)
        (quarticFeedbackSourceOrder grade (nativeGridFeedbackDepth n stage) i)
        (site.amplitude^par.detLoss) (raw.det i) stencil := by
  classical
  intro b
  obtain ⟨small,_,_,collar,bands,size⟩:=paid
  refine ⟨small,bands,?_⟩
  intro o
  obtain ⟨box,stencil⟩:=exists_gridStencil_truncation site.atlas site.center site.scale o b
  refine ⟨box,stencil,?_⟩
  intro i U V Z primitive primary x Δ palette selected rad floors material
  apply exists_selected_material_grid_geometry site o b box stencil tensor dual basis (inverse i)
    (kernel i) (quarticFeedbackSourceOrder grade (nativeGridFeedbackDepth n stage) i)
    U V Z primitive primary x Δ collar _ material
  intro c l
  have positive:0<Δ c l:=pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos site.positive par.detLoss).trans_le (floors c l).2) (raw.det i).2
  have threshold:site.amplitude^par.detLoss≤(commonMaterialDeterminantPrice raw.determinant:ℝ)*Δ c l:=
    (floors c l).2.trans (mul_le_mul_of_nonneg_right (le_commonMaterialDeterminantPrice raw.determinant i) positive.le)
  exact ⟨positive,(floors c l).1,((size _ threshold).2).trans (mul_le_mul_of_nonneg_right
    (commonMaterialSpectralFraction_le (fun j=>(kernel j).spectralFraction tensor dual basis (inverse j)) i) positive.le)⟩

/-- A letter meeting the open search cube can be read on the entire physical
solving cell. The covering body used for counting remains the support of its
actual masked Gaussian. Only the phase uses the larger recorded source body. -/
theorem ReachedGaussianPartition.charged_buffered_palette_letter [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (phase:(ℕ⊕ℕ)→M→ℝ) (wave:(ℕ⊕ℕ)→ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (src:Fin U.weight.count→FixedGaussianMaterial site) (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model)
    (room:Fin U.weight.count→↥E₀.labels) (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparison site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ))
    (a:Fin U.weight.count) (hit:∃y∈nativeGridPaletteWindow site origins b o idx,
      (site.chart o).symm y∈(site.chart (cover.source a)).symm '' cover.body a)
    (z:Model) (cell:z∈physicalGridSourceBody site.atlas site.center site.scale origins b o idx) :
    let obs:=site.chart o
    let material:=src a
    obs.symm z∈material.chart.source ∧ material.chart (obs.symm z)∈material.body ∧
      material.extension.phase ∘ (obs.symm:Model→M) =ᶠ[𝓝 z]
        fun y=>(geometry a).2.2 ((site.chart (geometry a).1) (obs.symm y)-(geometry a).2.1) := by
  intro obs material
  obtain ⟨y,seen,active⟩:=hit
  let i:=room a
  let own:=site.chart (owner i.val)
  obtain ⟨source,full,supported⟩:=layout.2 a
  obtain ⟨ge,matched,cov,frequency,_⟩:=layout.1 a
  have hitAt:obs.symm y∈tsupport (E₀.amplitude R i):=by
    apply supported
    simpa only [FixedGaussianMaterial.chart,matched] using active
  obtain ⟨hw,_,inside,_,_,supports,_⟩:=bumps
  have jetHit:obs.symm y∈tsupport (materialPhysicalBump own (R i.val).center w):=by
    rw [←supports i,←materialSquareAmplitude_tsupport E₀.amplitudeBase i];exact hitAt
  obtain ⟨ownSource,inFour⟩:=materialPhysicalBump_support_read own (R i.val).center w
    ((inside i).trans inter_subset_right) jetHit
  have inRoom:own (obs.symm y)∈(R i.val).active:=(inside i (Metric.mem_closedBall.mpr inFour)).1
  have inOwn:obs.symm y∈site.window (owner i.val):=by
    have core:own.symm (own (obs.symm y))∈site.window (owner i.val):=
      (interior_subset ((R i.val).source (subset_closure inRoom))).2
    rwa [own.left_inv ownSource] at core
  have visible: z∈nativeGridPaletteWindow site origins b o idx:=
    (nativeGridPaletteWindow_spec site origins b o idx).2.2 cell
  have inObserver:obs.symm z∈site.window o:=by
    obtain ⟨x,hx,ex⟩:=cell
    have core:=physicalGridMask_tsupport site.atlas site.center site.scale origins b o idx hx
    rw [←ex,obs.left_inv (site.atlas.subordinate o core)]
    exact carried o core
  have d:_root_.Dist.dist z y≤(2*(n+1:ℝ))*(b:ℝ):=original_charged_palette_diameter site origins b o idx visible seen
  have step:(site.scale:ℝ)*_root_.Dist.dist z y≤δ:=(mul_le_mul_of_nonneg_left d site.scale.property.le).trans collar
  have step₀:(site.scale:ℝ)*_root_.Dist.dist (obs (obs.symm z)) (obs (obs.symm y))≤δ:=by
    simpa only [obs.right_inv visible.1,obs.right_inv seen.1] using step
  obtain ⟨reach,jump⟩:=compare site.center site.scale o (owner i.val) (obs.symm y) (obs.symm z)
    inOwn inObserver (obs.map_target seen.1) step₀
  have jump₁:_root_.Dist.dist (own (obs.symm z)) (own (obs.symm y))≤4*(w:ℝ):=by
    have bound:A*_root_.Dist.dist z y≤4*(w:ℝ):=(mul_le_mul_of_nonneg_left d ((by norm_num : (0:ℝ)≤1).trans hA)).trans mesh
    exact jump.trans (by simpa only [obs.right_inv visible.1,obs.right_inv seen.1] using bound)
  have inEight:_root_.Dist.dist (own (obs.symm z)) (R i.val).center≤E₀.width i.val:=by
    have tri:=dist_triangle (own (obs.symm z)) (own (obs.symm y)) (R i.val).center
    exact (show _root_.Dist.dist (own (obs.symm z)) (R i.val).center≤8*(w:ℝ) by linarith).trans (wide i)
  have live:obs.symm z∈material.chart.source:=by simpa only [material,FixedGaussianMaterial.chart,source,own] using reach
  have inBody:material.chart (obs.symm z)∈material.body:=by
    rw [show material.body=Metric.closedBall (R i.val).center (E₀.width i.val) from full]
    apply Metric.mem_closedBall.mpr
    simpa only [material,FixedGaussianMaterial.chart,source,own] using inEight
  refine ⟨live,inBody,?_⟩
  have germ:=(material.extension.observed_germ obs visible.1 live inBody).symm
  change material.extension.phase ∘ (obs.symm:Model→M) =ᶠ[𝓝 z]
    fun y=>material.frequency (material.chart (obs.symm y)-material.center) at germ
  simpa only [material,FixedGaussianMaterial.chart,matched,ge,cov,frequency] using germ

/-- Every letter of a palette word is measured in its own original chart at every
point of this solving cell, including letters whose packet is zero at that point.
The word retains the original wavelength separately at each occurrence. -/
theorem ReachedGaussianPartition.charged_whole_cell_word {F₁:Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {q₁:ℕ} [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels)
    (other:(ℕ⊕ℕ)→M→ℝ) (waves:(ℕ⊕ℕ)→ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other) waves) U)
    (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (named:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparison site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ)) (degree:ℕ) (m:(ℕ⊕ℕ)→₀ℤ) :
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) waves
    let obs:=site.chart o
    let O:=nativeGridPaletteWindow site origins b o idx
    let palette:=fourierCellPrimaryPalette installed U cover o O
    m∈integerPrimaryWords palette degree → ∀z∈physicalGridSourceBody site.atlas site.center site.scale origins b o idx,
      let angles:=chargedObservedPhase site.chart geometry other obs
      let ξ:=chargedObservedFrequency site.chart geometry other obs z
      ∀(patch:MaterialWordPatch installed tensor o F₁ q₁) (domain:Set Model) (scale:ℝ),
        let word:=patch.cell m domain
        word.carrier=ᶠ[𝓝 z] materialIntegerPhase m angles waves ∧
        (∀k,iteratedFDeriv ℝ k word.carrier z=iteratedFDeriv ℝ k (materialIntegerPhase m angles waves) z) ∧
        word.xi scale z=∑ l∈m.support,((m l:ℝ)*(scale/waves l)) • ξ l := by
  classical
  intro installed obs O palette admissible z cell angles ξ patch domain scale word
  have visible: z∈nativeGridPaletteWindow site origins b o idx:=
    (nativeGridPaletteWindow_spec site origins b o idx).2.2 cell
  have alphabet:∀a, cover.primary a=Sum.inl a.val:=by
    intro a
    by_contra different
    rcases cover.label a with pos|neg
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans pos)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans neg)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
  have paid(l:ℕ⊕ℕ)(hl:l∈m.support):
      installed.phase o l=ᶠ[𝓝 z] angles l ∧ fderiv ℝ (installed.phase o l) z=ξ l:=by
    have listed:= (integerPrimaryWords_support_mass admissible).1 hl
    change l∈((Finset.univ : Finset (Fin U.weight.count)).filter (fun a=>
      ∃y∈O,obs.symm y∈(installed.chart (cover.source a)).symm '' cover.body a)).image cover.primary at listed
    obtain ⟨a,ha,eqn⟩:=Finset.mem_image.mp listed
    rw [alphabet] at eqn
    subst l
    obtain ⟨inSource,_,germ⟩:=E₀.charged_buffered_palette_letter R (chargedPhaseRegister src other)
      waves cover src geometry room layout w bumps wide δ A hA compare carried origins b o idx collar mesh
      a (Finset.mem_filter.mp ha).2 z cell
    let own:=site.chart (geometry a).1
    let g:Model→Model:=(own:M→Model) ∘ (obs.symm:Model→M)
    have good:obs.symm z∈own.source:=by
      simpa only [FixedGaussianMaterial.chart,(layout.1 a).2.1,(layout.1 a).1,own] using inSource
    have opened:=obs.isOpen_inter_preimage_symm own.open_source
    have smooth:ContDiffOn ℝ ∞ g (obs.target∩(obs.symm:Model→M) ⁻¹' own.source):=
      maximalTransition_contDiffOn (original_mixed_chart_maximal (site:=site) _) (original_mixed_chart_maximal (site:=site) _)
    have diff:=(smooth.contDiffAt (opened.mem_nhds ⟨visible.1,good⟩)).differentiableAt (by simp)
    have char:installed.phase o (.inl a.val)=ᶠ[𝓝 z]
        fun y=>(geometry a).2.2 (own (obs.symm y)-(geometry a).2.1):=by
      change chargedPhaseRegister src other (.inl a.val) ∘ (obs.symm:Model→M) =ᶠ[𝓝 z] _
      simpa only [chargedPhaseRegister,dif_pos a.isLt,own] using germ
    refine ⟨?_,?_⟩
    · simpa only [angles,chargedObservedPhase,dif_pos a.isLt,own] using char
    · have grad:=char.fderiv_eq.trans (((geometry a).2.2).hasFDerivAt.comp z (diff.hasFDerivAt.sub_const (geometry a).2.1)).fderiv
      simpa only [ξ,chargedObservedFrequency,dif_pos a.isLt,g,own] using grad
  have raw:=materialIntegerPhase_germ_of_local_phases m (installed.phase o) angles waves (fun l hl=>(paid l hl).1)
  refine ⟨raw,fun k=>(raw.iteratedFDeriv ℝ k).eq_of_nhds,?_⟩
  change (∑ l∈m.support,((m l:ℝ)*(scale/waves l)) • fderiv ℝ (installed.phase o l) z)=_
  apply Finset.sum_congr rfl
  intro l hl
  rw [(paid l hl).2]

/-- The compact observer footprint anchors the chart transition for every point
of the closed solving ball, including points outside the partition support. -/
theorem ReachedGaussianPartition.charged_buffered_closed_ball_support_anchor [DecidableEq L]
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
    (z:Model) (inBall:z∈Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)) :
    let obs:=site.chart o
    let material:=src a
    obs.symm z∈material.chart.source ∧ material.chart (obs.symm z)∈material.body ∧
      (material.extension.phase ∘ (obs.symm:Model→M) =ᶠ[𝓝 z]
        fun y=>(geometry a).2.2 ((site.chart (geometry a).1) (obs.symm y)-(geometry a).2.1)) ∧
      ∃v∈cover.body a,_root_.Dist.dist (material.chart (obs.symm z)) v≤A*((2*(n+1:ℝ))*(b:ℝ)) := by
  intro obs material
  obtain ⟨y,seen,active⟩:=hit
  let i:=room a
  let own:=site.chart (owner i.val)
  obtain ⟨source,full,supported⟩:=layout.2 a
  obtain ⟨ge,matched,cov,frequency,inMaterial⟩:=layout.1 a
  have hitAt:obs.symm y∈tsupport (E₀.amplitude R i):=by
    apply supported
    simpa only [FixedGaussianMaterial.chart,matched] using active
  obtain ⟨hw,_,inside,_,_,supports,_⟩:=bumps
  have jetHit:obs.symm y∈tsupport (materialPhysicalBump own (R i.val).center w):=by
    rw [←supports i,←materialSquareAmplitude_tsupport E₀.amplitudeBase i];exact hitAt
  obtain ⟨ownSource,inFour⟩:=materialPhysicalBump_support_read own (R i.val).center w
    ((inside i).trans inter_subset_right) jetHit
  have inRoom:own (obs.symm y)∈(R i.val).active:=(inside i (Metric.mem_closedBall.mpr inFour)).1
  have inOwn:obs.symm y∈site.window (owner i.val):=by
    have core:own.symm (own (obs.symm y))∈site.window (owner i.val):=
      (interior_subset ((R i.val).source (subset_closure inRoom))).2
    rwa [own.left_inv ownSource] at core
  obtain ⟨u,hu⟩:=liveCell
  have marked:=((nativeGridPaletteWindow_spec site origins b o idx).2.2 hu)
  have insideBall:=physicalGrid_closedBall_observed site origins b o idx ⟨u,hu⟩ observation
  have visible:z∈obs.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ (insideBall inBall)
  have inObserver:obs.symm u∈site.window o:=by
    obtain ⟨x,hx,ex⟩:=hu
    have core:=physicalGridMask_tsupport site.atlas site.center site.scale origins b o idx hx
    rw [←ex,obs.left_inv (site.atlas.subordinate o core)]
    exact carried o core
  have anchor:_root_.Dist.dist u y≤(2*(n+1:ℝ))*(b:ℝ):=
    original_charged_palette_diameter site origins b o idx marked seen
  have lower : Real.sqrt (n:ℝ)≤n := by
    have sq: (n:ℝ)≤(n:ℝ)^2 := by
      rcases Nat.eq_zero_or_pos n with zero|positive
      · simp [zero]
      · have one : 1≤(n:ℝ) := by exact_mod_cast positive
        nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) (sub_nonneg.mpr one)]
    exact (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n,sq⟩)
  have d:_root_.Dist.dist z y≤(2*(n+1:ℝ))*(b:ℝ):=by
    let center:=nativeGridCenter (origins o) b idx
    have fromZ:_root_.Dist.dist z center≤(n+1:ℝ)*(b:ℝ):=
      (Metric.mem_closedBall.mp inBall).trans (mul_le_mul_of_nonneg_right (add_le_add_right lower 1) b.property.le)
    have fromY:=original_charged_palette_center_radius site origins b o idx seen
    calc
      _root_.Dist.dist z y ≤ _root_.Dist.dist z center+_root_.Dist.dist center y:=dist_triangle _ _ _
      _ ≤ (n+1:ℝ)*(b:ℝ)+(n+1:ℝ)*(b:ℝ):=add_le_add fromZ (by rwa [dist_comm center y])
      _ = _ := by ring
  have step₀:(site.scale:ℝ)*_root_.Dist.dist (obs (obs.symm z)) (obs (obs.symm y))≤δ:=by
    rw [obs.right_inv visible,obs.right_inv seen.1]
    exact (mul_le_mul_of_nonneg_left d site.scale.property.le).trans collar
  have step₁:(site.scale:ℝ)*_root_.Dist.dist (obs (obs.symm u)) (obs (obs.symm y))≤δ:=by
    rw [obs.right_inv marked.1,obs.right_inv seen.1]
    exact (mul_le_mul_of_nonneg_left anchor site.scale.property.le).trans collar
  obtain ⟨reach,jump⟩:=compare site.center site.scale o (owner i.val) (obs.symm y) (obs.symm u) (obs.symm z)
    inOwn inObserver (obs.map_target visible) (obs.map_target seen.1) step₁ step₀
  have ownerJump:_root_.Dist.dist (own (obs.symm z)) (own (obs.symm y))≤A*((2*(n+1:ℝ))*(b:ℝ)):=by
    have q:_root_.Dist.dist (own (obs.symm z)) (own (obs.symm y))≤A*_root_.Dist.dist z y:=by
      simpa only [obs.right_inv visible,obs.right_inv seen.1] using jump
    exact q.trans (mul_le_mul_of_nonneg_left d (zero_le_one.trans hA))
  have jump₁:=ownerJump.trans mesh
  have inEight:_root_.Dist.dist (own (obs.symm z)) (R i.val).center≤E₀.width i.val:=by
    have tri:=dist_triangle (own (obs.symm z)) (own (obs.symm y)) (R i.val).center
    exact (show _root_.Dist.dist (own (obs.symm z)) (R i.val).center≤8*(w:ℝ) by linarith).trans (wide i)
  have live:obs.symm z∈material.chart.source:=by simpa only [material,FixedGaussianMaterial.chart,source,own] using reach
  have inBody:material.chart (obs.symm z)∈material.body:=by
    rw [show material.body=Metric.closedBall (R i.val).center (E₀.width i.val) from full]
    apply Metric.mem_closedBall.mpr
    simpa only [material,FixedGaussianMaterial.chart,source,own] using inEight
  obtain ⟨v,hv,back⟩:=active
  have chartAt:material.chart (obs.symm y)=v:=by
    have touch:material.chart.symm v=obs.symm y:=by
      simpa only [material,FixedGaussianMaterial.chart,matched] using back
    rw [←touch,material.chart.right_inv (material.target (inMaterial hv))]
  refine ⟨live,inBody,?_,v,hv,?_⟩
  · have germ:=(material.extension.observed_germ obs visible live inBody).symm
    change material.extension.phase ∘ (obs.symm:Model→M) =ᶠ[𝓝 z]
      fun y=>material.frequency (material.chart (obs.symm y)-material.center) at germ
    simpa only [material,FixedGaussianMaterial.chart,matched,ge,cov,frequency] using germ
  · rw [←chartAt]
    simpa only [material,FixedGaussianMaterial.chart,source,own] using ownerJump

theorem ReachedGaussianPartition.charged_buffered_closed_ball_letter [DecidableEq L]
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
    (z:Model) (inBall:z∈Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)) :
    let obs:=site.chart o
    let material:=src a
    obs.symm z∈material.chart.source ∧ material.chart (obs.symm z)∈material.body ∧
      material.extension.phase ∘ (obs.symm:Model→M) =ᶠ[𝓝 z]
        fun y=>(geometry a).2.2 ((site.chart (geometry a).1) (obs.symm y)-(geometry a).2.1) := by
  have anchor:=E₀.charged_buffered_closed_ball_support_anchor R phase wave cover src geometry room layout
    w bumps wide δ A hA compare carried origins b o idx collar mesh a hit liveCell observation z inBall
  exact ⟨anchor.1,anchor.2.1,anchor.2.2.1⟩

/-- One actual palette letter supplies an open observer domain for the full
solving ball. Its image lies in that letter's original elected Haar room. -/
theorem ReachedGaussianPartition.charged_buffered_grid_material_domain [DecidableEq L]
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
    (observation:2*materialGridRadius n b≤site.atlas.radius) :
    let ob:=site.chart o
    let i:=room a
    let own:=site.chart (owner i.val)
    let back:Model→Model:=(own:M→Model) ∘ (ob.symm:Model→M)
    let Z:=Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)
    ∃ O:Set Model, IsOpen O ∧ Z⊆O ∧ O⊆ob.target∩(ob.symm:Model→M) ⁻¹' own.source ∧
      MapsTo back O (R i.val).active ∧ MapsTo back O (R i.val).packet.window ∧
      MapsTo back O (R i.val).normal.domain ∧ ∀z∈Z,ob.symm z∈site.window (owner i.val) := by
  intro ob i own back Z
  let V:=ob.target∩(ob.symm:Model→M) ⁻¹' own.source
  let O:=V∩back ⁻¹' (R i.val).active
  have hv:IsOpen V:=ob.isOpen_inter_preimage_symm own.open_source
  have smooth:ContDiffOn ℝ ∞ back V:=maximalTransition_contDiffOn
    (original_mixed_chart_maximal (site:=site) _) (original_mixed_chart_maximal (site:=site) _)
  have reach (z:Model) (hz:z∈Z) : z∈O := by
    have seen:=physicalGrid_closedBall_observed site origins b o idx liveCell observation hz
    have visible:z∈ob.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
    obtain ⟨ins,body,_⟩:=E₀.charged_buffered_closed_ball_letter R phase wave cover src geometry room layout
      w bumps wide δ A hA compare carried origins b o idx collar mesh a hit liveCell observation z hz
    obtain ⟨source,full,_⟩:=layout.2 a
    have sourceAt:ob.symm z∈own.source:=by
      simpa only [FixedGaussianMaterial.chart,source,i,own] using ins
    have mapped:back z∈Metric.closedBall (R i.val).center (E₀.width i.val):=by
      simpa only [FixedGaussianMaterial.chart,source,full,i,own,back,Function.comp_apply] using body
    exact ⟨⟨visible,sourceAt⟩,((E₀.buffer i.val).2 mapped).1⟩
  have within:MapsTo back O (R i.val).active:=fun _ hz=>hz.2
  refine ⟨O,smooth.continuousOn.isOpen_inter_preimage hv Metric.isOpen_ball,(fun z hz=>reach z hz),
    inter_subset_left,within,(fun z hz=>(R i.val).subset (within hz)),(fun z hz=>
    (R i.val).packet.inDomain ((R i.val).subset (within hz))),?_⟩
  intro z hz
  have h:=reach z hz
  have sourceAt:ob.symm z∈own.source:=h.1.2
  have wh:own.symm (back z)∈site.window (owner i.val):=
    (interior_subset ((R i.val).source (subset_closure (within h)))).2
  simpa only [back,Function.comp_apply,own.left_inv sourceAt] using wh

#print axioms ReachedGaussianPartition.charged_buffered_grid_material_domain

theorem ReachedGaussianPartition.charged_buffered_closed_ball_lattice_distance [DecidableEq L]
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
    (radius:ℝ) (bodyRadius:cover.body a⊆closedBall (src a).center radius) :
    _root_.Dist.dist ((src a).chart ((site.chart o).symm z)) (src a).center≤
      A*((2*(n+1:ℝ))*(b:ℝ))+radius := by
  have paid:=E₀.charged_buffered_closed_ball_support_anchor R phase wave cover src geometry room layout
    w bumps wide δ A hA compare carried origins b o idx collar mesh a hit liveCell observation z inBall
  obtain ⟨u,hu,close⟩:=paid.2.2.2
  exact (dist_triangle _ u _).trans (add_le_add close (Metric.mem_closedBall.mp (bodyRadius hu)))

/-- The original material phase on the full solving ball has the same center
covector and the derivative prices of its elected chart on every active letter. -/
theorem ReachedGaussianPartition.charged_closed_ball_phase_jets [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels)
    (other:(ℕ⊕ℕ)→M→ℝ) (waves:(ℕ⊕ℕ)→ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other) waves) U)
    (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (named:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ)) (degree N:ℕ) (m:(ℕ⊕ℕ)→₀ℤ)
    (liveCell:(physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation:2*materialGridRadius n b≤site.atlas.radius)
    (value:ℝ) (bounded:∀a,‖(geometry a).2.2‖≤value) :
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) waves
    let obs:=site.chart o
    let O:=nativeGridPaletteWindow site origins b o idx
    let palette:=fourierCellPrimaryPalette installed U cover o O
    let c:=nativeGridCenter (origins o) b idx
    let T:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let ξ:=fun z=>chargedObservedFrequency site.chart geometry other obs z
    m∈integerPrimaryWords palette degree → ∀l∈m.support,
      ContDiffOn ℝ ∞ (installed.phase o l) obs.target ∧ ∀z∈Metric.closedBall c (materialGridRadius n b),
        fderiv ℝ (installed.phase o l) z=ξ z l ∧
        ∀k,1≤k→k≤N+1→‖iteratedFDeriv ℝ k (installed.phase o l) z‖≤value*T^k := by
  classical
  intro installed obs O palette c T ξ admissible l hl
  have alphabet:∀a, cover.primary a=Sum.inl a.val:=by
    intro a
    by_contra different
    rcases cover.label a with pos|neg
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans pos)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans neg)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
  have listed:= (integerPrimaryWords_support_mass admissible).1 hl
  change l∈((Finset.univ : Finset (Fin U.weight.count)).filter (fun a=>
    ∃y∈O,obs.symm y∈(installed.chart (cover.source a)).symm '' cover.body a)).image cover.primary at listed
  obtain ⟨a,ha,eqn⟩:=Finset.mem_image.mp listed
  rw [alphabet] at eqn
  subst l
  have phaseSmooth:ContDiffOn ℝ ∞ (installed.phase o (.inl a.val)) obs.target :=by
    intro z hz
    change ContDiffWithinAt ℝ ∞ (chargedPhaseRegister src other (.inl a.val) ∘ (obs.symm:Model→M)) obs.target z
    simp only [chargedPhaseRegister,dif_pos a.isLt]
    exact ((((src a).extension.smooth _).comp z (contMDiffAt_symm_of_mem_maximalAtlas
      (original_mixed_chart_maximal (site:=site) o) hz)).contDiffAt).contDiffWithinAt
  refine ⟨phaseSmooth,?_⟩
  intro z hz
  have seen: z∈site.obs o:=physicalGrid_closedBall_observed site origins b o idx liveCell observation hz
  have visible : z∈obs.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
  obtain ⟨inSource,inBody,germ⟩:=E₀.charged_buffered_closed_ball_letter R (chargedPhaseRegister src other)
    waves cover src geometry room layout w bumps wide δ A hA compare carried origins b o idx collar mesh
    a (Finset.mem_filter.mp ha).2 liveCell observation z hz
  let own:=site.chart (geometry a).1
  let g:Model→Model:=(own:M→Model) ∘ (obs.symm:Model→M)
  have good:obs.symm z∈own.source:=by
    simpa only [FixedGaussianMaterial.chart,(layout.1 a).2.1,(layout.1 a).1,own] using inSource
  have opened:=obs.isOpen_inter_preimage_symm own.open_source
  have smooth:ContDiffOn ℝ ∞ g (obs.target∩(obs.symm:Model→M) ⁻¹' own.source):=
    maximalTransition_contDiffOn (original_mixed_chart_maximal (site:=site) _) (original_mixed_chart_maximal (site:=site) _)
  have diff:=(smooth.contDiffAt (opened.mem_nhds ⟨visible,good⟩)).differentiableAt (by simp)
  have char:installed.phase o (.inl a.val)=ᶠ[𝓝 z]
      fun y=>(geometry a).2.2 (own (obs.symm y)-(geometry a).2.1):=by
    change chargedPhaseRegister src other (.inl a.val) ∘ (obs.symm:Model→M) =ᶠ[𝓝 z] _
    simpa only [chargedPhaseRegister,dif_pos a.isLt,own] using germ
  have grad:=char.fderiv_eq.trans (((geometry a).2.2).hasFDerivAt.comp z
    (diff.hasFDerivAt.sub_const (geometry a).2.1)).fderiv
  refine ⟨by simpa only [ξ,chargedObservedFrequency,dif_pos a.isLt,g,own] using grad,?_⟩
  have active: obs.symm z∈(src a).chart.symm '' (src a).body:=
    ⟨(src a).chart (obs.symm z),inBody,(src a).chart.left_inv inSource⟩
  have price:=layout.1.phase_price_of_source_body other a o z seen active N
  intro k positive allowed
  exact (price.2 k positive allowed).trans (mul_le_mul_of_nonneg_right (bounded a)
    (pow_nonneg (zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N).1) _))

/-- The complete second derivative under an actual change of native chart.
The second summand is tangent to the image of the map. -/
private theorem material_chart_second_rule
    (F:M→CriticalEmbedding.E (criticalDim n))
    (reg:ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (ob own:OpenPartialHomeomorph M Model)
    (hb:ob∈IsManifold.maximalAtlas IM ∞ M) (ho:own∈IsManifold.maximalAtlas IM ∞ M)
    (z:Model) (hz:z∈ob.target) (hx:ob.symm z∈own.source) :
    let f:=F ∘ (ob.symm:Model→M)
    let g:=F ∘ (own.symm:Model→M)
    let back:Model→Model:=(own:M→Model) ∘ (ob.symm:Model→M)
    let A:=fderiv ℝ back z
    fderiv ℝ f z=(fderiv ℝ g (back z)).comp A ∧
    ∀ u v:Model, fderiv ℝ (fderiv ℝ f) z u v=
      fderiv ℝ g (back z) (fderiv ℝ (fderiv ℝ back) z u v)+
      fderiv ℝ (fderiv ℝ g) (back z) (A u) (A v) := by
  intro f g back A
  let O:=ob.target∩(ob.symm:Model→M) ⁻¹' own.source
  have op:IsOpen O:=ob.isOpen_inter_preimage_symm own.open_source
  have atZ:z∈O:=⟨hz,hx⟩
  have sg:ContDiffOn ℝ ∞ g own.target:=(reg.comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas ho)).contDiffOn
  have sb:ContDiffOn ℝ ∞ back O:=maximalTransition_contDiffOn ho hb
  have backIn:MapsTo back O own.target:=fun _ hy=>own.map_source hy.2
  have agree:EqOn f (g ∘ back) O:=by
    intro y hy
    change F (ob.symm y)=F (own.symm (own (ob.symm y)))
    rw [own.left_inv hy.2]
  have df:EqOn (fderiv ℝ f) (fun y=>(fderiv ℝ g (back y)).comp (fderiv ℝ back y)) O:=by
    intro y hy
    have inTarget:=own.open_target.mem_nhds (backIn hy)
    have dg:=(sg.contDiffAt inTarget).differentiableAt (by simp)
    have db:=(sb.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
    exact ((agree.eventuallyEq_of_mem (op.mem_nhds hy)).fderiv_eq).trans (fderiv_comp y dg db)
  have dg:=((sg.fderiv_of_isOpen own.open_target (m:=∞) (by simp)).contDiffAt
    (own.open_target.mem_nhds (backIn atZ))).differentiableAt (by simp)
  have db:=((sb.fderiv_of_isOpen op (m:=∞) (by simp)).contDiffAt
    (op.mem_nhds atZ)).differentiableAt (by simp)
  have chain:=(dg.hasFDerivAt.comp z ((sb.contDiffAt (op.mem_nhds atZ)).differentiableAt
    (by simp)).hasFDerivAt).clm_comp db.hasFDerivAt
  refine ⟨df atZ,?_⟩
  intro u v
  exact congrArg (fun K:Model→L[ℝ]Model→L[ℝ]CriticalEmbedding.E (criticalDim n)=>K u v)
    (((df.eventuallyEq_of_mem (op.mem_nhds atZ)).fderiv_eq).trans chain.fderiv)

/-- At the same physical point the vertical acceleration of the transition
drops out of the normal projection. The two tangent slots use its actual
derivative. -/
theorem material_chart_normal_second
    (F:M→CriticalEmbedding.E (criticalDim n))
    (reg:ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (ob own:OpenPartialHomeomorph M Model)
    (hb:ob∈IsManifold.maximalAtlas IM ∞ M) (ho:own∈IsManifold.maximalAtlas IM ∞ M)
    (z:Model) (hz:z∈ob.target) (hx:ob.symm z∈own.source) :
    let f:=F ∘ (ob.symm:Model→M)
    let g:=F ∘ (own.symm:Model→M)
    let back:Model→Model:=(own:M→Model) ∘ (ob.symm:Model→M)
    let A:=fderiv ℝ back z
    firstJetNormal (fderiv ℝ f z)=firstJetNormal (fderiv ℝ g (back z)) ∧
    ∀ u v:Model,nativeSecondFormArray f z u v=nativeSecondFormArray g (back z) (A u) (A v) := by
  intro f g back A
  have forward:=material_chart_second_rule F reg ob own hb ho z hz hx
  have reverse:=material_chart_second_rule F reg own ob ho hb (back z) (own.map_source hx)
    (show own.symm (back z)∈ob.source by
      rw [show own.symm (back z)=ob.symm z from own.left_inv hx]
      exact ob.map_target hz)
  let inv:Model→Model:=(ob:M→Model) ∘ (own.symm:Model→M)
  have center:inv (back z)=z:=by
    change ob (own.symm (own (ob.symm z)))=z
    rw [own.left_inv hx,ob.right_inv hz]
  have rwBack:fderiv ℝ g (back z)=(fderiv ℝ f z).comp (fderiv ℝ inv (back z)):=by
    simpa only [center] using (show fderiv ℝ g (back z)=
      (fderiv ℝ f (inv (back z))).comp (fderiv ℝ inv (back z)) from reverse.1)
  have rwF:fderiv ℝ f z=(fderiv ℝ g (back z)).comp A:=forward.1
  have ranges:(fderiv ℝ f z).range=(fderiv ℝ g (back z)).range:=by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      exact ⟨A a,(congrArg (fun K:Model→L[ℝ]CriticalEmbedding.E (criticalDim n)=>K a) rwF).symm⟩
    · rintro _ ⟨a,rfl⟩
      exact ⟨fderiv ℝ inv (back z) a,
        (congrArg (fun K:Model→L[ℝ]CriticalEmbedding.E (criticalDim n)=>K a) rwBack).symm⟩
  have normal:firstJetNormal (fderiv ℝ f z)=firstJetNormal (fderiv ℝ g (back z)):=by
    unfold firstJetNormal
    rw [ranges]
  refine ⟨normal,?_⟩
  intro u v
  change (firstJetNormal (fderiv ℝ f z)).starProjection (fderiv ℝ (fderiv ℝ f) z u v)=_
  rw [normal,forward.2 u v,map_add]
  have tangent (a:Model):
      (firstJetNormal (fderiv ℝ g (back z))).starProjection (fderiv ℝ g (back z) a)=0:=by
    change ((fderiv ℝ g (back z)).range)ᗮ.starProjection _=_
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr (show fderiv ℝ g (back z) a∈
        (fderiv ℝ g (back z)).range from ⟨a,rfl⟩),sub_self]
  rw [tangent,zero_add]

/-- At a common material point both full normal frames span the normal to
the same immersion. Consequently their stresses have the same kernel after
transport of both tensor slots, even if the two chosen frames differ. -/
theorem material_normal_row_kernel_at_common_point
    {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {h:ℕ} (F:M→CriticalEmbedding.E (criticalDim n))
    (reg:ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F) (σ:ℝ)
    (ob own:OpenPartialHomeomorph M Model)
    (hb:ob∈IsManifold.maximalAtlas IM ∞ M) (ho:own∈IsManifold.maximalAtlas IM ∞ M)
    (B:NormalMeanChart H h F ob σ) (C:NormalMeanChart H h F own σ)
    (z:Model) (inB:z∈B.domain) (xOwn:ob.symm z∈own.source)
    (inC:own (ob.symm z)∈C.domain)
    (dim:finrank ℝ (CriticalEmbedding.E (criticalDim n))=finrank ℝ Model+finrank ℝ (CriticalEmbedding.E h))
    (imm:Injective (fderiv ℝ (F ∘ (ob.symm:Model→M)) z)) :
    let back:Model→Model:=(own:M→Model) ∘ (ob.symm:Model→M)
    let t:=back z
    let transfer:=meanObserverStressMap B.stress C.stress (fderiv ℝ back z)
    (B.frame z).range=(C.frame t).range ∧
    (∀ a b:CriticalEmbedding.E h,B.frame z a=C.frame t b →
      (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) a).comp (B.row z)=
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) b).comp (C.row t)).comp transfer) ∧
    ∀ Q:H,Q∈(B.row z).ker ↔ transfer Q∈(C.row t).ker := by
  intro back t transfer
  let f:=F ∘ (ob.symm:Model→M)
  let g:=F ∘ (own.symm:Model→M)
  let N:=firstJetNormal (fderiv ℝ f z)
  have form:=material_chart_normal_second F reg ob own hb ho z (B.inside inB) xOwn
  have sameN:N=firstJetNormal (fderiv ℝ g t):=form.1
  have nd:finrank ℝ N=finrank ℝ (CriticalEmbedding.E h):=by
    have sum:=(fderiv ℝ f z).range.finrank_add_finrank_orthogonal
    change finrank ℝ (fderiv ℝ f z).range + finrank ℝ N=finrank ℝ (CriticalEmbedding.E (criticalDim n)) at sum
    rw [LinearMap.finrank_range_of_inj (f:=(fderiv ℝ f z).toLinearMap) imm,dim] at sum
    exact Nat.add_left_cancel sum
  have imageB:(B.frame z).range=N:=by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨a,rfl⟩
      exact B.normal z inB a
    · exact (nd.trans (LinearMap.finrank_range_of_inj (f:=(B.frame z).toLinearMap)
        (physical_mean_frame_injective (N:=B) (hy:=inB))).symm).le
  have imageC:(C.frame t).range=N:=by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨b,rfl⟩
      rw [sameN]
      exact C.normal t inC b
    · exact (nd.trans (LinearMap.finrank_range_of_inj (f:=(C.frame t).toLinearMap)
        (physical_mean_frame_injective (N:=C) (hy:=inC))).symm).le
  have image: (B.frame z).range=(C.frame t).range:=imageB.trans imageC.symm
  have reads (a b:CriticalEmbedding.E h) (agree:B.frame z a=C.frame t b):
      (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) a).comp (B.row z)=
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) b).comp (C.row t)).comp transfer:=by
    apply mean_stress_read_ext B.stress
    intro u v
    dsimp only [ContinuousLinearMap.comp_apply,transfer]
    rw [mean_observer_stress_product,B.shape z inB u v,C.shape t inC]
    change inner ℝ a (σ⁻¹ • (B.frame z).adjoint (nativeSecondFormArray f z u v))=
      inner ℝ b (σ⁻¹ • (C.frame t).adjoint (nativeSecondFormArray g t (fderiv ℝ back z u) (fderiv ℝ back z v)))
    rw [real_inner_smul_right,real_inner_smul_right,(B.frame z).adjoint_inner_right,
      (C.frame t).adjoint_inner_right,agree,form.2 u v]
  refine ⟨image,reads,?_⟩
  intro Q
  change B.row z Q=0 ↔ C.row t (transfer Q)=0
  constructor
  · intro zeroB
    apply ext_inner_left ℝ
    intro b
    obtain ⟨a,ha⟩:C.frame t b∈(B.frame z).range:=image.ge ⟨b,rfl⟩
    have val:=congrArg (fun L:StrongDual ℝ H=>L Q) (reads a b ha)
    change inner ℝ a (B.row z Q)=inner ℝ b (C.row t (transfer Q)) at val
    simpa only [zeroB,inner_zero_right] using val.symm
  · intro zeroC
    apply ext_inner_left ℝ
    intro a
    obtain ⟨b,hb'⟩:B.frame z a∈(C.frame t).range:=image.le ⟨a,rfl⟩
    have val:=congrArg (fun L:StrongDual ℝ H=>L Q) (reads a b hb'.symm)
    change inner ℝ a (B.row z Q)=inner ℝ b (C.row t (transfer Q)) at val
    simpa only [zeroC,inner_zero_right] using val


/-- Simultaneous transport of the stress and both covector arguments of the
actual pencil. The entries are tested on the entire symmetric square. -/
theorem material_mixed_covector_at_common_point
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (obs own : H ≃ₗ[ℝ] SymmetricSquare Model) (back : Model →L[ℝ] Model)
    (ξ β : StrongDual ℝ Model) :
    (mixedStressCovector own ξ β).comp (meanObserverStressMap obs own back) =
      mixedStressCovector obs (ξ.comp back) (β.comp back) := by
  apply mean_stress_read_ext obs
  intro u v
  rw [ContinuousLinearMap.comp_apply, mean_observer_stress_product]
  simp only [mixedStressCovector_apply, LinearEquiv.apply_symm_apply,
    contractionKernelCovectorEval_apply, contractionKernelQuotientMap_product,
    ContinuousLinearMap.comp_apply, map_smul, map_add, smul_eq_mul]

/-- The registered determinant is unchanged when the same kernel rows
and the full dual basis are expressed through the actual chart derivative. -/
theorem material_registered_pencil_transported
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {J : Type*} [Fintype J] [DecidableEq J]
    (obs own : H ≃ₗ[ℝ] SymmetricSquare Model) (back : Model →L[ℝ] Model)
    (β : J → StrongDual ℝ Model) (rows : J → H) (ξ : StrongDual ℝ Model) :
    nativeRegisteredPencilMatrix own β (fun i ↦ meanObserverStressMap obs own back (rows i)) ξ =
      nativeRegisteredPencilMatrix obs (fun l ↦ (β l).comp back) rows (ξ.comp back) := by
  ext i l
  exact DFunLike.congr_fun (material_mixed_covector_at_common_point obs own back ξ (β l)) (rows i)

/- Build the carrier on the full lattice ball using its selected real covectors.
The center logarithmic derivative agrees exactly with the nominal signed sum.
The determinant is tested on the chosen physical row and its kernel basis. -/
/-- The signed relation uses the original wavelength of every surviving
letter. Bounding the perturbation at every retained node therefore costs
the integer word's total absolute multiplicity. -/
theorem material_word_reference_difference {Key:Type*} [DecidableEq Key]
    (m:Key→₀ℤ) (degree:ℕ) (weight:ℝ) (wavelength:Key→ℝ)
    (frozen reference:Key→StrongDual ℝ Model) (osc:ℝ)
    (positive:0<weight) (fastest:∀l∈m.support,weight≤wavelength l)
    (mass:(∑l∈m.support,|(m l:ℝ)|)≤degree) (nonnegative:0≤osc)
    (move:∀l∈m.support,‖frozen l-reference l‖≤osc) :
    ‖(∑l∈m.support,((m l:ℝ)*(weight/wavelength l)) • frozen l)-
       (∑l∈m.support,((m l:ℝ)*(weight/wavelength l)) • reference l)‖≤degree*osc := by
  rw [←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    ∑l∈m.support,‖((m l:ℝ)*(weight/wavelength l)) • frozen l-
        ((m l:ℝ)*(weight/wavelength l)) • reference l‖ ≤ ∑l∈m.support,|(m l:ℝ)| * osc:=by
      apply Finset.sum_le_sum
      intro l hl
      have pos:=positive.trans_le (fastest l hl)
      have ratio:weight/wavelength l≤1:=(div_le_one pos).mpr (fastest l hl)
      rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg positive.le pos.le)]
      exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) ratio) (move l hl) (norm_nonneg _) (abs_nonneg _)
    _=(∑l∈m.support,|(m l:ℝ)|)*osc:=(Finset.sum_mul ..).symm
    _≤_:=(mul_le_mul_of_nonneg_right mass nonnegative)

/-- Read the determinant on the continued ordinary sheet at the common reference point,
while the actual registered phases keep their original, frozen material centers. -/
theorem ReachedGaussianPartition.charged_material_grid_source_at_reference {q₁:ℕ} {F₁ BIdx:Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [Fintype BIdx] [DecidableEq BIdx] [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels)
    (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) (d:ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other)
      (chargedWaveRegister U.weight.count d later)) U)
    (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (named:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ)) (degree N:ℕ) (m:(ℕ⊕ℕ)→₀ℤ)
    (liveCell:(physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation:2*materialGridRadius n b≤site.atlas.radius)
    (value:ℝ) (valueNonnegative:0≤value) (bounded:∀a,‖(geometry a).2.2‖≤value)
    (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₁)
    (rates:MixedInverseRates) (cost:MaterialGridKernelCosts) (orderPositive:1≤N)
    (exponent Δ:ℝ) (domain:Set Model) (frame:Model→CriticalEmbedding.E q₁→L[ℝ] Target)
    (strength:Model→CriticalEmbedding.E q₁→L[ℝ] CriticalEmbedding.E q₁) :
    let waves:=chargedWaveRegister U.weight.count d later
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) waves
    let obs:=site.chart o
    let palette:=fourierCellPrimaryPalette installed U cover o (nativeGridPaletteWindow site origins b o idx)
    let c:=nativeGridCenter (origins o) b idx
    let rad:=materialGridRadius n b
    let ball:=Metric.closedBall c rad
    let T:ℝ:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let weight:=site.amplitude^exponent
    let ell:=Real.sqrt weight
    let map₀:=site.G ∘ (obs.symm:Model→M)
    let row:=physicalMaterialShapeRow tensor site.slope map₀ frame strength c
    let ξ:=chargedObservedFrequency site.chart geometry other obs c
    let nominal:=∑l∈m.support,((m l:ℝ)*(weight/waves l)) • ξ l
    m∈integerPrimaryWords palette degree →
    IsOpen domain → ball⊆domain → domain⊆obs.target →
    ell≤1 → ell≤Δ → weight≤d^2 →
    value*T≤rates.phase → value*T^2≤cost.hessian → value*T^(N+1)≤rates.phaseJet →
    (degree:ℝ)*(value*T)+1≤cost.angles →
    ‖nominal‖≤(degree:ℝ)*(value*T) ∧
    ∀(reference:StrongDual ℝ Model), ‖reference‖≤(degree:ℝ)*(value*T) →
    ‖nominal-reference‖≤(cost.spectralFraction tensor dual basis rates:ℝ)*Δ →
    ∀e:row.ker ≃ₗᵢ[ℝ] F₁, 2*Δ≤|(materialGridCenterMatrix tensor dual basis row e reference).det| →
    (∀z∈ball,(∑l:Fin q₁,‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow site.slope map₀ (physicalShapeColumns frame strength l)) z‖)≤cost.rowSlope) →
    PhysicalSourceRowGeometry tensor site.slope map₀ frame strength domain ball ell (Δ/2) N rates.immersion
      rates.position (2*(rates.shapeJet:ℝ)) rates.rightInverse rates.frame rates.strength →
    (materialGridCenterCarrier installed o m exponent c=Complex.ofRealCLM.comp nominal) ∧
      ∃source:MaterialGridCarrierSource installed tensor dual basis rates cost N o m c rad exponent Δ,
        source.nominal=reference ∧ source.frame=frame ∧ source.strength=strength ∧
          source.domain=domain ∧ HEq source.referenceBasis e := by
  classical
  intro waves installed obs palette c rad ball T weight ell map₀ row ξ nominal admitted opened inside target
    small fits chosenBand first second higher angles
  have alphabet:∀a, cover.primary a=Sum.inl a.val:=by
    intro a
    by_contra different
    rcases cover.label a with pos|neg
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans pos)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans neg)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
  have fastest(l:ℕ⊕ℕ)(hl:l∈m.support):weight≤waves l:=by
    have listed:= (integerPrimaryWords_support_mass admitted).1 hl
    change l∈((Finset.univ : Finset (Fin U.weight.count)).filter (fun a=>
      ∃y∈nativeGridPaletteWindow site origins b o idx,obs.symm y∈(installed.chart (cover.source a)).symm '' cover.body a)).image cover.primary at listed
    obtain ⟨a,ha,eqn⟩:=Finset.mem_image.mp listed
    rw [alphabet] at eqn
    subst l
    simpa only [waves,chargedWaveRegister,if_pos a.isLt] using chosenBand
  have jets:=E₀.charged_closed_ball_phase_jets R src geometry room other waves cover layout named w bumps wide
    δ A hA compare carried origins b o idx collar mesh degree N m liveCell observation value bounded admitted
  have center:c∈ball:=Metric.mem_closedBall_self (materialGridRadius_pos n b).le
  have one:1≤T:=(site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N).1
  have nonnegativeT:0≤T:=zero_le_one.trans one
  have posWeight:0<weight:=Real.rpow_pos_of_pos site.positive _
  have firstJet (l:ℕ⊕ℕ) (hl:l∈m.support) (z:Model) (hz:z∈ball) :
      ‖fderiv ℝ (installed.phase o l) z‖≤value*T:=by
    have bound:=((jets l hl).2 z hz).2 1 le_rfl (by omega)
    simpa only [norm_iteratedFDeriv_one,pow_one] using bound
  have carrier:=materialGridCenterCarrier_eq installed o m exponent c fastest (fun l hl=>
    (((jets l hl).1.contDiffAt (obs.open_target.mem_nhds (target (inside center)))).of_le (by simp)))
  have identity:materialGridCenterCarrier installed o m exponent c=Complex.ofRealCLM.comp nominal:=by
    rw [carrier]
    apply congrArg (fun a:StrongDual ℝ Model=>Complex.ofRealCLM.comp a)
    apply Finset.sum_congr rfl
    intro l hl
    exact congrArg (fun v:StrongDual ℝ Model=>((m l:ℝ)*(weight/waves l)) • v) ((jets l hl).2 c center).1
  have normNominal:‖nominal‖≤(degree:ℝ)*(value*T):=by
    apply (norm_sum_le _ _).trans
    calc
      ∑l∈m.support,‖((m l:ℝ)*(weight/waves l)) • ξ l‖ ≤ ∑l∈m.support,|(m l:ℝ)| * (value*T):=by
        apply Finset.sum_le_sum
        intro l hl
        have positive:=posWeight.trans_le (fastest l hl)
        have ratio:=((div_le_one positive).mpr (fastest l hl))
        have cov:‖ξ l‖≤value*T:=by rw [←((jets l hl).2 c center).1];exact firstJet l hl c center
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg posWeight.le positive.le)]
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) ratio) cov (norm_nonneg _) (abs_nonneg _)
      _=(∑l∈m.support,|(m l:ℝ)|)*(value*T):=(Finset.sum_mul ..).symm
      _≤_:=mul_le_mul_of_nonneg_right (integerPrimaryWords_support_mass admitted).2
        (mul_nonneg valueNonnegative nonnegativeT)
  refine ⟨normNominal,?_⟩
  intro reference refNorm paidMove e gap rowFee sourceGeometry
  have complexBound (v:StrongDual ℝ Model):‖Complex.ofRealCLM.comp v‖≤‖v‖:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    simpa only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real] using v.le_opNorm z
  refine ⟨identity,⟨{
    domain:=domain,openDomain:=opened,readingDomain:=inside,frame:=frame,strength:=strength,
    referenceBasis:=e,nominal:=reference,angleBound:=(add_le_add_right ((complexBound _).trans refNorm) 1).trans angles,
    centerCost:=?_,spectrum:=gap,fastest:=fastest,
    phaseSmooth:=fun l hl=>(jets l hl).1.mono target,
    phaseFirst:=fun z hz l hl=>(firstJet l hl z hz).trans first,
    hessian:=?_,phaseJets:=?_,rowSlope:=rowFee,material:=sourceGeometry },rfl,rfl,rfl,rfl,HEq.rfl⟩⟩
  · rw [identity,dist_eq_norm]
    have eqn:Complex.ofRealCLM.comp nominal-Complex.ofRealCLM.comp reference=Complex.ofRealCLM.comp (nominal-reference):=by
      ext z
      exact (map_sub Complex.ofRealCLM (nominal z) (reference z)).symm
    rw [eqn]
    exact (complexBound _).trans paidMove
  · intro z hz l hl
    exact (((jets l hl).2 z hz).2 2 (by omega) (by omega)).trans second
  · intro k pos leN z hz l hl
    have cap:‖iteratedFDeriv ℝ (k+1) (installed.phase o l) z‖≤value*T^(N+1):=
      (((jets l hl).2 z hz).2 (k+1) (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by omega)) valueNonnegative)
    have width:ell^k≤Δ:=(by simpa only [pow_one] using pow_le_pow_of_le_one (Real.sqrt_nonneg _) small pos : ell^k≤ell).trans fits
    exact (mul_le_mul width (cap.trans higher) (norm_nonneg _) ((Real.sqrt_nonneg _).trans fits)).trans_eq
      (mul_comm Δ _)


/-- A registered primary index keeps its own wavelength. Later indices
continue to use the supplied register. -/
def chargedWavelengthRegister {k:ℕ} (primary:Fin k→ℝ) (later:(ℕ⊕ℕ)→ℝ) : (ℕ⊕ℕ)→ℝ
  | .inl j => if hj:j<k then primary ⟨j,hj⟩ else later (.inl j)
  | .inr j => later (.inr j)

def chargedBandAt {k:ℕ} (fine:Fin k→Bool) : ℕ⊕ℕ→Bool
  | .inl j => if hj:j<k then fine ⟨j,hj⟩ else false
  | .inr _ => false

/-- The fastest wavelength of a genuine word is determined on its
support. Both primal wavelengths stay attached to their original labels. -/
theorem charged_registered_word_band {site:MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (cover:MixedPrimaryCover site U)
    (named:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) (o:L) (O:Set Model)
    (degree:ℕ) (m:(ℕ⊕ℕ)→₀ℤ) (fine:Fin U.weight.count→Bool) (later:(ℕ⊕ℕ)→ℝ)
    {h e β:ℝ} (hp:0<h) (small:h≤1) (βnn:0≤β)
    (admitted:m∈integerPrimaryWords (fourierCellPrimaryPalette site U cover o O) degree) :
    let band:=chargedBandAt fine
    let exponent:=if ∃l∈m.support,band l=true then e+2*β else e
    let wave:=chargedWavelengthRegister (fun a=>if fine a then h^(e+2*β) else h^e) later
    (exponent=e ∨ exponent=e+2*β) ∧
      (∀a:Fin U.weight.count,wave (.inl a.val)=(if fine a then h^(e+2*β) else h^e)) ∧
      ∀l∈m.support,h^exponent≤wave l ∧ h^(2*β)≤|(m l:ℝ)*(h^exponent/wave l)| := by
  classical
  intro band exponent wave
  have expBand:exponent=e ∨ exponent=e+2*β:=by
    by_cases h:∃l∈m.support,band l=true
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  have atLabel (a:Fin U.weight.count):wave (.inl a.val)=(if fine a then h^(e+2*β) else h^e):=by
    simp only [wave,chargedWavelengthRegister,dif_pos a.isLt]
  refine ⟨expBand,atLabel,?_⟩
  have alphabet:∀a, cover.primary a=Sum.inl a.val:=by
    intro a
    by_contra different
    rcases cover.label a with pos|neg
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans pos)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans neg)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
  intro l hl
  have listed:=(integerPrimaryWords_support_mass admitted).1 hl
  change l∈((Finset.univ : Finset (Fin U.weight.count)).filter (fun a=>
    ∃y∈O,(site.chart o).symm y∈(site.chart (cover.source a)).symm '' cover.body a)).image cover.primary at listed
  obtain ⟨a,_,eqn⟩:=Finset.mem_image.mp listed
  rw [alphabet] at eqn
  subst l
  have bandRead:band (.inl a.val)=fine a:=by simp only [band,chargedBandAt,dif_pos a.isLt]
  have integral:1≤|(m (.inl a.val):ℝ)|:=by
    have nz:=Finsupp.mem_support_iff.mp hl
    rcases lt_or_gt_of_ne nz with neg|pos
    · rw [abs_of_neg (by exact_mod_cast neg)]
      exact_mod_cast (show 1≤ -(m (.inl a.val)) by omega)
    · rw [abs_of_pos (by exact_mod_cast pos)]
      exact_mod_cast (show 1≤m (.inl a.val) by omega)
  have fraction:=Real.rpow_le_one hp.le small (mul_nonneg (by norm_num:0≤(2:ℝ)) βnn)
  have equalCase (x:ℝ):h^x≤h^x ∧ h^(2*β)≤|(m (.inl a.val):ℝ)*(h^x/h^x)|:=by
    rw [div_self (Real.rpow_pos_of_pos hp x).ne',mul_one]
    exact ⟨le_rfl,fraction.trans integral⟩
  rw [atLabel]
  cases ha:fine a with
  | true =>
    have has:∃l∈m.support,band l=true:=⟨_,hl,bandRead.trans ha⟩
    simpa [exponent,has,ha] using equalCase (e+2*β)
  | false =>
    by_cases has:∃l∈m.support,band l=true
    · have ratio:h^(e+2*β)/h^e=h^(2*β):=by
        rw [Real.rpow_add hp]; field_simp [(Real.rpow_pos_of_pos hp e).ne']
      change h^exponent≤h^e ∧ h^(2*β)≤|(m (.inl a.val):ℝ)*(h^exponent/h^e)|
      dsimp only [exponent]
      rw [if_pos has,ratio,abs_mul,abs_of_nonneg (Real.rpow_nonneg hp.le _)]
      exact ⟨Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [βnn]),
        le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) integral⟩
    · simpa [exponent,has,ha] using equalCase e

#print axioms charged_registered_word_band

/-- The finite register of two actual band layouts has one wavelength per
label. Flattening the pair of finite layouts does not change either
physical width, including at coincident spatial lattice points. -/
theorem charged_wave_on_band_layouts (Labels:Fin 2→Type*) [∀t,Fintype (Labels t)]
    (d:Fin 2→ℝ) (later:(ℕ⊕ℕ)→ℝ) {h e β:ℝ}
    (width₀:(d 0)^2=h^e) (width₁:(d 1)^2=h^(e+2*β)) :
    let enum:=Fintype.equivFin (Σt:Fin 2,Labels t)
    let fine:=fun k:Fin (Fintype.card (Σt:Fin 2,Labels t))=>decide ((enum.symm k).1=1)
    let waves:=chargedWavelengthRegister (fun k=>(d (enum.symm k).1)^2) later
    waves=chargedWavelengthRegister (fun k=>if fine k then h^(e+2*β) else h^e) later ∧
      ∀(t:Fin 2) (p:Labels t),waves (.inl (enum ⟨t,p⟩).val)=(d t)^2 := by
  classical
  intro enum fine waves
  constructor
  · have same (k:Fin (Fintype.card (Σt:Fin 2,Labels t))) :
        (d (enum.symm k).1)^2=(if fine k then h^(e+2*β) else h^e):=by
      have casesAt:(enum.symm k).1=0 ∨ (enum.symm k).1=1:=by
        have ht:((enum.symm k).1).val<2:=((enum.symm k).1).isLt
        omega
      rcases casesAt with htag|htag
      · simpa [fine,htag] using width₀
      · simpa [fine,htag] using width₁
    exact congrArg (fun f=>chargedWavelengthRegister f later) (funext same)
  · intro t p
    simp only [waves,chargedWavelengthRegister,dif_pos (enum ⟨t,p⟩).isLt,enum.symm_apply_apply]

#print axioms charged_wave_on_band_layouts

/-- Exact carrier readout for separately registered physical wavelengths. -/
theorem ReachedGaussianPartition.charged_material_grid_source_with_wavelengths {q₁:ℕ} {F₁ BIdx:Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [Fintype BIdx] [DecidableEq BIdx] [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels)
    (other:(ℕ⊕ℕ)→M→ℝ) (waves:(ℕ⊕ℕ)→ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other)
      waves) U)
    (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (named:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ)) (degree N:ℕ) (m:(ℕ⊕ℕ)→₀ℤ)
    (liveCell:(physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation:2*materialGridRadius n b≤site.atlas.radius)
    (value:ℝ) (valueNonnegative:0≤value) (bounded:∀a,‖(geometry a).2.2‖≤value)
    (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₁)
    (rates:MixedInverseRates) (cost:MaterialGridKernelCosts) (orderPositive:1≤N)
    (exponent Δ:ℝ) (domain:Set Model) (frame:Model→CriticalEmbedding.E q₁→L[ℝ] Target)
    (strength:Model→CriticalEmbedding.E q₁→L[ℝ] CriticalEmbedding.E q₁) :
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) waves
    let obs:=site.chart o
    let palette:=fourierCellPrimaryPalette installed U cover o (nativeGridPaletteWindow site origins b o idx)
    let c:=nativeGridCenter (origins o) b idx
    let rad:=materialGridRadius n b
    let ball:=Metric.closedBall c rad
    let T:ℝ:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let weight:=site.amplitude^exponent
    let ell:=Real.sqrt weight
    let map₀:=site.G ∘ (obs.symm:Model→M)
    let row:=physicalMaterialShapeRow tensor site.slope map₀ frame strength c
    let ξ:=chargedObservedFrequency site.chart geometry other obs c
    let nominal:=∑l∈m.support,((m l:ℝ)*(weight/waves l)) • ξ l
    m∈integerPrimaryWords palette degree →
    IsOpen domain → ball⊆domain → domain⊆obs.target →
    ell≤1 → ell≤Δ → (∀l∈m.support,weight≤waves l) →
    value*T≤rates.phase → value*T^2≤cost.hessian → value*T^(N+1)≤rates.phaseJet →
    (degree:ℝ)*(value*T)+1≤cost.angles →
    ‖nominal‖≤(degree:ℝ)*(value*T) ∧
    ∀(reference:StrongDual ℝ Model), ‖reference‖≤(degree:ℝ)*(value*T) →
    ‖nominal-reference‖≤(cost.spectralFraction tensor dual basis rates:ℝ)*Δ →
    ∀e:row.ker ≃ₗᵢ[ℝ] F₁, 2*Δ≤|(materialGridCenterMatrix tensor dual basis row e reference).det| →
    (∀z∈ball,(∑l:Fin q₁,‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow site.slope map₀ (physicalShapeColumns frame strength l)) z‖)≤cost.rowSlope) →
    PhysicalSourceRowGeometry tensor site.slope map₀ frame strength domain ball ell (Δ/2) N rates.immersion
      rates.position (2*(rates.shapeJet:ℝ)) rates.rightInverse rates.frame rates.strength →
    (materialGridCenterCarrier installed o m exponent c=Complex.ofRealCLM.comp nominal) ∧
      ∃source:MaterialGridCarrierSource installed tensor dual basis rates cost N o m c rad exponent Δ,
        source.nominal=reference ∧ source.frame=frame ∧ source.strength=strength ∧
          source.domain=domain ∧ HEq source.referenceBasis e := by
  classical
  intro installed obs palette c rad ball T weight ell map₀ row ξ nominal admitted opened inside target
    small fits fastest first second higher angles
  have jets:=E₀.charged_closed_ball_phase_jets R src geometry room other waves cover layout named w bumps wide
    δ A hA compare carried origins b o idx collar mesh degree N m liveCell observation value bounded admitted
  have center:c∈ball:=Metric.mem_closedBall_self (materialGridRadius_pos n b).le
  have one:1≤T:=(site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N).1
  have nonnegativeT:0≤T:=zero_le_one.trans one
  have posWeight:0<weight:=Real.rpow_pos_of_pos site.positive _
  have firstJet (l:ℕ⊕ℕ) (hl:l∈m.support) (z:Model) (hz:z∈ball) :
      ‖fderiv ℝ (installed.phase o l) z‖≤value*T:=by
    have bound:=((jets l hl).2 z hz).2 1 le_rfl (by omega)
    simpa only [norm_iteratedFDeriv_one,pow_one] using bound
  have carrier:=materialGridCenterCarrier_eq installed o m exponent c fastest (fun l hl=>
    (((jets l hl).1.contDiffAt (obs.open_target.mem_nhds (target (inside center)))).of_le (by simp)))
  have identity:materialGridCenterCarrier installed o m exponent c=Complex.ofRealCLM.comp nominal:=by
    rw [carrier]
    apply congrArg (fun a:StrongDual ℝ Model=>Complex.ofRealCLM.comp a)
    apply Finset.sum_congr rfl
    intro l hl
    exact congrArg (fun v:StrongDual ℝ Model=>((m l:ℝ)*(weight/waves l)) • v) ((jets l hl).2 c center).1
  have normNominal:‖nominal‖≤(degree:ℝ)*(value*T):=by
    apply (norm_sum_le _ _).trans
    calc
      ∑l∈m.support,‖((m l:ℝ)*(weight/waves l)) • ξ l‖ ≤ ∑l∈m.support,|(m l:ℝ)| * (value*T):=by
        apply Finset.sum_le_sum
        intro l hl
        have positive:=posWeight.trans_le (fastest l hl)
        have ratio:=((div_le_one positive).mpr (fastest l hl))
        have cov:‖ξ l‖≤value*T:=by rw [←((jets l hl).2 c center).1];exact firstJet l hl c center
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg posWeight.le positive.le)]
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) ratio) cov (norm_nonneg _) (abs_nonneg _)
      _=(∑l∈m.support,|(m l:ℝ)|)*(value*T):=(Finset.sum_mul ..).symm
      _≤_:=mul_le_mul_of_nonneg_right (integerPrimaryWords_support_mass admitted).2
        (mul_nonneg valueNonnegative nonnegativeT)
  refine ⟨normNominal,?_⟩
  intro reference refNorm paidMove e gap rowFee sourceGeometry
  have complexBound (v:StrongDual ℝ Model):‖Complex.ofRealCLM.comp v‖≤‖v‖:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    simpa only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real] using v.le_opNorm z
  refine ⟨identity,⟨{
    domain:=domain,openDomain:=opened,readingDomain:=inside,frame:=frame,strength:=strength,
    referenceBasis:=e,nominal:=reference,angleBound:=(add_le_add_right ((complexBound _).trans refNorm) 1).trans angles,
    centerCost:=?_,spectrum:=gap,fastest:=fastest,
    phaseSmooth:=fun l hl=>(jets l hl).1.mono target,
    phaseFirst:=fun z hz l hl=>(firstJet l hl z hz).trans first,
    hessian:=?_,phaseJets:=?_,rowSlope:=rowFee,material:=sourceGeometry },rfl,rfl,rfl,rfl,HEq.rfl⟩⟩
  · rw [identity,dist_eq_norm]
    have eqn:Complex.ofRealCLM.comp nominal-Complex.ofRealCLM.comp reference=Complex.ofRealCLM.comp (nominal-reference):=by
      ext z
      exact (map_sub Complex.ofRealCLM (nominal z) (reference z)).symm
    rw [eqn]
    exact (complexBound _).trans paidMove
  · intro z hz l hl
    exact (((jets l hl).2 z hz).2 2 (by omega) (by omega)).trans second
  · intro k pos leN z hz l hl
    have cap:‖iteratedFDeriv ℝ (k+1) (installed.phase o l) z‖≤value*T^(N+1):=
      (((jets l hl).2 z hz).2 (k+1) (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by omega)) valueNonnegative)
    have width:ell^k≤Δ:=(by simpa only [pow_one] using pow_le_pow_of_le_one (Real.sqrt_nonneg _) small pos : ell^k≤ell).trans fits
    exact (mul_le_mul width (cap.trans higher) (norm_nonneg _) ((Real.sqrt_nonneg _).trans fits)).trans_eq
      (mul_comm Δ _)

end ChargedPhaseObservation
end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
