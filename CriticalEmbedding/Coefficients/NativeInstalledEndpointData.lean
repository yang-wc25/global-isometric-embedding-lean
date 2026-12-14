import CriticalEmbedding.Coefficients.NativeEmbeddedInitialMetric
import CriticalEmbedding.Coefficients.NativePolarAxisInstallation

/-!
# Physical cutoff and feedback tables of the installed endpoint

The transfer blocks determine the required number of positive position rows
before a terminal history is bought. Its actual map and scale then supply
the metric start and the feedback estimates at every choice of centers.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline Convergence Convergence.Smoothing Installation Correction.Phase1
open scoped ContDiff

universe u v

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The installed position rows through index G give both feedback arrays
through order N when G ≥ N+1. The Hessian at order j uses row j+1,
including the unweighted orders zero and one. -/
theorem native_feedback_hessian_of_position {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] {«ι» : Type v} [Fintype «ι»]
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → E n) (e : {r : ℝ // 0 < r})
    (F : M → E (criticalDim n)) (smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    {h ε : ℝ} (hunit : h ≤ 1) (hε : 0 ≤ ε) {N G : ℕ} (enough : N+1 ≤ G)
    (positiveRows : ∀ i, ∀ y ∈ A.observationSet c e i, ∀ j : ℕ, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition (F ∘ ((A.chart i).symm : E n → M)) (c i) e) y‖ ≤ 1/2) :
    FeedbackReferenceTables A c e F h ε N := by
  intro a w ha small hw hw1 i y hy j hj
  have unit : w*a^ε ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg ha.le _) hw1).trans
    (Real.rpow_le_one ha.le (small.trans hunit) hε)
  have factor : (w*a^ε)^(j-1) ≤ 1 := pow_le_one₀ (mul_nonneg hw.le (Real.rpow_nonneg ha.le _)) unit
  constructor
  · intro htwo
    rw [norm_iteratedFDeriv_fderiv,nativeReferenceMap_eq_centered_jet A c e F smooth i y hy (j+1) (Nat.succ_ne_zero j)]
    exact (mul_le_of_le_one_left (norm_nonneg _) factor).trans
      (positiveRows i y hy j ((Nat.le_succ 1).trans htwo) (hj.trans ((Nat.le_succ N).trans enough)))
  · change (w*a^ε)^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (fderiv ℝ
        (nativePosition (F ∘ ((A.chart i).symm : E n → M)) (c i) e))) y‖ ≤ _
    rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    apply (mul_le_of_le_one_left (norm_nonneg _) factor).trans
    exact positiveRows i y hy (j+1) (Nat.succ_pos j) ((Nat.succ_le_succ hj).trans enough)

#print axioms native_feedback_hessian_of_position

/-- Reindex the raw height without unfolding the terminal map. The
installation and every increment are retained under the equality. -/
private theorem native_installation_at_height
    {n a k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    {g : Reference.Draft.Metric n M} {F : M → E (criticalDim n)}
    {P : E (criticalDim n) →L[ℝ] E a} {raw wanted : M → E a} {L δ : ℝ}
    (same : raw = wanted) (I : FiniteInstallationTo g raw P F L δ) (length : I.K = k+2) :
    ∃ J : FiniteInstallationTo g wanted P F L δ, 2 ≤ J.K := by
  cases same
  exact ⟨I,(Nat.le_add_left 2 k).trans length.symm.le⟩

end CriticalEmbedding.Endpoint

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) endpointFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open Installation.FiniteInstallationFamily

local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
open scoped Manifold
open NativeStress
private abbrev endpointRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (endpointRawDecode (n := n) q) pulse

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physicalGraphₜ" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation:max "Th" t:arg => Tread B spray q t

variable {«D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

private abbrev endpointWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => endpointWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initialGraphₚ" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "graphValidₚ" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

local notation "ordinaryRatesₚ" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "graphStageₚ" => realize (n := n) innerData columns initialGraphₚ width ordinaryRatesₚ pulseWidth αp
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
local notation "carry" => realize_carries innerData columns initialGraphₚ width ordinaryRatesₚ pulseWidth αp graphValidₚ doors bCount
local notation "priorStateₚ" => graphStageₚ bCount
local notation "speed" => incomingPulseMark innerData columns initialGraphₚ priorStateₚ graphValidₚ carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (speed x))
local notation "pulseTableₚ" => Th time
local notation "paidColumnsₚ" => criticalHistoryColumns «D» h₇ columns
local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width ordinaryRatesₚ pulseWidth αp doors x))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => Subtype.val (speed x))
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  pulseTableₚ lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets
local notation "pre" => historyMap (n := n) innerData paidColumnsₚ physicalGraphₜ width ordinaryRatesₚ pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap pulseTableₚ H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength

variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}

open scoped NNReal

/-- The first measured block uses the prescribed output grade. The original
order request therefore includes the extra position row for the Hessian. -/
theorem ObservedQuarticBlockPrices.preordered_feedback_grade
    {blocks : PhysicalTransferBlocks atlas} {comparison velocity : ℕ → ℝ≥0}
    (book : ObservedQuarticBlockPrices blocks comparison velocity) (requestedJ : ℕ) :
    let need := physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)
    let j := max 1 (max requestedJ (need+1))
    let G := max (j+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
    quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0)+1 ≤ G := by
  intro need j G
  rw [(book.prices 1).1]
  change need+1 ≤ G
  have hj : need+1 ≤ j := (le_max_right requestedJ (need+1)).trans (le_max_right 1 _)
  exact (hj.trans (Nat.le_succ j)).trans (le_max_left _ _)

#print axioms ObservedQuarticBlockPrices.preordered_feedback_grade

section InstalledCutoff

variable {place width pulseWidth terminalWidth doors rawSmooth core copies}

/-- The installed correction on the chosen last map pays the physical cutoff at its actual slope. -/
theorem OriginalInstalledCorrectionAt.chartHistoryTensor_le
    {blocks : PhysicalTransferBlocks atlas} {analytic : ℕ → ℝ} {hα : ∀ j, 0 < analytic j}
    {guard : ℝ} {hg : 0 < guard}
    (receipt : OriginalInstalledCorrectionAt (atlas:=atlas) (hh:=hh) (place:=place)
      (seed:=seed) (q:=q) (spray:=spray) (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic)
      (hα:=hα) (guard:=guard) (hg:=hg)) :
    ∀ i, ∀ z ∈ tsupport (atlas.cutoff i), ‖chartHistoryTensor g αt Fout (atlas.chart i) z‖ ≤
      installedQuarticAmplitude atlas blocks analytic guard hg := by
  obtain ⟨_,jets,_⟩ := receipt (fun _ => 0)
  apply chartHistoryTensor_le_of_native_cutoff atlas g Fout αt _ (fun _ => 0) terminalWidth
  intro i y hy
  simpa only [norm_iteratedFDeriv_zero] using jets i y hy 0 (Nat.zero_le _)

#print axioms OriginalInstalledCorrectionAt.chartHistoryTensor_le

/-- Endpoint data on the map, widths and blocks elected by one installation. -/
structure NativeInstalledEndpointData (blocks : PhysicalTransferBlocks atlas)
    (analytic : ℕ→ℝ) (hα : ∀ j, 0<analytic j) (guard : ℝ) (hg : 0<guard)
    (grade : ℕ) (L₀ α₀ : ℝ) : Prop where
  entrance : OriginalInstalledCorrectionAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (analytic:=analytic) (hα:=hα) (guard:=guard) (hg:=hg)
  installedHeight : OriginalInstalledHeight (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
  firstTable : OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (blocks.block 1).grade (blocks.block 0).ε (installedQuarticAmplitude atlas blocks analytic guard hg)
  feedback : OriginalMeasuredFeedbackAt (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
    (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
    (analytic:=analytic) (guard:=guard) (hg:=hg) grade L₀ α₀

/-- Use the fiber norm of the prescribed metric, just as in OriginalInstalledHeight. -/
private local instance (priority := 2100) endpointRiemannianTangentNorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [h : Bundle.RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)

/-- The saved installation gives the embedded metric start on its literal terminal map. -/
theorem NativeInstalledEndpointData.embedded_start
    {blocks : PhysicalTransferBlocks atlas} {analytic : ℕ→ℝ} {hα : ∀ j,0<analytic j}
    {guard : ℝ} {hg : 0<guard} {G : ℕ} {L₀ α₀ : ℝ}
    (data : NativeInstalledEndpointData (atlas:=atlas) (hh:=hh) (place:=place) (seed:=seed)
      (q:=q) (spray:=spray) (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
      (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) blocks analytic hα guard hg G L₀ α₀) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
      EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
        (guard:=guard) (hg:=hg) (fun x => s • height x) cb db Fout terminalWidth αt := by
  intro hd
  have geometry := data.installedHeight
  have atDistance := geometry.2.2 hd
  have exactHeight : criticalHeightReadout n h₇ ∘ physicalGraphₜ = (fun x => s • height x) :=
    funext (criticalHeightReadout_graph h₇ u height s)
  exact ⟨geometry.1,atDistance.2,atDistance.1,
    native_installation_at_height (k:=bCount) exactHeight
      geometry.2.1.choose geometry.2.1.choose_spec.1,
    data.entrance⟩

#print axioms NativeInstalledEndpointData.embedded_start

/-- Request the full first feedback order before electing the installed history. Its block
prices then pay the correction at the original state for any later chart centers. -/
theorem NativeInstalledEndpointData.first_quartic_at_preordered
    {blocks : PhysicalTransferBlocks atlas} {analytic : ℕ→ℝ} {hα : ∀ k,0<analytic k}
    {guard : ℝ} {hg : 0<guard} {L₀ α₀ : ℝ} {comparison velocity : ℕ→ℝ≥0}
    (requestedJ : ℕ)
    (data : let need := physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)
            let j := max 1 (max requestedJ (need+1))
            let G := max (j+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
            NativeInstalledEndpointData (atlas:=atlas) (hh:=hh) (place:=place) (seed:=seed)
              (q:=q) (spray:=spray) (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
              (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) blocks analytic hα guard hg G L₀ α₀)
    (book : ObservedQuarticBlockPrices blocks comparison velocity) (centers : «ι»→Model) :
    let entry := installedQuarticAmplitude atlas blocks analytic guard hg
    let spec := installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
    let start := PhysicalIterationState.first (n:=n) (M:=M) entry spec.1 spec.2.1
    ∃ small:(terminalWidth:ℝ)≤1,∃ budget:ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤analytic k) ∧ budget 0=analytic 0 ∧
      installedQuarticAmplitude atlas blocks budget guard hg=entry ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget guard hg ∧
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) 0 start ∧
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L₀ α₀ guard 0
        (quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0)) start := by
  let need := physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)
  let j := max 1 (max requestedJ (need+1))
  let G := max (j+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
  have full : firstMeasuredFeedbackOrder blocks G 0 =
      quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0) := by
    exact firstMeasuredFeedbackOrder_full blocks
      ((Nat.le_succ _).trans (book.preordered_feedback_grade requestedJ)) 0
  exact (data.feedback.installed_first_quartic data.entrance full).2 centers

#print axioms NativeInstalledEndpointData.first_quartic_at_preordered

end InstalledCutoff

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
