import CriticalEmbedding.Feedback.RegisteredPulseFullRank
import CriticalEmbedding.Feedback.RegisteredAffineObstruction

/-! The full original pulse is bought with one admissible tolerance.
That very installation is used in the first failed affine visit. No
rank comparison at an installed or moved operator is required. -/
noncomputable section

set_option quotPrecheck false
set_option maxRecDepth 9000
set_option maxHeartbeats 6100000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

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
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline Installation.PolarGap
open scoped NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) installedFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open Installation.FiniteInstallationFamily
open scoped Manifold
open NativeStress
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh B spray q}
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)

local notation "ψ" => originalPaidCopyWeight core copies
variable {rawSmooth core copies}
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
private local instance (priority := 2100) curvatureRiemannianTangentNorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [h : Bundle.RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)
local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

local notation "bCount" => «D».beforePulse
local notation "physicalHeight" => inventoryHeight «D» height
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation:max "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation:max "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation:max "termR" τ:arg t:arg => totalRatio τ t
open RegisteredChartPrices
local notation "Nrm" => normalSpace (I := IM) f
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _
private abbrev curvatureWindowRecipe (strength:ℝ) : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation:max "recipe" held:arg => curvatureWindowRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (χ:=χ) (ε:=ε) (weight:=weight) held
local notation:max "col" held:arg v:arg pl:arg =>
  actualGraphColumns (recipe held) f v physicalHeight s
    (OriginalGraphAt.immersive pl) (OriginalGraphAt.door pl) weak member₄
local notation:max "criticalF" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)

open Installation.FirstJetClass

private abbrev installationRawColumn :
    (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ) ≃L[ℝ]
      (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n) :=
  (Module.finBasis ℝ _).equivFun.toContinuousLinearEquiv.symm

local notation "regLabel" => physicalTerminalLabels
  (receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) (fun _ => 1) 1 1 1)

open SignedPencils.P04 NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
variable {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "qFrame" => (criticalDim n-n)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation "ObsSize" => CriticalEmbedding.E (bCount+1)
local notation "axisWidth" => ((2*n-1)-n)
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "slowΦ" => masterSlowMap (fundedTorusAxis n) raw
open CriticalEmbedding.Convergence.RegisteredGridSpectrum SpatialGridPriceBook
local notation "Pos" => {t : ℝ // 0<t}
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

universe uReg

def RegisteredAllChargedVisits (Reg Lab : Type*) [Fintype Lab]
    {U₀ : PrefixChartCollars atlas bCount} {patch : M → Set M}
    (rooms : FundedPolarChartCover atlas U₀ patch) (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (basis₀ : Module.Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (A tol K cap : ℝ) (observer : ℕ → ℕ)
    (g : Reference.Draft.Metric n M) (seven : 7 ≤ n)
    (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (cb db : ℝ) (shapeOrder : ℕ)
    (F : M → CriticalEmbedding.E (criticalDim n)) (s : Pos) (μ : ℝ) : Prop :=
    ∀ (b η : ℝ) (blocks : PhysicalTransferBlocks atlas) (c : «ι» → Model) (small : (s:ℝ) ≤ 1)
      (stage : ℕ) (state : State)
      (low α guard : ℝ) (hg : 0 < guard), guard ≤ cap →
    ∀ (budget paid₀ : ℕ → ℝ) (paidPos : ∀ r, 0 < paid₀ r)
      (early fixed : ℝ), 0 < μ → μ ≤ 1 →
      EmbeddedMetricStart (g:=g) (h₇:=seven) (blocks:=blocks)
        (analytic:=paid₀) (hα:=paidPos) (guard:=guard) (hg:=hg) mark cb db F s μ →
      ConnectionSplitRows atlas shapeOrder early fixed F s μ →
      state.amplitude ≤ finiteExitCap atlas blocks budget guard hg stage →
      ‖state.low atlas c s‖ ≤ guard →
      PhysicalCorrectionOrderAt atlas c s blocks.block g F μ low α guard stage (jointConnectionOrder n observer stage) state →
      RegisteredAffineBallAt («qFrame»:=criticalDim n-n) tensor atlas rooms observer 1 (tol/2+A) (tol/2+A) K b η
        blocks.block c s small g F μ stage state →
    (∀ (_par : PhysicalFeedbackParameters n stage) (x:ℝ),
      blockExponent stage-blockExponent stage/256 ≤ x →
      b*Real.sqrt (state.amplitude^x) ≤ state.width*state.amplitude^(blocks.block stage).ε) →
    let β := state.width*state.amplitude^(blocks.block stage).ε
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let σ := (s:ℝ)*μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ

    ∃ names : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Fin axisWidth),
    ∃ p : FiniteInstallationFamily.Scale, ∃ held:ℝ, 1≤held ∧
    ∀ x₀ a : M, a∈rooms.centers → x₀∈(atlas.chart (rooms.chart a)).source →
      atlas.chart (rooms.chart a) x₀ ∈
        Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8) →
    ∃ y:Model,
      let i:=rooms.chart a
      let point:=c i+(s:ℝ) • y
      let e₀:=extChartAt IM (chart i)
      point=atlas.chart i x₀ ∧ point∈Metric.ball (atlas.chart i a) (rooms.radius a/8) ∧
      e₀.symm point=x₀ ∧
    ∃ (w : Window Reg Lab (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n))
      (frame : OldFrame n (criticalDim n) qFrame)
      (unit : CriticalEmbedding.E axisWidth ≃ₗᵢ[ℝ] Nrm (e₀.symm point)),
    let u₀ := e₀ (e₀.symm point)
    let angle := centeredMaterialAngle slowΦ (s:ℝ) (e₀.symm point)
    let pulse := (p:ℝ)⁻¹*(recipe held).pulsePhase (e₀.symm point)
    let mark := (u₀,angle,pulse)
    let packet := freeMaterialPacket basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i)
    let join := joinPacketOperators (P₀:=ObsSize) (W₀:=Amb)
      (chartMaterialStressFrame tensor basis₀ (chart i)).symm.toContinuousLinearMap
    let carrier := completeObservationMap names (Nrm (e₀.symm point)) unit
    let includeAngle := (ContinuousLinearMap.inr ℝ Model ((Fin (n/20)→ℝ)×ℝ)).comp
      (ContinuousLinearMap.inl ℝ (Fin (n/20)→ℝ) ℝ)
    let speed := fderiv ℝ (slowΦ ∘ e₀.symm) u₀
    let row := carrier.comp (join (packet mark))
    let fast := (ContinuousLinearMap.compL ℝ Fibre (ObsSize×Amb) ObsOut carrier).comp
      (join.comp ((fderiv ℝ packet mark).comp (includeAngle.comp speed)))
    let e := native.chart i
    let f₀ := nativePosition (F ∘ ((atlas.chart i).symm : Model→M)) (c i) s
    let f₁ := nativePosition (Fbar ∘ ((atlas.chart i).symm : Model→M)) (c i) s
    let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
    let strength := terminalHeldStrength frame w.C
    let actual := fun z => (moved z).comp (strength z)
    let field := physicalMaterialShapeRow tensor μ f₁ moved strength
    ∀ (par : PhysicalFeedbackParameters n stage) (x : ℝ),
      blockExponent stage-blockExponent stage/256 ≤ x →
    let t := b*Real.sqrt (state.amplitude^x)
    let V := Metric.closedBall y t
    ∀ force : Model → StrongDual ℝ Fibre, ContDiffOn ℝ ∞ force e.target →
    ∃ (N : NormalMeanChart Fibre qFrame Fbar e σ) (ht : 0<t), t≤1 ∧ t≤β ∧
      V ⊆ atlas.observationSet c s i ∩ N.domain ∧
      N.domain=e.target ∩ {z | Surjective (N.row z)} ∧
      N.stress = tensor ∧ N.metric=(fun _=>metric) ∧
      N.row y = field y ∧ fderiv ℝ N.row y = fderiv ℝ field y ∧
      Dist.dist (field y,fderiv ℝ field y) (row,fast) < tol/2 ∧
      AffineMeasuredShapeChart tensor Fbar e σ y actual N ∧
      (∀ v : ObsOut, ∃ lifted : ObsOut, ‖lifted‖ ≤ ‖N.frame y v‖ ∧
        ∀ l : Fin axisWidth, lifted (names.symm (.inr (.inr l))) = v (names.symm (.inr (.inr l)))) ∧
      (∀ z∈Metric.closedBall y (t/2), N.forcing=ᶠ[𝓝 z] force) ∧
      (∀ z∈V, ∃ R : ObsOut →L[ℝ] Fibre, (N.row z).comp R = ContinuousLinearMap.id ℝ ObsOut ∧ ‖R‖ ≤ 2*K) ∧
      (∀ z ∈ V, ‖N.row z - N.row y‖ ≤ η ∧ ‖fderiv ℝ N.row z - fderiv ℝ N.row y‖ ≤ η ∧
        ‖N.frame z - N.frame y‖ ≤ η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ V N.row (tol/2+A+η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ V (fderiv ℝ N.row) (tol/2+A+η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ V N.frame (1+η)


include hh seed q spray rawSmooth core copies in
/-- Set the tolerance before the observer, payment order and transfer
blocks. Both the split curvature and all owner visits are associated
with the same failed state. The pulse width and held strength are late
and the comparison applies to their entire range. -/
theorem registered_installed_owner_visits_using
    (schedule : Option (∀ i, QuotedWidth i))
    [DecidableEq «ι»] {J V Test : Type*} [Fintype J] [DecidableEq J] [Fintype Test]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (qIndex : ℕ)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ q:Fibre, q≠0 → 0<metric q q)
    (dual : Module.Basis J ℝ (StrongDual ℝ Model)) (basis : Module.Basis J ℝ V)
    (geo : MixedPriceGeometry atlas)
    (collar : MaterialPhaseCollar atlas geo.window)
    (carry : ∀ i, tsupport (atlas.part i) ⊆ geo.window i)
    (hcb : 0 < cb) (hdb : 0 < db)
    (cut : ∀ i w, |atlas.cutoff i w| ≤ 1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : ElectedFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (smoothWeight : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
    ∃ tol₀ > (0:ℝ), ∀ tol > (0:ℝ), tol ≤ tol₀ →
    ∀ (observer : ℕ → ℕ), (∀ r, 1 ≤ observer r) →
      ∀ shapeOrder : ℕ, jointConnectionOrder n observer 1 ≤ shapeOrder →
    ∃ nominal > (0:ℝ), ∃ U : PrefixChartCollars atlas bCount, ∃ charge > (0:ℝ),
    (∀ G : ℕ, BufferedComponentInvoice («D»:=«D») (atlas:=atlas) (seed:=seed)
      (spray:=spray) (q:=installationRawColumn (n:=n) q) (σ:=χ)
      (weight:=weight) (weak:=weak) (fields:=fields) h₇ core copies U G charge) ∧
    ∀ rooms : FundedPolarChartCover atlas U (referencePolarPatch f),
    ∃ K > (0:ℝ), ∃ cap > (0:ℝ), cap ≤ 1 ∧
      ConnectionRegisteredFailureWithBallsUsing.{uReg} (q:=qIndex) («qFrame»:=criticalDim n-n)
        (Test:=Test) tensor dual basis atlas geo rooms schedule observer
        (fun F e μ => RegisteredPulseFor («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
          (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
          (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
          true (Register n) regLabel rooms tensor basis₀ chart tol nominal F e μ ∧
        RegisteredAllChargedVisits («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
          (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
          (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
          (Register n) regLabel rooms tensor basis₀ chart metric nominal tol K cap observer g h₇
          (fun x => s • height x) cb db shapeOrder F e μ)
        collar g h₇ (fun x => s • height x) cb db shapeOrder := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distance
  obtain ⟨tol₀,pos₀,nominalRank⟩ := registered_pulse_full_rank
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (fields:=fields)
    atlas tensor basis₀ chart charts g refSmooth refImm rad geom rot smoothWeight hd hsf hds solved
  refine ⟨tol₀,pos₀,?_⟩
  intro tol htol smallTol observer one shapeOrder depth
  obtain ⟨nominal,hA,U,charge,hCharge,billed,production⟩ := elect_curvature_with_registered_pulse_for
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) true observer shapeOrder tensor basis₀ chart charts tol htol depth cut refSmooth refImm
    rad geom rot smoothWeight regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices distance
  refine ⟨nominal,hA,U,charge,hCharge,billed,?_⟩
  intro rooms
  obtain ⟨K,hK,cap,positiveCap,smallCap,pay⟩ := RegisteredPulseFor.paid_chart
      («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
      rooms tensor basis₀ chart metric positive nominal tol htol g
  have enough : 1 ≤ shapeOrder :=
    (one 1).trans ((Nat.le_add_right (observer 1) 514).trans ((le_max_right _ _).trans depth))
  refine ⟨K,hK,cap,positiveCap,smallCap,?_⟩
  apply ConnectionRegisteredFailureAtUsing.with_affine_balls (q:=qIndex) («qFrame»:=criticalDim n-n)
    (Test:=Test) tensor dual basis atlas geo rooms schedule observer one _ collar g h₇ (fun x => s • height x) cb db shapeOrder depth
  refine ConnectionInstallationUnder.registered_connection_obstruction_using
    (q:=qIndex) (Test:=Test) tensor dual basis atlas geo schedule (jointConnectionOrder n observer)
    collar carry g cut h₇ (fun x => s • height x) hcb hdb shapeOrder (production rooms) ?_
  intro initial late F e μ initialPos hμ tiny original
  obtain ⟨curvature,pulse⟩ := original
  refine ⟨ConnectionCurvatureRows.split_at_entrance curvature initialPos hμ tiny,pulse,?_⟩
  intro b η blocks c small stage state low α guard hg within budget paid₀ paidPos
    early fixed hp unit installed rows entered check source balls widthAt
  have rank :
    (∀ i x,x∈originalCutoffBody atlas chart i → ∀ (e₀ p:FiniteInstallationFamily.Scale) (held:ℝ),1≤held → ∀
      (names : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Fin axisWidth))
      (unit : CriticalEmbedding.E axisWidth ≃ₗᵢ[ℝ] Nrm x),
      let e := extChartAt IM (chart i)
      let u₀ := e x
      let mark := (u₀,centeredMaterialAngle slowΦ (e₀:ℝ) x,(p:ℝ)⁻¹*(recipe held).pulsePhase x)
      let packet := freeMaterialPacket basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i)
      let join := joinPacketOperators (P₀:=ObsSize) (W₀:=Amb)
        (chartMaterialStressFrame tensor basis₀ (chart i)).symm.toContinuousLinearMap
      let carrier := completeObservationMap names (Nrm x) unit
      let row := carrier.comp (join (packet mark))
      ∀ T : Fibre→L[ℝ] ObsOut,‖T-row‖≤tol → Surjective T) := by
    intro i x hx e₀ p held _ names unit₀
    intro e₀' u₀ mark packet join carrier row T close
    exact nominalRank i x hx e₀ ((p:ℝ)⁻¹*(recipe held).pulsePhase x) names unit₀ T (close.trans smallTol)
  obtain ⟨names,p,held,unitHeld,serve⟩ := pay observer b η (Reg:=Register n) (Lab:=regLabel)
    blocks c e small F stage (jointConnectionOrder n observer stage) state low α guard hg within budget paid₀ paidPos
    h₇ (fun x => s • height x) cb db shapeOrder early fixed μ hp unit installed rows enough entered check
    source balls pulse rank
  refine ⟨names,p,held,unitHeld,?_⟩
  intro x₀ a mem hx localBall
  obtain ⟨y,value,hit,centered,w,frame,unit₀,attach⟩ := serve x₀ a mem hx localBall
  refine ⟨y,value,hit,centered,w,frame,unit₀,?_⟩
  refine fun par x valid force hforce => ?_
  obtain ⟨N,ht,bound,remaining⟩ := attach par x valid force hforce
  exact ⟨N,ht,bound,widthAt par x valid,remaining⟩

include hh seed q spray rawSmooth core copies in
/-- Set the tolerance before the observer, payment order and transfer
blocks. Both the split curvature and all owner visits are associated
with the same failed state. The pulse width and held strength are late
and the comparison applies to their entire range. -/
theorem registered_installed_owner_visits
    [DecidableEq «ι»] {J V Test : Type*} [Fintype J] [DecidableEq J] [Fintype Test]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (qIndex : ℕ)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ q:Fibre, q≠0 → 0<metric q q)
    (dual : Module.Basis J ℝ (StrongDual ℝ Model)) (basis : Module.Basis J ℝ V)
    (geo : MixedPriceGeometry atlas)
    (collar : MaterialPhaseCollar atlas geo.window)
    (carry : ∀ i, tsupport (atlas.part i) ⊆ geo.window i)
    (hcb : 0 < cb) (hdb : 0 < db)
    (cut : ∀ i w, |atlas.cutoff i w| ≤ 1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : ElectedFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (smoothWeight : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
    ∃ tol₀ > (0:ℝ), ∀ tol > (0:ℝ), tol ≤ tol₀ →
    ∀ (observer : ℕ → ℕ), (∀ r, 1 ≤ observer r) →
      ∀ shapeOrder : ℕ, jointConnectionOrder n observer 1 ≤ shapeOrder →
    ∃ nominal > (0:ℝ), ∃ U : PrefixChartCollars atlas bCount, ∃ charge > (0:ℝ),
    (∀ G : ℕ, BufferedComponentInvoice («D»:=«D») (atlas:=atlas) (seed:=seed)
      (spray:=spray) (q:=installationRawColumn (n:=n) q) (σ:=χ)
      (weight:=weight) (weak:=weak) (fields:=fields) h₇ core copies U G charge) ∧
    ∀ rooms : FundedPolarChartCover atlas U (referencePolarPatch f),
    ∃ K > (0:ℝ), ∃ cap > (0:ℝ), cap ≤ 1 ∧
      ConnectionRegisteredFailureWithBalls.{uReg} (q:=qIndex) («qFrame»:=criticalDim n-n)
        (Test:=Test) tensor dual basis atlas geo rooms observer
        (fun F e μ => RegisteredPulseFor («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
          (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
          (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
          true (Register n) regLabel rooms tensor basis₀ chart tol nominal F e μ ∧
        RegisteredAllChargedVisits («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
          (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
          (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
          (Register n) regLabel rooms tensor basis₀ chart metric nominal tol K cap observer g h₇
          (fun x => s • height x) cb db shapeOrder F e μ)
        collar g h₇ (fun x => s • height x) cb db shapeOrder := by
  exact registered_installed_owner_visits_using (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fields:=fields) (Test:=Test) none
    qIndex tensor basis₀ chart charts metric positive dual basis geo collar carry hcb hdb cut
    refSmooth refImm rad geom rot smoothWeight regular ranged hsf hds hd outer layer firsts hn hz solved prices

#print axioms registered_installed_owner_visits_using

#print axioms registered_installed_owner_visits
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
