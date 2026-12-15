import CriticalEmbedding.Feedback.RegisteredPulseFullRank
import CriticalEmbedding.Feedback.RegisteredAffineObstruction
import CriticalEmbedding.Feedback.RegisteredAtomicBlockPrice
import CriticalEmbedding.Feedback.RegisteredWidePaidRoom
import CriticalEmbedding.Feedback.RegisteredAtomicBridge
import CriticalEmbedding.Feedback.RegisteredOwnerPlateau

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

/-! Choose the actual observation collar and the terminal width before
installation. The visits above retain the original paid state and pulse;
read the same normal on the wide and occupied charts below. -/
set_option synthInstance.maxSize 4096
open CriticalEmbedding.Feedback.RegisteredAtomicBridge
open _root_.CriticalEmbedding.Endpoint

private def OccupiedAtomicWideVisitAt (Reg Lab : Type*) [Fintype Lab]
    {U₀ : PrefixChartCollars atlas bCount} {patch : M → Set M}
    (rooms : FundedPolarChartCover atlas U₀ patch) (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (basis₀ : Module.Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (A tol K η inverse drift : ℝ) (observer : ℕ → ℕ)
    (g : Reference.Draft.Metric n M)
    (F : M → CriticalEmbedding.E (criticalDim n)) (s : Pos) (μ : ℝ)
    (blocks : PhysicalTransferBlocks atlas) (c : «ι» → Model) (small : (s:ℝ) ≤ 1)
    (stage : ℕ) (state : State) : Prop :=
    let β := state.width*state.amplitude^(blocks.block stage).ε
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let σ := (s:ℝ)*μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    let exponent := blockExponent stage
    let u : Pos := ⟨33*state.amplitude^(exponent/2-exponent/640)/128,by
      have hp := state.positive; positivity⟩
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
    let x := exponent-exponent/256
    let t := 66*Real.sqrt (state.amplitude^x)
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
      (∀ z∈Metric.closedBall y (t/2), N.forcing=ᶠ[𝓝 z] registeredRoomForce y u force) ∧
      (∀ z∈V, ∃ R : ObsOut →L[ℝ] Fibre, (N.row z).comp R = ContinuousLinearMap.id ℝ ObsOut ∧ ‖R‖ ≤ 2*K) ∧
      (∀ z ∈ V, ‖N.row z - N.row y‖ ≤ η ∧ ‖fderiv ℝ N.row z - fderiv ℝ N.row y‖ ≤ η ∧
        ‖N.frame z - N.frame y‖ ≤ η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ V N.row (tol/2+A+η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ V (fderiv ℝ N.row) (tol/2+A+η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ V N.frame (1+η) ∧
      256*(u:ℝ) ≤ t/2 ∧
      (∀ z ∈ Metric.closedBall y (256*(u:ℝ)),
        Dist.dist (N.row z,fderiv ℝ N.row z) (N.row y,fderiv ℝ N.row y) ≤ drift) ∧
      ∃ W : NormalMeanChart Fibre qFrame Fbar e σ,
        W.stress = N.stress ∧ W.metric = N.metric ∧ W.row = N.row ∧ W.frame = N.frame ∧
        W.forcing = N.forcing ∧ EqOn W.forcing force (Metric.closedBall y (4*(u:ℝ))) ∧
        (∀ z ∈ W.domain,N.groundVector z = W.groundVector z) ∧
        W.domain ⊆ atlas.observationSet c s i ∧
        PurchasedNormalRowBounds W metric (observer stage) W.domain
          (min (128*(u:ℝ)) (1/2)) (tol/2+A+η) inverse ∧
        W.support = Metric.closedBall y (8*(u:ℝ)) ∧
        W.domain = Metric.ball y (128*(u:ℝ)) ∧
        Metric.closedBall y (64*(u:ℝ)) ⊆ W.domain ∧
        IsCompact (closure W.domain) ∧ closure W.domain ⊆ e.target

/-- Buy a single physical window before the sampler, controller and installation.
The interior margin covers every observed point, not only an active part. -/
theorem registered_atomic_windows (ag : BufferedScalarAtlas «ι» n M) :
    ∃ geo : MixedPriceGeometry ag, ∃ _ : MaterialPhaseCollar ag geo.window,
      (∀ i, tsupport (ag.part i) ⊆ geo.window i) ∧
      (∀ i, (ag.chart i).symm '' tsupport (ag.cutoff i) ⊆ interior (geo.window i)) ∧
      ∀ site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M,
        site.atlas=ag → site.window=geo.window →
        ∀ i,site.obs i⊆CenteredGaussianMenu.sourceInterior site i := by
  let small := fun i => ag.observationBody i ∪ tsupport (ag.part i)
  have compact (i:«ι») : IsCompact (small i) :=
    (ag.compact_observationBody i).union (isClosed_tsupport (ag.part i)).isCompact
  have inside (i:«ι») : small i ⊆ (ag.chart i).source :=
    union_subset (ag.observationBody_subset_source i) (ag.subordinate i)
  choose window full pad charts using fun i =>
    exists_compact_between (compact i) (ag.chart i).open_source (inside i)
  let geo : MixedPriceGeometry ag := ⟨window,fun i => (full i).isClosed,charts⟩
  obtain ⟨collar⟩ := exists_materialPhaseCollar ag geo.window geo.closed geo.inside
  have buy (i:«ι») : (ag.chart i).symm '' tsupport (ag.cutoff i) ⊆ interior (geo.window i) :=
    fun _ h => pad i (Or.inl h)
  refine ⟨geo,collar,fun i _ h => interior_subset (pad i (Or.inr h)),buy,?_⟩
  intro site ha hw i z hz
  have real : (site.atlas.chart i).symm '' tsupport (site.atlas.cutoff i) ⊆
      interior (site.window i) := by
    rw [ha,hw]
    exact buy i
  let e := site.chart i
  have target : z∈e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) (site.center i) site.scale hz
  have interiorHit : e.symm z ∈ interior (site.window i) := by
    apply real
    refine ⟨site.center i+(site.scale:ℝ) • z,?_,rfl⟩
    change z∈tsupport (nativeOuterCutoff (site.atlas.cutoff i) (site.center i) site.scale) at hz
    rw [nativeOuterCutoff_tsupport] at hz
    exact hz
  let V := e.target ∩ e.symm ⁻¹' interior (site.window i)
  have op : IsOpen V := e.symm.continuousOn.isOpen_inter_preimage e.open_target isOpen_interior
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (op.mem_nhds ⟨target,interiorHit⟩)
    (fun x hp => ⟨hp.1,show e.symm x ∈ site.window i from interior_subset hp.2⟩))

#print axioms registered_atomic_windows

def AtomicOwnerCentersAt
    {U₀ : PrefixChartCollars atlas bCount} {patch : M → Set M}
    (rooms : FundedPolarChartCover atlas U₀ patch) (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (basis₀ : Module.Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (A tol K η inverse drift : ℝ) (observer : ℕ → ℕ)
    (g : Reference.Draft.Metric n M)
    (F : M → CriticalEmbedding.E (criticalDim n)) (s : Pos) (μ : ℝ)
    (blocks : PhysicalTransferBlocks atlas) (c : «ι» → Model) (small : (s:ℝ) ≤ 1)
    (stage : ℕ) (state : State)
    (smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (hμ:0<μ) (unitμ:μ≤1)
    (samp:PhysicalFeedbackParameters n stage)
    (windows:FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)) : Prop :=
    let site := reachedMixedPhysicalSite atlas blocks c s small g F smooth μ hμ unitμ
      stage samp state windows
    let β := state.width*state.amplitude^(blocks.block stage).ε
    let exponent := blockExponent stage
    let u : Pos := ⟨33*state.amplitude^(exponent/2-exponent/640)/128,by
      have hp := state.positive; positivity⟩
    let t := 66*Real.sqrt (state.amplitude^(exponent-exponent/256))
    ∃ names : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Fin axisWidth),
    ∃ p : FiniteInstallationFamily.Scale, ∃ held:ℝ, 1≤held ∧
    ∀ force:«ι»→Model→StrongDual ℝ Fibre,
      (∀i,ContDiffOn ℝ ∞ (force i) (site.chart i).target) →
    ∀ x₀ a : M, a∈rooms.centers → x₀∈(atlas.chart (rooms.chart a)).source →
      atlas.chart (rooms.chart a) x₀ ∈
        Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8) →
    let i := rooms.chart a
    ∃ y:Model,
    (site.chart i).symm y=x₀ ∧ Metric.closedBall y (256*(u:ℝ))⊆site.obs i ∧
    ∃ N W : NormalMeanChart Fibre qFrame site.reference (site.chart i) site.σ,
    ∃ ht:0<t, t≤1 ∧ t≤β ∧ 256*(u:ℝ)≤t/2 ∧
      Metric.closedBall y t⊆site.obs i ∩ N.domain ∧
      N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
      W.stress=tensor ∧ W.metric=(fun _=>metric) ∧ W.row=N.row ∧ W.frame=N.frame ∧
      W.forcing=N.forcing ∧ EqOn W.forcing (force i) (Metric.closedBall y (4*(u:ℝ))) ∧
      (∀ z∈W.domain,N.groundVector z=W.groundVector z) ∧
      W.domain=Metric.ball y (128*(u:ℝ)) ∧ W.support=Metric.closedBall y (8*(u:ℝ)) ∧
      W.domain⊆site.obs i ∧ Metric.closedBall y (64*(u:ℝ))⊆CenteredGaussianMenu.sourceInterior site i ∧
      PurchasedNormalRowBounds W metric (observer stage) W.domain
        (min (128*(u:ℝ)) (1/2)) (tol/2+A+η) inverse ∧
      (∀ z∈Metric.closedBall y t, ∃ R : ObsOut →L[ℝ] Fibre,
        (N.row z).comp R=ContinuousLinearMap.id ℝ ObsOut ∧ ‖R‖≤2*K) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ (Metric.closedBall y t) N.row (tol/2+A+η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ (Metric.closedBall y t) (fderiv ℝ N.row) (tol/2+A+η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ (Metric.closedBall y t) N.frame (1+η) ∧
      (∀ z∈Metric.closedBall y (256*(u:ℝ)), Dist.dist (N.row z,fderiv ℝ N.row z)
        (N.row y,fderiv ℝ N.row y)≤drift) ∧
      let point:=c i+(s:ℝ) • y
      let e₀:=extChartAt IM (chart i)
      e₀.symm point=x₀ ∧
      ∃ unit : CriticalEmbedding.E axisWidth ≃ₗᵢ[ℝ] Nrm (e₀.symm point),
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
      Dist.dist (N.row y,fderiv ℝ N.row y) (row,fast)<tol/2 ∧
      (∀ v:ObsOut,∃ lifted:ObsOut,‖lifted‖≤‖N.frame y v‖ ∧
        ∀ l:Fin axisWidth,lifted (names.symm (.inr (.inr l)))=v (names.symm (.inr (.inr l)))) ∧
      (∀ z ∈ Metric.closedBall y t, ‖N.row z - N.row y‖ ≤ η ∧
        ‖fderiv ℝ N.row z - fderiv ℝ N.row y‖ ≤ η ∧ ‖N.frame z - N.frame y‖ ≤ η) ∧
      ∃ a∈rooms.centers, rooms.chart a=i ∧ x₀∈(atlas.chart i).source ∧
        point=atlas.chart i x₀ ∧ point∈Metric.ball (atlas.chart i a) (rooms.radius a/8)

/-- Read the paid chart at each actual covered point. Both widths and both
normals belong to the installed failure, and the physical tap remains the same.
The aperture was fixed on the original cutoff before the charged visit. -/
theorem atomic_owner_centers_at
    (Reg Lab:Type*) [Fintype Lab]
    {U₀ : PrefixChartCollars atlas bCount} {patch : M → Set M}
    (rooms : FundedPolarChartCover atlas U₀ patch) (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (basis₀ : Module.Basis (Fin n) ℝ Model) (chart : «ι»→M)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (A tol K η inverse drift : ℝ) (observer : ℕ → ℕ)
    (g : Reference.Draft.Metric n M)
    (F : M → CriticalEmbedding.E (criticalDim n)) (s : Pos) (μ : ℝ)
    (blocks : PhysicalTransferBlocks atlas) (c : «ι» → Model) (small : (s:ℝ) ≤ 1)
    (stage : ℕ) (state : State)
    (smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (hμ:0<μ) (unitμ:μ≤1)
    (samp:PhysicalFeedbackParameters n stage)
    (windows:FeedbackMaterialWindows atlas (ℕ ⊕ ℕ))
    (aperture : ∀ site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M,
        site.atlas=atlas → site.window=windows.geometry.window →
        ∀ i,site.obs i⊆CenteredGaussianMenu.sourceInterior site i)
    (visit : OccupiedAtomicWideVisitAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
          (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (fields:=fields)
          (χ:=χ) (B:=B) (spray:=spray) (q:=q) Reg Lab rooms tensor basis₀ chart
          metric A tol K η inverse drift observer g F s μ blocks c small stage state) :
    AtomicOwnerCentersAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
          (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (fields:=fields)
          (χ:=χ) (B:=B) (spray:=spray) (q:=q) rooms tensor basis₀ chart
          metric A tol K η inverse drift observer g F s μ blocks c small stage state
          smooth hμ unitμ samp windows := by
  intro site β exponent u t
  have seen := aperture site rfl rfl
  obtain ⟨names,p,held,heldOne,serve⟩ := visit
  refine ⟨names,p,held,heldOne,?_⟩
  intro force regular x₀ a ha hx core i
  obtain ⟨y,hit,kept,back,w,frame,unit,attach⟩ := serve x₀ a ha hx core
  obtain ⟨N,ht,smallT,thin,V_in,_,st,metN,row,fast,close,_,spare,_,right,motion,rows,high,frames,
    half,control,W,stW,metW,rowW,frameW,forceW,transfer,ground,visible,price,support,
    domain,inner,_,_⟩ := attach (force i) (regular i)
  have centered : (site.chart i).symm y=x₀ := by
    change (atlas.chart i).symm (c i+(s:ℝ) • y)=x₀
    rw [hit,(atlas.chart i).left_inv hx]
  have wide : Metric.closedBall y (256*(u:ℝ))⊆site.obs i :=
    (Metric.closedBall_subset_closedBall (half.trans (half_le_self ht.le))).trans
      (V_in.trans inter_subset_left)
  have collar : Metric.closedBall y (64*(u:ℝ))⊆CenteredGaussianMenu.sourceInterior site i :=
    inner.trans (visible.trans (seen i))
  refine ⟨y,centered,wide,N,W,ht,smallT,thin,half,V_in,st,metN,stW.trans st,metW.trans metN,
    rowW,frameW,forceW,transfer,ground,domain,support,visible,collar,price,right,rows,high,frames,
    control,back,unit,?_,spare,motion,⟨a,ha,rfl,hx,hit,kept⟩⟩
  rw [row,fast]
  exact close

#print axioms atomic_owner_centers_at


include hh seed q spray rawSmooth core copies in
theorem registered_atomic_occupied_at_loss
    [DecidableEq «ι»] {Test : Type*} [Fintype Test]
    (qIndex : ℕ)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ q:Fibre, q≠0 → 0<metric q q)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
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
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (countLoss : ℕ → ℝ≥0)
    (widthPlan : ∀ i, PhysicalFeedbackParameters n i → QuotedWidth i) :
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
    ∃ K > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ inverse : ℕ → ℝ, (∀ i, 0 < inverse i) ∧
    ∀ (loss : ℕ → SamplingLosses Test) (floor : ℕ → ℝ) (debit : ℕ → Pos) (allowance : Pos)
      {Tag : Type uReg} [Fintype Tag] (menu : HistoryMenu Tag Test) (tag : Tag) (extra : HistoryFloor),
    ∃ L α : ℝ, 0 < L ∧ 0 < α ∧
    ∃ (blocks : PhysicalTransferBlocks atlas) (guard : ℝ) (hg : 0 < guard),
      (∀ i, (blocks.block i).grade = Checks.outputGrade (blockExponent i) ∧
        (blocks.block i).ε = blockExponent i / 2048) ∧
      (∀ i, CorrectionSourceObservation atlas (blocks.block i)
        (max (jointConnectionOrder n observer i) (blocks.block (i+1)).grade)) ∧
      (∀ i, 4 * (16:ℝ) ≤ ((blocks.block i).velocityPrice:ℝ) ∧
        4 * 16 + (2:ℝ)^(blocks.block (i+1)).grade * (10 * 16^2) ≤ ((blocks.block i).comparisonPrice:ℝ)) ∧
    ∃ early > (0:ℝ),
    ∀ (quote : ℕ → RegisteredAtomicTier basis), (∀ i,(quote i).L_cnt=countLoss i) →
    ∀ (drift old wanted : ℕ → Pos), ∃ fixed > (0:ℝ), ∀ slopeBound : Pos,
    ∃ μ : ℝ, ∃ (hμ : 0 < μ) (unit : μ ≤ 1), μ ≤ (slopeBound:ℝ) ∧
    ∀ size : Pos, ∃ (F : M → CriticalEmbedding.E (criticalDim n)) (scale : Pos),
      (scale:ℝ) ≤ (size:ℝ) ∧ ∃ smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F,
      Topology.IsClosedEmbedding F ∧
      (∃ (analytic₀ : ℕ → ℝ) (ha₀ : ∀ i,0 < analytic₀ i),
        EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic₀)
          (hα:=ha₀) (guard:=guard) (hg:=hg) (fun x => s • height x) cb db F scale μ) ∧
      ConnectionSplitRows atlas shapeOrder early fixed F scale μ ∧
    ∀ c : «ι» → Model, ∃ small : (scale:ℝ) ≤ 1,
    CurrentPhysicalEllipticity g F ∧ ∀ late : ℕ → Pos,
      (¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) →
      ∃ (r : ℕ) (p : State), 0 < r ∧ p.amplitude ≤ (old r:ℝ) ∧
        p.amplitude ≤ (wanted r:ℝ) ∧ (1 < r → p.amplitude ≤ (late r:ℝ)) ∧
        PhysicalIterationStandard atlas c scale small blocks.block g F ((scale:ℝ)*μ) r p ∧
        ‖p.low atlas c scale‖ < guard ∧
        (blocks.block (r+1)).grade = samplingGrade r ∧
        4 * (16:ℝ) ≤ ((blocks.block r).velocityPrice:ℝ) ∧
        4 * 16 + (2:ℝ)^(blocks.block (r+1)).grade * (10 * 16^2) ≤ ((blocks.block r).comparisonPrice:ℝ) ∧
        PhysicalCorrectionOrderAt atlas c scale blocks.block g F μ L α guard r (jointConnectionOrder n observer r) p ∧
        OccupiedAtomicWideVisitAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
          (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (fields:=fields)
          (χ:=χ) (B:=B) (spray:=spray) (q:=q) (Register n) regLabel rooms tensor basis₀ chart
          metric nominal tol K η (inverse r) (drift r:ℝ) observer g F scale μ blocks c small r p ∧
        let samp := fun i => atomicSampling (q:=qIndex) tensor dual basis atlas geo i (quote i)
        let offsets := fun i => (widthPlan i (samp i)).β
        let bill := wanted
        p.amplitude ≤ (bill r:ℝ) ∧
        (∃ analytic : ℕ → ℝ, (∀ i, 0 < analytic i ∧ analytic i ≤ (bill i:ℝ)) ∧
          (∀ i, 0 ≤ offsets i ∧ 2 * offsets i ≤ blockExponent i/4096) ∧
          p.amplitude ≤ finiteExitCap atlas blocks analytic guard hg r ∧
          ∃ (h : ℝ) (hh : 0 < h) (hh₁ : h < 1),
            (finiteExitSystem atlas c scale small blocks.block g F ((scale:ℝ)*μ) offsets
              (finiteExitCap atlas blocks analytic guard hg) guard).Reached
              (ExecutedPacketFamily atlas c scale small blocks.block g F ((scale:ℝ)*μ) offsets)
              (PhysicalIterationState.first h hh hh₁) r p) ∧
        (¬ PhysicalQuarticPacketSolve atlas c scale small blocks.block g F
          ((scale:ℝ)*μ) r (offsets r) p) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distance
  let sampler := fun i => atomicSampling (q:=qIndex) tensor dual basis atlas geo i
    (registeredOrderModel basis i (countLoss i))
  let schedule := some (fun i => widthPlan i (sampler i))
  obtain ⟨tol₀,pos₀,demand⟩ := registered_installed_owner_visits_using.{uReg}
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (fields:=fields) (Test:=Test) schedule qIndex tensor basis₀ chart charts
    metric positive dual basis geo collar carry hcb hdb cut refSmooth refImm rad geom rot
    smoothWeight regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices distance
  refine ⟨tol₀,pos₀,?_⟩
  intro tol htol smallTol observer one shapeOrder depth
  obtain ⟨nominal,hA,U,charge,hCharge,billed,roomOffer⟩ := demand tol htol smallTol observer one shapeOrder depth
  refine ⟨nominal,hA,U,charge,hCharge,billed,?_⟩
  intro rooms
  obtain ⟨K,hK,cap,positiveCap,_,front⟩ := roomOffer rooms
  refine ⟨K,hK,?_⟩
  intro η hη smallη
  choose inverse posInverse wide using fun i =>
    registered_wide_normal_room (n:=n) (k:=qFrame) (M:=M)
      metric positive (tol/2+nominal+η) (2*K) (observer i)
  refine ⟨inverse,posInverse,?_⟩
  intro loss floor debit allowance Tag finite menu tag extra
  obtain ⟨limit,alive,half,avail,L,α,hL,hα,reserve,gain,early,hEarly,buy⟩ := front
  let guard := min reserve cap
  have hg : 0 < guard := lt_min gain positiveCap
  obtain ⟨orders,bill⟩ := buy guard hg (min_le_left _ _) loss floor debit allowance
  obtain ⟨plan,_,_,_,index,receipts,_,_,blocks,ticket,source,_,gate,hgate,request⟩ :=
    bill (registeredAtomicMenu menu tag) extra
  have bought := fun i => registered_atomic_block_price (q:=qIndex)
    tensor dual basis atlas geo collar tag (receipts i) ticket
  refine ⟨L,α,hL,hα,blocks,guard,hg,(fun i => ⟨(ticket.1 i).1,(ticket.1 i).2.1⟩),source,bought,early,hEarly,?_⟩
  intro quote sameLoss drift old wanted
  let current := fun i => atomicSampling (q:=qIndex) tensor dual basis atlas geo i (quote i)
  have exactOrder : current = sampler := funext fun i =>
    registered_sampling_from_order (q:=qIndex) tensor dual basis atlas geo i (countLoss i)
      (quote i) (sameLoss i)
  let offered := wanted
  have basePrice : 0 ≤ tol/2+nominal := by positivity
  have baseDrift : 0 ≤ tol/2+nominal+η := add_nonneg basePrice hη.le
  choose motionCap goodCap variation using fun i =>
    registered_owner_plateau (n:=n) (M:=M) («qFrame»:=qFrame) (Fibre:=Fibre)
      i (observer i) (one i) (tol/2+nominal+η) (drift i:ℝ) baseDrift (drift i).2
  let prepaid : ℕ → Pos := fun i => ⟨min (old i:ℝ) (min (offered i:ℝ) (motionCap i)),
    lt_min (old i).2 (lt_min (offered i).2 (goodCap i))⟩
  obtain ⟨aperture,send⟩ := request 1 (tol/2+nominal) (tol/2+nominal) K 66 η
    zero_le_one basePrice basePrice hK.le (by norm_num) hη
  let cap₀ := fun r ↦ registeredReceiverCap (q:=qIndex) tensor dual basis atlas geo collar plan r
    (fun _ => 1) (fun _ => 1) (fun _ => ⟨1,one_pos⟩)
  let common := fun i ↦ min (min (min (prepaid i:ℝ) (aperture i:ℝ)) gate) (cap₀ i)
  obtain ⟨posCommon,execute⟩ := send (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => ⟨1,one_pos⟩) prepaid
  let target₁ := fun i ↦ min (min (wanted i:ℝ) limit) (measuredExitCap atlas blocks i)
  let req₁ := fun i ↦ lt_min (lt_min (wanted i).2 alive) (measuredExitCap_pos atlas blocks i)
  let costs := nativeFirstGridBudget atlas blocks target₁ common guard hg
  let h := installedQuarticAmplitude atlas blocks costs guard hg
  have spec := nativeFirstGridBudget_entrance atlas blocks target₁ common req₁ posCommon guard hg
  obtain ⟨fine,finePos,_,_,_,_,_,_,fixed,hFixed,select⟩ := execute wanted
  refine ⟨fixed,hFixed,?_⟩
  intro slopeBound
  obtain ⟨μ,hμ,unit,smallμ,_,post,install⟩ := select (slopeBound:ℝ) slopeBound.2
  refine ⟨μ,hμ,unit,smallμ,?_⟩
  intro size
  obtain ⟨F,scale,narrow,short,installed,jets,rows,⟨stamp,visits⟩,grant⟩ := install (size:ℝ) size.2
  refine ⟨F,scale,narrow,installed.1,installed.2.1,⟨_,_,installed⟩,rows,?_⟩
  intro c
  obtain ⟨_,_,_,elliptic,_⟩ := installed.2.2.2.2 c
  obtain ⟨small,first,W₀,_,_,_,_,_,_,tails⟩ := grant c
  refine ⟨small,elliptic,?_⟩
  intro late absent
  obtain ⟨tail,tailBound,_,_,_,_,_,_,obstruction⟩ := tails late
  let clipped := fun i => min (min (tail i) (common i)) h
  have earlyPaid (i : ℕ) : 0 < clipped i ∧ clipped i ≤ (offered i:ℝ) := by
    refine ⟨lt_min (lt_min (tailBound i).1 (posCommon i)) spec.1,?_⟩
    have prior : common i ≤ (prepaid i:ℝ) :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    exact (min_le_left _ _).trans ((min_le_right _ _).trans
      (prior.trans ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨r,p,hr,valid,reached,full,req,under,shorter,smaller,charged,width,balls,missing,least,noWeights,read,tagged⟩ :=
    obstruction absent
  have paid : p.amplitude ≤ (prepaid r:ℝ) :=
    under.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have paidLimit : p.amplitude ≤ (offered r:ℝ) := paid.trans ((min_le_right _ _).trans (min_le_left _ _))
  have paidDrift : p.amplitude ≤ motionCap r := paid.trans ((min_le_right _ _).trans (min_le_right _ _))
  have roomPrice := bought r
  let installedWidth := fun i => (widthPlan i (sampler i)).β
  let quotedWidth := fun i => (widthPlan i (current i)).β
  have sameWidth : installedWidth=quotedWidth :=
    congrArg (fun f : (∀ i, PhysicalFeedbackParameters n i) => fun i => (widthPlan i (f i)).β) exactOrder.symm
  have reachedPaid := reached
  have missingPaid := missing
  change (finiteExitSystem atlas c scale small blocks.block g F ((scale:ℝ)*μ) installedWidth
    (finiteExitCap atlas blocks clipped guard hg) guard).Reached
      (ExecutedPacketFamily atlas c scale small blocks.block g F ((scale:ℝ)*μ) installedWidth)
      (PhysicalIterationState.first h spec.1 spec.2.1) r p at reachedPaid
  change ¬ PhysicalQuarticPacketSolve atlas c scale small blocks.block g F ((scale:ℝ)*μ) r
    (installedWidth r) p at missingPaid
  rw [sameWidth] at reachedPaid missingPaid
  refine ⟨r,p,hr,paid.trans (min_le_left _ _),req.trans ((min_le_left _ _).trans (min_le_left _ _)),
    fun h => (smaller h).trans (min_le_left _ _),valid.2.1,valid.2.2.2.2,
    (ticket.1 (r+1)).1,roomPrice.1,roomPrice.2,charged,?_,paidLimit,
    ⟨clipped,earlyPaid,(fun i => ⟨(widthPlan i (current i)).nonnegative,(widthPlan i (current i)).fine_width⟩),
      valid.2.2.2.1,h,spec.1,spec.2.1,reachedPaid⟩,missingPaid⟩
  obtain ⟨names,pulse,held,heldOne,serve⟩ :=
    visits 66 η blocks c small r p L α guard hg (min_le_right _ _)
      _ _ _ early fixed hμ unit installed rows valid.2.2.2.1 valid.2.2.2.2.le charged balls width
  unfold OccupiedAtomicWideVisitAt
  intro width₀ native σ currentMap need pair Fbar exponent u
  refine ⟨names,pulse,held,heldOne,?_⟩
  intro x₀ a ha hx hcore
  obtain ⟨y,value,hit,centered,w,frame,unit₀,attach⟩ := serve x₀ a ha hx hcore
  refine ⟨y,value,hit,centered,w,frame,unit₀,?_⟩
  refine fun force smooth => ?_
  obtain ⟨N,ht,smallT,thin,inside,whereN,st,met,row,fast,close,affine,spare,
    active,right,motion,rowsN,high,frames⟩ :=
    attach (atomicSampling (q:=qIndex) tensor dual basis atlas geo r (quote r)) (exponent-exponent/256) le_rfl
      (registeredRoomForce y u force) (registeredRoomForce_contDiffOn y u smooth)
  let t : Pos := ⟨66*Real.sqrt (p.amplitude^(exponent-exponent/256)),ht⟩
  have driftPaid := variation r p.amplitude p.positive paidDrift N y ht
    (fun _ hz => (inside hz).2) rowsN high
  have halfWidth : 256*(u:ℝ) ≤ (t:ℝ)/2 :=
    (registered_owner_width r p.positive).ge.trans driftPaid.1
  have big : 256*(u:ℝ) ≤ (t:ℝ) := halfWidth.trans (half_le_self t.2.le)
  have stay : Metric.closedBall y (256*(u:ℝ)) ⊆ Metric.closedBall y
      (66*Real.sqrt (p.amplitude^(exponent-exponent/320))) :=
    Metric.closedBall_subset_closedBall (registered_owner_width r p.positive).ge
  obtain ⟨W,ws,wm,wr,wf,wf₀,transfer,ground,visible,_,_,purchased,support,
    window,interior,_,compact,insideChart⟩ :=
    wide r N y u t (atlas.observationSet c scale (rooms.chart a))
      (atlas.observationSet c scale (rooms.chart a)) (observer r) η force
      le_rfl smallη big inside Subset.rfl met active right rowsN high frames
  exact ⟨N,ht,smallT,thin,inside,whereN,st,met,row,fast,close,affine,spare,active,right,
    motion,rowsN,high,frames,halfWidth,(fun z hz => driftPaid.2 z (stay hz)),
    W,ws,wm,wr,wf,wf₀,transfer,ground,visible,purchased,support,
    window,interior,compact,insideChart⟩
#print axioms registered_atomic_occupied_at_loss

include hh seed q spray rawSmooth core copies in
theorem registered_atomic_occupied_centers
    [DecidableEq «ι»] {Test : Type*} [Fintype Test]
    (qIndex : ℕ)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ q:Fibre, q≠0 → 0<metric q q)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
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
    ∃ geo : MixedPriceGeometry atlas, ∃ collar : MaterialPhaseCollar atlas geo.window,
    (∀ i,tsupport (atlas.part i)⊆geo.window i) ∧
    (∀ i,(atlas.chart i).symm '' tsupport (atlas.cutoff i)⊆interior (geo.window i)) ∧
    ∀ countLoss:ℕ→ℝ≥0,
    ∃ tol₀ > (0:ℝ), ∀ tol > (0:ℝ), tol ≤ tol₀ →
    ∀ (observer : ℕ → ℕ), (∀ r, 1 ≤ observer r) →
      ∀ shapeOrder : ℕ, jointConnectionOrder n observer 1 ≤ shapeOrder →
    ∃ nominal > (0:ℝ), ∃ U : PrefixChartCollars atlas bCount, ∃ charge > (0:ℝ),
    (∀ G : ℕ, BufferedComponentInvoice («D»:=«D») (atlas:=atlas) (seed:=seed)
      (spray:=spray) (q:=installationRawColumn (n:=n) q) (σ:=χ)
      (weight:=weight) (weak:=weak) (fields:=fields) h₇ core copies U G charge) ∧
    ∀ rooms : FundedPolarChartCover atlas U (referencePolarPatch f),
    ∃ K > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ inverse : ℕ → ℝ, (∀ i, 0 < inverse i) ∧
    ∀ (loss : ℕ → SamplingLosses Test) (floor : ℕ → ℝ) (debit : ℕ → Pos) (allowance : Pos)
      {Tag : Type uReg} [Fintype Tag] (menu : HistoryMenu Tag Test) (tag : Tag) (extra : HistoryFloor),
    ∃ L α : ℝ, 0 < L ∧ 0 < α ∧
    ∃ (blocks : PhysicalTransferBlocks atlas) (guard : ℝ) (hg : 0 < guard),
      (∀ i, (blocks.block i).grade = Checks.outputGrade (blockExponent i) ∧
        (blocks.block i).ε = blockExponent i / 2048) ∧
      (∀ i, CorrectionSourceObservation atlas (blocks.block i)
        (max (jointConnectionOrder n observer i) (blocks.block (i+1)).grade)) ∧
      (∀ i, 4 * (16:ℝ) ≤ ((blocks.block i).velocityPrice:ℝ) ∧
        4 * 16 + (2:ℝ)^(blocks.block (i+1)).grade * (10 * 16^2) ≤ ((blocks.block i).comparisonPrice:ℝ)) ∧
    ∃ early > (0:ℝ),
    ∀ (quote : ℕ → RegisteredAtomicTier basis), (∀ i,(quote i).L_cnt=countLoss i) →
    ∀ (drift old wanted : ℕ → Pos), ∃ fixed > (0:ℝ), ∀ slopeBound : Pos,
    ∃ μ : ℝ, ∃ (hμ : 0 < μ) (unit : μ ≤ 1), μ ≤ (slopeBound:ℝ) ∧
    ∀ size : Pos, ∃ (F : M → CriticalEmbedding.E (criticalDim n)) (scale : Pos),
      (scale:ℝ) ≤ (size:ℝ) ∧ ∃ smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F,
      Topology.IsClosedEmbedding F ∧
      (∃ (analytic₀ : ℕ → ℝ) (ha₀ : ∀ i,0 < analytic₀ i),
        EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic₀)
          (hα:=ha₀) (guard:=guard) (hg:=hg) (fun x => s • height x) cb db F scale μ) ∧
      ConnectionSplitRows atlas shapeOrder early fixed F scale μ ∧
    ∀ c : «ι» → Model, ∃ small : (scale:ℝ) ≤ 1,
    CurrentPhysicalEllipticity g F ∧ ∀ late : ℕ → Pos,
      (¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) →
      ∃ (r : ℕ) (p : State), 0 < r ∧ p.amplitude ≤ (old r:ℝ) ∧
        p.amplitude ≤ (wanted r:ℝ) ∧ (1 < r → p.amplitude ≤ (late r:ℝ)) ∧
        PhysicalIterationStandard atlas c scale small blocks.block g F ((scale:ℝ)*μ) r p ∧
        ‖p.low atlas c scale‖ < guard ∧
        (blocks.block (r+1)).grade = samplingGrade r ∧
        4 * (16:ℝ) ≤ ((blocks.block r).velocityPrice:ℝ) ∧
        4 * 16 + (2:ℝ)^(blocks.block (r+1)).grade * (10 * 16^2) ≤ ((blocks.block r).comparisonPrice:ℝ) ∧
        PhysicalCorrectionOrderAt atlas c scale blocks.block g F μ L α guard r (jointConnectionOrder n observer r) p ∧
        OccupiedAtomicWideVisitAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
          (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (fields:=fields)
          (χ:=χ) (B:=B) (spray:=spray) (q:=q) (Register n) regLabel rooms tensor basis₀ chart
          metric nominal tol K η (inverse r) (drift r:ℝ) observer g F scale μ blocks c small r p ∧
        let windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ) := ⟨geo,fun _ _ _ => 0,fun _ _ => 1⟩
        let samp := fun i => atomicSampling (q:=qIndex) tensor dual basis atlas geo i (quote i)
        AtomicOwnerCentersAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
          (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (fields:=fields)
          (χ:=χ) (B:=B) (spray:=spray) (q:=q) rooms tensor basis₀ chart
          metric nominal tol K η (inverse r) (drift r:ℝ) observer g F scale μ blocks c small r p
          smooth hμ unit (samp r) windows ∧
        let offsets := fun i => (atomicTerminalWidth i).β
        let bill := wanted
        p.amplitude ≤ (bill r:ℝ) ∧
        (∃ analytic : ℕ → ℝ, (∀ i, 0 < analytic i ∧ analytic i ≤ (bill i:ℝ)) ∧
          (∀ i, 0 ≤ offsets i ∧ 2 * offsets i ≤ blockExponent i/4096) ∧
          p.amplitude ≤ finiteExitCap atlas blocks analytic guard hg r ∧
          ∃ (h : ℝ) (hh : 0 < h) (hh₁ : h < 1),
            (finiteExitSystem atlas c scale small blocks.block g F ((scale:ℝ)*μ) offsets
              (finiteExitCap atlas blocks analytic guard hg) guard).Reached
              (ExecutedPacketFamily atlas c scale small blocks.block g F ((scale:ℝ)*μ) offsets)
              (PhysicalIterationState.first h hh hh₁) r p) ∧
        (¬ PhysicalQuarticPacketSolve atlas c scale small blocks.block g F
          ((scale:ℝ)*μ) r (offsets r) p) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distance
  obtain ⟨geo,collar,carry,buy,aperture⟩ := registered_atomic_windows atlas
  refine ⟨geo,collar,carry,buy,?_⟩
  intro countLoss
  obtain ⟨tol₀,pos₀,obtainVisit⟩ := registered_atomic_occupied_at_loss.{uReg}
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (fields:=fields) (Test:=Test) qIndex tensor basis₀ chart charts
    metric positive dual basis geo collar carry hcb hdb cut refSmooth refImm rad geom rot
    smoothWeight regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices
    countLoss (fun i _ => atomicTerminalWidth i) distance
  refine ⟨tol₀,pos₀,?_⟩
  intro tol htol cap observer one shapeOrder depth
  obtain ⟨A,hA,U,invoice,hi,stored,select⟩ := obtainVisit tol htol cap observer one shapeOrder depth
  refine ⟨A,hA,U,invoice,hi,stored,?_⟩
  intro rooms
  obtain ⟨K,hK,enter⟩ := select rooms
  refine ⟨K,hK,?_⟩
  intro η hη bound
  obtain ⟨inverse,positiveInv,advance⟩ := enter η hη bound
  refine ⟨inverse,positiveInv,?_⟩
  intro loss floor debit allowance Tag finite menu tag extra
  obtain ⟨L,α,hL,hα,blocks,guard,hg,arith,source,blockBill,early,hEarly,proceed⟩ :=
    advance loss floor debit allowance menu tag extra
  refine ⟨L,α,hL,hα,blocks,guard,hg,arith,source,blockBill,early,hEarly,?_⟩
  intro quote locked drift old wanted
  obtain ⟨fixed,hf,install⟩ := proceed quote locked drift old wanted
  refine ⟨fixed,hf,?_⟩
  intro slopeBound
  obtain ⟨μ,hμ,unit,tiny,build⟩ := install slopeBound
  refine ⟨μ,hμ,unit,tiny,?_⟩
  intro size
  obtain ⟨F,scale,smallScale,smooth,embed,start,split,frame⟩ := build size
  refine ⟨F,scale,smallScale,smooth,embed,start,split,?_⟩
  intro c
  obtain ⟨small,elliptic,visit⟩ := frame c
  refine ⟨small,elliptic,?_⟩
  intro late absent
  obtain ⟨r,p,hr,under,request,after,standard,low,grade,velocity,comparison,correction,
    charged,paid,history,missing⟩ := visit late absent
  let windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ) := ⟨geo,fun _ _ _ => 0,fun _ _ => 1⟩
  let samp := atomicSampling (q:=qIndex) tensor dual basis atlas geo r (quote r)
  have centers := atomic_owner_centers_at
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (fields:=fields)
    (χ:=χ) (B:=B) (spray:=spray) (q:=q) (Register n) regLabel rooms tensor basis₀ chart
    metric A tol K η (inverse r) (drift r:ℝ) observer g F scale μ blocks c small r p
    smooth hμ unit samp windows aperture charged
  exact ⟨r,p,hr,under,request,after,standard,low,grade,velocity,comparison,correction,
    charged,centers,paid,history,missing⟩

#print axioms registered_atomic_occupied_centers
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
