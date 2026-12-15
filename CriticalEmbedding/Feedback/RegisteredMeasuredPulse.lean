import CriticalEmbedding.Feedback.RegisteredConnectionObstruction
import CriticalEmbedding.Feedback.RegisteredPrefixCurvature
import CriticalEmbedding.Feedback.RegisteredTerminalCurvature
import CriticalEmbedding.Feedback.RegisteredEarlyMaterialPrice
import CriticalEmbedding.Coefficients.NativePolarSeedElection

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
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "qFrame" => (criticalDim n-n)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation "ObsSize" => CriticalEmbedding.E (bCount+1)
local notation "axisWidth" => ((2*n-1)-n)
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "slowΦ" => masterSlowMap (fundedTorusAxis n) raw

/-- Every chosen geometric representative is paid before any visit. With
`full=false`, forget all but one representative, recovering the original
existential consumer. -/
def RegisteredOwnerRange {slots : ℕ} {U : PrefixChartCollars atlas slots} {patch : M → Set M}
    (rooms : FundedPolarChartCover atlas U patch) (full : Bool) (serve : M → M → Prop) : Prop :=
  if full then
    ∀ x a : M, a ∈ rooms.centers → x ∈ (atlas.chart (rooms.chart a)).source →
      atlas.chart (rooms.chart a) x ∈
        Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8) → serve x a
  else ∀ x : M, ∃ a∈rooms.centers, serve x a

theorem RegisteredOwnerRange.mono {slots : ℕ} {U : PrefixChartCollars atlas slots} {patch : M → Set M}
    {rooms : FundedPolarChartCover atlas U patch} {full : Bool} {P Q : M → M → Prop}
    (paid : RegisteredOwnerRange rooms full P)
    (map : ∀ x a, a∈rooms.centers → P x a → Q x a) : RegisteredOwnerRange rooms full Q := by
  cases full
  · change ∀ x : M, ∃ a∈rooms.centers, P x a at paid
    change ∀ x : M, ∃ a∈rooms.centers, Q x a
    intro x
    obtain ⟨a,mem,p⟩ := paid x
    exact ⟨a,mem,map x a mem p⟩
  · intro x a mem src core
    exact map x a mem (paid x a mem src core)

theorem RegisteredOwnerRange.of_all {slots : ℕ} {U : PrefixChartCollars atlas slots} {patch : M → Set M}
    {rooms : FundedPolarChartCover atlas U patch} {full : Bool} {P : M → M → Prop}
    (paid : ∀ x a : M, a ∈ rooms.centers → x ∈ (atlas.chart (rooms.chart a)).source →
      atlas.chart (rooms.chart a) x ∈
        Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8) → P x a) :
    RegisteredOwnerRange rooms full P := by
  cases full
  · change ∀ x : M, ∃ a∈rooms.centers, P x a
    intro x
    obtain ⟨a,ha,src,core⟩ := rooms.covers x
    exact ⟨a,ha,paid x a ha src core⟩
  · exact paid

private abbrev registered_spare_retained (full : Bool) (spare old : Prop) : Prop :=
  if full then spare ∧ old else old

private theorem registered_retain_spare (full : Bool) {spare old : Prop}
    (evidence : spare) (earlier : old) : registered_spare_retained full spare old := by
  cases full
  · exact earlier
  · exact ⟨evidence,earlier⟩

/-- The actual initial material point before any failed iterate is chosen.
The only preassigned objects in the comparison row are the original free packet,
the selected radius and the material charts. The late phase, point, frame and
actual installation are shared with the complete derivative, not priced anew. -/
def RegisteredPulseFor (full : Bool) (Reg Lab : Type*) [Fintype Lab]
    {U₀ : PrefixChartCollars atlas bCount} {patch : M → Set M}
    (rooms : FundedPolarChartCover atlas U₀ patch) (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (basis₀ : Module.Basis (Fin n) ℝ Model) (chart : «ι» → M) (tol nominal : ℝ)
    (F₀ : M → CriticalEmbedding.E (criticalDim n)) (e₀ : FiniteInstallationFamily.Scale) (μ₀ : ℝ) : Prop :=
  qFrame+n = criticalDim n ∧
  ∃ names : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Fin axisWidth),
  ∃ p : FiniteInstallationFamily.Scale, ∃ held:ℝ, 1≤held ∧
  RegisteredOwnerRange rooms full fun x a => ∀ C₀ : «ι»→Model,∃ y:Model,
    let i := rooms.chart a
    let c := chart i
    let e := extChartAt IM c
    let center := C₀ i
    let point := center+(e₀:ℝ) • y
    point∈e.target ∧ point=atlas.chart i x ∧ e.symm point=x ∧
    point∈Metric.ball (atlas.chart i a) (rooms.radius a/8) ∧
    ∃ (w : Window Reg Lab (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n))
      (frame : OldFrame n (criticalDim n) qFrame)
      (unit : CriticalEmbedding.E axisWidth ≃ₗᵢ[ℝ] Nrm (e.symm point)),
    let V := (fun z : Model => center+(e₀:ℝ) • z) ⁻¹' Metric.ball (atlas.chart i a) (rooms.radius a/8)
    let nativeF := nativePosition (F₀ ∘ ((atlas.chart i).symm:Model→M)) center e₀
    let fv := terminalCarrierFrame w frame
    let strength := terminalHeldStrength frame w.C
    let actual := physicalMaterialShapeRow tensor w.μ nativeF fv strength
    let columns := physicalShapeColumns fv strength
    let u₀ := e (e.symm point)
    let angle := centeredMaterialAngle slowΦ (e₀:ℝ) (e.symm point)
    let pulse := (p:ℝ)⁻¹*(recipe held).pulsePhase (e.symm point)
    let mark := (u₀,angle,pulse)
    let packet := freeMaterialPacket basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q c
    let join := joinPacketOperators (P₀:=ObsSize) (W₀:=Amb)
      (chartMaterialStressFrame tensor basis₀ c).symm.toContinuousLinearMap
    let carrier := completeObservationMap names (Nrm (e.symm point)) unit
    let includeAngle := (ContinuousLinearMap.inr ℝ Model ((Fin (n/20)→ℝ)×ℝ)).comp
      (ContinuousLinearMap.inl ℝ (Fin (n/20)→ℝ) ℝ)
    let speed := fderiv ℝ (slowΦ ∘ e.symm) u₀
    let row := carrier.comp (join (packet mark))
    let fast := (ContinuousLinearMap.compL ℝ Fibre (ObsSize×Amb) ObsOut carrier).comp
      (join.comp ((fderiv ℝ packet mark).comp (includeAngle.comp speed)))
    registered_spare_retained full
      (∀ l, frame.kind (names.symm (.inr (.inr l))) = .spare) <|
    ‖row‖ ≤ nominal ∧ ‖fast‖ ≤ nominal ∧
    w.μ=μ₀ ∧ w.scale=e₀ ∧ w.center=center ∧ w.C=held ∧
    (∀ v∈V,
      LinearMap.range (frame.frame v).toLinearMap = firstJetNormal (fderiv ℝ w.old v) ∧
      (∀ l, frame.kind l=.ordinary → 0≤frame.cutoff l v ∧ frame.cutoff l v≤1) ∧
      fderiv ℝ nativeF v = fderiv ℝ (w.old+w.Z) v) ∧
    (∀ k v, v∈V → DifferentiableAt ℝ (columns k) v ∧ columns k v∈firstJetNormal (fderiv ℝ nativeF v) ∧
      ‖columns k v‖≤2 ∧ ‖fderiv ℝ (columns k) v‖≤2) ∧
    DifferentiableAt ℝ actual y ∧
    Dist.dist (physicalShapeJetAt actual y) (row,fast) ≤ 3*tol/8

abbrev RegisteredPulseAt (Reg Lab : Type*) [Fintype Lab]
    {U₀ : PrefixChartCollars atlas bCount} {patch : M → Set M}
    (rooms : FundedPolarChartCover atlas U₀ patch) (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (basis₀ : Module.Basis (Fin n) ℝ Model) (chart : «ι» → M) (tol nominal : ℝ)
    (F₀ : M → CriticalEmbedding.E (criticalDim n)) (e₀ : FiniteInstallationFamily.Scale) (μ₀ : ℝ) : Prop :=
  RegisteredPulseFor («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
    false Reg Lab rooms tensor basis₀ chart tol nominal F₀ e₀ μ₀

private abbrev registeredWindowFromValid {Reg Lab : Type*} [Fintype Lab] {slots J : ℕ}
    {w : Window Reg Lab (Fin slots) (Fin 2) n (criticalDim n) (criticalDim n)}
    {K Ω : Set Model} {init : MainPacket.Event Lab (criticalDim n) → ℝ}
    (_good : w.Valid J K Ω init) := w

include hh seed q spray rawSmooth core copies in
theorem elect_curvature_with_registered_pulse_for (full : Bool) (observer : ℕ → ℕ) (shapeOrder : ℕ)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (tol : ℝ) (tolPos : 0<tol)
    (buy : jointConnectionOrder n observer 1 ≤ shapeOrder)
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
    ∃ nominal > (0:ℝ), ∃ U : PrefixChartCollars atlas bCount, ∃ charge > (0:ℝ),
    (∀ G : ℕ, BufferedComponentInvoice («D»:=«D») (atlas:=atlas) (seed:=seed)
      (spray:=spray) (q:=installationRawColumn (n:=n) q) (σ:=χ)
      (weight:=weight) (weak:=weak) (fields:=fields) h₇ core copies U G charge) ∧
    ∀ rooms : FundedPolarChartCover atlas U (referencePolarPatch f),
      ConnectionInstallationUnder (jointConnectionOrder n observer) atlas g h₇
        (fun x => s • height x) cb db shapeOrder
        (fun early fixed Fstar e μ => ConnectionCurvatureRows atlas shapeOrder early fixed Fstar e μ ∧
          RegisteredPulseFor («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
           (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
           (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
           full (Register n) regLabel rooms tensor basis₀ chart tol nominal Fstar e μ) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distance
  obtain ⟨nominal,pricePos,priceAt⟩ := registered_early_material_price
    (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (fields:=fields)
    atlas tensor basis₀ chart charts smoothWeight hd hsf hds solved
  obtain ⟨metric,mpos,half,allowance,_⟩ := exists_prepaid_weight_geometry g atlas
  obtain ⟨U,charge,chargePos,billed,installAt⟩ := elect_original_components_before_blocks
    (atlas:=atlas) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (fun G => G) (fun _ => le_rfl) shapeOrder refSmooth refImm regular ranged hsf hds hd outer layer
    (@firsts) hn hz solved prices
  obtain ⟨L,α,roomCap,hL,hα,hRoom,room₁,buyOrder⟩ := prepaid_registered_connection_order_for
    (jointConnectionOrder n observer) (fun _ => le_max_left _ _) atlas cut g
  obtain ⟨early,earlyPos,chartPrices⟩ := elected_original_atlas_terminal_price_before_history
    («D»:=«D») (seed:=seed) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (atlas₁:=atlas) (B₁:=B) (spr₁:=spray) (q₁:=q)
    (shapeOrder+1) U charge chargePos.le rawSmooth hsf hd hds
  refine ⟨nominal,pricePos,U,charge,chargePos,billed,?_⟩
  intro rooms
  have shapePositive : 1 ≤ shapeOrder := by
    refine le_trans ?_ buy
    exact le_trans (show 1 ≤ observer 1+514 by omega) (le_max_right _ _)
  let Idx:=↥rooms.centers
  let ec (anchor:Idx):=atlas.chart (rooms.chart anchor.1)
  let K (anchor:Idx):=Metric.closedBall ((ec anchor) anchor.1) (rooms.radius anchor.1/8)
  let Ω (anchor:Idx):=Metric.ball ((ec anchor) anchor.1) (rooms.radius anchor.1/4)
  have nested (anchor:Idx):K anchor⊆Ω anchor:=
    Metric.closedBall_subset_ball (by linarith only [rooms.positive anchor.1])
  have target (anchor:Idx):Ω anchor⊆(ec anchor).target:=by
    intro x hx
    have inside:=rooms.supported anchor.1 x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show rooms.radius anchor.1/4≤rooms.radius anchor.1 by
        linarith only [rooms.positive anchor.1]) hx))
    exact U.patch_target _ inside.1
  obtain ⟨minimum,oneMinimum,summer⟩:=exists_elected_shape_atlas_room («D»:=«D») (seed:=seed)
    (spray:=spray) (q:=installationRawColumn (n:=n) q) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (h:=qFrame) tensor rawSmooth ec (fun a=>atlas.smoothChart (rooms.chart a.1))
    shapeOrder shapePositive K Ω (fun _=>isCompact_closedBall _ _) (fun _=>Metric.isOpen_ball)
    nested target (fun _=>charge) (fun _=>tol/2) (fun _=>chargePos.le) (fun _=>half_pos tolPos)
  have valid (i:«ι»):tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target:=by
    simpa only [←charts i] using atlas.supportCutoff i
  let outputPrice:=completePacketOutputBound bCount axisWidth
  let ratioPurchase:=original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=fun _ _=>1)
    (baseField:=B) (spray:=spray) (parameter:=q) atlas chart tensor basis₀
    (fun i x=>(fields.2.1 i x).2) smoothWeight rawSmooth hd hsf hds solved.2.1 valid
    outputPrice ((tol/2)/4) (completePacketOutputBound_pos _ _).le (by positivity)
  have ratioPositive:0<ratioPurchase.choose:=ratioPurchase.choose_spec.1
  have sizeTarget := inventory_target_size (M:=M) (n:=n) (pos:=pos) «D»
  have dim : qFrame+n = criticalDim n := by omega
  let names : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Fin axisWidth) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit]
      omega)
  let fraction := fun j : Fin bCount => donorFraction χ
    (upperSiteLabel (p:=bCount+1) (d:=siteColorBound (oldDegree n))) j.castSucc
  have boundCut (j : Fin bCount) (x : M) : |fraction j x|≤1 := by
    have h := donorFraction_range χ ranged upperSiteLabel j.castSucc x
    rw [abs_of_nonneg (show 0 ≤ fraction j x from h.1)]
    exact h.2
  refine ⟨metric,mpos,half,allowance,L,α,roomCap,hL,hα,hRoom,room₁,early,earlyPos,?_⟩
  intro bl G radius positive within
  have current : (bl.block 0).grade ≤ G :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨gate,gpos,service⟩ := buyOrder bl radius positive within
  refine ⟨gate,gpos,?_⟩
  intro fine finePos same
  obtain ⟨lowerHeld,_,rates⟩ := installAt bl G current le_rfl
    (weightInitialAllowance fine metric) (weightInitialAllowance_pos finePos mpos)
    radius positive metric allowance (min_le_right _ _)
  let held:=max minimum lowerHeld
  have heldPos:1≤held:=oneMinimum.trans (le_max_left _ _)
  obtain ⟨initialPrice,hi,upper,lower,hl,stages,hs,column,hcol,fund,hfund,hist,fees,bill,hbill,chooseRatio⟩ :=
    rates held (le_max_right _ _)
  let d₁ := recipe held
  have ph := contMDiff_pi_module_iff.mp solved.2.1
  obtain ⟨axisPrice,haxis,axisMax,hAxisMax,buyAxes⟩ := rooms.axis_pulse_prices (k:=4) (q:=qFrame)
    G d₁.phase d₁.pulsePhase (fun j => ph j.castSucc) (ph (Fin.last bCount))
    upper lower initialPrice column hl hi hcol.le
  obtain ⟨cutMax,hcutMax,_,cutPaid⟩ := rooms.cutoff_price G fraction
    (fun j => donorFraction_smooth χ regular upperSiteLabel j.castSucc) boundCut
  let costs:=fun k:↥rooms.centers=>fundedShapePrices (fees (rooms.chart k.1)) (hist (rooms.chart k.1))
    shapeOrder bCount qFrame upper lower hl ⟨column,hcol.le⟩ ⟨bill,hbill⟩ ⟨axisPrice,haxis.le⟩ 2
  obtain ⟨tiny,htiny,modelFee,hmodelFee,shape⟩:=summer held (le_max_left _ _) costs
  obtain ⟨reader,threshold,readerPos,thresholdPos,columnFit,t₀,posT,aMax,posA,_,_,spend⟩:=
    finite_two_column_schedule (n:=n) (d:=criticalDim n) (p:=criticalDim n) (q:=qFrame)
      (Reg:=Register n) (Lab:=regLabel) (Donor:=Fin bCount) (Copy:=Fin 2)
      costs axisPrice tiny modelFee haxis.le htiny hmodelFee
  obtain ⟨late,latePos,r₁,hr₁,prefixPaid⟩ := original_prefix_window_before_chart_grade U (recipe held)
    (fun i => ph i.castSucc) (ph (Fin.last bCount)) shapeOrder upper lower initialPrice stages
    hl ((by norm_num : (0:ℝ) ≤ 2).trans hi) hs.le
  obtain ⟨r₂,hr₂,a₂,ha₂,terminal⟩ := chartPrices hist
  refine ⟨late,latePos,?_⟩
  intro slopeBound live
  obtain ⟨τ,hτ,capRatio,t,ht,maxA,hmax,allSmall,fee,hfee,atAmplitude⟩ :=
    chooseRatio (min (min r₁ r₂) (min t₀ (ratioPurchase.choose/2)))
      (lt_min (lt_min hr₁ hr₂) (lt_min posT (half_pos ratioPositive)))
      (min (min (min slopeBound a₂) 1) (min axisMax aMax))
      (lt_min (lt_min (lt_min live ha₂) zero_lt_one) (lt_min hAxisMax posA))
  have ratio:=capRatio.trans (min_le_left _ _)
  have scheduleRatio:τ≤t₀:=capRatio.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ratioSmall:τ<ratioPurchase.choose:=lt_of_le_of_lt
    (capRatio.trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self ratioPositive)
  have smallBound := allSmall.trans (min_le_left _ _)
  have below := smallBound.trans (min_le_left _ _)
  have smallA := smallBound.trans (min_le_right _ _)
  let a := maxA/2
  have inside : a ∈ Ioo (0:ℝ) maxA := ⟨half_pos hmax,half_lt_self hmax⟩
  have unitA : a ∈ Ioc (0:ℝ) 1 := ⟨inside.1,inside.2.le.trans smallA⟩
  obtain ⟨η,hη,u,pl,history⟩ := atAmplitude a inside
  have hμ : 0 < a * totalRatio τ t :=
    mul_pos inside.1 (mul_pos hτ.1 (Finset.prod_pos fun j _ => (ht j).1))
  have le : a * totalRatio τ t ≤ a :=
    mul_le_of_le_one_right inside.1.le
      ((mul_le_of_le_one_right hτ.1.le
        (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans hτ.2)
  have unit := le.trans unitA.2
  have tight := le.trans (inside.2.le.trans below)
  refine ⟨a * totalRatio τ t,⟨hμ,unit⟩,tight.trans (min_le_left _ _),?_⟩
  intro bound boundPos
  let bank := criticalHistoryColumns «D» h₇ (col held u pl)
  let beginMap := criticalF u
  obtain ⟨seeds⟩ := exists_original_polar_seeds «D» raw z m ρ θ ds χ ε held weight weak fields
    u height s h₇ pl.smooth hh pl.immersive pl.door rooms names refSmooth refImm
  obtain ⟨_,last,lastPos,allCenters⟩ := OriginalPolarSeeds.original_terminal_width
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=χ) (strength:=held) (weight:=weight)
    (u:=u) (materialHeight:=height) (h₀:=s) (h₇:=h₇) (hu:=pl.smooth) (heightSmooth:=hh)
    (hi:=pl.immersive) (door:=pl.door) (weak:=weak) (fields:=fields)
    (names:=names) (rooms:=rooms) (seeds:=seeds)
    (Radii:=fun _ _ => 1) (baseField:=B) (spray:=spray) (parameter:=q)
    tensor basis₀ refSmooth refImm rawSmooth hd hsf hds solved.2.1 smoothWeight chart charts
    outputPrice ((tol/2)/4) (completePacketOutputBound_pos _ _).le (by positivity)
  obtain ⟨basisMax,hbasis,basisRows⟩ := rooms.axis_initial_width (d:=d₁) (b:=bank)
    seeds.critical pl.graph_smooth seeds.regular G
  obtain ⟨bmax,hbmax,graph⟩ := prefixPaid a τ t ⟨inside.1,inside.2.le.trans smallA⟩ hτ
    (ratio.trans (min_le_left _ _)) ht bank beginMap pl.graph_smooth
  obtain ⟨base,allBounds,unitBase,_,width,p,e,payment,doors,narrow,small,installed,measured,rows,
    _,_,err,ini,stagesAt,cap,capBound,reads,starts,windows⟩ :=
    (OriginalTightSeedHistoryWithAllRowsAtOrder.embedded_start
      (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=bl) (U:=U) (pl:=pl)
      (analytic:=weightInitialAllowance fine metric)
      (hα:=weightInitialAllowance_pos finePos mpos) (guard:=radius) (hg:=positive)
      current history hτ ht unitA same
      (min (min bound bmax) (min (min cutMax basisMax) (last/2)))
      (lt_min (lt_min boundPos hbmax) (lt_min (lt_min hcutMax hbasis) (half_pos lastPos))) distance).2.2
  have baseSmall:=allBounds.trans (min_le_left _ _)
  let amplitude₀ := fun i : Fin bCount => a * prefixRatio t i.castSucc
  let pulse₀ := a * (pulseR t)
  let initial₀ := referenceGraph u physicalHeight s
  let data₀ := recipe held
  let columns₀ := col held u pl
  have valid₀ := actualGraphColumns_valid data₀ f u physicalHeight s pl.smooth
    (inventoryHeight_smooth «D» hh) pl.immersive pl.door weak member₄
    (fun i x => And.right ((And.left (And.right fields)) i x))
    (And.left (And.right (And.right (And.right (And.right fields)))))
  let prior₀ := realize (n:=n) data₀ columns₀ initial₀ width amplitude₀ p pulse₀ bCount
  have carry₀ := realize_carries data₀ columns₀ initial₀ width amplitude₀ p pulse₀ valid₀ doors bCount
  let clock₀ := incomingPulseMark data₀ columns₀ initial₀ prior₀ valid₀ carry₀ p
  let phase₀ := fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (clock₀ x)
  let lift₀ := fun x : M => LinearIsometry.comp
    (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
    (HistoryCoordinates.realizedTerminalSplit data₀ f u physicalHeight s pl.smooth (inventoryHeight_smooth «D» hh)
      pl.immersive pl.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x))
      (And.left (And.right (And.right (And.right (And.right fields)))))
      width amplitude₀ p pulse₀ doors x)
  obtain ⟨_,_,_,relative,_⟩ := installed.2.2.2.2 (fun _ => 0)
  refine ⟨_,e,narrow.trans ((min_le_left _ _).trans (min_le_left _ _)),small,installed,measured,
    service _ e _ hμ unit installed.1 relative ?_,?_,?_⟩
  · intro centers i y hy j hj order
    have enough : j ≤ G := (order.trans buy).trans
      ((Nat.le_succ shapeOrder).trans (le_max_left _ _))
    exact rows centers i y hy j hj enough
  · intro centers i y seen k hk
    obtain ⟨good,covered,_,_,old,_,whole,_⟩ := windows i (centers i)
    have visible : centers i + (e:ℝ) • y ∈ tsupport (atlas.cutoff i) := by
      change y ∈ tsupport (nativeOuterCutoff (atlas.cutoff i) (centers i) e) at seen
      rwa [nativeOuterCutoff_tsupport] at seen
    have gradeOK : shapeOrder+1 ≤ G := le_max_left _ _
    have jets := terminal i (ord t) (pulseR t) (termR τ t) held phase₀ lift₀ _ rfl
      (original_window_lower_order good gradeOK) covered
      (ratio.trans (min_le_right _ _)) (tight.trans (min_le_right _ _))
    exact graph G gradeOK (installedQuarticAmplitude atlas bl (weightInitialAllowance fine metric)
        radius positive/4) err column base width p e (baseSmall.trans (min_le_right _ _)) unitBase ini
      stagesAt payment i (centers i) (Register n) _ (Fin bCount) (Fin 2) _ _ _ _ good rfl old _ _
      whole early jets y visible (U.observes i visible) k hk

  · let entry := installedQuarticAmplitude atlas bl (weightInitialAllowance fine metric) radius positive
    have ampOne:entry≤1:=
      (installedQuarticAmplitude_spec atlas bl (weightInitialAllowance fine metric)
        (weightInitialAllowance_pos finePos mpos) radius positive).2.1.le
    have preCut := ((allBounds.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
    have preBasis := ((allBounds.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
    have allLater := (allBounds.trans (min_le_right _ _)).trans (min_le_right _ _)
    have physicalRates := paid_chart_rate_identities U d₁ bank beginMap _ t τ (entry/4)
      a base width p e payment
    let slope := a/(base:ℝ)
    have ordinaryRates : amplitude₀=(fun i => slope*(width i:ℝ)) := physicalRates.1
    have pulseRate : pulse₀=slope*(p:ℝ) := physicalRates.2.1
    have readSlope i : PrefixChartReadings d₁ bank beginMap (atlas.chart i) (U.patch i) G width p
        (fun j => slope*(width j:ℝ)) (slope*(p:ℝ)) slope upper lower column cap := by
      rw [←ordinaryRates,←pulseRate]
      exact reads i
    have prior (j : ℕ) (hj : j≤bCount) : (previousWidth base width j:ℝ)≤base := by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        let l : Fin bCount := ⟨j,by omega⟩
        rw [show j+1=l.val+1 from rfl,previousWidth_succ]
        exact (payment.ordinary_nesting l).trans (ih (by omega))
    have pulse := payment.pulse_nesting.trans (prior bCount le_rfl)
    have terminalWidth : (e:ℝ)≤p := by
      simpa only [one_mul] using (div_le_iff₀ p.property).mp (physicalRates.2.2.2.symm.trans_le hτ.2)
    have smaller := lt_of_le_of_lt (terminalWidth.trans (pulse.trans allLater)) (half_lt_self lastPos)
    have feesAt := allCenters e p (physicalRates.2.2.2.symm.trans_lt ratioSmall) smaller
    have paidCut := cutPaid p (pulse.trans preCut)
    have validAt := (critical_history_valid «D» h₇ data₀ columns₀ u height s).mpr valid₀
    have pulseA := (inside.2.le.trans allSmall).trans ((min_le_right _ _).trans (min_le_left _ _))
    have post := buyAxes d₁ bank beginMap rfl rfl validAt seeds.critical base width p a err stages cap unitBase
      inside.1 pulseA payment.ordinary_nesting payment.pulse_nesting ini
      (fun i => stagesAt.1 i bCount le_rfl) readSlope
    have actualFees:=spend τ a entry cap t ⟨hτ.1,scheduleRatio⟩
      ⟨inside.1,(inside.2.le.trans allSmall).trans ((min_le_right _ _).trans (min_le_right _ _))⟩ ht ampOne capBound
    have preg := original_prefix_smooth_immersions (hh:=hh) (place:=pl)
      (width:=width) (pulseWidth:=p) (doors:=doors) refSmooth refImm regular ranged (lt_of_lt_of_le zero_lt_one heldPos) solved
      (bCount+1) le_rfl
    refine ⟨dim,names,p,held,heldPos,?_⟩
    refine RegisteredOwnerRange.of_all ?_
    intro x anchor ha source insideWindow centers
    let i₀ := rooms.chart anchor
    let y := (e:ℝ)⁻¹ • (atlas.chart i₀ x - centers i₀)
    have value : centers i₀+(e:ℝ) • y = atlas.chart i₀ x := by
      dsimp only [y]
      rw [smul_smul,mul_inv_cancel₀ e.property.ne',one_smul]
      abel
    have hy : centers i₀+(e:ℝ) • y ∈ (extChartAt IM (chart i₀)).target := by
      rw [value,←charts i₀]
      exact (atlas.chart i₀).map_source source
    have location : (extChartAt IM (chart i₀)).symm (centers i₀+(e:ℝ) • y)=x := by
      rw [value,←charts i₀]
      exact (atlas.chart i₀).left_inv source
    have original := funded_polar_cutoff_full_jet_at_seed_price («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=χ) (strength:=held) (weight:=weight) (u:=u) (materialHeight:=height) (h₀:=s) (h₇:=h₇)
      (hu:=pl.smooth) (heightSmooth:=hh) (hi:=pl.immersive) (door:=pl.door) (weak:=weak) (fields:=fields)
      (radii:=width) (slopes:=amplitude₀) (rp:=p) (up:=pulse₀) (polarGap:=doors)
      (names:=names) (rooms:=rooms) (seeds:=seeds) (Radii:=fun _ _=>1) (baseField:=B) (spray:=spray)
      (parameter:=q) («ord»:=ord t) (pulseRatio:=pulseR t) (terminalRatio:=termR τ t)
      tensor refSmooth rawSmooth solved.2.1 heldPos ranged (fun l => (layer l).1) basis₀ g
      refImm rad geom rot hd hsf hds smoothWeight chart charts anchor
    have selected := original.2 (centers i₀) e y hy (by rw [value]; exact Metric.ball_subset_closedBall insideWindow)
    have validCut : tsupport (atlas.cutoff i₀)⊆(extChartAt IM (chart i₀)).target := by
      rw [←charts i₀]
      exact atlas.supportCutoff i₀
    have positivePrice := fundedObservationPrices_positive basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
      (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i₀) tensor smoothWeight
      rawSmooth hd hsf hds solved.2.1 (originalCutoffBody atlas chart i₀)
      (originalCutoffBody_compact atlas chart i₀ validCut) (originalCutoffBody_source atlas chart i₀ validCut)
    have operator := ElectedFullJetReadAt.complete_operator («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=χ) (strength:=held) (weight:=weight) (u:=u) (height:=physicalHeight) (h₀:=s)
      (hu:=pl.smooth) (hh:=inventoryHeight_smooth «D» hh) (hi:=pl.immersive) (door:=pl.door)
      (weak:=weak) (fields:=fields) (radii:=width) (slopes:=amplitude₀) (rp:=p) (up:=pulse₀)
      (gap:=doors) (names:=names) (S:=seeds.original anchor) (basis:=seeds.basis anchor)
      (Radii:=fun _ _=>1) (baseField:=B) (spray:=spray) (parameter:=q)
      («ord»:=ord t) (pulseRatio:=pulseR t) (terminalRatio:=termR τ t)
      tensor basis₀ (chart i₀) (centers i₀) e y hy _ _ _
      positivePrice.1.le positivePrice.2.le original.1.le selected
    refine ⟨y,?_⟩
    intro i loc inv center point
    refine ⟨hy,value,location,by rw [show point=atlas.chart i x from value]; exact insideWindow,?_⟩
    let k : Idx := ⟨anchor,ha⟩
    have stage := rooms.stage_collars anchor
    have region := stage.2.2.2.2.2.2.1 0
    have startsInChart := stage.2.2.2.2.2.2.2.2.1
    have support := stage.2.2.2.2.2.2.2.2.2
    have toInitial :
        Metric.ball (atlas.chart i anchor) (FundedPolarChartCover.collarRadius (rooms.radius anchor) 0)
          ⊆ U.domain i 0 := fun z hz =>
        U.patch_subset_domain _ (Nat.zero_le bCount) ((support z (startsInChart (region hz))).1)
    have input := ordinary_start_in_room (ini i).1 toInitial
    have seedRows := basisRows base preBasis anchor ha slope upper lower initialPrice err hi input
    have axisPaid := post anchor ha seedRows
    have amounts := actualFees.2 k
    have acquired := funded_measured_columns_and_jet_with_normals (hh:=hh) (place:=pl)
      (width:=width) (pulseWidth:=p) (names:=names) (rooms:=rooms) (seeds:=seeds) (doors:=doors)
      (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
      tensor anchor center (starts i center) shapeOrder shapePositive (le_max_left _ _)
      slope upper lower (div_pos inside.1 base.property) hl ⟨column,hcol.le⟩ ⟨bill,hbill⟩ ⟨axisPrice,haxis.le⟩
      (hist i) (fees i) (tol/2) tiny modelFee (threshold k) (reader k)
      regular ranged outer layer solved installed.1 preg.1 preg.2 ordinaryRates pulseRate
      physicalRates.2.2.1 physicalRates.2.2.2 (pulse.trans unitBase) actualFees.1
      amounts.1 amounts.2.1 amounts.2.2.1 amounts.2.2.2
      (shape k) (columnFit k) (windows i center) (reads i)
      (by
        have ordinaryAt (j : Fin bCount) :
            a / (base:ℝ) * (width j:ℝ) = a * prefixRatio t j.castSucc :=
          (congrFun physicalRates.1 j).symm
        have pulseAt : a / (base:ℝ) * (p:ℝ) = a * prefixRatio t (Fin.last bCount) :=
          physicalRates.2.1.symm
        simpa only [ordinaryAt,pulseAt] using! axisPaid) (paidCut anchor)
    have native := OriginalPolarShapeJetAt.frozen_target (width:=width) (pulseWidth:=p) (names:=names)
      (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=pl) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
      tensor basis₀ i loc anchor (charts i) center (starts i center) (tol/2) acquired.2.2 y hy _ _ _
      operator (feesAt anchor ha).le (show center+(e:ℝ) • y ∈
        Metric.ball (atlas.chart i anchor) (rooms.radius anchor/8) from value.symm ▸ insideWindow)
    have frozen := original_polar_frozen_packet (width:=width) (pulseWidth:=p)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=pl) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=e)
      tensor basis₀ i loc anchor (charts i) center y hy solved heldPos ranged (fun l => (layer l).1)
      refImm rad geom rot hd hsf hds smoothWeight
    obtain ⟨good,_⟩:=windows i center
    let w:=registeredWindowFromValid good
    let frame:=measuredPolarFrame «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
      pl.smooth hh pl.immersive pl.door rooms names seeds width amplitude₀ p pulse₀ doors anchor
      ((atlas.chart i).symm:Model→M) w.point
    refine ⟨w,frame,seeds.basis anchor (inv.symm point),?_⟩
    intro V nativeF fv strength actual columns u₀ angle pulse₁ mark packet join carrier includeAngle speed row fast
    have whole : point ∈ Metric.closedBall (atlas.chart i anchor) (rooms.radius anchor) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball
        (by linarith only [rooms.positive anchor]) (value.symm ▸ insideWindow))
    have atCut : point ∈ tsupport (atlas.cutoff i) :=
      subset_tsupport _ ((rooms.supported anchor _ whole).2.1.trans_ne one_ne_zero)
    have priceBoth := priceAt i (inv.symm point) ⟨point,atCut,rfl⟩ e pulse₁ names
      (seeds.basis anchor (inv.symm point))
    have spare : ∀ l, frame.kind (names.symm (.inr (.inr l))) = .spare :=
      measured_polar_weak_kind «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
        pl.smooth hh pl.immersive pl.door rooms names seeds width amplitude₀ p pulse₀ doors anchor
        ((atlas.chart i).symm:Model→M) w.point
    refine registered_retain_spare full spare ?_
    refine ⟨priceBoth.1,priceBoth.2,rfl,rfl,rfl,rfl,acquired.1.2.2,acquired.2.1,native.1,?_⟩
    have price:=native.2
    rw [frozen.1,frozen.2] at price
    exact price.le.trans (by linarith)

include hh seed q spray rawSmooth core copies in
theorem elect_curvature_with_registered_pulse (observer : ℕ → ℕ) (shapeOrder : ℕ)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (tol : ℝ) (tolPos : 0<tol)
    (buy : jointConnectionOrder n observer 1 ≤ shapeOrder)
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
    ∃ nominal > (0:ℝ), ∃ U : PrefixChartCollars atlas bCount, ∃ charge > (0:ℝ),
    (∀ G : ℕ, BufferedComponentInvoice («D»:=«D») (atlas:=atlas) (seed:=seed)
      (spray:=spray) (q:=installationRawColumn (n:=n) q) (σ:=χ)
      (weight:=weight) (weak:=weak) (fields:=fields) h₇ core copies U G charge) ∧
    ∀ rooms : FundedPolarChartCover atlas U (referencePolarPatch f),
      ConnectionInstallationUnder (jointConnectionOrder n observer) atlas g h₇
        (fun x => s • height x) cb db shapeOrder
        (fun early fixed Fstar e μ => ConnectionCurvatureRows atlas shapeOrder early fixed Fstar e μ ∧
          RegisteredPulseAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
           (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
           (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=q)
           (Register n) regLabel rooms tensor basis₀ chart tol nominal Fstar e μ) := by
  exact elect_curvature_with_registered_pulse_for
    (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (atlas:=atlas) false observer shapeOrder tensor basis₀ chart charts tol tolPos buy cut refSmooth refImm
    rad geom rot smoothWeight regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices

#print axioms elect_curvature_with_registered_pulse_for
#print axioms elect_curvature_with_registered_pulse
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
