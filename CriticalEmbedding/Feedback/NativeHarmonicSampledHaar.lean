import CriticalEmbedding.Feedback.RadialPaidObstruction
import CriticalEmbedding.Feedback.NativeHarmonicAngularWindow

/-!
# A fixed signed family at a reached window

Coordinates and sampling labels come from one family of anchors. The live
stress may depend on the reached chart. The comparison on the entire open
ball uses the same chart and the original unreduced pulse.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing Convergence.RegisteredGridSpectrum CriticalEmbedding.NewBatch09
open Endpoint.PrimaryGaussianTransport NewBatch01 NewBatch06 Correction.IntegerCarriers
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Incidence Incidence.OldRows Incidence.OldClassification NativeStress Stress
open scoped Classical ContDiff Topology BigOperators NNReal MeasureTheory
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

universe uM uL

variable {n : ℕ} {M : Type uM} {L : Type uL} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {t : ℝ // 0 < t}
section Reports
open Metric

local notation "X" => CriticalEmbedding.E n
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {atlas : BufferedScalarAtlas L n M} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {chart : L → M} {shellRadius : ℝ}
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

variable {labels : Fin (criticalDim n-n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {ledger : OriginalTerminalTemplates (names:=labels) (atlas:=atlas) (g:=g) (spray:=spray)
    (q:=parameter) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
    (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (fun _ _ k ↦ nativeSamplingUnitBall k) shellRadius}

open Convergence.RegisteredGridSpectrum


local notation "Vg" => StressCoordinateModel n
local notation "RawSpace" => (CriticalEmbedding.E (inv.beforePulse+1) × ReferenceAmbient n)
local notation "Output" => CriticalEmbedding.E (criticalDim n-n)
local notation "Host" => (HeldChartMark Model (n/20) × Vg)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,Model) M)
local notation "Nrm" => normalSpace (I:=𝓘(ℝ,Model)) f

variable {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ shellRadius}
  (bank : ledger.Anchors δ₀ positive tiny)

private theorem sampled_physical_pair
    (i : L) (x : M) (hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source)
    (angle : Fin (n/20) → ℝ) (time : ℝ) (kernel : Set (Old x))
    (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm u) :
    let tensor := registeredMaterialTensor n
    let mark := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,time)
    let stamp := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,nominalPulseRepresentative time)
    let core := nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor g
      (originalCutoffBody atlas chart i)
    let shape := nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor
    let fast := nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor
    let frame := completeObservationMap labels (Nrm x) (frames x)
    let nominal := (frame.comp (shape mark),
      ((ContinuousLinearMap.compL ℝ Vg RawSpace Output) frame).comp (fast mark))
    ∀ (a : ledger.Address i true) (v : Vg),
      a.physicalAt ledger x hx stamp kernel frames v → a.nominalJetPair ledger = nominal := by
  intro tensor mark stamp core shape fast frame nominal
  let observe := fun (u : M) (pair : (Vg →L[ℝ] RawSpace) × (Model →L[ℝ] Vg →L[ℝ] RawSpace)) =>
    let T := completeObservationMap labels (Nrm u) (frames u)
    (T.comp pair.1, ((ContinuousLinearMap.compL ℝ Vg RawSpace Output) T).comp pair.2)
  have period : (shape stamp,fast stamp) = (shape mark,fast mark) :=
    nominalPacket_on_closed_representative basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2)
      (chart i) tensor ((extChartAt 𝓘(ℝ,Model) (chart i)) x) angle time
  have reached : observe ((extChartAt 𝓘(ℝ,Model) (chart i)).symm stamp.1)
      (shape stamp,fast stamp) = nominal :=
    congrArg₂ observe ((extChartAt 𝓘(ℝ,Model) (chart i)).left_inv hx) period
  let physical := fun w : Host =>
    observe ((extChartAt 𝓘(ℝ,Model) (chart i)).symm w.1.1) (shape w.1,fast w.1)
  have read (a : ledger.Address i true) (v : Vg)
      (seen : a.physicalAt ledger x hx stamp kernel frames v) :
      a.nominalJetPair ledger = nominal := by
    obtain ⟨carried,Q,_,_,atQ,_⟩ := seen
    have pair : a.nominalJetPair ledger = physical a.mark := Prod.ext carried.1 carried.2
    exact pair.trans ((congrArg physical atQ).trans reached)
  exact read

/-- Keep a live label for every central unit stress. Its complete nominal pair
is evaluated at the original pulse. The ball compares it to the frozen stem. -/
theorem native_sampled_haar_room
    (i : L) (x : M) (hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source)
    (angle : Fin (n/20) → ℝ) (time : ℝ) (kernel : Set (Old x))
    (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm u)
    {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Vg (criticalDim n-n) F e σ)
    (y : Model) (atN : y ∈ N.domain)
    (stress : N.stress = registeredMaterialTensor n)
    (metric : N.metric = fun _ => registeredStressCoordinateMetric n)
    (demand : Model → StrongDual ℝ Vg) (t : Pos) (fits : 2*(t:ℝ) ≤ δ₀)
    (force : EqOn N.forcing demand (Metric.closedBall y t))
    (graph : KernelAtlasChart N.row (N.row y).ker y)
    (into : graph.domain ⊆ N.domain)
    (coordinates : graph.coordinates = (N.row y).ker.orthogonalProjectionOnto)
    (inclusion : ∀ z ∈ graph.domain, ‖graph.inclusion z‖ ≤ 2)
    (domain : Metric.closedBall y (2*(t:ℝ)) ⊆ graph.domain)
    (angular : Pos) (below : (angular:ℝ) ≤ shellRadius) :
    let tensor := registeredMaterialTensor n
    let mark := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,time)
    let stamp := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,nominalPulseRepresentative time)
    let core := nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor g
      (originalCutoffBody atlas chart i)
    let shape := nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor
    let fast := nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor
    let frame := completeObservationMap labels (Nrm x) (frames x)
    let nominal := (frame.comp (shape mark),
      ((ContinuousLinearMap.compL ℝ Vg RawSpace Output) frame).comp (fast mark))
    let E := Metric.closedBall y (2*(t:ℝ))
    (∀ z ∈ E, _root_.dist (N.row z,fderiv ℝ N.row z) nominal < δ₀) →
    (∀ v ∈ (N.row y).ker,
      let lifted := (originalChartTensorEquiv tensor hx).symm v
      stressMetricForm g x lifted lifted = 1 →
      ∃ Q : Old x, stressMetricForm g x Q Q = 1 ∧ Q ∈ kernel ∧
        (stamp,originalChartTensorEquiv tensor hx Q) ∈ core ∧
        ‖v-originalChartTensorEquiv tensor hx Q‖ < δ₀) →
    let laws := fun (_ : core) k ↦ (volume : Measure (NativeMarkSource 96 k))
    let bodies := fun (_ : core) k ↦ nativeSamplingUnitBall k
    ∃ P : MaterialHaarRoom laws bodies N y,
      P.graph = graph ∧ P.window = Metric.ball y t ∧ EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧
      ∃ menu : bank.HaarMenu hx stamp kernel frames P angular,
        Nonempty (menu.WindowReceipt bank hx stamp kernel frames demand) ∧
        menu.CommonPair bank hx stamp kernel frames nominal ∧
        menu.RegisteredRawWindow bank hx stamp kernel frames ∧
        ∀ j : Fin P.count,
          let l := (menu.index j).val
          ∃ v ∈ (N.row y).ker, ∃ live : l.1.val.core ×ˢ orthogonalOutputActions Output,
          ∃ member : live ∈ (bank.family i true l.1).window l.2,
            let addr := bank.matched l live member
            addr.physicalAt ledger x hx stamp kernel frames v ∧ addr.nominalJetPair ledger = nominal := by
  intro tensor mark stamp core shape fast frame nominal E nearAt recovered laws bodies
  have read (a : ledger.Address i true) (v : Vg)
      (seen : a.physicalAt ledger x hx stamp kernel frames v) :
      a.nominalJetPair ledger = nominal :=
    sampled_physical_pair (ledger:=ledger) i x hx angle time kernel frames a v seen
  have short : (t:ℝ) ≤ δ₀ := by linarith only [t.property,fits]
  have active : Metric.ball y t ⊆ E :=
    Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith only [t.property]))
  have atCenter := (nearAt y (active (Metric.mem_ball_self t.property))).trans_le tiny
  have select : ∀ v ∈ (N.row y).ker,
      stressMetricForm g x ((originalChartTensorEquiv tensor hx).symm v)
        ((originalChartTensorEquiv tensor hx).symm v) = 1 →
      ∃ l : bank.Label i true, bank.Hit l N y x hx stamp kernel frames v := by
    intro v hv hunit
    obtain ⟨Q,unitQ,memQ,valid,close⟩ := recovered v hv hunit
    let w : Host := (stamp,originalChartTensorEquiv tensor hx Q)
    obtain ⟨l,z₀,mem,atOld,carried⟩ := bank.select i true w valid frames
    let adr := bank.matched l z₀ mem
    have here : adr.physicalAt ledger x hx stamp kernel frames v :=
      ⟨carried,Q,unitQ,memQ,atOld,close.trans_le tiny⟩
    have closeStem : ‖v-z₀.val.1.2‖ < shellRadius := by
      change ‖v-adr.mark.2‖ < shellRadius
      rw [atOld]
      exact close.trans_le tiny
    have nearStem : _root_.dist (N.row y,fderiv ℝ N.row y) (adr.nominalJetPair ledger)
        < shellRadius := by
      rw [read adr v here]
      exact atCenter
    exact ⟨l,z₀,mem,here,bank.frozen_open_box l z₀ mem N y atN v closeStem nearStem⟩
  have registered : ∀ (l : bank.Label i true) (v : Vg),
      bank.Hit l N y x hx stamp kernel frames v →
      ∃ live : l.1.val.core ×ˢ orthogonalOutputActions Output,
      ∃ member : live ∈ (bank.family i true l.1).window l.2,
        (bank.matched l live member).nominalJetPair ledger = nominal := by
    intro l v hit
    obtain ⟨live,mem,seen,_⟩ := hit
    exact ⟨live,mem,read _ _ seen⟩
  obtain ⟨P,ident,win,forced,signed,menu,witness⟩ :=
    bank.material_haar_room_on_ball_at_scale (N:=N) hx stamp kernel frames
      (registeredStressCoordinateMetric_positive n) stress (fun _ _ => by infer_instance)
      (fun _ k => nativeSamplingUnitBall_compact k) (fun _ k => nativeSamplingUnitBall_pos k volume)
      angular angular.property below atN demand t t.property (short.trans tiny)
      (force.mono Metric.ball_subset_closedBall) graph into coordinates inclusion
      (active.trans domain) nominal (fun z hz => (nearAt z (active hz)).le.trans tiny)
      select registered
  have common : menu.CommonPair bank hx stamp kernel frames nominal := by
    intro j l
    obtain ⟨v,_,_,hit⟩ := (menu.selected (menu.index j).val).mp (menu.index j).property
    exact registered l v hit
  refine ⟨P,ident,win,forced,signed,menu,witness,common,?_,?_⟩
  · intro j l frozen
    obtain ⟨observer,member,pair⟩ := common j
    refine ⟨observer,member,?_⟩
    intro live z hz
    have move : _root_.dist (frozen.mark,frozen.action) (live.mark,live.action) < δ₀ :=
      ((bank.family i true l.1).stem_near l.2 observer member).trans_le
        (by linarith only [positive])
    rw [win] at hz
    have price := nearAt z (active hz)
    rw [← pair] at price
    exact (max_lt_iff.mpr ⟨move,price⟩).trans_le tiny
  · intro j l
    obtain ⟨v,hv,_,live,member,seen,_⟩ :=
      (menu.selected (menu.index j).val).mp (menu.index j).property
    exact ⟨v,hv,live,member,seen,read _ _ seen⟩

/-- Fix a damping floor, a Gaussian bound and all derivative tariffs on
the original bank. Both packet parameters and their mixed jets are
transported along the supplied radial reading, for any angular scale. -/
theorem native_sampled_haar_prices (cash : bank.PrepaidGaussianBounds 3) :
    ∃ floor > (0:ℝ), ∃ freq > (0:ℝ), ∃ fee : ℕ → ℝ → ℝ → ℝ → ℝ≥0,
    ∀ (i : L) (x : M) (hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source)
      (stamp : HeldChartMark Model (n/20)) (kernel : Set (Old x))
      (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm u)
      {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
      (N : NormalMeanChart Vg (criticalDim n-n) F e σ) (y : Model),
    let tensor := registeredMaterialTensor n
    let core := nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor g
      (originalCutoffBody atlas chart i)
    let laws := fun (_ : core) k ↦ (volume : Measure (NativeMarkSource 96 k))
    let bodies := fun (_ : core) k ↦ nativeSamplingUnitBall k
    ∀ (P : MaterialHaarRoom laws bodies N y) (angular : ℝ)
      (menu : bank.HaarMenu hx stamp kernel frames P angular)
      (nominal : (Vg →L[ℝ] Output) × (Model →L[ℝ] Vg →L[ℝ] Output)),
    menu.CommonPair bank hx stamp kernel frames nominal →
    N.metric = (fun _ => registeredStressCoordinateMetric n) →
    (∀ z ∈ P.window, _root_.dist (N.row z,fderiv ℝ N.row z) nominal < δ₀) →
    (∀ z ∈ P.window, ‖N.frame z‖ ≤ 3) →
    ∀ {N' : NormalMeanChart Vg (criticalDim n-n) F e σ} {y' : Model}
      (Q : MaterialHaarRoom (nativeRadialLaws laws) (nativeRadialBodies bodies) N' y')
      (perm : Fin P.count ≃ Fin Q.count),
    P.RadialGaussianReadings Q perm → Q.window = P.window → Q.samplingRadius = angular →
      Q.PolynomialGaussianBounds angular floor freq ∧
      ∀ (J : ℕ) (w : Pos), (w:ℝ) ≤ 1 → ∀ Z ⊆ Q.window,
      ∀ R R₁ S : ℝ, WeightedJetBound J w Z N.row R →
        WeightedJetBound J w Z (fderiv ℝ N.row) R₁ →
        WeightedJetBound J w Z N.frame S →
        Q.JointCoefficientPrice J w Z (fee J R R₁ S) := by
  obtain ⟨_,_,_,_,_,_,floor,hfloor,value,hvalue,gauss,orders⟩ := cash
  choose prices posPrice paid using orders
  have hr := positive.trans_le tiny
  let base := fun (J : ℕ) (R R₁ S : ℝ) =>
    (J.factorial:ℝ)*prices J*(1+((J:ℝ)+1)*
      max (shellRadius*max 1 1) (max (max bank.stemBudget (max R R₁)) S))^J
  have nonneg (J : ℕ) (R R₁ S : ℝ) :
      0 ≤ radialMaterialJointFee n J shellRadius value (base J R R₁ S) := by
    have hi : 0 ≤ max (1+shellRadius) (base J R R₁ S) :=
      (add_nonneg zero_le_one hr.le).trans (le_max_left _ _)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (radial_gaussian_joint_price_before_rooms n J shellRadius value).choose_spec.1.le)
      (pow_nonneg (add_nonneg zero_le_one
        (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hi)) J)
  let fee := fun J R R₁ S =>
    (⟨radialMaterialJointFee n J shellRadius value (base J R R₁ S), nonneg J R R₁ S⟩ : ℝ≥0)
  have costPos : 0 < radialMaterialValueFee n shellRadius value := by
    unfold radialMaterialValueFee
    positivity
  refine ⟨floor,hfloor,_,costPos,fee,?_⟩
  intro i x hx stamp kernel frames F e σ N y tensor core laws bodies P angular menu nominal
    common metric close bounded N' y' Q perm same window sample
  have cap := menu.radius.le.trans menu.scale_le
  have ordinary : P.PolynomialGaussianBounds P.samplingRadius floor value := by
    intro z hz j a ha point val
    exact menu.sheet_gaussian_bounds bank hx stamp kernel frames nominal common
      3 floor value gauss z (congrFun metric z) (close z hz).le (bounded z hz)
      j a ⟨ha.1,ha.2.trans cap⟩ point val
  refine ⟨?_,?_⟩
  · simpa only [menu.radius,radialMaterialValueFee] using
      same.polynomial_bounds window P.radius_pos cap hfloor.le ordinary
  intro J w small Z inside R R₁ S row derivative basis
  have sub : Z ⊆ P.window := by rwa [← window]
  have joint : P.JointCoefficientPrice J w Z (base J R R₁ S) := by
    refine menu.common_coefficient_price bank hx stamp kernel frames nominal common
      (registeredStressCoordinateMetric_positive n) metric (sub.trans P.inDomain)
      (fun z hz => close z (sub hz)) 3 (fun z hz => bounded z (sub hz)) w small
      J R R₁ S (prices J) (posPrice J).le (paid J) row derivative basis 1 zero_le_one ?_
    intro l a point hp
    change point ∈ nativeSamplingUnitBall _ at hp
    simpa only [nativeSamplingUnitBall,Metric.mem_closedBall,dist_zero_right] using hp
  exact same.joint_price (sample.trans menu.radius.symm) J w small Z sub shellRadius floor value
    (base J R R₁ S) _ cap ordinary joint
    (radial_gaussian_joint_price_before_rooms n J shellRadius value).choose_spec.1
    (radial_gaussian_joint_price_before_rooms n J shellRadius value).choose_spec.2

/-- The radius in the denominator is the lower bound on the signed
stress reading. The angular step is allowed to shrink independently. -/
theorem native_sampled_positive_column_ratio
    {damping amplitude : ℝ} (tolerance : δ₀ ≤ shellRadius)
    (value : ledger.GaussianBounds δ₀ 3 damping amplitude)
    (i : L) (a : ledger.Address i true)
    (stem : Host × (Output →L[ℝ] Output))
    (move : _root_.dist stem (a.mark,a.action) ≤ δ₀)
    (row : Vg →L[ℝ] Output) (jet : Model →L[ℝ] Vg →L[ℝ] Output)
    (close : _root_.dist (row,jet) (a.nominalJetPair ledger) ≤ δ₀)
    (onto : Surjective row)
    (frame : Output →L[ℝ] Target) (bounded : ‖frame‖ ≤ 3)
    (v : Vg) (fits : ‖v-a.mark.2‖ ≤ shellRadius)
    (angular : ℝ) (scale : angular ∈ Ioc 0 shellRadius) :
    let col := a.jointColumnAtScale (registry:=ledger) angular ((stem,(row,jet)),frame)
    ‖col‖ ≤ (bareAngularStressPrice (registeredMaterialTensor n) amplitude/shellRadius)*(col v) := by
  let T := ledger.template i true a.room
  let cell := T.cell a.center
  let src := T.source a.center.val
  let live : a.room.val.core ×ˢ orthogonalOutputActions Output :=
    ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  have hC : ‖row-(a.nominalJetPair ledger).1‖ ≤ shellRadius := by
    rw [←dist_eq_norm]
    exact (le_max_left (_root_.dist row (a.nominalJetPair ledger).1)
      (_root_.dist jet (a.nominalJetPair ledger).2)).trans (close.trans tolerance)
  have hD : ‖jet-(a.nominalJetPair ledger).2‖ ≤ shellRadius := by
    rw [←dist_eq_norm]
    exact (le_max_right (_root_.dist row (a.nominalJetPair ledger).1)
      (_root_.dist jet (a.nominalJetPair ledger).2)).trans (close.trans tolerance)
  have node := T.haar_box a.center live a.selected stem (move.trans tolerance)
    row hC jet hD v fits 1 (by simpa only [sub_self,abs_zero] using T.positive.le)
  obtain ⟨_,_,large,_,opened,regular,_⟩ := T.paid a.center
  apply jointPhysicalHaarColumn_self_price_of_frequency
    (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis src cell
    (registeredStressCoordinateMetric_positive n) angular scale.1 (scale.2.trans large)
    (nativeSamplingUnitBall cell.d) (nativeSamplingUnitBall_compact cell.d) volume
    opened regular onto node.1 frame v T.positive
  intro point hp
  let reading := a.gaussianRaw ledger (angular • point,((stem,(row,jet)),frame))
  have cap : ‖reading‖ ≤ amplitude :=
    (value i true a stem move row jet close frame bounded angular ⟨scale.1.le,scale.2⟩ point hp).2
  refine ⟨(show ‖reading.1‖ ≤ ‖reading‖ from le_max_left _ _).trans cap,?_⟩
  simpa only [one_mul] using ((node.2 angular scale.1 scale.2).1 point hp).1.le

/-- Read any purchased order on the actual row ball. A label of this
room supplies both the physical frame and the original material mark. -/
theorem native_sampled_haar_reader
    (i : L) (x : M) (hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source)
    (angle : Fin (n/20) → ℝ) (time : ℝ) (kernel : Set (Old x))
    (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm u)
    {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Vg (criticalDim n-n) F e σ)
    (y : Model) (angular : Pos)
    (J : ℕ) (radius price : ℝ)
    (bought : NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) J radius price) :
    let tensor := registeredMaterialTensor n
    let mark := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,time)
    let stamp := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,nominalPulseRepresentative time)
    let core := nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor g
      (originalCutoffBody atlas chart i)
    let shape := nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor
    let fast := nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor
    let frame := completeObservationMap labels (Nrm x) (frames x)
    let nominal := (frame.comp (shape mark),
      ((ContinuousLinearMap.compL ℝ Vg RawSpace Output) frame).comp (fast mark))
    let laws := fun (_ : core) k ↦ (volume : Measure (NativeMarkSource 96 k))
    let bodies := fun (_ : core) k ↦ nativeSamplingUnitBall k
    ∀ (P : MaterialHaarRoom laws bodies N y) (menu : bank.HaarMenu hx stamp kernel frames P angular),
    ∀ row : Vg →L[ℝ] Output, ‖row-nominal.1‖ ≤ radius →
      FullMetricRowJetPrice (registeredStressCoordinateMetric n) J price row ∧
      FullMeanReaderJetPrice (registeredStressCoordinateMetric n) J price row := by
  intro tensor mark stamp core shape fast frame nominal laws bodies P menu row close
  let j : Fin P.count := ⟨0,P.positiveCount⟩
  obtain ⟨v,_,_,live,member,seen,_⟩ :=
    (menu.selected (menu.index j).val).mp (menu.index j).property
  let a := bank.matched (menu.index j).val live member
  have same : a.nominalJetPair ledger = nominal :=
    sampled_physical_pair (ledger:=ledger) i x hx angle time kernel frames a v seen
  let p := (extChartAt 𝓘(ℝ,Model) (chart i)).symm a.mark.1.1
  let T := completeObservationMap labels (Nrm p) (frames p)
  have reads : T.comp (shape a.mark.1) = nominal.1 :=
    seen.1.1.symm.trans (congrArg Prod.fst same)
  apply bought a.mark (a.room.val.subset a.inCore) labels (frames p) row
  change ‖row-T.comp (shape a.mark.1)‖ ≤ radius
  rw [reads]
  exact close

/-- One physical pair at each reached mark pays for the full template
on the measured ball. The reader tolerance is fixed before the held
frame determines its positive physical margin. -/
theorem native_sampled_haar_template
    (i : L) (x : M) (hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source)
    (angle : Fin (n/20) → ℝ) (time : ℝ) (kernel : Set (Old x))
    (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm u)
    {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Vg (criticalDim n-n) F e σ)
    (y : Model) (angular : Pos)
    (stress : N.stress = registeredMaterialTensor n)
    (metric : N.metric = fun _ => registeredStressCoordinateMetric n)
    (held physical M₀ U V K₀ K₁ osc : ℝ)
    (hp : 0 < physical) (hu : 0 < U) (hV : 0 ≤ V) (hK : 0 ≤ K₁) (ho : 0 < osc)
    (meter : ledger.AngularHaarBounds δ₀ held 3 M₀ physical)
    (relative : ∃ damping amplitude, ledger.GaussianBounds δ₀ 3 damping amplitude ∧
      V = bareAngularStressPrice (registeredMaterialTensor n) amplitude / shellRadius)
    (unitPrice : ∀ v : Vg, let q := (originalChartTensorEquiv (registeredMaterialTensor n) hx).symm v
      stressMetricForm g x q q = 1 → ‖v‖ ≤ U)
    (bought₀ : NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 0 δ₀ K₀)
    (bought₁ : NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 1 δ₀ K₁)
    (movement : ((‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*K₁)*osc)*V ≤
      (2*((max 1 ‖(registeredStressCoordinateMetric n).toContinuousLinearMap‖)*2*U))⁻¹) :
    let tensor := registeredMaterialTensor n
    let mark := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,time)
    let stamp := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,nominalPulseRepresentative time)
    let core := nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor g
      (originalCutoffBody atlas chart i)
    let shape := nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor
    let fast := nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor
    let frame := completeObservationMap labels (Nrm x) (frames x)
    let nominal := (frame.comp (shape mark),
      ((ContinuousLinearMap.compL ℝ Vg RawSpace Output) frame).comp (fast mark))
    let laws := fun (_ : core) k ↦ (volume : Measure (NativeMarkSource 96 k))
    let bodies := fun (_ : core) k ↦ nativeSamplingUnitBall k
    ∀ (P : MaterialHaarRoom laws bodies N y) (menu : bank.HaarMenu hx stamp kernel frames P angular),
    menu.CommonPair bank hx stamp kernel frames nominal →
    (∀ z ∈ P.window, _root_.dist (N.row z,fderiv ℝ N.row z) nominal < min δ₀ (osc/2)) →
    (∀ z ∈ P.window, ‖N.frame z‖ ≤ 3) →
    (∀ z ∈ P.window, ∀ u : Output, held⁻¹*‖u‖ ≤ ‖N.frame z u‖) →
    let met := registeredStressCoordinateMetric n
    ∃ W : menu.TemplateWindow bank hx stamp kernel frames nominal 3
      (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1))
      (physical/(2*((max 1 ‖met.toContinuousLinearMap‖)*2*U))),
      W.domain = P.window := by
  intro tensor mark stamp core shape fast frame nominal laws bodies P menu
    common nearAt upper lower met
  obtain ⟨damping,amplitude,gaussian,fee⟩ := relative
  have small := show (angular:ℝ) ∈ Ioc 0 shellRadius from ⟨angular.property,menu.scale_le⟩
  have close (q : Model) (hq : q ∈ P.window) :
      _root_.dist (N.row q,fderiv ℝ N.row q) nominal < δ₀ := (lt_min_iff.mp (nearAt q hq)).1
  have rowNear (q : Model) (hq : q ∈ P.window) :
      _root_.dist (N.row q) nominal.1 < min δ₀ (osc/2) :=
    lt_of_le_of_lt (le_max_left _ (_root_.dist (fderiv ℝ N.row q) nominal.2)) (nearAt q hq)
  have variation (q : Model) (hq : q ∈ P.window) : ‖N.row q-N.row y‖ ≤ osc := by
    rw [← dist_eq_norm]
    have hq' := (lt_min_iff.mp (rowNear q hq)).2
    have hy' := (lt_min_iff.mp (rowNear y P.atCenter)).2
    refine (dist_triangle (N.row q) nominal.1 (N.row y)).trans ?_
    rw [dist_comm nominal.1 (N.row y)]
    linarith only [hq',hy']
  have price₀ : ledger.WholeHaarPrice δ₀ 3 0 M₀ angular := by
    intro o side a stem move row jet ok T bounded
    have cap := (meter o side a stem move row jet ok T bounded).1 angular
      ⟨angular.property.le,small.2⟩
    refine ⟨cap,?_⟩
    intro k hk
    simpa only [Nat.eq_zero_of_le_zero hk,norm_iteratedFDeriv_zero] using cap
  have zero := native_sampled_haar_reader bank i x hx angle time kernel frames N y angular
    0 δ₀ K₀ bought₀ P menu
  have first := native_sampled_haar_reader bank i x hx angle time kernel frames N y angular
    1 δ₀ K₁ bought₁ P menu
  let O := Metric.ball nominal.1 δ₀
  have atRow (q : Model) (hq : q ∈ P.window) : N.row q ∈ O :=
    (lt_min_iff.mp (rowNear q hq)).1
  have valid (T : Vg →L[ℝ] Output) (hT : T ∈ O) := first T
    (by have h : _root_.dist T nominal.1 < δ₀ := hT
        simpa only [dist_eq_norm] using h.le)
  apply native_sampled_template_window_at_scale bank hx stamp kernel frames menu nominal 3 _
    U V physical ((‖met.symm.toContinuousLinearMap‖*K₁)*osc) hu hV hp
    (mul_nonneg (mul_nonneg (norm_nonneg _) hK) ho.le) unitPrice (congrFun metric y) close upper
  · intro q hq
    have rowCap : ‖N.row q - nominal.1‖ ≤ δ₀ := by
      rw [← dist_eq_norm]
      exact (lt_min_iff.mp (rowNear q hq)).1.le
    exact menu.raw_bound_at bank hx stamp kernel frames nominal common 3 M₀ K₀ price₀ q hq
      stress (congrFun metric q) (close q hq).le (upper q hq) (zero _ rowCap).2.1
  · intro q hq
    exact normalizedMeanGraphRead_oscillation N y q P.graph P.coordinates menu.center_projection
      menu.coordinates_norm met (registeredStressCoordinateMetric_positive n)
      (congrFun metric y) (congrFun metric q) O Metric.isOpen_ball (convex_ball _ _)
      (fun T hT => (valid T hT).1.1) (atRow y P.atCenter) (atRow q hq) hK ho.le
      (fun T hT => (valid T hT).2) (variation q hq)
  · intro q hq v hv unit
    obtain ⟨j,observer,member,seen,_⟩ := menu.hits v hv unit
    let l := (menu.index j).val
    let live := bank.matched l observer member
    let frozen := bank.frozen l
    let stem := (frozen.mark,frozen.action)
    have move : _root_.dist stem (live.mark,live.action) ≤ δ₀ :=
      ((bank.family i true l.1).stem_near l.2 observer member).le.trans (by linarith only [positive])
    have same : live.nominalJetPair ledger = nominal :=
      sampled_physical_pair (ledger:=ledger) i x hx angle time kernel frames live v seen
    have fit : _root_.dist (N.row q,fderiv ℝ N.row q) (live.nominalJetPair ledger) ≤ δ₀ := by
      rw [same]
      exact (close q hq).le
    have stressFit : ‖v-live.mark.2‖ ≤ shellRadius := by
      obtain ⟨_,old,_,_,stampEq,diff⟩ := seen
      simpa only [live,stampEq] using diff.le
    have margin := (meter i true live stem move (N.row q) (fderiv ℝ N.row q) fit
      (N.frame q) (upper q hq)).2 (lower q hq) angular small v stressFit
    refine ⟨j,?_⟩
    rw [menu.joint_column_at_scale bank hx stamp kernel frames j q hq stress (congrFun metric q)]
    refine ⟨by simpa using margin,?_⟩
    rw [fee]
    exact native_sampled_positive_column_ratio tiny gaussian i live stem move
      (N.row q) (fderiv ℝ N.row q) fit (N.onto q (P.inDomain hq)) (N.frame q) (upper q hq)
      v stressFit angular small
  · exact movement


private theorem sampled_on_subwindow {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} {u w : Pos} {E Z : Set Model} {f : Model → Y} {C : ℝ}
    (paid : WeightedJetBound J u E f C) (width : (w:ℝ) ≤ u) (inside : Z ⊆ E) :
    WeightedJetBound J w Z f C := by
  refine ⟨paid.1,?_⟩
  intro k hk z hz
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w.property.le width k)
    (norm_nonneg _)).trans (paid.2 k hk z (inside hz))

/-- Purchase the radial room on the same normal chart. The packet
contains the full trace on its original basis, including the angular
marginal and all later frequency tests. The price function is chosen
before all charts, phases, grades, trial widths and material states. -/
private theorem radial_with_live_readers (cash : bank.PrepaidGaussianBounds 3) :
    ∃ floor > (0:ℝ), ∃ freq > (0:ℝ), ∃ fee : ℕ → ℝ → ℝ → ℝ → ℝ≥0,
    ∀
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (i : L) (x : M) (hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source)
    (angle : Fin (n/20) → ℝ) (time : ℝ) (kernel : Set (Old x))
    (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm u)
    (N : NormalMeanChart Vg (criticalDim n-n) site.reference (site.chart i) site.σ)
    (y : Model) (atN : y ∈ N.domain) (back : (site.chart i).symm y = x)
    (stress : N.stress = registeredMaterialTensor n)
    (metric : N.metric = fun _ => registeredStressCoordinateMetric n)
    (t : Pos) (fits : 2*(t:ℝ) ≤ δ₀)
    (force : EqOn N.forcing ((integerFeedbackStressRead (registeredMaterialTensor n)) ∘
      chartTensorField (site.chart i) site.demand.val) (Metric.closedBall y t))
    (source : Metric.closedBall y ((t:ℝ)/2) ⊆ CenteredGaussianMenu.sourceInterior site i)
    (graph : KernelAtlasChart N.row (N.row y).ker y)
    (into : graph.domain ⊆ N.domain)
    (coordinates : graph.coordinates = (N.row y).ker.orthogonalProjectionOnto)
    (inclusion : ∀ z ∈ graph.domain, ‖graph.inclusion z‖ ≤ 2)
    (domain : Metric.closedBall y (2*(t:ℝ)) ⊆ graph.domain)
    (angular : Pos) (below : (angular:ℝ) ≤ shellRadius)
    (held physical M₀ U V K₀ K₁ osc : ℝ)
    (hp : 0 < physical) (hu : 0 < U) (hV : 0 ≤ V) (hK : 0 ≤ K₁) (ho : 0 < osc)
    (meter : ledger.AngularHaarBounds δ₀ held 3 M₀ physical)
    (relative : ∃ damping amplitude, ledger.GaussianBounds δ₀ 3 damping amplitude ∧
      V = bareAngularStressPrice (registeredMaterialTensor n) amplitude / shellRadius)
    (unitPrice : ∀ v : Vg, let q := (originalChartTensorEquiv (registeredMaterialTensor n) hx).symm v
      stressMetricForm g x q q = 1 → ‖v‖ ≤ U)
    (bought₀ : NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 0 δ₀ K₀)
    (bought₁ : NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 1 δ₀ K₁)
    (movement : ((‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*K₁)*osc)*V ≤
      (2*((max 1 ‖(registeredStressCoordinateMetric n).toContinuousLinearMap‖)*2*U))⁻¹),
    let tensor := registeredMaterialTensor n
    let mark := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,time)
    let stamp := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,nominalPulseRepresentative time)
    let core := nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor g
      (originalCutoffBody atlas chart i)
    let shape := nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor
    let fast := nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor
    let frame := completeObservationMap labels (Nrm x) (frames x)
    let nominal := (frame.comp (shape mark),
      ((ContinuousLinearMap.compL ℝ Vg RawSpace Output) frame).comp (fast mark))
    let E := Metric.closedBall y (2*(t:ℝ))
    (∀ z ∈ E, _root_.dist (N.row z,fderiv ℝ N.row z) nominal < min δ₀ (osc/2)) →
    (∀ v ∈ (N.row y).ker,
      let lifted := (originalChartTensorEquiv tensor hx).symm v
      stressMetricForm g x lifted lifted = 1 →
      ∃ Q : Old x, stressMetricForm g x Q Q = 1 ∧ Q ∈ kernel ∧
        (stamp,originalChartTensorEquiv tensor hx Q) ∈ core ∧
        ‖v-originalChartTensorEquiv tensor hx Q‖ < δ₀) →
    (∀ z ∈ E, ‖N.frame z‖ ≤ 3) →
    (∀ z ∈ E, ∀ u : Output, held⁻¹*‖u‖ ≤ ‖N.frame z u‖) →
    let laws := fun (_ : core) k ↦ (volume : Measure (NativeMarkSource 96 k))
    let bodies := fun (_ : core) k ↦ nativeSamplingUnitBall k
    ∃ R : OriginalSpatialSiteRoom (h:=criticalDim n-n) site i tensor (registeredStressCoordinateMetric n)
      (nativeRadialLaws laws) (nativeRadialBodies bodies) angular x,
      R.center = y ∧ R.normal = N ∧ R.radius = (t:ℝ)/4 ∧
      R.active = Metric.ball y ((t:ℝ)/4) ∧ R.packet.window = Metric.ball y t ∧
      R.ground.cut = physicalGroundCutoff n ∧
      R.packet.count ≤ (∑ o : L, Fintype.card (bank.Label o true)) ∧
      OriginalRadialRoomTrace (δ₁:=δ₀) bank R true ∧
      R.packet.PolynomialGaussianBounds angular floor freq ∧
      (∀ (J : ℕ) (K : ℝ), NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) J δ₀ K →
        ∀ z ∈ R.packet.window,
          FullMetricRowJetPrice (registeredStressCoordinateMetric n) J K (N.row z)) ∧
      ∀ (J : ℕ) (u w : Pos), (w:ℝ) ≤ 1 → (w:ℝ) ≤ u →
      ∀ A B₁ S : ℝ, WeightedJetBound J u E N.row A →
        WeightedJetBound J u E (fderiv ℝ N.row) B₁ →
        WeightedJetBound J u E N.frame S →
        ∀ Z ⊆ R.packet.window, R.packet.JointCoefficientPrice J w Z (fee J A B₁ S) := by
  obtain ⟨floor,hfloor,freq,hfreq,fee,pay⟩ := native_sampled_haar_prices bank cash
  refine ⟨floor,hfloor,freq,hfreq,fee,?_⟩
  intro site i x hx angle time kernel frames N y atN back stress metric t fits force source graph
    into coordinates inclusion domain angular below held physical M₀ U V K₀ K₁ osc hp hu hV hK
    ho meter relative unitPrice bought₀ bought₁ movement tensor mark stamp core shape fast frame
    nominal E nearAt recovered upper lower laws bodies
  let demand := (integerFeedbackStressRead tensor) ∘ chartTensorField (site.chart i) site.demand.val
  obtain ⟨P,_,win,forced,_,menu,receipt,common,registered,_⟩ :=
    native_sampled_haar_room bank i x hx angle time kernel frames N y atN stress metric demand
      t fits force graph into coordinates inclusion domain angular below
      (fun z hz => (lt_min_iff.mp (nearAt z hz)).1) recovered
  have inside : P.window ⊆ E := by
    rw [win]
    exact Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith only [t.property]))
  obtain ⟨W,whole⟩ := native_sampled_haar_template bank i x hx angle time kernel frames N y angular
    stress metric held physical M₀ U V K₀ K₁ osc hp hu hV hK ho meter relative unitPrice
    bought₀ bought₁ movement P menu common (fun z hz => nearAt z (inside hz))
    (fun z hz => upper z (inside hz)) (fun z hz => lower z (inside hz))
  have strong : 0 < physical/(2*((max 1 ‖(registeredStressCoordinateMetric n).toContinuousLinearMap‖)*2*U)) :=
    div_pos hp (mul_pos (by norm_num)
      (mul_pos (mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (by norm_num)) hu))
  have signed (z : Model) (hz : z ∈ P.window) : (P.menu z hz).Signed :=
    W.signed_at bank hx stamp kernel frames strong z (by rwa [whole])
  obtain ⟨R,perm,center,normal,radius,active,cut,same,window,layout,_,_,fieldsAt⟩ :=
    OriginalSpatialSiteRoom.purchaseRadialFirstBall_at_reference
      (site:=site) (idx:=i) (keepWindow:=true) N P back stress metric menu.radius forced
      (fun _ _ => by infer_instance) (fun _ k => nativeSamplingUnitBall_compact k)
      t t.property win source signed
  have card := Fintype.card_congr perm
  rw [Fintype.card_fin,Fintype.card_fin] at card
  obtain ⟨poly,full⟩ := pay i x hx stamp kernel frames N y P angular menu nominal common metric
    (fun z hz => (lt_min_iff.mp (nearAt z (inside hz))).1) (fun z hz => upper z (inside hz))
    R.packet perm same window R.sample_eq
  refine ⟨R,center,normal,radius,active,window.trans win,cut,
    card.symm.le.trans (menu.count_uniform bank hx stamp kernel frames),?_,poly,?_,?_⟩
  · have convex : Convex ℝ P.window := by rw [win]; exact convex_ball _ _
    refine ⟨y,N,P,hx,stamp,kernel,frames,menu,
      MaterialEstimateWithRows.of_pair true receipt ⟨registered,convex⟩,perm,
      center,normal,same,window,layout,?_,fieldsAt⟩
    intro degree m₀ price coord posPrice paid _ _ _ _
    have old := W.frozen_angular_jets bank hx stamp kernel frames whole common
      (registeredStressCoordinateMetric_positive n) metric (degree+1+m₀) price paid
    exact same.frozen_angular_jets window (R.sample_eq.trans menu.radius.symm)
      _ (menu.radius.le.trans below) posPrice old
      (radial_gaussian_joint_price_before_rooms n (degree+1+m₀) shellRadius price).choose_spec.2
  · intro J K bought z hz
    have hh : z ∈ E := inside (by rwa [← window])
    have rowCap : ‖N.row z-nominal.1‖ ≤ δ₀ := by
      rw [← dist_eq_norm]
      exact (le_max_left _ (_root_.dist (fderiv ℝ N.row z) nominal.2)).trans
        (lt_min_iff.mp (nearAt z hh)).1.le
    exact (native_sampled_haar_reader bank i x hx angle time kernel frames N y angular
      J δ₀ K bought P menu (N.row z) rowCap).1
  · intro J u w short width A B₁ S row deriv basis Z sub
    have restrict : Z ⊆ E := sub.trans (window.symm ▸ inside)
    exact full J w short Z sub A B₁ S (sampled_on_subwindow row width restrict)
      (sampled_on_subwindow deriv width restrict) (sampled_on_subwindow basis width restrict)

/-- Purchase the radial room on the same normal chart. The packet
contains the full trace on its original basis, including the angular
marginal and all later frequency tests. The price function is chosen
before all charts, phases, grades, trial widths and material states. -/
theorem native_sampled_haar_radial (cash : bank.PrepaidGaussianBounds 3) :
    ∃ floor > (0:ℝ), ∃ freq > (0:ℝ), ∃ fee : ℕ → ℝ → ℝ → ℝ → ℝ≥0,
    ∀
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (i : L) (x : M) (hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source)
    (angle : Fin (n/20) → ℝ) (time : ℝ) (kernel : Set (Old x))
    (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm u)
    (N : NormalMeanChart Vg (criticalDim n-n) site.reference (site.chart i) site.σ)
    (y : Model) (atN : y ∈ N.domain) (back : (site.chart i).symm y = x)
    (stress : N.stress = registeredMaterialTensor n)
    (metric : N.metric = fun _ => registeredStressCoordinateMetric n)
    (t : Pos) (fits : 2*(t:ℝ) ≤ δ₀)
    (force : EqOn N.forcing ((integerFeedbackStressRead (registeredMaterialTensor n)) ∘
      chartTensorField (site.chart i) site.demand.val) (Metric.closedBall y t))
    (source : Metric.closedBall y ((t:ℝ)/2) ⊆ CenteredGaussianMenu.sourceInterior site i)
    (graph : KernelAtlasChart N.row (N.row y).ker y)
    (into : graph.domain ⊆ N.domain)
    (coordinates : graph.coordinates = (N.row y).ker.orthogonalProjectionOnto)
    (inclusion : ∀ z ∈ graph.domain, ‖graph.inclusion z‖ ≤ 2)
    (domain : Metric.closedBall y (2*(t:ℝ)) ⊆ graph.domain)
    (angular : Pos) (below : (angular:ℝ) ≤ shellRadius)
    (held physical M₀ U V K₀ K₁ osc : ℝ)
    (hp : 0 < physical) (hu : 0 < U) (hV : 0 ≤ V) (hK : 0 ≤ K₁) (ho : 0 < osc)
    (meter : ledger.AngularHaarBounds δ₀ held 3 M₀ physical)
    (relative : ∃ damping amplitude, ledger.GaussianBounds δ₀ 3 damping amplitude ∧
      V = bareAngularStressPrice (registeredMaterialTensor n) amplitude / shellRadius)
    (unitPrice : ∀ v : Vg, let q := (originalChartTensorEquiv (registeredMaterialTensor n) hx).symm v
      stressMetricForm g x q q = 1 → ‖v‖ ≤ U)
    (bought₀ : NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 0 δ₀ K₀)
    (bought₁ : NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 1 δ₀ K₁)
    (movement : ((‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*K₁)*osc)*V ≤
      (2*((max 1 ‖(registeredStressCoordinateMetric n).toContinuousLinearMap‖)*2*U))⁻¹),
    let tensor := registeredMaterialTensor n
    let mark := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,time)
    let stamp := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,nominalPulseRepresentative time)
    let core := nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor g
      (originalCutoffBody atlas chart i)
    let shape := nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor
    let fast := nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor
    let frame := completeObservationMap labels (Nrm x) (frames x)
    let nominal := (frame.comp (shape mark),
      ((ContinuousLinearMap.compL ℝ Vg RawSpace Output) frame).comp (fast mark))
    let E := Metric.closedBall y (2*(t:ℝ))
    (∀ z ∈ E, _root_.dist (N.row z,fderiv ℝ N.row z) nominal < min δ₀ (osc/2)) →
    (∀ v ∈ (N.row y).ker,
      let lifted := (originalChartTensorEquiv tensor hx).symm v
      stressMetricForm g x lifted lifted = 1 →
      ∃ Q : Old x, stressMetricForm g x Q Q = 1 ∧ Q ∈ kernel ∧
        (stamp,originalChartTensorEquiv tensor hx Q) ∈ core ∧
        ‖v-originalChartTensorEquiv tensor hx Q‖ < δ₀) →
    (∀ z ∈ E, ‖N.frame z‖ ≤ 3) →
    (∀ z ∈ E, ∀ u : Output, held⁻¹*‖u‖ ≤ ‖N.frame z u‖) →
    let laws := fun (_ : core) k ↦ (volume : Measure (NativeMarkSource 96 k))
    let bodies := fun (_ : core) k ↦ nativeSamplingUnitBall k
    ∃ R : OriginalSpatialSiteRoom (h:=criticalDim n-n) site i tensor (registeredStressCoordinateMetric n)
      (nativeRadialLaws laws) (nativeRadialBodies bodies) angular x,
      R.center = y ∧ R.normal = N ∧ R.radius = (t:ℝ)/4 ∧
      R.active = Metric.ball y ((t:ℝ)/4) ∧ R.packet.window = Metric.ball y t ∧
      R.ground.cut = physicalGroundCutoff n ∧
      R.packet.count ≤ (∑ o : L, Fintype.card (bank.Label o true)) ∧
      OriginalRadialRoomTrace (δ₁:=δ₀) bank R true ∧
      R.packet.PolynomialGaussianBounds angular floor freq ∧
      ∀ (J : ℕ) (u w : Pos), (w:ℝ) ≤ 1 → (w:ℝ) ≤ u →
      ∀ A B₁ S : ℝ, WeightedJetBound J u E N.row A →
        WeightedJetBound J u E (fderiv ℝ N.row) B₁ →
        WeightedJetBound J u E N.frame S →
        ∀ Z ⊆ R.packet.window, R.packet.JointCoefficientPrice J w Z (fee J A B₁ S) := by
  obtain ⟨floor,hfloor,freq,hfreq,fee,run⟩ := radial_with_live_readers bank cash
  refine ⟨floor,hfloor,freq,hfreq,fee,?_⟩
  intro site i x hx angle time kernel frames N y atN back stress metric t fits force source graph
    into coordinates inclusion domain angular below held physical M₀ U V K₀ K₁ osc hp hu hV hK
    ho meter relative unitPrice bought₀ bought₁ movement tensor mark stamp core shape fast frame
    nominal E nearAt recovered upper lower laws bodies
  obtain ⟨R,center,normal,radius,active,win,cut,count,trace,poly,_,joint⟩ :=
    run site i x hx angle time kernel frames N y atN back stress metric t fits force source graph
      into coordinates inclusion domain angular below held physical M₀ U V K₀ K₁ osc hp hu hV hK
      ho meter relative unitPrice bought₀ bought₁ movement nearAt recovered upper lower
  exact ⟨R,center,normal,radius,active,win,cut,count,trace,poly,joint⟩

/-- Install all radial packets before selecting the finite physical
partition. Both tested widths, the material inverse and the registered
Gaussian jets use the same chosen packet at every surviving label. -/
theorem native_sampled_haar_partition (cash : bank.PrepaidGaussianBounds 3) :
    ∃ floor > (0:ℝ), ∃ freq > (0:ℝ), ∃ fee : ℕ → ℝ → ℝ≥0, ∃ inverse : ℕ → ℝ,
    (∀ J, 0 < inverse J) ∧
    ∀ (material : ℕ) (rowCost held physical M₀ U V K₀ K₁ osc : ℝ)
    (hp : 0 < physical) (hu : 0 < U) (hV : 0 ≤ V) (hK : 0 ≤ K₁) (ho : 0 < osc)
    (meter : ledger.AngularHaarBounds δ₀ held 3 M₀ physical)
    (relative : ∃ damping amplitude, ledger.GaussianBounds δ₀ 3 damping amplitude ∧
      V = bareAngularStressPrice (registeredMaterialTensor n) amplitude / shellRadius)
    (unitPrice : ∀ i x, ∀ hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source,
      x ∈ originalCutoffBody atlas chart i → ∀ v : Vg,
      let q := (originalChartTensorEquiv (registeredMaterialTensor n) hx).symm v
      stressMetricForm g x q q = 1 → ‖v‖ ≤ U)
    (bought₀ : ∀ i, NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 0 δ₀ K₀)
    (bought₁ : ∀ i, NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B spray parameter (fun a u => (fields.2.1 a u).2) (chart i)
      (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)
      (criticalDim n-n) (registeredStressCoordinateMetric n) 1 δ₀ K₁)
    (movement : ((‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*K₁)*osc)*V ≤
      (2*((max 1 ‖(registeredStressCoordinateMetric n).toContinuousLinearMap‖)*2*U))⁻¹)
    (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (unit : site.amplitude ≤ 1)
    (owner : M → L) (t : Pos),
    (t:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640) →
    (t:ℝ) ≤ 1/2 → 2*(t:ℝ) ≤ δ₀ →
    let tensor := registeredMaterialTensor n
    let met := registeredStressCoordinateMetric n
    let core := fun i => nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor g
      (originalCutoffBody atlas chart i)
    let laws := fun i (_ : core i) k ↦ (volume : Measure (NativeMarkSource 96 k))
    let bodies := fun i (_ : core i) k ↦ nativeSamplingUnitBall k
    let width : Pos := ⟨2*(t:ℝ),mul_pos (by norm_num) t.property⟩
    let J := max 1 material
    (∀ x : M, let i := owner x
      ∃ hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source,
      x ∈ originalCutoffBody atlas chart i ∧
      ∃ (angle : Fin (n/20) → ℝ) (time : ℝ) (kernel : Set (Old x))
        (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm u)
        (N : NormalMeanChart Vg (criticalDim n-n) site.reference (site.chart i) site.σ)
        (y : Model),
      y ∈ N.domain ∧ (site.chart i).symm y = x ∧
      N.stress = tensor ∧ N.metric = (fun _ => met) ∧
      EqOn N.forcing ((integerFeedbackStressRead tensor) ∘ chartTensorField
        (site.chart i) site.demand.val) (Metric.closedBall y t) ∧
      Metric.closedBall y ((t:ℝ)/2) ⊆ CenteredGaussianMenu.sourceInterior site i ∧
      ∃ graph : KernelAtlasChart N.row (N.row y).ker y,
      graph.domain ⊆ N.domain ∧ graph.coordinates = (N.row y).ker.orthogonalProjectionOnto ∧
      (∀ z ∈ graph.domain, ‖graph.inclusion z‖ ≤ 2) ∧
      let E := Metric.closedBall y (2*(t:ℝ))
      E ⊆ graph.domain ∧
      let mark := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,time)
      let stamp := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,nominalPulseRepresentative time)
      let shape := nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ ↦ 1) B spray parameter (fun a u ↦ (fields.2.1 a u).2) (chart i) tensor
      let fast := nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ ↦ 1) B spray parameter (fun a u ↦ (fields.2.1 a u).2) (chart i) tensor
      let frame := completeObservationMap labels (Nrm x) (frames x)
      let nominal := (frame.comp (shape mark),
        ((ContinuousLinearMap.compL ℝ Vg RawSpace Output) frame).comp (fast mark))
      (∀ z ∈ E, _root_.dist (N.row z,fderiv ℝ N.row z) nominal < min δ₀ (osc/2)) ∧
      (∀ v ∈ (N.row y).ker, let q := (originalChartTensorEquiv tensor hx).symm v
        stressMetricForm g x q q = 1 →
        ∃ Q : Old x, stressMetricForm g x Q Q = 1 ∧ Q ∈ kernel ∧
          (stamp,originalChartTensorEquiv tensor hx Q) ∈ core i ∧
          ‖v-originalChartTensorEquiv tensor hx Q‖ < δ₀) ∧
      (∀ z ∈ E, ∀ u : Output, held⁻¹*‖u‖ ≤ ‖N.frame z u‖) ∧
      WeightedJetBound J width E N.row rowCost ∧
      WeightedJetBound J width E (fderiv ℝ N.row) rowCost ∧
      WeightedJetBound J width E N.frame 2) →
    let radius := shellRadius*site.amplitude^par.β
    let w : Pos := ⟨(t:ℝ)/128,div_pos t.property (by norm_num)⟩
    ∃ R : ∀ x : M, OriginalSpatialSiteRoom (h:=criticalDim n-n) site (owner x) tensor met
      (nativeRadialLaws (laws (owner x))) (nativeRadialBodies (bodies (owner x))) radius x,
    ∃ part : ReachedGaussianPartition R,
      part.width = (fun x => (R x).radius/2) ∧ part.PhysicalBumps R w ∧
      (∀ order band, band = blockExponent stage ∨ band = blockExponent stage+2*par.β →
        ∀ i a, part.admitsBand R order par band site.amplitude i a) ∧
      ∀ x : M, (R x).radius = (t:ℝ)/4 ∧ (R x).ground.cut = physicalGroundCutoff n ∧
        OriginalRadialRoomTrace (δ₁:=δ₀) bank (R x) true ∧
        (R x).packet.PolynomialGaussianBounds radius floor freq ∧
        RegisteredMaterialWindow true (R x).normal (R x).packet.window (R x).center
          t t material rowCost (inverse material) ∧
        ∀ T ⊆ (R x).packet.window,
          (R x).packet.JointCoefficientPrice material w T (fee material rowCost) := by
  classical
  obtain ⟨floor,hfloor,freq,hfreq,fee,purchase⟩ := radial_with_live_readers bank cash
  choose costs costPos buy using cash.1
  let inverse := fun J => costs (max 1 J + 513)
  let joint := fun J R => fee J R R 2
  refine ⟨floor,hfloor,freq,hfreq,joint,inverse,fun _ => costPos _,?_⟩
  intro material rowCost held physical M₀ U V K₀ K₁ osc hp hu hV hK ho meter relative
    unitPrice bought₀ bought₁ movement stage par site unit owner t amount short fits
    tensor met core laws bodies width J reached radius w
  have range : radius ∈ Ioc 0 shellRadius :=
    angular_sampling_scale_mem (positive.trans_le tiny) site.positive unit par.beta_pos.le
  let angular : Pos := ⟨radius,range.1⟩
  have wOne : (w:ℝ) ≤ 1 := by change (t:ℝ)/128 ≤ 1; linarith only [short]
  have widthLe : (w:ℝ) ≤ width := by
    change (t:ℝ)/128 ≤ 2*(t:ℝ)
    linarith only [t.property]
  have small : 0 < (t:ℝ) := t.property
  have single (x : M) :
      ∃ R : OriginalSpatialSiteRoom (h:=criticalDim n-n) site (owner x) tensor met
        (nativeRadialLaws (laws (owner x))) (nativeRadialBodies (bodies (owner x))) radius x,
        (Metric.closedBall R.center (2*R.radius) ⊆ CenteredGaussianMenu.sourceInterior site (owner x)) ∧
        R.radius = (t:ℝ)/4 ∧ R.ground.cut = physicalGroundCutoff n ∧
        OriginalRadialRoomTrace (δ₁:=δ₀) bank R true ∧
        R.packet.PolynomialGaussianBounds radius floor freq ∧
        RegisteredMaterialWindow true R.normal R.packet.window R.center
          t t material rowCost (inverse material) ∧
        ∀ T ⊆ R.packet.window, R.packet.JointCoefficientPrice material w T (joint material rowCost) := by
    let i := owner x
    obtain ⟨hx,covered,angle,time,kernel,frames,N,y,atN,back,stress,metric,force,source,
      graph,into,coordinates,inclusion,domain,close,recovered,lower,row,deriv,basis⟩ := reached x
    let E := Metric.closedBall y (2*(t:ℝ))
    have upper (z : Model) (hz : z ∈ E) : ‖N.frame z‖ ≤ 3 := by
      have bound : ‖N.frame z‖ ≤ 2 := by
        simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
          basis.2 0 (Nat.zero_le _) z hz
      exact bound.trans (by norm_num)
    obtain ⟨R,center,normal,rad,_,window,cut,_,trace,poly,reader,full⟩ :=
      purchase site i x hx angle time kernel frames N y atN back stress metric t fits force source
        graph into coordinates inclusion domain angular range.2 held physical M₀ U V K₀ K₁ osc
        hp hu hV hK ho meter relative (unitPrice i x hx covered) (bought₀ i) (bought₁ i)
        movement close recovered upper lower
    have collar : Metric.closedBall R.center (2*R.radius) ⊆
        CenteredGaussianMenu.sourceInterior site i := by
      rw [center,rad,show 2*((t:ℝ)/4) = (t:ℝ)/2 by ring]
      exact source
    have inside : R.packet.window ⊆ E := by
      rw [window]
      exact Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith only [small]))
    have rows : PurchasedNormalRowBounds N met J R.packet.window t rowCost (inverse material) := by
      refine ⟨reader (J+513) (inverse material) (buy (J+513) δ₀ le_rfl i),?_⟩
      intro v hv Z hZ
      exact ⟨sampled_on_subwindow row hv (hZ.trans inside),
        sampled_on_subwindow deriv hv (hZ.trans inside),
        sampled_on_subwindow basis hv (hZ.trans inside)⟩
    have rich : RegisteredMaterialWindow true N R.packet.window y t t material
        rowCost (inverse material) := by
      have h : (t:ℝ) = min (t:ℝ) (1/2) := (min_eq_left short).symm
      have extra : rowCost ≤ rowCost+1 := le_add_of_nonneg_right zero_le_one
      have keep := registered_material_window_paid true N material small window rows
        (fun v _ hv Z hZ => by
          obtain ⟨row₀,jet₀,frame₀⟩ := rows.2 v hv Z hZ
          exact ⟨⟨row₀.1.trans extra,fun k hk z hz => (row₀.2 k hk z hz).trans extra⟩,
            ⟨jet₀.1.trans extra,fun k hk z hz => (jet₀.2 k hk z hz).trans extra⟩,frame₀⟩)
      rwa [← h] at keep
    have purchaseAt := full material width w wOne widthLe rowCost rowCost 2
      ⟨row.1,fun j hj => row.2 j (hj.trans (le_max_right _ _))⟩
      ⟨deriv.1,fun j hj => deriv.2 j (hj.trans (le_max_right _ _))⟩
      ⟨basis.1,fun j hj => basis.2 j (hj.trans (le_max_right _ _))⟩
    refine ⟨R,collar,rad,cut,trace,poly,?_,purchaseAt⟩
    exact Eq.mp (congrArg₂ (fun (T : NormalMeanChart Vg (criticalDim n-n) site.reference
      (site.chart i) site.σ) (q : Model) => RegisteredMaterialWindow true T R.packet.window
        q t t material rowCost (inverse material)) normal.symm center.symm) rich
  choose R paid using single
  have radii (x : M) := (paid x).2.1
  obtain ⟨part,kept,bumps⟩ :=
    exists_reached_gaussian_partition_on_flight R w w.property wOne
      (fun x => by rw [radii x]; change (t:ℝ)/4 = 32*((t:ℝ)/128); ring)
  refine ⟨R,part,kept,bumps,?_,fun x => (paid x).2⟩
  intro order band admitted i a
  have ex : blockExponent stage ≤ band := by
    rcases admitted with h|h <;> rw [h] <;> linarith only [par.beta_pos]
  have root : Real.sqrt (site.amplitude^band) ≤ site.amplitude^(band/2-par.β) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul site.positive.le]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive unit (by linarith only [par.beta_pos])
  have gain := Real.rpow_le_rpow_of_exponent_ge site.positive unit
    (show blockExponent stage/2-blockExponent stage/640 ≤ band/2-par.β by
      linarith only [ex,par.fine_width,blockExponent_pos stage])
  have nonneg := Real.rpow_nonneg site.positive.le (blockExponent stage/2-blockExponent stage/640)
  have price : 8*site.amplitude^(band/2-par.β) ≤ (R i.val).radius := by
    rw [radii i.val,amount]
    linarith only [gain,nonneg]
  obtain ⟨capEq,cutoff,_⟩ :=
    part.band_geometry_on_original_balls R order kept (fun j => (paid j.val).1) i a
  have capOk : site.amplitude^(band/2-par.β) ≤ ((part.gaussian R order i).plan a).tube.cap := by
    rw [capEq]
    linarith only [price]
  have bounded : Real.sqrt (site.amplitude^band) ≤ 1 := by
    have good : 0 < band := (blockExponent_pos stage).trans_le ex
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul site.positive.le]
    exact Real.rpow_le_one site.positive.le unit (by positivity)
  refine ⟨bounded,root.trans capOk,capOk,?_⟩
  have offset := mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg site.positive.le (band/2-par.β))
  rw [congrFun kept i.val]
  linarith only [offset,price]

end Reports
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
