import CriticalEmbedding.Coefficients.NativeOriginalCubicElection
import CriticalEmbedding.Coefficients.NativeSmoothNormalCoefficients

/-! The coefficients of the continued stress are recovered in the
anchor trivialization of the original stress bundle. A free coefficient
vector and the original total-space stress determine each other at
every admitted mark of the elected patch. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

set_option quotPrecheck false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Marks" => PaidMark n M lo hi

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "SF" => SymmetricSquare Model

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Nrm" => normalSpace (I := IM) f
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

/-- The physical stress kernel, expressed without a signed-frame choice. -/
abbrev chartStressKernel (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)) (q : Raw) (k : PaidMark n M lo hi) :
    Submodule ℝ (Old k.1) :=
  (MC radius B q k).ker.map (Hold k).ker.subtype

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "BaseOp" P:arg => ((P).compression (P).center)
local notation:max "ModelKer" P:arg => (BaseOp P).ker
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)

private local instance originalFrameFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Vel" => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation:max "Forms" s:arg => materialCubicHeld (P.cubicOperator b s)

private def MaterialKernelPatch.frameCotangent (s : ChartSpace × Vel) (hx : s.1∈P.support) : Cov ≃ₗ[ℝ] (TangentSpace IM (μ s.1).1.1 →L[ℝ] ℝ) :=
  let e := (chart_tangent_equiv (P.material_source s.1 hx)).choose
  { toFun := fun u => u.comp e.toContinuousLinearMap
    invFun := fun u => u.comp e.symm.toContinuousLinearMap
    left_inv := fun u => ContinuousLinearMap.ext fun v => congrArg u (e.apply_symm_apply v)
    right_inv := fun u => ContinuousLinearMap.ext fun v => congrArg u (e.symm_apply_apply v)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private abbrev MaterialKernelPatch.frameHeldTensor (s : ChartSpace × Vel) (hs : s.1∈P.support) :
    Forms s →ₗ[ℝ] Old (μ s.1).1.1 :=
  (Hold (sprayMark ord (μ s.1))).ker.subtype.comp ((P.heldCoord s.1 hs).toLinearMap.comp (P.formEquiv b s hs).symm.toLinearMap)

private theorem MaterialKernelPatch.frameHeldTensor_read (s : ChartSpace × Vel)
    (hs : s.1∈P.support) (Q : Forms s) (u v : Cov) :
    Q.val u v = HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M (μ s.1).1.1)
      (P.frameHeldTensor b s hs Q) (P.frameCotangent s hs u) (P.frameCotangent s hs v) := by
  obtain ⟨w,rfl⟩ := (P.formEquiv b s hs).surjective Q
  have read : P.frameHeldTensor b s hs (P.formEquiv b s hs w)=(P.heldCoord s.1 hs w).val := by
    change (P.heldCoord s.1 hs ((P.formEquiv b s hs).symm (P.formEquiv b s hs w))).val=_
    rw [LinearEquiv.symm_apply_apply]
  rw [read]
  exact P.materialForm_original b s hs w u v

set_option maxHeartbeats 1400000 in
private theorem MaterialKernelPatch.canonicalFrameReadings (q : Parameter) (s : ChartSpace × Vel)
    (hq : (q,s.1)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) :
    let k := sprayMark ord (μ s.1)
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    let W := Forms s
    let K := NativeKer radius B (materialRawDecode (n := n) q) k
    let cot := P.frameCotangent s hs
    ∃ e : C₀.ker ≃ₗ[ℝ] K,
      (∀ Q u v,pencilAt W C₀ u v Q=HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
        (e Q).val (cot u) (cot v)) ∧
      (∀ u v,v∈(pencilAt W C₀ u).ker ↔ ∀ t : K,HeldPencil.bilinear
        (Stress.referenceNormalSprayStressQuadratic IM M k.1) t.val (cot u) (cot v)=0) ∧
      ∀ (t : K) (u : Cov) (sign : ℝ),0<sign*kernelForm W C₀ (e.symm t) u u ↔
        0<sign*originalSquare (I := IM) k.1 (cot u) t.val := by
  intro k hs C₀ W K cot
  let G := Hold k
  let H := MC radius B (materialRawDecode (n := n) q) k
  let read : W ≃ₗ[ℝ] G.ker := (P.formEquiv b s hs).symm.trans (P.heldCoord s.1 hs)
  let output := G.ker.subtype.comp (read.toLinearMap.comp C₀.ker.subtype)
  have rangeC : C₀.ker.map read.toLinearMap=H.ker := by
    rw [show C₀.ker=(P.formCompression b (materialRawDecode (n := n) q) s hs).ker from P.cubicCompression_ker b q s hs imm]
    ext w
    constructor
    · rintro ⟨Q,hQ,rfl⟩
      exact hQ
    · intro hw
      refine ⟨read.symm w,?_,read.apply_symm_apply w⟩
      change H (read (read.symm w))=0
      rw [read.apply_symm_apply]
      exact hw
  have rangeO : output.range=K := by
    change (G.ker.subtype.comp (read.toLinearMap.comp C₀.ker.subtype)).range=H.ker.map G.ker.subtype
    rw [LinearMap.range_comp,LinearMap.range_comp,Submodule.range_subtype,rangeC]
  have inj : Injective output := Subtype.val_injective.comp (read.injective.comp Subtype.val_injective)
  let e := (LinearEquiv.ofInjective output inj).trans (LinearEquiv.ofEq _ _ rangeO)
  have pair (Q : C₀.ker) (u v : Cov) : pencilAt W C₀ u v Q=
      HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1) (e Q).val (cot u) (cot v) :=
    P.frameHeldTensor_read b s hs Q.val u v
  refine ⟨e,pair,?_,?_⟩
  · intro u v
    constructor
    · intro hv t
      obtain ⟨Q,rfl⟩ := e.surjective t
      rw [←pair]
      exact DFunLike.congr_fun (show pencilAt W C₀ u v=0 from hv) Q
    · intro h
      apply LinearMap.ext
      intro Q
      exact (pair Q u v).trans (h (e Q))
  · intro t u sign
    obtain ⟨Q,rfl⟩ := e.surjective t
    rw [e.symm_apply_apply]
    have square : pencilAt W C₀ u u Q = originalSquare (I := IM) k.1 (cot u) (e Q).val :=
      (pair Q u u).trans (HeldPencil.bilinear_diagonal
        (Stress.referenceNormalSprayStressQuadratic IM M k.1) (e Q).val (cot u))
    change (0<sign*pencilAt W C₀ u u Q) ↔ _
    rw [square]

abbrev MaterialKernelPatch.intrinsicStressAtMark (q : Parameter) (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    (AtCompression q x hx imm).ker ≃ₗ[ℝ] NativeKer radius B (materialRawDecode (n := n) q) (sprayMark ord (μ x)) :=
  (P.canonicalFrameReadings b q (MarkAt q x) hx imm).choose

set_option maxHeartbeats 900000 in
def MaterialKernelPatch.graphFrameEquiv (q : Parameter) (x : ChartSpace)
    (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    ModelKer P ≃ₗ[ℝ] (AtCompression q x hx imm).ker := by
  let p := (materialRawDecode (n := n) q,x)
  let s := MarkAt q x
  let hs := P.within_support p hx
  let S := supportedKernelParametrization (BaseOp P) P.center_onto (P.compression p)
  let E' := P.formEquiv b s hs
  let T := E'.toLinearMap.comp S.toLinearMap
  have mono : Injective T := by
    intro u v eq
    have pair : (u,(P.rawRead (q,x)).1 u)=(v,(P.rawRead (q,x)).1 v) :=
      (Split P).injective (E'.injective eq)
    exact congrArg Prod.fst pair
  have image : T.range=(AtCompression q x hx imm).ker := by
    exact (LinearMap.range_comp S.toLinearMap E'.toLinearMap).trans
      ((P.form_kernel_graph b p hx s.2).trans (P.cubicCompression_ker b q s hs imm).symm)
  exact (LinearEquiv.ofInjective T mono).trans (LinearEquiv.ofEq _ _ image)

abbrev MaterialKernelPatch.frameBetweenMarks (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    (AtCompression q a ha imm).ker ≃ₗ[ℝ] (AtCompression q x hx imm).ker :=
  (P.graphFrameEquiv b q a ha imm).symm.trans (P.graphFrameEquiv b q x hx imm)

private theorem read_polar_coordinates {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (read : U →ₗ[ℝ] LinearMap.BilinForm ℝ V) (inj : Injective read)
    (cot : W → V) (onto : Surjective cot) (a b : U)
    (eq : ∀ u v, read a (cot u) (cot v) = read b (cot u) (cot v)) : a=b := by
  apply inj
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  obtain ⟨u,rfl⟩ := onto x
  obtain ⟨v,rfl⟩ := onto y
  exact eq u v

set_option maxHeartbeats 1800000 in
/-- Polar readings determine the underlying original tensor and hence
the apparently chosen map to the physical kernel. -/
theorem MaterialKernelPatch.nativeStressAtMark_eq_tensor
    (q : Parameter) (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (Q : (AtCompression q x hx imm).ker) :
    let s := MarkAt q x
    let hs := P.within_support (materialRawDecode (n := n) q,x) hx
    (P.intrinsicStressAtMark b q x hx imm Q).val=P.frameHeldTensor b s hs Q.val := by
  intro s hs
  let p := (μ x).1.1
  let cot := P.frameCotangent s hs
  have reads := (P.canonicalFrameReadings b q s hx imm).choose_spec.1 Q
  let form := Stress.referenceNormalSprayStressQuadratic IM M p
  have mono := HeldPencil.bilinear_injective form
    (Stress.referenceNormalSprayStressQuadratic_spec (I := IM) (M := M) p).1
  exact read_polar_coordinates (HeldPencil.bilinear form) mono cot cot.surjective
    (P.intrinsicStressAtMark b q x hx imm Q).val (P.frameHeldTensor b s hs Q.val)
    (fun u v => (reads u v).symm.trans (P.frameHeldTensor_read b s hs Q.val u v))

/-- The actual graph is evaluated in the fixed anchor of the original
bundle. The two summands insert the model kernel and its graph into
the domain of the elected held map. -/
def MaterialKernelPatch.kernelStressFrame (q : Parameter) (x : ChartSpace) : ModelKer P →L[ℝ] StressModel :=
  let i := ContinuousLinearMap.inl ℝ (ModelKer P) (ModelKer P)ᗮ
  let j := ContinuousLinearMap.inr ℝ (ModelKer P) (ModelKer P)ᗮ
  (P.inclusion x).comp ((Split P).toContinuousLinearMap.comp (i+j.comp (P.rawRead (q,x)).1))

theorem MaterialKernelPatch.kernelStressFrame_apply (q : Parameter) (x : ChartSpace) (v : ModelKer P) :
    P.kernelStressFrame q x v=P.inclusion x ((Split P) (v,(P.rawRead (q,x)).1 v)) := by
  apply congrArg (P.inclusion x)
  apply congrArg (Split P)
  exact Prod.ext (add_zero _) (zero_add _)

set_option maxHeartbeats 1200000 in
theorem MaterialKernelPatch.kernelStressFrame_realizes
    (q : Parameter) (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (t : ModelKer P) :
    let hs := P.within_support (materialRawDecode (n := n) q,x) hx
    let e := P.graphFrameEquiv b q x hx imm
    P.ambient x hs (P.intrinsicStressAtMark b q x hx imm (e t)).val=P.kernelStressFrame q x t := by
  intro hs e
  let s := MarkAt q x
  let w := (Split P) (t,(P.rawRead (q,x)).1 t)
  let F := P.formEquiv b s hs
  let J := fun d : P.domain => P.ambient x hs (P.heldCoord x hs d).val
  have step := congrArg (P.ambient x hs) (P.nativeStressAtMark_eq_tensor b q x hx imm (e t))
  have back : J (F.symm (F w))=J w := congrArg J (F.symm_apply_apply w)
  exact step.trans (back.trans ((P.inclusion_eq x hs w).trans (P.kernelStressFrame_apply q x t).symm))

theorem MaterialKernelPatch.kernelStressFrame_smooth (q : Parameter) :
    ContDiffOn ℝ ∞ (P.kernelStressFrame q) {x | (q,x)∈P.rawSource} := by
  let U : Set ChartSpace := {x | (q,x)∈P.rawSource}
  have chart : ContDiffOn ℝ ∞ (fun x => P.rawRead (q,x)) U :=
    P.raw_submersion.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h => h)
  have inc := P.inclusion_smooth.mono (show U⊆P.support from fun x h => P.within_support (materialRawDecode (n := n) q,x) h)
  exact inc.clm_comp (contDiffOn_const.clm_comp (contDiffOn_const.add (contDiffOn_const.clm_comp chart.fst)))

/-- The same fixed coordinates used in a full signed-group
neighborhood, with values now in the anchor of the physical bundle. -/
def MaterialKernelPatch.originalStressChart (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (x : ChartSpace) :
    CubicKernelCoordinates (AtCompression q a ha imm).ker →L[ℝ] StressModel :=
  let e := P.graphFrameEquiv b q a ha imm
  let encode := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  (P.kernelStressFrame q x).comp (encode.symm.trans e.symm).toContinuousLinearEquiv.toContinuousLinearMap

set_option maxHeartbeats 1000000 in
theorem MaterialKernelPatch.originalStressChart_realizes
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker) :
    let encode := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
    let e := P.frameBetweenMarks b q a ha x hx imm
    let native := P.intrinsicStressAtMark b q x hx imm
    let hs := P.within_support (materialRawDecode (n := n) q,x) hx
    P.ambient x hs (native (e (encode.symm v))).val=P.originalStressChart b q a ha imm x v :=
  P.kernelStressFrame_realizes b q x hx imm
    ((P.graphFrameEquiv b q a ha imm).symm
      ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm v))

theorem MaterialKernelPatch.originalStressChart_injective
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (x : ChartSpace) (hx : (q,x)∈P.rawSource) :
    Injective (P.originalStressChart b q a ha imm x) := by
  let encode := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let e := P.frameBetweenMarks b q a ha x hx imm
  let native := P.intrinsicStressAtMark b q x hx imm
  let hs := P.within_support (materialRawDecode (n := n) q,x) hx
  intro v w eq
  apply encode.symm.injective
  apply e.injective
  apply native.injective
  apply Subtype.ext
  apply (P.ambient x hs).injective
  exact (P.originalStressChart_realizes b q a ha imm x hx v).trans
    (eq.trans (P.originalStressChart_realizes b q a ha imm x hx w).symm)

theorem MaterialKernelPatch.originalStressChart_smooth
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    ContDiffOn ℝ ∞ (P.originalStressChart b q a ha imm) {x | (q,x)∈P.rawSource} :=
  (P.kernelStressFrame_smooth q).clm_comp contDiffOn_const

/-- Recover the numerical stress from the actual anchor coordinate of
a physical tensor. The map is defined on the entire anchor space. -/
def MaterialKernelPatch.originalStressRecovery (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (x : ChartSpace) :
    StressModel →L[ℝ] CubicKernelCoordinates (AtCompression q a ha imm).ker :=
  ProbeRetraction.retract (NativeNormalCoefficients.coordinatePairing StressModel) (P.originalStressChart b q a ha imm x)

theorem MaterialKernelPatch.originalStressRecovery_smooth
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    ContDiffOn ℝ ∞ (P.originalStressRecovery b q a ha imm) {x | (q,x)∈P.rawSource} := by
  have op : IsOpen {x | (q,x)∈P.rawSource} := P.raw_submersion.1.preimage (continuous_const.prodMk continuous_id)
  intro x hx
  exact (ProbeRetraction.retract_smoothAt (NativeNormalCoefficients.coordinatePairing StressModel)
    NativeNormalCoefficients.coordinatePairing_pos
    (P.originalStressChart b q a ha imm) x ((P.originalStressChart_smooth b q a ha imm).contDiffAt (op.mem_nhds hx))
      (P.originalStressChart_injective b q a ha imm x hx)).contDiffWithinAt

set_option maxHeartbeats 1200000 in
theorem MaterialKernelPatch.originalStressRecovery_read
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (Q : NativeKer radius B (materialRawDecode (n := n) q) (sprayMark ord (μ x))) :
    let e := P.frameBetweenMarks b q a ha x hx imm
    let native := P.intrinsicStressAtMark b q x hx imm
    let encode := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
    let hs := P.within_support (materialRawDecode (n := n) q,x) hx
    P.originalStressRecovery b q a ha imm x (P.ambient x hs Q.val)=encode (e.symm (native.symm Q)) := by
  intro e native encode hs
  let v := encode (e.symm (native.symm Q))
  have atv := P.originalStressChart_realizes b q a ha imm x hx v
  have recover : native (e (encode.symm v))=Q :=
    (congrArg (fun a => native (e a)) (encode.symm_apply_apply (e.symm (native.symm Q)))).trans
      ((congrArg native (e.apply_symm_apply (native.symm Q))).trans (native.apply_symm_apply Q))
  have ah : P.ambient x hs Q.val=P.originalStressChart b q a ha imm x v :=
    (congrArg (P.ambient x hs) (congrArg Subtype.val recover.symm)).trans atv
  exact (congrArg (P.originalStressRecovery b q a ha imm x) ah).trans
    (ProbeRetraction.retract_left (NativeNormalCoefficients.coordinatePairing StressModel)
      NativeNormalCoefficients.coordinatePairing_pos (P.originalStressChart b q a ha imm x)
      (P.originalStressChart_injective b q a ha imm x hx) v)

end MaterialPatchProofs

#print axioms MaterialKernelPatch.nativeStressAtMark_eq_tensor

#print axioms MaterialKernelPatch.kernelStressFrame_apply
#print axioms MaterialKernelPatch.kernelStressFrame_realizes

#print axioms MaterialKernelPatch.kernelStressFrame_smooth
#print axioms MaterialKernelPatch.originalStressChart_realizes

#print axioms MaterialKernelPatch.originalStressChart_injective

#print axioms MaterialKernelPatch.originalStressChart_smooth

#print axioms MaterialKernelPatch.originalStressRecovery_smooth

#print axioms MaterialKernelPatch.originalStressRecovery_read


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
