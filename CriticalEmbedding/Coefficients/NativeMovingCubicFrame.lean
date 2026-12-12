import CriticalEmbedding.Coefficients.NativeMovingMaterialRows

/-! # The original moving family of cubic stress forms

The measured operator is expressed in the strong dual of the material
model. On every elected chart its model rows give the actual held forms.
Transporting the graph of the compression recovers the residual kernel
inside this very space of forms. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
private theorem kernelInFormCoordinates {E F G H : Type*}
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    [AddCommMonoid G] [Module ℝ G] [AddCommMonoid H] [Module ℝ H]
    (S : Submodule ℝ E) (a : E ≃ₗ[ℝ] F) (b : E ≃ₗ[ℝ] G) (L : F →ₗ[ℝ] H)
    (kernel : S.map a.toLinearMap = L.ker) :
    S.map b.toLinearMap = (L.comp (a.toLinearMap.comp b.symm.toLinearMap)).ker := by
  ext Q
  constructor
  · rintro ⟨w,hw,rfl⟩
    change L (a (b.symm (b w))) = 0
    rw [b.symm_apply_apply]
    change a w ∈ L.ker
    rw [← kernel]
    exact ⟨w,hw,rfl⟩
  · intro hQ
    have ht : a (b.symm Q) ∈ L.ker := hQ
    rw [← kernel] at ht
    obtain ⟨w,hw,eq⟩ := ht
    have same : w = b.symm Q := a.injective eq
    exact ⟨w,hw,(congrArg b same).trans (b.apply_symm_apply Q)⟩

private def composeBefore {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (T : A →L[ℝ] B) :
    (B →L[ℝ] C) →L[ℝ] (A →L[ℝ] C) :=
  (ContinuousLinearMap.compL ℝ A B C).flip T

private def composeAfter {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (T : B →L[ℝ] C) :
    (A →L[ℝ] B) →L[ℝ] (A →L[ℝ] C) :=
  ContinuousLinearMap.compL ℝ A B C T

private def bilinearPull {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (T : Z →L[ℝ] X) :
    OrdinaryBilinearForm X →L[ℝ] OrdinaryBilinearForm Z :=
  let read := composeBefore (C := ℝ) T
  (composeBefore (C := Z →L[ℝ] ℝ) T).comp (composeAfter (A := X) read)

private theorem bilinearPull_apply {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (T : Z →L[ℝ] X) (Q : OrdinaryBilinearForm X) (u v : Z) :
    bilinearPull T Q u v=Q (T u) (T v) := rfl

private theorem dualSpan_of_frame {I U V : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid V] [Module ℝ V] (e : U ≃ₗ[ℝ] V)
    (row : I → Module.Dual ℝ U) (read : I → Module.Dual ℝ V) (L : Set I)
    (value : ∀ i u,read i (e u)=row i u) (hs : Submodule.span ℝ (row '' L)=⊤) :
    Submodule.span ℝ (read '' L)=⊤ := by
  let push : Module.Dual ℝ U →ₗ[ℝ] Module.Dual ℝ V := e.symm.toLinearMap.dualMap
  have epi : Surjective push := by
    intro h
    refine ⟨h.comp e.toLinearMap,LinearMap.ext fun v => ?_⟩
    have eq := congrArg h (e.apply_symm_apply v)
    exact eq
  have eq (i : I) : push (row i)=read i := by
    ext v
    obtain ⟨u,rfl⟩ := e.surjective v
    change row i (e.symm (e u))=read i (e u)
    rw [e.symm_apply_apply,value]
  have image : push '' (row '' L)=read '' L := by
    ext t
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
      exact ⟨i,hi,(eq i).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨row i,⟨i,hi,rfl⟩,eq i⟩
  rw [←image,←Submodule.map_span,hs,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr epi

private theorem rangeAfterCoordinates {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (coord : X ≃L[ℝ] Y)
    (F : X →L[ℝ] Z) (param : Y →L[ℝ] Z) (atCoord : ∀ x, F x = param (coord x)) :
    F.range = param.range := by
  apply Submodule.ext
  intro w
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨coord x,(atCoord x).symm⟩
  · rintro ⟨y,rfl⟩
    refine ⟨coord.symm y,?_⟩
    exact (atCoord (coord.symm y)).trans (congrArg param (coord.apply_symm_apply y))

private theorem smoothPostcomposeOnProduct {X Y W U V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set X}
    {F : X → W →L[ℝ] U} (T : U →L[ℝ] V) (h : ContDiffOn ℝ ∞ F S) :
    ContDiffOn ℝ ∞ (fun p : X × Y => T.comp (F p.1)) (S ×ˢ univ) :=
  contDiffOn_const.clm_comp (h.comp contDiff_fst.contDiffOn (fun _ hp => hp.1))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)

/-- Re-express the actual unordered stress tensor in the fixed chart dual. -/
def materialPencilRead : Primitives →L[ℝ] OrdinaryBilinearForm Cov :=
  (bilinearPull (modelCotangentBasis b).equivFun.toContinuousLinearEquiv.toContinuousLinearMap).comp (materialStress n)

theorem materialPencilRead_eval (t : Primitives) (u v : Cov) :
    materialPencilRead b t u v=materialStress n t ((modelCotangentBasis b).equivFun u) ((modelCotangentBasis b).equivFun v) := rfl

theorem materialPencilRead_injective : Injective (materialPencilRead b) := by
  intro u v eq
  apply materialStress_injective n
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := (modelCotangentBasis b).equivFun.surjective x
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨c,rfl⟩ := (modelCotangentBasis b).equivFun.surjective y
  exact DFunLike.congr_fun (DFunLike.congr_fun eq a) c

section ActualPencil

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

/-- This is the continuous bilinear operator used in the moving material
incidence. The held frame can be evaluated at every joint mark and velocity. -/
def MaterialKernelPatch.cubicOperator (p : ChartSpace × Velocities P) :
    P.domain →L[ℝ] OrdinaryBilinearForm Cov :=
  (materialPencilRead b).comp (P.primitive b p.1)

def MaterialKernelPatch.cubicBeta (p : ChartSpace × Velocities P) (i : Label) := P.beta p.1 i
def MaterialKernelPatch.cubicMask (p : ChartSpace × Velocities P) (i : Label) := P.mask p.1 i

section InputRegularity
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance cubicFormGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance cubicFormSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance cubicOpGroup {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

private local instance cubicOpSpace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

set_option synthInstance.maxSize 4096 in
/-- All three source functions in a material cubic chart are smooth on the
joint mark and velocity domain. The submersive map's own value lies there. -/
theorem MaterialKernelPatch.cubic_inputs (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let U := P.support ×ˢ (univ : Set (Velocities P))
    IsOpen U ∧ ContDiffOn ℝ ∞ (P.cubicOperator b) U ∧
      (∀ i,ContDiffOn ℝ ∞ (fun p => P.cubicBeta p i) U) ∧
      (∀ i,ContDiffOn ℝ ∞ (fun p => P.cubicMask p i) U) ∧
      ∀ p∈P.rawSource,(p.2,(P.rawRead p).2)∈U := by
  intro U
  obtain ⟨frame,hs,hm⟩ := P.measured_rows_smooth b hf hflag hsite
  have base : MapsTo (Prod.fst : ChartSpace × Velocities P → ChartSpace) U P.support := fun _ hp => hp.1
  exact ⟨P.open_support.prod isOpen_univ,smoothPostcomposeOnProduct (Y := Velocities P) (materialPencilRead b) frame,
    fun i => (hs i).comp contDiff_fst.contDiffOn base,fun i => (hm i).comp contDiff_fst.contDiffOn base,
    fun p hp => ⟨P.within_support (materialRawDecode (n := n) p.1,p.2) hp,mem_univ _⟩⟩

end InputRegularity

def MaterialKernelPatch.materialForm (p : ChartSpace × Velocities P) :
    P.domain →ₗ[ℝ] LinearMap.BilinForm ℝ Cov where
  toFun u := (P.cubicOperator b p u).toLinearMap₁₂
  map_add' u v := by
    ext x y
    exact DFunLike.congr_fun (DFunLike.congr_fun (map_add (P.cubicOperator b p) u v) x) y
  map_smul' s v := by
    ext x y
    exact DFunLike.congr_fun (DFunLike.congr_fun (map_smul (P.cubicOperator b p) s v) x) y

theorem MaterialKernelPatch.materialForm_apply (p : ChartSpace × Velocities P) (w : P.domain) (u v : Cov) :
    P.materialForm b p w u v=P.cubicOperator b p w u v := rfl

theorem MaterialKernelPatch.materialForm_symmetric (p : ChartSpace × Velocities P) (w : P.domain) (u v : Cov) :
    P.materialForm b p w u v=P.materialForm b p w v u :=
  materialStress_symm (P.primitive b p.1 w)
    ((modelCotangentBasis b).equivFun u) ((modelCotangentBasis b).equivFun v)

theorem MaterialKernelPatch.materialForm_injective (p : ChartSpace × Velocities P) (hp : p.1∈P.support) :
    Injective (P.materialForm b p) := by
  intro u v h
  apply (P.primitive_range b p.1 hp).1
  apply materialPencilRead_injective b
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro c
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) c

/-- The moving model covectors pull back to the two original tangent-chart
covectors. Evaluating the chart tensor gives the genuine polarized stress. -/
theorem MaterialKernelPatch.materialForm_original (p : ChartSpace × Velocities P) (hp : p.1∈P.support)
    (w : P.domain) (u v : Cov) :
    let x := (μ p.1).1.1
    let frame := (chart_tangent_equiv (P.material_source p.1 hp)).choose
    P.materialForm b p w u v=HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x)
      (P.heldCoord p.1 hp w).val (u.comp frame.toContinuousLinearMap) (v.comp frame.toContinuousLinearMap) := by
  intro x frame
  let hx := P.material_source p.1 hp
  let e := originalStressCoordinates b hx
  let Q := (P.heldCoord p.1 hp w).val
  have cov (a : Cov) : (materialCoframe b hx).equivFun (a.comp frame.toContinuousLinearMap) =
      (modelCotangentBasis b).equivFun a := by
    funext i
    rw [modelCotangentBasis_apply]
    change (materialCoframe b hx).repr _ i=_
    rw [materialCoframe_repr]
    change a (frame (frame.symm (b i)))=_
    rw [frame.apply_symm_apply]
  have mixed := originalStressCoordinates_mixed b hx (u.comp frame.toContinuousLinearMap) (v.comp frame.toContinuousLinearMap) (e Q)
  change _=HeldPencil.bilinear _ Q _ _
  change materialStress n (P.primitive b p.1 w) _ _=_
  rw [P.primitive_original b p.1 hp]
  change HeldPencil.bilinear _ (e.symm (e Q)) _ _ = materialStress n (e Q) _ _ at mixed
  simp only [e.symm_apply_apply,cov] at mixed
  exact mixed.symm

/-- The canonical identification from the modeled held fiber to the
actual evaluated space of bilinear forms. -/
def MaterialKernelPatch.formEquiv (p : ChartSpace × Velocities P) (hp : p.1∈P.support) :
    P.domain ≃ₗ[ℝ] (P.materialForm b p).range := LinearEquiv.ofInjective _ (P.materialForm_injective b p hp)

/-- Masked evaluation at the same covector in both slots of an actual form. -/
def maskedFormSquare {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (a : X) (s : ℝ) : Module.Dual ℝ W where
  toFun Q := s * Q.val a a
  map_add' Q T := by change s*(Q.val a a+T.val a a)=_; rw [mul_add]
  map_smul' c Q := by change s*(c*Q.val a a)=c*(s*Q.val a a); ring

/-- In the chart form range the actual measured square is precisely the
functional used by the optional-row floor on the original kernel. -/
theorem MaterialKernelPatch.form_square_on_frame (p : ChartSpace × Velocities P) (hp : p.1∈P.support)
    (i : Label) (w : P.domain) :
    maskedFormSquare (P.materialForm b p).range (P.cubicBeta p i) (P.cubicMask p i) (P.formEquiv b p hp w)
      = P.measuredRow b p.1 i w := by
  let a := (modelCotangentBasis b).equivFun (P.beta p.1 i)
  change P.mask p.1 i * materialStress n (P.primitive b p.1 w) a a=_
  rw [←materialSquareRow_apply]
  simp only [MaterialKernelPatch.measuredRow,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.sum_apply,LinearMap.proj_apply,smul_eq_mul,dotProduct] <;> rfl

/-- Every retained set of at least the prescribed size spans the complete
dual of the actual space of stress forms on this material chart. -/
theorem MaterialKernelPatch.forms_erased_span (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    {κ : ℝ} (hκ : 0<κ) (floor : OriginalOptionalFloor (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z sf ds m ρ θ d g lo hi δ C code ε κ)
    (p : ChartSpace × Velocities P) (hp : p.1∈P.support) (L : Finset Label)
    (count : (31*n+9)/10≤L.card) :
    Submodule.span ℝ ((fun i => maskedFormSquare (P.materialForm b p).range
      (P.cubicBeta p i) (P.cubicMask p i)) '' (L : Set Label))=⊤ := by
  exact dualSpan_of_frame (P.formEquiv b p hp) (P.measuredRow b p.1)
    (fun i => maskedFormSquare (P.materialForm b p).range (P.cubicBeta p i) (P.cubicMask p i)) L
    (P.form_square_on_frame b p hp) (P.erased_measured_span b g hf hκ floor p.1 hp L count)

/-- The codomain of this operator is the original normal space at the
moving mark. It acts on the actual held forms in the material dual. -/
def MaterialKernelPatch.formCompression (q : (Label → FourEnergy →L[ℝ] Amb))
    (p : ChartSpace × Velocities P) (hp : p.1∈P.support) :
    (P.materialForm b p).range →ₗ[ℝ] Nrm (μ p.1).1.1 :=
  (MC radius B q (sprayMark ord (μ p.1))).toLinearMap.comp
    ((P.heldCoord p.1 hp).toLinearMap.comp (P.formEquiv b p hp).symm.toLinearMap)

theorem MaterialKernelPatch.formCompression_onto (q : (Label → FourEnergy →L[ℝ] Amb))
    (p : ChartSpace × Velocities P) (hp : p.1∈P.support)
    (rawEpi : Surjective (MC radius B q (sprayMark ord (μ p.1)))) :
    Surjective (P.formCompression b q p hp) :=
  rawEpi.comp ((P.heldCoord p.1 hp).surjective.comp (P.formEquiv b p hp).symm.surjective)

/-- At every actual graph value the unsheared kernel parametrization
has precisely the same image in the moving space of stress forms as
the kernel of the original physical compression. -/
theorem MaterialKernelPatch.form_kernel_graph (p : Raw×ChartSpace) (hp : p∈P.source)
    (vel : Velocities P) :
    let mark := (p.2,vel)
    let hx := P.within_support p hp
    let fallback := supportedKernelParametrization (P.compression P.center) P.center_onto (P.compression p)
    fallback.range.map (P.formEquiv b mark hx).toLinearMap=(P.formCompression b p.1 mark hx).ker := by
  intro mark hx graph
  exact kernelInFormCoordinates graph.range (P.heldCoord p.2 hx) (P.formEquiv b mark hx)
    (MC radius B p.1 (sprayMark ord (μ p.2))).toLinearMap (P.kernel_eq p hp)

/-- Ordering a basis of the original kernel preserves its graph and the
residual space, for every ordering of all its coordinates. The displayed
section is the one used in Grassmann coordinates for the cubic incidence. -/
theorem MaterialKernelPatch.ordered_form_kernel_graph {I₀ : Type*} [Fintype I₀]
    (p : Raw×ChartSpace) (hp : p∈P.source) (v : Velocities P)
    (coord : (I₀ → ℝ) ≃L[ℝ] (P.compression P.center).ker) :
    let base := P.compression P.center
    let split := supportedRankKernelCoordinates base
    let slope := supportedRankKernelGraph base P.center_onto (P.compression p)
    let sectionMap := split.toContinuousLinearMap.comp
      (((ContinuousLinearMap.id ℝ base.ker).prod slope).comp coord.toContinuousLinearMap)
    let s := (p.2,v)
    let hx := P.within_support p hp
    sectionMap.range.map (P.materialForm b s).rangeRestrict=(P.formCompression b p.1 s hx).ker := by
  intro base split slope F s hx
  let param := supportedKernelParametrization base P.center_onto (P.compression p)
  have ran : F.range=param.range := rangeAfterCoordinates coord F param (fun _ => rfl)
  rw [ran]
  exact P.form_kernel_graph b p hp v

end ActualPencil

#print axioms materialPencilRead_eval
#print axioms materialPencilRead_injective
#print axioms MaterialKernelPatch.materialForm_apply
#print axioms MaterialKernelPatch.materialForm_symmetric
#print axioms MaterialKernelPatch.materialForm_injective
#print axioms MaterialKernelPatch.form_square_on_frame
#print axioms MaterialKernelPatch.formCompression_onto
#print axioms MaterialKernelPatch.cubic_inputs
#print axioms MaterialKernelPatch.materialForm_original
#print axioms MaterialKernelPatch.forms_erased_span
#print axioms MaterialKernelPatch.form_kernel_graph
#print axioms MaterialKernelPatch.ordered_form_kernel_graph

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
