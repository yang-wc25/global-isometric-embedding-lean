import CriticalEmbedding.Feedback.PhysicalBroadMark
import CriticalEmbedding.Endpoint.NativeAngularGround

/-! Shift the native angular field in the original source space.
A guard on the attained compact body includes every contracted
segment, because the body is convex and contains the origin. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open SpatialGaussianFamily
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev shiftMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev shiftMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev shiftMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] shiftMapNorm shiftMapSeminorm shiftMapSpace

private abbrev shiftMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev shiftMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := shiftMapNorm A B
  infer_instance

attribute [local instance 2300] shiftMapOpNorm shiftMapTopology

private abbrev shiftDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] shiftDualSeminorm

private abbrev shiftFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev shiftFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] shiftFormNorm shiftFormSeminorm

private abbrev shiftFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] shiftFormSpace

namespace NativeAngularField
variable {n k : ℕ} {M S Z P : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "X" => CriticalEmbedding.E n
variable {e : OpenPartialHomeomorph M (E n)} {F : M → E (criticalDim n)} {σ : ℝ}
  {«D» : NormalMeanChart S k F e σ} {basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {dC : (CriticalEmbedding.E n) → (CriticalEmbedding.E n) →L[ℝ] S →L[ℝ] E k} {ξ : (CriticalEmbedding.E n) × Z → StrongDual ℝ (CriticalEmbedding.E n)} {o : (CriticalEmbedding.E n) × Z}
  (field : NativeAngularField «D» basis dC ξ o)

/-- The actual frequency, the two parts of the native Hessian and the
two ground vectors in the original order of the polynomial mark. -/
def physicalShape (offset : X → Z) (z : X) (t : Z) : BroadShape n :=
  let p := (z,offset z+t)
  let std := EuclideanSpace.equiv (Fin n) ℝ
  (ξ p,markHessianForm (field.hessian p) std Complex.imCLM,
    markHessianForm (field.hessian p) std Complex.reCLM,field.realGround 0 p,field.realGround 1 p)

private theorem point_of_ray (K : Set P) (convex : Convex ℝ K) (zero : (0:P) ∈ K)
    (L : P →L[ℝ] Z) (ρ : ℝ) (θ : K) (t : ℝ) (ht : t ∈ Icc 0 ρ) :
    ∃ p : K, ρ • L p.val = t • L θ.val := by
  rcases (ht.1.trans ht.2).eq_or_lt with h|pos
  · have e : t = 0 := le_antisymm (ht.2.trans_eq h.symm) ht.1
    exact ⟨θ,by rw [e,h]⟩
  have a := div_nonneg ht.1 pos.le
  have b : t/ρ ≤ 1 := (div_le_one pos).mpr ht.2
  have member : (t/ρ) • θ.val ∈ K := by
    simpa only [smul_zero,add_zero] using
      convex θ.property zero a (sub_nonneg.mpr b) (by ring)
  refine ⟨⟨_,member⟩,?_⟩
  change ρ • L ((t/ρ) • θ.val) = _
  rw [map_smul,smul_smul,mul_comm ρ,div_mul_cancel₀ _ pos.ne']

/-- An open shift chart for all columns of the broad presentation
follows from the original field's guard and offset. There is no
smallness requirement on an inverse angular radius. -/
theorem physical_shift_window (offset : X → Z) (W : Set X)
    (op : IsOpen W) (smooth : ContDiffOn ℝ ∞ offset W)
    (K : Set P) (convex : Convex ℝ K) (zero : (0:P) ∈ K)
    (L : P →L[ℝ] Z) (ρ : ℝ)
    (inside : ∀ x ∈ W, ∀ θ : K, (x,offset x + ρ • L θ.val) ∈ field.guard) :
    ∃ U : Set (Z × X), IsOpen U ∧
      ContDiffOn ℝ ∞ (fun p : Z × X => field.physicalShape offset p.2 p.1) U ∧
      ∀ x ∈ W, ∀ θ : K, ∀ t ∈ Icc 0 ρ, (t • L θ.val,x) ∈ U := by
  let source := (Prod.snd : Z × X → X) ⁻¹' W
  let phase := fun p : Z × X => (p.2,offset p.2+p.1)
  let U := source ∩ phase ⁻¹' field.guard
  have reg : ContDiffOn ℝ ∞ phase source := contDiffOn_snd.prodMk
    ((smooth.comp contDiffOn_snd (fun _ h => h)).add contDiffOn_fst)
  have opened : IsOpen U :=
    reg.continuousOn.isOpen_inter_preimage (op.preimage continuous_snd) field.isOpen_guard
  have sm := reg.mono (inter_subset_left : U ⊆ source)
  have maps : Set.MapsTo phase U field.guard := fun _ h => h.2
  refine ⟨U,opened,?_,?_⟩
  · let std := EuclideanSpace.equiv (Fin n) ℝ
    exact (field.face.comp sm maps).prodMk
      (((field.hessianForm_smooth std Complex.imCLM).comp sm maps).prodMk
        (((field.hessianForm_smooth std Complex.reCLM).comp sm maps).prodMk
          (((field.realGround_smooth 0).comp sm maps).prodMk ((field.realGround_smooth 1).comp sm maps))))
  · intro x hx θ t ht
    obtain ⟨p,eq⟩ := point_of_ray K convex zero L ρ θ t ht
    exact ⟨hx,by rw [← eq]; exact inside x hx p⟩

private theorem physical_radial_hessian_form (a : ℝ) (H : Matrix (Fin n) (Fin n) ℂ)
    (part : ℂ →L[ℝ] ℝ) :
    markHessianForm (a • H) (EuclideanSpace.equiv (Fin n) ℝ) part =
      a • markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part := by
  ext u v
  simp [markHessianForm,materialPhaseBilinear,Matrix.smul_apply,map_smul,Finset.mul_sum,
    smul_eq_mul,mul_left_comm,mul_assoc,mul_comm]

/-- Read the same radially lifted sheet on the original normal chart.
This is the meaning of the five Gaussian coefficients consumed by the
broad mark; neither the chart nor its kernel frame is re-elected. -/
theorem physical_radial_read {Z' : Type*}
    [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [FiniteDimensional ℝ Z']
    [MeasurableSpace Z'] [BorelSpace Z']
    {ξ' : X × Z' → StrongDual ℝ X} {o' : X × Z'}
    (lift : NativeAngularField «D» basis dC ξ' o')
    (offset : X → Z) (liftOffset : X → Z') (z : X) (u : Z) (v : Z')
    (rad c : ℝ)
    (frequency : ξ' (z,liftOffset z+v) = rad • ξ (z,offset z+u))
    (right : lift.right (z,liftOffset z+v) = fun i => c • field.right (z,offset z+u) i)
    (hessian : lift.hessian (z,liftOffset z+v) = rad • field.hessian (z,offset z+u)) :
    let old := field.physicalShape offset z u
    lift.physicalShape liftOffset z v =
      (rad • old.1, rad • old.2.1, rad • old.2.2.1,
        (rad*c) • old.2.2.2.1, (rad*c) • old.2.2.2.2) ∧
    ‖lift.right (z,liftOffset z+v)‖ = ‖c‖ * ‖field.right (z,offset z+u)‖ := by
  intro old
  have ground (i : Fin 2) :
      lift.realGround i (z,liftOffset z+v) = (rad*c) • field.realGround i (z,offset z+u) := by
    change «D».groundVector z (ξ' (z,liftOffset z+v)) (lift.right (z,liftOffset z+v) i) = _
    rw [frequency,right]
    simp [NativeAngularField.realGround,NormalMeanChart.groundVector,NormalMeanChart.primaryVector,
      metricRowCoefficient,mixedStressCovector,ContinuousLinearMap.smul_comp,smul_smul,mul_comm]
  constructor
  · simp only [physicalShape,old,frequency,hessian,physical_radial_hessian_form,ground]
  · rw [right]
    exact norm_smul c _

/-- The actual polynomial placed on a broad sheet uses the five transported
coefficients from the same point. Width and lattice weight are unchanged. -/
theorem physical_radial_broad_mark {Z' : Type*}
    [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [FiniteDimensional ℝ Z']
    [MeasurableSpace Z'] [BorelSpace Z']
    {ξ' : X × Z' → StrongDual ℝ X} {o' : X × Z'}
    (lift : NativeAngularField «D» basis dC ξ' o')
    (offset : X → Z) (liftOffset : X → Z') (z : X) (u : Z) (v : Z')
    (rad c : ℝ)
    (frequency : ξ' (z,liftOffset z+v) = rad • ξ (z,offset z+u))
    (right : lift.right (z,liftOffset z+v) = fun i => c • field.right (z,offset z+u) i)
    (hessian : lift.hessian (z,liftOffset z+v) = rad • field.hessian (z,offset z+u))
    (s : ℕ) (d : {x : ℝ // 0 < x}) :
    let old := field.physicalShape offset z u
    broadMark s d (lift.physicalShape liftOffset z v) =
      broadMark s d (rad • old.1, rad • old.2.1, rad • old.2.2.1,
        (rad*c) • old.2.2.2.1, (rad*c) • old.2.2.2.2) := by
  intro old
  exact congrArg (broadMark s d)
    (field.physical_radial_read lift offset liftOffset z u v rad c frequency right hessian).1

#print axioms physical_radial_read
#print axioms physical_radial_broad_mark
#print axioms physicalShape
#print axioms physical_shift_window
end NativeAngularField
end CriticalEmbedding.Endpoint
