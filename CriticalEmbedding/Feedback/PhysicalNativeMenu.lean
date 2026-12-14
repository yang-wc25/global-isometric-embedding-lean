import CriticalEmbedding.Feedback.PhysicalNativeShape
import CriticalEmbedding.Feedback.GroundParameterMenu

/-! The actual physical singleton on the elected sheet. Its values
come from the native Hessian and ground positions. The cutoff of the
material centre is distinct from the fixed cutoff in the offset. -/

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
open SpatialGaussianFamily CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev nativeMenuMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev nativeMenuMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev nativeMenuMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] nativeMenuMapNorm nativeMenuMapSeminorm nativeMenuMapSpace

private abbrev nativeMenuMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev nativeMenuMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := nativeMenuMapNorm A B
  infer_instance

attribute [local instance 2300] nativeMenuMapOpNorm nativeMenuMapTopology

private abbrev nativeMenuDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] nativeMenuDualSeminorm

private abbrev nativeMenuFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev nativeMenuFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] nativeMenuFormNorm nativeMenuFormSeminorm

private abbrev nativeMenuFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] nativeMenuFormSpace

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


variable (offset : CriticalEmbedding.E n → Z) (W : Set (CriticalEmbedding.E n)) (op : IsOpen W) (reg : ContDiffOn ℝ ∞ offset W)
  (K : Set P) (read : P →L[ℝ] Z) (ρ : ℝ)
  (inside : ∀ x ∈ W, ∀ θ : K, (x,offset x + ρ • read θ.val) ∈ field.guard)
  (gate : CriticalEmbedding.E n → ℝ) (sg : ContDiff ℝ ∞ gate) (gs : tsupport gate ⊆ W)

include op reg inside sg gs in
private theorem native_gate_shape (θ : K) :
    ContDiff ℝ ∞ (fun x : X => gate x • field.physicalShape offset x (ρ • read θ.val)) := by
  let phase : X → X × Z := fun x => (x,offset x + ρ • read θ.val)
  let std := EuclideanSpace.equiv (Fin n) ℝ
  have smooth : ContDiffOn ℝ ∞ phase W := contDiffOn_id.prodMk (reg.add contDiffOn_const)
  have maps : Set.MapsTo phase W field.guard := by
    intro x hx
    exact inside x hx θ
  refine ground_cut_extension W op (fun x => field.physicalShape offset x (ρ • read θ.val)) ?_ gate sg gs
  exact (field.face.comp smooth maps).prodMk
    (((field.hessianForm_smooth std Complex.imCLM).comp smooth maps).prodMk
      (((field.hessianForm_smooth std Complex.reCLM).comp smooth maps).prodMk
        (((field.realGround_smooth 0).comp smooth maps).prodMk
          ((field.realGround_smooth 1).comp smooth maps))))

/-- The fixed translated sample, before introducing a material width.
Use the centre gate only for the smooth global extension. -/
def physicalNativeMenu : CenteredGaussianMenu K n := by
  let raw := fun (θ : K) (p : ℝ × X) =>
    let v := gate p.2 • field.physicalShape offset p.2 (ρ • read θ.val)
    (⟨p.1,1,v.1,v.2.1,v.2.2.1,fun _ => v.2.2.2.1,fun _ => v.2.2.2.2⟩ :
      PolynomialMark (Fin 1) n (criticalDim n))
  let std := EuclideanSpace.equiv (Fin n) ℝ
  let cut : ContDiffBump (0:X) := ⟨1,2,one_pos,by norm_num⟩
  refine {
    size := 1
    coordinate := fun k => (ContinuousLinearMap.proj k).comp std.toContinuousLinearMap
    grade := fun _ => 0
    multi := fun _ _ => 0
    cutoff := physicalGroundCutoff n
    regularCutoff := cut.contDiff
    compactCutoff := cut.hasCompactSupport
    plateau := ?_
    data := raw
    smooth := ?_ }
  · intro y hy
    apply cut.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall,dist_zero_right] using hy.le
  · intro θ
    have sm : ContDiff ℝ ∞ (fun p : ℝ × X =>
        gate p.2 • field.physicalShape offset p.2 (ρ • read θ.val)) :=
      (native_gate_shape field offset W op reg K read ρ inside gate sg gs θ).comp contDiff_snd
    exact ⟨contDiff_fst,contDiff_const,sm.fst,sm.snd.fst,sm.snd.snd.fst,
      fun _ => sm.snd.snd.snd.fst,fun _ => sm.snd.snd.snd.snd⟩


/-- The angular integrability check holds even for centres where the
underlying uncut sheet is only a set-theoretic extension. -/
theorem physical_native_damping [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (z : X) :
    Measurable (fun p : X × K => ((field.physicalNativeMenu offset W op reg K read ρ inside gate sg gs).mark p.2 (0,z)).damping p.1 p.1) := by
  let point := fun θ : K => (z,offset z + ρ • read θ.val)
  let std := EuclideanSpace.equiv (Fin n) ℝ
  let hess : K → ChartForm X := fun θ : K => markHessianForm (field.hessian (point θ)) std Complex.imCLM
  change Measurable (fun p : X × K => (gate z • hess p.2) p.1 p.1)
  by_cases hz : z ∈ W
  · have cp : Continuous point :=
      continuous_const.prodMk (continuous_const.add
        ((read.continuous.comp continuous_subtype_val).const_smul ρ))
    have ch : Continuous hess := continuous_iff_continuousAt.mpr fun θ =>
      ((field.hessianForm_smooth std Complex.imCLM).continuousOn.continuousAt
        (field.isOpen_guard.mem_nhds (inside z hz θ))).comp cp.continuousAt
    have scalar : Continuous (fun θ : K => gate z • hess θ) := continuous_const.smul ch
    have pair : Continuous (fun p : X × K => (gate z • hess p.2) p.1 p.1) :=
      ((scalar.comp continuous_snd).clm_apply continuous_fst).clm_apply continuous_fst
    exact pair.measurable
  · have zero : gate z = 0 := by
      by_contra ne
      exact hz (gs (subset_tsupport gate ne))
    change Measurable (fun p : X × K => gate z * hess p.2 p.1 p.1)
    simp only [zero,zero_mul]
    exact measurable_const

/-- Read the original shape through the centre plateau at every signed
width. Neither ground coefficient depends on that width. -/
theorem physical_native_entry (z : X) (hz : z ∈ W) (one : gate z = 1) (θ : K) (r : ℝ) :
    let p := (z,offset z + ρ • read θ.val)
    let m : PolynomialMark (Fin 1) n (criticalDim n) := (field.physicalNativeMenu offset W op reg K read ρ inside gate sg gs).mark θ (r,z)
    m.width = r ∧ m.weight = 1 ∧ m.frequency = ξ p ∧
      m.damping = markHessianForm (field.hessian p) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM ∧
      m.chirp = markHessianForm (field.hessian p) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM ∧
      m.realCoeff 0 = «D».groundVector z m.frequency (field.right p 0) ∧
      m.imagCoeff 0 = «D».groundVector z m.frequency (field.right p 1) ∧
      ∀ y : X, y ≠ 0 → 0 < m.damping y y := by
  intro p m
  let v := field.physicalShape offset z (ρ • read θ.val)
  have eq : m = (⟨r,1,v.1,v.2.1,v.2.2.1,fun _ => v.2.2.2.1,fun _ => v.2.2.2.2⟩ :
      PolynomialMark (Fin 1) n (criticalDim n)) := by
    change (⟨r,1,(gate z • v).1,(gate z • v).2.1,(gate z • v).2.2.1,
      fun _ => (gate z • v).2.2.2.1,fun _ => (gate z • v).2.2.2.2⟩ :
        PolynomialMark (Fin 1) n (criticalDim n)) = _
    rw [one,one_smul]
  rw [eq]
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · exact (rfl : field.realGround (0 : Fin 2) p =
      «D».groundVector z (ξ p) (field.right p (0 : Fin 2)))
  · exact (rfl : field.realGround (1 : Fin 2) p =
      «D».groundVector z (ξ p) (field.right p (1 : Fin 2)))
  · exact field.damping_definite (EuclideanSpace.equiv (Fin n) ℝ) (p:=p) (inside z hz θ)

#print axioms physicalNativeMenu
#print axioms physical_native_damping
#print axioms physical_native_entry
end NativeAngularField
end CriticalEmbedding.Endpoint
