import CriticalEmbedding.Coefficients.NativeStressCoordinates
import CriticalEmbedding.Coefficients.InstalledPaidWindow

/-!
# The C05 kernel on the original prescribed stress bundle

The coordinate bundle records an equivalence with the original stress
fiber. This file applies that equivalence to the actual held and optional
rows. Its kernel is linearly equivalent to the original kernel, and the
quantitative floor uses the prescribed stress metric on the original
tensor. No comparison constant with an arbitrary coordinate norm enters.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff TensorProduct Topology BigOperators Bundle

namespace CriticalEmbedding.Coefficients.NativeStress

section Algebra

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Changing the domain by the recorded fiber equivalence gives the
same kernel, with both directions explicitly specified. -/
def kernelEquiv (e : U ≃ₗ[ℝ] V) (L : V →ₗ[ℝ] W) :
    (L.comp e.toLinearMap).ker ≃ₗ[ℝ] L.ker where
  toFun u := ⟨e u, u.property⟩
  invFun v := ⟨e.symm v, by
    change L (e (e.symm v)) = 0
    rw [e.apply_symm_apply]
    exact v.property⟩
  left_inv u := by apply Subtype.ext; exact e.symm_apply_apply u
  right_inv v := by apply Subtype.ext; exact e.apply_symm_apply v
  map_add' u v := by apply Subtype.ext; exact map_add e (u : U) (v : U)
  map_smul' c v := by apply Subtype.ext; exact map_smul e c (v : U)

theorem kernelEquiv_apply (e : U ≃ₗ[ℝ] V) (L : V →ₗ[ℝ] W)
    (u : (L.comp e.toLinearMap).ker) :
    (kernelEquiv e L u : V) = e u := rfl

theorem kernel_finrank (e : U ≃ₗ[ℝ] V) (L : V →ₗ[ℝ] W) :
    Module.finrank ℝ (L.comp e.toLinearMap).ker = Module.finrank ℝ L.ker :=
  (kernelEquiv e L).finrank_eq

/-- Each restricted optional row is the same functional after the
kernel equivalence, including its actual scalar mask. -/
theorem kernel_row_identity (e : U ≃ₗ[ℝ] V) (L : V →ₗ[ℝ] W)
    (row : V →ₗ[ℝ] ℝ) (c : ℝ) (u : (L.comp e.toLinearMap).ker) :
    c * (row.comp e.toLinearMap) u = c * row (kernelEquiv e L u) := rfl

theorem kernel_injective_iff (e : U ≃ₗ[ℝ] V) (L : V →ₗ[ℝ] W) :
    Function.Injective (L.comp e.toLinearMap) ↔ Function.Injective L := by
  constructor
  · intro h v w hvw
    apply e.symm.injective
    apply h
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using hvw
  · exact fun h => h.comp e.injective

end Algebra

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance kernelRelationsClosed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance kernelSquareNormed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

section ActualRows

variable {E H M Mark Site Color : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [TopologicalSpace Mark] [CompactSpace Mark] [Fintype Site]
  {n q k m : ℕ}

local notation "S" => SymmetricSquare E
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "Y" => StressCoordinateModel n

private local instance originalFiberNormed (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup S)

private local instance originalFiberSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ S)

private local instance originalFiberFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ S)

variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot)

local notation "New" => VectorBundleCore.Fiber (core (I := I) b foot hfoot)

private abbrev nativeRiemannian : RiemannianBundle New :=
  ⟨(continuousMetric g b foot hfoot).toRiemannianMetric⟩

private local instance nativeFinite (z : ℝ × Mark) : FiniteDimensional ℝ (New z) :=
  VectorBundle.finiteDimensional ℝ Y New z

/-- The C05 norm is precisely the original metric quadratic form after
the recorded fiber identification. -/
theorem norm_sq_original_metric (z : ℝ × Mark) (Q : New z) :
    letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
    ‖Q‖^2 = stressMetricForm g (foot z.2)
      (fiberEquiv (I := I) b foot hfoot z Q) (fiberEquiv (I := I) b foot hfoot z Q) := by
  letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
  rw [← real_inner_self_eq_norm_sq] <;> rfl

theorem inverse_norm_sq_original_metric (z : ℝ × Mark) (Q : Old (foot z.2)) :
    letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
    ‖(fiberEquiv (I := I) b foot hfoot z).symm Q‖^2 = stressMetricForm g (foot z.2) Q Q := by
  letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
  rw [norm_sq_original_metric g b foot hfoot,ContinuousLinearEquiv.apply_symm_apply]

/-- The original diagonal stress contraction, as a linear row on the
actual stress fiber at the material point. -/
def originalSquare (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) : Old x →L[ℝ] ℝ :=
  intrinsicSquareReading (Stress.referenceNormalSprayStressQuadratic I M x) ξ

theorem originalSquare_apply (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (Q : Old x) :
    originalSquare (I := I) x ξ Q =
      supportedRankCovectorSquare ξ.toLinearMap (stressFiberEquiv I M x Q) :=
  (Stress.referenceNormalSprayStressQuadratic_spec (I := I) (M := M) x).2 Q ξ

/-- Pull back each original harmonic row through the same fiber map. -/
def pullbackHarmonics
    (H : (z : ℝ × Mark) → Fin 2 → Fin k → Old (foot z.2) →L[ℝ] ℝ)
    (z : ℝ × Mark) (a : Fin 2) (l : Fin k) : New z →L[ℝ] ℝ :=
  (H z a l).comp (fiberEquiv (I := I) b foot hfoot z).toContinuousLinearMap

/-- These are the original physical held equations. The measuring
potential is the same solved array, and every harmonic is an original
stress row at the same point, pulse and angular mark. -/
def originalHeld (layout : Incidence.MeasuringLayout Site Color (Fin q))
    (sw donor : Site → M → ℝ) (base : M → Fin q → ℝ)
    (receiver : Fin q → Fin 2) (diag : ℝ × Mark → Fin q → ℝ)
    (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
    (H : (z : ℝ × Mark) → Fin 2 → Fin k → Old (foot z.2) →L[ℝ] ℝ)
    (z : ℝ × Mark) : Old (foot z.2) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    diag z j • originalSquare (I := I) (foot z.2)
      (mvfderiv I (fun y => solvedScalarFamily layout sw base z.1 y j) (foot z.2)) +
    (δ * Incidence.siteAmplitude layout.target donor j (foot z.2)) •
      ∑ l, code.mulVec (detector j) l • H z (receiver j) l

def originalOptional (opt : RetainedOldLineName n → M → ℝ)
    (z : ℝ × Mark) (i : RetainedOldLineName n) : Old (foot z.2) →L[ℝ] ℝ :=
  originalSquare (I := I) (foot z.2) (mvfderiv I (opt i) (foot z.2))

theorem nativeSquare_eq_original (z : ℝ × Mark) (ξ : TangentSpace I (foot z.2) →L[ℝ] ℝ) :
    letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
    intrinsicSquareReading (V := New z) (reading (I := I) b foot hfoot z) ξ =
      (originalSquare (I := I) (foot z.2) ξ).comp
        (fiberEquiv (I := I) b foot hfoot z).toContinuousLinearMap := by
  letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
  apply ContinuousLinearMap.ext
  intro Q
  rfl

/-- Exact conjugacy of the full marked held stack, with its original
diagonal factors, masks and coded harmonic rows unchanged. -/
theorem nativeHeld_eq_original (layout : Incidence.MeasuringLayout Site Color (Fin q))
    (sw donor : Site → M → ℝ) (base : M → Fin q → ℝ)
    (receiver : Fin q → Fin 2) (diag : ℝ × Mark → Fin q → ℝ)
    (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
    (H : (z : ℝ × Mark) → Fin 2 → Fin k → Old (foot z.2) →L[ℝ] ℝ) (z : ℝ × Mark) :
    letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
    coupledPhysicalHeld (I := I) (n := n) (V := New) foot (reading (I := I) b foot hfoot) layout sw donor base
      receiver diag δ code detector (pullbackHarmonics b foot hfoot H) z =
    (originalHeld foot layout sw donor base receiver diag δ code detector H z).comp
      (fiberEquiv (I := I) b foot hfoot z).toContinuousLinearMap := by
  letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
  ext Q j
  simp only [coupledPhysicalHeld,originalHeld,pullbackHarmonics,
    ContinuousLinearMap.pi_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,smul_eq_mul] <;> rfl

theorem nativeOptional_eq_original (opt : RetainedOldLineName n → M → ℝ) (z : ℝ × Mark)
    (i : RetainedOldLineName n) :
    letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
    physicalOptionalReading (I := I) (n := n) (V := New) foot (reading (I := I) b foot hfoot) opt z i =
      (originalOptional foot opt z i).comp (fiberEquiv (I := I) b foot hfoot z).toContinuousLinearMap := by
  letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
  exact nativeSquare_eq_original g b foot hfoot z _

/-- The actual original held kernel is isomorphic to the elected C05
kernel. In particular all previously paid finite-dimensional bounds
refer to this same original stress space. -/
def originalHeldKernelEquiv (layout : Incidence.MeasuringLayout Site Color (Fin q))
    (sw donor : Site → M → ℝ) (base : M → Fin q → ℝ)
    (receiver : Fin q → Fin 2) (diag : ℝ × Mark → Fin q → ℝ)
    (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
    (H : (z : ℝ × Mark) → Fin 2 → Fin k → Old (foot z.2) →L[ℝ] ℝ) (z : ℝ × Mark) :
    letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
    (coupledPhysicalHeld (I := I) (n := n) (V := New) foot (reading (I := I) b foot hfoot) layout sw donor base
      receiver diag δ code detector (pullbackHarmonics b foot hfoot H) z).toLinearMap.ker ≃ₗ[ℝ]
      (originalHeld foot layout sw donor base receiver diag δ code detector H z).toLinearMap.ker := by
  letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
  rw [nativeHeld_eq_original g b foot hfoot]
  exact kernelEquiv (fiberEquiv (I := I) b foot hfoot z).toLinearEquiv _

theorem originalHeld_kernel_finrank (layout : Incidence.MeasuringLayout Site Color (Fin q))
    (sw donor : Site → M → ℝ) (base : M → Fin q → ℝ)
    (receiver : Fin q → Fin 2) (diag : ℝ × Mark → Fin q → ℝ)
    (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
    (H : (z : ℝ × Mark) → Fin 2 → Fin k → Old (foot z.2) →L[ℝ] ℝ) (z : ℝ × Mark) :
    letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
    Module.finrank ℝ (coupledPhysicalHeld (I := I) (n := n) (V := New) foot (reading (I := I) b foot hfoot) layout sw donor base
      receiver diag δ code detector (pullbackHarmonics b foot hfoot H) z).toLinearMap.ker =
    Module.finrank ℝ (originalHeld foot layout sw donor base receiver diag δ code detector H z).toLinearMap.ker := by
  letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
  exact (originalHeldKernelEquiv g b foot hfoot layout sw donor base receiver diag δ code detector H z).finrank_eq

/-- The exact quantitative lower bound is transferred to original
stresses. The left-hand side is the prescribed metric, with no chart
condition number and no newly chosen normalization. -/
theorem original_stress_floor {J : Type*}
    (z : ℝ × Mark) (B : Old (foot z.2) →L[ℝ] (Fin q → ℝ))
    (rows : J → Old (foot z.2) →L[ℝ] ℝ) (mask : J → ℝ) (s : Finset J) (κ : ℝ)
    (hfloor :
      letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
      ∀ Q : New z, B (fiberEquiv (I := I) b foot hfoot z Q) = 0 →
      κ*‖Q‖^2 ≤ ∑ j ∈ s, (mask j * rows j (fiberEquiv (I := I) b foot hfoot z Q))^2) :
    ∀ Q : Old (foot z.2), B Q = 0 →
      κ*stressMetricForm g (foot z.2) Q Q ≤ ∑ j ∈ s, (mask j * rows j Q)^2 := by
  letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
  intro Q hQ
  have h := hfloor ((fiberEquiv (I := I) b foot hfoot z).symm Q)
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hQ)
  simpa only [inverse_norm_sq_original_metric g b foot hfoot,
    ContinuousLinearEquiv.apply_symm_apply] using h

/-- Positive prescribed-metric floors distinguish every original
stress in the actual held kernel. -/
theorem original_stress_detected {J : Type*}
    (z : ℝ × Mark) (B : Old (foot z.2) →L[ℝ] (Fin q → ℝ))
    (rows : J → Old (foot z.2) →L[ℝ] ℝ) (mask : J → ℝ) (s : Finset J) (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ Q : Old (foot z.2), B Q = 0 →
      κ*stressMetricForm g (foot z.2) Q Q ≤ ∑ j ∈ s, (mask j * rows j Q)^2)
    (Q : Old (foot z.2)) (hQ : B Q = 0) (hne : Q ≠ 0) :
    ∃ j ∈ s, mask j * rows j Q ≠ 0 := by
  by_contra h
  push_neg at h
  have hz : (∑ j ∈ s, (mask j * rows j Q)^2) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [h j hj]; norm_num
  have hp := mul_pos hκ (stressMetricForm_pos g (foot z.2) Q hne)
  have hle := hfloor Q hQ
  rw [hz] at hle
  exact (not_lt_of_ge hle) hp

/-- A C05 physical window supplies one prescribed-metric floor on the
original stress fibers throughout the very same closed coupling interval. -/
theorem physicalWindow_original_floors
    (layout : Incidence.MeasuringLayout Site Color (Fin q))
    (sw donor : Site → M → ℝ) (base : M → Fin q → ℝ)
    (receiver : Fin q → Fin 2) (diag : ℝ × Mark → Fin q → ℝ)
    (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
    (H : (z : ℝ × Mark) → Fin 2 → Fin k → Old (foot z.2) →L[ℝ] ℝ)
    (opt : RetainedOldLineName n → M → ℝ) (mask : ℝ × Mark → RetainedOldLineName n → ℝ)
    (hw :
      letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
      PhysicalWindow (I := I) (V := New) layout sw base
      (coupledPhysicalHeld (I := I) (n := n) (V := New) foot (reading (I := I) b foot hfoot) layout sw donor base
        receiver diag δ code detector (pullbackHarmonics b foot hfoot H))
      (physicalOptionalReading (I := I) (n := n) (V := New) foot (reading (I := I) b foot hfoot) opt) mask) :
    ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ ∀ ε : ℝ, |ε| ≤ a → ∀ mark : Mark,
      ∀ s : Finset (RetainedOldLineName n), s.card = (31*n+9)/10 →
      ∀ Q : Old (foot mark), originalHeld foot layout sw donor base receiver diag δ code detector H (ε,mark) Q = 0 →
        κ*stressMetricForm g (foot mark) Q Q ≤
          ∑ j ∈ s, (mask (ε,mark) j * originalOptional foot opt (ε,mark) j Q)^2 := by
  letI : RiemannianBundle New := nativeRiemannian g b foot hfoot
  obtain ⟨t,K,a,κ,ha,hκ,hK,hsrc,hcover,hjet,hmain⟩ := hw
  refine ⟨a,κ,ha,hκ,?_⟩
  intro ε hε mark s hs
  apply original_stress_floor g b foot hfoot (ε,mark)
  intro Q hQ
  have hz := ((hmain ε hε).2.2 mark).1 s hs Q
  have hb := nativeHeld_eq_original g b foot hfoot layout sw donor base receiver diag δ code detector H (ε,mark)
  have hv : coupledPhysicalHeld (I := I) (n := n) (V := New) foot (reading (I := I) b foot hfoot) layout sw donor base
      receiver diag δ code detector (pullbackHarmonics b foot hfoot H) (ε,mark) Q = 0 := by
    rw [hb]
    exact hQ
  have hbound := hz hv
  have read (i : RetainedOldLineName n) :
      physicalOptionalReading (I := I) (n := n) (V := New) foot (reading (I := I) b foot hfoot)
        opt (ε,mark) i Q =
      originalOptional foot opt (ε,mark) i (fiberEquiv (I := I) b foot hfoot (ε,mark) Q) := rfl
  calc
    _ ≤ ∑ i ∈ s, (mask (ε,mark) i * physicalOptionalReading (I := I) (n := n) (V := New)
        foot (reading (I := I) b foot hfoot) opt (ε,mark) i Q)^2 := hbound
    _ = _ := Finset.sum_congr rfl fun i _ =>
      congrArg (fun a : ℝ => (mask (ε,mark) i * a)^2) (read i)

end ActualRows

#print axioms nativeHeld_eq_original
#print axioms originalHeld_kernel_finrank
#print axioms physicalWindow_original_floors

end CriticalEmbedding.Coefficients.NativeStress
