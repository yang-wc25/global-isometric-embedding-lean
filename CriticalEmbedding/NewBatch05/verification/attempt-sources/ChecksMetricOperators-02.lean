import CriticalEmbedding.NewBatch05.PrescribedMetricFloor
import CriticalEmbedding.NewBatch05.MetricKernelExtension

/-! Independent coordinate computations for a prescribed-metric adjoint
and a kernel extension on the actual Euclidean plane. -/

noncomputable section

open Bundle Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch05.ChecksMetricOperators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private abbrev Z₁ := PUnit.{1} × PUnit.{1}
private abbrev Line := Bundle.Trivial Z₁ ℝ
private abbrev ZeroModel := EuclideanSpace ℝ (Fin 0)
private abbrev ZeroBundle := Bundle.Trivial Z₁ ZeroModel

private def lineHeld (z : Z₁) : Line z →L[ℝ] ZeroBundle z := 0

private def lineRow (z : Z₁) : Line z →L[ℝ] Line z := ContinuousLinearMap.id ℝ ℝ

private def lineMetric (c : ℝ) (hc : 1 ≤ c) : ContinuousRiemannianMetric ℝ Line where
  inner _ := c • ContinuousLinearMap.mul ℝ ℝ
  symm _ x y := by
    change c * (x * y) = c * (y * x)
    rw [mul_comm x y]
  pos _ x hx := by
    change 0 < c * (x * x)
    exact mul_pos (lt_of_lt_of_le zero_lt_one hc) (mul_self_pos.mpr hx)
  isVonNBounded _ := by
    apply (NormedSpace.isVonNBounded_iff' ℝ).mpr
    refine ⟨1, ?_⟩
    intro x hx
    change c * (x * x) < 1 at hx
    change |x| ≤ 1
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg x),
      sq_nonneg (x + 1), sq_nonneg (x - 1)]
  continuous := continuous_of_discreteTopology

private abbrev lineMetric4 := lineMetric 4 (by norm_num)
private abbrev lineMetric9 := lineMetric 9 (by norm_num)

/-- Two metrics on a single scalar bundle give the adjoint ratio and an
upper bound on the uniform-floor witness supplied by the theorem. -/
theorem same_fiber_two_metric_adjoint_floor :
    ∃ D : (z : Z₁) → Line z →L[ℝ] (lineHeld z).ker,
      (∀ (z : Z₁) (y : Line z), (D z y : ℝ) = (9 / 4 : ℝ) * y) ∧
      ∃ κ : ℝ, 0 < κ ∧ κ ≤ 3 / 2 ∧
        ∀ (z : Z₁) (y : Line z),
          κ * Real.sqrt (lineMetric9.inner z y y) ≤
            Real.sqrt (lineMetric4.inner z (D z y : ℝ) (D z y : ℝ)) := by
  obtain ⟨D, hpair, hcenter⟩ := exists_prescribed_metric_kernel_adjoint_floor
    (P := PUnit) (K := PUnit) (S := ℝ) (T := ZeroModel) (R := ℝ)
    (V := Line) (W := ZeroBundle) (E := Line) lineMetric4 lineMetric9 lineHeld lineRow
  have hD (z : Z₁) (y : Line z) : (D z y : ℝ) = (9 / 4 : ℝ) * y := by
    have h := hpair z y ⟨1, rfl⟩
    change 4 * ((D z y : ℝ) * 1) = 9 * (y * 1) at h
    linarith
  obtain ⟨κ, hk, hfloor⟩ := hcenter PUnit.unit
    (fun _ => continuous_of_discreteTopology.continuousAt)
    (fun _ => continuous_of_discreteTopology.continuousAt) (by
      intro k
      constructor
      · intro t
        exact ⟨0, Subsingleton.elim _ _⟩
      · intro t
        exact ⟨⟨t, rfl⟩, rfl⟩)
  have hbound (z : Z₁) (y : Line z) :
      κ * Real.sqrt (lineMetric9.inner z y y) ≤
        Real.sqrt (lineMetric4.inner z (D z y : ℝ) (D z y : ℝ)) := by
    obtain ⟨⟨⟩, k⟩ := z
    exact hfloor.self_of_nhds k y
  let z : Z₁ := (PUnit.unit, PUnit.unit)
  have h := hbound z 1
  change κ * Real.sqrt (9 * ((1 : ℝ) * 1)) ≤ Real.sqrt (4 * ((D z 1 : ℝ) * (D z 1 : ℝ))) at h
  have hs : Real.sqrt (9 * ((1 : ℝ) * 1)) = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have ht : Real.sqrt (4 * (((9 / 4 : ℝ) * 1) * (9 / 4 * 1))) = 9 / 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [hD, hs, ht] at h
  exact ⟨D, hD, κ, hk, by linarith, hbound⟩

private abbrev B₂ := EuclideanSpace ℝ (Fin 0)
private abbrev F₂ := EuclideanSpace ℝ (Fin 2)
private abbrev Plane := Bundle.Trivial B₂ F₂
private abbrev Scalar := Bundle.Trivial B₂ ℝ
private abbrev coord (i : Fin 2) : F₂ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
private abbrev ell : F₂ →L[ℝ] ℝ := coord 0 + coord 1
private abbrev planeHeld (b : B₂) : Plane b →L[ℝ] Scalar b := coord 1
private abbrev planeTest (b : B₂) : (planeHeld b).ker →L[ℝ] Scalar b :=
  (coord 0).comp (planeHeld b).ker.subtypeL

private theorem singletonSourceSmooth {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X] (J : ModelWithCorners ℝ E H)
    (f : B₂ → X) : ContMDiff 𝓘(ℝ, B₂) J ∞ f :=
  (contMDiff_const (c := f 0)).congr fun b => congrArg f (Subsingleton.elim b 0)

private def euclideanInner : F₂ →L[ℝ] F₂ →L[ℝ] ℝ := innerSL ℝ

private def planeMetric : ContMDiffRiemannianMetric 𝓘(ℝ, B₂) ∞ F₂ Plane where
  inner _ := euclideanInner +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp ell ell
  symm _ v w := by
    change inner ℝ v w + ell v * ell w = inner ℝ w v + ell w * ell v
    rw [real_inner_comm v w, mul_comm]
  pos _ v hv := by
    change 0 < inner ℝ v v + ell v * ell v
    exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr hv) (mul_self_nonneg _)
  isVonNBounded _ := by
    apply (NormedSpace.isVonNBounded_iff' ℝ).mpr
    refine ⟨1, ?_⟩
    intro v hv
    change inner ℝ v v + ell v * ell v < 1 at hv
    rw [real_inner_self_eq_norm_sq] at hv
    nlinarith [sq_nonneg (ell v), sq_nonneg (‖v‖ - 1)]
  contMDiff := singletonSourceSmooth _ _

private theorem planeHeld_onto (b : B₂) : Function.Surjective (planeHeld b) := by
  intro t
  refine ⟨EuclideanSpace.single 1 t, ?_⟩
  change (EuclideanSpace.single (1 : Fin 2) t) 1 = t
  simp

private def planeP (b : B₂) : Plane b →L[ℝ] (planeHeld b).ker :=
  (Phase1.bundleMetricProjection planeMetric ℝ planeHeld b).codRestrict (planeHeld b).ker
    (Phase1.bundleMetricProjection_mem planeMetric ℝ planeHeld b (planeHeld_onto b))

private def planeA (b : B₂) : Plane b →L[ℝ] Scalar b := (planeTest b).comp (planeP b)

/-- An independent nondiagonal form prescribes a nonzero extension on the
second unit axis and preserves the original kernel-coordinate surjection. -/
theorem nondiagonal_metric_kernel_extension :
    ContMDiff 𝓘(ℝ, B₂) (𝓘(ℝ, B₂).prod 𝓘(ℝ, F₂ →L[ℝ] ℝ)) ∞
        (fun b => TotalSpace.mk' (F₂ →L[ℝ] ℝ)
          (E := fun a => Plane a →L[ℝ] Scalar a) b (planeA b)) ∧
      (∀ b, (planeA b).comp (planeHeld b).ker.subtypeL = planeTest b) ∧
      (∀ (b : B₂) (v : Plane b), planeA b v = v 0 + v 1 / 2) ∧
      (∀ b, planeA b (EuclideanSpace.single 1 (1 : ℝ)) = 1 / 2) ∧
      ∀ b, Function.Surjective ((planeA b).toLinearMap.domRestrict (planeHeld b).ker) := by
  let hH := singletonSourceSmooth (𝓘(ℝ, B₂).prod 𝓘(ℝ, F₂ →L[ℝ] ℝ))
    (fun b => TotalSpace.mk' (F₂ →L[ℝ] ℝ) (E := fun a => Plane a →L[ℝ] Scalar a) b (planeHeld b))
  let Q := EuclideanSpace ℝ (Fin (Module.finrank ℝ F₂ - Module.finrank ℝ ℝ))
  let a := Phase1.euclideanModelPrebundle
    (Phase1.bundleKernelPrebundle F₂ ℝ 𝓘(ℝ, B₂) Plane Scalar planeHeld hH planeHeld_onto)
  let _ : TopologicalSpace (TotalSpace Q (fun b => (planeHeld b).ker)) := a.totalSpaceTopology
  let _ : FiberBundle Q (fun b => (planeHeld b).ker) := a.toFiberBundle
  let _ : VectorBundle ℝ Q (fun b => (planeHeld b).ker) := a.toVectorBundle
  have hT := singletonSourceSmooth (𝓘(ℝ, B₂).prod 𝓘(ℝ, Q →L[ℝ] ℝ))
    (fun b => TotalSpace.mk' (Q →L[ℝ] ℝ) (E := fun t => (planeHeld t).ker →L[ℝ] Scalar t)
      b (planeTest b))
  obtain ⟨hA, hres, horth, honto⟩ := smooth_metric_kernel_extension
    (I := 𝓘(ℝ, B₂)) (F := F₂) (W := ℝ) (G := ℝ) (V := Plane) (D := Scalar) (E := Scalar)
    planeMetric planeHeld hH planeHeld_onto planeTest hT
  have hformula (b : B₂) (v : Plane b) : planeA b v = v 0 + v 1 / 2 := by
    let w : (planeHeld b).ker := ⟨EuclideanSpace.single 0 (1 : ℝ), by
      change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0
      norm_num [PiLp.single_apply]⟩
    let p : F₂ := (planeP b v : F₂)
    have hp : p 1 = 0 := (planeP b v).property
    have h := horth b v w
    change inner ℝ (v - p) (EuclideanSpace.single 0 1) +
      ((v 0 - p 0) + (v 1 - p 1)) *
        ((EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 + (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1) = 0 at h
    rw [EuclideanSpace.inner_single_right] at h
    simp [PiLp.single_apply, hp] at h
    change p 0 = v 0 + v 1 / 2
    linarith
  refine ⟨hA, hres, hformula, ?_, honto ?_⟩
  · intro b
    rw [hformula]
    norm_num [PiLp.single_apply]
  · intro b t
    refine ⟨⟨EuclideanSpace.single 0 t, ?_⟩, ?_⟩
    · change (EuclideanSpace.single (0 : Fin 2) t) 1 = 0
      norm_num [PiLp.single_apply]
    · change (EuclideanSpace.single (0 : Fin 2) t) 0 = t
      simp

#print axioms exists_prescribed_metric_kernel_adjoint_floor
#print axioms smooth_metric_kernel_extension
#print axioms same_fiber_two_metric_adjoint_floor
#print axioms nondiagonal_metric_kernel_extension

end CriticalEmbedding.NewBatch05.ChecksMetricOperators
