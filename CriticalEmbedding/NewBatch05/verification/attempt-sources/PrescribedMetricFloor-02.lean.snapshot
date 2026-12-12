import CriticalEmbedding.Stress.BundleKernelConorm

/-! # The moving-kernel adjoint in two prescribed fiber metrics -/

noncomputable section

open Bundle Filter
open scoped Topology

namespace CriticalEmbedding.NewBatch05

variable {P K S T R : Type*}
  [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  {V W E : P × K → Type*}
  [∀ z, TopologicalSpace (V z)] [∀ z, AddCommGroup (V z)]
  [∀ z, Module ℝ (V z)] [∀ z, IsTopologicalAddGroup (V z)]
  [∀ z, ContinuousSMul ℝ (V z)]
  [∀ z, NormedAddCommGroup (W z)] [∀ z, NormedSpace ℝ (W z)]
  [∀ z, TopologicalSpace (E z)] [∀ z, AddCommGroup (E z)]
  [∀ z, Module ℝ (E z)] [∀ z, IsTopologicalAddGroup (E z)]
  [∀ z, ContinuousSMul ℝ (E z)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace T W)] [FiberBundle T W] [VectorBundle ℝ T W]
  [TopologicalSpace (TotalSpace R E)] [FiberBundle R E] [VectorBundle ℝ R E]

/-- The two prescribed metrics determine one actual kernel adjoint everywhere. At each
center where both rows meet the slice hypotheses, this adjoint has a single positive
lower bound in those same metrics throughout a neighborhood and across all marks. -/
theorem exists_prescribed_metric_kernel_adjoint_floor
    (gV : ContinuousRiemannianMetric S V) (gE : ContinuousRiemannianMetric R E)
    (H : (z : P × K) → V z →L[ℝ] W z)
    (A : (z : P × K) → V z →L[ℝ] E z) :
    ∃ D : (z : P × K) → E z →L[ℝ] (H z).ker,
      (∀ (z : P × K) (y : E z) (w : (H z).ker),
        gV.inner z (D z y : V z) (w : V z) = gE.inner z y (A z (w : V z))) ∧
      ∀ p₀ : P,
        (∀ k : K, ContinuousAt
          (fun z : P × K => TotalSpace.mk' (S →L[ℝ] T)
            (E := fun t => V t →L[ℝ] W t) z (H z)) (p₀, k)) →
        (∀ k : K, ContinuousAt
          (fun z : P × K => TotalSpace.mk' (S →L[ℝ] R)
            (E := fun t => V t →L[ℝ] E t) z (A z)) (p₀, k)) →
        (∀ k : K, Function.Surjective (H (p₀, k)) ∧
          Function.Surjective ((A (p₀, k)).toLinearMap.domRestrict (H (p₀, k)).ker)) →
        ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ p in 𝓝 p₀, ∀ (k : K) (y : E (p, k)),
          κ * Real.sqrt (gE.inner (p, k) y y) ≤
            Real.sqrt (gV.inner (p, k) (D (p, k) y : V (p, k))
              (D (p, k) y : V (p, k))) := by
  let : RiemannianBundle V := ⟨gV.toRiemannianMetric⟩
  let : ∀ z, NormedAddCommGroup (V z) := fun z =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := V) z
  let : ∀ z, InnerProductSpace ℝ (V z) := fun z =>
    Bundle.instInnerProductSpaceReal (E := V) z
  let : IsContinuousRiemannianBundle S V :=
    ⟨⟨gV.inner, gV.continuous, fun _ _ _ => rfl⟩⟩
  let : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
  let : ∀ z, NormedAddCommGroup (E z) := fun z =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := E) z
  let : ∀ z, InnerProductSpace ℝ (E z) := fun z =>
    Bundle.instInnerProductSpaceReal (E := E) z
  let : IsContinuousRiemannianBundle R E :=
    ⟨⟨gE.inner, gE.continuous, fun _ _ _ => rfl⟩⟩
  let : ∀ z, FiniteDimensional ℝ (V z) := fun z => VectorBundle.finiteDimensional ℝ S V z
  let : ∀ z, FiniteDimensional ℝ (E z) := fun z => VectorBundle.finiteDimensional ℝ R E z
  let D (z : P × K) : E z →L[ℝ] (H z).ker := ((A z).comp (H z).ker.subtypeL).adjoint
  refine ⟨D, ?_, ?_⟩
  · intro z y w
    exact ContinuousLinearMap.adjoint_inner_left ((A z).comp (H z).ker.subtypeL) w y
  · intro p₀ hH hA h₀
    obtain ⟨κ, hκ, hfloor⟩ := CriticalEmbedding.Stress.exists_uniform_bundle_kernel_adjoint_floor
      (P := P) (K := K) (S := S) (T := T) (R := R) (V := V) (H := W) (E := E)
      H A p₀ hH hA h₀
    refine ⟨κ, hκ, hfloor.mono ?_⟩
    intro p hp k y
    let u := D (p, k) y
    have hy : inner ℝ y y = gE.inner (p, k) y y := rfl
    have hu : inner ℝ u u = gV.inner (p, k) (u : V (p, k)) (u : V (p, k)) := rfl
    have h : κ * ‖y‖ ≤ ‖u‖ := hp k y
    rw [norm_eq_sqrt_real_inner y, norm_eq_sqrt_real_inner u, hy, hu] at h
    exact h

#print axioms exists_prescribed_metric_kernel_adjoint_floor

end CriticalEmbedding.NewBatch05
