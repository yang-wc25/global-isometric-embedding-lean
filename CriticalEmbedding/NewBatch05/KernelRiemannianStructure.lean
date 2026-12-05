import CriticalEmbedding.Foundations.Phase1.NestedKernelMetric

/-!
# The inherited inner product on an actual kernel bundle

This file packages the existing smooth fiber inner product, then consumes
the published kernel metric and model change. Every norm and fiber vector
is unchanged. An independently given metric on an unrelated norm requires
a separate, explicit compatible-norm construction.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff

namespace CriticalEmbedding.NewBatch05

set_option autoImplicit false

section CompatibleMetric

variable {G H B F : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {I : ModelWithCorners ℝ G H} [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContMDiffRiemannianBundle I ∞ F E]

/-- Package the already specified smooth inner product, without replacing
the norm or topology on any fiber. -/
def compatibleSmoothMetric : ContMDiffRiemannianMetric I ∞ F E := by
  refine {
    inner := fun x => (innerSL ℝ : E x →L[ℝ] E x →L[ℝ] ℝ)
    symm := fun _ u v => (real_inner_comm u v).symm
    pos := fun _ u hu => real_inner_self_pos.mpr hu
    isVonNBounded := ?_
    contMDiff := ?_ }
  · intro x
    apply (NormedSpace.isVonNBounded_ball ℝ (E x) 1).subset
    intro u hu
    rw [Metric.mem_ball, dist_zero_right]
    change inner ℝ u u < 1 at hu
    rw [real_inner_self_eq_norm_sq] at hu
    nlinarith [sq_nonneg (‖u‖ - 1)]
  · obtain ⟨g, hg, heq⟩ :=
      (inferInstance : IsContMDiffRiemannianBundle I ∞ F E).exists_contMDiff
    have he (x : B) : (innerSL ℝ : E x →L[ℝ] E x →L[ℝ] ℝ) = g x := by
      ext u v
      exact heq x u v
    simpa only [he] using hg

@[simp] theorem compatibleSmoothMetric_inner (x : B) (u v : E x) :
    (compatibleSmoothMetric (I := I) (F := F) (E := E)).inner x u v =
      inner ℝ u v := rfl

end CompatibleMetric

section ActualKernel

variable {G H B : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {I : ModelWithCorners ℝ G H} [TopologicalSpace B] [ChartedSpace H B]
  (S W : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (V T : B → Type*)
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace W T)] [FiberBundle W T] [VectorBundle ℝ W T]
  [ContMDiffVectorBundle ∞ S V I] [ContMDiffVectorBundle ∞ W T I]
  [IsContMDiffRiemannianBundle I ∞ S V]
  (L : (x : B) → V x →L[ℝ] T x)
  (hL : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
    (fun x => TotalSpace.mk' (S →L[ℝ] W) x (L x)))
  (ho : ∀ x, Function.Surjective (L x))

local notation "A" => Phase1.bundleKernelPrebundle S W I V T L hL ho
local notation "AE" => Phase1.euclideanModelPrebundle A
local notation "K" => Phase1.NestedRows.kernelFiber L
local notation "Kₘ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ S - Module.finrank ℝ W))

/-- The actual kernel, expressed in the existing Euclidean model, has the
same inherited inner product smoothly. No extra metric compatibility is
assumed on the kernel and no norm is changed. -/
theorem euclideanKernel_inheritedRiemannian :
    letI := (AE).totalSpaceTopology
    letI := (AE).toFiberBundle
    letI := (AE).toVectorBundle
    IsContMDiffRiemannianBundle I ∞ Kₘ K := by
  let _ := (AE).totalSpaceTopology
  let _ := (AE).toFiberBundle
  let _ := (AE).toVectorBundle
  let g := compatibleSmoothMetric (I := I) (F := S) (E := V)
  let gK := Phase1.euclideanHeldKernelMetric I S W V T L hL ho g
  exact ⟨gK.inner, gK.contMDiff, fun _ _ _ => rfl⟩

end ActualKernel

#print axioms compatibleSmoothMetric
#print axioms compatibleSmoothMetric_inner
#print axioms euclideanKernel_inheritedRiemannian

end CriticalEmbedding.NewBatch05
