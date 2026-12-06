import CriticalEmbedding.Foundations.Target
import GlobalEmbedding.Paper.SymmetricBilinearDescendUnique
import GlobalEmbedding.Paper.SymmetricSquareLinearMap

/-!
# Phase 1 tensor interface probes

These probes use the existing symmetric-square quotient and the actual smooth
metric supplied by the caller. They do not introduce a tensor bundle atlas or
assert that the global construction exists. Source: fixed TeX lines 25, 29–35.
-/

noncomputable section

open Manifold Bundle
open scoped ContDiff
open GlobalEmbedding.Paper

namespace CriticalEmbedding.Phase1

section Algebra

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- The existing quotient transport evaluates on the existing symmetric product. -/
theorem symmetricSquareLinearMap_product (f : V →ₗ[ℝ] W) (v w : V) :
    symmetricSquareLinearMap f (symmetricSquareProduct V v w) =
      symmetricSquareProduct W (f v) (f w) := by
  exact symmetricBilinearDescend_product _ _ v w

/-- Contraction with a symmetric covariant tensor commutes with the actual
contravariant symmetric-square transport. No auxiliary inner product is used. -/
theorem symmetric_contraction_natural (f : V →ₗ[ℝ] W)
    (b : LinearMap.BilinForm ℝ W) (hb : b.IsSymm) :
    (symmetricBilinearDescend b hb.eq).comp (symmetricSquareLinearMap f) =
      symmetricBilinearDescend (b.comp f f) (fun v w => hb.eq (f v) (f w)) := by
  apply symmetricBilinearDescend_unique
  intro v w
  change symmetricBilinearDescend b hb.eq
    (symmetricSquareLinearMap f (symmetricSquareProduct V v w)) = b (f v) (f w)
  rw [symmetricSquareLinearMap_product, symmetricBilinearDescend_product]

end Algebra

section Metric

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- A covariant two-tensor field in the existing iterated Hom bundle. -/
abbrev CovariantTwoTensorField (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (E n) M] :=
  (x : M) → TangentSpace 𝓘(ℝ, E n) x →L[ℝ]
    TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ

/-- Smoothness and symmetry in the actual Hom bundle. This is a candidate
interface for tensor fields; it does not postulate a new bundle instance. -/
def IsSmoothSymmetricTensor (b : CovariantTwoTensorField n M) : Prop :=
  (∀ x, ((b x).toLinearMap₁₂).IsSymm) ∧
    ContMDiff 𝓘(ℝ, E n)
      (𝓘(ℝ, E n).prod 𝓘(ℝ, E n →L[ℝ] E n →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E n →L[ℝ] E n →L[ℝ] ℝ) x (b x))

/-- The independently supplied metric is a smooth symmetric tensor field. -/
theorem givenMetric_isSmoothSymmetricTensor
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _)) :
    IsSmoothSymmetricTensor g.inner :=
  ⟨fun x => ⟨g.symm x⟩, g.contMDiff⟩

/-- The supplied metric is symmetric on each actual tangent fiber. -/
theorem metric_fiber_isSymm
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _)) (x : M) :
    ((g.inner x).toLinearMap₁₂).IsSymm :=
  ⟨g.symm x⟩

/-- Pairing two smooth tangent sections with the supplied metric is smooth.
The Riemannian bundle instance is constructed from that metric, rather than
assuming that the tangent bundle has a smooth global orthonormal frame. -/
theorem metric_pairing_contMDiff
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _))
    (v w : (x : M) → TangentSpace 𝓘(ℝ, E n) x)
    (hv : ContMDiff 𝓘(ℝ, E n) (𝓘(ℝ, E n).prod 𝓘(ℝ, E n)) ∞
      (fun x => TotalSpace.mk' (E n) x (v x)))
    (hw : ContMDiff 𝓘(ℝ, E n) (𝓘(ℝ, E n).prod 𝓘(ℝ, E n)) ∞
      (fun x => TotalSpace.mk' (E n) x (w x))) :
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ (fun x => g.inner x (v x) (w x)) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ (fun x => inner ℝ (v x) (w x))
  exact hv.inner_bundle hw

end Metric

end CriticalEmbedding.Phase1
