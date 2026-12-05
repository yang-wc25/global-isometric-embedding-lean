import CriticalEmbedding.Installation.PulseRotation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth transport between a fixed hyperplane and a moving hyperplane

The rotation from the held unit vector to the moving unit vector restricts to a
linear isometric equivalence between their orthogonal complements. Both maps
on these fibers are restrictions of smooth families of ambient operators.
-/

noncomputable section

open Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch02

open Installation.PulseRotation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Restrict the same ambient rotation to the actual orthogonal complements. -/
def hyperplaneRotation (p k : V) (hp : ‖p‖ = 1) (hk : ‖k‖ = 1) (ha : k ≠ -p) :
    (ℝ ∙ p)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ k)ᗮ := by
  have hq := (denominator_pos p k hp hk ha).ne'
  let Q := lineRotation p k
  have hmap : ((ℝ ∙ p)ᗮ).map Q.toLinearEquiv.toLinearMap = (ℝ ∙ k)ᗮ := by
    apply SetLike.coe_injective
    have h := rotation_image_orthogonal p k hp hk hq
    rw [rotation_eq_lineRotation p k hp hk hq] at h
    exact h
  exact (LinearIsometryEquiv.submoduleMap (ℝ ∙ p)ᗮ Q).trans
    (LinearIsometryEquiv.ofEq _ _ hmap)

/-- The fiber equivalence acts by the paper's explicit skew-square formula. -/
theorem hyperplaneRotation_apply (p k : V) (hp : ‖p‖ = 1) (hk : ‖k‖ = 1)
    (ha : k ≠ -p) (v : (ℝ ∙ p)ᗮ) :
    (hyperplaneRotation p k hp hk ha v : V) = rotation p k v := by
  rw [rotation_eq_lineRotation p k hp hk (denominator_pos p k hp hk ha).ne']
  rfl

/-- In a real Hilbert space the inverse fiber map is the restriction of the
adjoint of the same explicitly constructed ambient rotation. -/
theorem hyperplaneRotation_symm_apply [CompleteSpace V] (p k : V) (hp : ‖p‖ = 1)
    (hk : ‖k‖ = 1) (ha : k ≠ -p) (v : (ℝ ∙ k)ᗮ) :
    ((hyperplaneRotation p k hp hk ha).symm v : V) =
      (rotation p k).adjoint v := by
  rw [rotation_eq_lineRotation p k hp hk (denominator_pos p k hp hk ha).ne']
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  rfl

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {s : ℕ∞ω}

/-- Smoothness in ambient operator norm for the actual rotating family over a manifold. -/
theorem contMDiff_hyperplaneRotation_forward (p : V) {k : M → V}
    (hp : ‖p‖ = 1) (hk : ∀ x, ‖k x‖ = 1) (ha : ∀ x, k x ≠ -p)
    (hs : ContMDiff I 𝓘(ℝ, V) s k) :
    ContMDiff I 𝓘(ℝ, V →L[ℝ] V) s (fun x ↦ rotation p (k x)) := by
  intro x
  have h : ContDiffAt ℝ s (fun y : V ↦ rotation p y) (k x) :=
    rotation_contDiffAt (p := fun _ : V ↦ p) (k := id)
      contDiffAt_const contDiffAt_id (denominator_pos p (k x) hp (hk x) (ha x)).ne'
  exact h.comp_contMDiffAt (hs x)

/-- Smoothness in ambient operator norm of the inverse family over the same base. -/
theorem contMDiff_hyperplaneRotation_inverse [CompleteSpace V] (p : V) {k : M → V}
    (hp : ‖p‖ = 1) (hk : ∀ x, ‖k x‖ = 1) (ha : ∀ x, k x ≠ -p)
    (hs : ContMDiff I 𝓘(ℝ, V) s k) :
    ContMDiff I 𝓘(ℝ, V →L[ℝ] V) s (fun x ↦ (rotation p (k x)).adjoint) := by
  let A : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := V)).toContinuousLinearEquiv.toContinuousLinearMap
  exact A.contMDiff.comp (contMDiff_hyperplaneRotation_forward p hp hk ha hs)

end Manifold

#print axioms hyperplaneRotation
#print axioms hyperplaneRotation_apply
#print axioms hyperplaneRotation_symm_apply
#print axioms contMDiff_hyperplaneRotation_forward
#print axioms contMDiff_hyperplaneRotation_inverse

end CriticalEmbedding.NewBatch02
