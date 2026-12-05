import CriticalEmbedding.Foundations.Phase1.BundleHomOperations
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! Bundle tangential linear maps whose evaluation is smooth on the tangent bundle. -/

noncomputable section
open Bundle Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch02

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness of evaluation on the genuine tangent bundle makes the given
fiber maps a smooth section of the Hom bundle into the trivial target. -/
def sectionOfTangentEvaluation (A : ∀ x : M, TangentSpace I x →L[ℝ] F)
    (hA : ContMDiff I.tangent 𝓘(ℝ, F) ∞ (fun z : TangentBundle I M ↦ A z.proj z.2)) :
    ContMDiffSection I (E →L[ℝ] F) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] F) := by
  refine ⟨A, ?_⟩
  intro i
  apply Phase1.contMDiffAt_bundleHom_of_frame_evaluations
    (S := E) (T := F) (F := TangentSpace I) (D := fun _ : M ↦ F)
  intro v
  let e := trivializationAt E (TangentSpace I : M → Type _) i
  have hv := Phase1.contMDiffAt_inverse_frame_vector (IB := I) (k := ∞) e
    (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) i) v
  apply (Bundle.contMDiffAt_section (IB := I) (F := F) (E := fun _ : M ↦ F) i).mpr
  exact (hA _).comp i hv

@[simp] theorem sectionOfTangentEvaluation_apply (A : ∀ x : M, TangentSpace I x →L[ℝ] F)
    (hA : ContMDiff I.tangent 𝓘(ℝ, F) ∞ (fun z : TangentBundle I M ↦ A z.proj z.2))
    (x : M) : sectionOfTangentEvaluation A hA x = A x := rfl

#print axioms sectionOfTangentEvaluation
#print axioms sectionOfTangentEvaluation_apply

end CriticalEmbedding.NewBatch02
