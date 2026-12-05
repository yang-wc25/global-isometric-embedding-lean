import CriticalEmbedding.NewBatch02.TangentHomSection
import CriticalEmbedding.NewBatch02.FullImmersionRelation
import GlobalEmbedding.Paper.FramedPartialImmersionFormal

/-!
# An actual immersion from a smooth tangent monomorphism

This is an API adapter for the pinned provider's genuine open-ample maps
h-principle. It packages the original tangent family into an actual zero-valued
jet. The resulting immersion has injective differential, without a claim that
its derivative equals the initial, possibly nonholonomic family.
-/

noncomputable section
open Manifold Bundle
open scoped ContDiff

namespace CriticalEmbedding.NewBatch02

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The same given smooth fiberwise injection, as a genuine formal solution
over the constant zero map into the target. -/
def formalImmersionOfTangentEvaluation (A : ∀ x : M, TangentSpace I x →L[ℝ] F)
    (hA : ContMDiff I.tangent 𝓘(ℝ, F) ∞ (fun z : TangentBundle I M ↦ A z.proj z.2))
    (hinj : ∀ x, Function.Injective (A x)) :
    FormalSol (fullInjectiveJetRelation I M F) where
  toOneJetSec := GlobalEmbedding.Paper.smoothHom_zeroJet (sectionOfTangentEvaluation A hA)
  is_sol' x := by
    change Function.Injective
      ((NormedSpace.fromTangentSpace (0 : F)).symm.toContinuousLinearMap.comp (A x))
    exact (NormedSpace.fromTangentSpace (0 : F)).symm.injective.comp (hinj x)

@[simp] theorem formalImmersionOfTangentEvaluation_base
    (A : ∀ x : M, TangentSpace I x →L[ℝ] F)
    (hA : ContMDiff I.tangent 𝓘(ℝ, F) ∞ (fun z : TangentBundle I M ↦ A z.proj z.2))
    (hinj : ∀ x, Function.Injective (A x)) (x : M) :
    (formalImmersionOfTangentEvaluation A hA hinj).bs x = 0 := rfl

/-- In the target's standard tangent identification, the formal derivative is
exactly the supplied fiber map, before the h-principle changes the formal data. -/
@[simp] theorem formalImmersionOfTangentEvaluation_derivative
    (A : ∀ x : M, TangentSpace I x →L[ℝ] F)
    (hA : ContMDiff I.tangent 𝓘(ℝ, F) ∞ (fun z : TangentBundle I M ↦ A z.proj z.2))
    (hinj : ∀ x, Function.Injective (A x)) (x : M) (v : TangentSpace I x) :
    NormedSpace.fromTangentSpace (0 : F)
      ((formalImmersionOfTangentEvaluation A hA hinj).ϕ x v) = A x v := by
  change (NormedSpace.fromTangentSpace (0 : F))
    ((NormedSpace.fromTangentSpace (0 : F)).symm (A x v)) = A x v
  exact (NormedSpace.fromTangentSpace (0 : F)).apply_symm_apply _

/-- Positive codimension and an actual smooth tangent monomorphism supply
some genuine smooth immersion, using the already proved maps h-principle. -/
theorem exists_immersion_of_tangent_monomorphism
    [FiniteDimensional ℝ F] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (hdim : Module.finrank ℝ E < Module.finrank ℝ F)
    (A : ∀ x : M, TangentSpace I x →L[ℝ] F)
    (hA : ContMDiff I.tangent 𝓘(ℝ, F) ∞ (fun z : TangentBundle I M ↦ A z.proj z.2))
    (hinj : ∀ x, Function.Injective (A x)) :
    ∃ u : M → F, ContMDiff I 𝓘(ℝ, F) ∞ u ∧
      ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) u x) := by
  obtain ⟨u, hu, hsol⟩ := GlobalEmbedding.Paper.openAmpleMap_exists_smooth_solution
    (fullInjectiveJetRelation I M F) (fullInjectiveJetRelation_open I M F)
    (fullInjectiveJetRelation_ample I M F hdim)
    (formalImmersionOfTangentEvaluation A hA hinj)
  exact ⟨u, hu, hsol⟩

#print axioms formalImmersionOfTangentEvaluation
#print axioms formalImmersionOfTangentEvaluation_base
#print axioms formalImmersionOfTangentEvaluation_derivative
#print axioms exists_immersion_of_tangent_monomorphism

end CriticalEmbedding.NewBatch02
