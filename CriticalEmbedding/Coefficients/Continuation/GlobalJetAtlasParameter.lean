import CriticalEmbedding.Incidence.FiniteJetFamily
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Parameter derivatives of the existing global chart-polynomial perturbation
family. Its atlas, parameter space and all spatial fields are fixed before the
tested point is known; no auxiliary Whitney embedding is needed. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Manifold CriticalEmbedding.Incidence
open scoped ContDiff Topology

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [Fintype N] [T2Space M] [IsManifold I ∞ M]

-- These are the usual finite-product structures on the chart and scalar
-- indices. Naming them keeps typeclass search out of the nested operator spaces.
namespace AtlasParameterInstances

noncomputable section

scoped instance group (A : FiniteJetAtlas I M) :
    NormedAddCommGroup (FiniteJetParameters A N) :=
  Pi.normedAddCommGroup

scoped instance space (A : FiniteJetAtlas I M) :
    NormedSpace ℝ (FiniteJetParameters A N) :=
  Pi.normedSpace

scoped instance addZero (A : FiniteJetAtlas I M) :
    AddZeroClass (FiniteJetParameters A N) :=
  Pi.addZeroClass

scoped instance addMonoid (A : FiniteJetAtlas I M) :
    AddMonoid (FiniteJetParameters A N) :=
  Pi.addMonoid

scoped instance module (A : FiniteJetAtlas I M) :
    Module ℝ (FiniteJetParameters A N) :=
  Pi.module A.centers (fun _ => N → ScalarJetCoefficients E) ℝ

scoped instance action (A : FiniteJetAtlas I M) :
    MulAction ℝ (FiniteJetParameters A N) :=
  Pi.mulAction ℝ

end

end AtlasParameterInstances

open scoped AtlasParameterInstances

noncomputable def globalAtlasJetAt (A : FiniteJetAtlas I M) (x : M)
    (p : FiniteJetParameters A N) (i : N) : ℝ × (TangentSpace I x →L[ℝ] ℝ) :=
  (finiteJetField A p i x, mvfderiv I (finiteJetField A p i) x)

/-- The actual named value and spatial first map of the global atlas family is
one continuous linear operation in the finite parameter array, at each mark. -/
theorem exists_linear_globalAtlasJetAt (A : FiniteJetAtlas I M) (x : M) :
    ∃ Q : FiniteJetParameters A N →L[ℝ] (N → ℝ × (TangentSpace I x →L[ℝ] ℝ)),
      globalAtlasJetAt (N := N) A x = (fun p => Q p) := by
  classical
  letI : Module.Finite ℝ (FiniteJetParameters A N) := finiteJetParameters_finite A
  have hzero (i : N) : finiteJetField A (0 : FiniteJetParameters A N) i = 0 := by
    have h := finiteJetField_parameter_line A (0 : FiniteJetParameters A N) 0 (1 : ℝ) i
    funext z
    have hh : finiteJetField A (0 : FiniteJetParameters A N) i z =
        finiteJetField A 0 i z + finiteJetField A 0 i z := by
      simpa only [one_smul, zero_add, Pi.add_apply] using congrFun h z
    exact (add_eq_left.mp hh.symm)
  have hadd (p q : FiniteJetParameters A N) (i : N) :
      finiteJetField A (p + q) i = finiteJetField A p i + finiteJetField A q i := by
    simpa only [one_smul] using finiteJetField_parameter_line A p q (1 : ℝ) i
  have hsmul (r : ℝ) (p : FiniteJetParameters A N) (i : N) :
      finiteJetField A (r • p) i = r • finiteJetField A p i := by
    simpa only [zero_add, hzero] using finiteJetField_parameter_line A 0 p r i
  have hdiff (p : FiniteJetParameters A N) (i : N) :
      MDifferentiableAt I 𝓘(ℝ, ℝ) (finiteJetField A p i) x :=
    (finiteJetField_contMDiff A p i).mdifferentiableAt (by simp)
  let L : FiniteJetParameters A N →ₗ[ℝ] (N → ℝ × (TangentSpace I x →L[ℝ] ℝ)) := {
    toFun := globalAtlasJetAt A x
    map_add' := by
      intro p q
      funext i
      apply Prod.ext
      · exact congrFun (hadd p q i) x
      · change mvfderiv I (finiteJetField A (p + q) i) x =
          mvfderiv I (finiteJetField A p i) x + mvfderiv I (finiteJetField A q i) x
        rw [hadd, mvfderiv_add (hdiff p i) (hdiff q i)]
    map_smul' := by
      intro r p
      funext i
      apply Prod.ext
      · exact congrFun (hsmul r p i) x
      · change mvfderiv I (finiteJetField A (r • p) i) x = r • mvfderiv I (finiteJetField A p i) x
        rw [hsmul]
        change mvfderiv I ((fun _ : M => r) • finiteJetField A p i) x = _
        rw [mvfderiv_smul mdifferentiableAt_const (hdiff p i), mvfderiv_const]
        simp }
  exact ⟨L.toContinuousLinearMap, rfl⟩

/-- Every parameter, including a previously elected nonzero parameter, has
surjective derivative at every material point for this same global family. -/
theorem surjective_fderiv_globalAtlasJetAt [I.Boundaryless] (A : FiniteJetAtlas I M)
    (x : M) (p : FiniteJetParameters A N) :
    Function.Surjective (fderiv ℝ (globalAtlasJetAt (N := N) A x) p) := by
  obtain ⟨Q, heq⟩ := exists_linear_globalAtlasJetAt (N := N) A x
  have hsur : Function.Surjective (globalAtlasJetAt (N := N) A x) :=
    finiteJetField_firstJet_surjective A x
  rw [heq] at hsur ⊢
  simpa only [Q.fderiv] using hsur

/-- On each compact material manifold choose the finite atlas once. Its bump
supports can be subordinate to prescribed neighborhoods, and the derivative
surjection subsequently holds for every spatial point and every parameter. -/
theorem existsGlobalSubmersiveJetAtlas [CompactSpace M] [I.Boundaryless]
    (U : M → Set M) (hU : ∀ c, U c ∈ 𝓝 c) :
    ∃ A : FiniteJetAtlas I M, (∀ c, tsupport (A.bump c : M → ℝ) ⊆ U c) ∧
      ∀ (x : M) (p : FiniteJetParameters A N),
        Function.Surjective (fderiv ℝ (globalAtlasJetAt (N := N) A x) p) := by
  obtain ⟨A, hA⟩ := exists_subordinate_finiteJetAtlas (I := I) U hU
  exact ⟨A, hA, surjective_fderiv_globalAtlasJetAt A⟩

#print axioms exists_linear_globalAtlasJetAt
#print axioms surjective_fderiv_globalAtlasJetAt
#print axioms existsGlobalSubmersiveJetAtlas

end CriticalEmbedding.Coefficients.Continuation
