import CriticalEmbedding.SignedPencils.P02.ProjectorCharts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic

namespace CriticalEmbedding.SignedPencils.P02

open Module
open scoped TensorProduct

/-- Finite complex coordinates for the scalar extension of a real space. -/
abbrev ComplexCoordinates (E : Type*) [AddCommGroup E] [Module ℝ E] := Fin (finrank ℝ E) → ℂ

noncomputable def complexCoordinatesEquiv (E : Type*) [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] : ℂ ⊗[ℝ] E ≃ₗ[ℂ] ComplexCoordinates E :=
  ((Module.finBasis ℝ E).baseChange ℂ).equivFun

section Algebra

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]

/-- The actual scalar extension of a real map, in fixed finite coordinates
on the domain and range. -/
noncomputable def complexifyMap (f : E →ₗ[ℝ] F) : ComplexCoordinates E →L[ℂ] ComplexCoordinates F :=
  ((complexCoordinatesEquiv F).toLinearMap.comp ((f.baseChange ℂ).comp
    (complexCoordinatesEquiv E).symm.toLinearMap)).toContinuousLinearMap

theorem complexifyMap_apply (f : E →ₗ[ℝ] F) (v : ℂ ⊗[ℝ] E) :
    complexifyMap f (complexCoordinatesEquiv E v) = complexCoordinatesEquiv F ((f.baseChange ℂ) v) := by
  simp [complexifyMap]

theorem complexifyMap_comp (g : F →ₗ[ℝ] G) (f : E →ₗ[ℝ] F) :
    complexifyMap (g.comp f) = (complexifyMap g).comp (complexifyMap f) := by
  ext v
  obtain ⟨w, rfl⟩ := (complexCoordinatesEquiv E).surjective v
  simp [complexifyMap_apply, LinearMap.baseChange_comp]

theorem complexifyMap_id : complexifyMap (LinearMap.id : E →ₗ[ℝ] E) = 1 := by
  ext v
  obtain ⟨w,rfl⟩ := (complexCoordinatesEquiv E).surjective v
  simp [complexifyMap_apply]

theorem complexifyMap_rank (f : E →ₗ[ℝ] F) :
    finrank ℂ (complexifyMap f).toLinearMap.range = finrank ℝ f.range := by
  let j := (complexCoordinatesEquiv F).toLinearMap.comp (f.range.subtype.baseChange ℂ)
  let q := (f.rangeRestrict.baseChange ℂ).comp (complexCoordinatesEquiv E).symm.toLinearMap
  have hq : Function.Surjective q :=
    (LinearMap.baseChange_surjective ℂ f.surjective_rangeRestrict).comp
      (complexCoordinatesEquiv E).symm.surjective
  have hj : Function.Injective j := (complexCoordinatesEquiv F).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) _ f.range.injective_subtype)
  have hfac : (complexifyMap f).toLinearMap = j.comp q := by
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := (complexCoordinatesEquiv E).surjective v
    change complexifyMap f (complexCoordinatesEquiv E w) = _
    rw [complexifyMap_apply]
    simp only [j, q, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    rfl
  rw [hfac, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hq),
    LinearMap.finrank_range_of_inj hj, Module.finrank_baseChange]

end Algebra

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Scalar extension on operator families is continuous, since the linear
operation on the finite-dimensional real operator space is continuous. -/
theorem continuous_complexifyMap : Continuous (fun T : E →L[ℝ] F => complexifyMap T.toLinearMap) := by
  let L : (E →L[ℝ] F) →ₗ[ℝ] (ComplexCoordinates E →L[ℂ] ComplexCoordinates F) :=
    { toFun := fun T => complexifyMap T.toLinearMap
      map_add' := by
        intro T S
        ext v
        obtain ⟨w,rfl⟩ := (complexCoordinatesEquiv E).surjective v
        simp [complexifyMap_apply, add_apply]
      map_smul' := by
        intro t T
        ext v
        obtain ⟨w,rfl⟩ := (complexCoordinatesEquiv E).surjective v
        simp [complexifyMap_apply, smul_apply, LinearMapClass.map_smul_of_tower (complexCoordinatesEquiv F)] }
  exact L.continuous_of_finiteDimensional

/-- A continuous real projection bundle of rank `j` gives an actual
continuous complex projection bundle of complex rank `j`, with complex
linear local charts supplied by `projector_local_chart`. -/
theorem complexifyProjector {X : Type*} [TopologicalSpace X] (P : X → E →L[ℝ] E)
    (hP : Continuous P) (hid : ∀ x, P x * P x = P x) (j : ℕ)
    (hr : ∀ x, finrank ℝ (P x).toLinearMap.range = j) :
    let Q (x : X) := complexifyMap (P x).toLinearMap
    Continuous Q ∧ ∀ x, Q x * Q x = Q x ∧ finrank ℂ (Q x).toLinearMap.range = j := by
  refine ⟨continuous_complexifyMap.comp (f := P) hP, ?_⟩
  intro x
  refine ⟨?_, (complexifyMap_rank _).trans (hr x)⟩
  change (complexifyMap (P x).toLinearMap).comp (complexifyMap (P x).toLinearMap) = _
  rw [← complexifyMap_comp]
  exact congrArg complexifyMap (congrArg ContinuousLinearMap.toLinearMap (hid x))

#print axioms complexifyMap_rank
#print axioms continuous_complexifyMap
#print axioms complexifyProjector

end CriticalEmbedding.SignedPencils.P02
