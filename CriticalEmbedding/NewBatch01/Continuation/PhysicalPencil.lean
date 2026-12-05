import CriticalEmbedding.NewBatch01.Continuation.ProjectivePencil
import CriticalEmbedding.Foundations.Phase1.PhysicalReading
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Quadratic detection for the mixed-stress pencil at a material mark

The paper's actual mixed contraction is bundled in its angular input. A Riesz
identification in the stress kernel gives the Hilbert codomain used by the Schur
theorem. The ordinary rank condition in the result concerns the original pencil.
-/

noncomputable section

open Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade Set
open CriticalEmbedding.Phase1

namespace CriticalEmbedding.NewBatch01

variable {V S W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The continuous linear angular dependence of the existing mixed-stress pencil. -/
def mixedStressAngularPencil (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W) :
    StrongDual ℝ V →L[ℝ] (StrongDual ℝ V →L[ℝ] StrongDual ℝ C.ker) :=
  let R := contractionKernelCovectorOperator (j.toLinearMap.comp C.ker.subtype)
  (ContinuousLinearMap.precomp (StrongDual ℝ C.ker) R).comp
    (ContinuousLinearMap.compL ℝ C.ker V ℝ)

/-- Bundling the angle preserves the original operator on every angular covector. -/
@[simp] theorem mixedStressAngularPencil_apply (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C : S →L[ℝ] W) (ξ : StrongDual ℝ V) :
    mixedStressAngularPencil j C ξ = mixedStressPencil j C ξ := rfl

/-- Apply Riesz on the target of the true pencil so that the Schur codomain is Hilbert. -/
def mixedStressRieszPencil (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W) :
    StrongDual ℝ V →L[ℝ] (StrongDual ℝ V →L[ℝ] C.ker) :=
  let R := (InnerProductSpace.toDual ℝ C.ker).symm.toContinuousLinearEquiv.toContinuousLinearMap
  ((ContinuousLinearMap.compL ℝ (StrongDual ℝ V) (StrongDual ℝ C.ker) C.ker) R).comp
    (mixedStressAngularPencil j C)

/-- Every fiber has exactly the same kernel as the original covector-valued pencil. -/
theorem mixedStressRieszPencil_ker (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W)
    (ξ : StrongDual ℝ V) : (mixedStressRieszPencil j C ξ).ker = (mixedStressPencil j C ξ).ker := by
  ext b
  change (InnerProductSpace.toDual ℝ C.ker).symm (mixedStressPencil j C ξ b) = 0 ↔
    mixedStressPencil j C ξ b = 0
  exact map_eq_zero_iff (InnerProductSpace.toDual ℝ C.ker).symm
    (InnerProductSpace.toDual ℝ C.ker).symm.injective

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The square condition follows from the actual shape epimorphism and dimension budget.
The ordinary point detects the original quadratic on the original angular covectors. -/
theorem ordinary_test_of_physical_mixed_stress_pencil {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ W + finrank ℝ V)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (hrank : finrank ℝ (mixedStressPencil j C (e (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (e (1,0)))).comp
      (mixedStressRieszPencil j C))) :
    ∃ U : Set P, IsOpen U ∧ 0 ∈ U ∧
      ∀ O : Set P, IsOpen O →
        (∃ p ∈ O ∩ U, finrank ℝ (mixedStressPencil j C (e (1,p))).ker = 2) →
        ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), Q ≠ 0 →
          ∃ p ∈ O ∩ U, finrank ℝ (mixedStressPencil j C (e (1,p))).ker = 2 ∧
            Q (e (1,p)) ≠ 0 := by
  have hc : finrank ℝ C.range = finrank ℝ W := by
    rw [show C.range = ⊤ from LinearMap.range_eq_top.mpr hC, finrank_top]
  have hk := C.toLinearMap.finrank_range_add_finrank_ker
  let dualEquiv : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V := LinearMap.toContinuousLinearMap
  have hs : finrank ℝ (StrongDual ℝ V) = finrank ℝ C.ker := calc
    _ = finrank ℝ (Module.Dual ℝ V) := dualEquiv.symm.finrank_eq
    _ = finrank ℝ V := Subspace.dual_finrank_eq
    _ = _ := by change finrank ℝ C.range + finrank ℝ C.ker = finrank ℝ S at hk; omega
  have hdimker (ξ : StrongDual ℝ V) :
      finrank ℝ (mixedStressRieszPencil j C ξ).ker = finrank ℝ (mixedStressPencil j C ξ).ker :=
    congrArg (fun K : Submodule ℝ (StrongDual ℝ V) => finrank ℝ K) (mixedStressRieszPencil_ker j C ξ)
  obtain ⟨U,hU,hU0,ht⟩ := ordinary_test_of_homogeneous_square_pencil hr
    (mixedStressRieszPencil j C) e hs ((hdimker _).trans hrank) hn
  refine ⟨U,hU,hU0,?_⟩
  intro O hO ho Q hQ
  obtain ⟨x,hx,hkx⟩ := ho
  obtain ⟨z,hz,hkz,hq⟩ := ht O hO ⟨x,hx,(hdimker _).trans hkx⟩ Q hQ
  exact ⟨z,hz,(hdimker _).symm.trans hkz,hq⟩

end CriticalEmbedding.NewBatch01
