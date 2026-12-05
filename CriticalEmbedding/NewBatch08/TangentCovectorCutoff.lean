import CriticalEmbedding.Installation.TangentPrimitive
import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading
import CriticalEmbedding.NewBatch09.SymmetricGramSeries
import GlobalEmbedding.Paper.SymmetricBilinearDescendUnique

/-!
# Cutoff of the actual lifted chart covector

At TeX 2575–2589 the covariant strain includes the derivative of the
tangential lift through the comparison immersion. At TeX 2722–2729 and
2784–2785 a cutoff is applied to the covector before solving for the
normal. The product rule below retains the induced mixed stress reading.
-/

noncomputable section
set_option autoImplicit false

open GlobalEmbedding.Paper
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.TangentPrimitive
open CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09

namespace CriticalEmbedding.NewBatch08

variable {S E V : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The symmetric pairing of the actual derivative of P with the derivative
of its actual tangential lift, read on the given chart's whole stress space. -/
def tangentCovectorStrain (j : S ≃ₗ[ℝ] SymmetricSquare E) (P : E → V)
    (c : E → StrongDual ℝ E) (x : E) : StrongDual ℝ S :=
  let D := fderiv ℝ P x
  let A := fderiv ℝ (coefficient P c) x
  let G := symmetricGram D A
  LinearMap.toContinuousLinearMap
    ((symmetricBilinearDescend G.toLinearMap₁₂ (symmetricGram_swap_slots D A)).comp j.toLinearMap)

/-- Product evaluation exposes both ordered readings and their single average. -/
theorem tangentCovectorStrain_product (j : S ≃ₗ[ℝ] SymmetricSquare E) (P : E → V)
    (c : E → StrongDual ℝ E) (x v w : E) :
    tangentCovectorStrain j P c x (j.symm (symmetricSquareProduct E v w)) =
      (inner ℝ (fderiv ℝ P x v) (fderiv ℝ (coefficient P c) x w) +
        inner ℝ (fderiv ℝ P x w) (fderiv ℝ (coefficient P c) x v)) / 2 := by
  let D := fderiv ℝ P x
  let A := fderiv ℝ (coefficient P c) x
  change symmetricBilinearDescend (symmetricGram D A).toLinearMap₁₂
    (symmetricGram_swap_slots D A) (j (j.symm (symmetricSquareProduct E v w))) = _
  rw [j.apply_symm_apply]
  refine (symmetricBilinearDescend_product (symmetricGram D A).toLinearMap₁₂
    (symmetricGram_swap_slots D A) v w).trans ?_
  change symmetricGram D A v w = (inner ℝ (D v) (A w) + inner ℝ (D w) (A v)) / 2
  rw [symmetricGram_apply, real_inner_comm (D w) (A v)]

/-- Cutting the covector gives its scalar-modulated strain plus the
actual first derivative of the cutoff symmetrized with the covector.
The identity holds on every stress in the chart. -/
theorem tangentCovectorStrain_cutoff (j : S ≃ₗ[ℝ] SymmetricSquare E) (P : E → V)
    (c : E → StrongDual ℝ E) (χ : E → ℝ) (x : E) (hP : ContDiffAt ℝ 2 P x)
    (hc : DifferentiableAt ℝ c x) (hχ : DifferentiableAt ℝ χ x)
    (hinj : Function.Injective (fderiv ℝ P x)) :
    tangentCovectorStrain j P (fun y ↦ χ y • c y) x =
      χ x • tangentCovectorStrain j P c x + mixedStressCovector j (fderiv ℝ χ x) (c x) := by
  have hlift : coefficient P (fun y ↦ χ y • c y) = fun y ↦ χ y • coefficient P c y := by
    funext y
    simp [coefficient, dualTangentLift]
  have hJ := coefficient_differentiableAt P c x hP hc hinj
  have hslot (v w : E) :
      inner ℝ (fderiv ℝ P x v) (fderiv ℝ (coefficient P (fun y ↦ χ y • c y)) x w) =
        χ x * inner ℝ (fderiv ℝ P x v) (fderiv ℝ (coefficient P c) x w) +
          fderiv ℝ χ x w * c x v := by
    rw [hlift, fderiv_fun_smul hχ hJ]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      inner_add_right, real_inner_smul_right, coefficient_pair P c x v hinj]
  let R := χ x • tangentCovectorStrain j P c x + mixedStressCovector j (fderiv ℝ χ x) (c x)
  have hproduct (v w : E) :
      tangentCovectorStrain j P (fun y ↦ χ y • c y) x (j.symm (symmetricSquareProduct E v w)) =
        R (j.symm (symmetricSquareProduct E v w)) := by
    rw [tangentCovectorStrain_product, hslot, hslot]
    simp only [R, add_apply, smul_apply, smul_eq_mul,
      tangentCovectorStrain_product, mixedStressCovector_apply, LinearEquiv.apply_symm_apply,
      contractionKernelCovectorEval_apply, contractionKernelQuotientMap_product, map_smul, map_add,
      ContinuousLinearMap.coe_coe]
    ring
  let D := fderiv ℝ P x
  let A := fderiv ℝ (coefficient P (fun y ↦ χ y • c y)) x
  let G := symmetricGram D A
  have hdesc := symmetricBilinearDescend_unique G.toLinearMap₁₂ (symmetricGram_swap_slots D A)
    (R.toLinearMap.comp j.symm.toLinearMap) (fun v w ↦ by
      change R (j.symm (symmetricSquareProduct E v w)) = _
      rw [← hproduct]
      change symmetricBilinearDescend G.toLinearMap₁₂ (symmetricGram_swap_slots D A)
        (j (j.symm (symmetricSquareProduct E v w))) = _
      rw [j.apply_symm_apply]
      exact symmetricBilinearDescend_product G.toLinearMap₁₂ (symmetricGram_swap_slots D A) v w)
  ext q
  have heq := congrArg (fun l : SymmetricSquare E →ₗ[ℝ] ℝ ↦ l (j q)) hdesc
  change R (j.symm (j q)) = _ at heq
  rw [j.symm_apply_apply] at heq
  exact heq.symm

#print axioms tangentCovectorStrain
#print axioms tangentCovectorStrain_product
#print axioms tangentCovectorStrain_cutoff

end CriticalEmbedding.NewBatch08
