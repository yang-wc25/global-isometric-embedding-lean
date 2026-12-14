import CriticalEmbedding.Endpoint.MeanKernelCompatibility

/-! Equality on symmetric products determines the entire stress covector. -/

noncomputable section
open GlobalEmbedding.Paper
open scoped TensorProduct

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {n : ℕ} {Fibre : Type*} [NormedAddCommGroup Fibre] [NormedSpace ℝ Fibre]
local notation "Model" => CriticalEmbedding.E n

theorem mean_stress_read_ext (j : Fibre≃ₗ[ℝ] SymmetricSquare Model) (A B : StrongDual ℝ Fibre)
    (slots : ∀ u v : Model,A (j.symm (symmetricSquareProduct Model u v)) =
      B (j.symm (symmetricSquareProduct Model u v))) : A=B := by
  let a := A.toLinearMap.comp j.symm.toLinearMap
  let b := B.toLinearMap.comp j.symm.toLinearMap
  have onTensor : a.comp (symmetricSquareQuotient Model) = b.comp (symmetricSquareQuotient Model) := by
    apply TensorProduct.ext'
    intro u v
    exact slots u v
  have onSquare : a=b := by
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ t => exact congrArg (fun L : (Model ⊗[ℝ] Model) →ₗ[ℝ] ℝ => L t) onTensor
  ext Q
  have h := DFunLike.congr_fun onSquare (j Q)
  change A (j.symm (j Q))=B (j.symm (j Q)) at h
  simpa only [j.symm_apply_apply] using h

#print axioms mean_stress_read_ext

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
