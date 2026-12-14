import CriticalEmbedding.Feedback.MeanStressExt
import GlobalEmbedding.Paper.SmoothSymmetricSquareTransport
import GlobalEmbedding.Paper.SymmetricSquareMapProduct

/-! # Actual symmetric stresses at a common physical point

The same stress basis is used in all rooms. Change its two slots
simultaneously and pay one operator bound for every chart differential
in the given compact ball.
-/

noncomputable section
open Function Set Metric GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct ContDiff
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance historyRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance historySquareNorm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n

def historyStress (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (J : X →L[ℝ] X) : S →L[ℝ] S :=
  tensor.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((symmetricSquareMapL J).comp tensor.toContinuousLinearEquiv.toContinuousLinearMap)

theorem history_stress_slot (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (J : X →L[ℝ] X) (u v : X) :
    historyStress tensor J (tensor.symm (symmetricSquareProduct X u v)) =
      tensor.symm (symmetricSquareProduct X (J u) (J v)) := by
  change tensor.symm (symmetricSquareMapL J (tensor (tensor.symm _))) = _
  rw [tensor.apply_symm_apply,symmetricSquareMapL_product]

theorem history_stress_inverse (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (J K : X →L[ℝ] X)
    (inverse : J.comp K = ContinuousLinearMap.id ℝ X) :
    RightInverse (historyStress tensor K) (historyStress tensor J) := by
  have tested (l : StrongDual ℝ S) :
      (l.comp (historyStress tensor J)).comp (historyStress tensor K) = l := by
    apply mean_stress_read_ext tensor
    intro u v
    simp only [ContinuousLinearMap.comp_apply,history_stress_slot]
    rw [show J (K u) = u from DFunLike.congr_fun inverse u,
      show J (K v) = v from DFunLike.congr_fun inverse v]
  intro q
  apply ext_inner_left ℝ
  intro p
  exact DFunLike.congr_fun (tested (InnerProductSpace.toDual ℝ S p)) q

theorem history_stress_price (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (A : ℝ) :
    ∃ price : ℝ, 0 ≤ price ∧ ∀ J : X →L[ℝ] X, ‖J‖ ≤ A → ‖historyStress tensor J‖ ≤ price := by
  have smooth : Continuous (historyStress tensor) :=
    continuous_const.clm_comp
      ((smooth_symmetric_square_transport (E:=X) (F:=X) (n:=∞)).continuous.clm_comp continuous_const)
  obtain ⟨B,bound⟩ := (isCompact_closedBall (0 : X →L[ℝ] X) A).bddAbove_image
    smooth.norm.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro J small
  exact (bound ⟨J,by simpa only [mem_closedBall,dist_zero_right] using small,rfl⟩).trans
    (le_max_right _ _)

#print axioms historyStress
#print axioms history_stress_slot
#print axioms history_stress_inverse
#print axioms history_stress_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
