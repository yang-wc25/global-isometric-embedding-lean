import CriticalEmbedding.Feedback.HistoryFramePrice
import CriticalEmbedding.Feedback.HistoryStressTransfer
import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates
import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry

/-! # The observed determinant in the installed tensor basis

Transport the source columns themselves into the second kernel. Both
changes of coordinates are charged once on the compact families of
bounded columns. The input covector has the same normalization on
both sides of the identity.
-/

noncomputable section
open Set Function Module GlobalEmbedding.Paper
open scoped BigOperators Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence
variable {n k : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
  {S F : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
local notation "X" => CriticalEmbedding.E n
local notation "Q" => CriticalEmbedding.E k
local notation "Cov" => StrongDual ℝ X

theorem history_chart_contraction (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (K : X →L[ℝ] X) (ξ η : Cov) :
    (mixedStressCovector tensor ξ η).comp (historyStress tensor K) =
      mixedStressCovector tensor (ξ.comp K) (η.comp K) := by
  apply mean_stress_read_ext tensor
  intro u v
  rw [ContinuousLinearMap.comp_apply,history_stress_slot]
  simp only [mixedStressCovector_apply,LinearEquiv.apply_symm_apply,
    contractionKernelCovectorEval_apply,contractionKernelQuotientMap_product,
    ContinuousLinearMap.comp_apply,map_smul,map_add,smul_eq_mul] <;> rfl

theorem history_center_matrix (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Basis J ℝ Cov) (basis : Basis J ℝ F) (row : S →L[ℝ] Q)
    (frame : row.ker ≃ₗᵢ[ℝ] F) (ξ : Cov) :
    materialGridCenterMatrix tensor β basis row frame ξ =
      nativeRegisteredPencilMatrix tensor β (fun i => (frame.symm (basis i) : S)) ξ := by
  have real : Complex.reCLM.comp (Complex.ofRealCLM.comp ξ) = ξ := by ext v; rfl
  ext i l
  simp only [materialGridCenterMatrix,nativeRegisteredPencilMatrix,real,
    coordinatePencilOperator_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] <;> rfl

theorem history_chart_pencil (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Basis J ℝ Cov) (basis : Basis J ℝ F) (bound : ℝ) :
    ∃ cost : ℝ, 1 ≤ cost ∧
      ∀ (A K : X →L[ℝ] X), A.comp K = ContinuousLinearMap.id ℝ X →
      ‖A‖ ≤ bound → ‖K‖ ≤ bound →
      ∀ {q : ℕ} (own grid : S →L[ℝ] CriticalEmbedding.E q),
      grid = own.comp (historyStress tensor A) →
      ∀ (first : own.ker ≃ₗᵢ[ℝ] F) (second : grid.ker ≃ₗᵢ[ℝ] F) (ξ : Cov),
      |(materialGridCenterMatrix tensor β basis own first ξ).det| ≤
        cost*|(materialGridCenterMatrix tensor β basis grid second (ξ.comp A)).det| := by
  obtain ⟨P,pn,pay⟩ := history_stress_price tensor bound
  obtain ⟨cost,one,price⟩ := history_frame_price (S:=S) β basis
    (P*‖fun i => basis i‖) (‖fun i => β i‖*bound)
  refine ⟨cost,one,?_⟩
  intro A K cancel forward backward q own grid equal first second ξ
  let row := fun i => (first.symm (basis i) : S)
  let image := fun i => historyStress tensor K (row i)
  let cov := fun i => (β i).comp A
  have member (i) : image i ∈ grid.ker := by
    change grid (historyStress tensor K (row i)) = 0
    rw [equal,ContinuousLinearMap.comp_apply,
      show historyStress tensor A (historyStress tensor K (row i)) = row i from
        history_stress_inverse tensor A K cancel (row i)]
    exact (first.symm (basis i)).property
  have rowCap (i) : ‖image i‖ ≤ P*‖fun i => basis i‖ := by
    apply ((historyStress tensor K).le_opNorm (row i)).trans
    have norm : ‖row i‖ = ‖basis i‖ := first.symm.norm_map _
    exact mul_le_mul (pay _ backward)
      (norm.trans_le (norm_le_pi_norm (fun j => basis j) i)) (norm_nonneg _) pn
  have covCap (i) : ‖cov i‖ ≤ ‖fun i => β i‖*bound :=
    ((β i).opNorm_comp_le A).trans (mul_le_mul (norm_le_pi_norm (fun j => β j) i)
      forward (norm_nonneg _) (norm_nonneg _))
  obtain ⟨R,B,rewriteRows,rewriteBasis,paid⟩ :=
    price grid.ker second image cov member rowCap covCap
  have inverse (η : Cov) : (η.comp A).comp K = η := by
    ext v
    exact congrArg η (DFunLike.congr_fun cancel v)
  have same : nativeRegisteredPencilMatrix tensor β row ξ =
      nativeRegisteredPencilMatrix tensor cov image (ξ.comp A) := by
    ext i j
    have read := history_chart_contraction tensor K (ξ.comp A) ((β j).comp A)
    rw [inverse,inverse] at read
    exact (DFunLike.congr_fun read (row i)).symm
  have det := nativeRegisteredPencilMatrix_change tensor β cov
    (fun i => (second.symm (basis i) : S)) image R B rewriteRows rewriteBasis (ξ.comp A)
  rw [history_center_matrix,history_center_matrix]
  change |(nativeRegisteredPencilMatrix tensor β row ξ).det| ≤ _
  rw [same,det,abs_mul]
  exact mul_le_mul_of_nonneg_right paid (abs_nonneg _)

#print axioms history_chart_contraction
#print axioms history_center_matrix
#print axioms history_chart_pencil

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
