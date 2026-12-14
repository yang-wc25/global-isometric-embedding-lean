import CriticalEmbedding.Feedback.HistoryChartPencil

/-! # One frozen covector through two actual kernel frames

Project the first isometric inclusion along the right inverse of
the second measured row. This projection need not be invertible.
An upper bound on the determinant of its coordinates suffices.
The original signed covector is held fixed during the projection.
-/

noncomputable section
open Set Function Module Metric GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence
variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
  {S F : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ X

theorem history_pencil_change (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Basis J ℝ Cov) (basis : Basis J ℝ F) (cap : ℝ) :
    ∃ cost : ℝ, 1 ≤ cost ∧
    ∀ (A B : F →L[ℝ] S) (ξ : Cov), ‖A‖ ≤ 2 → ‖B‖ ≤ 2 → ‖ξ‖ ≤ cap →
    |(nativeRegisteredPencilMatrix tensor β (fun i => A (basis i)) ξ).det -
      (nativeRegisteredPencilMatrix tensor β (fun i => B (basis i)) ξ).det| ≤
      cost*‖A-B‖ := by
  let Z := (F →L[ℝ] S) × Cov
  let det := fun p : (F →L[ℝ] S) × Cov => (nativeRegisteredPencilMatrix tensor β (fun i => p.1 (basis i)) p.2).det
  have smooth : ContDiff ℝ ∞ det := by
    simp only [det,nativeRegisteredPencilMatrix,Matrix.det_apply',coordinatePencilOperator_apply,
      mixedStressCovector,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
    fun_prop
  let R := max 2 cap
  obtain ⟨cost,bounded⟩ := (isCompact_closedBall (0 : Z) R).bddAbove_image
    ((smooth.continuous_fderiv (by simp)).norm.continuousOn)
  refine ⟨max 1 cost,le_max_left _ _,?_⟩
  intro A B ξ ha hb hx
  have inside (L : F →L[ℝ] S) (hl : ‖L‖ ≤ 2) : (L,ξ) ∈ closedBall (0 : Z) R := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le (hl.trans (le_max_left _ _)) (hx.trans (le_max_right _ _))
  have lip := (convex_closedBall (0 : Z) R).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => smooth.differentiable (by simp) x)
    (fun x h => (bounded ⟨x,h,rfl⟩).trans (le_max_right (1:ℝ) _))
    (inside B hb) (inside A ha)
  have dist : ‖((A,ξ) : Z)-(B,ξ)‖ = ‖A-B‖ := by
    rw [Prod.norm_def]
    change max ‖A-B‖ ‖ξ-ξ‖ = _
    rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)]
  rw [dist,Real.norm_eq_abs] at lip
  exact lip

#print axioms history_pencil_change

theorem history_pencil_motion (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Basis J ℝ Cov) (basis : Basis J ℝ F) (cap : ℝ) :
    ∃ price : ℝ, 1 ≤ price ∧
    ∀ {q : ℕ} (a b : S →L[ℝ] CriticalEmbedding.E q) (sec : CriticalEmbedding.E q →L[ℝ] S),
      RightInverse sec b → ‖sec‖*‖b-a‖ ≤ 1 →
      ∀ (old : a.ker ≃ₗᵢ[ℝ] F) (now : b.ker ≃ₗᵢ[ℝ] F) (ξ : Cov), ‖ξ‖ ≤ cap →
      |(materialGridCenterMatrix tensor β basis a old ξ).det| ≤
        price*(|(materialGridCenterMatrix tensor β basis b now ξ).det| + ‖sec‖*‖b-a‖) := by
  obtain ⟨C,one,move⟩ := history_pencil_change tensor β basis cap
  obtain ⟨V,_,quote⟩ := history_frame_price (S:=S) β basis (2*‖fun i => basis i‖) ‖fun i => β i‖
  refine ⟨max C V,one.trans (le_max_left _ _),?_⟩
  intro q a b sec right small old now ξ bound
  let lift := a.ker.subtypeL.comp old.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have norm : ‖lift‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖old.symm v‖ ≤ _
    rw [old.symm.norm_map,one_mul]
  let error := sec.comp ((b-a).comp lift)
  let moved := lift-error
  have err : ‖error‖ ≤ ‖sec‖*‖b-a‖ :=
    (sec.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      (((b-a).opNorm_comp_le lift).trans (mul_le_of_le_one_right (norm_nonneg _) norm)) (norm_nonneg _))
  have two : ‖moved‖ ≤ 2 :=
    (norm_sub_le lift error).trans (by linarith only [norm,err,small])
  let image := fun i => moved (basis i)
  have inside (i) : image i ∈ b.ker := by
    change b (lift (basis i) - sec (b (lift (basis i))-a (lift (basis i)))) = 0
    rw [show a (lift (basis i)) = 0 from (old.symm (basis i)).property,sub_zero,map_sub,right,sub_self]
  have bounded (i) : ‖image i‖ ≤ 2*‖fun j => basis j‖ :=
    (moved.le_opNorm _).trans (mul_le_mul two (norm_le_pi_norm (fun j => basis j) i)
      (norm_nonneg _) (by norm_num))
  obtain ⟨R,B,rows,cols,paid⟩ := quote b.ker now image β inside bounded
    (fun i => norm_le_pi_norm (fun j => β j) i)
  let fresh := fun i => (now.symm (basis i) : S)
  let start := fun i => lift (basis i)
  let det := fun v : J → S => (nativeRegisteredPencilMatrix tensor β v ξ).det
  have scaled : |det image| ≤ V*|det fresh| := by
    unfold det
    rw [nativeRegisteredPencilMatrix_change tensor β β fresh image R B rows cols ξ,abs_mul]
    exact mul_le_mul_of_nonneg_right paid (abs_nonneg _)
  have delta : |det start-det image| ≤ C*(‖sec‖*‖b-a‖) := by
    have est := move lift moved ξ (norm.trans (by norm_num)) two bound
    rw [show lift-moved = error by unfold moved; abel] at est
    exact est.trans (mul_le_mul_of_nonneg_left err (zero_le_one.trans one))
  rw [history_center_matrix,history_center_matrix]
  change |det start| ≤ max C V*(|det fresh|+‖sec‖*‖b-a‖)
  calc
    |det start| ≤ |det start-det image| + |det image| := by
      simpa only [sub_add_cancel] using abs_add_le (det start-det image) (det image)
    _ ≤ C*(‖sec‖*‖b-a‖)+V*|det fresh| := add_le_add delta scaled
    _ ≤ max C V*(‖sec‖*‖b-a‖)+max C V*|det fresh| := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    _ = _ := by ring

#print axioms history_pencil_motion

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
