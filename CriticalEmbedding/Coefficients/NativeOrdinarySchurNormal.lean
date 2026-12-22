import CriticalEmbedding.Coefficients.NativeRegularCubicPencil
import CriticalEmbedding.Coefficients.NativeOrdinaryFormGroup

/-! The intrinsic normal reading and the operator Schur block have the
same surjectivity condition for rectangular pencils. The variation plane
and both null spaces stay fixed throughout the comparison. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils
  CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical InnerProductSpace

section Rank

variable {X Z H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The orthogonal cokernel has the dimension of the kernel of the
transpose pairing, even when the two arguments have different sizes. -/
private theorem ordinary_cokernel_finrank (B : X →L[ℝ] H) (L : Z →ₗ[ℝ] Module.Dual ℝ X)
    (dim : finrank ℝ H = finrank ℝ Z) (right : B.ker = L.flip.ker) :
    finrank ℝ B.rangeᗮ = finrank ℝ L.ker := by
  have transpose_rank : finrank ℝ L.flip.range = finrank ℝ L.range := by
    change finrank ℝ (L.dualMap.comp (Module.evalEquiv ℝ X).toLinearMap).range = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      LinearMap.finrank_range_dualMap_eq_finrank_range]
  have hB : finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ X :=
    B.toLinearMap.finrank_range_add_finrank_ker
  have hL := L.flip.finrank_range_add_finrank_ker
  rw [transpose_rank, ← right] at hL
  have rank : finrank ℝ B.range = finrank ℝ L.range :=
    Nat.add_right_cancel (hB.trans hL.symm)
  have orth := B.range.finrank_add_finrank_orthogonal
  rw [rank, dim] at orth
  exact Nat.add_left_cancel (orth.trans L.finrank_range_add_finrank_ker.symm)

private theorem ordinary_block_finrank (R : Submodule ℝ X) (V : Submodule ℝ H)
    (U : Submodule ℝ X) (d : finrank ℝ R = finrank ℝ U) (e : finrank ℝ V = finrank ℝ Z) :
    finrank ℝ (R →L[ℝ] V) = finrank ℝ (Z →ₗ[ℝ] Module.Dual ℝ U) := by
  let toCLM : (R →ₗ[ℝ] V) ≃ₗ[ℝ] (R →L[ℝ] V) := LinearMap.toContinuousLinearMap
  rw [toCLM.symm.finrank_eq, Module.finrank_linearMap ℝ ℝ R V,
    Module.finrank_linearMap ℝ ℝ Z (Module.Dual ℝ U),
    Subspace.dual_finrank_eq, d, e, Nat.mul_comm]

end Rank

private theorem ordinary_onto_iff {A B H : Type*}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (F : A →ₗ[ℝ] B) (G : A →ₗ[ℝ] H) (same : F.ker = G.ker)
    (target : finrank ℝ B = finrank ℝ H) :
    Surjective F ↔ Surjective G := by
  have hF := F.finrank_range_add_finrank_ker
  rw [same] at hF
  have rank : finrank ℝ F.range = finrank ℝ G.range :=
    Nat.add_right_cancel (hF.trans G.finrank_range_add_finrank_ker.symm)
  constructor
  · intro h
    rw [LinearMap.range_eq_top.mpr h, finrank_top] at rank
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (rank.symm.trans target))
  · intro h
    rw [LinearMap.range_eq_top.mpr h, finrank_top] at rank
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (rank.trans target.symm))

section Operators

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

attribute [local instance] ordinaryFormAddGroup

variable (C : W →ₗ[ℝ] E)
local notation "op" => originalDirectionOperator W C

/-- Surjectivity of the operator normal block is equivalent to that of the
intrinsic left/right-kernel reading on the same variation plane. -/
theorem original_schur_normal_onto_iff_rectangular (P : Submodule ℝ X) (u : X) :
    Surjective ((rankQNormalBlock (op u)).comp ((op).comp P.subtypeL)) ↔
      Surjective (intrinsicTerminalSchur W P C u) := by
  let B := op u
  let F := ((rankQNormalBlock B).comp ((op).comp P.subtypeL)).toLinearMap
  let G := intrinsicTerminalSchur W P C u
  apply ordinary_onto_iff F G
  · ext v
    exact original_schur_normal_zero_iff W C P u v
  · have ker : B.ker = rightAt W C u := originalDirectionOperator_ker W C u
    have dim : finrank ℝ (CubicKernelCoordinates (Module.Dual ℝ C.ker)) = finrank ℝ C.ker :=
      (cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)).symm.finrank_eq.trans Subspace.dual_finrank_eq
    have codim : finrank ℝ B.rangeᗮ = finrank ℝ (leftAt W C u) :=
      ordinary_cokernel_finrank B ((kernelForm W C).flip u) dim ker
    letI : AddCommGroup (leftAt W C u) := Module.addCommMonoidToAddCommGroup ℝ
    exact ordinary_block_finrank (Z := leftAt W C u) B.ker B.rangeᗮ (rightAt W C u)
      (congrArg (fun S : Submodule ℝ X => finrank ℝ S) ker) codim

theorem original_schur_normal_onto_of_eq
    {A_op : X →L[ℝ] X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ C.ker)}
    (heq : A_op = originalDirectionOperator W C)
    (P : Submodule ℝ X) (u : X)
    (onto : Surjective (intrinsicTerminalSchur W P C u)) :
    Surjective ((rankQNormalBlock (A_op u)).comp (A_op.comp P.subtypeL)) := by
  rw [heq]
  exact (original_schur_normal_onto_iff_rectangular W C P u).mpr onto

end Operators

#print axioms original_schur_normal_onto_iff_rectangular
#print axioms original_schur_normal_onto_of_eq

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
