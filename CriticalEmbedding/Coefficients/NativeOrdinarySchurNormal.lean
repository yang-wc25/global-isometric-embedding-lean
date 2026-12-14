import CriticalEmbedding.Coefficients.NativeRegularCubicPencil

/-! The intrinsic normal reading and the operator Schur block have the
same surjectivity condition for rectangular pencils as well. The actual
variation plane and both null spaces stay fixed throughout the comparison. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils
  CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical InnerProductSpace

section Operators

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance ordinaryFormAddGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)

local notation "Y" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "coord" => cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)
local notation "op" => originalDirectionOperator W C

set_option maxHeartbeats 1000000 in
/-- The operator normal block and the intrinsic left/right-kernel reading
are onto together on the same variation plane. No square-pencil condition
is needed: the left nullity equals the operator's orthogonal conullity. -/
theorem original_schur_normal_onto_iff_rectangular (P : Submodule ℝ X) (u : X) :
    Surjective ((rankQNormalBlock (op u)).comp ((op).comp P.subtypeL)) ↔
      Surjective (intrinsicTerminalSchur W P C u) := by
  let B := op u
  let F := ((rankQNormalBlock B).comp ((op).comp P.subtypeL)).toLinearMap
  let G := intrinsicTerminalSchur W P C u
  have same : F.ker=G.ker := by
    ext v
    exact original_schur_normal_zero_iff W C P u v
  have hk : finrank ℝ B.ker=finrank ℝ (rightAt W C u) :=
    congrArg (fun S : Submodule ℝ X => finrank ℝ S) (originalDirectionOperator_ker W C u)
  have codim : finrank ℝ B.rangeᗮ=finrank ℝ (leftAt W C u) := by
    let L := (kernelForm W C).flip u
    have hr : finrank ℝ L.flip.range=finrank ℝ L.range := by
      change finrank ℝ (L.dualMap.comp (Module.evalEquiv ℝ X).toLinearMap).range = _
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
        LinearMap.finrank_range_dualMap_eq_finrank_range]
    have left := L.finrank_range_add_finrank_ker
    have right := L.flip.finrank_range_add_finrank_ker
    have orth := B.range.finrank_add_finrank_orthogonal
    have hB : finrank ℝ B.range + finrank ℝ B.ker=finrank ℝ X :=
      B.toLinearMap.finrank_range_add_finrank_ker
    have hy : finrank ℝ Y=finrank ℝ C.ker :=
      (coord).symm.finrank_eq.trans Subspace.dual_finrank_eq
    have kerR : finrank ℝ B.ker=finrank ℝ L.flip.ker := hk
    change finrank ℝ B.rangeᗮ=finrank ℝ L.ker
    omega
  letI : AddCommGroup (leftAt W C u) := Module.addCommMonoidToAddCommGroup ℝ
  have target : finrank ℝ (B.ker →L[ℝ] B.rangeᗮ)=
      finrank ℝ (leftAt W C u →ₗ[ℝ] Module.Dual ℝ (rightAt W C u)) := by
    let e : (B.ker →ₗ[ℝ] B.rangeᗮ) ≃ₗ[ℝ] (B.ker →L[ℝ] B.rangeᗮ) :=
      LinearMap.toContinuousLinearMap
    rw [←e.finrank_eq,Module.finrank_linearMap ℝ ℝ B.ker B.rangeᗮ,
      Module.finrank_linearMap ℝ ℝ (leftAt W C u) (Module.Dual ℝ (rightAt W C u)),
      Subspace.dual_finrank_eq,hk,codim,Nat.mul_comm]
  change Surjective F ↔ Surjective G
  have hF := F.finrank_range_add_finrank_ker
  have hG := G.finrank_range_add_finrank_ker
  rw [same] at hF
  have rank : finrank ℝ F.range=finrank ℝ G.range :=
    Nat.add_right_cancel (hF.trans hG.symm)
  constructor
  · intro h
    rw [LinearMap.range_eq_top.mpr h,finrank_top] at rank
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (rank.symm.trans target))
  · intro h
    rw [LinearMap.range_eq_top.mpr h,finrank_top] at rank
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (rank.trans target.symm))

end Operators

#print axioms original_schur_normal_onto_iff_rectangular

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
