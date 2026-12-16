import CriticalEmbedding.SignedPencils.P02.SingularAdjoint
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Abel

/-!
# Contractive recovery of a projected frame

The orthogonal range section chooses a lift of each projected reading.
The domination estimate makes the recovered component independent of the
lift and bounds the recovery operator on the whole observation space.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.SignedPencils.P02

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- A projection dominated by the readings of `F` factors through a single
contraction with values fixed by the projection. -/
theorem exists_contractive_projection_factor {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (P : X →L[ℝ] X) (F : X →L[ℝ] Y)
    (idempotent : P.comp P = P) (dom : ∀ v : X, ‖P v‖ ≤ ‖F v‖) :
    ∃ C : Y →L[ℝ] X, ‖C‖ ≤ 1 ∧ C.comp F = P ∧ P.comp C = C := by
  let R := orthogonalRangeSection F.toLinearMap
  have lift (y : Y) : F (R y) = F.toLinearMap.range.starProjection y :=
    apply_orthogonalRangeSection F.toLinearMap y
  refine ⟨P.comp R, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [ContinuousLinearMap.comp_apply, one_mul]
    calc
      ‖P (R y)‖ ≤ ‖F (R y)‖ := dom (R y)
      _ = ‖F.toLinearMap.range.starProjection y‖ := congrArg norm (lift y)
      _ ≤ ‖y‖ := F.toLinearMap.range.norm_starProjection_apply_le y
  · apply ContinuousLinearMap.ext
    intro u
    have recover : F (R (F u)) = F u := (lift (F u)).trans
      (F.toLinearMap.range.starProjection_eq_self_iff.mpr ⟨u, rfl⟩)
    have zero : F (R (F u) - u) = 0 := by rw [map_sub, recover, sub_self]
    have bound := dom (R (F u) - u)
    rw [zero, norm_zero, map_sub] at bound
    exact sub_eq_zero.mp (norm_le_zero_iff.mp bound)
  · rw [← ContinuousLinearMap.comp_assoc, idempotent]

#print axioms exists_contractive_projection_factor

/-- One perturbation of the observation action transfers every weak
covector read to the actual frame. Its distance is paid only by the change
of frames; the action is fixed before any covector is selected. -/
theorem exists_near_action_of_frame_domination {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (P A : X →L[ℝ] X) (F G : X →L[ℝ] Y)
    (idempotent : P.comp P = P) (dom : ∀ v : X, ‖P v‖ ≤ ‖F v‖)
    (isometry : ∀ v : X, ‖A v‖ = ‖v‖) :
    ∃ B : X →L[ℝ] X, dist B A ≤ ‖G-F‖ ∧
      ∀ cov : StrongDual ℝ X, ∃ shifted : StrongDual ℝ X,
        cov.comp B = shifted.comp A ∧
        ‖P ((InnerProductSpace.toDual ℝ X).symm shifted)‖ ≤
          ‖G ((InnerProductSpace.toDual ℝ X).symm cov)‖ := by
  obtain ⟨C, contract, factor, stable⟩ :=
    exists_contractive_projection_factor P F idempotent dom
  let D := C.comp (G-F)
  let T := ContinuousLinearMap.id ℝ X + D
  let B := T.adjoint.comp A
  have actionLe : ‖A‖ ≤ 1 := by
    apply A.opNorm_le_bound zero_le_one
    intro v
    rw [isometry v, one_mul]
  have changeLe : ‖D‖ ≤ ‖G-F‖ :=
    (ContinuousLinearMap.opNorm_comp_le C (G-F)).trans
      (mul_le_of_le_one_left (norm_nonneg _) contract)
  have difference : B-A = D.adjoint.comp A := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [B,T,map_add,ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,add_sub_cancel_left]
  have cf (v : X) : C (F v) = P v :=
    congrArg (fun L : X →L[ℝ] X => L v) factor
  have pc (v : Y) : P (C v) = C v :=
    congrArg (fun L : Y →L[ℝ] X => L v) stable
  have projected (v : X) : P (T v) = C (G v) := by
    change P (v+C (G v-F v)) = C (G v)
    rw [map_add,pc,map_sub,cf]
    abel
  refine ⟨B,?_,?_⟩
  · rw [dist_eq_norm,difference]
    exact (ContinuousLinearMap.opNorm_comp_le D.adjoint A).trans
      ((mul_le_of_le_one_right (norm_nonneg _) actionLe).trans
        ((ContinuousLinearMap.adjoint.norm_map D).le.trans changeLe))
  · intro cov
    let J := InnerProductSpace.toDual ℝ X
    let shifted := cov.comp T.adjoint
    have pull : J.symm shifted = T (J.symm cov) := by
      apply J.injective
      apply ContinuousLinearMap.ext
      intro v
      change inner ℝ (J.symm shifted) v = inner ℝ (T (J.symm cov)) v
      calc
        inner ℝ (J.symm shifted) v = shifted v :=
          InnerProductSpace.toDual_symm_apply
        _ = cov (T.adjoint v) := rfl
        _ = inner ℝ (J.symm cov) (T.adjoint v) :=
          InnerProductSpace.toDual_symm_apply.symm
        _ = inner ℝ (T (J.symm cov)) v := T.adjoint_inner_right _ _
    refine ⟨shifted,rfl,?_⟩
    change ‖P (J.symm shifted)‖ ≤ ‖G (J.symm cov)‖
    rw [pull,projected]
    exact (C.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) contract)

#print axioms exists_near_action_of_frame_domination

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
