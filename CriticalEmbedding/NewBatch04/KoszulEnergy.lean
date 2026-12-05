module

public import CriticalEmbedding.NewBatch04.KoszulSquare

/-! The Hardy–Koszul square on an actual homogeneous exterior test tensor. -/

@[expose] public section
noncomputable section

namespace CriticalEmbedding.NewBatch04

open scoped TensorProduct
open CriticalEmbedding.CompactParametrix

attribute [local instance] hardyKoszulSpace_complete

private theorem exteriorContractCreate_sum_homogeneous {m : ℕ} (q : ℕ) (ω : ExteriorFiber m)
    (hω : ω ∈ ExteriorAlgebra.exteriorPower ℂ q (Fin m → ℂ)) :
    (∑ i : Fin m, exteriorHilbertOperator (exteriorContract i)
      (exteriorHilbertOperator (exteriorCreate i) (exteriorHilbertEquiv m ω))) =
      (m : ℂ) • exteriorHilbertEquiv m ω - (q : ℂ) • exteriorHilbertEquiv m ω := by
  have hcar (i : Fin m) :
      exteriorContract i (exteriorCreate i ω) = ω - exteriorCreate i (exteriorContract i ω) := by
    apply eq_sub_iff_add_eq.mpr
    simpa using exteriorContract_create i i ω
  have ha : (∑ i : Fin m, exteriorContract i (exteriorCreate i ω)) = (m : ℂ) • ω - (q : ℂ) • ω := by
    simp_rw [hcar]
    rw [Finset.sum_sub_distrib, ← exteriorNumber_apply, exteriorNumber_homogeneous q ω hω,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul ℂ m ω]
  simpa only [exteriorHilbertOperator_apply_equiv, map_sum, map_sub, map_smul] using
    congrArg (exteriorHilbertEquiv m) ha

private theorem delta_adjoint_double_sum {m : ℕ} (x : HardySpace m) (v : ExteriorHilbert m) :
    hilbertKoszulDelta m ((hilbertKoszulDelta m).adjoint (x ⊗ₜ[ℂ] v)) =
      ∑ i : Fin m, ∑ j : Fin m, hardyShift i ((hardyShift j).adjoint x) ⊗ₜ[ℂ]
        exteriorHilbertOperator (exteriorContract i) (exteriorHilbertOperator (exteriorCreate j) v) := by
  rw [hilbertKoszulDelta_adjoint]
  simp only [sum_apply, TensorProduct.mapL_tmul, map_sum, hilbertKoszulDelta_tmul]
  exact Finset.sum_comm

set_option maxRecDepth 2048 in
theorem hilbertKoszulDirac_square_homogeneous_energy {m : ℕ} (hm : 0 < m)
    (a : HardyIndex m) (z : ℂ) (q : ℕ) (ω : ExteriorFiber m)
    (hω : ω ∈ ExteriorAlgebra.exteriorPower ℂ q (Fin m → ℂ)) :
    let y : HardyKoszulSpace m := lp.single 2 a z ⊗ₜ[ℂ] exteriorHilbertEquiv m ω
    ((degree a : ℂ) + m) • hilbertKoszulDirac m (hilbertKoszulDirac m y) =
      ((degree a : ℂ) + q) • y + hilbertKoszulDelta m ((hilbertKoszulDelta m).adjoint y) := by
  let x : HardySpace m := lp.single 2 a z
  let v := exteriorHilbertEquiv m ω
  let y : HardyKoszulSpace m := x ⊗ₜ[ℂ] v
  let t : ℂ := (degree a : ℂ) + m
  let W (i j : Fin m) := exteriorHilbertOperator (exteriorContract i)
    (exteriorHilbertOperator (exteriorCreate j) v)
  let E (i j : Fin m) : HardyKoszulSpace m := hardyCommutator j i x ⊗ₜ[ℂ] W i j
  let A (i j : Fin m) : HardyKoszulSpace m := hardyShift i ((hardyShift j).adjoint x) ⊗ₜ[ℂ] W i j
  change t • hilbertKoszulDirac m (hilbertKoszulDirac m y) =
    ((degree a : ℂ) + q) • y + hilbertKoszulDelta m ((hilbertKoszulDelta m).adjoint y)
  have hpair (i j : Fin m) : t • E i j = (if j = i then x ⊗ₜ[ℂ] W i i else 0) - A i j := by
    change t • (hardyCommutator j i x ⊗ₜ[ℂ] W i j) = _
    rw [TensorProduct.smul_tmul', hardyCommutator_scaled_single j i a z]
    simp only [hardyCommutatorFactor, sub_apply, ContinuousLinearMap.comp_apply,
      TensorProduct.sub_tmul, A]
    by_cases hij : j = i
    · subst j
      simp [x]
    · simp [hij, x]
  have hsum : t • (∑ i : Fin m, ∑ j : Fin m, E i j) =
      (∑ i : Fin m, x ⊗ₜ[ℂ] W i i) - ∑ i : Fin m, ∑ j : Fin m, A i j := by
    simp_rw [Finset.smul_sum, hpair]
    simp [Finset.sum_sub_distrib]
  have hdiag : (∑ i : Fin m, x ⊗ₜ[ℂ] W i i) = (m : ℂ) • y - (q : ℂ) • y := by
    have hv := exteriorContractCreate_sum_homogeneous q ω hω
    change (∑ i : Fin m, W i i) = (m : ℂ) • v - (q : ℂ) • v at hv
    calc
      _ = x ⊗ₜ[ℂ] (∑ i : Fin m, W i i) := (TensorProduct.tmul_sum ..).symm
      _ = x ⊗ₜ[ℂ] ((m : ℂ) • v - (q : ℂ) • v) := congrArg (fun u => x ⊗ₜ[ℂ] u) hv
      _ = _ := by rw [TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  have hdelta : hilbertKoszulDelta m ((hilbertKoszulDelta m).adjoint y) =
      ∑ i : Fin m, ∑ j : Fin m, A i j := delta_adjoint_double_sum x v
  have hsq : hilbertKoszulDirac m (hilbertKoszulDirac m y) - y =
      -(∑ i : Fin m, ∑ j : Fin m, E i j) := by
    have h := congrArg (fun B : HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m => B y)
      (hilbertKoszulDirac_square_sub_id hm)
    simpa only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, neg_apply,
      sum_apply, y, TensorProduct.mapL_tmul, E, W] using h
  have hscaled := congrArg (fun u : HardyKoszulSpace m => t • u) hsq
  change t • (_ - y) = t • (-(∑ i : Fin m, ∑ j : Fin m, E i j)) at hscaled
  rw [smul_sub, smul_neg, hsum, hdiag, ← hdelta] at hscaled
  calc
    _ = (t • hilbertKoszulDirac m (hilbertKoszulDirac m y) - t • y) + t • y := by abel
    _ = _ := by
      rw [hscaled]
      simp only [t, add_smul]
      abel

end CriticalEmbedding.NewBatch04
