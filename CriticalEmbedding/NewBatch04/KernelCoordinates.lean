module

public import CriticalEmbedding.NewBatch04.HilbertVacuum

/-! Hardy–Koszul test coefficients and reconstruction from the vacuum coefficient. -/

@[expose] public section
noncomputable section

namespace CriticalEmbedding.NewBatch04

open scoped TensorProduct
open CriticalEmbedding.CompactParametrix

theorem hardyKoszul_inner_single_tensor {m : ℕ} (a : HardyIndex m) (s : Finset (Fin m))
    (x : HardyKoszulSpace m) :
    inner ℂ ((lp.single 2 a (1 : ℂ) : HardySpace m) ⊗ₜ[ℂ]
      (EuclideanSpace.single s (1 : ℂ) : ExteriorHilbert m)) x =
      (tensorEuclideanEquivPiLp ℂ (HardySpace m) (Finset (Fin m)) x s) a := by
  classical
  let U := tensorEuclideanEquivPiLp ℂ (HardySpace m) (Finset (Fin m))
  let e : HardySpace m := lp.single 2 a 1
  calc
    inner ℂ (e ⊗ₜ[ℂ] EuclideanSpace.single s (1 : ℂ)) x =
        inner ℂ (U.symm (PiLp.single 2 s e)) x := congrArg (fun y => inner ℂ y x)
      (tensorEuclideanEquivPiLp_symm_single ℂ (HardySpace m) _ s e).symm
    _ = inner ℂ (PiLp.single 2 s e) (U x) := by
      rw [← U.inner_map_map (U.symm (PiLp.single 2 s e)) x, U.apply_symm_apply]
    _ = inner ℂ e (U x s) := by
      rw [PiLp.inner_apply, Finset.sum_eq_single s]
      · rw [PiLp.single_eq_same]
      · intro t _ hts
        rw [PiLp.single_eq_of_ne 2 hts, inner_zero_left]
      · simp
    _ = (U x s) a := by
      simp [e, lp.inner_single_left]

theorem hardyKoszul_eq_smul_vacuum_of_nonvacuum_inner_eq_zero {m : ℕ}
    (x : HardyKoszulSpace m)
    (hx : ∀ (a : HardyIndex m) (s : Finset (Fin m)), 0 < degree a + s.card →
      inner ℂ ((lp.single 2 a (1 : ℂ) : HardySpace m) ⊗ₜ[ℂ]
        (EuclideanSpace.single s (1 : ℂ) : ExteriorHilbert m)) x = 0) :
    x = ((tensorEuclideanEquivPiLp ℂ (HardySpace m) (Finset (Fin m)) x ∅)
      (0 : HardyIndex m)) • hardyKoszulVacuum m := by
  classical
  let U := tensorEuclideanEquivPiLp ℂ (HardySpace m) (Finset (Fin m))
  let e : HardySpace m := lp.single 2 0 1
  let c := (U x ∅) (0 : HardyIndex m)
  have vacuum : U (hardyKoszulVacuum m) = PiLp.single 2 ∅ e := by
    apply U.symm.injective
    rw [U.symm_apply_apply, hardyKoszulVacuum_eq_tmul_single]
    exact (tensorEuclideanEquivPiLp_symm_single ℂ (HardySpace m) _ ∅ e).symm
  change x = c • hardyKoszulVacuum m
  apply U.injective
  rw [map_smul, vacuum]
  apply PiLp.ext
  intro s
  apply lp.ext
  funext a
  rw [PiLp.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hd : degree a + s.card = 0
  · have hs : s = ∅ := Finset.card_eq_zero.mp (by omega)
    have ha : a = 0 := by
      funext i
      have hi := coord_le_degree a i
      change a i = 0
      omega
    subst s a
    simp [e, c]
  · have hz := hx a s (Nat.pos_of_ne_zero hd)
    rw [hardyKoszul_inner_single_tensor] at hz
    change (U x s) a = _
    rw [hz]
    by_cases hs : s = ∅
    · subst s
      have ha : a ≠ 0 := by
        rintro rfl
        simp [degree] at hd
      rw [PiLp.single_eq_same, show e a = 0 from lp.single_apply_ne 2 0 1 ha, mul_zero]
    · rw [PiLp.single_eq_of_ne 2 hs]
      simp

end CriticalEmbedding.NewBatch04
