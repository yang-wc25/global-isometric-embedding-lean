module

public import CriticalEmbedding.NewBatch04.KoszulEnergy
public import CriticalEmbedding.NewBatch04.KernelCoordinates
public import CriticalEmbedding.CompactParametrix.SquareZeroHilbert

/-! The actual completed Hardy–Koszul harmonic kernel is exactly its vacuum line. -/

@[expose] public section
noncomputable section

namespace CriticalEmbedding.NewBatch04

open scoped TensorProduct
open CriticalEmbedding.CompactParametrix

attribute [local instance] hardyKoszulSpace_complete

private theorem dirac_zero_adjoint_zero {m : ℕ} (x : HardyKoszulSpace m)
    (hx : hilbertKoszulDirac m x = 0) : (hilbertKoszulDelta m).adjoint x = 0 := by
  have hker : x ∈ (hilbertKoszulDelta m + (hilbertKoszulDelta m).adjoint).ker := hx
  rw [ker_add_adjoint_eq_inf_of_square_zero _ (hilbertKoszulDelta_square m)] at hker
  exact hker.2

private theorem exteriorBladeBasis_mem_degree {m : ℕ} (s : Finset (Fin m)) :
    exteriorBladeBasis m s ∈ ExteriorAlgebra.exteriorPower ℂ s.card (Fin m → ℂ) := by
  change (Pi.basisFun ℂ (Fin m)).ExteriorAlgebra s ∈ _
  rw [ExteriorAlgebra.basis_apply_ofCard _ (s := s) rfl]
  exact (exteriorPower.ιMulti_family ℂ s.card (Pi.basisFun ℂ (Fin m))
    (Set.powersetCard.ofCard (s := s) rfl)).property

private theorem harmonic_positive_test_zero {m : ℕ} (hm : 0 < m)
    (x : HardyKoszulSpace m) (hx : hilbertKoszulDirac m x = 0)
    (a : HardyIndex m) (s : Finset (Fin m)) (hd : 0 < degree a + s.card) :
    inner ℂ ((lp.single 2 a (1 : ℂ) : HardySpace m) ⊗ₜ[ℂ]
      (EuclideanSpace.single s (1 : ℂ) : ExteriorHilbert m)) x = 0 := by
  let y : HardyKoszulSpace m := lp.single 2 a (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single s (1 : ℂ)
  have hstar : (hilbertKoszulDelta m).adjoint x = 0 := dirac_zero_adjoint_zero x hx
  have he : ((degree a : ℂ) + m) • hilbertKoszulDirac m (hilbertKoszulDirac m y) =
      ((degree a : ℂ) + s.card) • y +
        hilbertKoszulDelta m ((hilbertKoszulDelta m).adjoint y) := by
    simpa only [exteriorHilbertEquiv_basis] using
      hilbertKoszulDirac_square_homogeneous_energy hm a (1 : ℂ) s.card
        (exteriorBladeBasis m s) (exteriorBladeBasis_mem_degree s)
  have hD : inner ℂ (hilbertKoszulDirac m (hilbertKoszulDirac m y)) x = 0 := by
    calc
      inner ℂ (hilbertKoszulDirac m (hilbertKoszulDirac m y)) x =
          inner ℂ ((hilbertKoszulDirac m).adjoint (hilbertKoszulDirac m y)) x := by
        rw [hilbertKoszulDirac_adjoint]
      _ = inner ℂ (hilbertKoszulDirac m y) (hilbertKoszulDirac m x) :=
        (hilbertKoszulDirac m).adjoint_inner_left x (hilbertKoszulDirac m y)
      _ = 0 := by rw [hx, inner_zero_right]
  have hδ : inner ℂ (hilbertKoszulDelta m ((hilbertKoszulDelta m).adjoint y)) x = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hstar, inner_zero_right]
  have hpair := congrArg (fun v : HardyKoszulSpace m => inner ℂ v x) he
  have hL := inner_smul_left (𝕜 := ℂ)
    (hilbertKoszulDirac m (hilbertKoszulDirac m y)) x ((degree a : ℂ) + m)
  have hR := inner_smul_left (𝕜 := ℂ) y x ((degree a : ℂ) + s.card)
  have hA := inner_add_left (𝕜 := ℂ) (((degree a : ℂ) + s.card) • y)
    (hilbertKoszulDelta m ((hilbertKoszulDelta m).adjoint y)) x
  rw [hL, hD, hA, hR, hδ, mul_zero, add_zero] at hpair
  have hcast : (degree a : ℂ) + s.card ≠ 0 := by
    exact_mod_cast (ne_of_gt hd)
  have hconj : starRingEnd ℂ ((degree a : ℂ) + s.card) ≠ 0 := by
    simpa only [map_add, map_natCast] using hcast
  exact (mul_eq_zero.mp hpair.symm).resolve_left hconj

/-- Every actual harmonic vector is a scalar multiple of the nonzero constant vacuum. -/
theorem hilbertKoszulDirac_ker_eq_span_vacuum (m : ℕ) :
    (hilbertKoszulDirac m).ker =
      Submodule.span ℂ ({hardyKoszulVacuum m} : Set (HardyKoszulSpace m)) := by
  apply Submodule.ext
  intro x
  constructor
  · intro hx
    change hilbertKoszulDirac m x = 0 at hx
    have htests : ∀ (a : HardyIndex m) (s : Finset (Fin m)), 0 < degree a + s.card →
        inner ℂ ((lp.single 2 a (1 : ℂ) : HardySpace m) ⊗ₜ[ℂ]
          (EuclideanSpace.single s (1 : ℂ) : ExteriorHilbert m)) x = 0 := by
      by_cases hm : 0 < m
      · intro a s hd
        exact harmonic_positive_test_zero hm x hx a s hd
      · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
        subst m
        intro a s hd
        have hs : s.card = 0 := Nat.eq_zero_of_le_zero (by simpa using s.card_le_univ)
        have ha : degree a = 0 := by simp [degree]
        omega
    have h := hardyKoszul_eq_smul_vacuum_of_nonvacuum_inner_eq_zero x htests
    exact Submodule.mem_span_singleton.mpr ⟨_, h.symm⟩
  · intro hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    change hilbertKoszulDirac m (c • hardyKoszulVacuum m) = 0
    rw [map_smul, hilbertKoszulDirac_hardyKoszulVacuum, smul_zero]

end CriticalEmbedding.NewBatch04
