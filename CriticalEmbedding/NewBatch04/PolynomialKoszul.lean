module

public import CriticalEmbedding.NewBatch04.ExteriorNumber
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-! The algebraic Koszul differential and polynomial contracting homotopy in lines 1740–1759. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

open scoped TensorProduct
open MvPolynomial

abbrev KoszulPolynomial (m : ℕ) := MvPolynomial (Fin m) ℂ
abbrev PolynomialKoszulSpace (m : ℕ) := KoszulPolynomial m ⊗[ℂ] ExteriorFiber m

variable {m : ℕ}

/-- Actual multiplication by each coordinate, paired with contraction of the exterior factor. -/
def polynomialKoszulDelta (m : ℕ) : Module.End ℂ (PolynomialKoszulSpace m) :=
  ∑ i : Fin m, TensorProduct.map (LinearMap.mulLeft ℂ (X i)) (exteriorContract i)

/-- Polynomial partial differentiation paired with exterior multiplication. -/
def polynomialKoszulHomotopy (m : ℕ) : Module.End ℂ (PolynomialKoszulSpace m) :=
  ∑ i : Fin m, TensorProduct.map (pderiv i).toLinearMap (exteriorCreate i)

theorem polynomialKoszulDelta_tmul (p : KoszulPolynomial m) (ω : ExteriorFiber m) :
    polynomialKoszulDelta m (p ⊗ₜ[ℂ] ω) = ∑ i, (X i * p) ⊗ₜ[ℂ] exteriorContract i ω := by
  simp [polynomialKoszulDelta, LinearMap.sum_apply]

theorem polynomialKoszulHomotopy_tmul (p : KoszulPolynomial m) (ω : ExteriorFiber m) :
    polynomialKoszulHomotopy m (p ⊗ₜ[ℂ] ω) = ∑ i, pderiv i p ⊗ₜ[ℂ] exteriorCreate i ω := by
  simp [polynomialKoszulHomotopy, LinearMap.sum_apply]

/-- The square vanishes on the entire algebraic tensor product. -/
theorem polynomialKoszulDelta_square (m : ℕ) :
    (polynomialKoszulDelta m).comp (polynomialKoszulDelta m) = 0 := by
  apply TensorProduct.ext'
  intro p ω
  simp only [LinearMap.comp_apply, polynomialKoszulDelta_tmul, map_sum, LinearMap.zero_apply]
  let term (i j : Fin m) :=
    (X j * (X i * p)) ⊗ₜ[ℂ] exteriorContract j (exteriorContract i ω)
  change (∑ i, ∑ j, term i j) = 0
  have swap (i j : Fin m) : term i j = -term j i := by
    change _ ⊗ₜ[ℂ] _ = -(_ ⊗ₜ[ℂ] _)
    rw [exteriorContract_anticommute j i, TensorProduct.tmul_neg, mul_left_comm (X j) (X i)]
  have hs : (∑ i, ∑ j, term i j) = -(∑ i, ∑ j, term i j) := by
    calc
      (∑ i, ∑ j, term i j) = ∑ i, ∑ j, -term j i := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl fun j _ => swap i j
      _ = -(∑ i, ∑ j, term i j) := by
        simp only [Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
  have hzero : (2 : ℂ) • (∑ i, ∑ j, term i j) = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact hs
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

private theorem polynomialKoszul_pair (i j : Fin m) (p : KoszulPolynomial m) (ω : ExteriorFiber m) :
    (X j * pderiv i p) ⊗ₜ[ℂ] exteriorContract j (exteriorCreate i ω) +
      pderiv i (X j * p) ⊗ₜ[ℂ] exteriorCreate i (exteriorContract j ω) =
      if i = j then (X i * pderiv i p) ⊗ₜ[ℂ] ω +
        p ⊗ₜ[ℂ] exteriorCreate i (exteriorContract i ω) else 0 := by
  have h := exteriorContract_create j i ω
  rw [(pderiv i).leibniz, smul_eq_mul, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl] at h ⊢
    rw [MvPolynomial.pderiv_X_self, mul_one, TensorProduct.add_tmul,
      ← add_assoc, ← TensorProduct.tmul_add, h]
  · rw [ite_eq_right (Ne.symm hij)] at h
    rw [ite_eq_right hij, pderiv_X_of_ne (Ne.symm hij), mul_zero, add_zero,
      ← TensorProduct.tmul_add, h, TensorProduct.tmul_zero]

/-- The anticommutator on a pure tensor is the polynomial Euler operator plus the
exterior number operator. Both terms are evaluated on the original two factors. -/
theorem polynomialKoszul_anticommutator_tmul (p : KoszulPolynomial m) (ω : ExteriorFiber m) :
    ((polynomialKoszulDelta m).comp (polynomialKoszulHomotopy m) +
      (polynomialKoszulHomotopy m).comp (polynomialKoszulDelta m)) (p ⊗ₜ[ℂ] ω) =
      (∑ i, X i * pderiv i p) ⊗ₜ[ℂ] ω + p ⊗ₜ[ℂ] exteriorNumber m ω := by
  simp only [LinearMap.add_apply, LinearMap.comp_apply, polynomialKoszulDelta_tmul,
    polynomialKoszulHomotopy_tmul, map_sum]
  rw [Finset.sum_comm (f := fun j i : Fin m =>
    pderiv i (X j * p) ⊗ₜ[ℂ] exteriorCreate i (exteriorContract j ω))]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, polynomialKoszul_pair]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_add_distrib, TensorProduct.sum_tmul, exteriorNumber_apply, TensorProduct.tmul_sum]

theorem polynomial_euler_monomial (α : Fin m →₀ ℕ) (c : ℂ) :
    (∑ i, X i * pderiv i (monomial α c)) =
      ((α.sum fun _ a => a : ℕ) : ℂ) • monomial α c := by
  simp only [X_mul_pderiv_monomial]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Nat.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => (Nat.cast_smul_eq_nsmul ℂ (α i) (monomial α c)).symm

/-- The exact polynomial homotopy identity on an arbitrary monomial and coordinate blade.
This includes repeated coordinates, constants, an empty blade, and zero variables. -/
theorem polynomialKoszul_homotopy_coordinateBlade (α : Fin m →₀ ℕ) (c : ℂ) (I : List (Fin m)) :
    ((polynomialKoszulDelta m).comp (polynomialKoszulHomotopy m) +
      (polynomialKoszulHomotopy m).comp (polynomialKoszulDelta m))
      (monomial α c ⊗ₜ[ℂ] coordinateBlade m I) =
      (((α.sum fun _ a => a : ℕ) : ℂ) + (I.length : ℂ)) •
        (monomial α c ⊗ₜ[ℂ] coordinateBlade m I) := by
  rw [polynomialKoszul_anticommutator_tmul, polynomial_euler_monomial,
    exteriorNumber_coordinateBlade, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul]

end CriticalEmbedding.NewBatch04
