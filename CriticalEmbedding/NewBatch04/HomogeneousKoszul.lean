module

public import CriticalEmbedding.NewBatch04.PolynomialKoszul
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Span.Basic

/-! Actual positive total-degree primitives in the polynomial Koszul complex.
This is the algebraic exactness step at manuscript lines 1753–1759. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

open scoped TensorProduct
open MvPolynomial

variable {m : ℕ}

/-- The span of the actual monomial–blade tensors of total degree `d`. -/
def polynomialKoszulHomogeneous (m d : ℕ) : Submodule ℂ (PolynomialKoszulSpace m) :=
  Submodule.span ℂ {x | ∃ (α : Fin m →₀ ℕ) (c : ℂ) (I : List (Fin m)),
    (α.sum fun _ a => a) + I.length = d ∧
      x = monomial α c ⊗ₜ[ℂ] coordinateBlade m I}

theorem monomial_coordinateBlade_mem_homogeneous (α : Fin m →₀ ℕ)
    (c : ℂ) (I : List (Fin m)) :
    monomial α c ⊗ₜ[ℂ] coordinateBlade m I ∈
      polynomialKoszulHomogeneous m ((α.sum fun _ a => a) + I.length) :=
  Submodule.subset_span ⟨α, c, I, rfl, rfl⟩

/-- The proved homotopy identity extends to the whole actual homogeneous span. -/
theorem polynomialKoszul_homotopy_homogeneous {d : ℕ} {x : PolynomialKoszulSpace m}
    (hx : x ∈ polynomialKoszulHomogeneous m d) :
    ((polynomialKoszulDelta m).comp (polynomialKoszulHomotopy m) +
      (polynomialKoszulHomotopy m).comp (polynomialKoszulDelta m)) x = (d : ℂ) • x := by
  let A := (polynomialKoszulDelta m).comp (polynomialKoszulHomotopy m) +
    (polynomialKoszulHomotopy m).comp (polynomialKoszulDelta m)
  have hle : polynomialKoszulHomogeneous m d ≤
      LinearMap.eqLocus A ((d : ℂ) • LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro x ⟨α, c, I, hd, rfl⟩
    change A (monomial α c ⊗ₜ[ℂ] coordinateBlade m I) =
      (d : ℂ) • (monomial α c ⊗ₜ[ℂ] coordinateBlade m I)
    simpa only [A, ← Nat.cast_add, hd] using
      polynomialKoszul_homotopy_coordinateBlade α c I
  exact hle hx

private theorem exponent_sum_sub_single_add (α : Fin m →₀ ℕ) (j : Fin m)
    (hj : α j ≠ 0) :
    ((α - Finsupp.single j 1).sum fun _ a => a) + 1 = α.sum fun _ a => a := by
  have h := congrArg (Finsupp.degree : (Fin m →₀ ℕ) → ℕ)
    (Finsupp.sub_add_single_one_cancel hj)
  rw [map_add, Finsupp.degree_single] at h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),
    Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simpa only [Finsupp.degree_eq_sum] using h

theorem polynomialKoszulHomotopy_mem_homogeneous {d : ℕ} {x : PolynomialKoszulSpace m}
    (hx : x ∈ polynomialKoszulHomogeneous m d) :
    polynomialKoszulHomotopy m x ∈ polynomialKoszulHomogeneous m d := by
  classical
  change x ∈ Submodule.span ℂ _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α, c, I, hd, rfl⟩
    rw [polynomialKoszulHomotopy_tmul]
    apply Submodule.sum_mem
    intro j _
    rw [pderiv_monomial]
    by_cases hj : α j = 0
    · simp [hj]
    · have hdeg : ((α - Finsupp.single j 1).sum fun _ a => a) + (j :: I).length = d := by
        have he := exponent_sum_sub_single_add α j hj
        simp only [List.length_cons]
        omega
      change monomial (α - Finsupp.single j 1) (c * (α j : ℂ)) ⊗ₜ[ℂ]
        coordinateBlade m (j :: I) ∈ polynomialKoszulHomogeneous m d
      exact Submodule.subset_span ⟨α - Finsupp.single j 1, c * (α j : ℂ),
        j :: I, hdeg, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

/-- For positive total degree, a closed tensor has this explicit primitive. -/
theorem polynomialKoszulDelta_normalizedHomotopy {d : ℕ} (hd : 0 < d)
    {x : PolynomialKoszulSpace m} (hx : x ∈ polynomialKoszulHomogeneous m d)
    (hclosed : polynomialKoszulDelta m x = 0) :
    polynomialKoszulDelta m ((d : ℂ)⁻¹ • polynomialKoszulHomotopy m x) = x := by
  have h := polynomialKoszul_homotopy_homogeneous hx
  simp only [LinearMap.add_apply, LinearMap.comp_apply, hclosed, map_zero, add_zero] at h
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  rw [map_smul, h, smul_smul, inv_mul_cancel₀ hdC, one_smul]

/-- Exactness is proved within the same actual homogeneous submodule. -/
theorem polynomialKoszul_closed_exact_homogeneous {d : ℕ} (hd : 0 < d)
    {x : PolynomialKoszulSpace m} (hx : x ∈ polynomialKoszulHomogeneous m d)
    (hclosed : polynomialKoszulDelta m x = 0) :
    ∃ y ∈ polynomialKoszulHomogeneous m d, polynomialKoszulDelta m y = x := by
  refine ⟨(d : ℂ)⁻¹ • polynomialKoszulHomotopy m x, ?_,
    polynomialKoszulDelta_normalizedHomotopy hd hx hclosed⟩
  exact Submodule.smul_mem _ _ (polynomialKoszulHomotopy_mem_homogeneous hx)

end CriticalEmbedding.NewBatch04
