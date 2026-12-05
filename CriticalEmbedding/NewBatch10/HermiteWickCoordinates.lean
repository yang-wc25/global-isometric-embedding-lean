module

public import CriticalEmbedding.Correction.Phase1.HermiteTensorSpan
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Wick coordinates on the polynomial module

The formal monomial with occupation `a` represents the unnormalized product
of creators applied to the vacuum. In physical polynomial coordinates this
is the normalized tensor Hermite mode scaled by the product of the square
roots of the component factorials. The change of basis preserves each
total-degree cutoff.
-/

public section
noncomputable section

namespace CriticalEmbedding.NewBatch10

open CriticalEmbedding.Correction.Phase1 MvPolynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

private theorem factorialProduct_ne_zero (a : ι → ℕ) :
    (∏ j, hermiteFactorialNormalizer (a j)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  have h : (0 : ℝ) < (a j).factorial := by exact_mod_cast Nat.factorial_pos (a j)
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'

private def factorialProductUnit (a : ι → ℕ) : ℂˣ :=
  Units.mk0 (∏ j, hermiteFactorialNormalizer (a j)) (factorialProduct_ne_zero a)

private def normalizedTensorBasis : Module.Basis (ι → ℕ) ℂ (MvPolynomial ι ℂ) :=
  Module.Basis.mk tensorHermiteMode_linearIndependent (by
    intro P _
    have hP : P ∈ restrictTotalDegree ι ℂ P.totalDegree :=
      (mem_restrictTotalDegree ι P.totalDegree P).2 le_rfl
    rw [← tensorHermiteMode_span_totalDegree] at hP
    exact Submodule.span_mono (Set.image_subset_range _ _) hP)

/-- The linear equivalence taking symbolic monomials to the corresponding
unnormalized products of Hermite creation operators on the vacuum. -/
def hermiteWickEquiv : MvPolynomial ι ℂ ≃ₗ[ℂ] MvPolynomial ι ℂ :=
  (basisMonomials ι ℂ).equiv (normalizedTensorBasis.unitsSMul factorialProductUnit)
    Finsupp.equivFunOnFinite

theorem hermiteWickEquiv_monomial (a : ι →₀ ℕ) :
    hermiteWickEquiv (ι := ι) (monomial a (1 : ℂ)) =
      (∏ j, hermiteFactorialNormalizer (a j)) • tensorHermiteMode (fun j ↦ a j) := by
  change hermiteWickEquiv (basisMonomials ι ℂ a) = _
  rw [hermiteWickEquiv, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply]
  change (∏ j, hermiteFactorialNormalizer (a j)) • normalizedTensorBasis (fun j ↦ a j) = _
  rw [normalizedTensorBasis, Module.Basis.mk_apply]

/-- Wick coordinates preserve membership in every cumulative total-degree
cutoff in both directions, including the constant vacuum in zero variables. -/
theorem hermiteWickEquiv_mem_restrictTotalDegree_iff (D : ℕ) (P : MvPolynomial ι ℂ) :
    hermiteWickEquiv (ι := ι) P ∈ restrictTotalDegree ι ℂ D ↔
      P ∈ restrictTotalDegree ι ℂ D := by
  let T := restrictTotalDegree ι ℂ D
  let W := hermiteWickEquiv (ι := ι)
  have degree_sum (a : ι →₀ ℕ) : (a.sum fun _ n ↦ n) = ∑ j, a j :=
    Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
  have hmon : T = Submodule.span ℂ ((fun a : ι →₀ ℕ ↦ monomial a (1 : ℂ)) ''
      {a | (a.sum fun _ n ↦ n) ≤ D}) := restrictSupport_eq_span ℂ _
  have hherm : Submodule.span ℂ (tensorHermiteMode (ι := ι) ''
      {a | ∑ j, a j ≤ D}) = T := tensorHermiteMode_span_totalDegree D
  have hmap : T.map W.toLinearMap = T := by
    apply le_antisymm
    · apply (congrArg (fun S : Submodule ℂ (MvPolynomial ι ℂ) ↦ S.map W.toLinearMap) hmon).le.trans
      apply (Submodule.map_span_le _ _ _).2
      rintro _ ⟨a, ha, rfl⟩
      change hermiteWickEquiv (monomial a (1 : ℂ)) ∈ T
      rw [hermiteWickEquiv_monomial]
      apply T.smul_mem
      rw [← hherm]
      exact Submodule.subset_span ⟨fun j ↦ a j, (degree_sum a).symm.trans_le ha, rfl⟩
    · apply hherm.ge.trans
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      let d : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm a
      have hd : (d.sum fun _ n ↦ n) ≤ D := (degree_sum d).trans_le ha
      have hm : monomial d (1 : ℂ) ∈ T := by
        rw [hmon]
        exact Submodule.subset_span ⟨d, hd, rfl⟩
      have hw : hermiteWickEquiv (monomial d (1 : ℂ)) ∈ T.map W.toLinearMap :=
        ⟨_, hm, rfl⟩
      rw [hermiteWickEquiv_monomial] at hw
      exact ((T.map W.toLinearMap).smul_mem_iff (factorialProduct_ne_zero a)).mp hw
  calc
    W P ∈ T ↔ W P ∈ T.map W.toLinearMap := by rw [hmap]
    _ ↔ P ∈ T := by rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

#print axioms hermiteWickEquiv
#print axioms hermiteWickEquiv_monomial
#print axioms hermiteWickEquiv_mem_restrictTotalDegree_iff

end CriticalEmbedding.NewBatch10

