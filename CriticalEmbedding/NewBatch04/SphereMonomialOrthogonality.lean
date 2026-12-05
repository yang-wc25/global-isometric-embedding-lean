module

public import CriticalEmbedding.NewBatch04.SphereRotations
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The complex monomial Gram matrix for normalized sphere measure. -/

@[expose] public section
noncomputable section

open MeasureTheory Metric
open scoped ComplexConjugate

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

def complexMonomial (a : HardyIndex m) (x : EuclideanSpace ℂ (Fin m)) : ℂ :=
  ∏ i, (x i) ^ a i

@[fun_prop] theorem complexMonomial_continuous (a : HardyIndex m) :
    Continuous (complexMonomial a) := by
  unfold complexMonomial
  fun_prop

theorem complexMonomial_rotate (a : HardyIndex m) (t : Fin m → Circle)
    (x : EuclideanSpace ℂ (Fin m)) :
    complexMonomial a (coordinateRotation t x) =
      (∏ i, (t i : ℂ) ^ a i) * complexMonomial a x := by
  simp only [complexMonomial, coordinateRotation_apply, mul_pow, Finset.prod_mul_distrib]

theorem sphereMonomial_cross_integrable (hm : 0 < m) (a b : HardyIndex m) :
    Integrable (fun u : ComplexUnitSphere m => complexMonomial b u.1 * star (complexMonomial a u.1))
      (complexSphereProbability hm) := by
  have hc : Continuous
      (fun u : ComplexUnitSphere m => complexMonomial b u.1 * star (complexMonomial a u.1)) :=
    ((complexMonomial_continuous b).comp continuous_subtype_val).mul
      ((complexMonomial_continuous a).comp continuous_subtype_val).star
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem single_phase_product (j : Fin m) (ζ : Circle) (a : HardyIndex m) :
    (∏ i, ((if i = j then ζ else 1 : Circle) : ℂ) ^ a i) = (ζ : ℂ) ^ a j := by
  calc
    _ = ∏ i, (if i = j then (ζ : ℂ) ^ a i else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = j <;> simp [hi]
    _ = _ := Fintype.prod_ite_eq' j _

/-- Distinct exponents give genuinely different characters of coordinate rotations. -/
private theorem exists_separating_phase {k l : ℕ} (h : k ≠ l) :
    ∃ ζ : Circle, (ζ : ℂ) ^ k ≠ (ζ : ℂ) ^ l := by
  let n := max k l + 1
  have hn : n ≠ 0 := Nat.succ_ne_zero _
  let z := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn
  refine ⟨⟨z, mem_sphere_zero_iff_norm.mpr (hz.norm'_eq_one hn)⟩, ?_⟩
  exact fun he => h (hz.pow_inj (Nat.lt_succ_of_le (le_max_left _ _))
    (Nat.lt_succ_of_le (le_max_right _ _)) he)

theorem sphereMonomial_orthogonal (hm : 0 < m) {a b : HardyIndex m} (hab : a ≠ b) :
    (∫ u : ComplexUnitSphere m, complexMonomial b u.1 * star (complexMonomial a u.1)
        ∂complexSphereProbability hm) = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by
    by_contra! h
    exact hab (funext h)
  obtain ⟨ζ, hζ⟩ := exists_separating_phase hj
  let t (i : Fin m) : Circle := if i = j then ζ else 1
  let g (u : ComplexUnitSphere m) := complexMonomial b u.1 * star (complexMonomial a u.1)
  let c := (ζ : ℂ) ^ b j * star ((ζ : ℂ) ^ a j)
  have hrot (u : ComplexUnitSphere m) : g (sphereRotation t u) = c * g u := by
    dsimp only [g, c]
    rw [sphereRotation_apply_val, complexMonomial_rotate, complexMonomial_rotate,
      show (∏ i, (t i : ℂ) ^ b i) = _ from single_phase_product j ζ b,
      show (∏ i, (t i : ℂ) ^ a i) = _ from single_phase_product j ζ a, star_mul]
    ring
  have hn : ‖(ζ : ℂ) ^ a j‖ = 1 := by simp [norm_pow]
  have hne : (ζ : ℂ) ^ a j ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  have hc : c ≠ 1 := by
    change (ζ : ℂ) ^ b j * conj ((ζ : ℂ) ^ a j) ≠ 1
    rw [← Complex.inv_eq_conj hn, ← div_eq_mul_inv]
    exact fun h => hζ ((div_eq_one_iff_eq hne).mp h).symm
  let I := ∫ u, g u ∂complexSphereProbability hm
  have hI : I = c * I := calc
    I = ∫ u, g (sphereRotation t u) ∂complexSphereProbability hm :=
      ((sphereRotation_measurePreserving hm t).integral_comp
        (sphereRotation t).measurableEmbedding g).symm
    _ = ∫ u, c * g u ∂complexSphereProbability hm := by simp_rw [hrot]
    _ = _ := integral_const_mul c g
  change I = 0
  have he : (1 - c) * I = 0 := by rw [sub_mul, one_mul, ← hI, sub_self]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hc.symm)

private theorem complexMonomial_mul_star (a : HardyIndex m) (x : EuclideanSpace ℂ (Fin m)) :
    complexMonomial a x * star (complexMonomial a x) = (complexMonomialSq a x : ℂ) := by
  calc
    _ = ((‖complexMonomial a x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact Complex.mul_conj' _
    _ = _ := by
      apply congrArg Complex.ofReal
      simp only [complexMonomial, complexMonomialSq, norm_prod, norm_pow, ← Finset.prod_pow,
        ← pow_mul, Nat.mul_comm _ 2]

theorem sphereMonomial_gram (hm : 0 < m) (a b : HardyIndex m) :
    (∫ u : ComplexUnitSphere m, complexMonomial b u.1 * star (complexMonomial a u.1)
        ∂complexSphereProbability hm) =
      if a = b then ((hardyMonomialNorm a ^ 2 : ℝ) : ℂ) else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    simp only [ite_true, complexMonomial_mul_star, integral_complex_ofReal,
      sphereProbabilityMonomialMoment hm a]
  · rw [ite_eq_right hab, sphereMonomial_orthogonal hm hab]

end CriticalEmbedding.NewBatch04
