module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace CriticalEmbedding.NewBatch10

open scoped BigOperators

/-- Real Fréchet differentiation of a fixed polynomial along complex-valued coordinates. -/
theorem hasFDerivAt_mvPolynomial_eval {ι X : Type*}
    [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : MvPolynomial ι ℂ) (z : ι → X → ℂ)
    (z' : ι → X →L[ℝ] ℂ) (x : X)
    (hz : ∀ i, HasFDerivAt (z i) (z' i) x) :
    HasFDerivAt (fun y ↦ MvPolynomial.eval (fun i ↦ z i y) P)
      (∑ i, MvPolynomial.eval (fun j ↦ z j x) (MvPolynomial.pderiv i P) • z' i) x
    := by
  classical
  have hzero (L : X →L[ℝ] ℂ) : (0 : ℂ) • L = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change (0 : ℂ) * L v = 0
    exact zero_mul _
  have hadd (a b : ℂ) (L : X →L[ℝ] ℂ) : (a + b) • L = a • L + b • L := by
    apply ContinuousLinearMap.ext
    intro v
    change (a + b) * L v = a * L v + b * L v
    exact add_mul _ _ _
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, hzero,
      Finset.sum_const_zero]
    exact hasFDerivAt_const (𝕜 := ℝ) a x
  | add P Q hP hQ =>
    simp only [map_add, hadd, Finset.sum_add_distrib]
    exact hP.add hQ
  | mul_X P j hP =>
    let e : MvPolynomial ι ℂ →+* ℂ := MvPolynomial.eval (fun i ↦ z i x)
    have hvariable :
        (∑ i, (e P * e (MvPolynomial.pderiv i (MvPolynomial.X j))) • z' i) =
          e P • z' j := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · rw [MvPolynomial.pderiv_X_self, map_one, mul_one]
      · intro i _ hij
        rw [MvPolynomial.pderiv_X_of_ne hij.symm, map_zero, mul_zero, hzero]
    have hpolynomial :
        (∑ i, (e (MvPolynomial.pderiv i P) * z j x) • z' i) =
          z j x • (∑ i, e (MvPolynomial.pderiv i P) • z' i) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm (e (MvPolynomial.pderiv i P)) (z j x), mul_smul]
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_mul, map_add, hadd,
      Finset.sum_add_distrib]
    rw [hpolynomial, hvariable, add_comm]
    exact hP.mul (hz j)

#print axioms hasFDerivAt_mvPolynomial_eval

end CriticalEmbedding.NewBatch10
