module

public import CriticalEmbedding.NewBatch10.MvPolynomialEval
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

public section

open scoped BigOperators

namespace CriticalEmbedding.NewBatch10

theorem exists_schwartz_mvPolynomial_eval_mul_hasFDerivAt {ι X : Type*}
    [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : MvPolynomial ι ℂ) (z : ι → X →L[ℝ] ℂ)
    (ψ : SchwartzMap X ℂ) :
    ∃ φ : SchwartzMap X ℂ,
      (∀ x, φ x = MvPolynomial.eval (fun i ↦ z i x) P * ψ x) ∧
      ∀ x, HasFDerivAt (fun y ↦ φ y)
        (MvPolynomial.eval (fun i ↦ z i x) P • fderiv ℝ (fun y ↦ ψ y) x +
          ψ x • (∑ i, MvPolynomial.eval (fun j ↦ z j x) (MvPolynomial.pderiv i P) • z i)) x

    := by
  have hgrowth : Function.HasTemperateGrowth
      (fun y : X ↦ MvPolynomial.eval (fun i ↦ z i y) P) := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      exact Function.HasTemperateGrowth.const c
    | add p q hp hq =>
      simp only [MvPolynomial.eval_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      exact hp.mul (z i).hasTemperateGrowth
  let g : X → ℂ := fun y ↦ MvPolynomial.eval (fun i ↦ z i y) P
  let φ : SchwartzMap X ℂ := SchwartzMap.smulLeftCLM ℂ g ψ
  have hφ (y : X) : φ y = g y * ψ y :=
    (SchwartzMap.smulLeftCLM_apply_apply (g := g) hgrowth ψ y).trans (smul_eq_mul _ _)
  refine ⟨φ, hφ, ?_⟩
  intro x
  have hfun : (fun y ↦ φ y) = (fun y ↦ g y * ψ y) := funext hφ
  have hP := CriticalEmbedding.NewBatch10.hasFDerivAt_mvPolynomial_eval
    P (fun i y ↦ z i y) z x (fun i ↦ (z i).hasFDerivAt)
  rw [hfun]
  exact hP.mul (ψ.differentiableAt (x := x)).hasFDerivAt

end CriticalEmbedding.NewBatch10
