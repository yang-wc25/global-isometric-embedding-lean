import Mathlib.Analysis.Fourier.AddCircleMulti
import CriticalEmbedding.Installation.TerminalHaar

/-! # Fourier monomials on the physical angle torus -/

noncomputable section

open scoped BigOperators

namespace CriticalEmbedding.NewBatch05

/-- Under the period-one to radian rescaling, a Fourier monomial evaluates to
the complex unit circle character of the same integer row of physical angles. -/
theorem mFourier_eq_physical_integer_character (P : Type*) [Fintype P] :
    let e : UnitAddCircle ≃ₜ Real.Angle :=
      AddCircle.homeomorphAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero (by positivity)
    let angle : UnitAddTorus P ≃ₜ CriticalEmbedding.Installation.TerminalHaar.AngularTorus P :=
      Homeomorph.piCongrRight (fun _ : P => e)
    ∀ (n : P → ℤ) (u : UnitAddTorus P),
      UnitAddTorus.mFourier n u =
        (((CriticalEmbedding.Coefficients.Continuation.integerRowCharacter n (angle u) :
          Real.Angle).toCircle) : ℂ) := by
  classical
  let e : UnitAddCircle ≃ₜ Real.Angle :=
    AddCircle.homeomorphAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero (by positivity)
  have circle_rescale (x : UnitAddCircle) : (e x).toCircle = AddCircle.toCircle x :=
    AddCircle.homeomorphCircle_apply (T := (1 : ℝ)) one_ne_zero x
  have rescale_zsmul (k : ℤ) (x : UnitAddCircle) : e (k • x) = k • e x :=
    map_zsmul (AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero (by positivity)) k x
  have circle_sum (v : P → Real.Angle) (s : Finset P) :
      (((∑ i ∈ s, v i).toCircle) : ℂ) = ∏ i ∈ s, ((v i).toCircle : ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, Real.Angle.toCircle_add, Circle.coe_mul, ih]
  change ∀ (n : P → ℤ) (u : UnitAddTorus P), (∏ i, fourier (n i) (u i)) =
    (((CriticalEmbedding.Coefficients.Continuation.integerRowCharacter n (fun i => e (u i)) :
      Real.Angle).toCircle) : ℂ)
  intro n u
  rw [CriticalEmbedding.Coefficients.Continuation.integerRowCharacter_apply, circle_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [fourier_apply, ← circle_rescale, rescale_zsmul]

#print axioms mFourier_eq_physical_integer_character

end CriticalEmbedding.NewBatch05
