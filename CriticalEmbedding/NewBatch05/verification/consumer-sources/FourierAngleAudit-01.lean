import CriticalEmbedding.NewBatch05.FourierAngleBridge

open CriticalEmbedding.NewBatch05
open CriticalEmbedding.Coefficients.Continuation

example (P : Type*) [Fintype P] :
    let e : UnitAddCircle ≃ₜ Real.Angle :=
      AddCircle.homeomorphAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero (by positivity)
    let angle : UnitAddTorus P ≃ₜ CriticalEmbedding.Installation.TerminalHaar.AngularTorus P :=
      Homeomorph.piCongrRight (fun _ : P => e)
    ∀ (n : P → ℤ) (u : UnitAddTorus P),
      UnitAddTorus.mFourier n u = (((integerRowCharacter n (angle u) : Real.Angle).toCircle) : ℂ) :=
  mFourier_eq_physical_integer_character P

example (u : UnitAddTorus (Fin 0)) :
    UnitAddTorus.mFourier (fun _ => (0 : ℤ)) u = 1 := by
  rw [mFourier_eq_physical_integer_character (Fin 0) (fun _ => (0 : ℤ)) u]
  simp [integerRowCharacter_apply]

#check @mFourier_eq_physical_integer_character
#print axioms mFourier_eq_physical_integer_character
