import CriticalEmbedding.NewBatch10.FlatJetImage

example (f : (Fin 3 → ℝ) → (Fin 2 → ℝ)) (hf : ContDiff ℝ 2 f) :
    MeasureTheory.volume (f '' {x | fderiv ℝ f x = 0}) = 0 := by
  apply CriticalEmbedding.NewBatch10.volume_image_eq_zero_of_iteratedFDeriv_eq_zero (k := 1)
  · intro x _
    exact hf.contDiffAt
  · intro x hx j hj₁ hj₂
    change fderiv ℝ f x = 0 at hx
    have hj : j = 1 := Nat.le_antisymm hj₂ hj₁
    subst j
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_one, hx, norm_zero]
  · calc
      Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
      _ < (1 + 1) * 2 := by decide

example (f : (Fin 2 → ℝ) → (Fin 1 → ℝ)) (hf : ContDiff ℝ 3 f) :
    MeasureTheory.volume
      (f '' {x | fderiv ℝ f x = 0 ∧ iteratedFDeriv ℝ 2 f x = 0}) = 0 := by
  apply CriticalEmbedding.NewBatch10.volume_image_eq_zero_of_iteratedFDeriv_eq_zero (k := 2)
  · intro x _
    exact hf.contDiffAt
  · intro x hx j hj₁ hj₂
    change fderiv ℝ f x = 0 ∧ iteratedFDeriv ℝ 2 f x = 0 at hx
    by_cases hj : j = 1
    · subst j
      apply norm_eq_zero.mp
      rw [norm_iteratedFDeriv_one, hx.1, norm_zero]
    · have hj' : j = 2 := Nat.le_antisymm hj₂ (Nat.succ_le_of_lt (lt_of_le_of_ne hj₁ (Ne.symm hj)))
      subst j
      exact hx.2
  · calc
      Module.finrank ℝ (Fin 2 → ℝ) = 2 := Module.finrank_fin_fun ℝ
      _ < (2 + 1) * 1 := by decide
