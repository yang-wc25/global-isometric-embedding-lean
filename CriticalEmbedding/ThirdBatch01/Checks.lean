module

import CriticalEmbedding.ThirdBatch01.All
import CriticalEmbedding.ThirdBatch01.MatrixChecks
import Mathlib.Analysis.Calculus.ContDiff.Comp

open CriticalEmbedding.ThirdBatch01 Filter
open scoped Topology

-- The parameter derivative need not be injective. Only the mark derivative matters.
example :
    ∃ c : ℝ, 0 < c ∧ ∃ U ∈ 𝓝 (0 : ℝ), ∃ V ∈ 𝓝 (0 : ℝ),
      ∀ a ∈ U, ∀ y ∈ V, ∀ z ∈ V,
        c * ‖y - z‖ ≤ ‖(Prod.snd : ℝ × ℝ → ℝ) (a, y) - Prod.snd (a, z)‖ := by
  apply exists_uniform_vertical_chord_lower (Prod.snd : ℝ × ℝ → ℝ) 0 0 contDiff_snd.contDiffAt
  change Function.Injective (fderiv ℝ (id : ℝ → ℝ) (0 : ℝ))
  rw [fderiv_id]
  exact Function.injective_id

example : ¬ Function.Injective
    (fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) (0, 0)) := by
  intro h
  have heq : ((0, 0) : ℝ × ℝ) = (1, 0) := h (by rw [fderiv_snd]; rfl)
  exact zero_ne_one (congrArg Prod.fst heq)

set_option pp.universes true in
set_option pp.explicit true in
#check @exists_uniform_vertical_chord_lower
set_option pp.universes true in
set_option pp.explicit true in
#check @not_injective_vertical_fderiv_of_coalescing_collisions

#print axioms exists_uniform_vertical_chord_lower
#print axioms not_injective_vertical_fderiv_of_coalescing_collisions
