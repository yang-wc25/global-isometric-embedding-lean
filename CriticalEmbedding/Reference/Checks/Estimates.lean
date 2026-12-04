/-
# Isolated phase-one mathematical check

This file checks stated elementary consequences of the pinned manuscript.
It is not imported by the public entry point and does not establish the
reference construction or Theorem 1. The shared DAG is not frozen.
-/

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

namespace CriticalEmbedding.Reference.Phase1Check

theorem stable_height {X V : Type*} [NormedAddCommGroup V]
    (b e : X → V) (same : X → X → Prop) (d : X → X → ℝ) {cb db : ℝ}
    (hcb : 0 < cb) (hdb : 0 < db)
    (hd : ∀ x y, same x y → x ≠ y → 0 < d x y)
    (hchord : ∀ x y, same x y → cb * d x y ≤ ‖b x - b y‖)
    (hsep : ∀ x y, ¬ same x y → db ≤ ‖b x - b y‖)
    (hLip : ∀ x y, same x y → ‖e x - e y‖ ≤ cb / 2 * d x y)
    (hval : ∀ x, ‖e x‖ < db / 3) :
    Function.Injective (fun x => b x + e x) := by
  intro x y h
  change b x + e x = b y + e y at h
  by_contra hxy
  have hdiff : b x - b y = e y - e x := by
    rw [sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm (e y) (b y)] using h
  by_cases hs : same x y
  · have hb := hchord x y hs
    rw [hdiff, norm_sub_rev] at hb
    nlinarith [hLip x y hs, mul_pos hcb (hd x y hs hxy)]
  · have hb := hsep x y hs
    rw [hdiff] at hb
    linarith [norm_sub_le (e y) (e x), hval x, hval y]

theorem endpoint_reserve {l u D e σ η : ℝ}
    (hl : 0 < l) (hD₁ : l ≤ D) (hD₂ : D ≤ u) (hs : 0 < σ)
    (he : |e| ≤ σ * l / 4) (hcap : σ * u ≤ η / 4) (hη : 0 < η) :
    0 < σ * D - e ∧ σ * D - e < η := by
  obtain ⟨he₁, he₂⟩ := abs_le.mp he
  have h₁ := mul_le_mul_of_nonneg_left hD₁ hs.le
  have h₂ := mul_le_mul_of_nonneg_left hD₂ hs.le
  constructor
  · linarith [mul_pos hs hl]
  · linarith

theorem graph_bound {v a b L : ℝ}
    (hv : 0 ≤ v) (h : v ≤ a + L*b) :
    v^2 ≤ (1+L^2)*(a^2+b^2) := by
  have hs := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (hv.trans h) hv)
  nlinarith only [hs, sq_nonneg (L*a-b)]

#print axioms stable_height
#print axioms endpoint_reserve
#print axioms graph_bound
end CriticalEmbedding.Reference.Phase1Check
