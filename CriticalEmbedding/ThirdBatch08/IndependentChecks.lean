module

import CriticalEmbedding.ThirdBatch08.DiophantineBadSet
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic.NormNum

open Set MeasureTheory
open scoped ENNReal

namespace CriticalEmbedding.ThirdBatch08

example (R : ℕ) : boundedRatioBadSet R 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro r ⟨_, j, _, i, hi⟩
  rw [zero_div] at hi
  exact (not_lt_of_ge (abs_nonneg _)) hi

example {ε : ℝ} (hε : 0 < ε) : boundedRatioBadSet 0 ε = {0} := by
  ext r
  constructor
  · intro h
    have hlo : 0 ≤ r := by simpa using h.1.1
    have hhi : r ≤ 0 := by simpa using h.1.2
    exact le_antisymm hhi hlo
  · rintro (rfl : r = 0)
    refine ⟨⟨by norm_num, by norm_num⟩, 1, by decide, 0, ?_⟩
    simpa using hε

example : -(1 / 2 : ℝ) ∈ boundedRatioBadSet 1 (1 / 10) := by
  refine ⟨⟨by norm_num, by norm_num⟩, 2, by decide, -1, ?_⟩
  norm_num [abs_of_nonpos]

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ρ : Ω → ℝ) (hρ : Measurable ρ)
    (K : ℝ≥0∞) (hmap : μ.map ρ ≤ K • (volume : Measure ℝ))
    (R : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    μ (ρ ⁻¹' boundedRatioBadSet R ε) ≤
      K * ENNReal.ofReal (4 * (2 * (R : ℝ) + 3) * ε) := by
  rw [← Measure.map_apply hρ (measurableSet_boundedRatioBadSet R ε)]
  calc
    _ ≤ (K • (volume : Measure ℝ)) (boundedRatioBadSet R ε) := hmap _
    _ = K * volume (boundedRatioBadSet R ε) := by rw [Measure.smul_apply, smul_eq_mul]
    _ ≤ _ := mul_le_mul_right (volume_boundedRatioBadSet_le R h0 h1) K

-- The size bound selects one positive ratio for every denominator simultaneously.
example : ∃ r ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ j : ℕ, 0 < j → ∀ i : ℤ,
    (1 / 100 : ℝ) / (j : ℝ)^2 ≤ |(j : ℝ) * r - (i : ℝ)| := by
  have hvol := volume_boundedRatioBadSet_le 1 (ε := 1 / 100) (by norm_num) (by norm_num)
  have hnot : ¬ Set.Icc (1 / 2 : ℝ) 1 ⊆ boundedRatioBadSet 1 (1 / 100) := by
    intro hsub
    have hle := (measure_mono (μ := volume) hsub).trans hvol
    rw [Real.volume_Icc] at hle
    have hlt : ENNReal.ofReal (4 * (2 * ((1 : ℕ) : ℝ) + 3) * (1 / 100)) <
        ENNReal.ofReal (1 - (1 / 2 : ℝ)) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    exact (not_lt_of_ge hle) hlt
  obtain ⟨r, hr, hgood⟩ := Set.not_subset.mp hnot
  refine ⟨r, hr, fun j hj i => le_of_not_gt fun hfail => ?_⟩
  exact hgood ⟨⟨(by norm_num : -((1 : ℕ) : ℝ) ≤ 1 / 2).trans hr.1, by simpa using hr.2⟩,
    j, hj, i, hfail⟩

#print axioms boundedRatioBadSet
#print axioms measurableSet_boundedRatioBadSet
#print axioms volume_boundedRatioBadSet_le

end CriticalEmbedding.ThirdBatch08
