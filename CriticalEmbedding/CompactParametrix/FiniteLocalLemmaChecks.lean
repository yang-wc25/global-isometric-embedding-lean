module

import CriticalEmbedding.CompactParametrix.FiniteLocalLemma
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CriticalEmbedding.CompactParametrix

open MeasureTheory ProbabilityTheory

example {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ι → Set Ω) : 1 ≤ μ.real Set.univ := by
  have h := finite_local_lemma_avoidance μ (∅ : Finset ι) A (fun _ => ∅) 0 0
    (by norm_num) (by norm_num) (by simp) (by simp) (by simp) (by simp)
  convert h using 1 <;> simp

private abbrev Board := Fin 4 × Fin 4

private noncomputable abbrev boardLaw : Measure Board := uniformOn Set.univ

private def badSquares (i : Fin 3) : Finset Board :=
  if i = 0 then Finset.univ.filter (fun z => z.1 = 0)
  else Finset.univ.filter (fun z => z.2 = 0)

private def neighbors (i : Fin 3) : Finset (Fin 3) :=
  if i = 0 then ∅ else if i = 1 then {2} else {1}

private def goodSquares (T : Finset (Fin 3)) : Finset Board :=
  Finset.univ.filter (fun z => ∀ i ∈ T, z ∉ badSquares i)

private theorem goodSquares_set (T : Finset (Fin 3)) :
    (goodSquares T : Set Board) = ⋂ i ∈ T, (badSquares i : Set Board)ᶜ := by
  ext z
  simp [goodSquares]

private theorem boardLaw_finset (s : Finset Board) :
    boardLaw.real (s : Set Board) = (s.card : ℝ) / 16 := by
  rw [measureReal_def, boardLaw, uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div]
  norm_num [Board, Fintype.card_prod, Fintype.card_fin, ENNReal.toReal_natCast]

-- This finite identity includes T = {1, 2} for i = 0. Its two excluded events coincide.
set_option maxRecDepth 8192 in
private theorem board_joint_counts :
    ∀ (i : Fin 3) (T : Finset (Fin 3)), i ∉ T → Disjoint T (neighbors i) →
      (badSquares i ∩ goodSquares T).card * 16 = (badSquares i).card * (goodSquares T).card := by
  decide

example :
    (1 / 8 : ℝ) ≤ boardLaw.real (⋂ i ∈ (Finset.univ : Finset (Fin 3)),
      (badSquares i : Set Board)ᶜ) ∧
    boardLaw.real (⋂ i ∈ (Finset.univ : Finset (Fin 3)), (badSquares i : Set Board)ᶜ) = 9 / 16 := by
  have h := finite_local_lemma_avoidance boardLaw Finset.univ
    (fun i => (badSquares i : Set Board)) neighbors 1 (1 / 2)
    (by norm_num) (by norm_num) (fun i _ => (badSquares i).measurableSet)
    (by decide)
    (by
      intro i _
      have hcard : ∀ j : Fin 3, (badSquares j).card = 4 := by decide
      rw [boardLaw_finset, hcard]
      norm_num)
    (by
      intro i _ T _ hi hd
      have hd' : Disjoint T (neighbors i) :=
        Finset.disjoint_left.mpr (fun _ ha hb => Set.disjoint_left.mp hd ha hb)
      have hc : ((badSquares i ∩ goodSquares T).card : ℝ) * 16 =
          ((badSquares i).card : ℝ) * (goodSquares T).card := by
        exact_mod_cast board_joint_counts i T hi hd'
      rw [← goodSquares_set, ← Finset.coe_inter, boardLaw_finset, boardLaw_finset, boardLaw_finset]
      linarith only [hc])
  constructor
  · calc
      (1 / 8 : ℝ) = (1 - 1 / 2 : ℝ) ^ (Finset.univ : Finset (Fin 3)).card := by norm_num
      _ ≤ _ := h
  · rw [← goodSquares_set, boardLaw_finset]
    have hcount : (goodSquares Finset.univ).card = 9 := by decide
    norm_num [hcount]

#check @finite_local_lemma_avoidance
#print axioms finite_local_lemma_avoidance

end CriticalEmbedding.CompactParametrix
