module

import CriticalEmbedding.CompactParametrix.FiniteLocalLemmaIncidence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

namespace CriticalEmbedding.CompactParametrix

open MeasureTheory ProbabilityTheory

private abbrev Board := Fin 2 → Fin 8

private abbrev dieLaw : Measure (Fin 8) := uniformOn Set.univ

private abbrev boardLaw : Measure Board := Measure.pi fun _ : Fin 2 => dieLaw

private def coord (i : Fin 3) : Fin 2 := if i = 0 then 0 else 1

private def event (i : Fin 3) : Set Board := Function.eval (coord i) ⁻¹' {0}

private def good (S : Finset (Fin 3)) : Set Board := ⋂ i ∈ S, (event i)ᶜ

private def support (i : Fin 3) : Finset (Fin 2) := {coord i}

private def incidence (a : Fin 2) : Finset (Fin 3) := if a = 0 then {0} else {1, 2}

private abbrev atom (a : Fin 2) : MeasurableSpace Board :=
  (inferInstance : MeasurableSpace (Fin 8)).comap (Function.eval a)

private theorem atom_le (a : Fin 2) : atom a ≤ (inferInstance : MeasurableSpace Board) :=
  (measurable_pi_apply (X := fun _ : Fin 2 => Fin 8) a).comap_le

private theorem independent_atoms : iIndep atom boardLaw := by
  have h := iIndepFun_pi (μ := fun _ : Fin 2 => dieLaw) (X := fun _ => id)
    (fun _ => aemeasurable_id)
  exact h.iIndep

private theorem event_supported (i : Fin 3) :
    MeasurableSet[⨆ a ∈ (support i : Set (Fin 2)), atom a] (event i) := by
  have h : MeasurableSet[atom (coord i)] (event i) :=
    ⟨{0}, measurableSet_singleton 0, rfl⟩
  have hle : atom (coord i) ≤ ⨆ a ∈ (support i : Set (Fin 2)), atom a :=
    le_iSup₂ (f := fun (a : Fin 2) (_ : a ∈ (support i : Set (Fin 2))) => atom a)
      (coord i) (show coord i ∈ (support i : Set (Fin 2)) from Finset.mem_singleton_self _)
  exact hle _ h

private theorem die_zero_mass : dieLaw.real {0} = 1 / 8 := by
  rw [measureReal_def, dieLaw, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div]
  norm_num

private theorem event_mass (i : Fin 3) : boardLaw.real (event i) = 1 / 8 := by
  have h := measurePreserving_eval (fun _ : Fin 2 => dieLaw) (coord i)
  exact (h.measureReal_preimage (measurableSet_singleton (0 : Fin 8)).nullMeasurableSet).trans
    die_zero_mass

private theorem good_mass : boardLaw.real (good Finset.univ) = 49 / 64 := by
  have hset : good Finset.univ =
      Set.pi Set.univ (fun _ : Fin 2 => ({0} : Set (Fin 8))ᶜ) := by
    ext z
    constructor
    · intro hz
      have h0 : z 0 ≠ 0 := Set.mem_iInter₂.mp hz (0 : Fin 3) (Finset.mem_univ _)
      have h1 : z 1 ≠ 0 := Set.mem_iInter₂.mp hz (1 : Fin 3) (Finset.mem_univ _)
      exact Set.mem_univ_pi.mpr (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
    · intro hz
      exact Set.mem_iInter₂.mpr (fun i _ => Set.mem_univ_pi.mp hz (coord i))
  have hnonzero : dieLaw.real ({0} : Set (Fin 8))ᶜ = 7 / 8 := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _), die_zero_mass]
    norm_num
  rw [hset, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow]
  change (dieLaw.real ({0} : Set (Fin 8))ᶜ) ^ 2 = 49 / 64
  norm_num [hnonzero]

private theorem threshold :
    Real.exp 1 * (1 / 8) * (((1 * 1 : ℕ) : ℝ) + 1) < 1 := by
  have hnorm := Real.norm_exp_sub_one_sub_id_le (x := 1) (by norm_num)
  have hupper : |Real.exp 1 - 1 - 1| ≤ 1 := by
    simpa only [Real.norm_eq_abs, abs_one, one_pow] using hnorm
  norm_num
  linarith [(abs_le.mp hupper).2]

-- Labels 1 and 2 test the same outcome of the second independent coordinate.
example : Real.exp (-3 / 2) ≤ boardLaw.real (good Finset.univ) ∧
    boardLaw.real (good Finset.univ) = 49 / 64 ∧ event 1 = event 2 ∧
    boardLaw.real (event 1 ∩ event 2) ≠ boardLaw.real (event 1) * boardLaw.real (event 2) := by
  have h := finite_local_lemma_avoidance_of_coordinate_incidence boardLaw atom atom_le
    independent_atoms Finset.univ event support incidence 1 1 (1 / 8)
    (fun i _ => event_supported i) (by decide) (by decide) (fun i _ => (event_mass i).le)
    threshold
  refine ⟨?_, good_mass, rfl, ?_⟩
  · convert h using 1 <;> norm_num [good]
  · change boardLaw.real (event 2 ∩ event 2) ≠ boardLaw.real (event 2) * boardLaw.real (event 2)
    rw [Set.inter_self, event_mass]
    norm_num

-- The possible-incidence menu may include a label outside the active family.
example : Real.exp (-1 / 2) ≤ boardLaw.real (good {0}) := by
  have h := finite_local_lemma_avoidance_of_coordinate_incidence boardLaw atom atom_le
    independent_atoms {0} event support (fun _ => {0, 1}) 1 1 (1 / 8)
    (fun i _ => event_supported i) (by decide) (by decide) (fun i _ => (event_mass i).le)
    threshold
  convert h using 1 <;> norm_num [good]

-- An empty family permits a negative p, no used coordinates and empty incidence lists.
example : 1 ≤ boardLaw.real Set.univ := by
  have h := finite_local_lemma_avoidance_of_coordinate_incidence boardLaw atom atom_le
    independent_atoms (∅ : Finset (Fin 3)) event (fun _ => ∅) (fun _ => ∅) 0 0 (-1)
    (by simp) (by simp) (by simp) (by simp) (by norm_num; linarith [Real.exp_pos 1])
  convert h using 1 <;> simp

#check @finite_local_lemma_avoidance_of_coordinate_incidence
#print axioms finite_local_lemma_avoidance_of_coordinate_incidence

end CriticalEmbedding.CompactParametrix
