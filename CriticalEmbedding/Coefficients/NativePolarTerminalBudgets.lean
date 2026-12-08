import CriticalEmbedding.Coefficients.NativePolarAxisInstallation

/-! Terminal ratio and amplitude ceilings for a finite family of
original polar windows. The old error is the number inserted into
the funded start, in the units of its actual terminal radius. -/

noncomputable section
open Set Function Filter
open scoped Classical BigOperators Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.FiniteInstallationFamily Installation.TerminalMetricBudget

private theorem finite_shape_floor {I : Type*} (s : Finset I) (goal : I→ℝ)
    (positive : ∀ i∈s,0<goal i) :
    ∃ b>(0:ℝ),b≤1 ∧ ∀ i∈s,b≤goal i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
  | @insert i s fresh ih =>
    obtain ⟨b,pos,one,below⟩ := ih (fun j hj => positive j (Finset.mem_insert_of_mem hj))
    refine ⟨min b (goal i),lt_min pos (positive i (Finset.mem_insert_self _ _)),
      (min_le_left _ _).trans one,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | old
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (below j old)

/-- The same true cap, ratio and terminal amplitude satisfy every
selected chart tolerance. The two upper bounds may be passed directly
to the joint measured-polar election. -/
theorem finite_polar_terminal_caps {I : Type*} (rooms : Finset I) (amplitude error : I→ℝ)
    (ha : ∀ i∈rooms,0<amplitude i) (he : ∀ i∈rooms,0<error i) :
    ∃ ratioCap>(0:ℝ),∃ slopeCap>(0:ℝ),ratioCap≤1 ∧ slopeCap≤1 ∧
      ∀ {m : ℕ} (τ A entry old : ℝ) (t : Fin (m+1)→ℝ),
        τ∈Ioc (0:ℝ) ratioCap → A∈Ioc (0:ℝ) slopeCap → (∀ i,t i∈Ioc (0:ℝ) 1) →
        entry≤1 → old≤τ^2*(entry/4)/((m:ℝ)+2) → ∀ i∈rooms,
          A*totalRatio τ t≤amplitude i ∧ old+τ+A*totalRatio τ t≤error i := by
  obtain ⟨δ,pos,unit,budget⟩ := finite_shape_floor rooms error he
  obtain ⟨η,hη,one,amp⟩ := finite_shape_floor rooms amplitude ha
  let t₀ := δ/4
  have ht₀ : 0<t₀ := div_pos pos (by norm_num)
  have small : t₀≤1 := by dsimp [t₀]; linarith
  refine ⟨t₀,ht₀,min η t₀,lt_min hη ht₀,small,(min_le_left _ _).trans one,?_⟩
  intro m τ A entry old t ht hA ints entryOne cap i hi
  have τone := ht.2.trans small
  have prodOne : ∏ j,t j≤1 := Finset.prod_le_one₀ (fun j _ => (ints j).1.le) (fun j _ => (ints j).2)
  have rate : totalRatio τ t≤1 := (mul_le_of_le_one_right ht.1.le prodOne).trans τone
  have μA := mul_le_of_le_one_right hA.1.le rate
  have den : 1≤(m:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have e : entry/4≤1 := by linarith
  have τ² : τ^2≤τ := by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr τone)]
  have oldτ : old≤τ := cap.trans ((div_le_iff₀ (zero_lt_one.trans_le den)).mpr
    (((mul_le_of_le_one_right (sq_nonneg _) e).trans τ²).trans (le_mul_of_one_le_right ht.1.le den)))
  have aδ := μA.trans (hA.2.trans (min_le_right _ _))
  refine ⟨μA.trans ((hA.2.trans (min_le_left _ _)).trans (amp i hi)),?_⟩
  exact (show old+τ+A*totalRatio τ t≤δ by dsimp [t₀] at ht aδ; linarith [ht.2]).trans (budget i hi)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
