import CriticalEmbedding.Coefficients.NativePolarAxisInstallation
import CriticalEmbedding.Installation.FiniteStageMetricBudget

/-! Terminal ratio and amplitude ceilings for a finite family of
original polar windows. The old error is the number inserted into
the funded start, in the units of its actual terminal radius. -/

noncomputable section
open Set Function Filter
open scoped Classical BigOperators Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation.FiniteStageMetricBudget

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
  let t₀ := δ / 4
  have ht₀ : 0 < t₀ := div_pos pos (by norm_num)
  have small : t₀ ≤ 1 := by dsimp [t₀]; linarith
  refine ⟨t₀, ht₀, η, hη, small, one, ?_⟩
  intro m τ A entry old t ht hA parts entryOne cap i hi
  have unitRatio : τ ≤ 1 := ht.2.trans small
  have shrink : totalRatio τ t ≤ τ :=
    mul_le_of_le_one_right ht.1.le
      (Finset.prod_le_one₀ (fun j _ => (parts j).1.le) (fun j _ => (parts j).2))
  have pulseBound : A * totalRatio τ t ≤ τ :=
    (mul_le_mul_of_nonneg_left shrink hA.1.le).trans
      (mul_le_of_le_one_left ht.1.le (hA.2.trans one))
  have amplitudeBound : A * totalRatio τ t ≤ amplitude i :=
    (mul_le_of_le_one_right hA.1.le (shrink.trans unitRatio)).trans (hA.2.trans (amp i hi))
  have den : 1 ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have square : τ ^ 2 ≤ τ := by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr unitRatio)]
  have oldBound : old ≤ τ :=
    cap.trans ((div_le_iff₀ (zero_lt_one.trans_le den)).mpr
      (((mul_le_of_le_one_right (sq_nonneg _) (show entry / 4 ≤ 1 by linarith)).trans square).trans
        (le_mul_of_one_le_right ht.1.le den)))
  refine ⟨amplitudeBound, le_trans ?_ (budget i hi)⟩
  have ratioBound : τ ≤ δ / 4 := ht.2
  linarith only [oldBound, pulseBound, ratioBound, pos]

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
