import CriticalEmbedding.Feedback.PrimaryOrderRequests
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

/-!
# The last purchased primary order and its doubled radial moments

The order comes from the original finite request table. Both factors of
the quadratic reading use that same order, point and annulus. The
unweighted reading handles small radii; the squared purchased reading
handles large radii without increasing the derivative order.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold
open CriticalEmbedding.Convergence
open scoped Classical BigOperators ContDiff

/-- The last actual visit still buys the original requested moments.
Every earlier visit has at least this order, and the next original
request pays the derivative used at every visit. -/
theorem native_primary_clock_grades
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N J L₀ : ℕ) :
    let extra := registeredPrimarySectionSlots ids
    let g := registeredPrimaryOrder ids extra N J
    let D := g 1
    let rect := registeredPrimaryRectangles ids N J L₀ (Fin.last L₀)
    rect.sup Prod.fst + N ≤ D ∧ J + N ≤ D ∧
      ∀ i : Fin (L₀+1), D ≤ g (L₀+1-i.val) ∧
        g (L₀+1-i.val)+1 ≤ g (L₀+1+1) := by
  intro extra g D rect
  have last := (registered_primary_rectangles_fit ids N J L₀).2 (Fin.last L₀)
  have lastIndex : L₀+1-L₀ = 1 := by omega
  have lastBound : rect.sup Prod.fst + N ≤ D := by
    simpa only [rect,D,g,extra,Fin.val_last,lastIndex] using last.2.2.1
  have once := (registered_primary_orders ids extra N J 1).2.2 0 (by omega)
  have base : J+N ≤ D := by
    simpa only [D,g,Nat.sub_zero,Nat.sub_self,registeredPrimaryOrder] using once.2.2.1
  refine ⟨lastBound,base,?_⟩
  intro i
  let t := L₀+1-i.val
  have positive : 0 < t := by dsimp only [t]; omega
  have lower := (registered_primary_orders ids extra N J t).2.1 (t-1)
  have difference : t-(t-1) = 1 := by omega
  change g (t-(t-1)) ≤ g t at lower
  rw [difference] at lower
  have whole := registered_primary_orders ids extra N J (L₀+1+1)
  have step := (whole.2.2 i.val (by omega)).2.2.2
  have upper := step.trans (whole.2.1 i.val)
  have equal : L₀+1+1-(i.val+1) = t := by dsimp only [t]; omega
  change g (L₀+1+1-(i.val+1))+1 ≤ g (L₀+1+1) at upper
  rw [equal] at upper
  exact ⟨lower,upper⟩

/-- Dividing both actual operand prices uses the same denominator
twice. No new product or change of the two source fields is involved. -/
theorem native_primary_squared_price (A B C K r : ℝ) (D : ℕ) :
    A * (B * (C*(K/r^D)*(K/r^D))) =
      A * (B * (C*K*K)) / r^(D+D) := by
  rw [pow_add,← mul_div_assoc C,div_mul_div_comm,
    ← mul_div_assoc B,← mul_div_assoc A]

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Combine the two actual endpoint estimates on the same rows. The
large-radius premise is precisely the original product price with
both operands divided by the last purchased radial moment. Ordinary
jets, the same exterior-zero statement and the same sampling region
give the original return input at every intermediate radial moment. -/
theorem native_primary_annular_rows
    {N D : ℕ} {ell : {r : ℝ // 0 < r}}
    {U K : Set (CriticalEmbedding.E n)}
    (rows : ((CriticalEmbedding.E n → StrongDual ℝ S) ×
      (CriticalEmbedding.E n → StrongDual ℝ S)))
    (radius : CriticalEmbedding.E n → ℝ) (A B C Q : ℝ)
    (ordinary :
      ForcingJet N ell U U rows.1 (A*(B*(C*Q*Q))) ∧
      ForcingJet N ell U U rows.2 (A*(B*(C*Q*Q))))
    (off : ∀ z ∉ K, rows.1 z = 0 ∧ rows.2 z = 0)
    (weighted : ∀ r : ℝ, 1 < r → ∀ O : Set (CriticalEmbedding.E n),
      IsOpen O → O ⊆ U → (∀ z ∈ O, r ≤ radius z) →
      ForcingJet N ell O O rows.1 (A*(B*(C*(Q/r^D)*(Q/r^D)))) ∧
      ForcingJet N ell O O rows.2 (A*(B*(C*(Q/r^D)*(Q/r^D))))) :
    let price := A*(B*(C*Q*Q))
    ∀ p ≤ D+D, ∀ r > (0:ℝ), ∀ O : Set (CriticalEmbedding.E n),
      IsOpen O → O ⊆ U → (p = 0 ∨ ∀ z ∈ O, r ≤ radius z) →
      0 ≤ price ∧ (∀ z ∉ K, rows.1 z = 0 ∧ rows.2 z = 0) ∧
      IntegerReturnInput U O K (ell:ℝ) N (price/r^p) rows := by
  intro price p hp r rp O opened inside far
  have nonnegative : 0 ≤ price := ordinary.1.budget.2.1
  refine ⟨nonnegative,off,ordinary.1.smooth,ordinary.2.smooth,
    fun z _ hz => off z hz,?_⟩
  have unweighted (d : ℕ) (hd : d ≤ N) (z : CriticalEmbedding.E n) (hz : z ∈ O) :
      (ell:ℝ)^d * ‖iteratedFDeriv ℝ d rows.1 z‖ ≤ price ∧
      (ell:ℝ)^d * ‖iteratedFDeriv ℝ d rows.2 z‖ ≤ price :=
    ⟨ordinary.1.budget.2.2 d hd z (inside hz),
      ordinary.2.budget.2.2 d hd z (inside hz)⟩
  rcases far with zero | far
  · subst p
    simpa only [pow_zero,div_one] using unweighted
  rcases le_or_gt r 1 with small | large
  · have power : r^p ≤ 1 := pow_le_one₀ rp.le small
    have bound : price ≤ price/r^p := (le_div_iff₀ (pow_pos rp p)).mpr
      ((mul_le_mul_of_nonneg_left power nonnegative).trans_eq (mul_one price))
    intro d hd z hz
    exact ⟨(unweighted d hd z hz).1.trans bound,(unweighted d hd z hz).2.trans bound⟩
  · have actual := weighted r large O opened inside far
    have powers : r^p ≤ r^(D+D) := pow_le_pow_right₀ large.le hp
    have bound : A*(B*(C*(Q/r^D)*(Q/r^D))) ≤ price/r^p := by
      rw [native_primary_squared_price]
      exact div_le_div_of_nonneg_left nonnegative (pow_pos rp p) powers
    intro d hd z hz
    exact ⟨(actual.1.budget.2.2 d hd z hz).trans bound,
      (actual.2.budget.2.2 d hd z hz).trans bound⟩

#print axioms native_primary_clock_grades
#print axioms native_primary_squared_price
#print axioms native_primary_annular_rows

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
