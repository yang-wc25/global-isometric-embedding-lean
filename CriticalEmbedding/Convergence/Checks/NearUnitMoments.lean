import GlobalEmbedding.Offline.MomentCoefficients
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp

/-!
# Positive dilation nodes with near-unit total variation of the weights

Translate the equally spaced nodes by a small positive amount. At the limiting
parameter zero, evaluating at zero extracts the first Lagrange coordinate.
Translation leaves every difference of two nodes constant, so each coefficient
is continuous at that limit. The power moments come from the pinned export.
-/

open scoped BigOperators Topology
open Filter GlobalEmbedding.Offline

namespace CriticalEmbedding.Convergence.Checks

private noncomputable def shiftedNode (r : ℕ) (t : ℝ) (i : Fin (r + 1)) : ℝ :=
  ((i.val : ℝ) + t) / ((r : ℝ) + 1)

private theorem shiftedNode_injective (r : ℕ) (t : ℝ) :
    Function.Injective (shiftedNode r t) := by
  intro i j h
  have hd : (r : ℝ) + 1 ≠ 0 := by positivity
  have hn : (i.val : ℝ) + t = (j.val : ℝ) + t := (div_left_inj' hd).mp h
  apply Fin.ext
  exact_mod_cast add_right_cancel hn

private theorem continuous_shifted_weight (r : ℕ) (i : Fin (r + 1)) :
    Continuous (fun t : ℝ => momentCoefficient (shiftedNode r t) i) := by
  classical
  simp only [momentCoefficient, Lagrange.basis, Polynomial.eval_prod,
    Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, zero_sub, shiftedNode, add_div,
    add_sub_add_right_eq_sub]
  apply continuous_finsetProd
  intro j hj
  fun_prop

private theorem shifted_weight_zero (r : ℕ) (i : Fin (r + 1)) :
    momentCoefficient (shiftedNode r 0) i = if i = 0 then 1 else 0 := by
  classical
  have hz : shiftedNode r 0 0 = 0 := by simp [shiftedNode]
  have heval : momentCoefficient (shiftedNode r 0) i =
      (Lagrange.basis Finset.univ (shiftedNode r 0) i).eval (shiftedNode r 0 0) :=
    congrArg (Lagrange.basis Finset.univ (shiftedNode r 0) i).eval hz.symm
  rw [heval]
  by_cases hi : i = 0
  · subst i
    simp [Lagrange.eval_basis_self (shiftedNode_injective r 0).injOn (Finset.mem_univ _)]
  · simp [hi, Lagrange.eval_basis_of_ne hi (Finset.mem_univ _)]

/-- The canonical interpolation weights at a finite set of distinct positive
dilations have exact power moments and total variation at most 1 + ε for a
suitable choice of nodes, including moment order zero. -/
theorem exists_near_unit_moment_dilations (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ scale : Fin (r + 1) → ℝ, Function.Injective scale ∧
      (∀ i, 0 < scale i ∧ scale i ≤ 1) ∧
      (∀ k : ℕ, k ≤ r →
        ∑ i, momentCoefficient scale i * (scale i) ^ k = if k = 0 then 1 else 0) ∧
      ∑ i, |momentCoefficient scale i| ≤ 1 + ε := by
  classical
  let cost (t : ℝ) := ∑ i, |momentCoefficient (shiftedNode r t) i|
  have hc : Continuous cost :=
    continuous_finsetSum _ (fun i _ => (continuous_shifted_weight r i).abs)
  have hzero : cost 0 = 1 := by
    unfold cost
    calc
      _ = ∑ i : Fin (r+1), if i = 0 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = 0 <;> simp [shifted_weight_zero, hi]
      _ = 1 := by simp
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), cost t < 1 + ε := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact hc.continuousAt.tendsto.eventually_lt_const (by rw [hzero]; linarith)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, hcost⟩ := (hsmall.and hnear).exists
  refine ⟨shiftedNode r t, shiftedNode_injective r t, ?_, ?_, hcost.le⟩
  · intro i
    have hi : (i.val : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have htpos : 0 < t := ht.1
    have htlt : t < 1 := ht.2
    have hd : 0 < (r : ℝ) + 1 := by positivity
    exact ⟨div_pos (by positivity) hd, (div_le_one hd).2 (by linarith)⟩
  · intro k hk
    exact momentCoefficient_power _ (shiftedNode_injective r t) hk

#print axioms exists_near_unit_moment_dilations

end CriticalEmbedding.Convergence.Checks
