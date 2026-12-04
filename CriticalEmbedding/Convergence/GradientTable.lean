import CriticalEmbedding.Convergence.PositionHistory

/-! A common finite gradient table on a compact observing-chart buffer for every
finite prolongation of the same attained block start, TeX 3591–3614. -/

noncomputable section
open scoped ContDiff BigOperators
namespace CriticalEmbedding.Convergence

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The starting jet price is selected from the actual starting function on the
compact observation set. This includes an empty observation set. -/
theorem exists_compact_start_jet_price (f : E → F) (m : ℕ) {T : Set E}
    (hT : IsCompact T) (hf : ∀ y ∈ T, ContDiffAt ℝ ∞ f y) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ i ≤ m, ∀ y ∈ T, ‖iteratedFDeriv ℝ (3+i) f y‖ ≤ S := by
  have each (i : ℕ) : ∃ c : ℝ, ∀ y ∈ T, ‖iteratedFDeriv ℝ (3+i) f y‖ ≤ c := by
    apply hT.exists_bound_of_continuousOn
    intro y hy
    exact ((hf y hy).iteratedFDeriv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  choose c hc using each
  let S := ∑ i ∈ Finset.range (m+1), max 0 (c i)
  refine ⟨S, Finset.sum_nonneg (fun i _ => le_max_left _ _), ?_⟩
  intro i hi y hy
  exact ((hc i y hy).trans (le_max_right _ _)).trans
    (Finset.single_le_sum (f := fun i => max 0 (c i))
      (fun _ _ => le_max_left _ _) (Finset.mem_range.mpr (by omega)))

/-- The price depends on the chosen smooth start, compact buffer, grade and
block parameters before any finite continuation is specified. Low gradients
come from the protected C³ table; every higher gradient uses the actual
velocity and additive finite history, including the two unweighted losses. -/
theorem exists_uniform_installed_gradient_table
    (W₀ : M → F) (observe : E → M) {T : Set E} (hT : IsCompact T)
    (hW₀ : ∀ y ∈ T, ContDiffAt ℝ ∞ (W₀ ∘ observe) y) (r m : ℕ)
    {x β C L : ℝ} (hx : 0 < x) (hx1 : x < 1) (hβ0 : 0 ≤ β)
    (hβ : 2*β ≤ blockExponent r/4096) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    let A := blockExponent r+2*β
    let h := fun l : ℕ => x^((65/32 : ℝ)^l)
    let v := fun l : ℕ => (h l)^A
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (W V : ℕ → M → F) (start N : ℕ), W start = W₀ →
      (∀ l ≤ N, W (start+l+1) = W (start+l) + V (start+l)) →
      ∀ y ∈ T, (∀ l ≤ N, ContDiffAt ℝ ∞ (V (start+l) ∘ observe) y) →
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ (k+1) (W (start+(N+1)) ∘ observe) y‖ ≤ L) →
      (∀ l ≤ N, ∀ i ≤ m, (v l)^(i+2) *
        ‖iteratedFDeriv ℝ (i+2) (fderiv ℝ (V (start+l) ∘ observe)) y‖ ≤ C * (h l)^(2/5 : ℝ)) →
      ∀ k ≤ m, (v N)^k * ‖iteratedFDeriv ℝ (k+1) (W (start+(N+1)) ∘ observe) y‖ ≤ P := by
  intro A h v
  obtain ⟨S, _, hS⟩ := exists_compact_start_jet_price (W₀ ∘ observe) m hT hW₀
  let Q := x^(1/3 : ℝ)/(1 - x^((1/3 : ℝ)*(65/32-1)))
  have hQ : 0 ≤ Q := div_nonneg (Real.rpow_nonneg hx.le _) (sub_nonneg.mpr
    (Real.rpow_le_one hx.le hx1.le (by norm_num)))
  refine ⟨max L (S+C*Q), hL.trans (le_max_left _ _), ?_⟩
  intro W V start N hstart step y hy regular low velocity k hk
  have hp : 0 < h N := Real.rpow_pos_of_pos hx _
  have hv0 : 0 ≤ v N := Real.rpow_nonneg hp.le _
  have hA : 0 ≤ A := by
    dsimp [A]
    linarith only [blockExponent_pos r, hβ0]
  have hv1 : v N ≤ 1 := Real.rpow_le_one hp.le
    (Real.rpow_le_one hx.le hx1.le (by positivity)) hA
  by_cases hk2 : k ≤ 2
  · exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hv0 hv1)).trans
      (low k hk2)).trans (le_max_left _ _)
  · let i := k-2
    have hi : i ≠ 0 := by dsimp [i]; omega
    have him : i ≤ m := by dsimp [i]; omega
    have hik : i ≤ k := Nat.sub_le _ _
    have hdeg : 3+i = k+1 := by dsimp [i]; omega
    have hw : ContDiffAt ℝ (3+i : ℕ) (W start ∘ observe) y := by
      rw [hstart]
      exact (hW₀ y hy).of_le (by simp)
    have full := finite_installed_higher_jet W V observe y start r N i hx hx1 hβ0 hβ hC hw
      (fun l hl => (regular l hl).of_le (by simp)) step (fun l hl => velocity l hl i him)
    change (v N)^i * ‖iteratedFDeriv ℝ (3+i) (W (start+(N+1)) ∘ observe) y‖ ≤
      (v N)^i * ‖iteratedFDeriv ℝ (3+i) (W start ∘ observe) y‖ +
        C * ((if i=0 then 1 else v N)*Q) at full
    rw [ite_eq_right hi, hstart] at full
    apply le_trans _ (le_max_right L (S+C*Q))
    rw [← hdeg]
    calc
      _ ≤ (v N)^i * ‖iteratedFDeriv ℝ (3+i) (W (start+(N+1)) ∘ observe) y‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hv0 hv1 hik) (norm_nonneg _)
      _ ≤ _ := full.trans (add_le_add
        ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hv0 hv1)).trans (hS i him y hy))
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hQ hv1) hC))

#print axioms exists_compact_start_jet_price
#print axioms exists_uniform_installed_gradient_table
end CriticalEmbedding.Convergence
end
