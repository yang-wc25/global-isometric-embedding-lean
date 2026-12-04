import CriticalEmbedding.Convergence.ScaleDecay
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Jets of the installed position in the same chart along a finite block,
TeX 3591–3607. -/

noncomputable section
open scoped ContDiff BigOperators
namespace CriticalEmbedding.Convergence

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a finite history of installed global displacements.
The observation map can be the actual inverse chart followed on its source
by the native affine parameterization. Only the initial position and the
increments in the given finite history require regularity at this point. -/
theorem finite_position_jet_sum (W V : ℕ → M → F) (observe : E → M) (y : E)
    (start n k : ℕ) (hW : ContDiffAt ℝ k (W start ∘ observe) y)
    (hV : ∀ l < n, ContDiffAt ℝ k (V (start+l) ∘ observe) y)
    (step : ∀ l < n, W (start+l+1) = W (start+l) + V (start+l)) :
    ContDiffAt ℝ k (W (start+n) ∘ observe) y ∧
    iteratedFDeriv ℝ k (W (start+n) ∘ observe) y =
      iteratedFDeriv ℝ k (W start ∘ observe) y +
        ∑ l ∈ Finset.range n, iteratedFDeriv ℝ k (V (start+l) ∘ observe) y := by
  induction n with
  | zero => simpa using hW
  | succ n ih =>
    obtain ⟨hs, heq⟩ := ih (fun l hl => hV l (by omega)) (fun l hl => step l (by omega))
    have update : W (start+(n+1)) ∘ observe =
        W (start+n) ∘ observe + V (start+n) ∘ observe := by
      funext z
      exact congrFun (step n (by omega)) (observe z)
    rw [update]
    have hv := hV n (by omega)
    refine ⟨hs.add hv, ?_⟩
    rw [iteratedFDeriv_add_apply hs hv, heq, Finset.sum_range_succ, add_assoc]

/-- The two unweighted derivatives are paid on the actual correction's
velocity jet. The uniform finite sum then controls the higher derivative of
the installed position itself; its only starting-position norm is evaluated
at this same attained start and in this same observing chart. Order zero
has a uniform sum; every positive order gains the last outgoing width. -/
theorem finite_installed_higher_jet (W V : ℕ → M → F) (observe : E → M) (y : E)
    (start r N i : ℕ) {x β C : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hβ0 : 0 ≤ β) (hβ : 2*β ≤ blockExponent r/4096) (hC : 0 ≤ C)
    (hW : ContDiffAt ℝ (3+i : ℕ) (W start ∘ observe) y)
    (hV : ∀ l ≤ N, ContDiffAt ℝ (3+i : ℕ) (V (start+l) ∘ observe) y)
    (step : ∀ l ≤ N, W (start+l+1) = W (start+l) + V (start+l)) :
    let A := blockExponent r+2*β
    let h := fun l : ℕ => x^((65/32 : ℝ)^l)
    let v := fun l : ℕ => (h l)^A
    (∀ l ≤ N, (v l)^(i+2) *
      ‖iteratedFDeriv ℝ (i+2) (fderiv ℝ (V (start+l) ∘ observe)) y‖ ≤ C * (h l)^(2/5 : ℝ)) →
    (v N)^i * ‖iteratedFDeriv ℝ (3+i) (W (start+(N+1)) ∘ observe) y‖ ≤
      (v N)^i * ‖iteratedFDeriv ℝ (3+i) (W start ∘ observe) y‖ +
        C * ((if i = 0 then 1 else v N) * (x^(1/3 : ℝ)/(1 - x^((1/3 : ℝ)*(65/32-1))))) := by
  intro A h v velocity
  let J := fun l => iteratedFDeriv ℝ (3+i) (V (start+l) ∘ observe) y
  have hp (l : ℕ) : 0 < h l := Real.rpow_pos_of_pos hx _
  have vp (l : ℕ) : 0 < v l := Real.rpow_pos_of_pos (hp l) _
  have term (l : ℕ) (hl : l ≤ N) :
      (v N)^i * ‖J l‖ ≤ C * ((v N/v l)^i * (h l)^(2/5-2*A)) := by
    have hv := velocity l hl
    rw [norm_iteratedFDeriv_fderiv, show i+2+1 = 3+i by omega] at hv
    have hn : ‖J l‖ ≤ C * (h l)^(2/5 : ℝ)/(v l)^(i+2) := by
      apply (le_div_iff₀ (pow_pos (vp l) _)).mpr
      simpa only [J, mul_comm ‖iteratedFDeriv ℝ (3+i) (V (start+l) ∘ observe) y‖] using hv
    have twice : (h l)^(2*A) = (v l)^2 := by
      change (h l)^(2*A) = ((h l)^A)^2
      rw [mul_comm (2:ℝ), Real.rpow_mul (hp l).le, Real.rpow_two]
    calc
      _ ≤ (v N)^i * (C * (h l)^(2/5 : ℝ)/(v l)^(i+2)) :=
        mul_le_mul_of_nonneg_left hn (pow_nonneg (vp N).le _)
      _ = _ := by
        rw [Real.rpow_sub (hp l) (2/5) (2*A), twice, div_pow, pow_add]
        field_simp [(vp l).ne']
  have closed := (finite_position_jet_sum W V observe y start (N+1) (3+i) hW
    (fun l hl => hV l (by omega)) (fun l hl => step l (by omega))).2
  rw [closed]
  have triangle := (norm_add_le (iteratedFDeriv ℝ (3+i) (W start ∘ observe) y)
    (∑ l ∈ Finset.range (N+1), J l)).trans
      (add_le_add le_rfl (norm_sum_le (Finset.range (N+1)) J))
  calc
    _ ≤ (v N)^i * (‖iteratedFDeriv ℝ (3+i) (W start ∘ observe) y‖ +
          ∑ l ∈ Finset.range (N+1), ‖J l‖) :=
      mul_le_mul_of_nonneg_left triangle (pow_nonneg (vp N).le _)
    _ ≤ _ := by
      rw [mul_add, Finset.mul_sum]
      apply add_le_add le_rfl
      calc
        _ ≤ ∑ l ∈ Finset.range (N+1), C * ((v N/v l)^i * (h l)^(2/5-2*A)) :=
          Finset.sum_le_sum fun l hl => term l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ hC
          by_cases hi : i = 0
          · subst i
            simp only [pow_zero, one_mul]
            change (∑ l ∈ Finset.range (N+1), (h l)^(2/5-2*A)) ≤
              1 * (x^(1/3 : ℝ)/(1 - x^((1/3 : ℝ)*(65/32-1))))
            rw [one_mul]
            have slack : (1/3 : ℝ) ≤ 2/5-2*A := by
              dsimp only [A]
              linarith only [blockExponent_le r, hβ]
            calc
              _ ≤ ∑ l ∈ Finset.range (N+1), x^((1/3 : ℝ)*(65/32 : ℝ)^l) := by
                apply Finset.sum_le_sum
                intro l _
                have hlt : h l < 1 := Real.rpow_lt_one hx.le hx1 (by positivity)
                have bounds := Real.rpow_le_rpow_of_exponent_ge (hp l) hlt.le slack
                simpa only [h, ← Real.rpow_mul hx.le, mul_comm ((65/32 : ℝ)^l)] using bounds
              _ ≤ _ := by
                simpa only [one_mul] using Checks.finite_prefix_quota x (1/3) (65/32) 1
                  hx hx1 (by norm_num) (by norm_num) (by norm_num) (N+1)
          · simpa only [ite_eq_right hi] using
              finite_higher_table_cost r N i (Nat.pos_of_ne_zero hi) hx hx1 hβ0 hβ

#print axioms finite_position_jet_sum
#print axioms finite_installed_higher_jet
end CriticalEmbedding.Convergence
end
