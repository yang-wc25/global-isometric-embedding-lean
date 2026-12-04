import CriticalEmbedding.Convergence.BlockSchedule

/-! Positive powers for the actual higher-grade exit estimates in TeX 3591–3656. -/

noncomputable section
namespace CriticalEmbedding.Convergence
open Checks (Continuing)

/-- For every positive derivative order the outgoing-to-incoming width ratio
has a common power gain. The two and three unweighted derivative losses and
the observed placement order also retain the one-third exponent. -/
theorem operation_decay_powers {r : ℕ} {h B β : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hβ0 : 0 ≤ β) (hβ : 2*β ≤ blockExponent r/4096)
    (hB : B ≤ blockExponent r * ((64/129) * (1+1/4096))) :
    let a := blockExponent r
    let A := a + 2*β
    (∀ i : ℕ, 1 ≤ i → (h^A/h^B)^i ≤ h^(a/2)) ∧
      h^(2/5-2*A) ≤ h^(1/3 : ℝ) ∧ h^(2/5-3*A) ≤ h^(1/3 : ℝ) ∧
      h^(2/5-A*Checks.observedGrade a) ≤ h^(1/3 : ℝ) := by
  dsimp only
  have ha := blockExponent_pos r
  have hmax := blockExponent_le r
  have hgap : blockExponent r / 2 ≤ blockExponent r + 2*β - B := by
    linarith only [hB, ha, hβ0]
  have hg := (Checks.blockScaleMargins ha hmax hB hβ0 hβ).2.2.2
  refine ⟨?_, Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith only [hβ, hmax]),
    Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith only [hβ, hmax]),
    Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith only [hg])⟩
  intro i hi
  rw [← Real.rpow_sub hh, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]
  apply Real.rpow_le_rpow_of_exponent_ge hh h1
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  exact hgap.trans (le_mul_of_one_le_right (by linarith only [hgap, ha]) hi')

/-- The gain in TeX 3603–3606 is uniform over all elapsed finite waiting
times. For a nonempty prefix ending at operation `N`, the incoming width at
its next state is exactly the last outgoing width. No monotonic-width
premise or future state is supplied. -/
theorem finite_higher_table_cost (r N i : ℕ) (hi : 0 < i) {x β : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hβ0 : 0 ≤ β) (hβ : 2*β ≤ blockExponent r / 4096) :
    let A := blockExponent r + 2*β
    let h := fun l : ℕ => x ^ ((65/32 : ℝ)^l)
    let v := fun l : ℕ => (h l)^A
    ∑ l ∈ Finset.range (N+1), (v N / v l)^i * (h l)^(2/5-2*A) ≤
      v N * (x^(1/3 : ℝ) / (1-x^((1/3 : ℝ)*(65/32-1)))) := by
  intro A h v
  have hp (l : ℕ) : 0 < h l := Real.rpow_pos_of_pos hx _
  have hlt (l : ℕ) : h l < 1 := Real.rpow_lt_one hx.le hx1 (by positivity)
  have hv (l : ℕ) : 0 < v l := Real.rpow_pos_of_pos (hp l) _
  have hA : 0 ≤ A := by
    dsimp [A]
    linarith only [blockExponent_pos r, hβ0]
  have he : (1/3 : ℝ) ≤ 2/5 - 3*A := by
    dsimp [A]
    linarith only [blockExponent_le r, hβ]
  have component (l : ℕ) (hl : l ≤ N) :
      (v N / v l)^i * (h l)^(2/5-2*A) ≤ v N * x ^ ((1/3 : ℝ)*(65/32 : ℝ)^l) := by
    have horder : h N ≤ h l := Real.rpow_le_rpow_of_exponent_ge hx hx1.le
      (pow_le_pow_right₀ (by norm_num) hl)
    have hvr : v N / v l ≤ 1 := (div_le_one (hv l)).2 (Real.rpow_le_rpow (hp N).le horder hA)
    calc
      _ ≤ (v N / v l) * (h l)^(2/5-2*A) :=
        mul_le_mul_of_nonneg_right (pow_le_of_le_one (div_nonneg (hv N).le (hv l).le) hvr hi.ne')
          (Real.rpow_nonneg (hp l).le _)
      _ = v N * (h l)^(2/5-3*A) := by
        change (v N / (h l)^A) * (h l)^(2/5-2*A) = _
        rw [show (2/5-3*A : ℝ) = (2/5-2*A)-A by ring,
          Real.rpow_sub (hp l) (2/5-2*A) A]
        ring
      _ ≤ v N * (h l)^(1/3 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (hp l) (hlt l).le he) (hv N).le
      _ = _ := by
        change v N * (x ^ ((65/32 : ℝ)^l)) ^ (1/3 : ℝ) = _
        rw [← Real.rpow_mul hx.le, mul_comm ((65/32 : ℝ)^l)]
  calc
    _ ≤ ∑ l ∈ Finset.range (N+1), v N * x ^ ((1/3 : ℝ)*(65/32 : ℝ)^l) :=
      Finset.sum_le_sum fun l hl => component l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
    _ = v N * ∑ l ∈ Finset.range (N+1), x ^ ((1/3 : ℝ)*(65/32 : ℝ)^l) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (hv N).le
      simpa only [one_mul] using Checks.finite_prefix_quota x (1/3) (65/32) 1
        hx hx1 (by norm_num) (by norm_num) (by norm_num) (N+1)

/-- The zeroth index contributes zero, so the maximum also covers an empty
higher-derivative table. The positive indices are the actual placement entries. -/
def highPlacement {S : Type*} (W : S → ℕ → ℝ) (m : ℕ) (x : S) : ℝ :=
  (Finset.range (m+1)).sup' Finset.nonempty_range_add_one (fun i => if i=0 then 0 else W x i)

theorem highPlacement_le_iff {S : Type*} (W : S → ℕ → ℝ) (m : ℕ) (x : S)
    {c : ℝ} (hc : 0 ≤ c) :
    highPlacement W m x ≤ c ↔ ∀ i, 1 ≤ i → i ≤ m → W x i ≤ c := by
  rw [highPlacement, Finset.sup'_le_iff]
  constructor
  · intro h i hi him
    simpa only [ite_eq_right (Nat.ne_of_gt hi)] using h i (Finset.mem_range.mpr (by omega))
  · intro h i hi
    by_cases hiz : i = 0
    · simpa only [ite_eq_left hiz] using hc
    · simp only [ite_eq_right hiz]
      exact h i (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

/-- A fixed finite waiting time follows from the unnormalized true outgoing
error and the separate placement bounds at every positive order. The incoming
width exponent can depend on the attained predecessor. -/
theorem forced_exit_from_operation_bounds {S : Type*}
    (r m : ℕ) (step : S → S → Prop) (H h B : S → ℝ) (W : S → ℕ → ℝ) (x₀ : S)
    {t β Cstart C : ℝ} (ht : 0 < t) (hβ0 : 0 ≤ β) (hβ : 2*β ≤ blockExponent r/4096)
    (hCs : 0 ≤ Cstart) (hC : 0 ≤ C) (h0 : 0 < h x₀) (h1 : h x₀ < 1)
    (next : ∀ x y, step x y → h y = h x ^ (65/32 : ℝ)) :
    let a := blockExponent r
    let A := a+2*β
    let test := passesNextGrade (fun y => H y/h y) (highPlacement W m) h t
    (∀ {n x y}, Continuing step test x₀ n x → step x y →
      B x ≤ a * ((64/129) * (1+1/4096)) ∧
      H y ≤ Cstart * h x ^ (65/32+1/64 : ℝ) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ m → W y i ≤ Cstart * (h x^A/h x^(B x))^i +
        C * h x ^ (2/5-2*A)) →
    ∃ N : ℕ, ∀ {x y}, Continuing step test x₀ N x → step x y → test y := by
  dsimp only
  intro table
  apply forced_exit_of_high_estimates step (fun y => H y / h y) (highPlacement W m) h x₀
    ht (half_pos (blockExponent_pos r)) (show (0:ℝ) < 1/3 by norm_num) Cstart C h0 h1 next
  intro n x y hist hs
  have positive {j z} (p : Continuing step
      (passesNextGrade (fun y => H y/h y) (highPlacement W m) h t) x₀ j z) :
      0 < h z ∧ h z < 1 := by
    induction p with
    | zero => exact ⟨h0, h1⟩
    | next _ hp _ ih =>
      rw [next _ _ hp]
      exact ⟨Real.rpow_pos_of_pos ih.1 _, Real.rpow_lt_one ih.1.le ih.2 (by norm_num)⟩
  obtain ⟨hp, hlt⟩ := positive hist
  obtain ⟨width, error, placement⟩ := table hist hs
  obtain ⟨ratio, vel, _, _⟩ := operation_decay_powers hp hlt.le hβ0 hβ width
  refine ⟨?_, ?_⟩
  · rw [next _ _ hs, div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
    rw [Real.rpow_add hp] at error
    simpa only [mul_comm (h x ^ (65/32 : ℝ)), mul_assoc] using error
  · apply (highPlacement_le_iff W m y (add_nonneg (mul_nonneg hCs (Real.rpow_nonneg hp.le _))
      (mul_nonneg hC (Real.rpow_nonneg hp.le _)))).mpr
    intro i hi him
    exact (placement i hi him).trans (add_le_add (mul_le_mul_of_nonneg_left (ratio i hi) hCs)
      (mul_le_mul_of_nonneg_left vel hC))

#print axioms operation_decay_powers
#print axioms finite_higher_table_cost
#print axioms highPlacement_le_iff
#print axioms forced_exit_from_operation_bounds
end CriticalEmbedding.Convergence
end
