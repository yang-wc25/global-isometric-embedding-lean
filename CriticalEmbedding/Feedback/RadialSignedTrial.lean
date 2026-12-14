import CriticalEmbedding.Convergence.PhysicalFeedbackWindows

/-! The original signed response iteration and the square root factors of
its actual solution. The index is the fixed spatial register: all these
coefficients are constant in the observation coordinate. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open scoped Classical BigOperators

/-- One simultaneous correction using the signed response matrix, with
the sign convention of registered_slot_feedback. -/
def registeredSignedStep {I : Type*} [Fintype I]
    (B : I → ℝ) (R₀ : I → I → ℝ) (t : I → ℝ) (i : I) : ℝ :=
  1 - (∑ j, t j * R₀ i j) / B i

/-- Finite trials computed before choosing any solution. -/
def registeredSignedTrial {I : Type*} [Fintype I]
    (B : I → ℝ) (R₀ : I → I → ℝ) : ℕ → I → ℝ
  | 0 => fun _ => 1
  | k+1 => registeredSignedStep B R₀ (registeredSignedTrial B R₀ k)

theorem registered_signed_step_bound {I : Type*} [Fintype I]
    (B : I → ℝ) (R₀ : I → I → ℝ) (floor : ∀ i, 0 < B i)
    {η : ℝ} (rows : ∀ i, ∑ j, |R₀ i j| ≤ η * B i)
    (x y : I → ℝ) {gap : ℝ} (nn : 0 ≤ gap) (bound : ∀ i, |x i - y i| ≤ gap)
    (i : I) :
    |registeredSignedStep B R₀ x i - registeredSignedStep B R₀ y i| ≤ η * gap := by
  have eq : registeredSignedStep B R₀ x i - registeredSignedStep B R₀ y i =
      (∑ j, (y j-x j)*R₀ i j) / B i := by
    simp only [registeredSignedStep,sub_mul,Finset.sum_sub_distrib,sub_div]
    ring
  rw [eq,abs_div,abs_of_pos (floor i)]
  apply (div_le_iff₀ (floor i)).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm η gap,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rows i) nn)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro j _
  rw [abs_mul,abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (bound j) (abs_nonneg _)

theorem registered_signed_trial_box {I : Type*} [Fintype I]
    (B : I → ℝ) (R₀ : I → I → ℝ) (floor : ∀ i, 0 < B i)
    {η : ℝ} (small : η < 1/2) (rows : ∀ i, ∑ j, |R₀ i j| ≤ η * B i)
    (k : ℕ) : ∀ i, |registeredSignedTrial B R₀ k i| ≤ 2 := by
  induction k with
  | zero => intro i; norm_num [registeredSignedTrial]
  | succ k ih =>
    intro i
    have h := registered_signed_step_bound B R₀ floor rows (registeredSignedTrial B R₀ k)
      (fun _ => 0) (by norm_num : (0:ℝ) ≤ 2) (fun j => by simpa only [sub_zero] using ih j) i
    have zero : registeredSignedStep B R₀ (fun _ => 0) i = 1 := by simp [registeredSignedStep]
    rw [zero] at h
    rw [registeredSignedTrial]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,small]

theorem registered_signed_trial_gap {I : Type*} [Fintype I]
    (B : I → ℝ) (R₀ : I → I → ℝ) (floor : ∀ i, 0 < B i)
    {η : ℝ} (nn : 0 ≤ η) (small : η < 1/2) (rows : ∀ i, ∑ j, |R₀ i j| ≤ η * B i)
    (u : I → ℝ) (close : ∀ i, |u i-1| ≤ η/(1-η))
    (solve : ∀ i, u i * B i = B i - ∑ j, u j * R₀ i j)
    (k : ℕ) : ∀ i, |u i-registeredSignedTrial B R₀ k i| ≤ η^k := by
  induction k with
  | zero =>
    intro i
    rw [registeredSignedTrial,pow_zero]
    exact (close i).trans ((div_le_one (by linarith only [small] : 0 < 1-η)).mpr
      (by linarith only [small]))
  | succ k ih =>
    intro i
    have fixed : registeredSignedStep B R₀ u i = u i := by
      apply (mul_right_cancel₀ (floor i).ne')
      rw [registeredSignedStep,sub_mul,one_mul,div_mul_cancel₀ _ (floor i).ne',solve i]
    have step := registered_signed_step_bound B R₀ floor rows u (registeredSignedTrial B R₀ k)
      (pow_nonneg nn _) ih i
    rw [fixed,← pow_succ'] at step
    exact step

#print axioms registered_signed_trial_gap

/-- The trial and the ultimate solution both stay in the upper half
of the unit interval or above it. Hence the square root costs no
exponent, even at a zero residual. -/
private theorem radial_sqrt_lipschitz {x y : ℝ}
    (px : 1/2 ≤ x) (py : 1/2 ≤ y) : |Real.sqrt x-Real.sqrt y| ≤ |x-y| := by
  have low {a : ℝ} (p : 1/2 ≤ a) : 1/2 ≤ Real.sqrt a := by
    have sq := Real.sq_sqrt ((by norm_num : (0:ℝ) ≤ 1/2).trans p)
    nlinarith only [sq,p,Real.sqrt_nonneg a]
  have den : 1 ≤ Real.sqrt x + Real.sqrt y := by linarith only [low px,low py]
  have diff : x-y = (Real.sqrt x-Real.sqrt y)*(Real.sqrt x+Real.sqrt y) := by
    calc
      _ = (Real.sqrt x)^2 - (Real.sqrt y)^2 := by
        rw [Real.sq_sqrt ((by norm_num : (0:ℝ) ≤ 1/2).trans px),
          Real.sq_sqrt ((by norm_num : (0:ℝ) ≤ 1/2).trans py)]
      _ = _ := by ring
  calc
    _ ≤ |Real.sqrt x-Real.sqrt y| * |Real.sqrt x+Real.sqrt y| :=
      le_mul_of_one_le_right (abs_nonneg _) (den.trans (le_abs_self _))
    _ = _ := by rw [← abs_mul,← diff]

/-- Use exactly the signed equation from the simultaneous Gram correction.
The lower bounds apply to every trial before taking any square roots. -/
theorem radial_signed_trial_factor {I : Type*} [Fintype I]
    (B : I → ℝ) (R : I → I → ℝ) (floor : ∀ i, 0 < B i)
    {d : ℝ} (dp : 0 < d) (narrow : d ≤ 1/4)
    (rows : ∀ i, ∑ j, |R i j| ≤ d*B i)
    (u : I → ℝ) (close : ∀ i, |u i-1| ≤ d/(1-d))
    (solve : ∀ i, u i * B i = B i - ∑ j, u j * R i j) (k : ℕ) :
    let t := registeredSignedTrial B R k
    ∀ i, 1/2 ≤ u i ∧ 1/2 ≤ t i ∧ Real.sqrt (u i) ≤ 2 ∧
      |Real.sqrt (u i)-Real.sqrt (t i)| ≤ d^k := by
  intro t i
  have tiny : d < 1/2 := narrow.trans_lt (by norm_num)
  have diff : d/(1-d) ≤ 1/2 :=
    (div_le_iff₀ (by linarith only [tiny] : 0 < 1-d)).mpr (by linarith only [narrow])
  have boxed := abs_le.mp ((close i).trans diff)
  have lo : 1/2 ≤ u i := by linarith only [boxed.1]
  have hi : Real.sqrt (u i) ≤ 2 := by
    have eq := Real.sq_sqrt ((by norm_num : (0:ℝ) ≤ 1/2).trans lo)
    nlinarith only [eq,boxed.2]
  have trial (m : ℕ) : 1/2 ≤ registeredSignedTrial B R m i := by
    cases m with
    | zero => norm_num [registeredSignedTrial]
    | succ m =>
      have prev := registered_signed_trial_box B R floor tiny rows m
      have bound := registered_signed_step_bound B R floor rows (registeredSignedTrial B R m)
        (fun _ => 0) (by norm_num : (0:ℝ) ≤ 2)
        (fun j => by simpa only [sub_zero] using prev j) i
      have unit : registeredSignedStep B R (fun _ => 0) i = 1 := by simp [registeredSignedStep]
      rw [unit] at bound
      rw [registeredSignedTrial]
      linarith only [(abs_le.mp bound).1,narrow]
  exact ⟨lo,trial k,hi,(radial_sqrt_lipschitz lo (trial k)).trans
    (registered_signed_trial_gap B R floor dp.le tiny rows u close solve k i)⟩

#print axioms registeredSignedStep
#print axioms registeredSignedTrial
#print axioms registered_signed_step_bound
#print axioms registered_signed_trial_box
#print axioms radial_signed_trial_factor

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
