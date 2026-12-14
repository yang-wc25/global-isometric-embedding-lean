import CriticalEmbedding.Feedback.BallJetInterpolation

/-! # Paid intermediate jets on the same physical ball

The numerical table precedes the field. Its difference steps fit inside
the original ball. A low table through order L and a high table through
L+J produce the actual middle derivatives of that same field.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Metric
open Convergence Installation
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

def registeredBallProjectionBudget (J : ℕ) (mu initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | k+1 => registeredBallProjectionBudget J mu initial k * (mu*1024^(J-(k+1)))

theorem registered_ball_projection_budget (J : ℕ) (R δ : Pos)
    (width : (δ:ℝ) ≤ R) {mu initial : ℝ} (large : 1 ≤ mu) (pos : 0 < initial) :
    let b := registeredBallProjectionBudget J mu initial
    Monotone b ∧ ∀ k, k+2 ≤ J → ∃ t > (0:ℝ), (δ:ℝ)*t ≤ (R:ℝ)/16 ∧
      2*b k/t+3*t*b (k+2) ≤ b (k+1)/2 := by
  intro b
  have mp := zero_lt_one.trans_le large
  have step (k : ℕ) : b (k+1) = b k * (mu*1024^(J-(k+1))) := rfl
  have bp (k : ℕ) : 0 < b k := by
    induction k with
    | zero => exact pos
    | succ k ih => rw [step]; positivity
  constructor
  · apply monotone_nat_of_le_succ
    intro k
    rw [step]
    exact le_mul_of_one_le_right (bp k).le
      (large.trans (le_mul_of_one_le_right mp.le (one_le_pow₀ (by norm_num))))
  intro k hk
  let r := mu*1024^(J-(k+2))
  have rp : 0 < r := by unfold r; positivity
  have one : 1 ≤ r := large.trans
    (le_mul_of_one_le_right mp.le (one_le_pow₀ (by norm_num)))
  have scale : b (k+1) = b k * (r*1024) := by
    rw [step,show J-(k+1) = J-(k+2)+1 by omega,pow_succ]
    dsimp only [r]
    ring
  have short : 1/(128*r) ≤ (1/128:ℝ) :=
    (div_le_iff₀ (by positivity : 0 < 128*r)).mpr (by linarith only [one])
  refine ⟨1/(128*r),by positivity,?_,?_⟩
  · calc
      _ ≤ (δ:ℝ)*(1/128) := mul_le_mul_of_nonneg_left short δ.property.le
      _ ≤ (R:ℝ)/16 := by linarith only [width,R.property]
  · rw [step (k+1),scale]
    change 2*b k/(1/(128*r)) + 3*(1/(128*r))*(b k*(r*1024)*r) ≤ b k*(r*1024)/2
    have value : 2*b k/(1/(128*r)) + 3*(1/(128*r))*(b k*(r*1024)*r) = 280*b k*r := by
      field_simp [rp.ne'] <;> ring
    rw [value]
    nlinarith only [mul_nonneg (bp k).le rp.le]

theorem registered_ball_projection_budget_bounds (J : ℕ) {mu initial : ℝ}
    (mp : 0 < mu) (ip : 0 < initial) (j : ℕ) :
    let b := registeredBallProjectionBudget J mu initial
    initial*mu^j ≤ b j ∧ b j ≤ initial*(mu*1024^J)^j := by
  intro b
  induction j with
  | zero => simp [b,registeredBallProjectionBudget]
  | succ k ih =>
    have step : b (k+1) = b k * (mu*1024^(J-(k+1))) := rfl
    have nonneg : 0 ≤ b k := (mul_nonneg ip.le (pow_nonneg mp.le _)).trans ih.1
    rw [step,pow_succ,pow_succ,←mul_assoc,←mul_assoc initial]
    exact ⟨mul_le_mul ih.1 (le_mul_of_one_le_right mp.le (one_le_pow₀ (by norm_num))) mp.le nonneg,
      mul_le_mul ih.2 (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1024) (Nat.sub_le _ _)) mp.le)
        (by positivity) (by positivity)⟩

/-- Begin the interpolation at the actual order L, without replacing
the original field by a separately chosen representative. -/
theorem registered_ball_projection_interpolation_from {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (c : X) (R δ : Pos) (sm : ContDiffOn ℝ ∞ f (ball c R))
    (L J : ℕ) (b : ℕ → ℝ) (positive : 0 < b 0) (mono : Monotone b)
    (ratio : ∀ k, k+2 ≤ J → ∃ t > (0:ℝ), (δ:ℝ)*t ≤ (R:ℝ)/16 ∧
      2*b k/t+3*t*b (k+2) ≤ b (k+1)/2)
    (low : ∀ x ∈ ball c R, (δ:ℝ)^L * ‖iteratedFDeriv ℝ L f x‖ ≤ b 0)
    (high : ∀ j ≤ J, ∀ x ∈ ball c R,
      (δ:ℝ)^(L+j) * ‖iteratedFDeriv ℝ (L+j) f x‖ ≤ b J) :
    ∀ j ≤ J, ∀ x ∈ ball c R,
      (δ:ℝ)^(L+j) * ‖iteratedFDeriv ℝ (L+j) f x‖ ≤ b j := by
  let P := b J/b 0
  have bp (k : ℕ) : 0 < b k := positive.trans_le (mono (Nat.zero_le _))
  have pn : 0 ≤ P := (div_pos (bp _) positive).le
  have iter (l : ℕ) : ∀ j ≤ J, ∀ x ∈ ball c R,
      (δ:ℝ)^(L+j) * ‖iteratedFDeriv ℝ (L+j) f x‖ ≤ (1+(1/2:ℝ)^l*P)*b j := by
    induction l with
    | zero =>
      intro j hj x hx
      refine (high j hj x hx).trans ?_
      rw [pow_zero,one_mul]
      exact (show b J = P*b 0 from (div_mul_cancel₀ _ positive.ne').symm).trans_le
        (mul_le_mul (le_add_of_nonneg_left zero_le_one) (mono (Nat.zero_le j))
          positive.le (add_nonneg zero_le_one pn))
    | succ l ih =>
      intro j hj x hx
      have keep : 1 ≤ 1+(1/2:ℝ)^(l+1)*P := le_add_of_nonneg_right (by positivity)
      by_cases last : j = J
      · subst j
        exact (high J le_rfl x hx).trans (le_mul_of_one_le_left (bp J).le keep)
      cases j with
      | zero =>
        simpa only [Nat.add_zero] using (low x hx).trans (le_mul_of_one_le_left positive.le keep)
      | succ k =>
        have fit : k+2 ≤ J := by omega
        obtain ⟨t,tp,inside,cut⟩ := ratio k fit
        have lower : ∀ y ∈ ball c R,
            (δ:ℝ)^(L+k) * ‖iteratedFDeriv ℝ (L+k) f y‖ ≤ (1+(1/2:ℝ)^l*P)*b k :=
          ih k (by omega)
        have upper : ∀ y ∈ ball c R,
            (δ:ℝ)^(L+k+2) * ‖iteratedFDeriv ℝ (L+k+2) f y‖ ≤ (1+(1/2:ℝ)^l*P)*b (k+2) := by
          intro y hy
          have same := congrArg (fun j : ℕ => (δ:ℝ)^j * ‖iteratedFDeriv ℝ j f y‖)
            (show L+k+2 = L+(k+2) by omega)
          exact same.trans_le (ih (k+2) fit y hy)
        have step := registered_ball_projection_middle f c R δ sm tp inside (L+k) lower upper x hx
        let Q := 1+(1/2:ℝ)^l*P
        have qp : 0 ≤ Q := by unfold Q; positivity
        have reduced : 2*(Q*b k)/t+3*t*(Q*b (k+2)) ≤ (1+(1/2:ℝ)^(l+1)*P)*b (k+1) := by
          calc
            _ = Q*(2*b k/t+3*t*b (k+2)) := by ring
            _ ≤ Q*(b (k+1)/2) := mul_le_mul_of_nonneg_left cut qp
            _ ≤ _ := by
              have h := bp (k+1)
              dsimp only [Q]
              rw [pow_succ]
              linarith only [h]
        have same := congrArg (fun j : ℕ => (δ:ℝ)^j * ‖iteratedFDeriv ℝ j f x‖)
          (show L+(k+1) = L+k+1 by omega)
        exact same.trans_le (step.trans reduced)
  intro j hj x hx
  have tends : Tendsto (fun l : ℕ => (1+(1/2:ℝ)^l*P)*b j) atTop (𝓝 (b j)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)
    have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [zero_mul,add_zero,one_mul] using (one.add (h.mul_const P)).mul_const (b j)
  exact ge_of_tendsto tends (.of_forall (fun l => iter l j hj x hx))

/-- Exact loss for any selected middle order m ≤ J. The coefficient
is independent of h, the field and the radius of the receiving ball. -/
theorem sampled_ball_jet_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L J m : ℕ) (jp : 0 < J) (middle : m ≤ J)
    {a b C h : ℝ} (gap : 0 ≤ a+b) (cp : 0 < C) (hp : 0 < h) (unit : h ≤ 1)
    (c : X) (R d : Pos) (width : (d:ℝ) ≤ R)
    (f : X → V) (sm : ContDiffOn ℝ ∞ f (ball c R))
    (low : ∀ x ∈ ball c R, (d:ℝ)^L * ‖iteratedFDeriv ℝ L f x‖ ≤ C*h^a)
    (high : ∀ j ≤ J, ∀ x ∈ ball c R,
      (d:ℝ)^(L+j) * ‖iteratedFDeriv ℝ (L+j) f x‖ ≤ C*h^(-b)) :
    let price := C*(1024^J)^m*h^(a-(a+b)*(m:ℝ)/(J:ℝ))
    C*h^a ≤ price ∧ ∀ j ≤ m, ∀ x ∈ ball c R,
      (d:ℝ)^(L+j) * ‖iteratedFDeriv ℝ (L+j) f x‖ ≤ price := by
  intro price
  let t := -(a+b)/(J:ℝ)
  let mu := h^t
  let initial := C*h^a
  let budget := registeredBallProjectionBudget J mu initial
  have JP : 0 < (J:ℝ) := by exact_mod_cast jp
  have nt : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gap) JP.le
  have one : 1 ≤ mu := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp unit nt
  have mp : 0 < mu := zero_lt_one.trans_le one
  have ip : 0 < initial := mul_pos cp (Real.rpow_pos_of_pos hp _)
  have top : C*h^(-b) ≤ budget J := by
    apply le_trans _ (registered_ball_projection_budget_bounds J mp ip J).1
    apply le_of_eq
    unfold initial mu
    rw [←Real.rpow_natCast,←Real.rpow_mul hp.le,mul_assoc,←Real.rpow_add hp]
    unfold t
    rw [div_mul_cancel₀ _ JP.ne',show a + -(a+b) = -b by ring]
  have bottom : budget m ≤ price := by
    refine (registered_ball_projection_budget_bounds J mp ip m).2.trans_eq ?_
    dsimp only [initial,mu,price]
    rw [mul_pow,←Real.rpow_natCast,←Real.rpow_mul hp.le]
    calc
      _ = C*(1024^J)^m*(h^a*h^(t*(m:ℝ))) := by ring
      _ = _ := by rw [←Real.rpow_add hp]; congr 2; dsimp only [t]; ring
  obtain ⟨mono,quot⟩ := registered_ball_projection_budget J R d width one ip
  have paid := registered_ball_projection_interpolation_from f c R d sm L J budget ip mono quot low
    (fun j hj x hx => (high j hj x hx).trans top)
  refine ⟨(mono (Nat.zero_le m)).trans bottom,?_⟩
  intro j hj x hx
  exact (paid j (hj.trans middle) x hx).trans ((mono hj).trans bottom)

/-- The true local jet, including all orders below L, follows from
the two already purchased tables of the original field. -/
theorem sampled_ball_jet_interpolation_from {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L J m : ℕ) (jp : 0 < J) (middle : m ≤ J)
    {a b C h : ℝ} (gap : 0 ≤ a+b) (cp : 0 < C) (hp : 0 < h) (unit : h ≤ 1)
    (c : X) (R d : Pos) (width : (d:ℝ) ≤ R)
    (f : X → V) (sm : ContDiffOn ℝ ∞ f (ball c R))
    (low : WeightedJetBound L d (ball c R) f (C*h^a))
    (high : WeightedJetBound (L+J) d (ball c R) f (C*h^(-b))) :
    ForcingJet (L+m) d (ball c R) (ball c R) f
      (C*(1024^J)^m*h^(a-(a+b)*(m:ℝ)/(J:ℝ))) := by
  have paid := sampled_ball_jet_bounds L J m jp middle gap cp hp unit c R d width f sm
    (fun x hx => low.2 L le_rfl x hx)
    (fun j hj x hx => high.2 (L+j) (Nat.add_le_add_left hj L) x hx)
  refine ⟨sm,sm.of_le (by simp),by positivity,?_⟩
  intro k hk x hx
  by_cases small : k ≤ L
  · exact (low.2 k small x hx).trans paid.1
  · have eqn : k = L+(k-L) := by omega
    have count : k-L ≤ m := by omega
    exact (congrArg (fun j : ℕ => (d:ℝ)^j * ‖iteratedFDeriv ℝ j f x‖) eqn).trans_le
      (paid.2 (k-L) count x hx)

#print axioms registered_ball_projection_budget
#print axioms registered_ball_projection_budget_bounds
#print axioms registered_ball_projection_interpolation_from
#print axioms sampled_ball_jet_bounds
#print axioms sampled_ball_jet_interpolation_from

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
