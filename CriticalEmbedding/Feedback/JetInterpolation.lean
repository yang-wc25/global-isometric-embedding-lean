import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

/-! Width-weighted interpolation on full physical coordinates.
The input can have arbitrarily fine structure. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Metric
open Convergence Installation
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open scoped Classical ContDiff Topology BigOperators
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 200000
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

/-- A finite difference in one direction. The radius is measured in
units of the oscillation length. This estimate is global so a segment
may cross the boundary of the support. -/
private theorem registered_projection_first {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (sm : ContDiff ℝ ∞ f) (δ : Pos) {t : ℝ} (tp : 0 < t)
    {L U : ℝ} (low : ∀ x, ‖f x‖ ≤ L)
    (high : ∀ x, (δ:ℝ)^2 * ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ U) (x : X) :
    (δ:ℝ) * ‖fderiv ℝ f x‖ ≤ 2*L/t + t*U := by
  have dp := δ.property
  have ln := (norm_nonneg _).trans (low x)
  have un := (mul_nonneg (sq_nonneg _) (norm_nonneg (fderiv ℝ (fderiv ℝ f) x))).trans (high x)
  let r := (δ:ℝ)*t
  let K := U/(δ:ℝ)^2
  have rp : 0 < r := mul_pos dp tp
  have kp : 0 ≤ K := div_nonneg un (sq_nonneg _)
  let A := fderiv ℝ f x
  let g := fun y => f y - A (y-x)
  have gd (y : X) : HasFDerivAt g (fderiv ℝ f y - A) y := by
    have linear : HasFDerivAt (fun z => A (z-x)) A y := by
      have q := A.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
      rw [ContinuousLinearMap.comp_id] at q
      exact q
    exact ((sm.differentiable (by simp) y).hasFDerivAt).sub linear
  have one (y : X) (_ : y ∈ Metric.closedBall x r) :
      ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K :=
    (le_div_iff₀ (sq_pos_of_pos dp)).mpr ((mul_comm _ _).trans_le (high y))
  have center : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self rp.le
  have two (y : X) (hy : y ∈ Metric.closedBall x r) : ‖fderiv ℝ g y‖ ≤ K*r := by
    rw [(gd y).fderiv]
    have h := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (sm.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z) one center hy
    have len := Metric.mem_closedBall.mp hy
    rw [dist_eq_norm] at len
    exact h.trans (mul_le_mul_of_nonneg_left len kp)
  have val (y : X) (hy : y ∈ Metric.closedBall x r) : ‖A (y-x)‖ ≤ 2*L+K*r*r := by
    have h := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (gd z).differentiableAt) two center hy
    have len := Metric.mem_closedBall.mp hy
    rw [dist_eq_norm] at len
    have b := h.trans (mul_le_mul_of_nonneg_left len (mul_nonneg kp rp.le))
    have eq : A (y-x) = (f y-f x) - (g y-g x) := by
      simp only [g,sub_self,map_zero,sub_zero]
      abel
    rw [eq,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (low y) (low x))) b)
  have bound : ‖A‖ ≤ (2*L+K*r*r)/r := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    by_cases hu : u = 0
    · simp [hu]
    have up := norm_pos_iff.mpr hu
    let a := r/‖u‖
    have ap : 0 < a := div_pos rp up
    have hit : x + a • u ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ap.le]
      exact (div_mul_cancel₀ _ up.ne').le
    have h := val _ hit
    rw [add_sub_cancel_left,map_smul,norm_smul,Real.norm_of_nonneg ap.le] at h
    apply le_of_mul_le_mul_left _ ap
    exact h.trans_eq (by dsimp only [a]; field_simp [up.ne',rp.ne'] <;> ring)
  refine (mul_le_mul_of_nonneg_left bound dp.le).trans_eq ?_
  dsimp only [K,r]
  field_simp [dp.ne',tp.ne'] <;> ring

private theorem registered_projection_middle {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (sm : ContDiff ℝ ∞ f) (δ : Pos) {t : ℝ} (tp : 0 < t)
    (k : ℕ) {L U : ℝ}
    (low : ∀ x, (δ:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ ≤ L)
    (high : ∀ x, (δ:ℝ)^(k+2) * ‖iteratedFDeriv ℝ (k+2) f x‖ ≤ U)
    (x : X) :
    (δ:ℝ)^(k+1) * ‖iteratedFDeriv ℝ (k+1) f x‖ ≤ 2*L/t+t*U := by
  have dp := δ.property
  induction k generalizing V L U with
  | zero =>
    rw [zero_add,pow_one,norm_iteratedFDeriv_one]
    refine registered_projection_first f sm δ tp ?_ ?_ x
    · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using low
    intro y
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact high y
  | succ k ih =>
    have lo (y : X) : (δ:ℝ)^k * ‖iteratedFDeriv ℝ k (fderiv ℝ f) y‖ ≤ L/(δ:ℝ) := by
      rw [norm_iteratedFDeriv_fderiv,le_div_iff₀ dp,mul_right_comm,← pow_succ]
      exact low y
    have hi (y : X) : (δ:ℝ)^(k+2) * ‖iteratedFDeriv ℝ (k+2) (fderiv ℝ f) y‖ ≤ U/(δ:ℝ) := by
      rw [norm_iteratedFDeriv_fderiv,le_div_iff₀ dp,mul_right_comm,← pow_succ]
      exact high y
    have h := ih (fderiv ℝ f) (sm.fderiv_right (m:=∞) (by simp)) lo hi
    rw [norm_iteratedFDeriv_fderiv] at h
    rw [pow_succ,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right h dp.le).trans_eq
      (by field_simp [dp.ne',tp.ne'] <;> ring)

/-- Separate thresholds for the actual derivative orders. A bound at
orders zero and J suffices, with only finiteness of the intermediate
width-weighted derivatives used in the iteration. -/
theorem registered_projection_interpolation {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (sm : ContDiff ℝ ∞ f) (δ : Pos) (J : ℕ)
    (b : ℕ → ℝ) (positive : 0 < b 0) (mono : Monotone b)
    (ratio : ∀ k, k+2 ≤ J → ∃ t > (0:ℝ), 2*b k/t + t*b (k+2) ≤ b (k+1)/2)
    (low : ∀ x, ‖f x‖ ≤ b 0)
    (high : ∀ j ≤ J, ∀ x, (δ:ℝ)^j * ‖iteratedFDeriv ℝ j f x‖ ≤ b J) :
    ∀ j ≤ J, ∀ x, (δ:ℝ)^j * ‖iteratedFDeriv ℝ j f x‖ ≤ b j := by
  let P := b J/b 0
  have bp (k : ℕ) : 0 < b k := positive.trans_le (mono (Nat.zero_le _))
  have pn : 0 ≤ P := (div_pos (bp _) positive).le
  have iter (l : ℕ) : ∀ j ≤ J, ∀ x,
      (δ:ℝ)^j * ‖iteratedFDeriv ℝ j f x‖ ≤ (1+(1/2:ℝ)^l*P)*b j := by
    induction l with
    | zero =>
      intro j hj x
      refine (high j hj x).trans ?_
      rw [pow_zero,one_mul]
      exact (show b J = P*b 0 from (div_mul_cancel₀ _ positive.ne').symm).trans_le
        (mul_le_mul (le_add_of_nonneg_left zero_le_one) (mono (Nat.zero_le j))
          positive.le (add_nonneg zero_le_one pn))
    | succ l ih =>
      intro j hj x
      have keep : 1 ≤ 1+(1/2:ℝ)^(l+1)*P := le_add_of_nonneg_right (by positivity)
      by_cases last : j = J
      · subst j
        exact (high J le_rfl x).trans (le_mul_of_one_le_left (bp J).le keep)
      cases j with
      | zero =>
        rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
        exact (low x).trans (le_mul_of_one_le_left positive.le keep)
      | succ k =>
        have fit : k+2 ≤ J := by omega
        obtain ⟨t,tp,cut⟩ := ratio k fit
        have step := registered_projection_middle f sm δ tp k (ih k (by omega)) (ih (k+2) fit) x
        let Q := 1+(1/2:ℝ)^l*P
        have qp : 0 ≤ Q := by unfold Q; positivity
        refine step.trans ?_
        calc
          _ = Q*(2*b k/t + t*b (k+2)) := by dsimp only [Q]; ring
          _ ≤ Q*(b (k+1)/2) := mul_le_mul_of_nonneg_left cut qp
          _ ≤ _ := by
            have h := bp (k+1)
            dsimp only [Q]
            rw [pow_succ]
            linarith only [h]
  intro j hj x
  have tends : Tendsto (fun l : ℕ => (1+(1/2:ℝ)^l*P)*b j) atTop (𝓝 (b j)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)
    have c : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [zero_mul,add_zero,one_mul] using (c.add (h.mul_const P)).mul_const (b j)
  exact ge_of_tendsto tends (.of_forall (fun l => iter l j hj x))

#print axioms registered_projection_interpolation

/-- Increase every order by a factor at least λ. Adjacent factors
differ by 32, independently of the physical width. -/
def registeredProjectionBudget (J : ℕ) («λ₀» b₀ : ℝ) : ℕ → ℝ
  | 0 => b₀
  | k+1 => registeredProjectionBudget J «λ₀» b₀ k * («λ₀»*32^(J-(k+1)))

theorem registered_projection_budget (J : ℕ) {«λ₀» b₀ : ℝ} (large : 1 ≤ «λ₀») (pos : 0 < b₀) :
    let b := registeredProjectionBudget J «λ₀» b₀
    Monotone b ∧
    ∀ k, k+2 ≤ J → ∃ t > (0:ℝ), 2*b k/t + t*b (k+2) ≤ b (k+1)/2 := by
  intro b
  have lp := zero_lt_one.trans_le large
  have step (k : ℕ) : b (k+1) = b k * («λ₀»*32^(J-(k+1))) := rfl
  have bp (k : ℕ) : 0 < b k := by
    induction k with
    | zero => exact pos
    | succ k ih => rw [step]; positivity
  constructor
  · apply monotone_nat_of_le_succ
    intro k
    rw [step]
    exact le_mul_of_one_le_right (bp k).le
      (large.trans (le_mul_of_one_le_right lp.le (one_le_pow₀ (by norm_num))))
  intro k hk
  let r := «λ₀»*32^(J-(k+2))
  have rp : 0 < r := by unfold r; positivity
  have scale : b (k+1) = b k * (r*32) := by
    rw [step,show J-(k+1) = J-(k+2)+1 by omega,pow_succ]
    dsimp only [r]
    ring
  refine ⟨1/(4*r),by positivity,?_⟩
  rw [step (k+1),scale]
  change 2*b k/(1/(4*r)) + 1/(4*r)*(b k*(r*32)*r) ≤ b k*(r*32)/2
  exact le_of_eq (by field_simp [rp.ne'] <;> ring)

#print axioms registered_projection_budget


theorem registered_projection_budget_bounds (J : ℕ) {«λ₀» b₀ : ℝ}
    (lp : 0 < «λ₀») (bp : 0 < b₀) (j : ℕ) :
    let b := registeredProjectionBudget J «λ₀» b₀
    b₀*«λ₀»^j ≤ b j ∧ b j ≤ b₀*(«λ₀»*32^J)^j := by
  intro b
  induction j with
  | zero => simp [b,registeredProjectionBudget]
  | succ k ih =>
    have step : b (k+1) = b k * («λ₀»*32^(J-(k+1))) := rfl
    have nonneg : 0 ≤ b k := (mul_nonneg bp.le (pow_nonneg lp.le _)).trans ih.1
    rw [step,pow_succ,pow_succ,← mul_assoc,← mul_assoc b₀]
    exact ⟨mul_le_mul ih.1 (le_mul_of_one_le_right lp.le (one_le_pow₀ (by norm_num))) lp.le nonneg,
      mul_le_mul ih.2 (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) (Nat.sub_le _ _)) lp.le)
        (by positivity) (by positivity)⟩

#print axioms registered_projection_budget_bounds

/-- A fallback for any positive quote, even outside the uniform
small-amplitude interval. It uses the original high-order price once. -/
theorem registered_projection_any_scale {m J : ℕ} (higher : m < J)
    {P ε : ℝ} (ep : 0 < ε) :
    let «λ₀» := (max 1 (P*(32^J)^m/ε))^(((J-m:ℕ):ℝ)⁻¹)
    let b₀ := ε/(«λ₀»*32^J)^m
    1 ≤ «λ₀» ∧ 0 < b₀ ∧ P ≤ registeredProjectionBudget J «λ₀» b₀ J ∧
      registeredProjectionBudget J «λ₀» b₀ m ≤ ε := by
  intro «λ₀» b₀
  let cap := max 1 (P*(32^J)^m/ε)
  have large : 1 ≤ cap := le_max_left _ _
  have one : 1 ≤ «λ₀» := Real.one_le_rpow large (by positivity)
  have lp := zero_lt_one.trans_le one
  have bp : 0 < b₀ := div_pos ep (pow_pos (mul_pos lp (by positivity)) _)
  refine ⟨one,bp,?_,?_⟩
  · have power : «λ₀»^(J-m) = cap := Real.rpow_inv_natCast_pow
      (zero_le_one.trans large) (by omega)
    have paid : P*(32^J)^m ≤ ε*«λ₀»^(J-m) := by
      rw [power,mul_comm ε]
      exact (div_le_iff₀ ep).mp (le_max_right _ _)
    refine le_trans ?_ (registered_projection_budget_bounds J lp bp J).1
    have split : «λ₀»^J = «λ₀»^m*«λ₀»^(J-m) := by rw [← pow_add,Nat.add_sub_of_le higher.le]
    dsimp only [b₀]
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < («λ₀»*32^J)^m),mul_pow,split]
    calc
      _ = P*(32^J)^m*«λ₀»^m := by ring
      _ ≤ ε*«λ₀»^(J-m)*«λ₀»^m := mul_le_mul_of_nonneg_right paid (pow_nonneg lp.le _)
      _ = _ := by ring
  · exact (registered_projection_budget_bounds J lp bp m).2.trans_eq
      (div_mul_cancel₀ _ (by positivity : («λ₀»*32^J)^m ≠ 0))

#print axioms registered_projection_any_scale

/-- Convert a small value bound into a controlled jet at the true
sampling radius. The higher derivative price is allowed a fixed
negative power of the amplitude. The exponent spent does not depend on
the output order. -/
theorem sampled_jet_interpolation {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ) {a b C h : ℝ} (gap : 0 ≤ a+b) (cp : 0 < C) (hp : 0 < h) (unit : h ≤ 1)
    (d : Pos) (f : X → V) (sm : ContDiff ℝ ∞ f)
    (low : ∀ x, ‖f x‖ ≤ C*h^a)
    (high : WeightedJetBound (8*(J+1)) d univ f (C*h^(-b))) :
    let K := 8*(J+1)
    ForcingJet J d univ univ f ((C*(32^K)^J)*h^(a-(a+b)/8)) := by
  intro K
  let t := -(a+b)/(K:ℝ)
  let μ := h^t
  let initial := C*h^a
  let budget := registeredProjectionBudget K μ initial
  have KP : 0 < (K:ℝ) := by unfold K; positivity
  have nt : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gap) KP.le
  have lp : 1 ≤ μ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp unit nt
  have mp : 0 < μ := zero_lt_one.trans_le lp
  have ip : 0 < initial := mul_pos cp (Real.rpow_pos_of_pos hp _)
  have top : C*h^(-b) ≤ budget K := by
    apply le_trans _ (registered_projection_budget_bounds K mp ip K).1
    apply le_of_eq
    unfold initial μ
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le, mul_assoc,← Real.rpow_add hp]
    unfold t
    rw [div_mul_cancel₀ _ KP.ne',show a + -(a+b) = -b by ring]
  have rate : t*(J:ℝ) ≥ -(a+b)/8 := by
    have eq : t * ((J:ℝ)+1) = -(a+b)/8 := by
      unfold t K
      push_cast
      have nz : (J:ℝ)+1 ≠ 0 := by positivity
      field_simp
    rw [← eq]
    linarith
  have bottom : budget J ≤ C*(32^K)^J*h^(a-(a+b)/8) := by
    apply (registered_projection_budget_bounds K mp ip J).2.trans
    have width : h^a*μ^J ≤ h^(a-(a+b)/8) := by
      unfold μ
      rw [← Real.rpow_natCast,← Real.rpow_mul hp.le,← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_ge hp unit (by linarith)
    rw [mul_pow]
    unfold initial
    calc
      _ = C*(32^K)^J * (h^a*μ^J) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left width (by positivity)
  obtain ⟨mono,quot⟩ := registered_projection_budget K lp ip
  have price := registered_projection_interpolation f sm d K budget ip mono quot low
    (fun j hj x => (high.2 j hj x (mem_univ _)).trans top)
  refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),by positivity,?_⟩
  intro j hj x _
  exact (price j (by unfold K; omega) x).trans ((mono hj).trans bottom)

#print axioms sampled_jet_interpolation

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
