import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

/-! # Interpolation inside the original physical ball

Both difference points and every segment remain in the given open ball.
No extension of the field or derivative bound outside that ball is used.
The same field supplies the low, middle and high derivative readings.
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

/-- Move the two difference points inward, so the first derivative can
be read at every point of the original ball, including near its boundary. -/
theorem registered_ball_projection_first {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (c : X) (R δ : Pos) (sm : ContDiffOn ℝ ∞ f (ball c R))
    {t : ℝ} (tp : 0 < t) (fits : (δ:ℝ)*t ≤ (R:ℝ)/16)
    {L U : ℝ} (low : ∀ y ∈ ball c R, ‖f y‖ ≤ L)
    (high : ∀ y ∈ ball c R, (δ:ℝ)^2 * ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ U)
    (x : X) (hx : x ∈ ball c R) :
    (δ:ℝ) * ‖fderiv ℝ f x‖ ≤ 2*L/t + 3*t*U := by
  have dp := δ.property
  have ln := (norm_nonneg _).trans (low x hx)
  have un := (mul_nonneg (sq_nonneg _) (norm_nonneg (fderiv ℝ (fderiv ℝ f) x))).trans (high x hx)
  let r := (δ:ℝ)*t
  let K := U/(δ:ℝ)^2
  have rp : 0 < r := mul_pos dp tp
  have kp : 0 ≤ K := div_nonneg un (sq_nonneg _)
  have small : r ≤ (R:ℝ)/16 := fits
  let A := fderiv ℝ f x
  let g := fun y => f y - A (y-x)
  have reg : ContDiffOn ℝ ∞ (fderiv ℝ f) (ball c R) :=
    sm.fderiv_of_isOpen isOpen_ball (by simp)
  have gd (y : X) (hy : y ∈ ball c R) : HasFDerivAt g (fderiv ℝ f y - A) y := by
    have linear : HasFDerivAt (fun z => A (z-x)) A y := by
      have q := A.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
      rw [ContinuousLinearMap.comp_id] at q
      exact q
    exact ((sm.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.sub linear
  have one (y : X) (hy : y ∈ ball c R) : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K :=
    (le_div_iff₀ (sq_pos_of_pos dp)).mpr ((mul_comm _ _).trans_le (high y hy))
  let Z := ball c (R:ℝ) ∩ closedBall x (3*r)
  have convex : Convex ℝ Z := (convex_ball c (R:ℝ)).inter (convex_closedBall x (3*r))
  have two (y : X) (hy : y ∈ Z) : ‖fderiv ℝ g y‖ ≤ K*(3*r) := by
    rw [(gd y hy.1).fderiv]
    have estimate := (convex_ball c (R:ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (reg.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)) one hx hy.1
    have len := mem_closedBall.mp hy.2
    rw [dist_eq_norm] at len
    exact estimate.trans (mul_le_mul_of_nonneg_left len kp)
  let s := 2*r/(R:ℝ)
  have sp : 0 < s := div_pos (mul_pos (by norm_num) rp) R.property
  have sone : s < 1 := (div_lt_one R.property).mpr (by linarith only [small,R.property])
  have sR : s*(R:ℝ) = 2*r := div_mul_cancel₀ _ R.property.ne'
  let y₀ := c + (1-s) • (x-c)
  have hxnorm : ‖x-c‖ < (R:ℝ) := by simpa only [mem_ball,dist_eq_norm] using hx
  have inner : ‖y₀-c‖ < (R:ℝ)-2*r := by
    calc
      _ = (1-s)*‖x-c‖ := by
        simp only [y₀,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (sub_pos.mpr sone).le]
      _ < (1-s)*(R:ℝ) := mul_lt_mul_of_pos_left hxnorm (sub_pos.mpr sone)
      _ = _ := by rw [sub_mul,one_mul,sR]
  have nearby : ‖y₀-x‖ ≤ 2*r := by
    have shift : y₀-x = -(s • (x-c)) := by
      dsimp only [y₀]
      simp only [sub_smul,one_smul]
      abel
    rw [shift,norm_neg,norm_smul,Real.norm_of_nonneg sp.le]
    exact (mul_le_mul_of_nonneg_left hxnorm.le sp.le).trans_eq sR
  have y₀inside : y₀ ∈ Z := by
    refine ⟨mem_ball.mpr ?_,mem_closedBall.mpr ?_⟩
    · rw [dist_eq_norm]
      linarith only [inner,rp]
    · rw [dist_eq_norm]
      linarith only [nearby,rp]
  have bound : ‖A‖ ≤ (2*L+K*(3*r)*r)/r := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    by_cases hu : u = 0
    · simp [hu]
    have up := norm_pos_iff.mpr hu
    let a := r/‖u‖
    have ap : 0 < a := div_pos rp up
    let y₁ := y₀ + a • u
    have length : ‖a • u‖ = r := by
      rw [norm_smul,Real.norm_of_nonneg ap.le]
      exact div_mul_cancel₀ _ up.ne'
    have y₁inside : y₁ ∈ Z := by
      refine ⟨mem_ball.mpr ?_,mem_closedBall.mpr ?_⟩
      · rw [dist_eq_norm]
        have estimate : ‖y₁-c‖ ≤ ‖y₀-c‖ + r := by
          calc
            _ = ‖(y₀-c)+a • u‖ := by congr 1; dsimp only [y₁]; abel
            _ ≤ ‖y₀-c‖+‖a • u‖ := norm_add_le _ _
            _ = _ := by rw [length]
        linarith only [estimate,inner,rp]
      · rw [dist_eq_norm]
        calc
          _ = ‖(y₀-x)+a • u‖ := by congr 1; dsimp only [y₁]; abel
          _ ≤ ‖y₀-x‖+‖a • u‖ := norm_add_le _ _
          _ ≤ 2*r+r := add_le_add nearby length.le
          _ = 3*r := by ring
    have difference : ‖y₁-y₀‖ = r := by
      simpa only [y₁,add_sub_cancel_left] using length
    have remainder := convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (gd z hz.1).differentiableAt) two y₀inside y₁inside
    rw [difference] at remainder
    have identity : A (y₁-y₀) = (f y₁-f y₀) - (g y₁-g y₀) := by
      simp only [g,map_sub]
      abel
    have value : ‖A (y₁-y₀)‖ ≤ 2*L+K*(3*r)*r := by
      rw [identity,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (low y₁ y₁inside.1) (low y₀ y₀inside.1))) remainder)
    rw [show y₁-y₀ = a • u by simp only [y₁,add_sub_cancel_left],map_smul,
      norm_smul,Real.norm_of_nonneg ap.le] at value
    apply le_of_mul_le_mul_left _ ap
    exact value.trans_eq (by dsimp only [a]; field_simp [up.ne',rp.ne'] <;> ring)
  refine (mul_le_mul_of_nonneg_left bound dp.le).trans_eq ?_
  dsimp only [K,r]
  field_simp [dp.ne',tp.ne'] <;> ring

/-- The same local finite difference after any number of actual
derivatives. The output stays on the full original ball. -/
theorem registered_ball_projection_middle {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (c : X) (R δ : Pos) (sm : ContDiffOn ℝ ∞ f (ball c R))
    {t : ℝ} (tp : 0 < t) (fits : (δ:ℝ)*t ≤ (R:ℝ)/16)
    (k : ℕ) {L U : ℝ}
    (low : ∀ x ∈ ball c R, (δ:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ ≤ L)
    (high : ∀ x ∈ ball c R, (δ:ℝ)^(k+2) * ‖iteratedFDeriv ℝ (k+2) f x‖ ≤ U)
    (x : X) (hx : x ∈ ball c R) :
    (δ:ℝ)^(k+1) * ‖iteratedFDeriv ℝ (k+1) f x‖ ≤ 2*L/t+3*t*U := by
  have dp := δ.property
  induction k generalizing V L U with
  | zero =>
    rw [zero_add,pow_one,norm_iteratedFDeriv_one]
    refine registered_ball_projection_first f c R δ sm tp fits ?_ ?_ x hx
    · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using low
    intro y hy
    rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact high y hy
  | succ k ih =>
    have lo (y : X) (hy : y ∈ ball c R) :
        (δ:ℝ)^k * ‖iteratedFDeriv ℝ k (fderiv ℝ f) y‖ ≤ L/(δ:ℝ) := by
      rw [norm_iteratedFDeriv_fderiv,le_div_iff₀ dp,mul_right_comm,←pow_succ]
      exact low y hy
    have hi (y : X) (hy : y ∈ ball c R) :
        (δ:ℝ)^(k+2) * ‖iteratedFDeriv ℝ (k+2) (fderiv ℝ f) y‖ ≤ U/(δ:ℝ) := by
      rw [norm_iteratedFDeriv_fderiv,le_div_iff₀ dp,mul_right_comm,←pow_succ]
      exact high y hy
    have estimate := ih (fderiv ℝ f) (sm.fderiv_of_isOpen isOpen_ball (m:=∞) (by simp)) lo hi
    rw [norm_iteratedFDeriv_fderiv] at estimate
    rw [pow_succ,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right estimate dp.le).trans_eq
      (by field_simp [dp.ne',tp.ne'] <;> ring)

/-- Iterating the local three-order estimate uses only the given high
table on this ball. No supremum or regularity outside the ball is chosen. -/
theorem registered_ball_projection_interpolation {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (c : X) (R δ : Pos) (sm : ContDiffOn ℝ ∞ f (ball c R))
    (J : ℕ) (b : ℕ → ℝ) (positive : 0 < b 0) (mono : Monotone b)
    (ratio : ∀ k, k+2 ≤ J → ∃ t > (0:ℝ), (δ:ℝ)*t ≤ (R:ℝ)/16 ∧
      2*b k/t + 3*t*b (k+2) ≤ b (k+1)/2)
    (low : ∀ x ∈ ball c R, ‖f x‖ ≤ b 0)
    (high : ∀ j ≤ J, ∀ x ∈ ball c R,
      (δ:ℝ)^j * ‖iteratedFDeriv ℝ j f x‖ ≤ b J) :
    ∀ j ≤ J, ∀ x ∈ ball c R, (δ:ℝ)^j * ‖iteratedFDeriv ℝ j f x‖ ≤ b j := by
  let P := b J/b 0
  have bp (k : ℕ) : 0 < b k := positive.trans_le (mono (Nat.zero_le _))
  have pn : 0 ≤ P := (div_pos (bp _) positive).le
  have iter (l : ℕ) : ∀ j ≤ J, ∀ x ∈ ball c R,
      (δ:ℝ)^j * ‖iteratedFDeriv ℝ j f x‖ ≤ (1+(1/2:ℝ)^l*P)*b j := by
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
        rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
        exact (low x hx).trans (le_mul_of_one_le_left positive.le keep)
      | succ k =>
        have fit : k+2 ≤ J := by omega
        obtain ⟨t,tp,inside,cut⟩ := ratio k fit
        have step := registered_ball_projection_middle f c R δ sm tp inside k
          (ih k (by omega)) (ih (k+2) fit) x hx
        let Q := 1+(1/2:ℝ)^l*P
        have qp : 0 ≤ Q := by unfold Q; positivity
        refine step.trans ?_
        calc
          _ = Q*(2*b k/t + 3*t*b (k+2)) := by dsimp only [Q]; ring
          _ ≤ Q*(b (k+1)/2) := mul_le_mul_of_nonneg_left cut qp
          _ ≤ _ := by
            have h := bp (k+1)
            dsimp only [Q]
            rw [pow_succ]
            linarith only [h]
  intro j hj x hx
  have tends : Tendsto (fun l : ℕ => (1+(1/2:ℝ)^l*P)*b j) atTop (𝓝 (b j)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)
    have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [zero_mul,add_zero,one_mul] using (one.add (h.mul_const P)).mul_const (b j)
  exact ge_of_tendsto tends (.of_forall (fun l => iter l j hj x hx))

#print axioms registered_ball_projection_first
#print axioms registered_ball_projection_middle
#print axioms registered_ball_projection_interpolation

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
