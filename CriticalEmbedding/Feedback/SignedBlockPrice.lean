import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds
import CriticalEmbedding.Feedback.SignedBalance

/-! Reduce simultaneous gain selection to the prices of a finite
list of signed iterates and one terminal operator bound. -/

noncomputable section
open Set Function
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.Feedback
open Installation Convergence
variable {I : Type*} [Fintype I]
set_option maxHeartbeats 1800000

theorem signed_response_norm (B : I → ℝ) (R : I → I → ℝ)
    (pos : ∀ i, 0 < B i) {η : ℝ} (nn : 0 ≤ η)
    (rows : ∀ i, ∑ j, |R i j| ≤ η * B i) :
    ‖-signedResponse B R‖ ≤ η := by
  rw [norm_neg]
  apply ContinuousLinearMap.opNorm_le_bound _ nn
  intro u
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg nn (norm_nonneg u))).mpr
  intro i
  rw [signedResponse_apply,Real.norm_eq_abs,abs_div,abs_of_pos (pos i),div_le_iff₀ (pos i)]
  calc
    _ ≤ ∑ j, |u j * R i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ‖u‖ * |R i j| := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u j)
        (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (rows i) (norm_nonneg u)).trans_eq (by ring)

theorem signed_head_guard (L : (I → ℝ) →L[ℝ] (I → ℝ)) (small : ‖L‖ ≤ 1/4)
    (depth : ℕ) (positive : 0 < depth) :
    let update := fun u => (1 : I → ℝ) + L u
    ‖update^[depth] 0 - 1‖ + 2*‖L^depth‖ ≤ 1/2 := by
  intro update
  induction depth, positive using Nat.le_induction with
  | base =>
    rw [Function.iterate_one,pow_one]
    simp only [update,map_zero,add_zero,sub_self,norm_zero]
    linarith
  | succ k _ ih =>
    let u := update^[k] (0 : I → ℝ)
    have unit : ‖(1 : I → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      simp
    have sum : ‖u‖ ≤ ‖u-1‖+1 := by
      simpa only [sub_add_cancel] using (norm_add_le (u-1) (1:I → ℝ)).trans
        (add_le_add le_rfl unit)
    have first := (L.le_opNorm u).trans (mul_le_mul small sum (norm_nonneg u) (by norm_num))
    have last : ‖L^(k+1)‖ ≤ 1/4 * ‖L^k‖ := by
      rw [pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))
    rw [Function.iterate_succ_apply']
    change ‖1 + L u - 1‖ + 2*‖L^(k+1)‖ ≤ 1/2
    rw [add_sub_cancel_left]
    change ‖u-1‖+2*‖L^k‖ ≤ 1/2 at ih
    linarith only [first,last,ih]

theorem signed_head_sum (L : (I → ℝ) →L[ℝ] (I → ℝ)) (depth : ℕ) :
    (fun u => (1 : I → ℝ) + L u)^[depth] 0 =
      ∑ k ∈ Finset.range depth, (L^k) 1 := by
  induction depth with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih,Finset.sum_range_succ']
    simp only [map_sum,pow_succ',mul_apply_eq_comp,pow_zero,add_comm]
    rfl

#print axioms signed_response_norm
#print axioms signed_head_guard
#print axioms signed_head_sum

/-- The signed partial-sum tests and the old-jet tail price suffice.
The final operator is assembled in the same coefficient space. -/
theorem signed_block_price {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : (I → ℝ) →L[ℝ] (I → ℝ)) (depth : ℕ) (T : (I → ℝ) →L[ℝ] V)
    (bill : ℕ → ℝ) {η last : ℝ} (small : ‖L‖ ≤ η)
    (head : ∀ k < depth, ‖T ((L^k) 1)‖ ≤ bill k)
    (tail : 2*(‖T‖ * η^depth) ≤ last) :
    ‖T ((fun u => (1 : I → ℝ) + L u)^[depth] 0)‖ + 2 * ‖T.comp (L^depth)‖ ≤
      (∑ k ∈ Finset.range depth, bill k) + last := by
  rw [signed_head_sum, map_sum]
  apply add_le_add
  · exact (norm_sum_le ..).trans
      (Finset.sum_le_sum fun k hk => head k (Finset.mem_range.mp hk))
  · apply le_trans _ tail
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have powers (k : ℕ) : ‖L^k‖ ≤ ‖L‖^k := by
      induction k with
      | zero =>
        rw [pow_zero,pow_zero]
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro v
        rw [one_mul]
        exact le_rfl
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    exact (powers depth).trans (pow_le_pow_left₀ (norm_nonneg L) small depth)

variable {X V K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The cost of an observer is a sum over the live jets, not the
cardinality of the whole table times a global maximum. -/
theorem signedColumnJet_price (A : I → X → V) (w : {t : ℝ // 0<t})
    (k : ℕ) (z : X) :
    ‖signedColumnJet A w k z‖ ≤
      ∑ j, (w:ℝ)^k * ‖iteratedFDeriv ℝ k (A j) z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg w.property.le _) (norm_nonneg _))
  intro u
  change ‖(w:ℝ)^k • (∑ i, u i • iteratedFDeriv ℝ k (A i) z)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg w.property.le _)]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (pow_nonneg w.property.le k)).trans
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,mul_comm ‖u i‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _)) (pow_nonneg w.property.le _)

#print axioms signed_block_price
#print axioms signedColumnJet_price

/-- Purchase one gain with the prescribed jet budget. The hypothesis on
the signed iterates involves finitely many orders and the last row uses
only the given columns, with no unknown solution on the right. -/
theorem signed_gain_of_iterate_prices (B : I → ℝ) (R : I → I → ℝ)
    (pos : ∀ i, 0 < B i) {η : ℝ} (hn : 0 ≤ η) (small : η ≤ 1/4)
    (rows : ∀ i, ∑ j, |R i j| ≤ η * B i)
    (A : K → I → X → V) (O : K → Set X)
    (reg : ∀ a j x, x ∈ O a → ContDiffAt ℝ ∞ (A a j) x)
    (w : {s : ℝ // 0 < s}) (J depth : ℕ) (positive : 0 < depth)
    (bill : ℕ → ℝ) (last total : ℝ)
    (nn : ∀ _ : K, 0 ≤ total)
    (budget : (∑ k ∈ Finset.range depth, bill k) + last ≤ total)
    (part : ∀ k < depth, ∀ a,
      WeightedJetBound J w (O a) (fun z =>
        ∑ i, ((-signedResponse B R)^k) (1 : I → ℝ) i • A a i z) (bill k))
    (tail : ∀ a k, k ≤ J → ∀ z ∈ O a,
      2*((∑ i, (w:ℝ)^k * ‖iteratedFDeriv ℝ k (A a i) z‖) * η^depth) ≤ last) :
    ∃ u : I → ℝ, (∀ i, 1/2 ≤ u i ∧ u i ≤ 3/2) ∧
      (∀ i, u i * B i = B i - ∑ j, u j * R i j) ∧
      ∀ a, WeightedJetBound J w (O a) (fun z => ∑ j, u j • A a j z) total := by
  have price := signed_response_norm B R pos hn rows
  apply finite_signed_jet_balance B R pos A O reg w J depth total nn
    (signed_head_guard _ (price.trans small) depth positive)
  intro a k hk z hz
  apply le_trans _ budget
  apply signed_block_price _ depth _ bill price
  · intro j hj
    rw [signedColumnJet_norm (A a) w k z (fun l => reg a l z hz)]
    exact (part j hj a).2 k hk z hz
  · apply le_trans _ (tail a k hk z hz)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (signedColumnJet_price (A a) w k z) (pow_nonneg hn depth))
      (by norm_num)

#print axioms signed_gain_of_iterate_prices

/-- The number of iterations depends only on the exponents. Constants
come afterwards and may themselves depend on this number. -/
theorem signed_depth_entry {gain : ℝ} (positive : 0 < gain) (loss : ℝ) :
    ∃ depth : ℕ, 0 < depth ∧ ∀ C : ℝ, ∃ cap : {x : ℝ // 0 < x},
      ∀ a : ℝ, 0 < a → a ≤ (cap:ℝ) →
        let η := a^(gain/2)
        a ≤ 1/2 ∧ 0 ≤ η ∧ η ≤ 1/4 ∧ C * a^gain ≤ η ∧
          2*(a^(-loss) * η^depth) ≤ a^(9/8:ℝ) := by
  let e := gain/2
  have hp : 0 < e := half_pos positive
  obtain ⟨k,hk⟩ := exists_nat_gt ((loss + 17/8) / e)
  have he : loss + 17/8 ≤ e * ((k+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [(div_lt_iff₀ hp).mp hk,hp]
  refine ⟨k+1,Nat.succ_pos _,?_⟩
  intro C
  let A := max 1 |C|
  have big : 1 ≤ A := le_max_left ..
  have bought := fixedSourceThreshold_spec (zero_le_one.trans big) hp
    (by norm_num : (0:ℝ)<1/4)
  refine ⟨⟨min (1/2) (fixedSourceThreshold A e (1/4)),lt_min (by norm_num) bought.1⟩,?_⟩
  intro a ha early η
  have half : a ≤ 1/2 := early.trans (min_le_left ..)
  have unit : a ≤ 1 := half.trans (by norm_num)
  have gate : a ≤ fixedSourceThreshold A e (1/4) := early.trans (min_le_right ..)
  have np : 0 ≤ η := (Real.rpow_pos_of_pos ha _).le
  have small (x : ℝ) (nn : 0 ≤ x) (p : x ≤ A) : x * η ≤ 1/4 := by
    rw [mul_comm]
    simpa only [one_mul,pow_one] using bought.2.2 a 1 ha gate one_pos le_rfl 1 le_rfl x nn p
  refine ⟨half,np,by simpa using small 1 zero_le_one big,?_,?_⟩
  · have price : C*η ≤ 1 := (mul_le_mul_of_nonneg_right (le_abs_self C) np).trans
      ((small _ (abs_nonneg C) (le_max_right ..)).trans (by norm_num))
    have same : a^gain = η*η := by
      unfold η
      rw [← Real.rpow_add ha]
      congr 1
      ring
    rw [same,←mul_assoc]
    exact mul_le_of_le_one_left np price
  · have estimate : a^(-loss) * η^(k+1) ≤ a^(9/8:ℝ)*a := by
      unfold η
      rw [← Real.rpow_mul_natCast ha.le,← Real.rpow_add ha,
        show a^(9/8:ℝ)*a = a^((9/8:ℝ)+1) from by rw [Real.rpow_add ha,Real.rpow_one]]
      exact Real.rpow_le_rpow_of_exponent_ge ha unit (by unfold e at he; linarith only [he])
    calc
      _ ≤ 2*(a^(9/8:ℝ)*a) := mul_le_mul_of_nonneg_left estimate (by norm_num)
      _ = a^(9/8:ℝ) * (2*a) := by ring
      _ ≤ a^(9/8:ℝ) := mul_le_of_le_one_right (Real.rpow_nonneg ha.le _) (by linarith only [half])

#print axioms signed_depth_entry

/-- Fix the depth before knowing the coefficient C, the amplitude, the
number of sites, the charges or the test spaces. -/
theorem signed_balance_entry {gain : ℝ} (positive : 0 < gain) (loss : ℝ) :
    ∃ depth : ℕ, 0 < depth ∧ ∀ C : ℝ, ∃ cap : {x : ℝ // 0 < x},
      ∀ a : ℝ, 0 < a → a ≤ (cap:ℝ) →
      ∀ (I K X V : Type*) [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup V] [NormedSpace ℝ V]
        (B : I → ℝ) (R : I → I → ℝ), (∀ i, 0 < B i) →
        (∀ i, ∑ j, |R i j| ≤ (C * a^gain) * B i) →
        ∀ (A : K → I → X → V) (O : K → Set X),
        (∀ i j x, x ∈ O i → ContDiffAt ℝ ∞ (A i j) x) →
        ∀ (w : {s : ℝ // 0 < s}) (J : ℕ) (bill : ℕ → ℝ),
          (∀ k < depth, ∀ i, WeightedJetBound J w (O i) (fun z =>
            ∑ j, ((-signedResponse B R)^k) (1 : I → ℝ) j • A i j z) (bill k)) →
          (∀ i k, k ≤ J → ∀ z ∈ O i,
            (∑ j, (w:ℝ)^k * ‖iteratedFDeriv ℝ k (A i j) z‖) ≤ a^(-loss)) →
          ∃ u : I → ℝ, (∀ i, 1/2 ≤ u i ∧ u i ≤ 3/2) ∧
            (∀ i, u i * B i = B i - ∑ j, u j * R i j) ∧
            ∀ i, WeightedJetBound J w (O i) (fun z => ∑ j, u j • A i j z)
              ((∑ k ∈ Finset.range depth, bill k) + a^(9/8:ℝ)) := by
  obtain ⟨depth,dp,price⟩ := signed_depth_entry positive loss
  refine ⟨depth,dp,?_⟩
  intro C
  obtain ⟨cap,entry⟩ := price C
  refine ⟨cap,?_⟩
  intro a ha small I₀ K₀ X₀ V₀ fi xg xs vg vs B R floor rows A O reg w J bill part tail
  obtain ⟨_,nn,quarter,fit,error⟩ := entry a ha small
  apply signed_gain_of_iterate_prices B R floor nn quarter
    (fun i => (rows i).trans (mul_le_mul_of_nonneg_right fit (floor i).le))
    A O reg w J depth dp bill (a^(9/8:ℝ)) _ _ le_rfl part
  · intro i k hk z hz
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (tail i k hk z hz) (pow_nonneg nn depth))
      (by norm_num : (0:ℝ) ≤ 2)).trans error
  · intro i
    exact add_nonneg (Finset.sum_nonneg (fun k hk => (part k (Finset.mem_range.mp hk) i).1))
      (Real.rpow_nonneg ha.le _)

#print axioms signed_balance_entry

end CriticalEmbedding.Feedback
