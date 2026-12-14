import CriticalEmbedding.Installation.Bridges
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
Balance on the actual signed iteration. The argument uses arithmetic means
of the orbit and the minimum of its displacement on a compact convex set.
It does not assume that absolute column sums form a contraction.
-/

noncomputable section
namespace CriticalEmbedding.Feedback
open Set Filter Function
open scoped BigOperators ContDiff Topology
open Installation

set_option maxHeartbeats 1300000

/-- An affine iteration with one orbit in a compact convex set has a
fixed point in that set. Only the observed orbit must obey the bounds. -/
theorem fixed_of_bounded_signed_orbit {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : Set Y) (compact : IsCompact K) (convex : Convex ℝ K)
    (L : Y →L[ℝ] Y) (b : Y) (v : ℕ → Y)
    (step : ∀ j, v (j+1) = b + L (v j))
    (paid : ∀ j, v j ∈ K) : ∃ u ∈ K, u = b + L u := by
  let gap := fun u => ‖b + L u - u‖
  have continuous : Continuous gap :=
    ((continuous_const.add L.continuous).sub continuous_id).norm
  obtain ⟨u, hu, best⟩ := compact.exists_isMinOn ⟨_,paid 0⟩ continuous.continuousOn
  refine ⟨u,hu,?_⟩
  by_contra bad
  have pos : 0 < gap u := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm bad))
  obtain ⟨C,bound⟩ := compact.exists_bound_of_continuousOn
    (f:=fun x => x - v 0) (continuous_id.sub continuous_const).continuousOn
  obtain ⟨N,large⟩ := exists_nat_gt (max 0 (C/gap u))
  have np : (0:ℝ) < N := (le_max_left _ _).trans_lt large
  let w := (N:ℝ)⁻¹
  let I := Finset.range N
  have sum : ∑ _j ∈ I, w = 1 := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_inv_cancel₀ np.ne']
  let a := ∑ j ∈ I, w • v j
  have inside : a ∈ K :=
    convex.sum_mem (w:=fun _ => w) (z:=v) (fun _ _ => (inv_pos.mpr np).le)
      sum (fun j _ => paid j)
  have telescope : b + L a - a = w • (v N - v 0) := by
    calc
      _ = (∑ _j ∈ I, w • b) + (∑ j ∈ I, w • L (v j)) - (∑ j ∈ I, w • v j) := by
        rw [← Finset.sum_smul,sum,one_smul]
        simp only [a,map_sum,map_smul]
      _ = ∑ j ∈ I, w • (v (j+1)-v j) := by
        rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [step, smul_sub, smul_add]
      _ = _ := by rw [← Finset.smul_sum,Finset.sum_range_sub]
  have smaller : gap a < gap u := by
    unfold gap
    rw [telescope,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr np)]
    have low : C / gap u < N := (le_max_right _ _).trans_lt large
    apply (inv_mul_lt_iff₀ np).mpr
    exact (bound _ (paid N)).trans_lt ((div_lt_iff₀ pos).mp low)
  exact (not_lt_of_ge (best inside)) smaller

#print axioms fixed_of_bounded_signed_orbit

section SignedRows

variable {I T : Type*} [Fintype I] {Y : T → Type*}
  [∀ t, NormedAddCommGroup (Y t)] [∀ t, NormedSpace ℝ (Y t)]

/-- Scale only by the positive diagonal of the same physical response.
Signs and all cancellations in the complete row are retained. -/
def signedResponse (B : I → ℝ) (R : I → I → ℝ) : (I → ℝ) →L[ℝ] (I → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u i => (∑ j, u j * R i j) / B i
    map_add' := by
      intro u v
      funext i
      simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,add_div]
    map_smul' := by
      intro r u
      funext i
      simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,
        ← Finset.mul_sum,mul_div_assoc] }

theorem signedResponse_apply (B : I → ℝ) (R : I → I → ℝ) (u : I → ℝ) (i : I) :
    signedResponse B R u i = (∑ j, u j * R i j) / B i := rfl

/-- The orbit starts at the unmodified real gains. -/
def signedIterate (B : I → ℝ) (R : I → I → ℝ) (j : ℕ) : I → ℝ :=
  (fun u => 1 - signedResponse B R u)^[j] (1 : I → ℝ)

theorem signedIterate_succ (B : I → ℝ) (R : I → I → ℝ) (j : ℕ) :
    signedIterate B R (j+1) = 1 - signedResponse B R (signedIterate B R j) :=
  Function.iterate_succ_apply' _ _ _

/-- One simultaneous choice of the gain for the full family of tests.
Bounds need only be checked after assembling each signed observation. -/
theorem signed_balance (B : I → ℝ) (R : I → I → ℝ)
    (pos : ∀ i, 0 < B i) (read : ∀ t, (I → ℝ) →L[ℝ] Y t)
    (limit : T → ℝ) (eps : ℝ) (nonneg : 0 ≤ eps)
    (seed : ∀ t, ‖read t 1‖ ≤ limit t)
    (returns : ∀ k : ℕ, let u := signedIterate B R k
      (∀ i, |u i - 1| ≤ eps) →
      (∀ t, ‖read t u‖ ≤ limit t) →
      (∀ i, |∑ j, u j * R i j| ≤ eps * B i) ∧
        ∀ t, ‖read t 1 - read t (signedResponse B R u)‖ ≤ limit t) :
    ∃ u : I → ℝ, (∀ i, |u i - 1| ≤ eps) ∧
      (∀ i, u i * B i = B i - ∑ j, u j * R i j) ∧ ∀ t, ‖read t u‖ ≤ limit t := by
  let lo : I → ℝ := fun _ => 1-eps
  let hi : I → ℝ := fun _ => 1+eps
  let K := Icc lo hi ∩ ⋂ t, (read t) ⁻¹' Metric.closedBall 0 (limit t)
  have compact : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_iInter fun t =>
      Metric.isClosed_closedBall.preimage (read t).continuous)
  have cv : Convex ℝ K :=
    (convex_Icc lo hi).inter (convex_iInter fun t =>
      (convex_closedBall _ _).linear_preimage (read t).toLinearMap)
  have mem (u : I → ℝ) : u ∈ K ↔
      (∀ i, |u i - 1| ≤ eps) ∧ ∀ t, ‖read t u‖ ≤ limit t := by
    simp only [K,mem_inter_iff,mem_Icc,mem_iInter,mem_preimage,Metric.mem_closedBall,dist_zero_right]
    apply and_congr_left'
    constructor
    · intro h i
      have low : 1 - eps ≤ u i := h.1 i
      have high : u i ≤ 1 + eps := h.2 i
      rw [abs_le]
      constructor <;> linarith
    · intro h
      constructor
      · intro i
        change 1 - eps ≤ u i
        linarith only [(abs_le.mp (h i)).1]
      · intro i
        change u i ≤ 1 + eps
        linarith only [(abs_le.mp (h i)).2]
  let A := signedResponse B R
  let F : (I → ℝ) → I → ℝ := fun u => 1 - A u
  let path := fun k : ℕ => F^[k] (1 : I → ℝ)
  have first : (1 : I → ℝ) ∈ K :=
    (mem 1).mpr ⟨fun i => by simpa using nonneg,seed⟩
  have stable (j : ℕ) (hu : path j ∈ K) : F (path j) ∈ K := by
    let u := path j
    obtain ⟨small,price⟩ := (mem u).mp hu
    obtain ⟨bound,cost⟩ := returns j small price
    apply (mem _).mpr
    constructor
    · intro i
      change |1 - (∑ j, u j * R i j) / B i - 1| ≤ eps
      rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_div, abs_of_pos (pos i)]
      exact (div_le_iff₀ (pos i)).mpr (bound i)
    · intro t
      unfold F
      rw [map_sub]
      exact cost t
  have next (j : ℕ) : path (j+1) = F (path j) := Function.iterate_succ_apply' F j 1
  have all (j : ℕ) : path j ∈ K := by
    induction j with
    | zero => exact first
    | succ j h => rw [next]; exact stable _ h
  obtain ⟨u,hu,eq⟩ := fixed_of_bounded_signed_orbit K compact cv (-A) 1 path
    (fun j => by rw [next]; rfl) all
  obtain ⟨small,paid⟩ := (mem u).mp hu
  refine ⟨u,small,?_,paid⟩
  intro i
  have row : u i = 1 - (∑ j, u j * R i j) / B i := congrFun eq i
  calc
    _ = (1 - (∑ j, u j * R i j) / B i) * B i := congrArg (· * B i) row
    _ = _ := by rw [sub_mul,one_mul,div_mul_cancel₀ _ (pos i).ne']

end SignedRows

#print axioms signed_balance

section ActualJets

variable {I K X V : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def signedColumnJet (A : I → X → V) (width : ℝ) (k : ℕ) (x : X) :
    (I → ℝ) →L[ℝ] (X [×k]→L[ℝ] V) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => width^k • ∑ i, u i • iteratedFDeriv ℝ k (A i) x
    map_add' := by
      intro u v
      simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,smul_add]
    map_smul' := by
      intro r u
      simp only [Pi.smul_apply,RingHom.id_apply]
      rw [smul_comm r (width^k)]
      simp only [Finset.smul_sum,smul_smul,smul_eq_mul] }

theorem signedColumnJet_norm (A : I → X → V) (width : {r : ℝ // 0 < r})
    (k : ℕ) (x : X) (reg : ∀ j, ContDiffAt ℝ ∞ (A j) x) (u : I → ℝ) :
    ‖signedColumnJet A width k x u‖ =
      (width:ℝ)^k * ‖iteratedFDeriv ℝ k (fun z => ∑ j, u j • A j z) x‖ := by
  have eq : iteratedFDeriv ℝ k (fun z => ∑ j, u j • A j z) x =
      ∑ j, u j • iteratedFDeriv ℝ k (A j) x := by
    have smooth (i : I) (_ : i ∈ (Finset.univ : Finset I)) :
        ContDiffAt ℝ k (fun z => u i • A i z) x :=
      ((reg i).of_le (by simp)).const_smul _
    rw [iteratedFDeriv_fun_sum_apply smooth]
    apply Finset.sum_congr rfl
    intro i _
    exact iteratedFDeriv_const_smul_apply' ((reg i).of_le (by simp))
  rw [eq]
  change ‖(width:ℝ)^k • (∑ i, u i • iteratedFDeriv ℝ k (A i) x)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg width.property.le _)]

#print axioms signedColumnJet_norm
/-- All observer derivatives are kept on a single gain vector. An
unweighted column sum and the signed correction are priced separately.
The correction is tested only on the paid positive band. -/
theorem signed_jet_balance (B : I → ℝ) (R : I → I → ℝ)
    (pos : ∀ i, 0 < B i) (A : K → I → X → V) (O : K → Set X)
    (reg : ∀ a j x, x ∈ O a → ContDiffAt ℝ ∞ (A a j) x)
    (w : {v : ℝ // 0 < v}) (J : ℕ) {base extra eps : ℝ} (hn : 0 ≤ extra) (hε : 0 ≤ eps)
    (seed : ∀ a, WeightedJetBound J w (O a) (fun z => ∑ j, A a j z) base)
    (returns : ∀ k : ℕ, let u := signedIterate B R k
      (∀ i, |u i - 1| ≤ eps) →
      (∀ a, WeightedJetBound J w (O a) (fun z => ∑ j, u j • A a j z) (base + extra)) →
      (∀ i, |∑ j, u j * R i j| ≤ eps * B i) ∧
        ∀ a, WeightedJetBound J w (O a)
          (fun z => ∑ i, ((∑ j, u j * R i j) / B i) • A a i z) extra) :
    ∃ u : I → ℝ, (∀ i, |u i - 1| ≤ eps) ∧
      (∀ i, u i * B i = B i - ∑ j, u j * R i j) ∧
      ∀ a, WeightedJetBound J w (O a) (fun z => ∑ j, u j • A a j z) (base + extra) := by
  let Test := Σ a : K, Fin (J+1) × ↥(O a)
  let Space := fun t : Test => X [×t.2.1.val]→L[ℝ] V
  let read : ∀ t : Test, (I → ℝ) →L[ℝ] Space t :=
    fun t => signedColumnJet (A t.1) w t.2.1.val t.2.2.val
  have normRead (u : I → ℝ) (t : Test) : ‖read t u‖ =
      (w:ℝ)^t.2.1.val * ‖iteratedFDeriv ℝ t.2.1.val (fun z => ∑ j, u j • A t.1 j z) t.2.2.val‖ :=
    signedColumnJet_norm _ w _ _ (fun j => reg _ j _ t.2.2.property) u
  have cost (u : I → ℝ) {D₀ : ℝ} (positive : ∀ _ : K, 0 ≤ D₀) :
      (∀ t, ‖read t u‖ ≤ D₀) ↔
      ∀ a, WeightedJetBound J w (O a) (fun z => ∑ j, u j • A a j z) D₀ := by
    constructor
    · intro paid a
      refine ⟨positive a,?_⟩
      intro k hk x hx
      let t : Test := ⟨a,⟨k,Nat.lt_succ_of_le hk⟩,⟨x,hx⟩⟩
      exact (normRead u t).symm.trans_le (paid t)
    · intro paid t
      rw [normRead]
      exact (paid t.1).2 _ (Nat.le_of_lt_succ t.2.1.isLt) _ t.2.2.property
  have original : ∀ t, ‖read t 1‖ ≤ base := by
    apply (cost 1 (fun a => (seed a).1)).mpr
    simpa only [Pi.one_apply,one_smul] using seed
  have positive (a : K) := add_nonneg (seed a).1 hn
  obtain ⟨u,range,solved,paid⟩ := signed_balance (Y:=Space) B R pos read
    (fun _ => base+extra) eps hε (fun t => (original t).trans (le_add_of_nonneg_right hn))
    (fun k close accepted => by
      let v := signedIterate B R k
      obtain ⟨row,price⟩ := returns k close ((cost v positive).mp accepted)
      refine ⟨row,?_⟩
      have charged := (cost (signedResponse B R v) (fun _ => hn)).mpr price
      exact fun t => (norm_sub_le _ _).trans (add_le_add (original t) (charged t)))
  exact ⟨u,range,solved,(cost u positive).mp paid⟩

#print axioms signed_jet_balance

end ActualJets
section SignedBlock
variable {I : Type*} [Fintype I]

/-- Affine iteration started at zero and its linear response. The
cancellations in the chosen block are taken before the operator norm. -/
theorem finite_signed_balance (B : I → ℝ) (R : I → I → ℝ)
    (pos : ∀ i, 0 < B i) (depth : ℕ) {eps : ℝ} (small : eps ≤ 1/2) :
    let L := -signedResponse B R
    let update := fun u => (1 : I → ℝ) + L u
    let head := update^[depth] 0
    let block := L^depth
    ‖head - 1‖ + 2*‖block‖ ≤ eps →
    ∃ u : I → ℝ, ‖u-1‖ ≤ eps ∧
      (∀ i, u i * B i = B i - ∑ j, u j * R i j) ∧
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (T : (I → ℝ) →L[ℝ] V), ‖T u‖ ≤ ‖T head‖ + 2*‖T.comp block‖ := by
  intro L update head block priced
  have contract : ‖block‖ < 1 := by
    linarith only [small,priced,norm_nonneg (head-1)]
  let ball := Metric.closedBall (0 : I → ℝ) 2
  let F := fun x => head + block x
  have price (x) (hx : x ∈ ball) : ‖F x-1‖ ≤ eps := by
    have xsmall : ‖x‖ ≤ 2 := by simpa [ball] using hx
    have step := (block.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left xsmall (norm_nonneg block))
    have eq : F x - 1 = (head-1) + block x := by unfold F; abel
    rw [eq]
    exact (norm_add_le _ _).trans (by linarith only [step,priced])
  have fits (x) (hx : x ∈ ball) : F x ∈ ball := by
    have unit : ‖(1 : I → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      simp
    have est := norm_add_le (F x - 1) (1 : I → ℝ)
    rw [sub_add_cancel] at est
    rw [show ball = Metric.closedBall (0 : I → ℝ) 2 from rfl,
      Metric.mem_closedBall,dist_zero_right]
    linarith only [price x hx,small,unit,est]
  have orbit (j : ℕ) : F^[j] 0 ∈ ball := by
    induction j with
    | zero => exact Metric.mem_closedBall_self (by norm_num)
    | succ j h => rw [Function.iterate_succ_apply']; exact fits _ h
  obtain ⟨u,hu,fixed⟩ := fixed_of_bounded_signed_orbit ball (isCompact_closedBall _ _)
    (convex_closedBall _ _) block head (fun j => F^[j] 0)
    (fun j => Function.iterate_succ_apply' F j 0) orbit
  change u = F u at fixed
  have unique (v) (hv : v = F v) : u = v := by
    by_contra different
    have id : u-v = block (u-v) := by
      calc
        _ = (head+block u) - (head+block v) := congrArg₂ (· - ·) fixed hv
        _ = _ := by rw [map_sub]; abel
    have leak := (block.le_opNorm (u-v)).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr different)) contract)
    exact (ne_of_lt leak) (congrArg norm id.symm)
  have formula (k : ℕ) (x : I → ℝ) :
      update^[k] x = update^[k] 0 + (L^k) x := by
    induction k with
    | zero => simp
    | succ j h =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',h,pow_succ']
      simp only [update,map_add,mul_apply_eq_comp,add_assoc]
  have iter (x) : update^[depth] x = F x := formula depth x
  have successor : update u = F (update u) := by
    rw [← iter, ← Function.iterate_succ_apply, Function.iterate_succ_apply', iter u, ← fixed]
  have steady := unique _ successor
  refine ⟨u, fixed.symm ▸ price u hu, ?_, ?_⟩
  · intro i
    have row : u i = 1 + -((∑ j, u j * R i j) / B i) := congrFun steady i
    calc
      _ = (1 + -((∑ j, u j * R i j) / B i)) * B i := congrArg (· * B i) row
      _ = _ := by rw [add_mul,one_mul,neg_mul,div_mul_cancel₀ _ (pos i).ne',sub_eq_add_neg]
  intro V a b T
  have bound : ‖u‖ ≤ 2 := by simpa [ball] using hu
  calc
    ‖T u‖ = ‖T head + T (block u)‖ := by rw [← map_add]; exact congrArg (fun y => ‖T y‖) fixed
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (by
      rw [mul_comm (2:ℝ)]
      exact ((T.comp block).le_opNorm u).trans
        (mul_le_mul_of_nonneg_left bound (norm_nonneg _))))

end SignedBlock
#print axioms finite_signed_balance

section FiniteObserver
variable {I K X V : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The finite table test uses the signed response before taking norms,
also on the last block. The number of columns and the observation domain
may be empty. -/
theorem finite_signed_jet_balance (B : I → ℝ) (R : I → I → ℝ)
    (pos : ∀ i, 0 < B i) (A : K → I → X → V) (O : K → Set X)
    (reg : ∀ a j x, x ∈ O a → ContDiffAt ℝ ∞ (A a j) x)
    (w : {v : ℝ // 0 < v}) (J depth : ℕ) (total : ℝ) (nn : ∀ _ : K, 0 ≤ total) :
    let L := -signedResponse B R
    let update := fun u => (1 : I → ℝ) + L u
    let head := update^[depth] 0
    let block := L^depth
    ‖head - 1‖ + 2*‖block‖ ≤ 1/2 →
    (∀ a k, k ≤ J → ∀ z ∈ O a,
      let T := signedColumnJet (A a) w k z
      ‖T head‖ + 2 * ‖T.comp block‖ ≤ total) →
    ∃ u : I → ℝ, (∀ i, 1/2 ≤ u i ∧ u i ≤ 3/2) ∧
      (∀ i, u i * B i = B i - ∑ j, u j * R i j) ∧
      ∀ a, WeightedJetBound J w (O a) (fun z => ∑ j, u j • A a j z) total := by
  intro L update head block size test
  obtain ⟨u,inBox,solution,price⟩ := finite_signed_balance B R pos depth le_rfl size
  refine ⟨u,?_,solution,?_⟩
  · intro i
    have point := (norm_le_pi_norm (u-1) i).trans inBox
    rw [Pi.sub_apply,Pi.one_apply,Real.norm_eq_abs,abs_le] at point
    constructor <;> linarith
  intro a
  refine ⟨nn a,?_⟩
  intro k hk z hz
  rw [← signedColumnJet_norm (A a) w k z (fun j => reg a j z hz) u]
  exact (price _).trans (test a k hk z hz)

end FiniteObserver
#print axioms finite_signed_jet_balance

end CriticalEmbedding.Feedback
