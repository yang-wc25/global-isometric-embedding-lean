import CriticalEmbedding.Feedback.PhysicalColumnSum
import CriticalEmbedding.Feedback.SignedBlockPrice

/-! Absolute response and tail bounds on the original pair of widths.
The centre profiles may be different at every node. -/

noncomputable section
open Set Function
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.Feedback
open Convergence Installation
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
variable {n stage : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => E n
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {t : ℝ // 0 < t}

theorem native_width_identities (par : PhysicalFeedbackParameters n stage)
    {a : ℝ} (ha : 0 < a) (small : a ≤ 1)
    (d v w : Pos) (fd : (d:ℝ) = Real.sqrt (a^(blockExponent stage + 2*par.β)))
    (fv : (v:ℝ) = Real.sqrt (a^blockExponent stage))
    (fw : (w:ℝ) = 33*a^(blockExponent stage/2-blockExponent stage/640)/128) :
    (v:ℝ)/d = a^(-par.β) ∧ (d:ℝ) ≤ v ∧
    (d:ℝ)/w ≤ 128/33 * a^(blockExponent stage/640) := by
  let e := blockExponent stage
  have pos : 0 < a^par.β := Real.rpow_pos_of_pos ha _
  have eq : (d:ℝ) = (v:ℝ) * a^par.β := by
    have sqr : a^(2*par.β) = (a^par.β)^2 := by rw [two_mul, Real.rpow_add ha, sq]
    rw [fd,fv,Real.rpow_add ha,sqr, Real.sqrt_mul (Real.rpow_nonneg ha.le _),
      Real.sqrt_sq pos.le]
  have le : (d:ℝ) ≤ v :=
    eq.trans_le (mul_le_of_le_one_right v.property.le (Real.rpow_le_one ha.le small par.beta_pos.le))
  refine ⟨?_,le,?_⟩
  · rw [eq,div_mul_eq_div_div,div_self v.property.ne',one_div,Real.rpow_neg ha.le]
  · apply (div_le_div_of_nonneg_right le w.property.le).trans_eq
    apply (div_eq_iff w.property.ne').mpr
    rw [fv,fw,Real.sqrt_eq_rpow,← Real.rpow_mul ha.le]
    have h : a^(e * (1/2:ℝ)) = a^(e/640)*a^(e/2-e/640) := by
      rw [← Real.rpow_add ha]
      congr 1
      ring
    unfold e at h
    rw [h]
    ring

def nativeJetLoss (par : PhysicalFeedbackParameters n stage) (J : ℕ) : ℝ :=
  1 + (blockExponent stage+2*par.β) + par.β*J

theorem normalized_column_price (par : PhysicalFeedbackParameters n stage) {J k : ℕ}
    (hk : k ≤ J) (W : X → ℝ) (sw : ContDiff ℝ ∞ W)
    {a : ℝ} (ha : 0 < a) (small : a ≤ 1)
    (r d v : Pos) (fd : (d:ℝ) = Real.sqrt (a^(blockExponent stage + 2*par.β)))
    (ratio : (v:ℝ)/d = a^(-par.β)) (dv : (d:ℝ) ≤ v)
    (S : Finset Ix) (F : Ix → X → V) (sf : ∀ i ∈ S, ContDiff ℝ ∞ (F i))
    (x : X) {K : ℝ} (entry : a*K ≤ 1)
    (bill : (∑ i ∈ S, (d:ℝ)^k * ‖iteratedFDeriv ℝ k (physicalColumn W r d i (F i)) x‖) ≤ K) :
    (∑ i ∈ S, (v:ℝ)^k *
      ‖iteratedFDeriv ℝ k (((d:ℝ)^2)⁻¹ • physicalColumn W r d i (F i)) x‖) ≤
      a^(-nativeJetLoss par J) := by
  have dp := d.property
  have vp := v.property
  have pow : ((v:ℝ)/d)^k ≤ ((v:ℝ)/d)^J := pow_le_pow_right₀ ((one_le_div dp).mpr dv) hk
  have bound : K ≤ a^(-1:ℝ) := by
    rw [Real.rpow_neg ha.le,Real.rpow_one,← one_div]
    exact (le_div_iff₀ ha).mpr ((mul_comm K a).trans_le entry)
  have multiplier : ((v:ℝ)/d)^J * ((d:ℝ)^2)⁻¹ * a^(-1:ℝ) = a^(-nativeJetLoss par J) := by
    rw [ratio,fd,Real.sq_sqrt (Real.rpow_nonneg ha.le _),
      ← Real.rpow_mul_natCast ha.le, ← Real.rpow_neg ha.le,
      ← Real.rpow_add ha, ← Real.rpow_add ha]
    unfold nativeJetLoss
    congr 1
    ring
  rw [← multiplier]
  apply le_trans _ (mul_le_mul_of_nonneg_left (bill.trans bound) (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have reg : ContDiff ℝ ∞ (physicalColumn W r d i (F i)) := by
    apply ContDiff.const_smul
    exact (sw.sub contDiff_const).smul
      ((sf i hi).comp ((contDiff_id.sub contDiff_const).const_smul _))
  rw [iteratedFDeriv_const_smul_apply (reg.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sq_pos_of_pos dp))]
  calc
    _ = ((v:ℝ)/d)^k * ((d:ℝ)^2)⁻¹ *
        ((d:ℝ)^k * ‖iteratedFDeriv ℝ k (physicalColumn W r d i (F i)) x‖) := by
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right pow (by positivity)) (by positivity)

#print axioms native_width_identities
#print axioms normalized_column_price

/-- A response tests the same signal at all sites. The operator order
sets the grade of the input columns, not the depth of the iteration. -/
def physicalResponse {J : ℕ} (W : X → ℝ) (r d : ℝ) (S : Finset Ix) (F : Ix → X → V)
    (x : ↥S → X) (L : ↥S → ∀ k : Fin (J+1), (X [×k.val]→L[ℝ] V) →L[ℝ] ℝ)
    (i j : ↥S) : ℝ :=
  -(∑ k : Fin (J+1), d^k.val *
    L i k (iteratedFDeriv ℝ k.val (physicalColumn W r d j.val (F j.val)) (x i)))

/-- One finite signed solve on a physical stencil. The rough tail price,
the row sum and the choice of depth are derived here. The only remaining
aggregate prices concern the finitely many retained signed terms. -/
theorem physical_gain_depth (par : PhysicalFeedbackParameters n stage)
    (J : ℕ) :
    ∃ depth : ℕ, 0 < depth ∧ ∀ c : ℝ, 0 < c →
    ∀ P M cost : ℝ, 0 ≤ P → 0 ≤ M → 0 ≤ cost → ∃ cap : Pos,
    ∀ a : ℝ, 0 < a → a ≤ (cap:ℝ) →
    ∀ (r d v w : Pos), (r:ℝ) ≤ d → (d:ℝ) ≤ w →
      (d:ℝ) = Real.sqrt (a^(blockExponent stage + 2*par.β)) →
      (v:ℝ) = Real.sqrt (a^blockExponent stage) →
      (w:ℝ) = 33*a^(blockExponent stage/2-blockExponent stage/640)/128 →
    ∀ W : X → ℝ, ContDiff ℝ ∞ W → WeightedJetBound (J+1) w univ W P →
    ∀ (S : Finset Ix) (F : Ix → X → V), (∀ i ∈ S, ContDiff ℝ ∞ (F i)) →
      (∀ i ∈ S, ∀ y, ∀ k ≤ J, ‖iteratedFDeriv ℝ k (F i) y‖ ≤ M * Real.exp (-c*‖y‖^2)) →
    ∀ (B : ↥S → ℝ) (x : ↥S → X)
      (L : ↥S → ∀ k : Fin (J+1), (X [×k.val]→L[ℝ] V) →L[ℝ] ℝ),
      (∀ i, 0 < B i) → (∀ i, (∑ k, ‖L i k‖) ≤ cost * B i) →
      let R := physicalResponse W r d S F x L
      let A := fun j : ↥S => ((d:ℝ)^2)⁻¹ • physicalColumn W r d j.val (F j.val)
      let G := -signedResponse B R
      ∀ bill : ℕ → ℝ,
      (∀ k < depth, WeightedJetBound J v univ (fun z =>
        ∑ i, (G^k) (1 : ↥S → ℝ) i • A i z) (bill k)) →
      ∃ u : ↥S → ℝ, (∀ i, 1/2 ≤ u i ∧ u i ≤ 3/2) ∧
        (∀ i, u i * B i = B i - ∑ j, u j * R i j) ∧
        WeightedJetBound J v univ (fun z => ∑ j, u j • A j z)
          ((∑ k ∈ Finset.range depth, bill k) + a^(9/8:ℝ)) := by
  let gain := blockExponent stage / 640
  have gp : 0 < gain := div_pos (blockExponent_pos _) (by norm_num)
  obtain ⟨depth,dp,entry⟩ := signed_balance_entry gp (nativeJetLoss par J)
  refine ⟨depth,dp,?_⟩
  intro c hc
  obtain ⟨K,hK,columns⟩ := physical_column_total (V:=V) n J c hc
  obtain ⟨Q,hQ,prices⟩ := physical_signed_row (V:=V) n J c hc
  intro P M cost np nm nc
  let C := cost * (Q*P*M) * (128/33)
  let V₀ := K*P*M
  obtain ⟨limit,buy⟩ := entry C
  have vp : 0 < V₀+1 := add_pos_of_nonneg_of_pos (by unfold V₀; positivity) one_pos
  let cap : Pos := ⟨min 1 (min limit.val (V₀+1)⁻¹),lt_min one_pos (lt_min limit.property (inv_pos.mpr vp))⟩
  refine ⟨cap,?_⟩
  intro a ha small r d v w fine dw fd fv fw W sw weight S F sf paid B x L pos op R A G bill head
  have one : a ≤ 1 := small.trans (min_le_left ..)
  have run : a ≤ (limit:ℝ) := small.trans ((min_le_right _ _).trans (min_le_left ..))
  have bound : a*V₀ ≤ 1 := by
    have length : a ≤ (V₀+1)⁻¹ := small.trans ((min_le_right _ _).trans (min_le_right ..))
    rw [←one_div,le_div_iff₀ vp] at length
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ha.le).trans length
  obtain ⟨ratio,dv,thin⟩ := native_width_identities par ha one d v w fd fv fw
  have rows (i : ↥S) : ∑ j, |R i j| ≤ C*a^gain*B i := by
    have pre := prices W sw r d w fine dw P weight S F sf M nm paid (x i) (L i)
    have total := pre.trans (mul_le_mul (op i)
      (mul_le_mul_of_nonneg_left thin (by positivity))
      (mul_nonneg (by positivity) (div_nonneg d.property.le w.property.le)) (mul_nonneg nc (pos i).le))
    simp only [R, physicalResponse,abs_neg]
    rw [Finset.sum_coe_sort S (fun j => |∑ k : Fin (J+1), (d:ℝ)^k.val *
      L i k (iteratedFDeriv ℝ k.val (physicalColumn W r d j (F j)) (x i))|)]
    exact total.trans_eq (by unfold C gain; ring)
  have tail (x₀ : X) (k : ℕ) (hk : k ≤ J) :
      (∑ i, (v:ℝ)^k * ‖iteratedFDeriv ℝ k (A i) x₀‖) ≤ a^(-nativeJetLoss par J) := by
    have all := columns W sw r d w fine dw P weight S F sf M nm paid x₀ k hk
    have final := normalized_column_price par hk W sw ha one r d v fd ratio dv S F sf x₀ bound
      (all.trans (mul_le_of_le_one_right (by positivity) ((div_le_one w.property).mpr dw)))
    rw [← Finset.sum_coe_sort S (fun i => (v:ℝ)^k * ‖iteratedFDeriv ℝ k
      (((d:ℝ)^2)⁻¹ • physicalColumn W r d i (F i)) x₀‖)] at final
    exact final
  have regular (i : ↥S) : ContDiff ℝ ∞ (A i) := by
    apply ContDiff.const_smul
    apply ContDiff.const_smul
    exact (sw.sub contDiff_const).smul ((sf i.val i.property).comp
      ((contDiff_id.sub contDiff_const).const_smul _))
  obtain ⟨u,range,solution,read⟩ :=
    buy a ha run (↥S) Unit X V B R pos rows (fun _ => A) (fun _ => univ)
      (fun _ i _ _ => (regular i).contDiffAt) v J bill (fun k hk _ => head k hk)
      (fun _ k hk z _ => tail z k hk)
  exact ⟨u,range,solution,read ()⟩

#print axioms physical_gain_depth

theorem physical_gain_from_finite_rows (par : PhysicalFeedbackParameters n stage)
    (J : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ depth : ℕ, 0 < depth ∧
    ∀ P M cost : ℝ, 0 ≤ P → 0 ≤ M → 0 ≤ cost → ∃ cap : Pos,
    ∀ a : ℝ, 0 < a → a ≤ (cap:ℝ) →
    ∀ (r d v w : Pos), (r:ℝ) ≤ d → (d:ℝ) ≤ w →
      (d:ℝ) = Real.sqrt (a^(blockExponent stage + 2*par.β)) →
      (v:ℝ) = Real.sqrt (a^blockExponent stage) →
      (w:ℝ) = 33*a^(blockExponent stage/2-blockExponent stage/640)/128 →
    ∀ W : X → ℝ, ContDiff ℝ ∞ W → WeightedJetBound (J+1) w univ W P →
    ∀ (S : Finset Ix) (F : Ix → X → V), (∀ i ∈ S, ContDiff ℝ ∞ (F i)) →
      (∀ i ∈ S, ∀ y, ∀ k ≤ J, ‖iteratedFDeriv ℝ k (F i) y‖ ≤ M * Real.exp (-c*‖y‖^2)) →
    ∀ (B : ↥S → ℝ) (x : ↥S → X)
      (L : ↥S → ∀ k : Fin (J+1), (X [×k.val]→L[ℝ] V) →L[ℝ] ℝ),
      (∀ i, 0 < B i) → (∀ i, (∑ k, ‖L i k‖) ≤ cost * B i) →
      let R := physicalResponse W r d S F x L
      let A := fun j : ↥S => ((d:ℝ)^2)⁻¹ • physicalColumn W r d j.val (F j.val)
      let G := -signedResponse B R
      ∀ bill : ℕ → ℝ,
      (∀ k < depth, WeightedJetBound J v univ (fun z =>
        ∑ i, (G^k) (1 : ↥S → ℝ) i • A i z) (bill k)) →
      ∃ u : ↥S → ℝ, (∀ i, 1/2 ≤ u i ∧ u i ≤ 3/2) ∧
        (∀ i, u i * B i = B i - ∑ j, u j * R i j) ∧
        WeightedJetBound J v univ (fun z => ∑ j, u j • A j z)
          ((∑ k ∈ Finset.range depth, bill k) + a^(9/8:ℝ)) := by
  obtain ⟨depth,pos,pay⟩ := physical_gain_depth (V:=V) par J
  exact ⟨depth,pos,pay c hc⟩

#print axioms physical_gain_from_finite_rows

end CriticalEmbedding.Feedback
