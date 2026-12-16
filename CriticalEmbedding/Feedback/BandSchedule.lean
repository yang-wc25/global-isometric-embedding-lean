import CriticalEmbedding.Convergence.PhysicalFeedbackWindows

/-! Finite refinement between the two original physical widths.
Each step has its own local amplitude and uses the original determinant
and thickness bounds. The total interval does not grow with the depth. -/

noncomputable section
open Set Filter
open scoped Topology BigOperators NNReal
namespace CriticalEmbedding.Feedback
open Convergence Installation
set_option maxHeartbeats 920000
variable {n stage : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

/-- The comparison order is paid by a finite depth, with strictly
positive slack left before the choice of any price. -/
theorem refinement_depth (stage : ℕ) :
    ∃ k : ℕ, 0 < k ∧ (9/8:ℝ) < (blockExponent stage/4096)*k := by
  have ep : 0 < blockExponent stage/4096 := div_pos (blockExponent_pos _) (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_gt ((9/8:ℝ)/(blockExponent stage/4096))
  refine ⟨k,Nat.cast_pos (α:=ℝ) |>.mp ((div_pos (by norm_num) ep).trans hk),?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ ep).mp hk

/-- A finite geometric progression of centre widths. -/
def stepExponent (par : PhysicalFeedbackParameters n stage) (levels : ℕ) : ℝ :=
  par.β / levels

def localPower (par : PhysicalFeedbackParameters n stage) (levels i : ℕ) : ℝ :=
  1 + 2 * stepExponent par levels * i / blockExponent stage

theorem step_range (par : PhysicalFeedbackParameters n stage)
    {levels : ℕ} (pos : 0 < levels) : 0 < stepExponent par levels ∧ stepExponent par levels ≤ par.β := by
  have low : (1:ℝ) ≤ levels := by exact_mod_cast pos
  exact ⟨div_pos par.beta_pos (by positivity),div_le_self par.beta_pos.le low⟩

theorem localPower_one (par : PhysicalFeedbackParameters n stage)
    {levels : ℕ} (pos : 0 < levels) (i : ℕ) : 1 ≤ localPower par levels i := by
  have ep := blockExponent_pos stage
  have p := (step_range par pos).1
  unfold localPower
  exact le_add_of_nonneg_right (by positivity)

def stepParameters (par : PhysicalFeedbackParameters n stage)
    {levels : ℕ} (pos : 0 < levels) (i : ℕ) : PhysicalFeedbackParameters n stage := by
  have good := step_range par pos
  have le := localPower_one par pos i
  have bound : stepExponent par levels/localPower par levels i ≤ par.β :=
    (div_le_self good.1.le le).trans good.2
  exact ⟨stepExponent par levels/localPower par levels i, par.η,
    div_pos good.1 (zero_lt_one.trans_le le),par.eta_pos,
    (mul_le_mul_of_nonneg_left bound (by norm_num)).trans par.fine_width,
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left bound (by positivity))).trans par.determinant_loss⟩

def bandWidth (par : PhysicalFeedbackParameters n stage) (levels : ℕ)
    (h : ℝ) (i : ℕ) : ℝ :=
  Real.sqrt (h^(blockExponent stage + 2 * stepExponent par levels * i))

theorem band_endpoints (par : PhysicalFeedbackParameters n stage)
    {levels : ℕ} (pos : 0 < levels) {h : ℝ} :
    bandWidth par levels h 0 = Real.sqrt (h^blockExponent stage) ∧
      bandWidth par levels h levels = Real.sqrt (h^(blockExponent stage+2*par.β)) := by
  have kp : (0:ℝ) < levels := by positivity
  simp only [bandWidth,Nat.cast_zero,mul_zero,add_zero,stepExponent]
  rw [mul_assoc,div_mul_cancel₀ _ kp.ne']
  simp

theorem band_step (par : PhysicalFeedbackParameters n stage)
    {levels : ℕ} (pos : 0 < levels) {h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (i : ℕ) :
    let t := h^localPower par levels i
    let p := stepParameters par pos i
    0 < t ∧ t ≤ h ∧
    t^p.β = h^stepExponent par levels ∧
    bandWidth par levels h i = Real.sqrt (t^blockExponent stage) ∧
    bandWidth par levels h (i+1) = Real.sqrt (t^(blockExponent stage+2*p.β)) ∧
    bandWidth par levels h (i+1) = bandWidth par levels h i * h^stepExponent par levels := by
  intro t p
  let e := blockExponent stage
  have ep : 0 < e := blockExponent_pos _
  have ep' := blockExponent_pos stage
  have kp := localPower_one par pos i
  have bp : 0 < localPower par levels i := zero_lt_one.trans_le kp
  have first : localPower par levels i * e = e + 2*stepExponent par levels*i := by
    unfold localPower e
    rw [add_mul,one_mul,div_mul_cancel₀ _ ep'.ne']
  have second : localPower par levels i * p.β = stepExponent par levels :=
    mul_div_cancel₀ _ bp.ne'
  have sq : h^(2*stepExponent par levels) = (h^stepExponent par levels)^2 := by
    rw [two_mul,Real.rpow_add hp,sq]
  have step : e+2*stepExponent par levels*((i+1:ℕ):ℝ) =
      (e+2*stepExponent par levels*i)+2*stepExponent par levels := by push_cast;ring
  have upper : t ≤ h := Real.rpow_le_self_of_le_one hp.le small kp
  refine ⟨Real.rpow_pos_of_pos hp _,upper,?_,?_,?_,?_⟩
  · unfold t
    rw [← Real.rpow_mul hp.le,second]
  · unfold bandWidth t
    rw [← Real.rpow_mul hp.le,first]
  · unfold bandWidth t
    rw [← Real.rpow_mul hp.le,mul_add,first,mul_left_comm _ 2,second,step]
  · unfold bandWidth
    rw [step,Real.rpow_add hp,sq,Real.sqrt_mul (Real.rpow_nonneg hp.le _),
      Real.sqrt_sq (Real.rpow_nonneg hp.le _)]

/-- The same geometric scheduler has a second useful reading: use every
position as a coarse native band while retaining the original draw radius
and both original prices. Only the analytic time is reparametrized. -/
def commonDrawParameters (par : PhysicalFeedbackParameters n stage)
    {levels : ℕ} (pos : 0 < levels) (i : ℕ) : PhysicalFeedbackParameters n stage := by
  let power := localPower par levels i
  have one : 1≤power := localPower_one par pos i
  have positive : 0<power := zero_lt_one.trans_le one
  have beta : par.β/power≤par.β := div_le_self par.beta_pos.le one
  have eta : par.η/power≤par.η := div_le_self par.eta_pos.le one
  exact ⟨par.β/power,par.η/power,div_pos par.beta_pos positive,div_pos par.eta_pos positive,
    (mul_le_mul_of_nonneg_left beta (by norm_num)).trans par.fine_width,
    (add_le_add eta (mul_le_mul_of_nonneg_left beta (by positivity))).trans par.determinant_loss⟩

theorem commonDraw_band (par : PhysicalFeedbackParameters n stage)
    {levels : ℕ} (pos : 0 < levels) {h : ℝ} (hp : 0 < h) (small : h ≤ 1) (i : ℕ) :
    let t := h^localPower par levels i
    let P := commonDrawParameters par pos i
    0<t ∧ t≤h ∧ bandWidth par levels h i=Real.sqrt (t^blockExponent stage) ∧
      t^P.β=h^par.β ∧ t^P.η=h^par.η ∧ t^P.detLoss=h^par.detLoss := by
  intro t P
  let power := localPower par levels i
  have hl : 0<power := zero_lt_one.trans_le (localPower_one par pos i)
  have clock : 0<t := Real.rpow_pos_of_pos hp _
  have beta : power*P.β=par.β := by
    change power*(par.β/power)=par.β
    exact mul_div_cancel₀ _ hl.ne'
  have eta : power*P.η=par.η := by
    change power*(par.η/power)=par.η
    exact mul_div_cancel₀ _ hl.ne'
  have det : power*P.detLoss=par.detLoss := by
    unfold PhysicalFeedbackParameters.detLoss
    calc
      _ = power*P.η+2*(n:ℝ)*(power*P.β) := by ring
      _ = _ := by rw [beta,eta]
  refine ⟨clock,(band_step par pos hp small i).2.1,(band_step par pos hp small i).2.2.2.1,?_,?_,?_⟩
  · change (h^power)^P.β=h^par.β
    rw [←Real.rpow_mul hp.le,beta]
  · change (h^power)^P.η=h^par.η
    rw [←Real.rpow_mul hp.le,eta]
  · change (h^power)^P.detLoss=h^par.detLoss
    rw [←Real.rpow_mul hp.le,det]

#print axioms commonDraw_band

#print axioms refinement_depth
#print axioms step_range
#print axioms localPower_one
#print axioms band_endpoints
#print axioms band_step

theorem band_orders (par : PhysicalFeedbackParameters n stage)
    {levels : ℕ} (pos : 0 < levels) :
    ∃ q : ℕ, ∀ i : Fin levels, (9/8:ℝ) < (stepParameters par pos i.val).β *((q:ℝ)+1) := by
  have p (i : Fin levels) : 0 < (stepParameters par pos i.val).β :=
    (stepParameters par pos i.val).beta_pos
  have existsAt (i : Fin levels) := exists_nat_gt ((9/8:ℝ)/(stepParameters par pos i.val).β)
  choose k high using existsAt
  refine ⟨Finset.univ.sup k,?_⟩
  intro i
  have bound : k i ≤ Finset.univ.sup k := Finset.le_sup (f:=k) (Finset.mem_univ i)
  rw [mul_comm]
  exact (div_lt_iff₀ (p i)).mp ((high i).trans_le (le_trans (by exact_mod_cast bound :
    (k i:ℝ) ≤ Finset.univ.sup k) (le_add_of_nonneg_right zero_le_one)))

theorem band_range (par : PhysicalFeedbackParameters n stage)
    {levels : ℕ} (pos : 0 < levels) {h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (i : ℕ) (hi : i ≤ levels) :
    let e := blockExponent stage
    0 < bandWidth par levels h i ∧
    h^(e+2*par.β) ≤ bandWidth par levels h i ∧
    bandWidth par levels h i ≤ Real.sqrt (h^e) ∧
    h^par.β ≤ h^stepExponent par levels := by
  intro e
  have mono : Antitone (bandWidth par levels h) := by
    intro a b ab
    have nn := (step_range par pos).1
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast ab) (by positivity))
  have endpoints := band_endpoints (h:=h) par pos
  have unit : h^(e+2*par.β) ≤ 1 := Real.rpow_le_one hp.le small
    (add_nonneg (blockExponent_pos _).le (mul_nonneg (by norm_num) par.beta_pos.le))
  have inc : h^(e+2*par.β) ≤ Real.sqrt (h^(e+2*par.β)) := by
    rw [Real.sqrt_eq_rpow]
    let x := h^(e+2*par.β)
    calc
      _ = x^(1:ℝ) := (Real.rpow_one x).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (Real.rpow_pos_of_pos hp _) unit (by norm_num)
  exact ⟨Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _),
    inc.trans (endpoints.2.symm.trans_le (mono hi)),
    (mono (Nat.zero_le _)).trans_eq endpoints.1,Real.rpow_le_rpow_of_exponent_ge hp small
      (step_range par pos).2⟩

/-- One threshold works simultaneously for all the finer corrections.
Any fixed coefficient multiplying the measured decay is absorbed before
the grid can depend on the realized demand. -/
theorem band_entry (par : PhysicalFeedbackParameters n stage)
    {levels : ℕ} (pos : 0 < levels) (limit : Fin levels → Pos) (fee : Fin levels → ℝ) :
    ∃ gate : Pos, ∀ h : ℝ, 0 < h → h ≤ (gate:ℝ) →
      h ≤ 1 ∧ ∀ i : Fin levels,
        let t := h^localPower par levels i.val
        t ≤ (limit i:ℝ) ∧ fee i * t^(blockExponent stage/640) ≤ h^(blockExponent stage/4096) := by
  let e := blockExponent stage
  have ep : 0 < e := blockExponent_pos _
  have diff : 0 < e/640 - e/4096 := by linarith
  have one (i : Fin levels) : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),
      h ≤ (limit i:ℝ) ∧ fee i * (h^localPower par levels i.val)^(e/640) ≤ h^(e/4096) := by
    have tend : Tendsto (fun h : ℝ => |fee i| * h^(e/640-e/4096)) (𝓝[>] 0) (𝓝 0) := by
      have rise : Tendsto (fun h : ℝ => h^(e/640-e/4096)) (𝓝[>] 0) (𝓝 0) := by
        have cont := (Real.continuous_rpow_const diff.le).continuousAt (x:=(0:ℝ))
        simpa [ContinuousWithinAt,Real.zero_rpow diff.ne'] using cont.continuousWithinAt (s:=Ioi 0)
      simpa using rise.const_mul |fee i|
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (limit i).property),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1)),
      tend.eventually (ge_mem_nhds zero_lt_one)] with h hp cut small charge
    have bound := (band_step par pos hp small.le i.val).2.1
    refine ⟨cut.le,?_⟩
    calc
      _ ≤ |fee i| * h^(e/640) := mul_le_mul (le_abs_self _)
        (Real.rpow_le_rpow (Real.rpow_nonneg hp.le _) bound (by positivity))
        (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _) (abs_nonneg _)
      _ = (|fee i| * h^(e/640-e/4096)) * h^(e/4096) := by
        rw [mul_assoc,← Real.rpow_add hp,sub_add_cancel]
      _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) charge
  have all := eventually_all.mpr one
  obtain ⟨gate,pg,good⟩ := Metric.mem_nhdsWithin_iff.mp all
  refine ⟨⟨min 1 (gate/2),lt_min one_pos (half_pos pg)⟩,?_⟩
  intro h hp cut
  have unit := cut.trans (min_le_left ..)
  refine ⟨unit,fun i => ?_⟩
  have hit : h ∈ Metric.ball (0:ℝ) gate ∩ Ioi 0 := by
    refine ⟨?_,hp⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact (cut.trans (min_le_right ..)).trans_lt (half_lt_self pg)
  exact ⟨(band_step par pos hp unit i.val).2.1.trans (good hit i).1,(good hit i).2⟩

#print axioms band_orders
#print axioms band_range
#print axioms band_entry


theorem band_comparison {levels : ℕ}
    (enough : (9/8:ℝ) ≤ (blockExponent stage/4096)*levels)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1) :
    (h^(blockExponent stage/4096))^levels ≤ h^(9/8:ℝ) := by
  rw [← Real.rpow_mul_natCast hp.le]
  exact Real.rpow_le_rpow_of_exponent_ge hp small enough

#print axioms band_comparison

end CriticalEmbedding.Feedback
