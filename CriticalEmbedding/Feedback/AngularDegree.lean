import CriticalEmbedding.Convergence.PhysicalFeedbackWindows

/-! Extract the observer order from the numerical purchase itself.
The argument is independent of which witness was selected for the threshold. -/

noncomputable section
namespace CriticalEmbedding.Feedback
open Convergence
local notation "Pos" => {v : ℝ // 0 < v}
set_option maxHeartbeats 1400000

theorem angular_degree_forced {n stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J degree : ℕ) (paid :
      let loss := (blockExponent stage/2+2*par.β)*(n:ℝ)
      ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (cap:ℝ) →
      ∀ w d step : Pos, (w:ℝ) = Real.sqrt (h^blockExponent stage) →
        (d:ℝ) = Real.sqrt (h^(blockExponent stage+2*par.β)) → (step:ℝ) = (d:ℝ)*h^par.β →
        (step:ℝ) ≤ d ∧ (w:ℝ)/(d:ℝ) * ((step:ℝ)/(d:ℝ)) = 1 ∧
          ∀ charge : ℝ, charge ≤ 2*h^(-loss)*(1*h^par.β)^(degree+1) →
            |((step:ℝ)/(d:ℝ))^n| * ((max 1 ((w:ℝ)/(d:ℝ)))^J * charge) ≤ h^(0:ℝ)) :
    J ≤ degree := by
  obtain ⟨cap,receipt⟩ := paid
  let h := min 1 (cap:ℝ)
  have hp : 0 < h := lt_min one_pos cap.property
  have hs : h ≤ 1 := min_le_left _ _
  let t := h^par.β
  have tp : 0 < t := Real.rpow_pos_of_pos hp _
  let w : Pos := ⟨Real.sqrt (h^blockExponent stage),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
  let d : Pos := ⟨Real.sqrt (h^(blockExponent stage+2*par.β)),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
  let r : Pos := ⟨(d:ℝ)*t,mul_pos d.property tp⟩
  obtain ⟨_,ratio,ticket⟩ := receipt h hp hs (min_le_right _ _) w d r rfl rfl rfl
  have mesh : (r:ℝ)/(d:ℝ) = t := mul_div_cancel_left₀ _ d.property.ne'
  rw [mesh] at ratio
  let m := max 1 ((w:ℝ)/d)
  have mt : 1 ≤ m*t :=
    ratio.symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right ..) tp.le)
  by_contra bad
  have gap : degree+1 ≤ J := by omega
  have one : 1 ≤ m^J*t^(degree+1) := by
    have lower : 1 ≤ (m*t)^(degree+1) := one_le_pow₀ mt
    rw [mul_pow] at lower
    exact lower.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_max_left ..) gap) (pow_nonneg tp.le _))
  let loss := (blockExponent stage/2+2*par.β)*(n:ℝ)
  have scale : 1 ≤ t^n*h^(-loss) := by
    unfold t
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    have e : par.β*(n:ℝ) + -loss ≤ 0 := by
      unfold loss
      rw [← sub_eq_add_neg]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right
        (by linarith only [blockExponent_pos stage,par.beta_pos]) (Nat.cast_nonneg _))
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp hs e
  have exceed := ticket _ le_rfl
  rw [mesh,abs_of_pos (pow_pos tp _),one_mul,Real.rpow_zero] at exceed
  have combined : 1 ≤ (t^n*h^(-loss)) * (m^J*t^(degree+1)) :=
    one_le_mul_of_one_le_of_one_le scale one
  change t^n * (m^J * (2*h^(-loss)*t^(degree+1))) ≤ 1 at exceed
  linarith only [exceed,combined]

#print axioms angular_degree_forced
end CriticalEmbedding.Feedback

end

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence
open scoped BigOperators
variable {n : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- The actual fine mesh pays the lattice loss exactly, with no change
of either wavelength or the lattice spacing. -/
theorem registered_fine_lattice_ratio {n stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1) :
    let w := Real.sqrt (h^blockExponent stage)
    let d := Real.sqrt (h^(blockExponent stage+2*par.β))
    let step := d*h^par.β
    step ≤ d ∧ w/d*(step/d) = 1 := by
  intro w d step
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have eq : d/w = h^par.β := by
    dsimp only [d,w]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,
      ← Real.rpow_sub hp]
    congr 1
    ring
  refine ⟨mul_le_of_le_one_right dp.le (Real.rpow_le_one hp.le small par.beta_pos.le),?_⟩
  dsimp only [step]
  rw [← eq]
  field_simp [dp.ne',wp.ne']

/-- Choose the number of angular moments before the price of the finite
rule is known. The amplitude is chosen last. This allows the coefficient
to depend on the degree and all spatial derivatives in the observation. -/
theorem registered_angular_degree {β : ℝ} (positive : 0 < β) (J : ℕ) (loss target : ℝ) :
    ∃ first : ℕ, ∀ degree : ℕ, first ≤ degree → ∀ C radius : ℝ, 0 ≤ C → 0 ≤ radius →
    ∃ cap : {s : ℝ // 0 < s}, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
    ∀ w d step : {s : ℝ // 0 < s}, (step:ℝ) = (d:ℝ) * h^β →
    (w:ℝ)/(d:ℝ) * ((step:ℝ)/(d:ℝ)) = 1 →
    ∀ (n : ℕ) (charge : ℝ), charge ≤ C * h^(-loss) * (radius * h^β)^(degree+1) →
      |((step:ℝ)/(d:ℝ))^n| * ((max 1 ((w:ℝ)/(d:ℝ)))^J * charge) ≤ h^target := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((target + 1 + loss) / β)
  refine ⟨J+q,?_⟩
  intro degree enough C radius nn nr
  let A := C * radius^(degree+1)
  have na : 0 ≤ A := mul_nonneg nn (pow_nonneg nr _)
  have buy := fixedSourceThreshold_spec na zero_lt_one zero_lt_one
  refine ⟨⟨fixedSourceThreshold A 1 1,buy.1⟩,?_⟩
  intro h hp entered w d step hs fit n charge paid
  have small : h ≤ 1 := entered.trans buy.2.1.le
  have budget : h * A ≤ 1 := by
    simpa only [one_mul,pow_one,Real.rpow_one] using
      buy.2.2 h 1 hp entered zero_lt_one le_rfl 1 le_rfl A na le_rfl
  have ratio : (step:ℝ)/(d:ℝ) = h^β := by rw [hs,mul_div_cancel_left₀ _ d.property.ne']
  rw [ratio] at fit ⊢
  have hpβ := Real.rpow_pos_of_pos hp β
  have narrow := Real.rpow_le_one hp.le small positive.le
  have eq : (w:ℝ)/(d:ℝ) = h^(-β) := by
    rw [Real.rpow_neg hp.le]
    exact eq_inv_of_mul_eq_one_left fit
  have large : 1 ≤ (w:ℝ)/(d:ℝ) := by
    exact fit.symm.le.trans (mul_le_of_le_one_right (div_nonneg w.property.le d.property.le) narrow)
  have expo : target + 1 ≤ -β * (J:ℝ) + -loss + β * ((degree+1:ℕ):ℝ) := by
    have ht := (div_lt_iff₀ positive).mp hq
    have extra : (J:ℝ) + q ≤ ((degree+1:ℕ):ℝ) := by exact_mod_cast enough.trans (Nat.le_succ _)
    nlinarith only [ht,mul_le_mul_of_nonneg_left extra positive.le]
  rw [max_eq_right large,eq,abs_of_nonneg (pow_nonneg hpβ.le _)]
  calc
    _ ≤ (h^β)^n * ((h^(-β))^J * (C * h^(-loss) * (radius * h^β)^(degree+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid (by positivity)) (by positivity)
    _ ≤ (h^(-β))^J * (C * h^(-loss) * (radius * h^β)^(degree+1)) :=
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ hpβ.le narrow)
    _ = A * h^(-β * (J:ℝ) + -loss + β * ((degree+1:ℕ):ℝ)) := by
      rw [mul_pow radius,← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
        Real.rpow_add hp,Real.rpow_add hp]
      unfold A
      ring
    _ ≤ A * h^(target+1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small expo) na
    _ = h * A * h^target := by rw [Real.rpow_add hp,Real.rpow_one]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) budget

/-- Number of center derivatives needed on the mass, counted backwards
from the last retained Neumann term. At a step with output order j we
use the lattice rule N=j. -/
def registeredIntegralDepth (n q L : ℕ) : ℕ → ℕ
  | 0 => L+(L+n+1)
  | k+1 => let j := registeredIntegralDepth n q L k + q
           j+(j+n+1)

/-- First choose the degree independently of the angular price constant.
The same amplitude cap then works for every room, including empty tables. -/
theorem registered_fine_room_degree {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J : ℕ) (loss target : ℝ) :
    ∃ first : ℕ, ∀ degree : ℕ, first ≤ degree → ∀ B radius : ℝ, 0 ≤ B → 0 ≤ radius →
    ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (cap:ℝ) →
      ∀ w d step : Pos, (w:ℝ) = Real.sqrt (h^blockExponent stage) →
        (d:ℝ) = Real.sqrt (h^(blockExponent stage+2*par.β)) → (step:ℝ) = (d:ℝ) * h^par.β →
        (step:ℝ) ≤ d ∧ (w:ℝ)/(d:ℝ) * ((step:ℝ)/(d:ℝ)) = 1 ∧
          ∀ charge : ℝ, charge ≤ B * h^(-loss) * (radius * h^par.β)^(degree+1) →
            |((step:ℝ)/(d:ℝ))^n| * ((max 1 ((w:ℝ)/(d:ℝ)))^J * charge) ≤ h^target := by
  obtain ⟨first,selectDegree⟩ := registered_angular_degree par.beta_pos J loss target
  refine ⟨first,?_⟩
  intro degree enough B radius nn nr
  obtain ⟨cap,buy⟩ := selectDegree degree enough B radius nn nr
  refine ⟨cap,?_⟩
  intro h hp small entered w d step hw hd hs
  have mesh : (step:ℝ) ≤ d ∧ (w:ℝ)/(d:ℝ) * ((step:ℝ)/(d:ℝ)) = 1 := by
    rw [hs,hd,hw]
    exact registered_fine_lattice_ratio par hp small
  exact ⟨mesh.1,mesh.2,buy h hp entered w d step hs mesh.2 n⟩

/-- One degree suffices for the full decreasing order schedule. -/
def registeredIterateDegree {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (budget : ℕ) (target : ℝ) : ℕ :=
  (Finset.range (budget+1)).sup fun J =>
    (registered_fine_room_degree P J ((blockExponent stage/2+2*P.β)*(n:ℝ)) target).choose

/-- The order used in the lattice estimate at a truncation of positive
length is already included in the purchased mixed derivative rows. -/
theorem registered_freezing_order (n q J trunc material : ℕ) (positive : 0 < trunc)
    (paid : registeredIntegralDepth n q J trunc + 1 ≤ material) :
    J+(J+q+1)+n+2 ≤ material := by
  have base : ∀ k, J+1 ≤ registeredIntegralDepth n q J k := by
    intro k
    induction k with
    | zero => simp only [registeredIntegralDepth]; omega
    | succ k ih => simp only [registeredIntegralDepth]; omega
  cases trunc with
  | zero => omega
  | succ t =>
    have h := base t
    simp only [registeredIntegralDepth] at paid
    omega

#print axioms registered_freezing_order

/-- The actual selected degree must cover the whole derivative budget.
No numerical information about the witness returned by choose is needed. -/
theorem registered_iterate_degree_dominates {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {budget degree : ℕ} (elected : registeredIterateDegree par budget 0 ≤ degree) :
    budget ≤ degree := by
  let loss := (blockExponent stage/2+2*par.β)*(n:ℝ)
  have enough : (registered_fine_room_degree par budget loss 0).choose ≤ degree :=
    (Finset.le_sup (s:=Finset.range (budget+1))
      (f:=fun j => (registered_fine_room_degree par j loss 0).choose)
      (Finset.mem_range.mpr (Nat.lt_succ_self budget))).trans elected
  exact CriticalEmbedding.Feedback.angular_degree_forced par budget degree
    ((registered_fine_room_degree par budget loss 0).choose_spec degree enough 2 1
      (by norm_num) zero_le_one)

/-- The actual paid orders supply both the spatial lattice jet budget and
the degree for the angular rule. -/
theorem registered_freezing_orders {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {J q trunc material degree : ℕ} (positive : 0 < trunc)
    (rows : registeredIntegralDepth n q J trunc + 1 ≤ material)
    (elected : registeredIterateDegree par material 0 ≤ degree) :
    J + (J+q+1) + n + 2 ≤ material ∧ J+q ≤ degree := by
  have mixed := registered_freezing_order n q J trunc material positive rows
  have angular := registered_iterate_degree_dominates par elected
  exact ⟨mixed, by omega⟩

#print axioms registered_fine_lattice_ratio
#print axioms registered_angular_degree
#print axioms registered_fine_room_degree
#print axioms registered_iterate_degree_dominates
#print axioms registered_freezing_orders

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
