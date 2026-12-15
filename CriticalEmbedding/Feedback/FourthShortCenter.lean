import CriticalEmbedding.Feedback.FreshCenterIteration
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

/-! One prestate cap for an entire true signed center correction. The
comparison at the finite secondary table remains separate from the
comparison at positive width. No auxiliary measurement is substituted. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {n : ℕ}
local notation "X₀" => CriticalEmbedding.E n
local notation "Pos" => {x : ℝ // 0 < x}

/-- Both choices use the actual fourth demand of order m + 3 + depth.
Use wide reserve for costs with the full 1/40 loss; once prices are
fixed, the shorter choice spends less than 5/6 of the large depth
apart from the last rounding step. -/
theorem fourth_short_orders (n r m : ℕ) :
    let e := blockExponent r
    let d := nativeGridFeedbackDepth n r
    let usable := fun (p free : ℕ) (extra : ℝ) ↦
      m+(p+1)+1+free ≤ quarticFeedbackSourceOrder m d 2 ∧
      1/8+3*e+e/32+extra < (p:ℝ)*fourthExitSlope r
    usable (d-520+1) 520 (1/40) ∧
    usable (5*(d+1)/6) ((d+1)/6) (1/512) := by
  intro e d usable
  have paid := (nativeGridFeedbackDepth_spec n r).1
  change 4 < ((d+1:ℕ):ℝ) * ((32/10000)*e) at paid
  have he : e ≤ 1/32768 := blockExponent_le r
  have hd : 520 ≤ d := by
    by_contra! low
    have cap : ((d+1:ℕ):ℝ) ≤ 520 := by exact_mod_cast (show d+1 ≤ 520 by omega)
    have hit := mul_le_mul_of_nonneg_right cap (show 0 ≤ (32/10000)*e from
      mul_nonneg (by norm_num) (blockExponent_pos r).le)
    linarith only [hit,paid,he]
  refine ⟨⟨?_,(fourthExitSlope_order n r m).2⟩,⟨?_,?_⟩⟩
  · rw [(quarticFeedbackSourceOrder_values m d).2.2]
    omega
  · rw [(quarticFeedbackSourceOrder_values m d).2.2]
    omega
  · let p := 5*(d+1)/6
    have h₀ : 5*((d+1:ℕ):ℝ) ≤ 6*(p:ℝ)+5 := by
      exact_mod_cast (show 5*(d+1) ≤ 6*p+5 by dsimp only [p]; omega)
    have lower := mul_le_mul_of_nonneg_right h₀ (blockExponent_pos r).le
    change 1/8+3*e+e/32+1/512 < (p:ℝ)*(e/8192)
    change 5*((d+1:ℕ):ℝ)*e ≤ (6*(p:ℝ)+5)*e at lower
    linarith only [paid,he,lower]

/-- Elect one constant for the finite iterate before the amplitude. The
whole power K^(p+1) consumes one copy of d/w, not p additional scales. -/
theorem fourth_short_cap (r p : ℕ) (extra K : ℝ) (kn : 0 ≤ K)
    (order : 1/8+3*blockExponent r+blockExponent r/32+extra <
      (p:ℝ)*fourthExitSlope r) :
    ∃ old : Pos, ∀ a ∈ Ioc (0 : ℝ) (old : ℝ),
      let e := blockExponent r
      let w := Real.sqrt (a^e)
      let d := Real.sqrt (a^(e+2*fourthExitSlope r))
      let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
      let loss := K*(d/w)
      0 < w ∧ 0 < d ∧ 0 ≤ loss ∧ 2*loss ≤ 1 ∧
      gain * loss^(p+1) ≤ a^(1/8+extra) := by
  let C := 1 + K^(p+1) + 2*K
  have cp : 0 < C := by unfold C; positivity
  have sp := (fourthExitSlope_spec r).1
  refine ⟨⟨min 1 ((C⁻¹) ^ (fourthExitSlope r)⁻¹),lt_min one_pos
    (Real.rpow_pos_of_pos (inv_pos.mpr cp) _)⟩,?_⟩
  intro a ha e w d gain loss
  obtain ⟨ap,small⟩ := ha
  obtain ⟨a₁,ac⟩ := le_min_iff.mp small
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)
  have qp : 0 < d/w := div_pos dp wp
  have ratio : d/w = a^(fourthExitSlope r) := by
    dsimp only [w,d]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ap.le,
      ← Real.rpow_mul ap.le, ← Real.rpow_sub ap]
    congr 1
    ring
  have qc : d/w ≤ C⁻¹ := by
    rw [ratio]
    refine (Real.rpow_le_rpow ap.le ac sp.le).trans_eq ?_
    rw [← Real.rpow_mul (inv_pos.mpr cp).le,inv_mul_cancel₀ sp.ne',Real.rpow_one]
  have pay : C * (d/w) ≤ 1 :=
    (mul_le_mul_of_nonneg_left qc cp.le).trans_eq (mul_inv_cancel₀ cp.ne')
  have half : 2 * loss ≤ 1 := by
    unfold loss
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (show 2*K ≤ C by unfold C; linarith [pow_nonneg kn (p+1)]) qp.le).trans pay
  have smallLoss : loss^(p+1) ≤ (d/w)^p := by
    have aux := (mul_le_mul_of_nonneg_right
      (show K^(p+1) ≤ C by unfold C; linarith) qp.le).trans pay
    calc
      loss^(p+1) = K^(p+1) * (d/w) * (d/w)^p := by
        unfold loss
        rw [mul_pow,pow_succ (d/w) p]
        ring
      _ ≤ (d/w)^p := mul_le_of_le_one_left (pow_nonneg qp.le _) aux
  refine ⟨wp,dp,mul_nonneg kn qp.le,half,?_⟩
  have gp : 0 ≤ gain := by unfold gain; positivity
  apply (mul_le_mul_of_nonneg_left smallLoss gp).trans
  rw [ratio]
  dsimp only [gain]
  rw [← Real.rpow_natCast (a ^ fourthExitSlope r), ← Real.rpow_mul ap.le,
    ← Real.rpow_mul ap.le, ← Real.rpow_add ap, ← Real.rpow_add ap]
  apply Real.rpow_le_rpow_of_exponent_ge ap a₁
  change 1/8+3*e+e/32+extra < (p:ℝ)*fourthExitSlope r at order
  linarith only [order]

/-- The true observation width is below the fourth packet radius, not
necessarily below its oscillation wavelength. Every derivative of a
packet estimate priced at the radius can be observed without loss. -/
theorem fourth_true_width (r : ℕ) {a β : ℝ} (ap : 0 < a) (small : a ≤ 1)
    (bn : 0 ≤ β) :
    let e := blockExponent r
    let δ := a^(e+2*β)
    let d := Real.sqrt (a^(e+2*fourthExitSlope r))
    let w := Real.sqrt (a^e)
    δ ≤ d ∧ d ≤ w := by
  intro e δ d w
  have ep := blockExponent_pos r
  change 0 < e at ep
  constructor
  · dsimp only [δ,d]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul ap.le]
    apply Real.rpow_le_rpow_of_exponent_ge ap small
    change (e+2*(e/8192))*(1/2) ≤ e+2*β
    linarith
  · apply Real.sqrt_le_sqrt
    exact Real.rpow_le_rpow_of_exponent_ge ap small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (fourthExitSlope_spec r).1.le))

theorem fourth_observe_no_loss {m : ℕ} {Ω Z : Set X₀} {v : Pos}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : X₀ → V} {B : ℝ}
    (r : ℕ) {a β : ℝ} (ap : 0 < a) (small : a ≤ 1) (bn : 0 ≤ β)
    (scale : Real.sqrt (a^(blockExponent r+2*fourthExitSlope r)) ≤ v)
    (price : ForcingJet m v Ω Z F B) :
    ForcingJet m (⟨a^(blockExponent r+2*β),Real.rpow_pos_of_pos ap _⟩ : Pos) Ω Z F B := by
  have narrow := (fourth_true_width r ap small bn).1.trans scale
  refine ⟨price.smooth,price.budget.1,price.budget.2.1,?_⟩
  intro j hj z hz
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_nonneg ap.le _) narrow j)
    (norm_nonneg (iteratedFDeriv ℝ j F z))).trans (price.budget.2.2 j hj z hz)

section OnePayment
variable {V L Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Exact signed surrogate that can be composed with any of the same
physical projections. The all-grade input is only the one original
seed. The quadrature error is tested only at the selected iterate
and only at the final grade and observation width. -/
theorem fourth_short_residual (r m p : ℕ) (extra K : ℝ) (kn : 0 ≤ K)
    (order : 1/8+3*blockExponent r+blockExponent r/32+extra <
      (p:ℝ)*fourthExitSlope r) :
    ∃ old : Pos, ∀ a ∈ Ioc (0 : ℝ) (old:ℝ),
    let e := blockExponent r
    let w := Real.sqrt (a^e)
    let d := Real.sqrt (a^(e+2*fourthExitSlope r))
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let loss := K*(d/w)
    ∀ (B : ℝ), 0 ≤ B →
    ∀ (O : L → Set X₀) (seed : Y)
      (read gap : Y → L → X₀ → V) (renew : Y → Y),
    let bill := gain * B
    let price := freshCenterJet O w
    let J := m+(p+1)
    (∀ i, ∀ x ∈ O i, ContDiffAt ℝ ∞ (read seed i) x) →
    (∀ y i, ∀ x ∈ O i, ContDiffAt ℝ ∞ (gap y i) x) →
    (∀ y i, ∀ x ∈ O i, read (renew y) i =ᶠ[𝓝 x] (read seed i - gap y i)) →
    price (J+1) (read seed) bill →
    (∀ k ≤ J, ∀ y, price (k+1) (read y) (2*bill) →
      price k (gap y) (loss*(2*bill))) →
    (∀ k ≤ J, ∀ y z, price (k+1) (read y) (2*bill) → price (k+1) (read z) (2*bill) →
      ∀ c ≥ 0, price (k+1) (read y - read z) c → price k (gap y - gap z) (loss*c)) →
    let y := renew^[p+1] seed
    price (m+1) (read y) (2*bill) ∧
    ∀ (i : L) (Ω : Set X₀) (δ : Pos), (δ:ℝ) ≤ w →
    ∀ (ground W : X₀ → V) (A : ℝ),
    let E₁ := read seed i - read y i + (ground - W)
    IsOpen Ω → O i ⊆ Ω → ContDiffOn ℝ ∞ E₁ Ω →
    ForcingJet m δ Ω (O i) (ground + gap y i - W) A →
    ForcingJet m δ Ω (O i) E₁ (a^(1/8+extra)*B + A) := by
  obtain ⟨old,spend⟩ := fourth_short_cap r p extra K kn order
  refine ⟨old,?_⟩
  intro a ha e w d gain loss B bn O seed read gap renew bill price J reg smooth step source direct lip y
  obtain ⟨wp,_,lp,half,final⟩ := spend a ha
  have ap := ha.1
  have paid : 0 ≤ bill := by unfold bill gain; positivity
  have face (k) (hk : k ≤ J) (u) (hu : price (k+1) (read u) (2*bill)) :
      price k (gap u) bill := by
    intro i x hx l hl
    apply (direct k hk u hu i x hx l hl).trans
    rw [←mul_assoc,mul_comm _ (2:ℝ)]
    exact mul_le_of_le_one_left paid half
  obtain ⟨chosen,err⟩ := fresh_center_picard wp paid lp m (p+1) O seed read gap renew
    reg smooth step source face lip
  refine ⟨chosen,?_⟩
  intro i Ω δ thin ground W A E₁ opened inside regE quad
  have cap : bill*loss^(p+1) ≤ a^(1/8+extra)*B := by
    change gain * B * loss^(p+1) ≤ _
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right final bn
  have smoothAll (j : ℕ) (x) (hx : x ∈ O i) : ContDiffAt ℝ ∞ (read (renew^[j] seed) i) x := by
    cases j with
    | zero => exact reg i x hx
    | succ j =>
      rw [Function.iterate_succ_apply']
      exact ((reg i x hx).sub (smooth _ i x hx)).congr_of_eventuallyEq (step _ i x hx)
  have gp : 0 ≤ a^(1/8+extra)*B := mul_nonneg (Real.rpow_nonneg ap.le _) bn
  refine ⟨regE,regE.of_le (by simp),add_nonneg gp quad.budget.2.1,?_⟩
  intro l hl x hx
  let R₀ := read seed i - read y i - gap y i
  let R₁ := ground + gap y i - W
  have eq : E₁ = R₀ + R₁ := by dsimp only [E₁,R₀,R₁]; abel
  have s₀ : ContDiffAt ℝ ∞ R₀ x := ((reg i x hx).sub (smoothAll (p+1) x hx)).sub (smooth y i x hx)
  have s₁ : ContDiffAt ℝ ∞ R₁ x := by
    have e : R₁ = E₁ - R₀ := by rw [eq]; abel
    rw [e]
    exact (regE.contDiffAt (opened.mem_nhds (inside hx))).sub s₀
  have small : (δ:ℝ)^l*‖iteratedFDeriv ℝ l R₀ x‖ ≤ a^(1/8+extra)*B :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ δ.2.le thin l)
      (norm_nonneg (iteratedFDeriv ℝ l R₀ x))).trans ((err i x hx l hl).trans cap)
  rw [eq,iteratedFDeriv_add_apply (s₀.of_le (by simp)) (s₁.of_le (by simp))]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg δ.2.le l)).trans
  rw [mul_add]
  exact add_le_add small (quad.budget.2.2 l hl x hx)
end OnePayment
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
