import CriticalEmbedding.Feedback.FreshBandLift

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {n stage depth m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Site₀" => MixedPhysicalSite Key₀ idx n M
local notation "Weight₀" => MixedPhysicalWeight Key₀ n M
local notation "X₀" => CriticalEmbedding.E n
local notation "first₀" => ((0:Fin 2).castSucc)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup


local notation "Pos₀" => {v : ℝ // 0 < v}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)


/-- Choose this many visits before the installation, independently
of the angular loss, safety radius and all measured profiles. -/
def broadVisitOrder (stage : ℕ) : ℕ := ⌈4096 / blockExponent stage⌉₊

/-- Pay the last value from the actual accumulated exponent, without
asking a schedule for more passes than are needed for this payment. -/
theorem broad_visit_decay_of_power (par : PhysicalFeedbackParameters n stage) {ℓ : ℕ}
    (power : 2 ≤ (-par.η+7*(blockExponent stage/5120))*((ℓ+1:ℕ):ℝ))
    (fee : Fin (ℓ+1) → ℝ) (nf : ∀ p,0 ≤ fee p) (h initial : ℝ)
    (hp : 0 < h) (small : h ≤ 1) (start : 0 ≤ initial) :
    let γ := 7*(blockExponent stage/5120)
    let base := registeredFineValues fee 1 par.η γ initial (ℓ+1)
    let dst := registeredFineValues fee h par.η γ initial (ℓ+1)
    0 ≤ base ∧ dst ≤ base*h^2 := by
  intro γ base dst
  obtain ⟨free,eq⟩ := registered_fine_prefix fee nf h par.η γ initial start (ℓ+1) le_rfl
  change dst = base*(h^(-par.η)*h^γ)^(ℓ+1) at eq
  rw [eq,←Real.rpow_add hp,←Real.rpow_mul_natCast hp.le]
  refine ⟨free,mul_le_mul_of_nonneg_left ?_ free⟩
  simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge hp small power

/-- Retain the old coarse visit-count entry as a sufficient condition. -/
theorem broad_visit_order_power (par : PhysicalFeedbackParameters n stage) {ℓ : ℕ}
    (need : broadVisitOrder stage ≤ ℓ+1) :
    2 ≤ (-par.η+7*(blockExponent stage/5120))*((ℓ+1:ℕ):ℝ) := by
  have E := blockExponent_pos stage
  have gap : blockExponent stage / 2048 ≤ -par.η + 7*(blockExponent stage/5120) := by
    have margin := par.determinant_loss
    have free : 0 ≤ 2*(n:ℝ)*par.β := by have := par.beta_pos; positivity
    unfold physicalFeedbackMargin at margin
    linarith only [E,margin,free]
  have used : 4096 / blockExponent stage ≤ ((ℓ+1:ℕ):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr need)
  apply le_trans _ (mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg _))
  linarith only [(div_le_iff₀ E).mp used]

/-- For the actual native profile schedule, use the sampler's small
angular loss, not the stronger coarse visit-count assertion. -/
theorem broad_native_visit_power (par : PhysicalFeedbackParameters n stage)
    (smallAngle : par.η < blockExponent stage/400000) :
    let ℓ := 2*nativeGridFeedbackDepth n stage+1
    2 ≤ (-par.η+7*(blockExponent stage/5120))*((ℓ+1:ℕ):ℝ) := by
  intro ℓ
  let depth₀ := nativeGridFeedbackDepth n stage
  have spent := (nativeGridFeedbackDepth_spec n stage).1
  change 4 < ((depth₀+1:ℕ):ℝ)*physicalFeedbackMargin stage at spent
  have price : physicalFeedbackMargin stage/4 ≤ -par.η+7*(blockExponent stage/5120) := by
    unfold physicalFeedbackMargin
    linarith only [smallAngle,blockExponent_pos stage]
  have total := mul_le_mul_of_nonneg_right price (Nat.cast_nonneg (depth₀+1))
  change 2 ≤ (-par.η+7*(blockExponent stage/5120))*((2*depth₀+1+1:ℕ):ℝ)
  push_cast at spent total ⊢
  nlinarith only [spent,total]

theorem broad_visit_decay (par : PhysicalFeedbackParameters n stage) {ℓ : ℕ}
    (need : broadVisitOrder stage ≤ ℓ+1)
    (fee : Fin (ℓ+1) → ℝ) (nf : ∀ p,0 ≤ fee p) (h initial : ℝ)
    (hp : 0 < h) (small : h ≤ 1) (start : 0 ≤ initial) :
    let γ := 7*(blockExponent stage/5120)
    let base := registeredFineValues fee 1 par.η γ initial (ℓ+1)
    let dst := registeredFineValues fee h par.η γ initial (ℓ+1)
    0 ≤ base ∧ dst ≤ base*h^2 :=
  broad_visit_decay_of_power par (broad_visit_order_power par need) fee nf h initial hp small start

#print axioms broad_visit_decay_of_power
#print axioms broad_native_visit_power

/-- The terminal current needs just the zero-weight seminorms, not
the weighted rectangle of the inverse used on earlier visits. -/
theorem broad_placed_tail (par : PhysicalFeedbackParameters n stage) {ℓ : ℕ}
    (need : broadVisitOrder stage ≤ ℓ+1)
    (fee : Fin (ℓ+1) → ℝ) (nf : ∀ p,0 ≤ fee p) (h initial : ℝ)
    (hp : 0 < h) (small : h ≤ 1) (start : 0 ≤ initial)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : SchwartzMap X₀ V) (J : ℕ) (c : X₀) (d₀ : Pos₀) :
    let γ := 7*(blockExponent stage/5120)
    let base := registeredFineValues fee 1 par.η γ initial (ℓ+1)
    let dst := registeredFineValues fee h par.η γ initial (ℓ+1)
    (∀ l ≤ J, SchwartzMap.seminorm ℝ 0 l G ≤ dst) →
    ForcingJet J d₀ univ univ (fun x => G ((d₀:ℝ)⁻¹ • (x-c))) (base*h^2) := by
  intro γ base dst bound
  obtain ⟨nn,decay⟩ := broad_visit_decay par need fee nf h initial hp small start
  apply registered_fine_terminal_shift (g:=(G : X₀ → V))
  have regular : ContDiffOn ℝ ∞ (G : X₀ → V) univ := (G.smooth ⊤).contDiffOn
  refine ⟨regular,regular.of_le (by simp),mul_nonneg nn (sq_nonneg _),?_⟩
  intro l hl y _
  change (1:ℝ)^l*‖iteratedFDeriv ℝ l (G:X₀→V) y‖≤base*h^2
  simpa only [one_pow,pow_zero,one_mul] using
    (SchwartzMap.le_seminorm ℝ 0 l G y).trans ((bound l hl).trans decay)

/-- The same charged lattice sum buys the strain loss with the order
already frozen. No extra factor of the number of visits or of the
number of layers is charged. -/
theorem broad_measured_strain (par : PhysicalFeedbackParameters n stage)
    (region fee B : ℝ) (rn : 0 ≤ region) (fnn : 0 ≤ fee) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ cap →
    ∀ (L : ℕ) (live : Fin L → Prop) [DecidablePred live]
      (mass error : Fin L → ℝ),
    ((Finset.univ.filter live).card:ℝ) ≤ region*h^(-(2*(n:ℝ)*par.β)) →
    (∀ i, live i → mass i ≤ (h^par.β)^n*B) →
    (∀ i, live i → error i ≤ (fee*h^(-par.η))*h^2) →
    |Real.sqrt h| *(∑ i, if live i then Real.sqrt (mass i)*error i else 0) ≤
      h^(2+1/8:ℝ)/2 := by
  obtain ⟨C,cp,cap⟩ := broad_measured_motion par region fee B rn fnn
  refine ⟨C,cp,?_⟩
  intro h hp small thin L live dec mass error many rows data
  have pay := cap h hp small thin L live mass (fun _ => fee*h^(-par.η)) many rows
    (fun _ _ => le_rfl)
  have cmp := Real.rpow_le_rpow_of_exponent_ge hp small
    (show (2+1/8:ℝ) ≤ (1/2-1/40:ℝ)+2 by norm_num)
  rw [Real.rpow_add hp (1/2-1/40:ℝ) 2, Real.rpow_two] at cmp
  apply le_trans _ (div_le_div_of_nonneg_right cmp (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_div_right_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right pay (sq_nonneg _))
  rw [mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine Finset.sum_le_sum (fun i _ => ?_)
  by_cases hi : live i
  · simp only [if_pos hi,mul_assoc]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (data i hi) (Real.sqrt_nonneg (mass i))
  · simp only [if_neg hi,zero_mul,le_refl]

#print axioms broad_placed_tail
#print axioms broad_visit_decay
#print axioms broad_measured_strain
end CriticalEmbedding.Feedback.PhysicalBand
end
