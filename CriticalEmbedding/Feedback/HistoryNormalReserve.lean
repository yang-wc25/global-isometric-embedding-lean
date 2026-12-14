import CriticalEmbedding.Feedback.HistoryNormalPlan
import CriticalEmbedding.Feedback.HistoryParameterReserve
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-! # A common normal reserve for every material room

The same old width pays all the signed terms in a room. Its enlargement
to the original width costs at most the selected angular factor. The
prepaid spatial overlap then suffices at the true final wavelength. -/

noncomputable section
open Set Filter Function Metric MeasureTheory Manifold Bundle
  GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n stage depth N : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_band_ratios (par : PhysicalFeedbackParameters n stage)
    (enough : ((N+3:ℕ):ℝ)*par.β ≤ par.η) (positive : 0 < depth)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1) (i : Fin depth) :
    let v := Real.sqrt (h^blockExponent stage)
    let w := bandWidth par depth h i.val
    let d := bandWidth par depth h i.succ.val
    0 < w ∧ 0 ≤ d/w ∧ d/w ≤ 1 ∧ (max 1 (v/w))^(N+3) ≤ h^(-par.η) := by
  intro v w d
  have mono : Antitone (bandWidth par depth h) := by
    intro a b ab
    have pos := (step_range par positive).1
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast ab) (by positivity))
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have step : d ≤ w := mono (Nat.le_succ i.val)
  have wide : v*h^par.β ≤ w := by
    have last := (band_endpoints (h:=h) par positive).2
    rw [Real.rpow_add hp,two_mul,Real.rpow_add hp,← sq,
      Real.sqrt_mul (Real.rpow_nonneg hp.le _), Real.sqrt_sq (Real.rpow_nonneg hp.le _)] at last
    exact last.symm.trans_le (mono i.isLt.le)
  have bound : max 1 (v/w) ≤ h^(-par.β) := by
    rw [Real.rpow_neg hp.le]
    have bp := Real.rpow_pos_of_pos hp par.β
    apply max_le
    · exact (one_le_inv₀ bp).mpr (Real.rpow_le_one hp.le small par.beta_pos.le)
    · rw [div_le_iff₀ wp,inv_mul_eq_div]
      exact (le_div_iff₀ bp).mpr wide
  refine ⟨wp,div_nonneg dp.le wp.le,(div_le_one wp).mpr step,?_⟩
  refine (pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..)) bound (N+3)).trans ?_
  rw [← Real.rpow_mul_natCast hp.le]
  apply Real.rpow_le_rpow_of_exponent_ge hp small
  linarith only [enough]

#print axioms history_band_ratios

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (stress : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

/-- All entries except the forcing price remain fixed. In particular the
inverse matrix budget never contains the derivative price of the input. -/
theorem history_normal_bill_linear (k J : ℕ) (row inverse cut fee : ℝ) :
    materialNormalBill stress k J row 2 inverse cut fee =
      materialNormalBill stress k J row 2 inverse cut 1 * fee := by
  unfold materialNormalBill halfCoefficientJetBudget
  simp only [mul_one,one_mul,mul_assoc]

#print axioms history_normal_bill_linear

@[reducible] private local instance reserveChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance reserveChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

def historyNormalCoefficient (k N degree sheets : ℕ) (chart : ℝ≥0)
    (row inverse cut B c target : ℝ) : ℝ :=
  (chart:ℝ) * |materialNormalBill stress k (N+2) row 2 inverse cut 1| *
    ∑ j ∈ Finset.range (degree+1),
      (normalMomentPrice n sheets j B c +
        if j = 0 then ‖integerFeedbackStressRead stress‖*target else 0)

private theorem history_moment_bound {sheets labels : ℕ} (cover : labels ≤ sheets)
    {B : ℝ} (nn : 0 ≤ B) (c : ℝ) {fee target : ℝ} (fp : 0 ≤ fee) (ft : fee ≤ target) (j : ℕ) :
    let source := fun (b : ℕ) (t : ℝ) =>
      normalMomentPrice n b j B c + if j = 0 then ‖integerFeedbackStressRead stress‖*t else 0
    0 ≤ source labels fee ∧ source labels fee ≤ source sheets target := by
  intro source
  have mass : 0 ≤ B*normalEnvelopeMass n c := mul_nonneg nn (normalEnvelopeMass_nonneg ..)
  have count : normalMomentCount labels j ≤ normalMomentCount sheets j := by
    unfold normalMomentCount
    exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right (i.val+1) cover)
  have lower : 0 ≤ normalMomentPrice n labels j B c :=
    mul_nonneg (Nat.cast_nonneg _) mass
  have higher : normalMomentPrice n labels j B c ≤ normalMomentPrice n sheets j B c :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) mass
  unfold source
  refine ⟨add_nonneg lower ?_,add_le_add higher ?_⟩
  · split
    · exact mul_nonneg (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead stress)) fp
    · exact le_rfl
  · split
    · exact mul_le_mul_of_nonneg_left ft (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead stress))
    · exact le_rfl

/-- The left side is the price of `historyNormalPlan`, including the chart
transition. The right side depends only on the upfront sheet and tensor
bounds, with the one common power of the amplitude. -/
theorem history_normal_price (par : PhysicalFeedbackParameters n stage)
    (enough : ((N+3:ℕ):ℝ)*par.β ≤ par.η) (positive : 0 < depth)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1) (i : Fin depth)
    (k degree : ℕ) {labels sheets : ℕ} (cover : labels ≤ sheets) (chart : ℝ≥0)
    (row inverse cut B c : ℝ) (nn : 0 ≤ B)
    {fee target : ℝ} (fp : 0 ≤ fee) (ft : fee ≤ target) :
    let v := Real.sqrt (h^blockExponent stage)
    let w := bandWidth par depth h i.val
    let d := bandWidth par depth h i.succ.val
    let C := historyNormalCoefficient stress k N degree sheets chart row inverse cut B c target
    (chart:ℝ) * materialNormalBill stress k (N+2) row 2 inverse cut
      (∑ j ∈ Finset.range (degree+1), (max 1 (v/w))^(N+3) * ((d/w)^j *
        (normalMomentPrice n labels j B c +
          if j = 0 then ‖integerFeedbackStressRead stress‖*fee else 0))) ≤ |C| * h^(-par.η) := by
  intro v w d C
  let x := (max 1 (v/w))^(N+3)
  let M₀ := materialNormalBill stress k (N+2) row 2 inverse cut 1
  let source := fun (b : ℕ) (t : ℝ) (j : ℕ) =>
    normalMomentPrice n b j B c + if j = 0 then ‖integerFeedbackStressRead stress‖*t else 0
  let amount := ∑ j ∈ Finset.range (degree+1), x*((d/w)^j*source labels fee j)
  let total := ∑ j ∈ Finset.range (degree+1), source sheets target j
  have data (j : ℕ) : 0 ≤ source labels fee j ∧ source labels fee j ≤ source sheets target j :=
    history_moment_bound stress cover nn c fp ft j
  obtain ⟨_,dn,short,ratio⟩ := history_band_ratios par enough positive hp small i
  have px : 0 ≤ x := pow_nonneg (zero_le_one.trans (le_max_left ..)) _
  have pn : 0 ≤ amount := Finset.sum_nonneg (fun j _ =>
    mul_nonneg px (mul_nonneg (pow_nonneg dn j) (data j).1))
  have bill : amount ≤ h^(-par.η)*total := by
    unfold total
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul ratio
      ((mul_le_of_le_one_left (data j).1 (pow_le_one₀ dn short)).trans (data j).2)
      (mul_nonneg (pow_nonneg dn j) (data j).1) (Real.rpow_nonneg hp.le _)
  rw [history_normal_bill_linear]
  change (chart:ℝ)*(M₀*amount) ≤ |C| * h^(-par.η)
  calc
    _ ≤ (chart:ℝ)*(|M₀| * (h^(-par.η)*total)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self _) bill pn (abs_nonneg _)) chart.property
    _ = C*h^(-par.η) := by
      change (chart:ℝ)*(|M₀| * (h^(-par.η)*total)) = (chart:ℝ) * |M₀| * total*h^(-par.η)
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hp.le _)

#print axioms historyNormalCoefficient
#print axioms history_normal_price

/-- A single cap absorbs all rooms meeting a given point, uniformly over
the number of centres in the realized finite grid. -/
theorem history_normal_gate (par : PhysicalFeedbackParameters n stage)
    (angle : par.η < blockExponent stage/400000)
    (rooms : ℕ) (C : ℝ) {fee : ℝ} (paid : 0 < fee) :
    ∃ limit : Pos, ∀ h : ℝ, 0 < h → h ≤ (limit:ℝ) →
      let H := |C| * h^(-par.η)
      h ≤ 1 ∧ 0 ≤ H ∧ (rooms:ℝ)*H ≤ fee * (h^(blockExponent stage+2*par.β))^(-1:ℝ) := by
  let gain := blockExponent stage+2*par.β-par.η
  have pos : 0 < gain := by
    unfold gain
    linarith only [blockExponent_pos stage,angle,par.beta_pos]
  have nn : 0 ≤ (rooms:ℝ) * |C| := by positivity
  obtain ⟨lp,unit,cut⟩ := fixedSourceThreshold_spec nn pos paid
  refine ⟨⟨_,lp⟩,?_⟩
  intro h hp small H
  have cap : h^gain*((rooms:ℝ) * |C|) ≤ fee := by
    simpa only [one_mul,pow_one] using cut h 1 hp small one_pos le_rfl 1 le_rfl _ nn le_rfl
  refine ⟨small.trans unit.le,mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hp.le _),?_⟩
  rw [Real.rpow_neg (Real.rpow_nonneg hp.le _),Real.rpow_one,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
  calc
    _ = h^(-par.η) * h^(blockExponent stage+2*par.β) * ((rooms:ℝ) * |C|) := by unfold H; ring
    _ = h^gain * ((rooms:ℝ) * |C|) := by
      rw [← Real.rpow_add hp,show -par.η+(blockExponent stage+2*par.β) = gain by unfold gain; ring]
    _ ≤ _ := cap

#print axioms history_normal_gate

end CriticalEmbedding.Feedback.PhysicalBand
