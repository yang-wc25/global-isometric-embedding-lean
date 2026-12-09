import CriticalEmbedding.Convergence.PhysicalFeedbackWindows

/-!
# One quantitative choice for feedback and simultaneous sampling

The determinant tolerance and the angular contraction cannot be chosen
equal: the ordinary small-ball exponent contains their difference. The
choice below first buys eta from the finite early prices, and then buys
beta as a strictly smaller fraction of that same eta. Spatial mesh,
cutoff growth and angular contraction can all use beta. All choices precede
the amplitude and the actual selected labels.
-/

noncomputable section
open Set Function Filter
open scoped BigOperators NNReal Classical
namespace CriticalEmbedding.Convergence

local notation "Pos" => {s : ℝ // 0 < s}

def feedbackLossTotal {D : Type*} (I : Finset D) (loss : D → ℝ) : ℝ :=
  ∑ i ∈ I, max 0 (loss i)

theorem feedbackLossTotal_nonneg {D : Type*} (I : Finset D) (loss : D → ℝ) :
    0 ≤ feedbackLossTotal I loss :=
  Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _)

theorem feedbackLossTotal_term {D : Type*} (I : Finset D) (loss : D → ℝ)
    {i : D} (hi : i ∈ I) : loss i ≤ feedbackLossTotal I loss :=
  (le_max_right _ _).trans (Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) hi)

def feedbackSamplingEta (n r : ℕ) (K : ℝ) : ℝ :=
  min (blockExponent r / 8192)
    (min (physicalFeedbackMargin r / (4 * (1 + 2 * (n : ℝ))))
      (blockExponent r / (320 * (1 + K))))

theorem feedbackSamplingEta_block (n r : ℕ) (K : ℝ) :
    feedbackSamplingEta n r K ≤ blockExponent r / (320 * (1 + K)) :=
  (min_le_right _ _).trans (min_le_right _ _)

def feedbackSamplingDenominator (n : ℕ) (K : ℝ) : ℝ :=
  128 * (1 + (n : ℝ)) * (1 + K)

theorem feedbackSamplingEta_spec (n r : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 < feedbackSamplingEta n r K ∧
      feedbackSamplingEta n r K ≤ blockExponent r / 8192 ∧
      feedbackSamplingEta n r K ≤ physicalFeedbackMargin r / (4 * (1 + 2 * (n : ℝ))) ∧
      feedbackSamplingEta n r K ≤ 1 / (320 * (1 + K)) := by
  refine ⟨lt_min (div_pos (blockExponent_pos r) (by norm_num))
    (lt_min (div_pos (physicalFeedbackMargin_pos r) (by positivity))
      (div_pos (blockExponent_pos r) (by positivity))), min_le_left _ _, ?_, ?_⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (feedbackSamplingEta_block n r K).trans (div_le_div_of_nonneg_right
      (show blockExponent r ≤ 1 by linarith only [blockExponent_le r])
      (by positivity : 0 ≤ 320 * (1 + K)))

theorem feedbackSamplingDenominator_bounds (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    128 ≤ feedbackSamplingDenominator n K ∧
      36 * (n : ℝ) + 1 < feedbackSamplingDenominator n K ∧
      K < feedbackSamplingDenominator n K := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have base : 128 * (1 + (n : ℝ)) ≤ feedbackSamplingDenominator n K := by
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have price : 128 * (1 + K) ≤ feedbackSamplingDenominator n K := by
    unfold feedbackSamplingDenominator
    nlinarith only [hn, mul_nonneg hn hK]
  have first : (128 : ℝ) ≤ 128 * (1 + (n : ℝ)) := by linarith only [hn]
  have second : 36 * (n : ℝ) + 1 < 128 * (1 + (n : ℝ)) := by linarith only [hn]
  have third : K < 128 * (1 + K) := by linarith
  exact ⟨first.trans base, second.trans_le base, third.trans_le price⟩

/-- A concrete choice, used directly by the native parameter selector.
Its public data contain the original four feedback requirements. -/
def physicalSamplingParameters (n r : ℕ) (K : ℝ) (hK : 0 ≤ K) : PhysicalFeedbackParameters n r := by
  let η := feedbackSamplingEta n r K
  let D := feedbackSamplingDenominator n K
  have eta := feedbackSamplingEta_spec n r hK
  have den := feedbackSamplingDenominator_bounds n hK
  have dpos : 0 < D := lt_of_lt_of_le (by norm_num) den.1
  have smaller : η / D ≤ η := by
    exact (div_le_iff₀ dpos).mpr (le_mul_of_one_le_right eta.1.le (by linarith only [den.1]))
  have det := (le_div_iff₀ (by positivity : 0 < 4 * (1 + 2 * (n : ℝ)))).mp eta.2.2.1
  exact
    { β := η / D
      η := η
      beta_pos := div_pos eta.1 dpos
      eta_pos := eta.1
      fine_width := by linarith only [smaller, eta.2.1]
      determinant_loss := by
        have compare := mul_le_mul_of_nonneg_left smaller (by positivity : 0 ≤ 2 * (n : ℝ))
        nlinarith only [compare, det] }

@[simp] theorem physicalSamplingParameters_eta (n r : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    (physicalSamplingParameters n r K hK).η = feedbackSamplingEta n r K := rfl

@[simp] theorem physicalSamplingParameters_beta (n r : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    (physicalSamplingParameters n r K hK).β = feedbackSamplingEta n r K / feedbackSamplingDenominator n K := rfl

theorem physicalSamplingParameters_balance (n r : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    (physicalSamplingParameters n r K hK).η =
      feedbackSamplingDenominator n K * (physicalSamplingParameters n r K hK).β := by
  have positive : 0 < feedbackSamplingDenominator n K :=
    lt_of_lt_of_le (by norm_num) (feedbackSamplingDenominator_bounds n hK).1
  simp only [physicalSamplingParameters_eta, physicalSamplingParameters_beta]
  field_simp [positive.ne']

theorem physicalSamplingParameters_separated (n r : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    (physicalSamplingParameters n r K hK).β < (physicalSamplingParameters n r K hK).η := by
  have eta := (feedbackSamplingEta_spec n r hK).1
  have den := (feedbackSamplingDenominator_bounds n hK).1
  rw [physicalSamplingParameters_beta, physicalSamplingParameters_eta]
  exact (div_lt_iff₀ (lt_of_lt_of_le (by norm_num) den)).mpr
    (lt_mul_of_one_lt_right eta (by linarith))

theorem physicalSamplingParameters_fee (n r : ℕ) {D : Type*} (I : Finset D) (loss : D → ℝ)
    {i : D} (hi : i ∈ I) :
    let P := physicalSamplingParameters n r (feedbackLossTotal I loss) (feedbackLossTotal_nonneg I loss)
    loss i * (P.β + P.η) ≤ 1 / 160 := by
  intro P
  let K := feedbackLossTotal I loss
  have hK := feedbackLossTotal_nonneg I loss
  have eta := feedbackSamplingEta_spec n r hK
  have before : loss i ≤ K := feedbackLossTotal_term I loss hi
  have small : P.β ≤ P.η := (physicalSamplingParameters_separated n r K hK).le
  have paid := (le_div_iff₀ (by positivity : 0 < 320 * (1 + K))).mp eta.2.2.2
  have upper := mul_le_mul_of_nonneg_right before (add_nonneg P.beta_pos.le P.eta_pos.le)
  have reduce := mul_le_mul_of_nonneg_left (add_le_add_right small P.η) hK
  change feedbackSamplingEta n r K * (320 * (1 + K)) ≤ 1 at paid
  change P.η * (320 * (1 + K)) ≤ 1 at paid
  nlinarith only [upper, reduce, paid, P.eta_pos]

/-- The whole early loss inventory is paid, so a later use of any
nonnegative part does not need a second choice of parameters. -/
theorem physicalSamplingParameters_total_fee (n r : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    let P := physicalSamplingParameters n r K hK
    K * (P.β + P.η) ≤ 1 / 160 := by
  intro P
  have eta := feedbackSamplingEta_spec n r hK
  have small : P.β ≤ P.η := (physicalSamplingParameters_separated n r K hK).le
  have paid := (le_div_iff₀ (by positivity : 0 < 320 * (1 + K))).mp eta.2.2.2
  change P.η * (320 * (1 + K)) ≤ 1 at paid
  have reduce := mul_le_mul_of_nonneg_left (add_le_add_right small P.η) hK
  nlinarith only [reduce, paid, P.eta_pos]

/-- The same elected pair pays the total loss in units of this block's exponent. -/
theorem physicalSamplingParameters_stage_total_fee (n r : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    let P := physicalSamplingParameters n r K hK
    K * (P.β + P.η) ≤ blockExponent r / 160 := by
  intro P
  have small : P.β ≤ P.η := (physicalSamplingParameters_separated n r K hK).le
  have paid := (le_div_iff₀ (by positivity : 0 < 320 * (1 + K))).mp
    (feedbackSamplingEta_block n r K)
  change P.η * (320 * (1 + K)) ≤ blockExponent r at paid
  have reduce := mul_le_mul_of_nonneg_left (add_le_add_right small P.η) hK
  nlinarith only [reduce, paid, P.eta_pos]

/-- The three late auxiliary exponents can be the same beta. The width
restriction already makes the growing cutoff shrink in physical space. -/
theorem PhysicalFeedbackParameters.primary_spatial_band {n r : ℕ} (P : PhysicalFeedbackParameters n r) :
    0 < P.β ∧ P.β < blockExponent r / 2 ∧
      0 < blockExponent r / 2 - P.β ∧
      P.β ≤ P.β + P.η := by
  have width := P.fine_width
  have block := blockExponent_pos r
  exact ⟨P.beta_pos, by linarith, by linarith, by linarith only [P.eta_pos]⟩

/-- The actual radius/buffer margin also pays one growing cutoff and
one angular contraction, both with exponent beta, before the measured
determinant loss is used. -/
theorem PhysicalFeedbackParameters.sampling_ratio_gap {n r : ℕ} (P : PhysicalFeedbackParameters n r) :
    P.detLoss < physicalFeedbackMargin r - P.β - P.β := by
  have width := P.fine_width
  have det := P.determinant_loss
  have positive := blockExponent_pos r
  change P.η + 2 * (n : ℝ) * P.β < physicalFeedbackMargin r - P.β - P.β
  unfold physicalFeedbackMargin at det ⊢
  linarith only [width, det, positive]

/-- Both original small-ball exponents dominate the degree-twelve
dependency count when the angular sublevel constant is prepaid. -/
theorem physicalSamplingParameters_spectral_gap (n r : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (c : ℝ) (hc : 0 < c) (dv : ℕ)
    (calibration : (36 * (n : ℝ) + 2 * (dv : ℝ)) / c ≤ K) :
    let P := physicalSamplingParameters n r K hK
    12 * (n : ℝ) * (P.β + P.β + P.β) <
      min (P.η - P.β) (c * P.η - 2 * (dv : ℝ) * P.β) := by
  intro P
  let D := feedbackSamplingDenominator n K
  have gap := feedbackSamplingDenominator_bounds n hK
  have balance : P.η = D * P.β := physicalSamplingParameters_balance n r K hK
  have first : (36 * (n : ℝ) + 1) * P.β < P.η := by
    rw [balance]
    exact mul_lt_mul_of_pos_right gap.2.1 P.beta_pos
  have target : 36 * (n : ℝ) + 2 * (dv : ℝ) ≤ c * K := by
    simpa only [mul_comm K c] using (div_le_iff₀ hc).mp calibration
  have gain : 36 * (n : ℝ) + 2 * (dv : ℝ) < c * D :=
    target.trans_lt (mul_lt_mul_of_pos_left gap.2.2 hc)
  have second : (36 * (n : ℝ) + 2 * (dv : ℝ)) * P.β < c * P.η := by
    rw [balance, ← mul_assoc]
    exact mul_lt_mul_of_pos_right gain P.beta_pos
  apply lt_min <;> nlinarith only [first, second]

/-- A finite menu of sublevel prices enters the early loss budget. The
same beta/eta then works for every menu member, including an empty menu. -/
def spectralCalibration (n dv : ℕ) (c : Pos) : ℝ≥0 :=
  ⟨(36 * (n : ℝ) + 2 * (dv : ℝ)) / (c : ℝ), div_nonneg (by positivity) c.property.le⟩

theorem spectralCalibration_spec (n dv : ℕ) (c : Pos) :
    (spectralCalibration n dv c : ℝ) = (36 * (n : ℝ) + 2 * (dv : ℝ)) / (c : ℝ) := rfl

def finiteSpectralCalibration {I : Type*} [Fintype I] (n : ℕ) (dv : I → ℕ) (c : I → Pos) : ℝ≥0 :=
  ∑ i, spectralCalibration n (dv i) (c i)

theorem spectralCalibration_le_finite {I : Type*} [Fintype I]
    (n : ℕ) (dv : I → ℕ) (c : I → Pos) (i : I) :
    spectralCalibration n (dv i) (c i) ≤ finiteSpectralCalibration n dv c :=
  Finset.single_le_sum (f := fun j ↦ spectralCalibration n (dv j) (c j))
    (fun _ _ ↦ bot_le) (Finset.mem_univ i)

theorem physicalSamplingParameters_finite_spectral_gap {I : Type*} [Fintype I]
    (n r : ℕ) (K : ℝ) (hK : 0 ≤ K) (dv : I → ℕ) (c : I → Pos)
    (calibration : (finiteSpectralCalibration n dv c : ℝ) ≤ K) :
    let P := physicalSamplingParameters n r K hK
    ∀ i, 12 * (n : ℝ) * (P.β + P.β + P.β) <
      min (P.η - P.β) ((c i : ℝ) * P.η - 2 * (dv i : ℝ) * P.β) := by
  intro P i
  apply physicalSamplingParameters_spectral_gap n r K hK (c i) (c i).property (dv i)
  exact (show (spectralCalibration n (dv i) (c i) : ℝ) ≤ finiteSpectralCalibration n dv c from
    spectralCalibration_le_finite n dv c i).trans calibration

section PowerCap

/-- The two original bad-event powers and the actual dependency power
are paid simultaneously by a positive amplitude cap. -/
theorem exists_sampling_power_cap {n r : ℕ} (P : PhysicalFeedbackParameters n r)
    (c : ℝ) (dv : ℕ)
    (gap : 12 * (n : ℝ) * (P.β + P.β + P.β) <
      min (P.η - P.β) (c * P.η - 2 * (dv : ℝ) * P.β))
    (ordinary angular dependence : ℝ≥0) :
    ∃ cap : ℝ, 0 < cap ∧ cap < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ cap →
      ((ordinary : ℝ) * h ^ (P.η - P.β) +
        (angular : ℝ) * h ^ (c * P.η - 2 * (dv : ℝ) * P.β)) *
          (1 + (dependence : ℝ) * h ^ (-(12 * (n : ℝ) * (P.β + P.β + P.β)))) ≤ 1 / 4 := by
  let e := min (P.η - P.β) (c * P.η - 2 * (dv : ℝ) * P.β)
  let d := 12 * (n : ℝ) * (P.β + P.β + P.β)
  let K := ((ordinary : ℝ) + (angular : ℝ)) * (1 + (dependence : ℝ))
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
    (add_nonneg (add_nonneg P.beta_pos.le P.beta_pos.le) P.beta_pos.le)
  have slack : 0 < e - d := sub_pos.mpr gap
  have nonneg : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨positive, small, pay⟩ := fixedSourceThreshold_spec nonneg slack (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨fixedSourceThreshold K (e - d) (1 / 4), positive, small, ?_⟩
  intro h hh entry
  have h1 : h ≤ 1 := entry.trans small.le
  have first : h ^ (P.η - P.β) ≤ h ^ e :=
    Real.rpow_le_rpow_of_exponent_ge hh h1 (min_le_left _ _)
  have second : h ^ (c * P.η - 2 * (dv : ℝ) * P.β) ≤ h ^ e :=
    Real.rpow_le_rpow_of_exponent_ge hh h1 (min_le_right _ _)
  have many : 1 ≤ h ^ (-d) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hh h1 (show -d ≤ (0 : ℝ) by linarith)
  have total : (ordinary : ℝ) * h ^ (P.η - P.β) +
      (angular : ℝ) * h ^ (c * P.η - 2 * (dv : ℝ) * P.β) ≤
        ((ordinary : ℝ) + (angular : ℝ)) * h ^ e := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left first ordinary.property)
      (mul_le_mul_of_nonneg_left second angular.property)
  have debt : 1 + (dependence : ℝ) * h ^ (-d) ≤ (1 + (dependence : ℝ)) * h ^ (-d) := by
    rw [add_mul, one_mul]
    exact add_le_add many le_rfl
  have paid := pay h 1 hh entry zero_lt_one le_rfl 1 le_rfl K nonneg le_rfl
  simp only [one_mul, pow_one] at paid
  calc
    _ ≤ (((ordinary : ℝ) + (angular : ℝ)) * h ^ e) * ((1 + (dependence : ℝ)) * h ^ (-d)) :=
      mul_le_mul total debt (by positivity) (by positivity)
    _ = K * h ^ (e - d) := by
      rw [sub_eq_add_neg, Real.rpow_add hh]
      dsimp only [K]
      ring
    _ ≤ 1 / 4 := by simpa only [mul_comm] using paid

/-- A finite original sublevel menu uses one amplitude allowance. No
number of subsequently sampled sites enters this minimum. -/
theorem exists_finite_sampling_power_cap {I : Type*} [Fintype I]
    {n r : ℕ} (P : PhysicalFeedbackParameters n r) (c : I → ℝ) (dv : I → ℕ)
    (gap : ∀ i, 12 * (n : ℝ) * (P.β + P.β + P.β) <
      min (P.η - P.β) (c i * P.η - 2 * (dv i : ℝ) * P.β))
    (ordinary angular dependence : I → ℝ≥0) :
    ∃ cap : ℝ, 0 < cap ∧ cap < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ cap → ∀ i,
      ((ordinary i : ℝ) * h ^ (P.η - P.β) +
        (angular i : ℝ) * h ^ (c i * P.η - 2 * (dv i : ℝ) * P.β)) *
          (1 + (dependence i : ℝ) * h ^ (-(12 * (n : ℝ) * (P.β + P.β + P.β)))) ≤ 1 / 4 := by
  choose cap positive small paid using fun i ↦ exists_sampling_power_cap P (c i) (dv i) (gap i)
    (ordinary i) (angular i) (dependence i)
  let s := insert (1 / 2 : ℝ) (Finset.univ.image cap)
  have nonempty : s.Nonempty := ⟨1 / 2, Finset.mem_insert_self _ _⟩
  let z := s.min' nonempty
  have member : z ∈ s := Finset.min'_mem _ _
  have pos : 0 < z := by
    rcases Finset.mem_insert.mp member with half | image
    · rw [half]
      norm_num
    · obtain ⟨i, _, same⟩ := Finset.mem_image.mp image
      rw [← same]
      exact positive i
  have half : z ≤ 1 / 2 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  refine ⟨z, pos, by linarith, ?_⟩
  intro h hh hz i
  exact paid i h hh (hz.trans (Finset.min'_le _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem cap (Finset.mem_univ i)))))

end PowerCap

section SpatialCutoff

/-- For the actual choice nu = beta, the growing profile occupies a
physical radius h^(x/2-beta). Both allowed width bands shrink to zero. -/
theorem PhysicalFeedbackParameters.growing_radius_identity {n r : ℕ} (P : PhysicalFeedbackParameters n r)
    {h x : ℝ} (hh : 0 < h) :
    Real.sqrt (h ^ x) / h ^ P.β = h ^ (x / 2 - P.β) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le, div_eq_mul_inv, ← Real.rpow_neg hh.le,
    ← Real.rpow_add hh]
  congr 1
  ring

theorem PhysicalFeedbackParameters.growing_radius_exponent {n r : ℕ} (P : PhysicalFeedbackParameters n r)
    {x : ℝ} (band : x = blockExponent r ∨ x = blockExponent r + 2 * P.β) :
    0 < x / 2 - P.β := by
  rcases band with same | same
  · rw [same]
    exact P.primary_spatial_band.2.2.1
  · rw [same]
    linarith only [blockExponent_pos r]

/-- The cutoff and spatial mesh use the same selected beta, while a
fee written with beta+eta remains a valid upper budget. -/
theorem PhysicalFeedbackParameters.spatial_power_domination {n r : ℕ} (P : PhysicalFeedbackParameters n r)
    {h : ℝ} (hh : 0 < h) (small : h ≤ 1) (A : ℝ≥0) :
    h ^ (-(A : ℝ) * P.β) ≤ h ^ (-(A : ℝ) * (P.β + P.η)) := by
  apply Real.rpow_le_rpow_of_exponent_ge hh small
  nlinarith only [A.property, P.eta_pos]

end SpatialCutoff

#print axioms physicalSamplingParameters_fee
#print axioms physicalSamplingParameters_total_fee
#print axioms physicalSamplingParameters_separated
#print axioms physicalSamplingParameters_spectral_gap
#print axioms physicalSamplingParameters_finite_spectral_gap
#print axioms exists_sampling_power_cap
#print axioms exists_finite_sampling_power_cap
#print axioms PhysicalFeedbackParameters.growing_radius_exponent
#print axioms PhysicalFeedbackParameters.sampling_ratio_gap

end CriticalEmbedding.Convergence
end

