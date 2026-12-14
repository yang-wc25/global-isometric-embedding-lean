import CriticalEmbedding.Feedback.ActualPrimaryCover

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Metric Manifold IsManifold Convergence
open scoped Classical ContDiff Manifold NNReal

theorem registered_wide_probe_exists (d C : ℕ) :
    ∃ Q : Finset (CriticalEmbedding.E d), ∀ y, dist y 0 ≤ (C:ℝ)+4 → ∃ q ∈ Q, dist y q < 1 := by
  let O := fun y : CriticalEmbedding.E d => Metric.ball y 1
  obtain ⟨Q,hQ⟩ := (isCompact_closedBall (0 : CriticalEmbedding.E d) ((C:ℝ)+4)).elim_finite_subcover
    O (fun _ => Metric.isOpen_ball)
    (fun y _ => mem_iUnion.mpr ⟨y,Metric.mem_ball_self zero_lt_one⟩)
  refine ⟨Q,?_⟩
  intro y hy
  obtain ⟨q,hq⟩ := mem_iUnion.mp (hQ (Metric.mem_closedBall.mpr hy))
  obtain ⟨mem,seen⟩ := mem_iUnion.mp hq
  exact ⟨q,mem,Metric.mem_ball.mp seen⟩

noncomputable def registeredWideProbeCount (d C : ℕ) : ℕ :=
  (registered_wide_probe_exists d C).choose.card

#print axioms registered_wide_probe_exists

/-- The cost of reading all probe positions in the enlarged box, including
the original return count. It is independent of the number of sheets. -/
def registeredActualPaletteFactor (n charts box : ℕ) : ℕ :=
  1 + (box+1)^n * (charts * registeredWideProbeCount n box)

/-- Enlarging the box keeps the same original return count.
No comparison of the two finite probe sets is necessary. -/
theorem palette_box_bound (n charts box m a b : ℕ) (hm : m ≤ a) (ha : a ≤ b) :
    a + (box+1)^n * (charts * registeredWideProbeCount n box) * m ≤
      registeredActualPaletteFactor n charts box * b := by
  let f := (box+1)^n * (charts * registeredWideProbeCount n box)
  calc
    _ ≤ a + f*a := add_le_add le_rfl (Nat.mul_le_mul_left f hm)
    _ = (1+f)*a := by rw [add_mul,one_mul]
    _ ≤ _ := Nat.mul_le_mul_left (1+f) ha

variable {n stage : ℕ} (par : PhysicalFeedbackParameters n stage)
  (charts slots box dim : ℕ) (power : {s : ℝ // 0 < s})

private theorem actual_palette_count_gap (hn : 0 < n) :
    0 < (((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => power) : ℝ≥0) : ℝ) *
      (par.β+par.η) - (n:ℝ)*2*par.β := by
  have lower : (n:ℝ)*2 ≤ (((n:ℝ≥0)*2 +
      finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => power) : ℝ≥0) : ℝ) := by
    have h : (n:ℝ≥0)*2 ≤ (n:ℝ≥0)*2 +
        finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => power) := le_add_of_nonneg_right (by positivity)
    exact_mod_cast h
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right lower (add_pos par.beta_pos par.eta_pos).le,
    mul_pos np par.eta_pos]

/-- Prepay the angular slots and the enlarged box before the amplitude,
site and replacement fields are selected. -/
def registeredActualPaletteCap (hn : 0 < n) : {s : ℝ // 0 < s} :=
  let K := (slots:ℝ)*(registeredActualPaletteFactor n charts box:ℝ)
  let gap := (((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
    (fun _ => power) : ℝ≥0) : ℝ)*(par.β+par.η) - (n:ℝ)*2*par.β
  ⟨fixedSourceThreshold K gap 1,
    (fixedSourceThreshold_spec (show 0 ≤ K by unfold K; positivity)
      (actual_palette_count_gap par dim power hn) one_pos).1⟩

/-- The positive exponent gap pays for the larger palette at the original
rate. Multiplication by the rate also covers a zero rate. -/
theorem registered_actual_palette_absorb (hn : 0 < n) (rate : ℝ≥0) {h : ℝ} (hp : 0 < h)
    (entered : h ≤ (registeredActualPaletteCap par charts slots box dim power hn : ℝ)) :
    (slots:ℝ)*((registeredActualPaletteFactor n charts box:ℝ)*(rate:ℝ)*h^(-((n:ℝ)*2*par.β))) ≤
      (rate:ℝ)*h^(-((((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
        (fun _ => power) : ℝ≥0) : ℝ)*(par.β+par.η))) := by
  let K := (slots:ℝ)*(registeredActualPaletteFactor n charts box:ℝ)
  let target := (((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
    (fun _ => power) : ℝ≥0) : ℝ)*(par.β+par.η)
  let gap := target - (n:ℝ)*2*par.β
  have nn : 0 ≤ K := by unfold K; positivity
  have gp : 0 < gap := actual_palette_count_gap par dim power hn
  have buy := fixedSourceThreshold_spec nn gp one_pos
  have small : K*h^gap ≤ 1 := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      buy.2.2 h 1 hp entered one_pos le_rfl 1 le_rfl K nn le_rfl
  calc
    _ = K*h^(-((n:ℝ)*2*par.β))*(rate:ℝ) := by unfold K; ring
    _ = (K*h^gap)*h^(-target)*(rate:ℝ) := by
      rw [mul_assoc K (h^gap),← Real.rpow_add hp,
        show gap + -target = -((n:ℝ)*2*par.β) by unfold gap; ring]
    _ ≤ h^(-target)*(rate:ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) small) rate.property
    _ = _ := mul_comm _ _

#print axioms registeredActualPaletteFactor
#print axioms palette_box_bound
#print axioms registeredActualPaletteCap
#print axioms registered_actual_palette_absorb

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
