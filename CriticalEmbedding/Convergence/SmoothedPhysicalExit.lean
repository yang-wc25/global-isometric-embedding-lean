import CriticalEmbedding.Convergence.UnsmoothedPhysicalMetricLimit
import CriticalEmbedding.Convergence.HighGradeTransfer
import CriticalEmbedding.Convergence.PairGainBudgets
import CriticalEmbedding.Convergence.PhysicalBlockExit

/-!
# The high-order exit estimate for the same smoothed comparison

A block with moment grade M tests a higher grade m. Orders above M of the
incoming divided error cannot be estimated by applying the M moment conditions.
For these orders we transfer the unnormalized actual history tensor at the old
width, and use kernel gains on the smoothed pair. Orders through M retain their
joint Taylor estimates. The same correction supplies the complete comparison and
the velocity through the extra two orders needed by the new position table.
-/

noncomputable section

open Manifold Bundle Set Filter MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) exitFormSeminorm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

variable (A : TransferAtlas n M ι) (b : TransferBlock)

/-- The additional buffer threshold applies uniformly to every incoming
width. The first threshold already prices the low-grade transfer. -/
def physicalExitThreshold : ℝ :=
  min (unsmoothedTransferThreshold A b) (coupledMomentWidth A.radius b.ε)

theorem physicalExitThreshold_pos : 0 < physicalExitThreshold A b :=
  lt_min (unsmoothedTransferThreshold_spec A b).1
    (coupledMomentWidth_spec A.radius_pos b.ε_pos).1

theorem physicalExitThreshold_of_radius (A' : TransferAtlas n M ι) (radius : A.radius = A'.radius) :
    physicalExitThreshold A b = physicalExitThreshold A' b := by
  simp only [physicalExitThreshold, unsmoothedTransferThreshold_of_radius A b A' radius, radius]

/-- The protected low class supplies the complete C⁰ tensor norm and all
four physical position derivatives on the outer buffered windows. -/
structure ExitLowClass (g : MetricData) (Fstar W : M → Y) (μ h L : ℝ) : Prop where
  demand : ∀ i, ∀ y ∈ atlasTaylorWindow A.part A.chart i A.radius,
    ‖chartTensorField (A.chart i) (originalTransferDemand g (installedPosition Fstar W μ) μ h).val y‖ ≤ 1
  position : ∀ i, ∀ a ≤ 3, ∀ y ∈ atlasTaylorWindow A.part A.chart i A.radius,
    ‖iteratedFDeriv ℝ a (W ∘ (A.chart i).symm) y‖ ≤ L

/-- Geometric prices at the elected output grade. -/
structure ExitObservation (m : ℕ) (e : OpenPartialHomeomorph M X) (z : X) : Prop where
  overlap : (A.part.fintsupport (e.symm z)).card ≤ b.overlap
  partition : ∀ i ∈ A.part.fintsupport (e.symm z), ∀ a ≤ m + 1,
    ‖iteratedFDeriv ℝ a ((A.part i) ∘ e.symm) z‖ ≤ (b.partitionPrice : ℝ)
  transition : ∀ i ∈ A.part.fintsupport (e.symm z), ∀ a, 1 ≤ a → a ≤ m + 1 →
    ‖iteratedFDeriv ℝ a ((A.chart i) ∘ e.symm) z‖ ≤ (b.transitionPrice : ℝ) ^ a

theorem ExitObservation.current {m : ℕ} {e : OpenPartialHomeomorph M X} {z : X}
    (obs : ExitObservation A b m e z) (hm : b.grade ≤ m) : TransferObservation A b e z :=
  ⟨obs.overlap, fun i hi a ha ↦ obs.partition i hi a (by omega),
    fun i hi a ha hb ↦ obs.transition i hi a ha (by omega)⟩

/-- Q supplies exactly one velocity and one comparison through the elected
grade, with two extra velocity orders for placement. -/
def ExitCorrectionAt (m : ℕ) (g : MetricData) (Fstar W V : M → Y) (μ h u v : ℝ)
    (e : OpenPartialHomeomorph M X) (z : X) : Prop :=
  let D := originalTransferDemand g (installedPosition Fstar W μ) μ h
  let pair := smoothedCorrectionPair b.grade (u * h ^ b.ε) A.part A.chart A.cutoff W D
  (∀ k ≤ m, v ^ k * ‖iteratedFDeriv ℝ k (chartTensorField e
    (comparisonResidual (I := IM) h μ pair.2 (installedPosition Fstar pair.1 μ) V)) z‖ ≤
      (b.comparisonPrice : ℝ) * h ^ (2 + 1 / 8 : ℝ)) ∧
  ∀ k ≤ m + 2, v ^ k * ‖iteratedFDeriv ℝ (k + 1) (V ∘ (e.symm : X → M)) z‖ ≤
    (b.velocityPrice : ℝ) * h ^ (2 / 5 : ℝ)

theorem ExitCorrectionAt.current {m : ℕ} {g : MetricData} {Fstar W V : M → Y} {μ h u v : ℝ}
    {e : OpenPartialHomeomorph M X} {z : X}
    (corr : ExitCorrectionAt A b m g Fstar W V μ h u v e z) (hm : b.grade ≤ m) :
    TransferCorrectionAt A b g Fstar W V μ h u v e z :=
  ⟨fun k hk ↦ corr.1 k (hk.trans hm), fun k hk ↦ corr.2 k (by omega)⟩

/-- A single kernel gain price for both actual smoothed outputs. -/
def exitGainPrice (m : ℕ) (L : ℝ) : ℝ :=
  pairGainBudget n b.grade m b.overlap b.partitionPrice b.transitionPrice 1 L

/-- The high table and both low moment estimates hold at the same center of
the same pair. The inputs of the high bounds are of order zero and three. -/
theorem exitPair_estimates (m : ℕ) (hm : b.grade ≤ m) (hcut : ∀ i w, |A.cutoff i w| ≤ 1)
    (g : MetricData) (Fstar W : M → Y) (hstar : ContMDiff IM IY ∞ Fstar) (hW : ContMDiff IM IY ∞ W)
    {μ h u v L : ℝ} (hh : 0 < h) (hs : h ≤ physicalExitThreshold A b)
    (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hL : 0 ≤ L)
    (src : TransferSourceTables A b g Fstar W μ h u) (low : ExitLowClass A g Fstar W μ h L)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (obs : ExitObservation A b m e z) :
    let D := originalTransferDemand g (installedPosition Fstar W μ) μ h
    let w := u * h ^ b.ε
    let pair := smoothedCorrectionPair b.grade w A.part A.chart A.cutoff W D
    (∀ i ≤ b.grade, v ^ i * ‖iteratedFDeriv ℝ (i + 1) ((W - pair.1) ∘ (e.symm : X → M)) z‖ ≤
      transferMomentPrice A b * u ^ 2 * (v / u) ^ i * h ^ (b.ε * ((b.grade + 2 - i : ℕ) : ℝ))) ∧
    (∀ i ≤ m, w ^ i * ‖iteratedFDeriv ℝ i (chartTensorField e pair.2.val) z‖ ≤
      exitGainPrice (n := n) b m L) ∧
    ∀ i ≤ m, b.grade < i → w ^ i * ‖iteratedFDeriv ℝ (i + 1) (pair.1 ∘ e.symm) z‖ ≤
      exitGainPrice (n := n) b m L := by
  intro D w pair
  let F := installedPosition Fstar W μ
  have hF : ContMDiff IM IY ∞ F := hstar.add (contMDiff_const_rescale W hW μ)
  have hdef (p : M) : (μ ^ 2)⁻¹ • originalResidual g F p = h • D.val p :=
    originalTransferDemand_spec g F μ h hh p
  have hD := incoming_tensor_total_contMDiff g F hF hh.ne' D hdef
  have hentry : h ≤ unsmoothedTransferThreshold A b := hs.trans (min_le_left _ _)
  have hobs := ExitObservation.current A b obs hm
  have moments := smoothedCorrectionPair_joint_moments_explicit A.chart A.maximal A.part
    A.subordinate A.cutoff A.radius_pos A.regular A.plateau b.grade b.overlap
    b.partitionPrice b.transitionPrice 1 1 b.partitionPrice.property b.transitionPrice.property
    zero_le_one zero_le_one b.ε b.ε_pos h u v μ hh (hentry.trans (min_le_left _ _)) hu hu1 hv.le
    g F W hF hW D hdef src.tensor src.position e he z hz hobs.overlap hobs.partition hobs.transition
  obtain ⟨hw, hw1, hbuf⟩ := (coupledMomentWidth_spec A.radius_pos b.ε_pos).2.2
    h u hh (hs.trans (min_le_right _ _)) hu hu1
  obtain ⟨hU, hV, _, _, hone, hmem, _, hsegment⟩ :=
    atlasTaylorWindow_spec A.part A.chart A.cutoff A.radius_pos (fun i ↦ (A.regular i).2.2) A.plateau
  have active i (hi : i ∈ A.part.fintsupport (e.symm z)) : e.symm z ∈ tsupport (A.part i) :=
    (A.part.mem_fintsupport_iff _ i).mp hi
  have gain := smoothedCorrectionPair_high_budgets b.grade m b.overlap
    b.partitionPrice.property b.transitionPrice.property (zero_le_one : (0 : ℝ) ≤ 1) hL
    A.part A.chart A.maximal A.subordinate A.cutoff (fun i ↦ (A.regular i).1)
    (fun i ↦ (A.regular i).2.1) (fun i ↦ (A.regular i).2.2) hcut e he z hz
    obs.overlap obs.partition obs.transition (fun i ↦ atlasTaylorWindow A.part A.chart i (A.radius / 2))
    (fun i ↦ atlasTaylorWindow A.part A.chart i A.radius) hU hV
    (fun i hi ↦ hmem i _ (active i hi)) (fun i _ ↦ hone i) hw hw1
    (fun i _ p hp y hy ↦ by
      simpa only [one_smul] using hsegment (smoothingKernel n b.grade)
        (smoothingKernel_spec n b.grade).2.2.1 w hw hbuf i p hp y hy 1 ⟨zero_le_one, le_rfl⟩)
    W hW D hD (fun i _ y hy ↦ low.demand i y hy) (fun i _ a ha y hy ↦ low.position i a ha y hy)
  have hg : 0 < b.grade := by
    by_contra! hn
    have hz : b.grade = 0 := Nat.eq_zero_of_le_zero hn
    have hbad := b.grade_slack
    norm_num [hz] at hbad
  exact ⟨fun i hi ↦ (moments i hi).2.2, gain.1, fun i hi hgi ↦ gain.2 i hi (by omega)⟩

/-- Common tensor price at all grades, including the small orders whose
contraction was obtained without using any amplification of the high start. -/
def exitTensorPrice (m : ℕ) (L H P : ℝ) : ℝ :=
  let G := exitGainPrice (n := n) b m L
  max (unsmoothedTransferPrice A b)
    (H + G + (b.comparisonPrice : ℝ) + 2 * (2 : ℝ) ^ m *
      (transferMomentPrice A b + P + G) * (b.velocityPrice : ℝ))

/-- The common start price for D^(3+i)W also pays the high input jets of
dW. The two powers removed from the exponent of u cost at most one. -/
private theorem charge_high_gradient {u P Z : ℝ} {i : ℕ} (hu : 0 < u) (hu1 : u ≤ 1)
    (hi : 2 ≤ i) (hZ : 0 ≤ Z) (bound : u ^ (i - 2) * Z ≤ P) : u ^ i * Z ≤ P := by
  have heq : i = (i - 2) + 2 := by omega
  have hp : u ^ i ≤ u ^ (i - 2) := by
    conv_lhs => rw [heq, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hu.le _) (pow_le_one₀ hu.le hu1)
  exact (mul_le_mul_of_nonneg_right hp hZ).trans bound

/-- Join both sides of the M/k split using the true unnormalized history
and actual position jets. The constants H and P here are incoming quantities
at u, before dividing any high residual by the outgoing amplitude. -/
theorem exitTensor_under_history_prices (m : ℕ) (hm : b.grade ≤ m)
    (hcut : ∀ i w, |A.cutoff i w| ≤ 1)
    (g : MetricData) (Fstar W V : M → Y)
    (hstar : ContMDiff IM IY ∞ Fstar) (hW : ContMDiff IM IY ∞ W) (hV : ContMDiff IM IY ∞ V)
    {μ h α B L H P : ℝ} (hμ : μ ≠ 0) (hh : 0 < h) (hs : h ≤ physicalExitThreshold A b)
    (hu1 : h ^ B ≤ 1) (hratio : h ^ α / h ^ B ≤ h ^ b.ε)
    (gap : 5000 < (α - B - b.ε) * (b.grade : ℝ))
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (src : TransferSourceTables A b g Fstar W μ h (h ^ B))
    (low : ExitLowClass A g Fstar W μ h L)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (obs : ExitObservation A b m e z)
    (corr : ExitCorrectionAt A b m g Fstar W V μ h (h ^ B) (h ^ α) e z)
    (history : ∀ k ≤ m, (h ^ B) ^ k * ‖iteratedFDeriv ℝ k
      (chartHistoryTensor g μ (installedPosition Fstar W μ) e) z‖ ≤ H)
    (position : ∀ i ≤ m, (h ^ B) ^ i *
      ‖iteratedFDeriv ℝ (3 + i) (W ∘ (e.symm : X → M)) z‖ ≤ P)
    (k : ℕ) (hk : k ≤ m) :
    (h ^ α) ^ k * ‖iteratedFDeriv ℝ k
      (chartHistoryTensor g μ (installedPosition Fstar W μ + μ • V) e) z‖ ≤
      exitTensorPrice A b m L H P * h ^ (65 / 32 + 1 / 64 : ℝ) := by
  let F := installedPosition Fstar W μ
  let D := originalTransferDemand g F μ h
  let u := h ^ B
  let v := h ^ α
  let G := exitGainPrice (n := n) b m L
  have hu : 0 < u := Real.rpow_pos_of_pos hh _
  have hv : 0 < v := Real.rpow_pos_of_pos hh _
  have ht : 0 ≤ h ^ (65 / 32 + 1 / 64 : ℝ) := Real.rpow_nonneg hh.le _
  have hentry : h ≤ unsmoothedTransferThreshold A b := hs.trans (min_le_left _ _)
  have hh1 := hentry.trans (unsmoothedTransferThreshold_spec A b).2
  by_cases hlow : k ≤ b.grade
  · have result := unsmoothedTransfer_full_jet A b g Fstar W V hstar hW hV hμ hh hentry
      hu hu1 hv hratio src e he z hz (ExitObservation.current A b obs hm)
      (ExitCorrectionAt.current A b corr hm) k hlow
    have eq : chartHistoryTensor g μ (F + μ • V) e = chartTensorField e
        (fun x ↦ (μ ^ 2)⁻¹ • originalResidual g (F + μ • V) x) :=
      (chartTensorField_smul e _ _).symm
    change v ^ k * ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ (F + μ • V) e) z‖ ≤ _
    rw [eq]
    exact result.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
  · have hhi : b.grade < k := by omega
    have hM : 0 < b.grade := by
      by_contra! hn
      have hz' : b.grade = 0 := Nat.eq_zero_of_le_zero hn
      have bad := b.grade_slack
      norm_num [hz'] at bad
    obtain ⟨mom, tensorGain, posGain⟩ := exitPair_estimates A b m hm hcut g Fstar W hstar hW
      hh hs hu hu1 hv hL src low e he z hz obs
    have hG : 0 ≤ G := pairGainBudget_nonneg _ _ _ _ _ _ _ _
    have hMoment : 0 ≤ transferMomentPrice A b := (transferMomentPrice_pos A b).le
    have raw (i : ℕ) (hi : i ≤ k) (hgi : b.grade < i) :
        u ^ i * ‖iteratedFDeriv ℝ (i + 1) (W ∘ (e.symm : X → M)) z‖ ≤ P := by
      have hi2 : 2 ≤ i := by omega
      apply charge_high_gradient hu hu1 hi2 (norm_nonneg _)
      change (h ^ B) ^ (i - 2) * ‖iteratedFDeriv ℝ (i + 1) (W ∘ (e.symm : X → M)) z‖ ≤ P
      have order : i + 1 = 3 + (i - 2) := by omega
      rw [order]
      exact position (i - 2) (by omega)
    have result := actual_smoothed_highGrade_transfer g Fstar W V hstar hW hV D A.part A.chart A.maximal
      A.subordinate A.cutoff (fun i ↦ (A.regular i).1) (fun i ↦ (A.regular i).2.1)
      (fun i ↦ (A.regular i).2.2) e he z hz hμ hh hh1 b.ε_pos.le hratio hu1 b.grade_slack
      gap hhi hk hH hG b.comparisonPrice.property hMoment hP hG b.velocityPrice.property
      (fun p ↦ originalTransferDemand_spec g F μ h hh p) (history k hk) (tensorGain k hk)
      (corr.1 k hk) (fun i _ hi ↦ mom i hi) raw (fun i hi hgi ↦ posGain i (hi.trans hk) hgi)
      (fun i hi ↦ corr.2 i (by omega))
    exact result.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)

/-- The two unweighted velocity derivatives cost v⁻². The incoming term
has at least one factor v/u, as the exit test uses positive position orders. -/
theorem exitPosition_under_history_price {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (W V : X → Z) (z : X) (m i : ℕ) (hi : 1 ≤ i) (him : i ≤ m)
    (hW : ContDiffAt ℝ (3 + i : ℕ) W z) (hV : ContDiffAt ℝ (3 + i : ℕ) V z)
    {h α B ε C P : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hε : 0 ≤ ε) (hP : 0 ≤ P)
    (hratio : h ^ α / h ^ B ≤ h ^ ε)
    (position : (h ^ B) ^ i * ‖iteratedFDeriv ℝ (3 + i) W z‖ ≤ P)
    (velocity : ∀ a ≤ m + 2, (h ^ α) ^ a * ‖iteratedFDeriv ℝ (a + 1) V z‖ ≤
      C * h ^ (2 / 5 : ℝ)) :
    (h ^ α) ^ i * ‖iteratedFDeriv ℝ (3 + i) (W + V) z‖ ≤
      P * h ^ ε + C * h ^ (2 / 5 - 2 * α : ℝ) := by
  let u := h ^ B
  let v := h ^ α
  have hu : 0 < u := Real.rpow_pos_of_pos hh _
  have hv : 0 < v := Real.rpow_pos_of_pos hh _
  have hratio1 : v / u ≤ 1 := hratio.trans (Real.rpow_le_one hh.le hh1 hε)
  have hratioi : (v / u) ^ i ≤ h ^ ε :=
    (pow_le_of_le_one (div_nonneg hv.le hu.le) hratio1 (by omega)).trans hratio
  have old : v ^ i * ‖iteratedFDeriv ℝ (3 + i) W z‖ ≤ P * h ^ ε := calc
    _ = (v / u) ^ i * (u ^ i * ‖iteratedFDeriv ℝ (3 + i) W z‖) := by
      rw [div_pow]; field_simp [hu.ne'] <;> ring
    _ ≤ (v / u) ^ i * P := mul_le_mul_of_nonneg_left position (by positivity)
    _ ≤ h ^ ε * P := mul_le_mul_of_nonneg_right hratioi hP
    _ = _ := mul_comm _ _
  have hpow : v ^ 2 = h ^ (2 * α) := by
    change (h ^ α) ^ 2 = h ^ (2 * α)
    rw [mul_comm (2 : ℝ) α, Real.rpow_mul hh.le, Real.rpow_two]
  have fresh := velocity (i + 2) (by omega)
  rw [show i + 2 + 1 = 3 + i by omega] at fresh
  have new : v ^ i * ‖iteratedFDeriv ℝ (3 + i) V z‖ ≤ C * h ^ (2 / 5 - 2 * α : ℝ) := calc
    _ = (v ^ (i + 2) * ‖iteratedFDeriv ℝ (3 + i) V z‖) / v ^ 2 := by
      rw [pow_add]; field_simp [hv.ne'] <;> ring
    _ ≤ (C * h ^ (2 / 5 : ℝ)) / v ^ 2 := div_le_div_of_nonneg_right fresh (sq_nonneg v)
    _ = _ := by rw [hpow, Real.rpow_sub hh]; ring
  rw [iteratedFDeriv_add_apply hW hV]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hv.le _)).trans
    (by rw [mul_add]; exact add_le_add old new)

/-- The first width is inherited from the preceding block. At all later
operations in this prolongation the preceding exponent belongs to this block. -/
def prolongationWidthExponent (r : ℕ) (β B₀ : ℝ) : ℕ → ℝ
  | 0 => B₀
  | _ + 1 => (blockExponent r + 2 * β) / (65 / 32)

theorem prolongationWidth_eq_power (r N : ℕ) {x β B₀ : ℝ} (hx : 0 < x) :
    prolongationIncomingWidth x r β (x ^ B₀) N =
      prolongationAmplitude x N ^ prolongationWidthExponent r β B₀ N := by
  cases N with
  | zero => simp [prolongationIncomingWidth, prolongationWidthExponent, prolongationAmplitude]
  | succ N =>
    have hn : prolongationAmplitude x (N + 1) = prolongationAmplitude x N ^ (65 / 32 : ℝ) := by
      simp only [prolongationAmplitude, pow_succ, Real.rpow_mul hx.le]
    rw [hn]
    exact (carryWidth (Real.rpow_pos_of_pos hx _) (A := blockExponent r + 2 * β)).symm

private theorem finitePrefix_smooth (W U : ℕ → M → Y) (start N : ℕ)
    (hfirst : ContMDiff IM IY ∞ (W start))
    (step : ∀ l < N, W (start + l + 1) = W (start + l) + U (start + l))
    (smooth : ∀ l < N, ContMDiff IM IY ∞ (U (start + l))) :
    ContMDiff IM IY ∞ (W (start + N)) := by
  induction N with
  | zero => simpa using hfirst
  | succ N ih =>
    rw [show start + (N + 1) = start + N + 1 by omega, step N (by omega)]
    exact (ih (fun l hl ↦ step l (by omega)) (fun l hl ↦ smooth l (by omega))).add (smooth N (by omega))

private theorem exit_jet_norm_smul {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}
    (c : ℝ) (L : U [×k]→L[ℝ] Z) : ‖c • L‖ = |c| * ‖L‖ := by
  rw [norm_smul, Real.norm_eq_abs]

/-- Undo normalization only after the complete original tensor at the new map
has its high estimate. The gain remaining in the normalized table is h^(1/64). -/
private theorem exit_normalized_jet (g : MetricData) (F : M → Y) (μ : ℝ) (hF : ContMDiff IM IY ∞ F)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (k : ℕ) {h v K : ℝ} (hh : 0 < h)
    (raw : v ^ k * ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ F e) z‖ ≤
      K * h ^ (65 / 32 + 1 / 64 : ℝ)) :
    v ^ k * ‖iteratedFDeriv ℝ k (chartTensorField e (originalTransferDemand g F μ (h ^ (65 / 32 : ℝ))).val) z‖ ≤
      K * h ^ (1 / 64 : ℝ) := by
  have reg : ContDiffAt ℝ k (chartHistoryTensor g μ F e) z :=
    ((chartHistoryTensor_contDiffOn g μ F hF e he).contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)
  have eq : chartTensorField e (originalTransferDemand g F μ (h ^ (65 / 32 : ℝ))).val =
      (h ^ (65 / 32 : ℝ))⁻¹ • chartHistoryTensor g μ F e := by
    change chartTensorField e ((h ^ (65 / 32 : ℝ))⁻¹ • ((μ ^ 2)⁻¹ • originalResidual g F)) = _
    simp only [chartTensorField_smul, chartHistoryTensor]
  have hq : 0 < h ^ (65 / 32 : ℝ) := Real.rpow_pos_of_pos hh _
  rw [eq, iteratedFDeriv_const_smul_apply reg,
    exit_jet_norm_smul (h ^ (65 / 32 : ℝ))⁻¹ (iteratedFDeriv ℝ k (chartHistoryTensor g μ F e) z),
    abs_of_pos (inv_pos.mpr hq)]
  calc
    _ = (v ^ k * ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ F e) z‖) / h ^ (65 / 32 : ℝ) := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ hq).2
      rw [Real.rpow_add hh] at raw
      exact raw.trans_eq (by ring)

/-- Fix the attained smooth starting position, the finite compact observation
regions and the prices of the legal finite operation. One pair of constants
then works for every later finite prolongation, including the first test from
the attained start. Only the incoming exponent of that start is inherited.

The two measured exit tables concern the actual next position: its new
normalized original metric tensor and its higher position derivatives. The
threshold is chosen entirely from the low block prices. -/
theorem exists_uniform_smoothed_exit_prices
    (g : MetricData) {μ : ℝ} (hμ : μ ≠ 0) (Fstar W₀ : M → Y)
    (hstar : ContMDiff IM IY ∞ Fstar) (hsmooth₀ : ContMDiff IM IY ∞ W₀)
    (T : ι → Set X) (hT : ∀ a, IsCompact (T a)) (hTe : ∀ a, T a ⊆ (A.chart a).target)
    (hcut : ∀ i w, |A.cutoff i w| ≤ 1) (r m : ℕ) (hm : b.grade ≤ m)
    (heps : b.ε = blockExponent r / 2048) (hgrade : 10000 ≤ blockExponent r * (b.grade : ℝ))
    {x β L : ℝ} (hx : 0 < x) (hx1 : x < 1) (hentry : x ≤ physicalExitThreshold A b)
    (hβ₀ : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (W U : ℕ → M → Y) (start N : ℕ) (B₀ : ℝ),
      0 ≤ B₀ → B₀ ≤ blockExponent r * ((64 / 129) * (1 + 1 / 4096)) → W start = W₀ →
      (∀ l ≤ N, W (start + l + 1) = W (start + l) + U (start + l)) →
      (∀ l ≤ N, ContMDiff IM IY ∞ (U (start + l))) →
      (∀ a, ∀ y ∈ T a, ∀ k ≤ 2, ‖iteratedFDeriv ℝ (k + 1)
        (W (start + N) ∘ (A.chart a).symm) y‖ ≤ L) →
      (∀ l < N, ∀ a, ∀ y ∈ T a, ∀ i ≤ m,
        prolongationOutgoingWidth x r β l ^ (i + 2) *
          ‖iteratedFDeriv ℝ (i + 2) (fderiv ℝ (U (start + l) ∘ (A.chart a).symm)) y‖ ≤
            (b.velocityPrice : ℝ) * prolongationAmplitude x l ^ (2 / 5 : ℝ)) →
      let j := start + N
      let h := prolongationAmplitude x N
      let u := prolongationIncomingWidth x r β (x ^ B₀) N
      let v := prolongationOutgoingWidth x r β N
      let Fnext := installedPosition Fstar (W (j + 1)) μ
      TransferSourceTables A b g Fstar (W j) μ h u → ExitLowClass A g Fstar (W j) μ h L →
      ∀ a, ∀ z ∈ T a, ExitObservation A b m (A.chart a) z →
        ExitCorrectionAt A b m g Fstar (W j) (U j) μ h u v (A.chart a) z →
        (∀ k ≤ m, v ^ k * ‖iteratedFDeriv ℝ k (chartTensorField (A.chart a)
          (originalTransferDemand g Fnext μ (h ^ (65 / 32 : ℝ))).val) z‖ ≤ K * h ^ (1 / 64 : ℝ)) ∧
        ∀ i, 1 ≤ i → i ≤ m → v ^ i *
          ‖iteratedFDeriv ℝ (3 + i) (W (j + 1) ∘ (A.chart a).symm) z‖ ≤
          K * h ^ b.ε + (b.velocityPrice : ℝ) * h ^ (1 / 3 : ℝ) := by
  obtain ⟨H, P, hH, hP, history⟩ := exists_uniform_physical_prolongation_prices g hμ Fstar W₀
    hstar hsmooth₀ A.chart A.maximal T hT hTe r m hx hx1 hβ₀ hβ b.velocityPrice.property hL
  let K := max P (exitTensorPrice A b m L H P)
  refine ⟨K, hP.trans (le_max_left _ _), ?_⟩
  intro W U start N B₀ hB₀ hB₁ first step smooth obsLow vel
    j h u v Fnext src low a z hz obs corr
  let B := prolongationWidthExponent r β B₀ N
  let α := blockExponent r + 2 * β
  have ha := blockExponent_pos r
  have hB : B ≤ blockExponent r * ((64 / 129) * (1 + 1 / 4096)) := by
    cases N with
    | zero => exact hB₁
    | succ N => exact previousExponentBound (Or.inl rfl) hβ
  have huEq : u = h ^ B := prolongationWidth_eq_power r N hx
  have hvEq : v = h ^ α := rfl
  have hu₀ : 0 ≤ x ^ B₀ := Real.rpow_nonneg hx.le _
  have hu₁ : x ^ B₀ ≤ 1 := Real.rpow_le_one hx.le hx1.le hB₀
  have hu1 : u ≤ 1 := (prolongationIncomingWidth_bounds r N hx hx1 hβ₀ hu₀ hu₁).2
  have hh : 0 < h := Real.rpow_pos_of_pos hx _
  have hx' : h ≤ x := by
    calc
      h ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx hx1.le
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 65 / 32))
      _ = x := Real.rpow_one _
  have hh1 := hx'.trans hx1.le
  have decay := operation_decay_powers hh hh1 hβ₀ hβ hB
  have ratio : h ^ α / h ^ B ≤ h ^ b.ε := by
    apply (show h ^ α / h ^ B ≤ h ^ (blockExponent r / 2) by
      simpa only [pow_one] using decay.1 1 (by omega)).trans
    apply Real.rpow_le_rpow_of_exponent_ge hh hh1
    rw [heps]
    linarith only [ha]
  have gap : 5000 < (α - B - b.ε) * (b.grade : ℝ) := by
    have hM : 0 < (b.grade : ℝ) := by
      by_contra! hn
      linarith only [hgrade, mul_nonpos_of_nonneg_of_nonpos ha.le hn]
    have bound : (1 / 2 : ℝ) * blockExponent r < α - B - b.ε := by
      dsimp [α]
      rw [heps]
      linarith only [hB, ha, hβ₀]
    linarith only [mul_lt_mul_of_pos_right bound hM, hgrade]
  have baseSmooth : ContMDiff IM IY ∞ (W start) := first.symm ▸ hsmooth₀
  have wSmooth := finitePrefix_smooth W U start N baseSmooth
    (fun l hl ↦ step l hl.le) (fun l hl ↦ smooth l hl.le)
  have profiles := history W U start N (x ^ B₀) hu₀ hu₁ first
    (fun l hl ↦ step l hl.le) (fun l hl ↦ smooth l hl.le) obsLow vel a z hz
  have nextPos : W (j + 1) = W j + U j := step N le_rfl
  have nextF : Fnext = installedPosition Fstar (W j) μ + μ • U j := by
    dsimp only [Fnext, installedPosition]
    rw [nextPos, smul_add, add_assoc]
  have smoothNext : ContMDiff IM IY ∞ (W (j + 1)) := by
    rw [nextPos]
    exact wSmooth.add (smooth N le_rfl)
  have hnew : ContMDiff IM IY ∞ Fnext := hstar.add (contMDiff_const_rescale _ smoothNext μ)
  have hcoord := contMDiffAt_symm_of_mem_maximalAtlas (A.maximal a) (hTe a hz)
  have profile (k : ℕ) (hk : k ≤ m) :
      (h ^ B) ^ k * ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ (installedPosition Fstar (W j) μ) (A.chart a)) z‖ ≤ H ∧
      (h ^ B) ^ k * ‖iteratedFDeriv ℝ (3 + k) (W j ∘ (A.chart a).symm) z‖ ≤ P := by
    rw [← huEq]
    exact ⟨(profiles k hk).1, (profiles k hk).2.1⟩
  rw [huEq] at hu1 src corr
  constructor
  · intro k hk
    have out := exitTensor_under_history_prices A b m hm hcut g Fstar (W j) (U j) hstar
      wSmooth (smooth N le_rfl) hμ hh (hx'.trans hentry) hu1 ratio gap hL hH hP src low
      (A.chart a) (A.maximal a) z (hTe a hz) obs corr (fun i hi ↦ (profile i hi).1)
      (fun i hi ↦ (profile i hi).2) k hk
    have raw : v ^ k * ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ Fnext (A.chart a)) z‖ ≤
        exitTensorPrice A b m L H P * h ^ (65 / 32 + 1 / 64 : ℝ) := by rw [nextF]; exact out
    exact (exit_normalized_jet g Fnext μ hnew (A.chart a) (A.maximal a) z (hTe a hz) k hh raw).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hh.le _))
  · intro i hi him
    have update : W (j + 1) ∘ (A.chart a).symm =
        W j ∘ (A.chart a).symm + U j ∘ (A.chart a).symm := by
      funext p
      exact congrFun nextPos ((A.chart a).symm p)
    rw [update]
    have placed := exitPosition_under_history_price (W j ∘ (A.chart a).symm) (U j ∘ (A.chart a).symm)
      z m i hi him ((wSmooth.contMDiffAt.comp z hcoord).contDiffAt.of_le (by simp))
      (((smooth N le_rfl).contMDiffAt.comp z hcoord).contDiffAt.of_le (by simp)) hh hh1 b.ε_pos.le
      hP ratio (profile i him).2 corr.2
    exact placed.trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh.le _))
      (mul_le_mul_of_nonneg_left decay.2.1 b.velocityPrice.property))

#print axioms exitPair_estimates
#print axioms exitTensor_under_history_prices
#print axioms exists_uniform_smoothed_exit_prices

end CriticalEmbedding.Convergence
