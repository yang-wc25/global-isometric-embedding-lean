import CriticalEmbedding.Convergence.Checks.UniformMomentKernel
import GlobalEmbedding.Offline.SignedSmoothing

/-!
The near-unit L¹ kernels annihilate actual Fréchet Taylor terms.

The fixed-order kernel in the older export has a different choice of dilation
nodes. Its Taylor theorem cannot be applied by identifying the two kernels.
Here the cancellation and the approximation estimate are proved for the same
near-unit kernel constructed in this window. TeX 3424–3455.
-/

noncomputable section
open MeasureTheory GlobalEmbedding.Offline
open scoped BigOperators ContDiff

namespace CriticalEmbedding.Convergence.Smoothing
open Checks

/-- A stronger form of the actual quantitative construction: all continuous
homogeneous scalar moments through the required order vanish. The kernel is
chosen before any target vector space, input function or smoothing width. -/
theorem exists_uniform_homogeneous_kernel (d M : ℕ) :
    ∃ K : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
      tsupport K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      (∫ x, K x) = 1 ∧
      (∫ x, |K x|) ≤ 1 + ((1 : ℝ) / 2) ^ M ∧
      (∀ k : ℕ, 0 < k → k ≤ M + 2 →
        ∀ P : EuclideanSpace ℝ (Fin d) → ℝ, Continuous P →
          (∀ a x, P (a • x) = a ^ k * P x) → (∫ x, P x * K x) = 0) ∧
      (∀ j : ℕ, Integrable (fun x => ‖iteratedFDeriv ℝ j K x‖)) := by
  classical
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := 1 / 4
      rOut := 1 / 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let κ : EuclideanSpace ℝ (Fin d) → ℝ := b.normed volume
  have hs : ContDiff ℝ ∞ κ := b.contDiff_normed
  have hc : HasCompactSupport κ := b.hasCompactSupport_normed
  have hm : (∫ x, κ x) = 1 := b.integral_normed
  obtain ⟨scale, hinj, hscale, hmom, hcost⟩ :=
    exists_near_unit_moment_dilations (M + 2)
      (ε := ((1 : ℝ) / 2) ^ M) (by positivity)
  let weight := momentCoefficient scale
  have hp : ∀ i, 0 < scale i := fun i => (hscale i).1
  let K := weightedKernel scale weight κ
  have hKs : ContDiff ℝ ∞ K := weightedKernel_contDiff scale weight hs
  have hKc : HasCompactSupport K := weightedKernel_hasCompactSupport scale weight hc hp
  have hzero : ∀ x : EuclideanSpace ℝ (Fin d), (1 / 2 : ℝ) ≤ ‖x‖ → κ x = 0 := by
    intro x hx
    have hn : x ∉ Function.support (b.normed volume) := by
      rw [b.support_normed_eq]
      simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hx
    by_contra hne
    exact hn hne
  refine ⟨K, hKs, hKc, ?_, ?_, ?_, ?_, ?_⟩
  · exact (weightedKernel_tsupport_subset scale weight hp
      (fun i => (hscale i).2) hzero).trans
        (Metric.closedBall_subset_ball (by norm_num))
  · change (∫ x, weightedKernel scale weight κ x) = 1
    rw [weightedKernel_integral scale weight volume hs hc hp, hm, mul_one]
    exact momentCoefficient_sum scale hinj
  · exact (weightedKernel_integral_abs_le scale weight volume hs hc hp
      (fun x => b.nonneg_normed (μ := volume) x) hm).trans hcost
  · intro k hk hkM P hP hhom
    have heq := weightedKernel_homogeneous_integral scale weight volume hs hc hp
      P hP k hhom
    have hscalar : (∑ i, weight i * scale i ^ k) = 0 := by
      simpa only [weight, ite_eq_right (Nat.ne_of_gt hk)] using hmom k hkM
    simpa only [K, hscalar, zero_mul] using heq
  · intro j
    have hcont : Continuous (iteratedFDeriv ℝ j K) :=
      ContDiff.continuous_iteratedFDeriv (by simp) hKs
    exact (hcont.integrable_of_hasCompactSupport (hKc.iteratedFDeriv j)).norm

/-- One template chosen from the proved finite-dilation construction. This
function depends only on the dimension and elected moment order. -/
def smoothingKernel (d M : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Classical.choose (exists_uniform_homogeneous_kernel d M)

theorem smoothingKernel_spec (d M : ℕ) :
    ContDiff ℝ ∞ (smoothingKernel d M) ∧ HasCompactSupport (smoothingKernel d M) ∧
      tsupport (smoothingKernel d M) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      (∫ x, smoothingKernel d M x) = 1 ∧
      (∫ x, |smoothingKernel d M x|) ≤ 1 + ((1 : ℝ) / 2) ^ M ∧
      (∀ k : ℕ, 0 < k → k ≤ M + 2 →
        ∀ P : EuclideanSpace ℝ (Fin d) → ℝ, Continuous P →
          (∀ a x, P (a • x) = a ^ k * P x) →
            (∫ x, P x * smoothingKernel d M x) = 0) ∧
      (∀ j : ℕ, Integrable (fun x => ‖iteratedFDeriv ℝ j (smoothingKernel d M) x‖)) :=
  Classical.choose_spec (exists_uniform_homogeneous_kernel d M)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
/-- Dual separation transports the proved scalar moments to arbitrary Banach
targets, including the continuous bilinear-form space used by the metric error. -/
theorem kernel_vector_moment {K : E → ℝ} (hK : Continuous K)
    (hc : HasCompactSupport K) (k : ℕ)
    (hmoment : ∀ P : E → ℝ, Continuous P →
      (∀ a x, P (a • x) = a ^ k * P x) → (∫ x, P x * K x ∂μ) = 0)
    (P : E → F) (hP : Continuous P)
    (hhom : ∀ (a : ℝ) (x : E), P (a • x) = a ^ k • P x) :
    (∫ x, K x • P x ∂μ) = 0 := by
  have hint : Integrable (fun x => K x • P x) μ :=
    (hK.smul hP).integrable_of_hasCompactSupport hc.smul_right
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro L
  rw [← L.integral_comp_comm hint]
  simp only [map_smul, smul_eq_mul]
  have hs := hmoment (fun x => L (P x)) (L.continuous.comp hP) (by
    intro a x
    simp only [hhom, map_smul, smul_eq_mul])
  simpa only [mul_comm] using hs

omit [FiniteDimensional ℝ E] in
/-- The actual Taylor polynomial for this same kernel has integral equal to
the original value. No differentiability of the source is needed for this
finite algebraic identity. -/
theorem kernel_frechetTaylor_integral {K : E → ℝ} (hK : Continuous K)
    (hc : HasCompactSupport K) (hmass : (∫ y, K y ∂μ) = 1)
    (r n : ℕ) (hnr : n ≤ r)
    (hmoment : ∀ k : ℕ, 0 < k → k ≤ r →
      ∀ P : E → ℝ, Continuous P →
        (∀ a x, P (a • x) = a ^ k * P x) → (∫ x, P x * K x ∂μ) = 0)
    (u : E → F) (x : E) (c : ℝ) :
    (∫ y, K y • frechetTaylor u n x (c • y) ∂μ) = u x := by
  have hInt : ∀ k : ℕ, Integrable
      (fun y => K y • ((k.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ k u x (fun _ => c • y))) μ := by
    intro k
    have hcont : Continuous (fun y : E => (k.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ k u x (fun _ => c • y)) :=
      continuous_const.smul (multilinearDiagonal_continuous k _ c)
    exact (hK.smul hcont).integrable_of_hasCompactSupport hc.smul_right
  simp_rw [frechetTaylor, Finset.smul_sum]
  rw [integral_finsetSum _ (fun k _ => hInt k)]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      iteratedFDeriv_zero_apply]
    rw [integral_smul_const, hmass, one_smul]
  · intro k hk hk0
    have hkr : k ≤ r := (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hnr
    have hz := kernel_vector_moment μ hK hc k
      (hmoment k (Nat.pos_of_ne_zero hk0) hkr)
      (fun y => iteratedFDeriv ℝ k u x (fun _ => c • y))
      (multilinearDiagonal_continuous k _ c)
      (multilinearDiagonal_smul k _ c)
    calc
      (∫ y, K y • ((k.factorial : ℝ)⁻¹ •
          iteratedFDeriv ℝ k u x (fun _ => c • y)) ∂μ) =
          ∫ y, (k.factorial : ℝ)⁻¹ •
            (K y • iteratedFDeriv ℝ k u x (fun _ => c • y)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with y
        exact smul_comm _ _ _
      _ = (k.factorial : ℝ)⁻¹ • ∫ y,
          K y • iteratedFDeriv ℝ k u x (fun _ => c • y) ∂μ := integral_smul _ _
      _ = 0 := by rw [hz, smul_zero]
  · simp

omit [FiniteDimensional ℝ E] in
/-- A genuine local unsmoothed-error estimate. Regularity and the derivative
bound are only needed along the actual segments sampled by this same kernel. -/
theorem kernel_smoothing_error_le {K : E → ℝ} (hK : Continuous K)
    (hc : HasCompactSupport K) (hmass : (∫ y, K y ∂μ) = 1)
    (r n : ℕ) (hnr : n ≤ r)
    (hmoment : ∀ k : ℕ, 0 < k → k ≤ r →
      ∀ P : E → ℝ, Continuous P →
        (∀ a x, P (a • x) = a ^ k * P x) → (∫ x, P x * K x ∂μ) = 0)
    {u : E → F} (x : E) (b B : ℝ)
    (hu : ∀ y ∈ tsupport K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (n + 1) u (x - t • (b • y)))
    (hB : ∀ y ∈ Function.support K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ (n + 1) u (x - t • (b • y))‖ ≤ B) :
    ‖signedSmoothing μ K b u x - u x‖ ≤
      (B * |b| ^ (n + 1) / (n.factorial : ℝ)) *
        ∫ y, |K y| * ‖y‖ ^ (n + 1) ∂μ := by
  let T := fun y : E => frechetTaylor u n x ((-b) • y)
  have hUcont : ContinuousOn (fun y : E => u (x - b • y)) (tsupport K) := by
    intro y hy
    have h := (hu y hy 1 (by simp)).continuousAt
    simp only [one_smul] at h
    have hmap : Continuous (fun z : E => x - b • z) :=
      continuous_const.sub (continuous_const.smul continuous_id)
    exact (h.comp (x := y) hmap.continuousAt).continuousWithinAt
  have hTcont : Continuous T := frechetTaylor_continuous_increment u n x (-b)
  have hUI : Integrable (fun y => K y • u (x - b • y)) μ :=
    (integrableOn_iff_integrable_of_support_subset
      ((Function.support_smul_subset_left _ _).trans (subset_tsupport K))).mp
      ((hK.continuousOn.smul hUcont).integrableOn_compact hc)
  have hTI : Integrable (fun y => K y • T y) μ :=
    (hK.smul hTcont).integrable_of_hasCompactSupport hc.smul_right
  have hcancel : (∫ y, K y • T y ∂μ) = u x :=
    kernel_frechetTaylor_integral μ hK hc hmass r n hnr hmoment u x (-b)
  have herror : signedSmoothing μ K b u x - u x =
      ∫ y, K y • (u (x - b • y) - T y) ∂μ := by
    rw [signedSmoothing, ← hcancel, ← integral_sub hUI hTI]
    apply integral_congr_ae
    filter_upwards [] with y
    exact (smul_sub _ _ _).symm
  have hmomentInt : Integrable (fun y => |K y| * ‖y‖ ^ (n + 1)) μ :=
    (hK.abs.mul (continuous_norm.pow _)).integrable_of_hasCompactSupport hc.abs.mul_right
  have hpoint : ∀ y : E,
      ‖K y • (u (x - b • y) - T y)‖ ≤
        (B * |b| ^ (n + 1) / (n.factorial : ℝ)) * (|K y| * ‖y‖ ^ (n + 1)) := by
    intro y
    by_cases hy : K y = 0
    · simp [hy]
    have hTaylor := norm_sub_frechetTaylor_le_of_contDiffAt x ((-b) • y) B
      (by
        intro t ht
        simpa only [neg_smul, smul_neg, ← sub_eq_add_neg] using
          hu y (subset_tsupport K hy) t ht)
      (by
        intro t ht
        simpa only [neg_smul, smul_neg, ← sub_eq_add_neg] using hB y hy t ht)
    have hTaylor' : ‖u (x - b • y) - T y‖ ≤
        B * (|b| * ‖y‖) ^ (n + 1) / (n.factorial : ℝ) := by
      simpa only [T, neg_smul, ← sub_eq_add_neg, norm_neg, norm_smul,
        Real.norm_eq_abs] using hTaylor
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |K y| * ‖u (x - b • y) - T y‖ ≤
          |K y| * (B * (|b| * ‖y‖) ^ (n + 1) / (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hTaylor' (abs_nonneg _)
      _ = (B * |b| ^ (n + 1) / (n.factorial : ℝ)) * (|K y| * ‖y‖ ^ (n + 1)) := by
        rw [mul_pow]
        ring
  rw [herror]
  calc
    ‖∫ y, K y • (u (x - b • y) - T y) ∂μ‖ ≤
        ∫ y, (B * |b| ^ (n + 1) / (n.factorial : ℝ)) * (|K y| * ‖y‖ ^ (n + 1)) ∂μ :=
      norm_integral_le_of_norm_le (hmomentInt.const_mul _) (Filter.Eventually.of_forall hpoint)
    _ = _ := integral_const_mul _ _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- On a unit-supported kernel, each absolute radial moment is bounded by the
same L¹ cost. This is the uniform constant needed after Taylor cancellation. -/
theorem kernel_radial_moment_le {K : E → ℝ} (hK : Continuous K)
    (hc : HasCompactSupport K) (hball : tsupport K ⊆ Metric.ball (0 : E) 1) (q : ℕ) :
    (∫ y, |K y| * ‖y‖ ^ q ∂μ) ≤ ∫ y, |K y| ∂μ := by
  apply integral_mono
    ((hK.abs.mul (continuous_norm.pow _)).integrable_of_hasCompactSupport hc.abs.mul_right)
    (hK.abs.integrable_of_hasCompactSupport hc.abs)
  intro y
  by_cases hy : K y = 0
  · simp [hy]
  have hn : ‖y‖ ≤ 1 := by
    have h := hball (subset_tsupport K hy)
    have hn' : ‖y‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using h
    exact hn'.le
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hn) (abs_nonneg _)).trans_eq
    (mul_one _)

#print axioms exists_uniform_homogeneous_kernel
#print axioms smoothingKernel_spec
#print axioms kernel_vector_moment
#print axioms kernel_frechetTaylor_integral
#print axioms kernel_smoothing_error_le
#print axioms kernel_radial_moment_le

end CriticalEmbedding.Convergence.Smoothing
