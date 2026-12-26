import CriticalEmbedding.Coefficients.NativeMaskedMaterialSlots
import CriticalEmbedding.Coefficients.NativeMaterialHaarJointPrice
import CriticalEmbedding.Coefficients.NativeMeasuredProjectionPrices
import CriticalEmbedding.Convergence.Smoothing.FrozenProjectionPrice
import CriticalEmbedding.Convergence.Smoothing.FixedMomentParameterOrder

/-!
# Weighted Jet Scaling, Monotonicity & Fixed-Flight Arithmetic

Modular Section 1 extracted from `Neon2Stage0GaussianBridge.lean` (zero unverified dependencies):
- `weightedJetBound_le_order`, `weightedJetBound_mono_scale`, `weightedJetBound_mono_bound`,
  `weightedJetBound_pow_downscale`, `weightedJetBound_unscale_to_smaller`,
  `fullMetricRowJetPrice_mono`, `jointCoefficientPrice_mono_order_scale`,
  `fixedFlight_grade_inequalities`, `calibrated_twoTier_seedCosts_losses`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2Stage0GaussianBridge

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

universe u v

section WeightedJetHelpers

variable {X₀ Y₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]

theorem weightedJetBound_le_order {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂)
    {v : {s : ℝ // 0 < s}} {B : Set X₀} {f : X₀ → Y₀} {R : ℝ}
    (h : WeightedJetBound J₂ v B f R) :
    WeightedJetBound J₁ v B f R :=
  ⟨h.1, fun k hk z hz => h.2 k (hk.trans hJ) z hz⟩

theorem weightedJetBound_mono_scale {J : ℕ} {v w : {s : ℝ // 0 < s}} (hvw : (v : ℝ) ≤ (w : ℝ))
    {B : Set X₀} {f : X₀ → Y₀} {R : ℝ}
    (h : WeightedJetBound J w B f R) :
    WeightedJetBound J v B f R := by
  refine ⟨h.1, fun k hk z hz => ?_⟩
  have hpow : (v : ℝ) ^ k ≤ (w : ℝ) ^ k := pow_le_pow_left₀ v.property.le hvw k
  exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (h.2 k hk z hz)

theorem weightedJetBound_mono_bound {J : ℕ} {v : {s : ℝ // 0 < s}} {B : Set X₀}
    {f : X₀ → Y₀} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    (h : WeightedJetBound J v B f R₁) :
    WeightedJetBound J v B f R₂ :=
  ⟨h.1.trans hR, fun k hk z hz => (h.2 k hk z hz).trans hR⟩

/-- Downscale a weighted jet bound for `(w : ℝ) ^ j • f` from scale `w` to any smaller positive
scale `v ≤ w`, preserving the exact same constant `R` because `(v / w) ^ j ≤ 1`. -/
theorem weightedJetBound_pow_downscale {J j : ℕ} {O : Set X₀} (hO : IsOpen O)
    {f : X₀ → Y₀} (hf : ContDiffOn ℝ ∞ f O) {v w : {s : ℝ // 0 < s}} (hvw : (v : ℝ) ≤ (w : ℝ))
    {R : ℝ} (h : WeightedJetBound J w O (fun z => (w : ℝ) ^ j • f z) R) :
    WeightedJetBound J v O (fun z => (v : ℝ) ^ j • f z) R := by
  have hAtV : WeightedJetBound J v O (fun z => (w : ℝ) ^ j • f z) R :=
    weightedJetBound_mono_scale hvw h
  have hSmoothScaled : ContDiffOn ℝ ∞ (fun z => (w : ℝ) ^ j • f z) O := hf.const_smul _
  let q : ℝ := ((v : ℝ) / (w : ℝ)) ^ j
  have hqPos : 0 ≤ q := pow_nonneg (div_nonneg v.property.le w.property.le) j
  have hqLeOne : q ≤ 1 :=
    pow_le_one₀ (div_nonneg v.property.le w.property.le) ((div_le_one w.property).mpr hvw)
  have hScaled := weighted_jet_fixed_scalar (fun z => (w : ℝ) ^ j • f z) hO hSmoothScaled
    Subset.rfl v J hAtV q
  have hEq : (fun z => q • ((w : ℝ) ^ j • f z)) = (fun z => (v : ℝ) ^ j • f z) := by
    funext z
    rw [smul_smul]
    congr 1
    dsimp only [q]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero j w.property.ne')]
  rw [hEq] at hScaled
  refine weightedJetBound_mono_bound ?_ hScaled
  rw [abs_of_nonneg hqPos]
  exact mul_le_of_le_one_left h.1 hqLeOne

/-- Unscale a weighted jet bound for `(w : ℝ) ^ j • f` at scale `w` to a weighted jet bound for `f`
at any smaller positive scale `v ≤ w` with bound `|R| / v ^ j` (using `1 / w ^ j ≤ 1 / v ^ j`). -/
theorem weightedJetBound_unscale_to_smaller {J j : ℕ} {O : Set X₀} (hO : IsOpen O)
    {f : X₀ → Y₀} (hf : ContDiffOn ℝ ∞ f O) {v w : {s : ℝ // 0 < s}} (hvw : (v : ℝ) ≤ (w : ℝ))
    {R : ℝ} (h : WeightedJetBound J w O (fun z => (w : ℝ) ^ j • f z) R) :
    WeightedJetBound J v O f (|R| / (v : ℝ) ^ j) := by
  have hDown : WeightedJetBound J v O (fun z => (v : ℝ) ^ j • f z) R :=
    weightedJetBound_pow_downscale hO hf hvw h
  have hScaled := weighted_jet_fixed_scalar (fun z => (v : ℝ) ^ j • f z) hO (hf.const_smul _)
    Subset.rfl v J hDown ((v : ℝ) ^ j)⁻¹
  have hEq : (fun z => ((v : ℝ) ^ j)⁻¹ • ((v : ℝ) ^ j • f z)) = f := by
    funext z
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero j v.property.ne'), one_smul]
  rw [hEq] at hScaled
  refine weightedJetBound_mono_bound ?_ hScaled
  have hvjPos : 0 < (v : ℝ) ^ j := pow_pos v.property j
  rw [abs_of_pos (inv_pos.mpr hvjPos), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (le_abs_self R) hvjPos.le

theorem fullMetricRowJetPrice_mono {S₁ N₁ : Type*}
    [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    [NormedAddCommGroup N₁] [InnerProductSpace ℝ N₁] [FiniteDimensional ℝ N₁]
    {metric : S₁ ≃L[ℝ] StrongDual ℝ S₁} {order : ℕ} {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂)
    {F : S₁ →L[ℝ] N₁} (h : FullMetricRowJetPrice metric order K₁ F) :
    FullMetricRowJetPrice metric order K₂ F :=
  ⟨h.1, h.2.1, h.2.2.1.trans hK, fun k hk => (h.2.2.2 k hk).trans hK⟩

theorem jointCoefficientPrice_mono_order_scale {n h : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N : NormalMeanChart S h F e σ} {center : E n} {Hh : Type*}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    (P : MaterialHaarRoom laws bodies N center)
    {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂) {v w : {s : ℝ // 0 < s}} (hvw : (v : ℝ) ≤ (w : ℝ))
    {Z : Set (E n)} {fee : ℝ} (hP : P.JointCoefficientPrice J₂ w Z fee) :
    P.JointCoefficientPrice J₁ v Z fee := by
  intro a size field same ix
  exact weightedJetBound_mono_scale hvw (weightedJetBound_le_order hJ (hP a size field same ix))

/-- Exact order inequalities for `PaidMaterialGrades.fixedFlight n`: the fixed-flight jet order
`J` simultaneously accommodates the angular-moment observer bound `observer + p + 5 ≤ J`, the
triangular mean order `(observer + 2) + 1 ≤ J - j` for all `j ≤ p`, and `p ≤ J`. -/
theorem fixedFlight_grade_inequalities (n stage m : ℕ) :
    let depth := nativeGridFeedbackDepth n stage
    let p := depth - 520
    let observer := quarticFeedbackBase m depth (0 : Fin 2).castSucc
    let J := quarticFeedbackBase ((@PaidMaterialGrades.fixedFlight n n).grade stage m) depth
      (0 : Fin 2).castSucc + 3
    observer + p + 5 ≤ J ∧
      (∀ j ≤ p, (observer + 2) + 1 ≤ J - j) ∧
      (observer + 2) + 1 ≤ J ∧
      p ≤ J := by
  intro depth p observer J
  have hobs : observer = m + 2 * (depth + 1) := by
    simp [observer, quarticFeedbackBase]
  have hJ : J = (m + p + 3) + 2 * (depth + 1) + 3 := by
    simp [J, p, depth, PaidMaterialGrades.fixedFlight, quarticFeedbackBase]
  refine ⟨by omega, fun j hj => by omega, by omega, by omega⟩

/-- Loss invariance of the Stage-0 calibrated Gaussian seed costs under padding `(costs.mean 1).loss`
to any prescribed `M₁ : ℝ≥0` (such as `Neon2TwoTierUnifiedBudget.twoTierPadLoss`). -/
theorem calibrated_twoTier_seedCosts_losses {n : ℕ} {M L : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {Test : Type*} [Fintype Test]
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (stage m multiplicity nodes meanGrade : ℕ)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (meanSource meanPosition meanVelocity mass intensity shape frequency : ℝ≥0)
    (costs : NativeGridSeedCosts) :
    let purchased := originalFirstMeanSeedCosts costs meanGrade meanSource meanPosition meanVelocity
    let raw := calibratedSpatialMomentGaussianSeedCosts purchased atlas geometry stage m
      multiplicity nodes dimension exponent mass intensity shape frequency
    raw.primaryCount.loss = (n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent ∧
      raw.primary.loss = ((n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent) +
        quarticFeedbackOrder m (nativeGridFeedbackDepth n stage) ∧
      (∀ i, (raw.mean i).loss = (costs.mean i).loss) ∧
      raw.meanError = costs.meanError := by
  intro purchased raw
  have h1 := calibratedSpatialMomentGaussianSeedCosts_losses purchased atlas geometry stage m
    multiplicity nodes dimension exponent mass intensity shape frequency
  have h2 := originalFirstMeanSeedCosts_paid costs meanGrade meanSource meanPosition meanVelocity
  refine ⟨h1.1, h1.2.1, fun i => (h1.2.2 i).trans (h2.2.2.2.2.2.2.1 i), ?_⟩
  exact h2.2.2.2.2.2.2.2

end WeightedJetHelpers

end CriticalEmbedding.Feedback.Neon2Stage0GaussianBridge
