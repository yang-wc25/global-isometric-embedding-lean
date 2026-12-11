import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryBudgets
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalPrimaryGridCounts

/-!
# The same elected parameters for spatial and spectral sampling

The count is purchased from the original lattice and finite angular
inventory. Its exponent may be enlarged by the finite sublevel prices
before any physical amplitude or sampled site is selected. The actual
native selector then supplies all three auxiliary exponents as beta.
No independent parameter witness is substituted into the spatial law.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

local notation "Pos" => {s : ℝ // 0 < s}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

namespace ForcingSeedRate

/-- Enlarge an early exponent without changing the actual source or
the coefficient of its bound. -/
def withAdditionalLoss (A : ForcingSeedRate) (extra : ℝ≥0) : ForcingSeedRate :=
  {A with loss := A.loss + extra}

theorem value_mono_loss {A B : ForcingSeedRate} {h δ τ : ℝ}
    (hh : 0 < h) (small : h ≤ 1) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (coefficient : A.coefficient ≤ B.coefficient) (loss : A.loss ≤ B.loss) (d : ℕ) :
    A.value h δ τ d ≤ B.value h δ τ d := by
  have losses : (A.loss : ℝ) ≤ B.loss := loss
  have coefficients : (A.coefficient : ℝ) ≤ B.coefficient := coefficient
  have exponent : -(B.loss : ℝ) * τ ≤ -(A.loss : ℝ) * τ := by
    nlinarith only [mul_le_mul_of_nonneg_right losses hτ]
  have power := Real.rpow_le_rpow_of_exponent_ge hh small exponent
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul coefficients power (Real.rpow_nonneg hh.le _) B.coefficient.property)
    (Real.rpow_nonneg hδ _)

theorem Pays.enlarge_loss {A : ForcingSeedRate} {h δ τ x : ℝ} {d : ℕ}
    (paid : A.Pays h δ τ d x) (hh : 0 < h) (small : h ≤ 1)
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (extra : ℝ≥0) :
    (A.withAdditionalLoss extra).Pays h δ τ d x := by
  refine ⟨paid.nonneg, paid.bound.trans ?_⟩
  exact value_mono_loss (A := A) (B := A.withAdditionalLoss extra) hh small hδ hτ le_rfl (le_self_add (a := A.loss) (b := extra)) d

end ForcingSeedRate

/-- The actual lattice needs grid loss one and cutoff loss one. The
finite spectral calibration is added to that same early count rate. -/
def samplingGridCountRate {I : Type*} [Fintype I]
    (n tags : ℕ) (C : ℝ≥0) (dv : I → ℕ) (c : I → Pos) : ForcingSeedRate :=
  (primaryGridCountRate n tags C 2).withAdditionalLoss (finiteSpectralCalibration n dv c)

@[simp] theorem samplingGridCountRate_coefficient {I : Type*} [Fintype I]
    (n tags : ℕ) (C : ℝ≥0) (dv : I → ℕ) (c : I → Pos) :
    (samplingGridCountRate n tags C dv c).coefficient = (tags : ℝ≥0) * (2 * C + 5) ^ n := rfl

@[simp] theorem samplingGridCountRate_loss {I : Type*} [Fintype I]
    (n tags : ℕ) (C : ℝ≥0) (dv : I → ℕ) (c : I → Pos) :
    (samplingGridCountRate n tags C dv c).loss = (n : ℝ≥0) * 2 + finiteSpectralCalibration n dv c := rfl

theorem samplingGridCountRate_spatial {I : Type*} [Fintype I]
    (n tags : ℕ) (C : ℝ≥0) (dv : I → ℕ) (c : I → Pos) :
    2 * (n : ℝ) ≤ ((samplingGridCountRate n tags C dv c).loss : ℝ) := by
  rw [samplingGridCountRate_loss]
  push_cast
  linarith only [(finiteSpectralCalibration n dv c).property]

theorem samplingGridCountRate_spectral {I : Type*} [Fintype I]
    (n tags : ℕ) (C : ℝ≥0) (dv : I → ℕ) (c : I → Pos) (i : I) :
    spectralCalibration n (dv i) (c i) ≤ (samplingGridCountRate n tags C dv c).loss := by
  exact (spectralCalibration_le_finite n dv c i).trans (le_add_of_nonneg_left (by positivity))

/-- The count estimate concerns the original closed active bodies.
Adding the sublevel loss only enlarges its valid numerical budget. -/
theorem samplingGridCountRate_pays {I «D» : Type*} [Fintype I]
    (n tags : ℕ) (C : ℝ≥0) (dv : I → ℕ) (c : I → Pos) (S : Finset «D»)
    {h δ τ : ℝ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (count : (S.card : ℝ) ≤ tags * (2 * ((C : ℝ) * h ^ (-(2 : ℝ) * τ)) + 5) ^ n) :
    (samplingGridCountRate n tags C dv c).Pays h δ τ 0 (S.card : ℝ) := by
  have original := primaryGridCountRate_pays S tags C 2 (δ := δ) hh small hτ count
  exact original.enlarge_loss hh small hδ hτ (finiteSpectralCalibration n dv c)

/-- The actual mesh d h^beta and cutoff radius d h^(-beta) give
the exponent beta+beta. This original count, before its conservative
budget enlargement, pays the calibrated tariff used by the assembly. -/
theorem samplingGridCountRate_original_count {I «D» : Type*} [Fintype I]
    {n r : ℕ} (P : PhysicalFeedbackParameters n r) (tags : ℕ)
    (C : ℝ≥0) (dv : I → ℕ) (c : I → Pos) (S : Finset «D»)
    {h δ : ℝ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 ≤ δ)
    (count : (S.card : ℝ) ≤ tags * (2 * ((C : ℝ) * h ^ (-(P.β + P.β))) + 5) ^ n) :
    (samplingGridCountRate n tags C dv c).Pays h δ (P.β + P.η) 0 (S.card : ℝ) := by
  apply samplingGridCountRate_pays n tags C dv c S hh small hδ
    (add_nonneg P.beta_pos.le P.eta_pos.le)
  have exponent : -(2 : ℝ) * (P.β + P.η) ≤ -(P.β + P.β) := by
    linarith only [P.eta_pos]
  have power := Real.rpow_le_rpow_of_exponent_ge hh small exponent
  have larger : 2 * ((C : ℝ) * h ^ (-(P.β + P.β))) + 5 ≤
      2 * ((C : ℝ) * h ^ (-(2 : ℝ) * (P.β + P.η))) + 5 := by
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left power C.property) (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
  exact count.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) larger n) (Nat.cast_nonneg tags))

section NativeParameters

variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)

/-- The original count loss is a part of the same finite feedback
inventory. The selector pays it before any spatial lattice is built. -/
theorem nativeGridFeedbackParameters_primary_fee (r m : ℕ) (R : Fin 3 → MixedInverseRates)
    (K : NativeGridSeedCosts) (count : ℝ≥0) :
    let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
    (K.primaryCount.loss : ℝ) * (P.β + P.η) ≤ 1 / 160 := by
  intro P
  let inventory := nativeGridParameterLoss (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
  have paid := physicalSamplingParameters_total_fee n r (feedbackLossTotal Finset.univ inventory)
    (feedbackLossTotal_nonneg Finset.univ inventory)
  have part := nativeGridParameterLoss_primary (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
  exact (mul_le_mul_of_nonneg_right part (add_nonneg P.beta_pos.le P.eta_pos.le)).trans paid

/-- Set delta = nu = beta in the actual selector. The local square-root
mass loss is then smaller than the already paid full count loss. -/
theorem nativeGridFeedbackParameters_spatial_reserve (r m : ℕ) (R : Fin 3 → MixedInverseRates)
    (K : NativeGridSeedCosts) (count : ℝ≥0) (spatial : 2 * (n : ℝ) ≤ K.primaryCount.loss) :
    let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
    spatialPrimaryLoss n P.β P.β ≤ 1 / 40 := by
  intro P
  have fee := nativeGridFeedbackParameters_primary_fee (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis r m R K count
  have counted := mul_le_mul_of_nonneg_right spatial (add_nonneg P.beta_pos.le P.eta_pos.le)
  have exactLoss : spatialPrimaryLoss n P.β P.β ≤ 2 * (n : ℝ) * (P.β + P.η) := by
    unfold spatialPrimaryLoss
    nlinarith only [mul_nonneg (Nat.cast_nonneg n) P.beta_pos.le,
      mul_nonneg (Nat.cast_nonneg n) P.eta_pos.le]
  exact (exactLoss.trans counted).trans (fee.trans (by norm_num))

/-- Every calibrated angular test, the spatial mass and the original
radius/determinant ratio refer to precisely the same native P. -/
theorem nativeGridFeedbackParameters_sampling_window {I : Type*} [Fintype I]
    (r m : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts) (count : ℝ≥0)
    (dv : I → ℕ) (c : I → Pos) (spatial : 2 * (n : ℝ) ≤ K.primaryCount.loss)
    (spectral : ∀ i, spectralCalibration n (dv i) (c i) ≤ K.primaryCount.loss) :
    let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
    P.β < P.η ∧ spatialPrimaryLoss n P.β P.β ≤ 1 / 40 ∧
      P.β + P.β ≤ 2 * (P.β + P.η) ∧
      P.detLoss < physicalFeedbackMargin r - P.β - P.β ∧
      ∀ i, 12 * (n : ℝ) * (P.β + P.β + P.β) <
        min (P.η - P.β) ((c i : ℝ) * P.η - 2 * (dv i : ℝ) * P.β) := by
  intro P
  refine ⟨nativeGridFeedbackParameters_separated (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis r m R K count,
    nativeGridFeedbackParameters_spatial_reserve (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r m R K count spatial,
    by linarith only [P.eta_pos], P.sampling_ratio_gap, ?_⟩
  intro i
  exact nativeGridFeedbackParameters_spectral_gap (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis r m R K count (c i) (dv i) (spectral i)

end NativeParameters

section PhysicalAtlas

variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]

@[simp] theorem NativeGridSeedCosts.physicalAtlasPrices_primaryCount
    (K : NativeGridSeedCosts) (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A) (r m : ℕ) :
    (K.physicalAtlasPrices A windows.window windows.closed windows.inside r m).primaryCount = K.primaryCount := rfl

/-- The actual Gaussian tariff is formed using the calibrated count,
before the atlas prices and before the single native selector. -/
def NativeGridSeedCosts.withSpatialSampling {I : Type*} [Fintype I]
    (K : NativeGridSeedCosts) (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (r m tags : ℕ) (C : ℝ≥0) (dv : I → ℕ) (c : I → Pos) (atom shape freq : ℝ≥0) : NativeGridSeedCosts :=
  K.withSpatialGaussian A windows r m (samplingGridCountRate n tags C dv c) atom shape freq

@[simp] theorem NativeGridSeedCosts.withSpatialSampling_primaryCount {I : Type*} [Fintype I]
    (K : NativeGridSeedCosts) (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (r m tags : ℕ) (C : ℝ≥0) (dv : I → ℕ) (c : I → Pos) (atom shape freq : ℝ≥0) :
    (K.withSpatialSampling A windows r m tags C dv c atom shape freq).primaryCount =
      samplingGridCountRate n tags C dv c := rfl

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)

theorem pricedGridParameters_spatial_reserve
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (spatial : 2 * (n : ℝ) ≤ raw.primaryCount.loss) :
    let P := pricedGridParameters (κ := κ) (q := q) j β basis A windows r m rates raw
    spatialPrimaryLoss n P.β P.β ≤ 1 / 40 := by
  exact nativeGridFeedbackParameters_spatial_reserve (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis r m (fun i ↦ (rates i).buffered)
    (raw.physicalAtlasPrices A windows.window windows.closed windows.inside r m)
    (nativeGridCountRate «ι» n) spatial

/-- This is the P used by the spatial Gaussian assembly, not another
existential witness satisfying only its spatial inequality. -/
theorem pricedGridParameters_spatial_sampling {I : Type*} [Fintype I]
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A) (r m tags : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (C : ℝ≥0) (dv : I → ℕ) (c : I → Pos) (atom shape freq : ℝ≥0) :
    let cost := raw.withSpatialSampling A windows r m tags C dv c atom shape freq
    let P := pricedGridParameters (κ := κ) (q := q) j β basis A windows r m rates cost
    P.β < P.η ∧ spatialPrimaryLoss n P.β P.β ≤ 1 / 40 ∧
      P.β + P.β ≤ 2 * (P.β + P.η) ∧
      P.detLoss < physicalFeedbackMargin r - P.β - P.β ∧
      ∀ i, 12 * (n : ℝ) * (P.β + P.β + P.β) <
        min (P.η - P.β) ((c i : ℝ) * P.η - 2 * (dv i : ℝ) * P.β) := by
  intro cost P
  apply nativeGridFeedbackParameters_sampling_window (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis r m (fun i ↦ (rates i).buffered)
    (cost.physicalAtlasPrices A windows.window windows.closed windows.inside r m)
    (nativeGridCountRate «ι» n) dv c
  · exact samplingGridCountRate_spatial n tags C dv c
  · exact samplingGridCountRate_spectral n tags C dv c

/-- The same amplitude cap pays the already purchased unit inverses,
the grid spacing and the finite original ordinary/angular bad events. -/
theorem exists_priced_spatial_sampling_cap {I : Type*} [Fintype I]
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A) (r m tags : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (C : ℝ≥0) (dv : I → ℕ) (c : I → Pos) (atom shape freq : ℝ≥0)
    (fraction : Pos) (ordinary angular dependence : I → ℝ≥0) :
    let cost := raw.withSpatialSampling A windows r m tags C dv c atom shape freq
    let P := pricedGridParameters (κ := κ) (q := q) j β basis A windows r m rates cost
    ∃ cap : ℝ, 0 < cap ∧ cap < 1 ∧
      cap ≤ pricedGridAmplitudeCap (κ := κ) (q := q) j β basis A windows r m rates cost fraction ∧
      ∀ h : ℝ, 0 < h → h ≤ cap → ∀ i,
        ((ordinary i : ℝ) * h ^ (P.η - P.β) +
          (angular i : ℝ) * h ^ ((c i : ℝ) * P.η - 2 * (dv i : ℝ) * P.β)) *
            (1 + (dependence i : ℝ) * h ^ (-(12 * (n : ℝ) * (P.β + P.β + P.β)))) ≤ 1 / 4 := by
  intro cost P
  have elected := pricedGridParameters_spatial_sampling (κ := κ) (q := q)
    j β basis A windows r m tags rates raw C dv c atom shape freq
  obtain ⟨cap, positive, small, paid⟩ := exists_finite_sampling_power_cap P
    (fun i ↦ (c i : ℝ)) dv elected.2.2.2.2 ordinary angular dependence
  let entry := pricedGridAmplitudeCap (κ := κ) (q := q) j β basis A windows r m rates cost fraction
  have early := pricedGridAmplitudeCap_spec (κ := κ) (q := q)
    j β basis A windows r m rates cost fraction
  refine ⟨min entry cap, lt_min early.1 positive,
    (min_le_right _ _).trans_lt small, min_le_left _ _, ?_⟩
  intro h hh hc i
  exact paid h hh (hc.trans (min_le_right _ _)) i

end PhysicalAtlas

section LateOrders

private theorem exists_order_for_power {e : ℝ} (he : 0 < e) (target : ℝ) :
    ∃ N : ℕ, target < (N : ℝ) * e := by
  obtain ⟨N, large⟩ := exists_nat_gt (target / e)
  exact ⟨N, (div_lt_iff₀ he).mp large⟩

/-- After beta and eta, the angular Taylor, spatial quadrature and
cutoff orders may be raised. They are not new forced iterations and
do not change the depth already used in the loss inventory. -/
theorem exists_late_sampling_orders {n r : ℕ} (P : PhysicalFeedbackParameters n r)
    (g₀ : ℝ) (hg₀ : 0 < g₀) (oldGoal fineGoal tailGoal : ℝ) :
    ∃ Q angle space tail : ℕ,
      oldGoal < ((Q + 1 : ℕ) : ℝ) * g₀ ∧
      fineGoal < ((Q + 1 : ℕ) : ℝ) * P.β ∧
      max oldGoal fineGoal < ((angle + 1 : ℕ) : ℝ) * P.β ∧
      max oldGoal fineGoal < (space : ℝ) * P.β ∧
      tailGoal < (tail : ℝ) * P.β := by
  obtain ⟨Q₀, old⟩ := exists_order_for_power hg₀ oldGoal
  obtain ⟨Q₁, fine⟩ := exists_order_for_power P.beta_pos fineGoal
  obtain ⟨N, both⟩ := exists_order_for_power P.beta_pos (max oldGoal fineGoal)
  obtain ⟨T, tail⟩ := exists_order_for_power P.beta_pos tailGoal
  let Q := max Q₀ Q₁
  have left : (Q₀ : ℝ) ≤ Q := Nat.cast_le.mpr (le_max_left _ _)
  have right : (Q₁ : ℝ) ≤ Q := Nat.cast_le.mpr (le_max_right _ _)
  refine ⟨Q, N, N, T, ?_, ?_, ?_, both, tail⟩
  · have larger := mul_le_mul_of_nonneg_right left hg₀.le
    push_cast
    nlinarith only [old, larger, hg₀]
  · have larger := mul_le_mul_of_nonneg_right right P.beta_pos.le
    push_cast
    nlinarith only [fine, larger, P.beta_pos]
  · push_cast
    nlinarith only [both, P.beta_pos]

/-- The two width bands have the old/fine targets from the original
mean calculation. The tail target may include every requested jet. -/
theorem exists_paper_sampling_orders {n r : ℕ} (P : PhysicalFeedbackParameters n r)
    (g₀ : ℝ) (hg₀ : 0 < g₀) (eStar tailGoal : ℝ) :
    ∃ Q angle space tail : ℕ,
      (1 + 1 / 8 : ℝ) < ((Q + 1 : ℕ) : ℝ) * g₀ ∧
      1 / 8 + 3 * blockExponent r + eStar < ((Q + 1 : ℕ) : ℝ) * P.β ∧
      max (1 + 1 / 8 : ℝ) (1 / 8 + 3 * blockExponent r + eStar) < ((angle + 1 : ℕ) : ℝ) * P.β ∧
      max (1 + 1 / 8 : ℝ) (1 / 8 + 3 * blockExponent r + eStar) < (space : ℝ) * P.β ∧
      tailGoal < (tail : ℝ) * P.β :=
  exists_late_sampling_orders P g₀ hg₀ _ _ _

/-- The growing cutoff still fits a fixed physical buffer. The bound
holds for both surviving widths and the same beta, including an empty
chart menu since the coefficient is allowed to be zero. -/
theorem exists_spatial_cutoff_cap {n r : ℕ} (P : PhysicalFeedbackParameters n r)
    (C : ℝ≥0) (radius : Pos) :
    ∃ cap : ℝ, 0 < cap ∧ cap < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ cap →
      h ^ P.β ≤ 1 ∧ ∀ x : ℝ, (x = blockExponent r ∨ x = blockExponent r + 2 * P.β) →
        (C : ℝ) * (Real.sqrt (h ^ x) / h ^ P.β) ≤ radius ∧
          0 < Real.sqrt (h ^ x) * h ^ P.β ∧
          Real.sqrt (h ^ x) * h ^ P.β ≤ Real.sqrt (h ^ x) := by
  let e := blockExponent r / 2 - P.β
  have he : 0 < e := P.primary_spatial_band.2.2.1
  obtain ⟨positive, small, paid⟩ := fixedSourceThreshold_spec C.property he radius.property
  refine ⟨fixedSourceThreshold C e radius, positive, small, ?_⟩
  intro h hh entry
  have h1 : h ≤ 1 := entry.trans small.le
  have cutoff : h ^ P.β ≤ 1 := Real.rpow_le_one hh.le h1 P.beta_pos.le
  refine ⟨cutoff, ?_⟩
  intro x band
  have coarse : blockExponent r ≤ x := by
    rcases band with same | same
    · exact same.ge
    · rw [same]
      linarith only [P.beta_pos]
  have exponent : e ≤ x / 2 - P.β := by dsimp only [e]; linarith only [coarse]
  have decay := Real.rpow_le_rpow_of_exponent_ge hh h1 exponent
  have price := paid h 1 hh entry zero_lt_one le_rfl 1 le_rfl C C.property le_rfl
  simp only [one_mul, pow_one] at price
  have fit : (C : ℝ) * (Real.sqrt (h ^ x) / h ^ P.β) ≤ radius := by
    rw [P.growing_radius_identity hh]
    exact (mul_le_mul_of_nonneg_left decay C.property).trans (by rw [mul_comm]; exact price)
  have root : 0 < Real.sqrt (h ^ x) := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  exact ⟨fit, mul_pos root (Real.rpow_pos_of_pos hh _), by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left cutoff root.le⟩

end LateOrders

#print axioms samplingGridCountRate_pays
#print axioms samplingGridCountRate_original_count
#print axioms nativeGridFeedbackParameters_primary_fee
#print axioms nativeGridFeedbackParameters_sampling_window
#print axioms pricedGridParameters_spatial_sampling
#print axioms exists_priced_spatial_sampling_cap
#print axioms exists_paper_sampling_orders
#print axioms exists_spatial_cutoff_cap

end CriticalEmbedding.Convergence
end
