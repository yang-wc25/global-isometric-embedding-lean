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

section CountedAtoms
open scoped Classical
variable {n : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance countedChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance countedChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance countedFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

/-- Total cost of the active labels, independently of the size of the ambient index type. -/
theorem spatialPrimary_counted_atom_sum {I : Type*} (active : Finset I) (tags : ℕ)
    (h δ ν : ℝ) (hh : 0 < h) (small : h ≤ 1) (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (halo radius : ℝ≥0) (t : I → ℝ) (v : ℝ) (vn : 0 ≤ v)
    (intensity : ∀ a, t a ≤ (radius:ℝ)^2)
    (count : (active.card:ℝ) ≤ (tags:ℝ)*(2*(halo:ℝ)*h^(-(δ+ν))+5)^n) :
    (∑ a ∈ active, Real.sqrt (h^((n:ℝ)*δ))*Real.sqrt (t a)*v) ≤
      spatialPrimaryTotalPrice n tags 1 halo radius*v*h^(-spatialPrimaryLoss n δ ν) := by
  have bound (a : I) : Real.sqrt (t a) ≤ (radius:ℝ) :=
    (Real.sqrt_le_sqrt (intensity a)).trans_eq (Real.sqrt_sq radius.property)
  have big : 1 ≤ h^(-(δ+ν)) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hh small (show -(δ+ν) ≤ 0 by linarith)
  have factor : 2*(halo:ℝ)*h^(-(δ+ν))+5 ≤ (2*(halo:ℝ)+5)*h^(-(δ+ν)) := by nlinarith only [big]
  have hp : (h^(-(δ+ν)))^n = h^(-((n:ℝ)*(δ+ν))) := by
    rw [← Real.rpow_mul_natCast hh.le]
    congr 1
    ring
  have count' : (active.card:ℝ) ≤ (tags:ℝ)*(2*(halo:ℝ)+5)^n*h^(-((n:ℝ)*(δ+ν))) := by
    have bounded := pow_le_pow_left₀ (show 0 ≤ 2*(halo:ℝ)*h^(-(δ+ν))+5 by positivity) factor n
    exact count.trans ((mul_le_mul_of_nonneg_left bounded (Nat.cast_nonneg _)).trans_eq (by rw [mul_pow,hp]; ring))
  have root : Real.sqrt (h^((n:ℝ)*δ)) = h^((n:ℝ)*δ/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hh.le]
    congr 1
    ring
  calc
    _ ≤ ∑ _a ∈ active, Real.sqrt (h^((n:ℝ)*δ))*(radius:ℝ)*v := by
      exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (bound a) (Real.sqrt_nonneg _)) vn
    _ = (active.card:ℝ)*(h^((n:ℝ)*δ/2)*(radius:ℝ)*v) := by
      rw [Finset.sum_const,nsmul_eq_mul,root]
    _ ≤ ((tags:ℝ)*(2*(halo:ℝ)+5)^n*h^(-((n:ℝ)*(δ+ν))))*(h^((n:ℝ)*δ/2)*(radius:ℝ)*v) :=
      mul_le_mul_of_nonneg_right count' (mul_nonneg (mul_nonneg (Real.rpow_nonneg hh.le _) radius.2) vn)
    _ = _ := by
      rw [← spatialPrimary_mass_exponents hh n]
      simp only [spatialPrimaryTotalPrice,Nat.cast_one,Real.sqrt_one,mul_one]
      ring

variable {«ι» M : Type*} [Fintype «ι»] {N : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
variable (L : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (B : Fin N → FixedGaussianMaterial L)
  (t : Fin N → ℝ) (law : Measure (Fin N)) [IsFiniteMeasure law]
  (G : GlobalSamplingPrimary (Fin N) n M)
local notation "waveAt" => (fun a : Fin N ↦ ((B a).width:ℝ)^2)
local notation "activeAt" => (fun b z ↦ activeIntegerPacketModes L.chart
  (fun a : Fin N ↦ (B a).source) (fun a ↦ (B a).body) b z)
local notation "readings" => (fixedLabelCells N).positions law id G

/-- Use the measured gain of each reconstructed row directly. Both packet
components retain their original label, support and wavelength. -/
def spatialPrimaryCosts_of_counted_atoms_direct (m depth S : ℕ)
    (δ ν : ℝ) (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (reserve : spatialPrimaryLoss n δ ν ≤ 1/40)
    (tags : ℕ) (halo radius freq shape E : ℝ≥0)
    (intensity : ∀ a : Fin N, t a ≤ (radius:ℝ)^2)
    (count : ∀ b z, z ∈ L.obs b →
      ((activeAt b z).card:ℝ) ≤ (tags:ℝ)*(2*(halo:ℝ)*L.amplitude^(-(δ+ν))+5)^n)
    (raw : ∀ a : Fin N, SampledGaussianMaterial (B a).chart (B a).body
      ((B a).onManifold (B a).nativeReal) ((B a).onManifold (B a).nativeImag)
      ((B a).extension.phase ∘ ((B a).chart.symm : X → M)) (waveAt a) (quarticFeedbackOrder m depth))
    (profile : ∀ a, (raw a).profile ≤ shape) (frequency : ∀ a, ‖(raw a).frequency‖ ≤ freq)
    (small : ∀ a : Fin N, ((B a).width:ℝ) ≤ 1) (band : ∀ a, L.δ ≤ waveAt a)
    (buffer : Pos)
    (sourceGain : ∀ a : Fin N, (waveAt a)*(((B a).width:ℝ)/buffer)^S ≤ L.amplitude^(2:ℝ))
    (row : Fin N → X → X → X → ℝ)
    (reconstructed : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, (B a).spatialSite.sourceProjection
      L.reference L.σ u v =ᶠ[𝓝 x] ((waveAt a)*(((B a).width:ℝ)/buffer)^S) • row a u v)
    (regular : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, ContDiffAt ℝ m (row a u v) x)
    (jet : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ k ≤ m, ∀ u v,
      L.δ^k*‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (E:ℝ)*‖u‖*‖v‖)
    (realEq : ∀ a, (readings).realPosition a = Real.sqrt (L.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeReal))
    (imagEq : ∀ a, (readings).imagPosition a = Real.sqrt (L.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeImag)) :
    let A := spatialPrimaryTotalPrice n tags 1 halo radius
    let g := quarticFeedbackOrder m depth
    let P := packetTransitionPrice (L.transition g) g*spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor L.atlas L.window L.closed L.inside m*E
    SampledPrimaryCosts (fixedLabelCells N) law id G waveAt L m depth (A*P) (A*Q) := by
  intro A g P Q
  let coef (a : Fin N) := Real.sqrt (L.amplitude^((n:ℝ)*δ))*Real.sqrt (t a)
  let h := L.amplitude
  let charge (b : «ι») (z : X) (C₀ : ℝ) (a : Fin N) := coef a * (if a ∈ activeAt b z then C₀ else 0)
  have c0 (a : Fin N) : 0 ≤ coef a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hpos := L.positive
  have TR := L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside g
  have tr0 : 0 ≤ packetTransitionPrice (L.transition g) g := by
    have hT : 0 ≤ L.transition g := zero_le_one.trans TR.1
    unfold packetTransitionPrice
    positivity
  have ep0 := (gaussianProjectionFactor_spec L.atlas L.window L.closed L.inside m).2.1
  have Q0 : 0 ≤ Q := mul_nonneg ep0 E.2
  have P0 : 0 ≤ P := mul_nonneg tr0 (by unfold spatialPrimaryNativePrice; positivity)
  have A0 : 0 ≤ A := by dsimp [A,spatialPrimaryTotalPrice]; positivity
  have decomp (a : Fin N) :
      (readings).realPosition a = coef a • (B a).onManifold (B a).nativeReal ∧
      (readings).imagPosition a = coef a • (B a).onManifold (B a).nativeImag :=
    ⟨(realEq a).trans (mul_smul _ _ _).symm,(imagEq a).trans (mul_smul _ _ _).symm⟩
  have paid (b : «ι») (z : X) (hz : z ∈ L.obs b) (v : ℝ) (vn : 0 ≤ v) :
      ∑ a, charge b z v a ≤ A*v*h^(-spatialPrimaryLoss n δ ν) := by
    have grid := spatialPrimary_counted_atom_sum (n := n) (activeAt b z) tags h δ ν hpos L.small hδ hν
      halo radius t v vn intensity (count b z hz)
    have equal : (∑ a, charge b z v a) = ∑ a ∈ activeAt b z, coef a*v := by
      simp only [charge,mul_ite,mul_zero,activeIntegerPacketModes,Finset.sum_filter,Finset.mem_filter,Finset.mem_univ,true_and]
    exact equal.trans_le grid
  have realFee0 : 0 ≤ Q*h^(2:ℝ) := mul_nonneg Q0 (Real.rpow_nonneg hpos.le _)
  have totals (b : «ι») (z : X) (hz : z ∈ L.obs b) := spatialPrimary_two_charges hpos L.small A0 P0 Q0 reserve
    (paid b z hz P P0) (paid b z hz (Q*h^(2:ℝ)) realFee0)
  refine { value := fun b z a ↦ charge b z P a
           error := fun b z _ a ↦ charge b z (Q*h^(2:ℝ)) a
           wave_ne := fun a ↦ pow_ne_zero 2 (B a).width.property.ne'
           native := ?_, homogeneous := ?_, movement := ?_, comparison := ?_ }
  · intro b z hz a
    have square : ((raw a).spatial:ℝ)^2 = ((B a).width:ℝ)^2 := (raw a).width.symm
    have sr : ((raw a).spatial:ℝ) ≤ 1 := by
      have eq := (sq_eq_sq₀ (raw a).spatial.property.le (B a).width.property.le).1 square
      exact eq.le.trans (small a)
    have obs := spatialPrimary_observed_native L (B a) (raw a) sr (band a) b z hz
    have cap : spatialPrimaryNativePrice g ‖(raw a).frequency‖ (raw a).profile ≤ spatialPrimaryNativePrice g freq shape := by
      have f := pow_le_pow_left₀ (show 0 ≤ max 1 ‖(raw a).frequency‖ by positivity)
        (max_le_max_left 1 (frequency a)) (g+1)
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
      exact mul_le_mul (mul_le_mul_of_nonneg_left f (by positivity)) (by exact_mod_cast profile a)
        (raw a).profile.2 (by positivity)
    have cost :
        (if (L.chart b).symm z ∈ (B a).chart.symm '' (B a).body then
          packetTransitionPrice (L.transition g) g*spatialPrimaryNativePrice g ‖(raw a).frequency‖ (raw a).profile else 0) ≤
        (if a ∈ activeAt b z then P else 0) := by
      simp only [activeIntegerPacketModes,Finset.mem_filter,Finset.mem_univ,true_and]
      split_ifs <;> first | exact mul_le_mul_of_nonneg_left cap tr0 | exact le_rfl
    have he := nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
    have ht := nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz
    have widen {f : M → Y} {v w : ℝ} (h : NativePacketBound (L.chart b) z g L.δ f v) (hw : v ≤ w) :
        NativePacketBound (L.chart b) z g L.δ f w := ⟨h.1.trans hw,fun q hq ↦ (h.2 q hq).trans hw⟩
    rw [(decomp a).1,(decomp a).2]
    exact ⟨nativePacketBound_nonnegative_smul (B a).real_spec.1 he ht (c0 a) (widen obs.1 cost),
      nativePacketBound_nonnegative_smul (B a).imag_spec.1 he ht (c0 a) (widen obs.2 cost)⟩
  · intro b z hz a k hk u v
    obtain ⟨p⟩ := spatialPrimary_projection_row (B a) m S buffer E (row a) (reconstructed a)
      (regular a) (jet a) (sourceGain a) b z hz k hk u v
    let f := fun y ↦ quarticPacketComponent (L.chart b) u v
      (linearStrain (I:=IM) L.σ L.reference ((B a).onManifold (B a).nativeReal)) y
    have actual : (fun y ↦ quarticPacketComponent (L.chart b) u v (linearStrain (I:=IM) L.σ L.reference
        ((readings).realPosition a)) y) = coef a • f := by
      rw [(decomp a).1]
      exact funext fun y ↦ primary_strain_smul L.reference _ (B a).real_spec.1 L.σ (coef a) _ _ _ y
    rw [actual]
    have weight := primary_jet_nonnegative_smul (c0 a) p
    simp only [charge,activeIntegerPacketModes,Finset.mem_filter,Finset.mem_univ,true_and,Q,h,mul_assoc] at weight ⊢
    exact weight
  · intro b z hz
    simp only [pow_one,zero_add,mul_zero,zero_div,Real.rpow_zero,mul_one]
    exact (totals b z hz).1
  · intro b z hz k hk
    simp only [pow_one]
    exact (totals b z hz).2

/-- The real and imaginary packets retain their source labels even when the
total number of charts grows. Only the number meeting the current observation
enters either of the two summation estimates. -/
def spatialPrimaryCosts_of_counted_atoms (m depth r S : ℕ)
    (depthPaid : nativeGridFeedbackDepth n r+1 ≤ S)
    (δ ν : ℝ) (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (reserve : spatialPrimaryLoss n δ ν ≤ 1/40)
    (tags : ℕ) (halo radius freq shape E : ℝ≥0)
    (intensity : ∀ a : Fin N, t a ≤ (radius:ℝ)^2)
    (count : ∀ b z, z ∈ L.obs b →
      ((activeAt b z).card:ℝ) ≤ (tags:ℝ)*(2*(halo:ℝ)*L.amplitude^(-(δ+ν))+5)^n)
    (raw : ∀ a : Fin N, SampledGaussianMaterial (B a).chart (B a).body
      ((B a).onManifold (B a).nativeReal) ((B a).onManifold (B a).nativeImag)
      ((B a).extension.phase ∘ ((B a).chart.symm : X → M)) (waveAt a) (quarticFeedbackOrder m depth))
    (profile : ∀ a, (raw a).profile ≤ shape) (frequency : ∀ a, ‖(raw a).frequency‖ ≤ freq)
    (small : ∀ a : Fin N, ((B a).width:ℝ) ≤ 1) (band : ∀ a, L.δ ≤ waveAt a)
    (buffer : Pos) (bufferRatio : ∀ a : Fin N, ((B a).width:ℝ)/buffer ≤ L.amplitude^(physicalFeedbackMargin r))
    (row : Fin N → X → X → X → ℝ)
    (reconstructed : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, (B a).spatialSite.sourceProjection
      L.reference L.σ u v =ᶠ[𝓝 x] ((waveAt a)*(((B a).width:ℝ)/buffer)^S) • row a u v)
    (regular : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, ContDiffAt ℝ m (row a u v) x)
    (jet : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ k ≤ m, ∀ u v,
      L.δ^k*‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (E:ℝ)*‖u‖*‖v‖)
    (realEq : ∀ a, (readings).realPosition a = Real.sqrt (L.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeReal))
    (imagEq : ∀ a, (readings).imagPosition a = Real.sqrt (L.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeImag)) :
    let A := spatialPrimaryTotalPrice n tags 1 halo radius
    let g := quarticFeedbackOrder m depth
    let P := packetTransitionPrice (L.transition g) g*spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor L.atlas L.window L.closed L.inside m*E
    SampledPrimaryCosts (fixedLabelCells N) law id G waveAt L m depth (A*P) (A*Q) := by
  let h := L.amplitude
  have hpos := L.positive
  have sourceGain (a : Fin N) : (waveAt a)*(((B a).width:ℝ)/buffer)^S ≤ h^(2:ℝ) := by
    have bought : 2 ≤ physicalFeedbackMargin r*(S:ℝ) := by
      have low := (nativeGridFeedbackDepth_spec n r).1
      have high := mul_le_mul_of_nonneg_left (show ((nativeGridFeedbackDepth n r+1:ℕ):ℝ) ≤ S by exact_mod_cast depthPaid)
        (physicalFeedbackMargin_pos r).le
      linarith only [low,high]
    exact (spatialPrimary_depth_ratio hpos L.small (sq_nonneg _) (pow_le_one₀ (B a).width.property.le (small a))
      (B a).width.property.le buffer.property (bufferRatio a) S bought).2
  exact spatialPrimaryCosts_of_counted_atoms_direct L B t law G m depth S δ ν hδ hν reserve
    tags halo radius freq shape E intensity count raw profile frequency small band buffer
    sourceGain row reconstructed regular jet realEq imagEq

#print axioms spatialPrimary_counted_atom_sum
#print axioms spatialPrimaryCosts_of_counted_atoms_direct
#print axioms spatialPrimaryCosts_of_counted_atoms
end CountedAtoms

end CriticalEmbedding.Convergence
end
