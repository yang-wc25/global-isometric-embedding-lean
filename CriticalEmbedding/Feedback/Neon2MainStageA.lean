import CriticalEmbedding.Feedback.Neon2StageAParameters
import CriticalEmbedding.Feedback.Neon2WeightedHermiteClosure
import CriticalEmbedding.Convergence.Smoothing.FixedMomentParameterOrder
import CriticalEmbedding.Endpoint.InstalledQuarticEndpoint

/-!
# Stage-A Non-Circular Parameter Assembly (`Neon2MainStageA`)

Ultra-lightweight zero-`Coefficients/` assembly module connecting `Neon2PreStateBudgetBridge`,
`Neon2StageAParameters`, `FixedMomentParameterOrder`, and W3's `Neon2WeightedHermiteClosure`
rectangle indices so that EVERY Stage-A parameter `(comparison, velocity, parAt, degrees, J₂)`
consumed by `Neon2TwoBandRootEntrance.prescribedMetricTarget_of_twoBand_radial_step` is constructed
deterministically BEFORE `shapeOrder` with ZERO circularity and ZERO parameter mismatch across all
four pillars (W1, W2, W3, and Coordinator):

1. **`twoBandStageACountLoss` & `twoBandStageAPar`**:
   Fixes `L_cnt = (n : ℝ≥0) * 2 + finiteSpectralCalibration n (fun _ : Unit => dv + depthₛ) (fun _ : Unit => c)`
   and `parAt stage = twoTierSamplingPure n stage (stageNextGrade stage) L_cnt`, with:
   - Exact identification `twoBandStageAPar_eq_twoTierSampling` for ANY Stage-B `rawRates`,
     `twoTierBaseCost` loss profile, `extra₀`, `extra₁`, `C_P` (`twoTierSampling_eq_pure`);
   - Exact identification `twoBandStageAPar_eq_calibrated_K1p` proving that
     `pricedGridParameters ... (calibratedSpatialMomentGaussianSeedCosts K₁p ... (fun _ : Unit => dv + depthₛ) (fun _ : Unit => c) ...) = twoBandStageAPar`,
     directly discharging `hparEq` and `hmean0Loss` of `Neon2TwoBandStage2Bridge.stage2_band1_primary_and_mean_of_radial_rooms`
     with ZERO edits to W1/W2/Stage2Bridge!
   - Exact W2 Joint-LLL spectral gap `twoBandStageAPar_spectral_gap`
     (`12 * n * (3 * β) < min (η - β) (c * η - 2 * dv * β)`);
   - Exact count-loss coverage `twoBandStageACountLoss_bounds` (`2 * n ≤ L_cnt`, and whenever
     `(c : ℝ) ≤ 1`, `n + depthₛ ≤ L_cnt`).
2. **`twoBandStageAReqMoment`, `twoBandStageAReqOrder`, `twoBandStageAReqRowOrd`**:
   Exact definitional match to W3's `(P_req, L₂, hgrade 0)` in
   `Neon2WeightedHermiteClosure.raw_driven_weighted_ownerSolve_of_room_and_folded_source` from Stage-A
   `(parAt stage, floor, cap_ang)` (already available via `quote₀` before Stage A).
3. **`twoBandStageAJ2Tunit` & `twoBandStageALadder`**:
   Instantiates `mkTwoBandStageALadder`, giving ALL descending 3-moment (`P_U ≥ P_Y ≥ P_Z`), order,
   row-order (`hgrade 0 + 1 ≤ J_root`), and Band-1 demand-order (`J₂_Tunit ≤ J_root`) inequalities
   in one opaque bundle.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainStageA

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows
open CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
open CriticalEmbedding.Feedback.Neon2WeightedHermiteClosure

local notation "Reg" => (ℕ ⊕ ℕ)

section StageAChoices

universe uM uI uHost

variable {n : ℕ} {M : Type uM} {«ι» : Type uI}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype «ι»] [DecidableEq «ι»]
  {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]

/-- Stage-A calibrated primary-count loss
`L_cnt = (n : ℝ≥0) * 2 + finiteSpectralCalibration n (fun _ : Unit => dv + depthₛ) (fun _ : Unit => c)`:
simultaneously matches `calibratedSpatialMomentGaussianSeedCosts.primaryCount.loss` by `rfl`,
funds W1's `2 * n * β`, Coordinator's `n + depthₛ` (for `c ≤ 1`), and W2's Joint-LLL spectral gap! -/
def twoBandStageACountLoss (n stage dv : ℕ) (c : {s : ℝ // 0 < s}) : ℝ≥0 :=
  (n : ℝ≥0) * 2 + finiteSpectralCalibration n (fun _ : Unit => dv + nativeGridFeedbackDepth n stage) (fun _ : Unit => c)

theorem twoBandStageACountLoss_ge_two_n (n stage dv : ℕ) (c : {s : ℝ // 0 < s}) :
    2 * (n : ℝ≥0) ≤ twoBandStageACountLoss n stage dv c := by
  unfold twoBandStageACountLoss
  rw [mul_comm (2 : ℝ≥0) (n : ℝ≥0)]
  exact le_add_of_nonneg_right bot_le

theorem twoBandStageACountLoss_ge_spectralCalibration (n stage dv : ℕ) (c : {s : ℝ // 0 < s}) :
    spectralCalibration n dv c ≤ twoBandStageACountLoss n stage dv c := by
  have h1 : spectralCalibration n dv c ≤ spectralCalibration n (dv + nativeGridFeedbackDepth n stage) c := by
    rw [← NNReal.coe_le_coe, spectralCalibration_spec, spectralCalibration_spec]
    apply div_le_div_of_nonneg_right _ c.property.le
    push_cast
    linarith
  have h2 : spectralCalibration n (dv + nativeGridFeedbackDepth n stage) c ≤
      finiteSpectralCalibration n (fun _ : Unit => dv + nativeGridFeedbackDepth n stage) (fun _ : Unit => c) :=
    spectralCalibration_le_finite n (fun _ : Unit => dv + nativeGridFeedbackDepth n stage) (fun _ : Unit => c) ()
  exact (h1.trans h2).trans (le_add_of_nonneg_left bot_le)

theorem twoBandStageACountLoss_ge_n_add_depth (n stage dv : ℕ) (c : {s : ℝ // 0 < s}) (hc : (c : ℝ) ≤ 1) :
    (n : ℝ≥0) + (nativeGridFeedbackDepth n stage : ℝ≥0) ≤ twoBandStageACountLoss n stage dv c := by
  have h1 : (n : ℝ≥0) ≤ (n : ℝ≥0) * 2 := by
    rw [mul_two]; exact le_add_of_nonneg_right bot_le
  have h2 : (nativeGridFeedbackDepth n stage : ℝ≥0) ≤
      finiteSpectralCalibration n (fun _ : Unit => dv + nativeGridFeedbackDepth n stage) (fun _ : Unit => c) := by
    have hcal : (nativeGridFeedbackDepth n stage : ℝ≥0) ≤
        spectralCalibration n (dv + nativeGridFeedbackDepth n stage) c := by
      rw [← NNReal.coe_le_coe, spectralCalibration_spec]
      have hnum : (nativeGridFeedbackDepth n stage : ℝ) ≤ 36 * (n : ℝ) + 2 * ((dv + nativeGridFeedbackDepth n stage : ℕ) : ℝ) := by
        push_cast; linarith
      have hdiv : (nativeGridFeedbackDepth n stage : ℝ) ≤ (nativeGridFeedbackDepth n stage : ℝ) / (c : ℝ) := by
        exact (le_div_iff₀ c.property).mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) hc)
      exact hdiv.trans (div_le_div_of_nonneg_right hnum c.property.le)
    exact hcal.trans
      (spectralCalibration_le_finite n (fun _ : Unit => dv + nativeGridFeedbackDepth n stage)
        (fun _ : Unit => c) ())
  unfold twoBandStageACountLoss
  exact add_le_add h1 h2

/-- Stage-A deterministic `PhysicalFeedbackParameters n stage` computed purely from `(n, stage, dv, c)`
BEFORE `shapeOrder`, `chosen`, `rawRates`, `Fout`, or `K_reader`. -/
def twoBandStageAPar (n stage dv : ℕ) (c : {s : ℝ // 0 < s}) : PhysicalFeedbackParameters n stage :=
  twoTierSamplingPure n stage (stageNextGrade stage) (twoBandStageACountLoss n stage dv c)

/-- Exact identification of `twoBandStageAPar` with `twoTierSampling` for ANY Stage-B `rawRates`,
`extra₀`, `extra₁`, `C_P`, and ANY `cost₁` having the `twoTierBaseCost` loss profile. -/
theorem twoBandStageAPar_eq_twoTierSampling (q : ℕ)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis (Fin n) ℝ (E n))
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (stage dv : ℕ) (c : {s : ℝ // 0 < s})
    (rawRates : Fin 3 → MixedInverseRates) (cost₁ : NativeGridSeedCosts)
    (extra₀ extra₁ C_P : ℝ≥0)
    (hC1 : cost₁.primaryCount.loss = twoBandStageACountLoss n stage dv c)
    (hP1 : cost₁.primary.loss = twoBandStageACountLoss n stage dv c +
      ((quarticFeedbackOrder (stageNextGrade stage) (nativeGridFeedbackDepth n stage) : ℕ) : ℝ≥0))
    (hM0 : (cost₁.mean 0).loss = 0)
    (hM1 : (cost₁.mean 1).loss =
      ((8 * (quarticFeedbackBase (stageNextGrade stage) (nativeGridFeedbackDepth n stage) 0 + 3) : ℕ) : ℝ≥0)) :
    twoTierSampling (q := q) j dual basis atlas win stage (stageNextGrade stage)
      rawRates cost₁ extra₀ extra₁ C_P =
    twoBandStageAPar n stage dv c :=
  twoTierSampling_eq_pure (q := q) j dual basis atlas win stage (stageNextGrade stage)
    rawRates cost₁ (twoBandStageACountLoss n stage dv c) extra₀ extra₁ C_P hC1 hP1 hM0 hM1

/-- **Exact Band-1 Calibration Identity**:
Passing `K₁p = twoTierCost₁Padded ... cost₁ extra₀ extra₁ C_P` into
`calibratedSpatialMomentGaussianSeedCosts` (with `Unit`-indexed `(dv + depthₛ, c)`) preserves
`((K₁p).mean 0).loss = 0` AND yields the **EXACT SAME** `PhysicalFeedbackParameters n stage` as
`twoBandStageAPar n stage dv c` — directly discharging `hparEq` and `hmean0Loss` of
`Neon2TwoBandStage2Bridge.stage2_band1_primary_and_mean_of_radial_rooms`! -/
theorem twoBandStageAPar_eq_calibrated_K1p (q : ℕ)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis (Fin n) ℝ (E n))
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (stage dv : ℕ) (c : {s : ℝ // 0 < s})
    (rawRates : Fin 3 → MixedInverseRates) (cost₁ : NativeGridSeedCosts)
    (extra₀ extra₁ C_P : ℝ≥0)
    (hC1 : cost₁.primaryCount.loss = twoBandStageACountLoss n stage dv c)
    (hP1 : cost₁.primary.loss = twoBandStageACountLoss n stage dv c +
      ((quarticFeedbackOrder (stageNextGrade stage) (nativeGridFeedbackDepth n stage) : ℕ) : ℝ≥0))
    (hM0 : (cost₁.mean 0).loss = 0)
    (hM1 : (cost₁.mean 1).loss =
      ((8 * (quarticFeedbackBase (stageNextGrade stage) (nativeGridFeedbackDepth n stage) 0 + 3) : ℕ) : ℝ≥0))
    (mult nodes : ℕ) (mass intensity shape frequency : ℝ≥0) :
    let m₀ := stageNextGrade stage
    let K₁p := twoTierCost₁Padded (q := q) j dual basis atlas win stage m₀ rawRates cost₁ extra₀ extra₁ C_P
    let cal := calibratedSpatialMomentGaussianSeedCosts K₁p atlas win stage m₀ mult nodes
      (fun _ : Unit => dv + nativeGridFeedbackDepth n stage) (fun _ : Unit => c)
      mass intensity shape frequency
    (K₁p.mean 0).loss = 0 ∧
      pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win stage m₀ rawRates cal =
        twoBandStageAPar n stage dv c := by
  intro m₀ K₁p cal
  have hK1pM0 : (K₁p.mean 0).loss = 0 := hM0
  refine ⟨hK1pM0, ?_⟩
  have hSame : pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win stage m₀ rawRates cal =
      pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win stage m₀ rawRates K₁p := by
    unfold pricedGridParameters
    apply original_native_grid_parameters_of_losses (Key₁ := Reg) (Atlas₁ := «ι») (codim₁ := q)
      (Manifold₁ := M) j dual basis stage m₀
    · intro _; rfl
    · exact hP1.symm
    · exact hC1.symm
    · intro _; rfl
  rw [hSame]
  exact ((twoTier_same_sampling_eq (q := q) j dual basis atlas win stage m₀ rawRates cost₁ extra₀ extra₁ C_P).1).trans
    (twoBandStageAPar_eq_twoTierSampling q j dual basis atlas win stage dv c rawRates cost₁ extra₀ extra₁ C_P
      hC1 hP1 hM0 hM1)

/-- Exact W2 Joint-LLL spectral gap `12 * n * (3 * β) < min (η - β) (c * η - 2 * dv * β)`. -/
theorem twoBandStageAPar_spectral_gap (n stage dv : ℕ) (c : {s : ℝ // 0 < s}) :
    let par := twoBandStageAPar n stage dv c
    12 * (n : ℝ) * (par.β + par.β + par.β) <
      min (par.η - par.β) ((c : ℝ) * par.η - 2 * (dv : ℝ) * par.β) :=
  twoTierSamplingPure_spectral_gap n stage (stageNextGrade stage) dv c
    (twoBandStageACountLoss n stage dv c)
    (twoBandStageACountLoss_ge_spectralCalibration n stage dv c)

/-- Stage-A W3 double-row Schwartz rectangle grid from Stage-A `(floor, cap_ang)`. -/
def twoBandStageAGrid (n : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang) :
    ℕ → ℕ → Finset (ℕ × ℕ) :=
  (exists_slot_double_rows_rectangle.{uM, uHost} (n := n) (M := M)
    (qFrame := criticalDim n - n) (Vg := S₀) floor cap_ang hfloor hcap_ang).choose

/-- Stage-A W3 required moment (`P_req`) for stage `stage` and output `(grade_hi, P_out)`. -/
def twoBandStageAReqMoment (n stage : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (par : PhysicalFeedbackParameters n stage)
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (_i : Fin 3) (grade_hi P_out : ℕ) : ℕ :=
  let depthG := nativeGridFeedbackDepth n stage
  let depth := 2 * depthG + 1
  let G_ord := max (grade_hi + 3) P_out
  let grid := twoBandStageAGrid.{uM, uHost} n M S₀ floor cap_ang hfloor hcap_ang
  let N_ord := max 7 (max 1 (historyProfileMoments par))
  let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
  max P_out ((rect ⟨2, by have := nativeGridFeedbackDepth_ge_one n stage; omega⟩).sup Prod.fst)

/-- Stage-A W3 required derivative order (`L₂`) for stage `stage` and output `(grade_hi, P_out)`. -/
def twoBandStageAReqOrder (n stage : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (par : PhysicalFeedbackParameters n stage)
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (_i : Fin 3) (grade_hi P_out : ℕ) : ℕ :=
  let depthG := nativeGridFeedbackDepth n stage
  let depth := 2 * depthG + 1
  let G_ord := max (grade_hi + 3) P_out
  let grid := twoBandStageAGrid.{uM, uHost} n M S₀ floor cap_ang hfloor hcap_ang
  let N_ord := max 7 (max 1 (historyProfileMoments par))
  let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
  (rect ⟨2, by have := nativeGridFeedbackDepth_ge_one n stage; omega⟩).sup Prod.snd

/-- Stage-A W3 required normal-row order (`hgrade 0`) for stage `stage` and output `(grade_hi, P_out)`. -/
def twoBandStageAReqRowOrd (n stage : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (par : PhysicalFeedbackParameters n stage)
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (_i : Fin 3) (grade_hi P_out : ℕ) : ℕ :=
  let depthG := nativeGridFeedbackDepth n stage
  let depth := 2 * depthG + 1
  let G_ord := max (grade_hi + 3) P_out
  let grid := twoBandStageAGrid.{uM, uHost} n M S₀ floor cap_ang hfloor hcap_ang
  let N_ord := max 7 (max 1 (historyProfileMoments par))
  registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord (depth + 1)

/-- Stage-A deterministic velocity price (`64`) discharging `4 * 16 ≤ velocityPrice` in `hbook16`. -/
def twoBandStageAVelocity (_r : ℕ) : ℝ≥0 := 64

/-- Stage-A deterministic comparison price discharging
`4 * 16 + 2 ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ comparisonPrice` in `hbook16`. -/
def twoBandStageAComparison (r : ℕ) : ℝ≥0 :=
  64 + 2 ^ (stageNextGrade r) * 2560

omit [T2Space M] [CompactSpace M] [DecidableEq «ι»] in
/-- Stage-A `QuarticBlockPrices` immediately discharges `Neon2AttenuatedDrivenClosure.hbook16`. -/
theorem twoBandStageA_hbook16 {atlas : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks atlas}
    (hprices : QuarticBlockPrices B twoBandStageAComparison twoBandStageAVelocity) (r : ℕ) :
    4 * (16 : ℝ) ≤ ((B.block r).velocityPrice : ℝ) ∧
    4 * (16 : ℝ) + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * (16 : ℝ) ^ 2) ≤
      ((B.block r).comparisonPrice : ℝ) := by
  have hr := hprices r
  have hr1 := hprices (r + 1)
  refine ⟨?_, ?_⟩
  · rw [hr.2.2.2]; unfold twoBandStageAVelocity; norm_num
  · rw [hr.2.2.1, hr1.1]; unfold twoBandStageAComparison stageNextGrade
    push_cast
    have h16 : (10 : ℝ) * (16 : ℝ) ^ 2 = 2560 := by norm_num
    rw [h16]
    linarith

/-- Stage-A deterministic sub-ball radial-moment degree
`p₂ := ⌈(9/4) / γ⌉₊ + 1` where `γ := par.β / (4 * (D_max + 1))`:
matches `Neon2SubBallQuadrature.subBall_exponent_reserve` definitionally so that
`ρ_sub = c_sub * h ^ γ` simultaneously satisfies `ρ_sub ^ (p₂ + 1) ≤ h ^ (9 / 4)`,
`(9 / 8) < (p₂ + 1) * par.β`, and `c_sub ^ D_max * h ^ (par.β / 4) ≤ ρ_sub ^ d_dim`! -/
def twoBandStageASubBallDegree (n stage dv D_max : ℕ) (c : {s : ℝ // 0 < s}) : ℕ :=
  let par := twoBandStageAPar n stage dv c
  let γ : ℝ := par.β / (4 * ((D_max : ℝ) + 1))
  Nat.ceil ((9 / 4 : ℝ) / γ) + 1

theorem twoBandStageASubBallDegree_spec (n stage dv D_max : ℕ) (c : {s : ℝ // 0 < s}) :
    let par := twoBandStageAPar n stage dv c
    (9 / 8 : ℝ) < ((twoBandStageASubBallDegree n stage dv D_max c + 1 : ℕ) : ℝ) * par.β := by
  intro par
  have hβ : 0 < par.β := par.beta_pos
  have hDpos : (0 : ℝ) < 4 * ((D_max : ℝ) + 1) := by positivity
  let γ : ℝ := par.β / (4 * ((D_max : ℝ) + 1))
  have hγpos : 0 < γ := div_pos hβ hDpos
  have hγlt : γ < par.β := by
    have hGe4 : (1 : ℝ) < 4 * ((D_max : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (D_max : ℝ) := Nat.cast_nonneg D_max
      linarith
    exact div_lt_self hβ hGe4
  have hceil : (9 / 4 : ℝ) / γ ≤ (Nat.ceil ((9 / 4 : ℝ) / γ) : ℝ) := Nat.le_ceil _
  have hPge : (9 / 4 : ℝ) / γ ≤ ((twoBandStageASubBallDegree n stage dv D_max c + 1 : ℕ) : ℝ) := by
    refine hceil.trans ?_
    unfold twoBandStageASubBallDegree
    dsimp only [γ, par]
    push_cast
    linarith
  have hPmulγ : (9 / 4 : ℝ) ≤ ((twoBandStageASubBallDegree n stage dv D_max c + 1 : ℕ) : ℝ) * γ := by
    have := mul_le_mul_of_nonneg_right hPge hγpos.le
    rwa [div_mul_cancel₀ _ hγpos.ne'] at this
  have hPpos : (0 : ℝ) < ((twoBandStageASubBallDegree n stage dv D_max c + 1 : ℕ) : ℝ) := by positivity
  have hlt : ((twoBandStageASubBallDegree n stage dv D_max c + 1 : ℕ) : ℝ) * γ <
      ((twoBandStageASubBallDegree n stage dv D_max c + 1 : ℕ) : ℝ) * par.β :=
    mul_lt_mul_of_pos_left hγlt hPpos
  linarith

/-- Stage-A deterministic transport truncation order `S_ord := ⌈5120 / e⌉₊ + 1`
(matching `Neon2TransportRoomSolver.transport_gap_absorption_cap` definitionally). -/
def twoBandStageASord (stage : ℕ) : ℕ :=
  Nat.ceil ((5120 : ℝ) / blockExponent stage) + 1

/-- Stage-A deterministic transport strain-jet order `m_ord := quarticFeedbackOrder (stageNextGrade stage) depth`. -/
def twoBandStageAMord (n stage : ℕ) : ℕ :=
  quarticFeedbackOrder (stageNextGrade stage) (nativeGridFeedbackDepth n stage)

/-- Stage-A deterministic transport Taylor-freezing order `Q_ord`
(matching `Neon2TransportRoomSolver.transport_gap_absorption_cap` at `m := twoBandStageAMord n stage` definitionally). -/
def twoBandStageAQord (n stage : ℕ) (par : PhysicalFeedbackParameters n stage) : ℕ :=
  let e := blockExponent stage
  twoBandStageASord stage + Nat.ceil ((1280 : ℝ) * (e + 2 * par.β) / e) + twoBandStageAMord n stage + 2

/-- Stage-A deterministic radial-moment degree `p₂ := ⌈(9/8) / par.β⌉₊ + 1` unconditionally
satisfying `(9 / 8 : ℝ) < (p₂ + 1) * par.β`. -/
def twoBandStageADegree (n stage dv : ℕ) (c : {s : ℝ // 0 < s}) : ℕ :=
  Nat.ceil ((9 / 8 : ℝ) / (twoBandStageAPar n stage dv c).β) + 1

theorem twoBandStageADegree_spec (n stage dv : ℕ) (c : {s : ℝ // 0 < s}) :
    let par := twoBandStageAPar n stage dv c
    (9 / 8 : ℝ) < ((twoBandStageADegree n stage dv c + 1 : ℕ) : ℝ) * par.β := by
  intro par
  have hβ : 0 < par.β := par.beta_pos
  have hceil : (9 / 8 : ℝ) / par.β ≤ (Nat.ceil ((9 / 8 : ℝ) / par.β) : ℝ) :=
    Nat.le_ceil _
  have hmul : (9 / 8 : ℝ) ≤ (Nat.ceil ((9 / 8 : ℝ) / par.β) : ℝ) * par.β :=
    (div_le_iff₀ hβ).mp hceil
  have hlt : (Nat.ceil ((9 / 8 : ℝ) / par.β) : ℝ) * par.β <
      ((twoBandStageADegree n stage dv c + 1 : ℕ) : ℝ) * par.β := by
    apply mul_lt_mul_of_pos_right _ hβ
    unfold twoBandStageADegree
    push_cast
    linarith
  exact lt_of_le_of_lt hmul hlt

/-- Stage-A Band-1 `T_unit` demand jet order `J₂_Tunit` satisfying BOTH `Neon2TwoBandStage2Bridge.hShape`
AND full `(K_neu = p₂ + 1)` Neumann + `Q_quad = observer + p₂ + n + 2` joint angular-spatial
quadrature (`observer + 2 * p₂ + n + 4 ≤ J₂_Tunit`) for ANY radial degree `p₂`! -/
def twoBandStageAJ2Tunit (n stage p₂ : ℕ) : ℕ :=
  let m₀ := stageNextGrade stage
  let depth := nativeGridFeedbackDepth n stage
  quarticFeedbackBase m₀ depth (0 : Fin 2).castSucc + 2 * p₂ + n + 8

/-- Complete Stage-A descending 3-moment & order ladder wired directly to W3's `twoBandStageAGrid`
and W1's `twoBandStageAJ2Tunit` at degree `p₂`. -/
def twoBandStageALadder (n stage p₂ : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (par : PhysicalFeedbackParameters n stage)
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang) :
    TwoBandStageALadder n stage :=
  mkTwoBandStageALadder n stage
    (twoBandStageAReqMoment.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang)
    (twoBandStageAReqOrder.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang)
    (twoBandStageAReqRowOrd.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang)
    (twoBandStageAJ2Tunit n stage p₂)

theorem twoBandStageALadder_reqs (n stage p₂ : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (par : PhysicalFeedbackParameters n stage)
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang) :
    let L := twoBandStageALadder.{uM, uHost} n stage p₂ M S₀ par floor cap_ang hfloor hcap_ang
    twoBandStageAReqMoment.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 L.grade₂ 0 ≤ L.P_Z ∧
    twoBandStageAReqMoment.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 1 L.grade_hi₁ L.P_Z ≤ L.P_Y ∧
    twoBandStageAReqMoment.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 0 L.grade_hi₀ L.P_Y ≤ L.P_U ∧
    L.L₂_stage2 = twoBandStageAReqOrder.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 L.grade₂ 0 ∧
    L.L₂_stage1 = twoBandStageAReqOrder.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 1 L.grade_hi₁ L.P_Z ∧
    L.L₂_stage0 = twoBandStageAReqOrder.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 0 L.grade_hi₀ L.P_Y ∧
    L.H_row2 = twoBandStageAReqRowOrd.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 L.grade₂ 0 ∧
    L.H_row1 = twoBandStageAReqRowOrd.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 1 L.grade_hi₁ L.P_Z ∧
    L.H_row0 = twoBandStageAReqRowOrd.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 0 L.grade_hi₀ L.P_Y :=
  mkTwoBandStageALadder_reqs n stage _ _ _ _

theorem twoBandStageAJ2Tunit_ge_shape (n stage p₂ : ℕ) :
    quarticFeedbackBase (stageNextGrade stage)
      (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + p₂ + 5 ≤
    twoBandStageAJ2Tunit n stage p₂ := by
  unfold twoBandStageAJ2Tunit
  dsimp only
  omega

/-- Stage-A Neumann & quadrature output jet order `J_out := max (observer + 2) L.J_root`. -/
def twoBandStageAJout (n stage p₂ : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (par : PhysicalFeedbackParameters n stage)
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang) : ℕ :=
  let L := twoBandStageALadder.{uM, uHost} n stage p₂ M S₀ par floor cap_ang hfloor hcap_ang
  let observer := quarticFeedbackBase (stageNextGrade stage)
    (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
  max (observer + 2) L.J_root

/-- Stage-A joint angular-spatial quadrature derivative order `Q_quad := J_out + p₂ + n + 2`. -/
def twoBandStageAQquad (n stage p₂ : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (par : PhysicalFeedbackParameters n stage)
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang) : ℕ :=
  twoBandStageAJout.{uM, uHost} n stage p₂ M S₀ par floor cap_ang hfloor hcap_ang + p₂ + n + 2

/-- Root-entrance jet order `J₂ stage` chosen in Stage A: simultaneously covers W3's `L.J_root`,
Band-1's `twoBandStageAJ2Tunit`, Neumann order `J_out + p₂ + 2`, transport order `Q_ord + 1`,
AND joint quadrature order `Q_ord + Q_quad + S_ord + 8` with ZERO circularity! -/
def twoBandStageAJ2Root (n stage p₂ : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (par : PhysicalFeedbackParameters n stage)
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang) : ℕ :=
  let Q_ord := twoBandStageAQord n stage par
  let Q_quad := twoBandStageAQquad.{uM, uHost} n stage p₂ M S₀ par floor cap_ang hfloor hcap_ang
  let S_ord := twoBandStageASord stage
  Q_ord + Q_quad + S_ord + 2 * p₂ + n + 16

theorem twoBandStageAJ2Root_bounds (n stage p₂ : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (par : PhysicalFeedbackParameters n stage)
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang) :
    let L := twoBandStageALadder.{uM, uHost} n stage p₂ M S₀ par floor cap_ang hfloor hcap_ang
    let J_out := twoBandStageAJout.{uM, uHost} n stage p₂ M S₀ par floor cap_ang hfloor hcap_ang
    let Q_quad := twoBandStageAQquad.{uM, uHost} n stage p₂ M S₀ par floor cap_ang hfloor hcap_ang
    let Q_ord := twoBandStageAQord n stage par
    let S_ord := twoBandStageASord stage
    let J₂ := twoBandStageAJ2Root.{uM, uHost} n stage p₂ M S₀ par floor cap_ang hfloor hcap_ang
    let observer := quarticFeedbackBase (stageNextGrade stage)
      (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    1 ≤ J₂ ∧
    L.J_root ≤ J₂ ∧
    p₂ ≤ J₂ ∧
    observer + 3 + p₂ ≤ J₂ ∧
    twoBandStageAJ2Tunit n stage p₂ ≤ J₂ ∧
    Q_ord + 1 ≤ J₂ ∧
    Q_ord + Q_quad + S_ord + 8 ≤ J₂ ∧
    J_out + p₂ + 2 ≤ J₂ := by
  intro L J_out Q_quad Q_ord S_ord J₂ observer
  have h1 : observer + 2 ≤ J_out := le_max_left _ _
  have h2 : L.J_root ≤ J_out := le_max_right _ _
  have h3 : Q_quad = J_out + p₂ + n + 2 := rfl
  have h4 : J₂ = Q_ord + Q_quad + S_ord + 2 * p₂ + n + 16 := rfl
  have h5 : twoBandStageAJ2Tunit n stage p₂ = observer + 2 * p₂ + n + 8 := rfl
  omega

end StageAChoices

#print axioms twoBandStageACountLoss_ge_two_n
#print axioms twoBandStageACountLoss_ge_spectralCalibration
#print axioms twoBandStageACountLoss_ge_n_add_depth
#print axioms twoBandStageAPar_eq_twoTierSampling
#print axioms twoBandStageAPar_eq_calibrated_K1p
#print axioms twoBandStageAPar_spectral_gap
#print axioms twoBandStageA_hbook16
#print axioms twoBandStageASubBallDegree_spec
#print axioms twoBandStageADegree_spec
#print axioms twoBandStageALadder_reqs
#print axioms twoBandStageAJ2Tunit_ge_shape
#print axioms twoBandStageAJ2Root_bounds

end CriticalEmbedding.Feedback.Neon2MainStageA
