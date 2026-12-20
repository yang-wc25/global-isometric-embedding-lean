import CriticalEmbedding.Feedback.Neon2StageAParameters
import CriticalEmbedding.Feedback.Neon2WeightedHermiteClosure
import CriticalEmbedding.Convergence.Smoothing.FixedMomentParameterOrder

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
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows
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
    exact hcal.trans (spectralCalibration_le_finite n _ _ ())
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

/-- Stage-A Band-1 `T_unit` demand jet order `J₂_Tunit` satisfying `Neon2TwoBandStage2Bridge.hShape`. -/
def twoBandStageAJ2Tunit (n stage : ℕ) : ℕ :=
  let m₀ := stageNextGrade stage
  let depth := nativeGridFeedbackDepth n stage
  quarticFeedbackBase m₀ depth (0 : Fin 2).castSucc + depth + 5

/-- Complete Stage-A descending 3-moment & order ladder wired directly to W3's `twoBandStageAGrid`
and W1's `twoBandStageAJ2Tunit`. -/
def twoBandStageALadder (n stage : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (par : PhysicalFeedbackParameters n stage)
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang) :
    TwoBandStageALadder n stage :=
  mkTwoBandStageALadder n stage
    (twoBandStageAReqMoment.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang)
    (twoBandStageAReqOrder.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang)
    (twoBandStageAReqRowOrd.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang)
    (twoBandStageAJ2Tunit n stage)

theorem twoBandStageALadder_reqs (n stage : ℕ) (M : Type uM) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (par : PhysicalFeedbackParameters n stage)
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang) :
    let L := twoBandStageALadder.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang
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

theorem twoBandStageAJ2Tunit_ge_shape (n stage p₂ : ℕ) (hp₂ : p₂ ≤ nativeGridFeedbackDepth n stage) :
    quarticFeedbackBase (stageNextGrade stage)
      (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + p₂ + 5 ≤
    twoBandStageAJ2Tunit n stage := by
  unfold twoBandStageAJ2Tunit; dsimp only; omega

end StageAChoices

#print axioms twoBandStageACountLoss_ge_two_n
#print axioms twoBandStageACountLoss_ge_spectralCalibration
#print axioms twoBandStageACountLoss_ge_n_add_depth
#print axioms twoBandStageAPar_eq_twoTierSampling
#print axioms twoBandStageAPar_eq_calibrated_K1p
#print axioms twoBandStageAPar_spectral_gap
#print axioms twoBandStageALadder_reqs
#print axioms twoBandStageAJ2Tunit_ge_shape

end CriticalEmbedding.Feedback.Neon2MainStageA
