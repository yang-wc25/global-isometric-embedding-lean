import CriticalEmbedding.Feedback.Neon2StageAParameters
import CriticalEmbedding.Feedback.Neon2TwoTierSamplingInvariance
import CriticalEmbedding.Feedback.Neon2WeightedHermiteClosure

/-!
# Stage-A Non-Circular Parameter Assembly (`Neon2MainStageA`)

Ultra-lightweight zero-`Coefficients/` assembly module connecting `Neon2StageAParameters`,
`Neon2TwoTierSamplingInvariance`, and W3's `Neon2WeightedHermiteClosure` rectangle indices so that
EVERY Stage-A parameter `(comparison, velocity, parAt, degrees, J₂)` consumed by
`Neon2TwoBandRootEntrance.prescribedMetricTarget_of_twoBand_radial_step` is constructed
deterministically BEFORE `shapeOrder` with ZERO circularity!

1. **`twoBandStageACountLoss` & `twoBandStageAPar`**:
   Fixes `L_cnt = n + nativeGridFeedbackDepth n stage` and `parAt stage = stageATwoTierSampling ... L_cnt`,
   with exact identification `twoBandStageAPar_eq_twoTierSampling` for ANY Stage-B `rawRates` and
   zero-primary-loss `cost₁`.
2. **`twoBandStageAReqMoment`, `twoBandStageAReqOrder`, `twoBandStageAReqRowOrd`**:
   Exact definitional match to W3's `(P_req, L₂, hgrade 0)` in
   `Neon2WeightedHermiteClosure.raw_driven_weighted_ownerSolve_of_room_and_folded_source` from Stage-A
   `(parAt stage, floor, cap_ang)`.
3. **`twoBandStageAJ2Tunit` & `twoBandStageALadder`**:
   Instantiates `mkTwoBandStageALadder`, giving ALL descending 3-moment (`P_U ≥ P_Y ≥ P_Z`), order,
   row-order (`hgrade 0 + 1 ≤ J_root`), and Band-1 demand-order (`J₂_Tunit ≤ J_root`) inequalities
   in one opaque bundle!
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
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters
open CriticalEmbedding.Feedback.Neon2TwoTierSamplingInvariance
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

/-- Stage-A count-rate loss `L_cnt = n + nativeGridFeedbackDepth n stage`. -/
def twoBandStageACountLoss (n stage : ℕ) : ℝ≥0 :=
  (n : ℝ≥0) + (nativeGridFeedbackDepth n stage : ℝ≥0)

/-- Stage-A deterministic `PhysicalFeedbackParameters n stage` computed via
`Neon2TwoTierSamplingInvariance.stageATwoTierSampling` before `rawRates`, `chosen`, or `K_reader`. -/
def twoBandStageAPar (q : ℕ)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis (Fin n) ℝ (E n))
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (stage : ℕ) : PhysicalFeedbackParameters n stage :=
  stageATwoTierSampling (q := q) j dual basis atlas win stage
    (Convergence.Checks.outputGrade (blockExponent (stage + 1)))
    (twoBandStageACountLoss n stage)

theorem twoBandStageAPar_eq_twoTierSampling (q : ℕ)
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis (Fin n) ℝ (E n))
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (stage : ℕ)
    (rawRates : Fin 3 → MixedInverseRates) (cost₁ : NativeGridSeedCosts)
    (extra₀ extra₁ C_P : ℝ≥0)
    (hp : cost₁.primary.loss = 0)
    (hc : cost₁.primaryCount.loss = twoBandStageACountLoss n stage)
    (hm0 : (cost₁.mean 0).loss = 0) (hm1 : (cost₁.mean 1).loss = 0) :
    twoTierSampling (q := q) j dual basis atlas win stage
      (Convergence.Checks.outputGrade (blockExponent (stage + 1)))
      rawRates cost₁ extra₀ extra₁ C_P =
    twoBandStageAPar q j dual basis atlas win stage :=
  twoTierSampling_eq_stageA (q := q) j dual basis atlas win stage
    (Convergence.Checks.outputGrade (blockExponent (stage + 1)))
    (twoBandStageACountLoss n stage) rawRates cost₁ extra₀ extra₁ C_P hp hc hm0 hm1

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
  let m₀ := Convergence.Checks.outputGrade (blockExponent (stage + 1))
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
    quarticFeedbackBase (Convergence.Checks.outputGrade (blockExponent (stage + 1)))
      (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + p₂ + 5 ≤
    twoBandStageAJ2Tunit n stage := by
  unfold twoBandStageAJ2Tunit; dsimp only; omega

end StageAChoices

#print axioms twoBandStageAPar_eq_twoTierSampling
#print axioms twoBandStageALadder_reqs
#print axioms twoBandStageAJ2Tunit_ge_shape

end CriticalEmbedding.Feedback.Neon2MainStageA
