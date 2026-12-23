import CriticalEmbedding.Convergence.PhysicalComparisonFirstArray
import CriticalEmbedding.Convergence.BufferedPairMoments
import CriticalEmbedding.Convergence.PhysicalAnalyticClass
import CriticalEmbedding.Installation.Bridges
import CriticalEmbedding.Installation.FirstJetClass
import CriticalEmbedding.Feedback.Neon2MainStageA
import CriticalEmbedding.Feedback.Neon2MainForwardWave
import CriticalEmbedding.Feedback.ExecutedDemandDecay
import CriticalEmbedding.Convergence.Smoothing.CompactNativeTransitions
import CriticalEmbedding.NewBatch09.Normal.PhysicalOverlapBudget
import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling

/-!
# Stage-A Two-Band Order Ladder, Uniform Overlap Price & First-Array Geometry (`Neon2MainStageOrders`)

Module 4A on the unconditional `Neon2UnconditionalMain` critical path. Provides four lightweight,
purely reusable building blocks consumed identically at `stage = 0` (Stage B) and `stage = k + 1`
(Stage C):

1. **`StageATwoBandOrders` & `mkStageATwoBandOrders`**:
   Computes the complete, 100% acyclic Stage-A order ladder for BOTH Band 1 and Band 0 BEFORE
   `shapeOrder`:
   - `P_quad := twoBandStageASubBallDegree n stage dv D_max c_exp`
   - `N_quad`, `K_neu`, `J_obs_1`, `Q_quad_1`, `J_neu_1`, `J₂_Tunit := J_neu_1 + K_neu`
   - `L := mkTwoBandStageALadder ... J₂_Tunit` (so `J₂_Tunit ≤ L.N_Z` automatically!)
   - `S_ord_1`, `N_cut_1`, `Q_ord_1` (covers `L.N_P + 1` and Band-1 `err_diff`)
   - `J_obs_0`, `Q_quad_0`, `J_neu_0`, `S_ord_0`, `N_cut_0`, `Q_ord_0` (covers `L.N_U`, `L.L₂_stage0`, `L.L₂_stage1`, and Band-0 `err_diff`)
   - `J_car`, `N_geo_0`, `N_geo_1`, and root-entrance `J₂_root`!
2. **`rpow_absorb_cap_le`**:
   Elementary pre-state positive amplitude cap `cap < 1` discharging `C * h ^ α ≤ δ` for any `α > 0, δ > 0`.
3. **`exists_uniform_window_tensorSection_overlap_weightedJetBound`**:
   Pure Stage-A multi-chart `TensorSection` overlap price `C_ov ≥ 1` **uniform over ALL
   `(center : L → E n)` and `(scale : Pos)` with `(scale : ℝ) ≤ 1`** (using
   `compact_material_native_transition_price` + `tensorAtlasGainCost`).
4. **`stage_firstArray_G_bounds` & `stage_standard_demand_jet`**:
   Extracts `cG = α ^ 2`, `G₀ = max L 1`, `H₀ = max L 1` (`hGram`, `hPosG`, `hImm`, `rawHessian`
   `ForcingJet`) from `FirstArrayOrderAt`, AND Band-0 arbitrary-order `site.demand.val`
   `WeightedJetBound` from `PhysicalIterationStandard` + `exists_pair_demand_price` (uniform over
   `eScale`, `Fout`, and `stage ≥ 0`!).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2HighOrderRoomJets

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.FirstJetClass
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-- High-order first-array table without requiring `chartComparisonDemand` at order `N`. -/
def FirstArrayOrderAt {n : ℕ} {M «ι» : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → E n) (s : {r : ℝ // 0 < r})
    (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F : M → E (criticalDim n)) (μ L α ρ : ℝ) (r N : ℕ)
    (p : PhysicalIterationState (n := n) (M := M)) : Prop :=
  let w := p.width * p.amplitude ^ (B r).ε
  let σ := (s : ℝ) * μ
  let D := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  PhysicalAnalyticState A c s B g F μ L α ρ r p ∧
  ∀ i z, z ∈ A.observationSet c s i →
    ∀ j : ℕ, 2 ≤ j → j ≤ N →
      w ^ (j - 1) * ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s (B r).grade w μ F p.position D i) z‖ ≤ 1

/-- Drop-in replacement for `normalized_native_shape_budget_at_source_order` requiring ONLY
`FirstArrayOrderAt` (zero `chartComparisonDemand` hypothesis!). -/
theorem FirstArrayOrderAt.shape_budget {n : ℕ} {M «ι» : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    {atlas : BufferedScalarAtlas «ι» n M} {c : «ι» → E n} {s : {r : ℝ // 0 < r}}
    (small : (s : ℝ) ≤ 1) {blocks : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {F : M → E (criticalDim n)} {μ L α low : ℝ} {stage order : ℕ}
    {state : PhysicalIterationState (n := n) (M := M)}
    (paid : FirstArrayOrderAt atlas c s blocks g F μ L α low stage order state)
    (m : ℕ) (grade : m + 1 ≤ order) (v : {r : ℝ // 0 < r})
    (unit : (v : ℝ) ≤ 1) (fit : m ≤ 1 ∨ (v : ℝ) ≤ state.width * state.amplitude ^ (blocks stage).ε)
    (i : «ι») (B : Set (E n)) (observed : B ⊆ atlas.observationSet c s i) :
    let w := state.width * state.amplitude ^ (blocks stage).ε
    let σ := (s : ℝ) * μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let pair := smoothedCorrectionPair (blocks stage).grade w native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : E n → M)) (c i) s
    let T := fderiv ℝ fn
    let P := max L 1
    (∀ x ∈ B, T x ∈ firstJets L α) ∧ WeightedJetBound m v B T P ∧
    (∀ k ≤ m, ∀ x ∈ B, (v : ℝ) ^ k * (|μ⁻¹| * ‖iteratedFDeriv ℝ (k + 2) fn x‖) ≤ |μ⁻¹| * P) := by
  intro w σ current demand native pair Fbar fn T P
  have hw : 0 < w := mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)
  have tables := paid.1.native_tables small
  have pairEq : pair = smoothedCorrectionPair (blocks stage).grade ((s : ℝ) * w)
      atlas.part atlas.chart atlas.cutoff state.position demand :=
    smoothedCorrectionPair_eq_physical atlas c s (blocks stage).grade hw state.position demand
  have hP : 0 ≤ P := zero_le_one.trans (le_max_right _ _)
  have source {t : ℕ} (ord : t ≤ m + 1) (ht : t ≤ order) (x : E n) (hx : x ∈ B) :
      (v : ℝ) ^ (t - 1) * ‖iteratedFDeriv ℝ t T x‖ ≤ P := by
    by_cases smallOrder : t ≤ 2
    · have bound : ‖iteratedFDeriv ℝ t T x‖ ≤ L := (tables.2.2 i x (observed hx)).2.1 t smallOrder
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le unit)).trans
        (bound.trans (le_max_left _ _))
    · have within : (v : ℝ) ≤ w := fit.resolve_left (by omega)
      have bound0 := paid.2 i x (observed hx) t (by omega) ht
      have hArr : physicalComparisonFirstArray atlas c s (blocks stage).grade w μ F state.position demand i = T := by
        dsimp only [physicalComparisonFirstArray, T, fn, Fbar]
        rw [pairEq]
      rw [hArr] at bound0
      exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le within (t - 1))
        (norm_nonneg _)).trans bound0).trans (le_max_right _ _)
  refine ⟨fun x hx => (tables.2.2 i x (observed hx)).1, ⟨hP, ?_⟩, ?_⟩
  · intro k hk x hx
    have exponent : (v : ℝ) ^ k ≤ (v : ℝ) ^ (k - 1) :=
      pow_le_pow_of_le_one v.property.le unit (Nat.sub_le _ _)
    exact (mul_le_mul_of_nonneg_right exponent (norm_nonneg _)).trans
      (source (by omega) (by omega : k ≤ order) x hx)
  · intro k hk x hx
    have fromTable := source (by omega) (by omega : k + 1 ≤ order) x hx
    have h : (v : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 2) fn x‖ ≤ P := by
      simpa only [T, norm_iteratedFDeriv_fderiv, Nat.add_sub_cancel] using fromTable
    calc
      _ = |μ⁻¹| * ((v : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 2) fn x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

end CriticalEmbedding.Feedback.Neon2HighOrderRoomJets

namespace CriticalEmbedding.Feedback.Neon2MainStageOrders

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch09
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters
open CriticalEmbedding.Feedback.Neon2HighOrderRoomJets
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainForwardWave

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Elementary `rpow` Absorption Helper -/

section RpowHelpers

/-- Elementary pre-state `rpow` absorption cap: for any `C : ℝ`, `α > 0`, `δ > 0`,
produces `cap : Pos` with `(cap : ℝ) < 1` such that `∀ 0 < h ≤ cap, C * h ^ α ≤ δ`. -/
theorem rpow_absorb_cap_le (C α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ cap : Pos, (cap : ℝ) < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) → C * h ^ α ≤ δ := by
  let B : ℝ := max 2 (max 0 C / δ + 1)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hBpos : 0 < B := by linarith only [hB2]
  have hBgt1 : 1 < B := by linarith only [hB2]
  let cVal : ℝ := B⁻¹ ^ (α⁻¹)
  have hcPos : 0 < cVal := Real.rpow_pos_of_pos (inv_pos.mpr hBpos) _
  have hcLt1 : cVal < 1 :=
    Real.rpow_lt_one (inv_nonneg.mpr hBpos.le) ((inv_lt_one₀ hBpos).mpr hBgt1) (inv_pos.mpr hα)
  refine ⟨⟨cVal, hcPos⟩, hcLt1, fun h hh hle => ?_⟩
  have hPow : h ^ α ≤ B⁻¹ := by
    calc
      h ^ α ≤ cVal ^ α := Real.rpow_le_rpow hh.le hle hα.le
      _ = (B⁻¹) ^ (α⁻¹ * α) := by dsimp only [cVal]; rw [← Real.rpow_mul (inv_nonneg.mpr hBpos.le)]
      _ = B⁻¹ := by rw [inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have hCB : max 0 C ≤ B * δ := by
    have h1 : max 0 C / δ + 1 ≤ B := le_max_right _ _
    have h2 : max 0 C + δ ≤ B * δ := by
      have hm := mul_le_mul_of_nonneg_right h1 hδ.le
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hδ.ne'] at hm
    linarith only [h2, hδ]
  calc
    C * h ^ α ≤ max 0 C * h ^ α :=
      mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.rpow_nonneg hh.le _)
    _ ≤ max 0 C * B⁻¹ := mul_le_mul_of_nonneg_left hPow (le_max_left 0 C)
    _ ≤ (B * δ) * B⁻¹ := mul_le_mul_of_nonneg_right hCB (inv_nonneg.mpr hBpos.le)
    _ = δ := by rw [mul_right_comm, mul_inv_cancel₀ hBpos.ne', one_mul]

end RpowHelpers

/-! ## Section 2: Complete Acyclic Stage-A Two-Band Order Ladder -/

section StageAOrderLadder

universe uM uHost

/-- Complete Stage-A non-circular integer order ladder for BOTH Band 0 and Band 1 at a fixed stage
`(n, stage)`, computed strictly before `shapeOrder`. -/
structure StageATwoBandOrders (n stage : ℕ) where
  D_max : ℕ
  P_quad : ℕ
  N_quad : ℕ
  K_neu : ℕ
  m_prim : ℕ
  J_obs_1 : ℕ
  Q_quad_1 : ℕ
  J_neu_1 : ℕ
  J₂_Tunit : ℕ
  S_ord_1 : ℕ
  N_cut_1 : ℕ
  L : TwoBandStageALadder n stage
  Q_ord_1 : ℕ
  J_obs_0 : ℕ
  Q_quad_0 : ℕ
  J_neu_0 : ℕ
  S_ord_0 : ℕ
  N_cut_0 : ℕ
  Q_ord_0 : ℕ
  Q_data_0 : ℕ
  N_geo_0 : ℕ
  Q_data_1 : ℕ
  N_geo_1 : ℕ
  J_car : ℕ
  J₂_root : ℕ
  hK_pos : 1 ≤ K_neu
  hm_prim : m_prim = stageNextGrade stage
  hJ2Tunit_eq : J₂_Tunit = J_neu_1 + K_neu
  hL_J2 : L.J₂_Tunit = J₂_Tunit
  hJobs1_le_neu : J_obs_1 ≤ J_neu_1
  hJobs1_ord : quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 2 ≤ J_obs_1
  hQquad1_eq : Q_quad_1 = max (P_quad + 1 + J_obs_1) (J_obs_1 + N_quad + n + 1)
  hQquad1_le_neu : Q_quad_1 ≤ J_neu_1 + 1
  hQord1_lo : max (J_obs_1 + 1) (m_prim + 3) ≤ Q_ord_1
  hQord1_NP : L.N_P + 1 ≤ Q_ord_1
  hNcut1_eq : N_cut_1 = 2 * S_ord_1
  hJobs0_le_neu : J_obs_0 ≤ J_neu_0
  hJobs0_ord : quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 2 ≤ J_obs_0
  hNY_le_Jobs0 : L.N_Y ≤ J_obs_0
  hQquad0_eq : Q_quad_0 = max (P_quad + 1 + J_obs_0) (J_obs_0 + N_quad + n + 1)
  hQquad0_le_neu : Q_quad_0 ≤ J_neu_0 + 1
  hQord0_lo : max (J_obs_0 + 1) (m_prim + 3) ≤ Q_ord_0
  hQord0_NU : L.N_U + 1 ≤ Q_ord_0
  hQord0_L20 : L.L₂_stage0 + 1 ≤ Q_ord_0
  hQord0_L21 : L.L₂_stage1 + 1 ≤ Q_ord_0
  hQdata0_eq : Q_data_0 = max (J_neu_0 + K_neu + 2) Q_quad_0
  hQdata1_eq : Q_data_1 = max (J_neu_1 + K_neu + 2) Q_quad_1
  hNgeo0_hist : S_ord_0 + 2 + Q_data_0 ≤ N_geo_0
  hNgeo0_hom : Q_ord_0 + Q_data_0 ≤ N_geo_0
  hNgeo0_seg : S_ord_0 + m_prim ≤ N_geo_0
  hNgeo0_neu : J_neu_0 + K_neu + 1 ≤ N_geo_0
  hNgeo1_hist : S_ord_1 + 2 + Q_data_1 ≤ N_geo_1
  hNgeo1_hom : Q_ord_1 + Q_data_1 ≤ N_geo_1
  hNgeo1_seg : S_ord_1 + m_prim ≤ N_geo_1
  hNgeo1_neu : J_neu_1 + K_neu + 1 ≤ N_geo_1
  hJcar_pos : 1 ≤ J_car
  hJcar_0 : max L.order₀ L.N_in0 ≤ J_car
  hJcar_1 : max L.order₁ L.N_in1 ≤ J_car
  hJcar_R : max L.order₁ L.N_inR ≤ J_car
  hJcar_2 : L.order₂ ≤ J_car
  hJ2root_pos : 1 ≤ J₂_root
  hLroot_le_J2 : L.J_root ≤ J₂_root
  hJcar_le_J2 : J_car ≤ J₂_root
  hNgeo0_le_J2 : N_geo_0 ≤ J₂_root
  hNgeo1_le_J2 : N_geo_1 ≤ J₂_root

/-- Construct the complete Stage-A two-band order ladder BEFORE `shapeOrder` with ZERO circularity. -/
def mkStageATwoBandOrders (n stage dv : ℕ) (c_exp : Pos)
    (M : Type uM) [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (sheetsCap arityCap : ℕ) : StageATwoBandOrders n stage :=
  let par := twoBandStageAPar n stage dv c_exp
  let e := blockExponent stage
  let β := par.β
  let m₀ := stageNextGrade stage
  let depthₛ := nativeGridFeedbackDepth n stage
  let grade₀ := quarticFeedbackBase m₀ depthₛ 0
  let D_max := sheetsCap * Module.finrank ℝ (SignedPencils.P04.NativeMarkSource 96 (arityCap + 1))
  let P_quad := twoBandStageASubBallDegree n stage dv D_max c_exp
  let N_quad := Nat.ceil ((2 : ℝ) / β) + 1
  let K_neu := Nat.ceil ((4 : ℝ) / β) + 1
  let J_obs_1 := grade₀ + 2
  let Q_quad_1 := max (P_quad + 1 + J_obs_1) (J_obs_1 + N_quad + n + 1)
  let J_neu_1 := max J_obs_1 Q_quad_1
  let J₂_Tunit := J_neu_1 + K_neu
  let S_ord_1 := Nat.ceil ((5 : ℝ) / β) + 1
  let N_cut_1 := 2 * S_ord_1
  let L := mkTwoBandStageALadder n stage
    (twoBandStageAReqMoment.{uM, uHost} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang)
    (twoBandStageAReqOrder.{uM, uHost} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang)
    (twoBandStageAReqRowOrd.{uM, uHost} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang)
    J₂_Tunit
  let Q_ord_1 := max (max (J_obs_1 + 1) (m₀ + 3))
    (max (S_ord_1 + n + Nat.ceil ((4 : ℝ) / β) + 2) (L.N_P + 1))
  let J_obs_0 := max (grade₀ + 2) L.N_Y
  let Q_quad_0 := max (P_quad + 1 + J_obs_0) (J_obs_0 + N_quad + n + 1)
  let J_neu_0 := max J_obs_0 Q_quad_0
  let S_ord_0 := Nat.ceil ((3000 : ℝ) / e) + 1
  let N_cut_0 := Nat.ceil (((S_ord_0 : ℝ) * (e / 640)) / (β / 2)) + 1
  let Q_ord_0 := max (max (J_obs_0 + 1) (m₀ + 3))
    (max (Nat.ceil ((4 + ((S_ord_0 + n : ℕ) : ℝ) * (β / 2)) / (e / 640)) + 2)
      (max L.N_U (max L.L₂_stage0 L.L₂_stage1) + 1))
  let Q_data_0 := max (J_neu_0 + K_neu + 2) Q_quad_0
  let N_geo_0 := max (max (S_ord_0 + 2 + Q_data_0) (Q_ord_0 + Q_data_0))
    (max (S_ord_0 + m₀) (J_neu_0 + K_neu + 1))
  let Q_data_1 := max (J_neu_1 + K_neu + 2) Q_quad_1
  let N_geo_1 := max (max (S_ord_1 + 2 + Q_data_1) (Q_ord_1 + Q_data_1))
    (max (S_ord_1 + m₀) (J_neu_1 + K_neu + 1))
  let J_car := max 1 (max (max L.order₀ L.N_in0) (max (max L.order₁ L.N_in1) (max L.N_inR L.order₂)))
  let J₂_root := max (max L.J_root J_car) (max N_geo_0 N_geo_1) + 2
  { D_max := D_max
    P_quad := P_quad
    N_quad := N_quad
    K_neu := K_neu
    m_prim := m₀
    J_obs_1 := J_obs_1
    Q_quad_1 := Q_quad_1
    J_neu_1 := J_neu_1
    J₂_Tunit := J₂_Tunit
    S_ord_1 := S_ord_1
    N_cut_1 := N_cut_1
    L := L
    Q_ord_1 := Q_ord_1
    J_obs_0 := J_obs_0
    Q_quad_0 := Q_quad_0
    J_neu_0 := J_neu_0
    S_ord_0 := S_ord_0
    N_cut_0 := N_cut_0
    Q_ord_0 := Q_ord_0
    Q_data_0 := Q_data_0
    N_geo_0 := N_geo_0
    Q_data_1 := Q_data_1
    N_geo_1 := N_geo_1
    J_car := J_car
    J₂_root := J₂_root
    hK_pos := by dsimp only [K_neu]; omega
    hm_prim := rfl
    hJ2Tunit_eq := rfl
    hL_J2 := rfl
    hJobs1_le_neu := le_max_left _ _
    hJobs1_ord := le_rfl
    hQquad1_eq := rfl
    hQquad1_le_neu := (le_max_right _ _).trans (Nat.le_succ _)
    hQord1_lo := le_max_left _ _
    hQord1_NP := (le_max_right _ _).trans (le_max_right _ _)
    hNcut1_eq := rfl
    hJobs0_le_neu := le_max_left _ _
    hJobs0_ord := le_max_left _ _
    hNY_le_Jobs0 := le_max_right _ _
    hQquad0_eq := rfl
    hQquad0_le_neu := (le_max_right _ _).trans (Nat.le_succ _)
    hQord0_lo := le_max_left _ _
    hQord0_NU := by dsimp only [Q_ord_0]; omega
    hQord0_L20 := by dsimp only [Q_ord_0]; omega
    hQord0_L21 := by dsimp only [Q_ord_0]; omega
    hQdata0_eq := rfl
    hQdata1_eq := rfl
    hNgeo0_hist := (le_max_left _ _).trans (le_max_left _ _)
    hNgeo0_hom := (le_max_right _ _).trans (le_max_left _ _)
    hNgeo0_seg := (le_max_left _ _).trans (le_max_right _ _)
    hNgeo0_neu := (le_max_right _ _).trans (le_max_right _ _)
    hNgeo1_hist := (le_max_left _ _).trans (le_max_left _ _)
    hNgeo1_hom := (le_max_right _ _).trans (le_max_left _ _)
    hNgeo1_seg := (le_max_left _ _).trans (le_max_right _ _)
    hNgeo1_neu := (le_max_right _ _).trans (le_max_right _ _)
    hJcar_pos := le_max_left _ _
    hJcar_0 := by dsimp only [J_car]; omega
    hJcar_1 := by dsimp only [J_car]; omega
    hJcar_R := by dsimp only [J_car]; omega
    hJcar_2 := by dsimp only [J_car]; omega
    hJ2root_pos := by dsimp only [J₂_root]; omega
    hLroot_le_J2 := by dsimp only [J₂_root]; omega
    hJcar_le_J2 := by dsimp only [J₂_root]; omega
    hNgeo0_le_J2 := by dsimp only [J₂_root]; omega
    hNgeo1_le_J2 := by dsimp only [J₂_root]; omega }

/-- Quantitative real inequalities guaranteed by `mkStageATwoBandOrders` for Band-0 & Band-1
exponents (used by `Neon2MainBandSetup` to build pure pre-state `rpow` absorption caps). -/
theorem mkStageATwoBandOrders_exponents (n stage dv : ℕ) (c_exp : Pos)
    (M : Type uM) [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (sheetsCap arityCap : ℕ) :
    let ord := mkStageATwoBandOrders.{uM, uHost} n stage dv c_exp M floor cap_ang hfloor hcap_ang sheetsCap arityCap
    let par := twoBandStageAPar n stage dv c_exp
    let e := blockExponent stage
    let β := par.β
    -- Quadrature & Neumann exponents
    (2 : ℝ) < (ord.N_quad : ℝ) * β ∧
    (2 : ℝ) < (ord.K_neu : ℝ) * (β / 2) ∧
    -- Band 0 exponents
    (2 : ℝ) < (ord.S_ord_0 : ℝ) * (e / 640 - β / 2) ∧
    (ord.S_ord_0 : ℝ) * (e / 640) < (ord.N_cut_0 : ℝ) * (β / 2) ∧
    (3 : ℝ) < ((ord.Q_ord_0 + 1 : ℕ) : ℝ) * (e / 640) - ((ord.S_ord_0 + n : ℕ) : ℝ) * (β / 2) ∧
    -- Band 1 exponents
    (2 : ℝ) < (ord.S_ord_1 : ℝ) * (β / 2) ∧
    (3 : ℝ) < ((ord.Q_ord_1 + 1 : ℕ) : ℝ) * β - ((ord.S_ord_1 + n : ℕ) : ℝ) * (β / 2) ∧
    -- Ladder W3 reqs
    twoBandStageAReqMoment.{uM, uHost} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang 2 ord.L.grade₂ 0 ≤ ord.L.P_Z ∧
    twoBandStageAReqMoment.{uM, uHost} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang 1 ord.L.grade_hi₁ ord.L.P_Z ≤ ord.L.P_Y ∧
    twoBandStageAReqMoment.{uM, uHost} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang 0 ord.L.grade_hi₀ ord.L.P_Y ≤ ord.L.P_U ∧
    ord.L.L₂_stage2 = twoBandStageAReqOrder.{uM, uHost} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang 2 ord.L.grade₂ 0 ∧
    ord.L.L₂_stage1 = twoBandStageAReqOrder.{uM, uHost} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang 1 ord.L.grade_hi₁ ord.L.P_Z ∧
    ord.L.L₂_stage0 = twoBandStageAReqOrder.{uM, uHost} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang 0 ord.L.grade_hi₀ ord.L.P_Y ∧
    ord.L.H_row2 = twoBandStageAReqRowOrd.{uM, uHost} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang 2 ord.L.grade₂ 0 ∧
    ord.L.H_row1 = twoBandStageAReqRowOrd.{uM, uHost} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang 1 ord.L.grade_hi₁ ord.L.P_Z ∧
    ord.L.H_row0 = twoBandStageAReqRowOrd.{uM, uHost} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang 0 ord.L.grade_hi₀ ord.L.P_Y := by
  intro ord par e β
  have he : 0 < e := blockExponent_pos stage
  have hβ : 0 < β := par.beta_pos
  have hfw : 2 * β ≤ e / 4096 := par.fine_width
  have hE640 : 0 < e / 640 := by linarith only [he]
  have hDiff0 : e / 1000 ≤ e / 640 - β / 2 := by linarith only [he, hfw]
  have hNquad : (2 : ℝ) < (ord.N_quad : ℝ) * β := by
    have hc : (2 : ℝ) / β ≤ (Nat.ceil ((2 : ℝ) / β) : ℝ) := Nat.le_ceil _
    have h1 : (2 : ℝ) ≤ (Nat.ceil ((2 : ℝ) / β) : ℝ) * β := (div_le_iff₀ hβ).mp hc
    have h2 : (ord.N_quad : ℝ) = (Nat.ceil ((2 : ℝ) / β) : ℝ) + 1 := by
      dsimp only [ord, mkStageATwoBandOrders]; push_cast; rfl
    rw [h2]; nlinarith only [h1, hβ]
  have hKneu : (2 : ℝ) < (ord.K_neu : ℝ) * (β / 2) := by
    have hc : (4 : ℝ) / β ≤ (Nat.ceil ((4 : ℝ) / β) : ℝ) := Nat.le_ceil _
    have h1 : (4 : ℝ) ≤ (Nat.ceil ((4 : ℝ) / β) : ℝ) * β := (div_le_iff₀ hβ).mp hc
    have h2 : (ord.K_neu : ℝ) = (Nat.ceil ((4 : ℝ) / β) : ℝ) + 1 := by
      dsimp only [ord, mkStageATwoBandOrders]; push_cast; rfl
    rw [h2]; nlinarith only [h1, hβ]
  have hS0 : (2 : ℝ) < (ord.S_ord_0 : ℝ) * (e / 640 - β / 2) := by
    have hc : (3000 : ℝ) / e ≤ (Nat.ceil ((3000 : ℝ) / e) : ℝ) := Nat.le_ceil _
    have h1 : (3000 : ℝ) ≤ (Nat.ceil ((3000 : ℝ) / e) : ℝ) * e := (div_le_iff₀ he).mp hc
    have h2 : (ord.S_ord_0 : ℝ) = (Nat.ceil ((3000 : ℝ) / e) : ℝ) + 1 := by
      dsimp only [ord, mkStageATwoBandOrders]; push_cast; rfl
    have h3 : (3 : ℝ) < (ord.S_ord_0 : ℝ) * (e / 1000) := by rw [h2]; nlinarith only [h1, he]
    have hS0nn : (0 : ℝ) ≤ (ord.S_ord_0 : ℝ) := Nat.cast_nonneg _
    nlinarith only [h3, hDiff0, hS0nn]
  have hNcut0 : (ord.S_ord_0 : ℝ) * (e / 640) < (ord.N_cut_0 : ℝ) * (β / 2) := by
    have hc : ((ord.S_ord_0 : ℝ) * (e / 640)) / (β / 2) ≤
        (Nat.ceil (((ord.S_ord_0 : ℝ) * (e / 640)) / (β / 2)) : ℝ) := Nat.le_ceil _
    have h1 : (ord.S_ord_0 : ℝ) * (e / 640) ≤
        (Nat.ceil (((ord.S_ord_0 : ℝ) * (e / 640)) / (β / 2)) : ℝ) * (β / 2) :=
      (div_le_iff₀ (half_pos hβ)).mp hc
    have h2 : (ord.N_cut_0 : ℝ) = (Nat.ceil (((ord.S_ord_0 : ℝ) * (e / 640)) / (β / 2)) : ℝ) + 1 := by
      dsimp only [ord, mkStageATwoBandOrders]; push_cast; rfl
    rw [h2]; nlinarith only [h1, hβ]
  have hQ0 : (3 : ℝ) < ((ord.Q_ord_0 + 1 : ℕ) : ℝ) * (e / 640) - ((ord.S_ord_0 + n : ℕ) : ℝ) * (β / 2) := by
    let num0 : ℝ := 4 + ((ord.S_ord_0 + n : ℕ) : ℝ) * (β / 2)
    have hGe : Nat.ceil (num0 / (e / 640)) + 2 ≤ ord.Q_ord_0 := by
      dsimp only [ord, mkStageATwoBandOrders, num0]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have hc : num0 / (e / 640) ≤ (Nat.ceil (num0 / (e / 640)) : ℝ) := Nat.le_ceil _
    have h1 : num0 ≤ (Nat.ceil (num0 / (e / 640)) : ℝ) * (e / 640) := (div_le_iff₀ hE640).mp hc
    have hGeR : (Nat.ceil (num0 / (e / 640)) : ℝ) + 2 ≤ (ord.Q_ord_0 : ℝ) := by exact_mod_cast hGe
    push_cast
    dsimp only [num0] at h1
    nlinarith only [h1, hGeR, hE640]
  have hS1 : (2 : ℝ) < (ord.S_ord_1 : ℝ) * (β / 2) := by
    have hc : (5 : ℝ) / β ≤ (Nat.ceil ((5 : ℝ) / β) : ℝ) := Nat.le_ceil _
    have h1 : (5 : ℝ) ≤ (Nat.ceil ((5 : ℝ) / β) : ℝ) * β := (div_le_iff₀ hβ).mp hc
    have h2 : (ord.S_ord_1 : ℝ) = (Nat.ceil ((5 : ℝ) / β) : ℝ) + 1 := by
      dsimp only [ord, mkStageATwoBandOrders]; push_cast; rfl
    rw [h2]; nlinarith only [h1, hβ]
  have hQ1 : (3 : ℝ) < ((ord.Q_ord_1 + 1 : ℕ) : ℝ) * β - ((ord.S_ord_1 + n : ℕ) : ℝ) * (β / 2) := by
    have hGe : ord.S_ord_1 + n + Nat.ceil ((4 : ℝ) / β) + 2 ≤ ord.Q_ord_1 := by
      dsimp only [ord, mkStageATwoBandOrders]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have hc : (4 : ℝ) / β ≤ (Nat.ceil ((4 : ℝ) / β) : ℝ) := Nat.le_ceil _
    have h1 : (4 : ℝ) ≤ (Nat.ceil ((4 : ℝ) / β) : ℝ) * β := (div_le_iff₀ hβ).mp hc
    have hGeR : ((ord.S_ord_1 + n : ℕ) : ℝ) + (Nat.ceil ((4 : ℝ) / β) : ℝ) + 2 ≤ (ord.Q_ord_1 : ℝ) := by
      have hGe' : (ord.S_ord_1 + n) + Nat.ceil ((4 : ℝ) / β) + 2 ≤ ord.Q_ord_1 := hGe
      exact_mod_cast hGe'
    have hSNnn : (0 : ℝ) ≤ ((ord.S_ord_1 + n : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at hGeR ⊢
    nlinarith only [h1, hGeR, hβ, hSNnn]
  have hReqs := mkTwoBandStageALadder_reqs n stage
    (twoBandStageAReqMoment.{uM, uHost} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang)
    (twoBandStageAReqOrder.{uM, uHost} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang)
    (twoBandStageAReqRowOrd.{uM, uHost} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang)
    ord.J₂_Tunit
  exact ⟨hNquad, hKneu, hS0, hNcut0, hQ0, hS1, hQ1, hReqs.1, hReqs.2.1, hReqs.2.2.1,
    hReqs.2.2.2.1, hReqs.2.2.2.2.1, hReqs.2.2.2.2.2.1, hReqs.2.2.2.2.2.2.1,
    hReqs.2.2.2.2.2.2.2.1, hReqs.2.2.2.2.2.2.2.2⟩

end StageAOrderLadder

/-! ## Section 3: Uniform-in-`(center, scale ≤ 1)` Multi-Chart Tensor Overlap Price -/

section UniformTensorOverlap

variable {n : ℕ} {M L : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]

local notation "X" => E n
local notation "IM" => 𝓘(ℝ, X)
local notation "Tensor" => TensorSection (I := IM) (M := M)

private theorem one_chart_transport_cost' (A : X → ChartForm X) (τ : X → X) (j : ℕ) (z : X)
    (P B : ℝ) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hA : ∀ l ≤ j, ‖iteratedFDeriv ℝ l A z‖ ≤ (l.factorial : ℝ) * P * B ^ l)
    (hτ : ∀ s, 1 ≤ s → s ≤ j + 1 → ‖iteratedFDeriv ℝ s τ z‖ ≤ B ^ s) :
    tensorTransportJetCost A τ j z ≤ tensorAtlasGainCost j 1 1 B 1 * P := by
  let term (s : ℕ) := (j.choose s : ℝ) * ‖iteratedFDeriv ℝ s (fun _ : X => (1 : ℝ)) z‖ *
    tensorTransportJetCost A τ (j - s) z
  have hterm (s : ℕ) : 0 ≤ term s := by dsimp only [term, tensorTransportJetCost]; positivity
  have hzero : term 0 = tensorTransportJetCost A τ j z := by simp [term, norm_iteratedFDeriv_zero]
  have hconst (s : ℕ) : ‖iteratedFDeriv ℝ s (fun _ : X => (1 : ℝ)) z‖ ≤ 1 := by
    by_cases hs : s = 0
    · subst s; simp [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hs (1 : ℝ), Pi.zero_apply, norm_zero]; exact zero_le_one
  have hall := tensorAtlasSum_le ({()} : Finset Unit) j 1 (by simp) P 1 B 1
    hP zero_le_one hB zero_le_one (fun _ _ => (1 : ℝ)) (fun _ => A) (fun _ => τ) z
    (fun _ _ s _ => hconst s) (fun _ _ l hl => by
      calc
        _ ≤ (l.factorial : ℝ) * P * B ^ l := hA l hl
        _ = P * ((l.factorial : ℝ) * 1 * B ^ l) := by ring)
    (fun _ _ s hs hsj => hτ s hs hsj)
  calc
    tensorTransportJetCost A τ j z = term 0 := hzero.symm
    _ ≤ ∑ s ∈ Finset.range (j + 1), term s := Finset.single_le_sum (f := term)
      (fun s _ => hterm s) (Finset.mem_range.mpr (Nat.zero_lt_succ j))
    _ ≤ tensorAtlasGainCost j 1 1 B 1 * P := by simpa only [Finset.sum_singleton] using hall

private theorem composed_field_jet_le' (f : X → ChartForm X) (τ : X → X) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) (hτ : ContDiffOn ℝ ∞ τ U)
    (hmap : MapsTo τ U V) {z : X} (hz : z ∈ U) (l : ℕ) (P B : ℝ)
    (hP : ∀ i ≤ l, ‖iteratedFDeriv ℝ i f (τ z)‖ ≤ P)
    (hB : ∀ i, 1 ≤ i → i ≤ l → ‖iteratedFDeriv ℝ i τ z‖ ≤ B ^ i) :
    ‖iteratedFDeriv ℝ l (f ∘ τ) z‖ ≤ (l.factorial : ℝ) * P * B ^ l := by
  have bound := norm_iteratedFDerivWithin_comp_le (n := l) hf hτ (by simp)
    hV.uniqueDiffOn hU.uniqueDiffOn hmap hz (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i hV (hmap hz)]
      exact hP i hi) (fun i hi hil => by
      rw [iteratedFDerivWithin_of_isOpen i hU hz]
      exact hB i hi hil)
  rwa [iteratedFDerivWithin_of_isOpen l hU hz] at bound

/-- **Pure Stage-A Multi-Chart Window-Supported `TensorSection` Overlap Price**:
Depends ONLY on `(atlas, geometry, J)` — **100% uniform over ALL `(center : L → X)` and ALL
`(scale : Pos)` with `(scale : ℝ) ≤ 1`** (so Stage B chooses it BEFORE `eScale` is given!). -/
theorem exists_uniform_window_tensorSection_overlap_weightedJetBound
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas) (J : ℕ) :
    ∃ C_ov : ℝ, 1 ≤ C_ov ∧
      ∀ (center : L → X) (scale : Pos), (scale : ℝ) ≤ 1 →
      ∀ (s b : L) (T : Tensor),
        let es := nativeChart (atlas.chart s) (center s) scale
        let eb := nativeChart (atlas.chart b) (center b) scale
        let obsB := tsupport (nativeOuterCutoff (atlas.cutoff b) (center b) scale)
        ContDiffOn ℝ ∞ (chartTensorField es T) es.target →
        closure {x : M | T x ≠ 0} ⊆ geometry.window s →
        ∀ (δ : Pos), (δ : ℝ) ≤ 1 → ∀ (L_jet : ℝ),
          WeightedJetBound J δ es.target (chartTensorField es T) L_jet →
          WeightedJetBound J δ obsB (chartTensorField eb T) (C_ov * L_jet) := by
  classical
  let cores : L → Set M := fun i =>
    geometry.window i ∪ ((atlas.chart i).symm '' tsupport (atlas.cutoff i))
  have hComp (i : L) : IsCompact (cores i) :=
    (geometry.closed i).isCompact.union
      ((atlas.compactCutoff i).image_of_continuousOn
        ((atlas.chart i).symm.continuousOn.mono (atlas.supportCutoff i)))
  have hIn (i : L) : cores i ⊆ (atlas.chart i).source := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact geometry.inside i hx
    · exact (atlas.chart i).map_target (atlas.supportCutoff i hy)
  obtain ⟨B, hB1, hTrans⟩ := compact_material_native_transition_price
    atlas.chart atlas.smoothChart cores hComp hIn (J + 1)
  let price (j : ℕ) := tensorAtlasGainCost j 1 1 B 1
  have hprice (j : ℕ) : 0 ≤ price j :=
    tensorAtlasGainCost_nonneg j 1 zero_le_one (zero_le_one.trans hB1) zero_le_one
  let C_ov : ℝ := 1 + ∑ j ∈ Finset.range (J + 1), price j
  have hCov1 : 1 ≤ C_ov := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hprice j)
  refine ⟨C_ov, hCov1, fun center scale hsc s b T es eb obsB hf hSupp δ hδ1 L_jet hL => ?_⟩
  have hes : es ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (atlas.smoothChart s) (center s) scale
  have heb : eb ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (atlas.smoothChart b) (center b) scale
  have hObsTgt : obsB ⊆ eb.target :=
    nativeOuterCutoff_support_in_chart (atlas.supportCutoff b) (center b) scale
  refine ⟨mul_nonneg (zero_le_one.trans hCov1) hL.1, fun j hj z hz => ?_⟩
  by_cases hzWin : eb.symm z ∈ geometry.window s
  · let U := eb.target ∩ eb.symm ⁻¹' es.source
    let τ := (es : M → X) ∘ eb.symm
    have hU : IsOpen U := eb.isOpen_inter_preimage_symm es.open_source
    have hτ : ContDiffOn ℝ ∞ τ U := maximalTransition_contDiffOn hes heb
    have hmap : MapsTo τ U es.target := fun _ hy => es.map_source hy.2
    have hzTgt : z ∈ eb.target := hObsTgt hz
    have hzU : z ∈ U := ⟨hzTgt, geometry.inside s hzWin⟩
    have hzCoreB : eb.symm z ∈ cores b := by
      refine Or.inr ⟨center b + (scale : ℝ) • z, ?_, rfl⟩
      rw [nativeOuterCutoff_tsupport] at hz
      exact hz
    have hzCores : eb.symm z ∈ cores s ∩ cores b := ⟨Or.inl hzWin, hzCoreB⟩
    have hpow (k : ℕ) (hk1 : 1 ≤ k) (hkJ : k ≤ J + 1) : ‖iteratedFDeriv ℝ k τ z‖ ≤ B ^ k :=
      hTrans s b (center s) (center b) scale hsc k hk1 hkJ z hzTgt hzCores
    let f := chartTensorField es T
    let A := f ∘ τ
    have hA : ContDiffOn ℝ ∞ A U := hf.comp hτ hmap
    have hDτ : ContDiffOn ℝ ∞ (fderiv ℝ τ) U := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hτ).2
    have hread : chartTensorField eb T =ᶠ[𝓝 z]
        fun y => (A y).bilinearComp (fderiv ℝ τ y) (fderiv ℝ τ y) := by
      filter_upwards [hU.mem_nhds hzU] with y hy
      change chartTensorField eb T y = (chartTensorField es T (es (eb.symm y))).bilinearComp
        (fderiv ℝ τ y) (fderiv ℝ τ y)
      rw [chartTensorField_eq_maximalCoordinates eb T, chartTensorField_eq_maximalCoordinates es T]
      exact maximalTensorCoordinates_transition hes heb (continuousTensorSection T) hy.1 hy.2
    have hpull : ‖iteratedFDeriv ℝ j (chartTensorField eb T) z‖ ≤ tensorTransportJetCost A τ j z := by
      rw [(hread.iteratedFDeriv ℝ j).eq_of_nhds]
      simpa only [tensorTransportJetCost, norm_iteratedFDeriv_fderiv] using
        bilinearPullback_jet_le hU hzU hA hDτ j
    let P := L_jet / (δ : ℝ) ^ j
    have hP : 0 ≤ P := div_nonneg hL.1 (pow_nonneg δ.property.le j)
    have hjet (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i f (τ z)‖ ≤ P := by
      apply (le_div_iff₀ (pow_pos δ.property j)).mpr
      have hpows : (δ : ℝ) ^ j ≤ (δ : ℝ) ^ i := pow_le_pow_of_le_one δ.property.le hδ1 hi
      calc
        _ ≤ ‖iteratedFDeriv ℝ i f (τ z)‖ * (δ : ℝ) ^ i :=
          mul_le_mul_of_nonneg_left hpows (norm_nonneg _)
        _ ≤ L_jet := by simpa only [mul_comm] using hL.2 i (hi.trans hj) (τ z) (hmap hzU)
    have hcomp (l : ℕ) (hl : l ≤ j) : ‖iteratedFDeriv ℝ l A z‖ ≤ (l.factorial : ℝ) * P * B ^ l :=
      composed_field_jet_le' f τ hU es.open_target hf hτ hmap hzU l P B
        (fun i hi => hjet i (hi.trans hl)) (fun r' hr1 hrl => hpow r' hr1 (by omega))
    have hbound := hpull.trans (one_chart_transport_cost' A τ j z P B hP (zero_le_one.trans hB1)
      hcomp (fun r' hr1 hrj => hpow r' hr1 (by omega)))
    have hcost : price j ≤ C_ov :=
      (Finset.single_le_sum (f := price) (fun i _ => hprice i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_left zero_le_one)
    calc
      (δ : ℝ) ^ j * ‖iteratedFDeriv ℝ j (chartTensorField eb T) z‖
          ≤ (δ : ℝ) ^ j * (price j * P) := mul_le_mul_of_nonneg_left hbound (pow_nonneg δ.property.le j)
      _ = price j * (L_jet / (δ : ℝ) ^ j * (δ : ℝ) ^ j) := by dsimp only [P]; ring
      _ = price j * L_jet := by rw [div_mul_cancel₀ L_jet (pow_ne_zero j δ.property.ne')]
      _ ≤ C_ov * L_jet := mul_le_mul_of_nonneg_right hcost hL.1
  · have hzNot : eb.symm z ∉ closure {x : M | T x ≠ 0} := fun h => hzWin (hSupp h)
    have hZeroC : chartTensorField eb T =ᶠ[𝓝 z] (fun _ : X => (0 : ChartForm X)) := by
      have hContAt : ContinuousAt (eb.symm : X → M) z :=
        eb.symm.continuousOn.continuousAt (eb.open_target.mem_nhds (hObsTgt hz))
      filter_upwards [hContAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hzNot)] with y hy
      have hTy : T (eb.symm y) = 0 := by
        by_contra hn
        exact hy (subset_closure hn)
      ext u v
      change T (eb.symm y) (inverseChartTangent eb y u) (inverseChartTangent eb y v) = 0
      rw [hTy]; rfl
    rw [(hZeroC.iteratedFDeriv ℝ j).eq_of_nhds]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, norm_zero]
      exact mul_nonneg (zero_le_one.trans hCov1) hL.1
    · rw [iteratedFDeriv_const_of_ne hj0, Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg (zero_le_one.trans hCov1) hL.1

end UniformTensorOverlap

/-! ## Section 4: First-Array `site.G` Geometry & Band-0 `site.demand` Jets -/

section FirstArrayAndDemand

variable {n : ℕ} {M L : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

/-- Extracts `hGram` (`cG = α ^ 2`), `hPosG` (`G₀ = max L_an 1`), `hImm`, and `rawHessian`
`ForcingJet` (`H₀ = max L_an 1`) directly from `FirstArrayOrderAt` at ANY stage `stage ≥ 0`
(ZERO dependence on `eScale`, `Fout`, `μ`, or `H₂`!). -/
theorem stage_firstArray_G_bounds
    {atlas : BufferedScalarAtlas L n M} {win : MixedPriceGeometry atlas}
    {c : L → X} {s : Pos} (hs : (s : ℝ) ≤ 1)
    {blocks : ℕ → TransferBlock} {g : Reference.Draft.Metric n M} {F : M → Y}
    (hFsm : ContMDiff IM IY ∞ F)
    {μ L_an α ρ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hα : 0 < α)
    {stage order : ℕ} {par : PhysicalFeedbackParameters n stage}
    {state : PhysicalIterationState (n := n) (M := M)}
    (hFirst : FirstArrayOrderAt atlas c s blocks g F μ L_an α ρ stage order state)
    (phase : L → Reg → X → ℝ) (wave : L → Reg → ℝ)
    {m : ℕ} (hm : m + 1 ≤ order)
    (v : Pos) (hv1 : (v : ℝ) ≤ 1) (hvFit : (v : ℝ) ≤ state.width * state.amplitude ^ (blocks stage).ε) :
    let site := physicalMixedSite atlas win c s hs (blocks stage) g F hFsm μ hμ hμ1 stage
      par.β par.beta_pos.le par.fine_width state phase wave
    (∀ o : L, ∀ z ∈ site.obs o, ∀ u : X,
      α ^ 2 * ‖u‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : X → M)) z u‖ ^ 2) ∧
    (∀ o : L, ∀ k ≤ m, ∀ z ∈ site.obs o,
      (v : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (site.G ∘ ((site.chart o).symm : X → M)) z‖ ≤ max L_an 1) ∧
    (∀ o : L, ∀ z ∈ site.obs o, Function.Injective (fderiv ℝ (site.G ∘ ((site.chart o).symm : X → M)) z)) ∧
    (∀ o : L, ∀ Ω : Set X, IsOpen Ω → Ω ⊆ site.obs o →
      ForcingJet m v Ω Ω (ShapeResponse.rawHessian (site.G ∘ ((site.chart o).symm : X → M))) (max L_an 1)) := by
  intro site
  have hShape (o : L) := hFirst.shape_budget hs m hm v hv1 (Or.inr hvFit) o (site.obs o) Subset.rfl
  have hFbarSm : ContMDiff IM IY ∞ site.reference := site.smooth
  have hEqRef (o : L) : site.G ∘ ((site.chart o).symm : X → M) =
      nativeReferenceMap atlas c s site.reference o := rfl
  have hFderivEq (o : L) (z : X) (hz : z ∈ site.obs o) :
      fderiv ℝ (site.G ∘ ((site.chart o).symm : X → M)) z =
        fderiv ℝ (nativePosition (site.reference ∘ ((atlas.chart o).symm : X → M)) (c o) s) z := by
    rw [hEqRef o]
    have h1 := nativeReferenceMap_eq_centered_jet atlas c s site.reference hFbarSm o z hz 1 one_ne_zero
    ext u
    have h2 := congrArg (fun L' => L' ![u]) h1
    simpa only [iteratedFDeriv_one_apply] using h2
  have hGram : ∀ o : L, ∀ z ∈ site.obs o, ∀ u : X,
      α ^ 2 * ‖u‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : X → M)) z u‖ ^ 2 := by
    intro o z hz u
    rw [hFderivEq o z hz]
    have hLow : α * ‖u‖ ≤ ‖fderiv ℝ (nativePosition (site.reference ∘ ((atlas.chart o).symm : X → M)) (c o) s) z u‖ :=
      ((hShape o).1 z hz).2 u
    have h1 := mul_self_le_mul_self (mul_nonneg hα.le (norm_nonneg u)) hLow
    have hL : α ^ 2 * ‖u‖ ^ 2 = (α * ‖u‖) * (α * ‖u‖) := by ring
    rw [hL, sq]
    exact h1
  have hPosG : ∀ o : L, ∀ k ≤ m, ∀ z ∈ site.obs o,
      (v : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (site.G ∘ ((site.chart o).symm : X → M)) z‖ ≤ max L_an 1 := by
    intro o k hk z hz
    rw [hEqRef o, nativeReferenceMap_eq_centered_jet atlas c s site.reference hFbarSm o z hz (k + 1) (Nat.succ_ne_zero k)]
    have hB := (hShape o).2.1.2 k hk z hz
    rwa [norm_iteratedFDeriv_fderiv] at hB
  have hImm : ∀ o : L, ∀ z ∈ site.obs o, Function.Injective (fderiv ℝ (site.G ∘ ((site.chart o).symm : X → M)) z) := by
    intro o z hz
    refine (LinearMap.ker_eq_bot.mp ?_)
    rw [Submodule.eq_bot_iff]
    intro u hu
    have h0 : fderiv ℝ (site.G ∘ ((site.chart o).symm : X → M)) z u = 0 := hu
    have hG := hGram o z hz u
    rw [h0, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hG
    have hSq0 : ‖u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hG (sq_pos_of_pos hα)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hSq0 (sq_nonneg _)))
  have hHess : ∀ o : L, ∀ Ω : Set X, IsOpen Ω → Ω ⊆ site.obs o →
      ForcingJet m v Ω Ω (ShapeResponse.rawHessian (site.G ∘ ((site.chart o).symm : X → M))) (max L_an 1) := by
    intro o Ω opΩ hΩsub
    exact rawHessian_forcingJet_of_firstArray hs hFirst.1
      (fun i z hz j hj2 hj => hFirst.2 i z hz j hj2 (hj.trans hm)) o Ω Ω opΩ Subset.rfl hΩsub v hvFit
  exact ⟨hGram, hPosG, hImm, hHess⟩

/-- Extracts Band-0 arbitrary-order `site.demand.val` `ForcingJet` with pure Stage-A constant `C_dem`
directly from `PhysicalIterationStandard` + `Smoothing.BufferedScalarAtlas.exists_pair_demand_price`! -/
theorem stage_standard_demand_jet
    (atlas : BufferedScalarAtlas L n M) (hcut : ∀ i w, |atlas.cutoff i w| ≤ 1)
    (win : MixedPriceGeometry atlas) (stage N : ℕ) :
    ∃ C_dem : ℝ, 0 < C_dem ∧
      ∀ (c : L → X) (s : Pos) (hs : (s : ℝ) ≤ 1) (blocks : ℕ → TransferBlock)
        (hGrade : (blocks stage).grade = Checks.outputGrade (blockExponent stage))
        (g : Reference.Draft.Metric n M) (F : M → Y) (hFsm : ContMDiff IM IY ∞ F)
        (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
        (par : PhysicalFeedbackParameters n stage)
        (state : PhysicalIterationState (n := n) (M := M))
        (hStd : PhysicalIterationStandard atlas c s hs blocks g F ((s : ℝ) * μ) stage state)
        (phase : L → Reg → X → ℝ) (wave : L → Reg → ℝ)
        (d : Pos),
        (d : ℝ) ≤ state.width * state.amplitude ^ (blocks stage).ε →
        2 * (state.width * state.amplitude ^ (blocks stage).ε) ≤ atlas.radius →
        let site := physicalMixedSite atlas win c s hs (blocks stage) g F hFsm μ hμ hμ1 stage
          par.β par.beta_pos.le par.fine_width state phase wave
        ∀ o : L, ForcingJet N d (site.chart o).target (site.obs o)
          (chartTensorField (site.chart o) site.demand.val) C_dem := by
  obtain ⟨C_dem, hCpos, hPrice⟩ := atlas.exists_pair_demand_price (Checks.outputGrade (blockExponent stage)) N
  refine ⟨C_dem, hCpos, fun c s hs blocks hGrade g F hFsm μ hμ hμ1 par state hStd phase wave d hdFit hBuf site o => ?_⟩
  let b : ℝ := state.width * state.amplitude ^ (blocks stage).ε
  have hbPos : 0 < b := mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)
  have hb1 : b ≤ 1 :=
    (mul_le_of_le_one_left (Real.rpow_nonneg state.positive.le _) state.width_le_one).trans
      (Real.rpow_le_one state.positive.le state.small.le (blocks stage).ε_pos.le)
  let σ := (s : ℝ) * μ
  let Fn := installedPosition F state.position σ
  let Din := originalTransferDemand g Fn σ state.amplitude
  have hFnSm : ContMDiff IM IY ∞ Fn := hFsm.add (contMDiff_const_rescale _ state.smooth σ)
  have hDinReg := incoming_tensor_total_contMDiff g Fn hFnSm state.positive.ne' Din
    (originalTransferDemand_spec g Fn σ state.amplitude state.positive)
  have hZeroBd (i : L) (w : X) (hw : w ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius) :
      ‖chartTensorField (atlas.nativeCharts c s i) Din.val w‖ ≤ 1 := by
    have h0 := hStd.1.tensor i w hw 0 (Nat.zero_le _)
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h0
  have hFJ := hPrice hcut c s hs b hbPos hb1 hBuf state.position state.smooth Din hDinReg 1 zero_le_one hZeroBd d hdFit o
  have hSame : site.demand =
      (smoothedCorrectionPair (Checks.outputGrade (blockExponent stage)) b
        atlas.part (atlas.nativeCharts c s) (atlas.nativeCutoffs c s) state.position Din).2 := by
    change (smoothedCorrectionPair (blocks stage).grade b
        atlas.part (atlas.nativeCharts c s) (atlas.nativeCutoffs c s) state.position Din).2 = _
    rw [hGrade]
  rw [hSame]
  simpa only [mul_one] using hFJ

end FirstArrayAndDemand

#print axioms rpow_absorb_cap_le
#print axioms mkStageATwoBandOrders_exponents
#print axioms exists_uniform_window_tensorSection_overlap_weightedJetBound
#print axioms stage_firstArray_G_bounds
#print axioms stage_standard_demand_jet

end CriticalEmbedding.Feedback.Neon2MainStageOrders
