import CriticalEmbedding.Feedback.Neon2MainStageOrders
import CriticalEmbedding.Feedback.Neon2MainBandSetup
import CriticalEmbedding.Feedback.Neon2MainSubBallElectionBridge
import CriticalEmbedding.Feedback.Neon2MainTwoBandAssembly
import CriticalEmbedding.Feedback.Neon2MainStageCSetup
import CriticalEmbedding.Feedback.Neon2Stage0GaussianBridge
import CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
import CriticalEmbedding.Feedback.Neon2TwoTierAtomicClosure
import CriticalEmbedding.Feedback.Neon2MainTransportSubBall
import CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace
import CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
import CriticalEmbedding.Feedback.Neon2MainSubBallJointElection
import CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge
import CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
import CriticalEmbedding.Installation.PhysicalMaterialPhaseCollars

/-!
# Single-Stage Unconditional Two-Band Closure Pack (`Neon2MainStageClosure`)

Module 4C on the unconditional `Neon2UnconditionalMain` critical path. Packages ONE reusable
per-stage closure engine `exists_stage_twoBand_closure_pack` invoked identically at:
- `stage = 0` inside Stage B (folded into `request 0`), and
- `stage = k + 1` inside Stage C (folded into `extraCap (k + 1)`),

with **ZERO circularity**, **ZERO `sorry`**, and **ZERO added premises**:

1. **`materialGridMeanData_stage0_change_aux`**:
   Replaces the unused Stage-0 auxiliary weights `(V₁, Z₁)` by `(V₂, Z₂)` by pure `rfl`
   (since `mixedChartLift ... 0` depends ONLY on `site.demand` and `U`).
2. **`purchasedNormalRowBounds_mono`**:
   Monotonicity of `PurchasedNormalRowBounds` in jet order `J₁ ≤ J₂` and radius `t₁ ≤ t₂`.
3. **`stage_geom_caps`**:
   Pure pre-state `rpow` ceiling `cap_geom < 1` simultaneously guaranteeing all basic scale
   orderings (`w₀ ≤ 1`, `d₀ ≤ 1`, `d₀ ≤ w₀`, `d₁ ≤ d₀`, `2 * materialGridRadius n d₀ ≤ atlas.radius`,
   `8 * h ^ (e / 2 - par.β) ≤ t / 4`, `√n * step₀ ≤ 16 * w₀`, `√n * step₁ ≤ 16 * d₀`,
   `c_sep_max * ((r / 2) * h ^ (par.β / 2)) ≤ 1`).
4. **`stage_twoBand_room_partitions`**:
   From the shared room family `R` (radius `t / 4`, `256 * d₀ < t / 4`, window `ball center t ⊆ site.obs`)
   and `trace₀`, builds `R_shrunk`, `trace₁`, and small-cover partitions `(E₀, E₁)` with all
   coarse-window, ball-8, lattice-window, and `admitsBand` certificates.
5. **`exists_stage_twoBand_closure_pack`**:
   Executes ALL pre-state setup (`exists_materialPhaseCollar`, `cbk` Stage-B/C bounds,
   `exists_uniform_sheet_subBall_constants`, `stage_standard_demand_jet`, Band-0 & Band-1
   `exists_singleBand_transport_pack`, `twoPartition_subBall_carrier_of_covers`,
   `twoPartition_enlarged_support_membership_of_span_entry`, `exists_twoPartition_subBall_jointLLL_cap`,
   `exists_subBall_spatial_lip_cap`, `exists_threeStage_weighted_solves_and_caps`, `stage_geom_caps`),
   intersects into ONE `stageCap < 1`, and for ANY reached state with `state.amplitude ≤ stageCap`
   assembles `PhysicalQuarticPacketSolve`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainStageClosure

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters
open CriticalEmbedding.Feedback.Neon2LeftRightPhases
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2TwoTierAtomicClosure
open CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure
open CriticalEmbedding.Feedback.Neon2Stage0GaussianBridge
open CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
open CriticalEmbedding.Feedback.Neon2HighOrderRoomJets
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainStageB
open CriticalEmbedding.Feedback.Neon2MainStageGlue
open CriticalEmbedding.Feedback.Neon2MainStageCSetup
open CriticalEmbedding.Feedback.Neon2MainPaletteAdapter
open CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
open CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace
open CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
open CriticalEmbedding.Feedback.Neon2MainSubBallJointElection
open CriticalEmbedding.Feedback.Neon2MainSubBallElectionBridge
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
open CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
open CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge
open CriticalEmbedding.Feedback.Neon2MainStageOrders
open CriticalEmbedding.Feedback.Neon2MainBandSetup
open CriticalEmbedding.Feedback.Neon2MainTwoBandAssembly

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Auxiliary Helpers (`MaterialGridMeanData`, `PurchasedNormalRowBounds`, `stage_geom_caps`) -/

section Helpers

/-- At Stage 0 (`i = 0`), `mixedChartLift ... 0` depends ONLY on `site.demand` and `U`,
so the dummy auxiliary weights `(V₁, Z₁)` can be replaced by `(V₂, Z₂)` by pure `rfl`. -/
def materialGridMeanData_stage0_change_aux
    {n q : ℕ} {κ «ι» M BIdx F : Type*} {S : Type}
    [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {β : Module.Basis BIdx ℝ (StrongDual ℝ (E n))} {basis : Module.Basis BIdx ℝ F}
    {site : MixedPhysicalSite κ «ι» n M} {phase : κ → M → ℝ} {wave : κ → ℝ}
    {r m : ℕ} {rawRates : Fin 3 → MixedInverseRates} {rawCost : NativeGridSeedCosts}
    {U V₁ Z₁ V₂ Z₂ : MixedPhysicalWeight κ n M}
    (md : MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U V₁ Z₁ 0) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U V₂ Z₂ 0 :=
  ⟨md.count, md.summands, md.value, md.error, md.movement, md.remaining, md.paidPosition, md.paidError, md.jets⟩

/-- Monotonicity of `PurchasedNormalRowBounds` in jet order `J₁ ≤ J₂` and radius `t₁ ≤ t₂`. -/
theorem purchasedNormalRowBounds_mono
    {n qFrame : ℕ} {M : Type*} {Vg : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N : NormalMeanChart Vg qFrame F e σ} {metric : Vg ≃L[ℝ] StrongDual ℝ Vg}
    {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂) {room : Set (E n)} {t₁ t₂ rowCost inverseCost : ℝ}
    (ht : t₁ ≤ t₂) (hB : PurchasedNormalRowBounds N metric J₂ room t₂ rowCost inverseCost) :
    PurchasedNormalRowBounds N metric J₁ room t₁ rowCost inverseCost := by
  refine ⟨fun z hz => ?_, fun v hv Z hZ => ?_⟩
  · have h1 := hB.1 z hz
    exact ⟨h1.1, h1.2.1, h1.2.2.1, fun k hk => h1.2.2.2 k (by omega)⟩
  · have h2 := hB.2 v (hv.trans (by linarith only [ht])) Z hZ
    exact ⟨weightedJetBound_le_order hJ h2.1, weightedJetBound_le_order hJ h2.2.1,
      weightedJetBound_le_order hJ h2.2.2⟩

/-- Monotonicity of `JointCoefficientPrice` in the fee upper bound `fee₁ ≤ fee₂`. -/
theorem jointCoefficientPrice_mono_fee
    {n h : ℕ} {M : Type*} {S : Type} {Hh : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N : NormalMeanChart S h F e σ} {center : E n}
    {laws : Hh → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (NativeMarkSource 96 k)}
    (P : MaterialHaarRoom laws bodies N center)
    {J : ℕ} {v : Pos} {Z : Set (E n)} {fee₁ fee₂ : ℝ} (hfee : fee₁ ≤ fee₂)
    (hP : P.JointCoefficientPrice J v Z fee₁) :
    P.JointCoefficientPrice J v Z fee₂ := by
  intro a size field same ix
  have h1 := hP a size field same ix
  exact ⟨h1.1.trans hfee, fun k hk x hx => (h1.2 k hk x hx).trans hfee⟩

/-- Dimension identity `Module.finrank ℝ (StressCoordinateModel n) = (criticalDim n - n) + n`
for all `n ≥ 1`. -/
theorem stressCoordinateModel_finrank_eq {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (StressCoordinateModel n) = (criticalDim n - n) + n := by
  have h1 : Module.finrank ℝ (StressCoordinateModel n) = (n + 1).choose 2 := finrank_euclideanSpace_fin
  have h2 : (n + 1).choose 2 = criticalDim n := by
    rw [Nat.choose_two_right, CriticalEmbedding.criticalDim, Nat.add_sub_cancel]
    have : (n + 1) * n = n * (n + 1) := mul_comm _ _
    rw [this]
  have h3 : n ≤ criticalDim n := by
    rw [CriticalEmbedding.criticalDim]
    have : 2 * n ≤ n * (n + 1) := by nlinarith
    omega
  omega

/-- Pure pre-state geometric amplitude ceiling `cap_geom < 1` simultaneously guaranteeing all
elementary scale, mesh, step-fit, Band-0 admissibility, and sub-ball separation inequalities. -/
theorem stage_geom_caps
    (n stage dv : ℕ) (c_exp : Pos) (atlasRad r c_sep_max : ℝ)
    (hRad : 0 < atlasRad) (hr : 0 < r) :
    let par := twoBandStageAPar n stage dv c_exp
    ∃ cap : Pos, (cap : ℝ) < 1 ∧
      ∀ (h : ℝ) (hh : 0 < h), h ≤ (cap : ℝ) →
        let e := blockExponent stage
        let t : ℝ := (1 + 32 : ℝ) * h ^ (e / 2 - e / 640)
        let w₀ : ℝ := 33 * h ^ (e / 2 - e / 640) / 128
        let d₀ : Pos := ⟨Real.sqrt (h ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh e)⟩
        let d₁ : Pos := ⟨Real.sqrt (h ^ (e + 2 * par.β)), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)⟩
        let step₀ : ℝ := (d₀ : ℝ) * h ^ par.β
        let step₁ : ℝ := (d₁ : ℝ) * h ^ par.β
        w₀ ≤ 1 ∧ (d₀ : ℝ) ≤ 1 ∧ (d₀ : ℝ) ≤ w₀ ∧ (d₁ : ℝ) ≤ (d₀ : ℝ) ∧
        2 * materialGridRadius n d₀ ≤ atlasRad ∧
        8 * h ^ (e / 2 - par.β) ≤ t / 4 ∧
        Real.sqrt (n : ℝ) * step₀ ≤ 16 * w₀ ∧
        Real.sqrt (n : ℝ) * step₁ ≤ 16 * (d₀ : ℝ) ∧
        c_sep_max * ((r / 2) * h ^ (par.β / 2)) ≤ 1 := by
  intro par
  let e := blockExponent stage
  have he : 0 < e := blockExponent_pos stage
  have hβ : 0 < par.β := par.beta_pos
  have hfw : 2 * par.β ≤ e / 4096 := par.fine_width
  have hExpW : 0 < e / 2 - e / 640 := by linarith only [he]
  have hExpD0W : 0 < e / 640 := by linarith only [he]
  have hExpAdm : 0 < e / 640 - par.β := by linarith only [he, hfw]
  obtain ⟨c1, hc1, h1⟩ := rpow_absorb_cap_le (33 / 128 : ℝ) (e / 2 - e / 640) 1 hExpW one_pos
  obtain ⟨c2, hc2, h2⟩ := rpow_absorb_cap_le 1 (e / 640) (33 / 128 : ℝ) hExpD0W (by norm_num)
  obtain ⟨c3, hc3, h3⟩ := rpow_absorb_cap_le (2 * Real.sqrt (n : ℝ)) (e / 2) atlasRad (half_pos he) hRad
  obtain ⟨c4, hc4, h4⟩ := rpow_absorb_cap_le 8 (e / 640 - par.β) (33 / 4 : ℝ) hExpAdm (by norm_num)
  obtain ⟨c5, hc5, h5⟩ := rpow_absorb_cap_le (Real.sqrt (n : ℝ)) (e / 640 + par.β) (33 / 8 : ℝ) (by positivity) (by norm_num)
  obtain ⟨c6, hc6, h6⟩ := rpow_absorb_cap_le (Real.sqrt (n : ℝ)) (2 * par.β) 16 (by positivity) (by norm_num)
  obtain ⟨c7, hc7, h7⟩ := rpow_absorb_cap_le (c_sep_max * (r / 2)) (par.β / 2) 1 (half_pos hβ) one_pos
  let capV : ℝ := min (c1 : ℝ) (min (c2 : ℝ) (min (c3 : ℝ) (min (c4 : ℝ) (min (c5 : ℝ) (min (c6 : ℝ) (c7 : ℝ))))))
  have hCapPos : 0 < capV :=
    lt_min c1.property (lt_min c2.property (lt_min c3.property (lt_min c4.property
      (lt_min c5.property (lt_min c6.property c7.property)))))
  have hCapLt1 : capV < 1 := (min_le_left _ _).trans_lt hc1
  refine ⟨⟨capV, hCapPos⟩, hCapLt1, fun h hh hle => ?_⟩
  intro e' t w₀ d₀ d₁ step₀ step₁
  have hh1 : h ≤ 1 := hle.trans hCapLt1.le
  have hle1 : h ≤ (c1 : ℝ) := hle.trans (min_le_left _ _)
  have hle2 : h ≤ (c2 : ℝ) := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 : h ≤ (c3 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hle4 : h ≤ (c4 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hle5 : h ≤ (c5 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hle6 : h ≤ (c6 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hle7 : h ≤ (c7 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have hd0Eq : (d₀ : ℝ) = h ^ (e / 2) := by
    change Real.sqrt (h ^ e) = h ^ (e / 2)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring
  have hd1Eq : (d₁ : ℝ) = h ^ (e / 2 + par.β) := by
    change Real.sqrt (h ^ (e + 2 * par.β)) = h ^ (e / 2 + par.β)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring
  have hw0Le1 : w₀ ≤ 1 := by
    have hA := h1 h hh hle1
    dsimp only [w₀, e']
    linarith only [hA]
  have hd0Le1 : (d₀ : ℝ) ≤ 1 := by
    rw [hd0Eq]; exact Real.rpow_le_one hh.le hh1 (half_pos he).le
  have hd0LeW0 : (d₀ : ℝ) ≤ w₀ := by
    have hA := h2 h hh hle2
    rw [one_mul] at hA
    have hSplit : h ^ (e / 2) = h ^ (e / 640) * h ^ (e / 2 - e / 640) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    rw [hd0Eq, hSplit]
    have hm := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hh.le (e / 2 - e / 640))
    dsimp only [w₀, e']; linarith only [hm]
  have hd1LeD0 : (d₁ : ℝ) ≤ (d₀ : ℝ) := by
    rw [hd1Eq, hd0Eq]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith only [hβ])
  have hGridRad : 2 * materialGridRadius n d₀ ≤ atlasRad := by
    have hEq : 2 * materialGridRadius n d₀ = (2 * Real.sqrt (n : ℝ)) * h ^ (e / 2) := by
      unfold materialGridRadius; rw [hd0Eq]; ring
    rw [hEq]; exact h3 h hh hle3
  have hAdm0 : 8 * h ^ (e / 2 - par.β) ≤ t / 4 := by
    have hA := h4 h hh hle4
    have hSplit : h ^ (e / 2 - par.β) = h ^ (e / 640 - par.β) * h ^ (e / 2 - e / 640) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    rw [hSplit]
    have hm := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hh.le (e / 2 - e / 640))
    dsimp only [t, e']; linarith only [hm]
  have hStep0Fit : Real.sqrt (n : ℝ) * step₀ ≤ 16 * w₀ := by
    have hA := h5 h hh hle5
    have hSplit : step₀ = h ^ (e / 640 + par.β) * h ^ (e / 2 - e / 640) := by
      dsimp only [step₀]; rw [hd0Eq, ← Real.rpow_add hh, ← Real.rpow_add hh]; congr 1; ring
    rw [hSplit, ← mul_assoc]
    have hm := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hh.le (e / 2 - e / 640))
    dsimp only [w₀, e']; linarith only [hm]
  have hStep1Fit : Real.sqrt (n : ℝ) * step₁ ≤ 16 * (d₀ : ℝ) := by
    have hA := h6 h hh hle6
    have hSplit : step₁ = h ^ (2 * par.β) * h ^ (e / 2) := by
      dsimp only [step₁]; rw [hd1Eq, ← Real.rpow_add hh, ← Real.rpow_add hh]; congr 1; ring
    rw [hSplit, ← mul_assoc, hd0Eq]
    exact mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hh.le (e / 2))
  have hSep1 : c_sep_max * ((r / 2) * h ^ (par.β / 2)) ≤ 1 := by
    have hA := h7 h hh hle7
    linarith only [hA]
  exact ⟨hw0Le1, hd0Le1, hd0LeW0, hd1LeD0, hGridRad, hAdm0, hStep0Fit, hStep1Fit, hSep1⟩

end Helpers

/-! ## Section 2: Reached Two-Band Room Partition & Admissibility Builder -/

section RoomPartitions

universe uM uL

/-- From ONE reached room family `R` (radius `t / 4`, `256 * d₀ < t / 4`, window `ball center t ⊆ site.obs`)
and `trace₀`, shrinks to `R_shrunk` (radius `32 * d₀`) preserving `OriginalRadialRoomTrace`, constructs
BOTH small-cover partitions `(E₀, E₁)` via `exists_reached_gaussian_partition_with_small_cover`, and
discharges all coarse-window, ball-8, lattice-window, and `admitsBand` obligations! -/
theorem stage_twoBand_room_partitions
    {n stage : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos (fun _ => 0)} {mM : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε : ℝ}
    {Cm : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : Reference.Draft.Metric n M}
    {Bf : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z mM ρ sf θ d ds ε (1 : ℝ) Cm code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) Bf}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {atlas : BufferedScalarAtlas L n M} {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ eb : Module.Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := inventoryMeasuredRowNames inv)
      (atlas := atlas) (g := g) (spray := spray) (q := parameter) (fields := fields)
      j₀ basis₀ chart (registeredStressCoordinateMetric n) eb
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (fun _ _ k => nativeSamplingUnitBall k) r}
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    {site : MixedPhysicalSite Reg L n M} {own : M → L}
    (par : PhysicalFeedbackParameters n stage)
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n)
      (Hh := nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
        (fun _ _ => 1) Bf parameter (fun h x => (fields.2.1 h x).2) (chart (own xm)) j₀ g
        (originalCutoffBody atlas chart (own xm)))
      site (own xm) j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
      ((r / 2) * site.amplitude ^ (par.β / 2)) xm)
    (trace₀ : ∀ xm : M, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R xm) true)
    (w₀ d₀ step₀ step₁ : Pos) {t : ℝ}
    (hw₀Def : (w₀ : ℝ) = t / 128)
    (hd₀Def : (d₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hRadR : ∀ xm : M, (R xm).radius = t / 4)
    (h256 : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (hWinBall : ∀ xm : M, (R xm).packet.window = ball (R xm).center t)
    (hWinObs : ∀ xm : M, (R xm).packet.window ⊆ site.obs (own xm))
    (hObsWin : ∀ o : L, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)
    (hw₀1 : (w₀ : ℝ) ≤ 1) (hd₀1 : (d₀ : ℝ) ≤ 1) (hd₀LeW₀ : (d₀ : ℝ) ≤ (w₀ : ℝ))
    (hAdm0Price : 8 * site.amplitude ^ (blockExponent stage / 2 - par.β) ≤ t / 4)
    (hStepFit₀ : Real.sqrt (n : ℝ) * (step₀ : ℝ) ≤ 16 * (w₀ : ℝ))
    (hStepFit₁ : Real.sqrt (n : ℝ) * (step₁ : ℝ) ≤ 16 * (d₀ : ℝ)) :
    let R_shrunk : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n)
      (Hh := nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
        (fun _ _ => 1) Bf parameter (fun h x => (fields.2.1 h x).2) (chart (own xm)) j₀ g
        (originalCutoffBody atlas chart (own xm)))
      site (own xm) j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
      ((r / 2) * site.amplitude ^ (par.β / 2)) xm :=
      fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
        (by positivity) (by linarith only [h256 xm, d₀.property])
    (∀ xm : M, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R_shrunk xm) true) ∧
    ∃ (E₀ : ReachedGaussianPartition R) (E₁ : ReachedGaussianPartition R_shrunk),
      E₀.width = (fun x => (R x).radius / 2) ∧
      E₀.PhysicalBumps R w₀ ∧
      (∀ p : M, ∃ i : ↥E₀.labels, p ∈ (site.chart (own i.val)).source ∧
        dist (site.chart (own i.val) p) (R i.val).center < 2 * (w₀ : ℝ)) ∧
      E₁.width = (fun x => (R_shrunk x).radius / 2) ∧
      E₁.PhysicalBumps R_shrunk d₀ ∧
      (∀ p : M, ∃ i : ↥E₁.labels, p ∈ (site.chart (own i.val)).source ∧
        dist (site.chart (own i.val) p) (R_shrunk i.val).center < 2 * (d₀ : ℝ)) ∧
      (∀ j : ↥E₁.labels,
        closedBall (R_shrunk j.val).center (8 * (w₀ : ℝ)) ⊆ (R_shrunk j.val).packet.window ∧
        (site.chart (own j.val)).symm '' closedBall (R_shrunk j.val).center (8 * (w₀ : ℝ)) ⊆ site.window (own j.val)) ∧
      (∀ i : ↥E₀.labels, ball (R i.val).center (8 * (w₀ : ℝ)) ⊆ (R i.val).packet.window) ∧
      (∀ j : ↥E₁.labels, ball (R_shrunk j.val).center (8 * (d₀ : ℝ)) ⊆ (R_shrunk j.val).packet.window) ∧
      (∀ i : ↥E₀.labels, ∀ m ∈ physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
        (isCompact_closedBall _ _) step₀,
        closedBall (physicalLatticeSite (step₀ : ℝ) m) ((w₀ : ℝ) / 2) ⊆ (R i.val).packet.window) ∧
      (∀ j : ↥E₁.labels, ∀ m ∈ physicalLatticeSites (closedBall (R_shrunk j.val).center (E₁.width j.val))
        (isCompact_closedBall _ _) step₁,
        closedBall (physicalLatticeSite (step₁ : ℝ) m) ((w₀ : ℝ) / 2) ⊆ (R_shrunk j.val).packet.window) ∧
      (∀ i a, E₀.admitsBand R 0 par (blockExponent stage) site.amplitude i a) ∧
      (∀ j a, E₁.admitsBand R_shrunk 0 par (blockExponent stage + 2 * par.β) site.amplitude j a) := by
  intro R_shrunk
  have htPos : 0 < t := by have := w₀.property; linarith only [this, hw₀Def]
  have hTrace₁ : ∀ xm : M, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R_shrunk xm) true :=
    fun xm => originalRadialRoomTrace_shrinkRadius (R := R xm) (r₂ := 32 * (d₀ : ℝ))
      (by positivity) (by linarith only [h256 xm, d₀.property]) (trace₀ xm)
  obtain ⟨E₀, hW₀, hB₀, hCov₀⟩ :=
    exists_reached_gaussian_partition_with_small_cover R (w₀ : ℝ) w₀.property hw₀1
      (fun xm => by rw [hRadR xm, hw₀Def]; ring)
  obtain ⟨E₁, hW₁, hB₁, hCov₁⟩ :=
    exists_reached_gaussian_partition_with_small_cover R_shrunk (d₀ : ℝ) d₀.property hd₀1
      (fun xm => rfl)
  have hCoarseWin₁ (j : ↥E₁.labels) :
      closedBall (R_shrunk j.val).center (8 * (w₀ : ℝ)) ⊆ (R_shrunk j.val).packet.window ∧
      (site.chart (own j.val)).symm '' closedBall (R_shrunk j.val).center (8 * (w₀ : ℝ)) ⊆ site.window (own j.val) := by
    have hSub : closedBall (R_shrunk j.val).center (8 * (w₀ : ℝ)) ⊆ (R_shrunk j.val).packet.window := by
      change closedBall (R j.val).center (8 * (w₀ : ℝ)) ⊆ (R j.val).packet.window
      rw [hWinBall j.val]
      exact closedBall_subset_ball (by linarith only [hw₀Def, htPos])
    refine ⟨hSub, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hObsWin (own j.val) z (hWinObs j.val (hSub hz))
  have hBall8Win₀ (i : ↥E₀.labels) : ball (R i.val).center (8 * (w₀ : ℝ)) ⊆ (R i.val).packet.window := by
    rw [hWinBall i.val]
    exact ball_subset_ball (by linarith only [hw₀Def, htPos])
  have hBall8Win₁ (j : ↥E₁.labels) : ball (R_shrunk j.val).center (8 * (d₀ : ℝ)) ⊆ (R_shrunk j.val).packet.window := by
    change ball (R j.val).center (8 * (d₀ : ℝ)) ⊆ (R j.val).packet.window
    rw [hWinBall j.val]
    exact ball_subset_ball (by linarith only [hd₀LeW₀, hw₀Def, htPos])
  have hLatWin₀ (i : ↥E₀.labels) (m : Fin n → ℤ)
      (hm : m ∈ physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val)) (isCompact_closedBall _ _) step₀) :
      closedBall (physicalLatticeSite (step₀ : ℝ) m) ((w₀ : ℝ) / 2) ⊆ (R i.val).packet.window := by
    have hDist := (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₀ m).mp hm
    obtain ⟨q, hqB, hqCell⟩ := hDist
    have hqC : dist q (R i.val).center ≤ 16 * (w₀ : ℝ) := by
      have h1 := mem_closedBall.mp hqB
      rw [congrFun hW₀ i.val, hRadR i.val, hw₀Def] at h1
      linarith only [h1, hw₀Def]
    have hmQ : dist (physicalLatticeSite (step₀ : ℝ) m) q ≤ Real.sqrt (n : ℝ) * (step₀ : ℝ) := by
      have hcell : dist q (physicalLatticeSite (step₀ : ℝ) m) ≤ Real.sqrt (n : ℝ) * (step₀ : ℝ) := by
        simpa only [dist_comm] using physicalLatticeSite_dist_le_of_mem_cell step₀ m hqCell
      rwa [dist_comm] at hcell
    intro y hy
    rw [hWinBall i.val, mem_ball]
    have hyM := mem_closedBall.mp hy
    have hTri : dist y (R i.val).center ≤ dist y (physicalLatticeSite (step₀ : ℝ) m) +
        dist (physicalLatticeSite (step₀ : ℝ) m) q + dist q (R i.val).center :=
      (dist_triangle y (physicalLatticeSite (step₀ : ℝ) m) (R i.val).center).trans
        (add_le_add_left (dist_triangle _ q _) _)
    linarith only [hTri, hyM, hmQ, hqC, hStepFit₀, hw₀Def, htPos]
  have hLatWin₁ (j : ↥E₁.labels) (m : Fin n → ℤ)
      (hm : m ∈ physicalLatticeSites (closedBall (R_shrunk j.val).center (E₁.width j.val)) (isCompact_closedBall _ _) step₁) :
      closedBall (physicalLatticeSite (step₁ : ℝ) m) ((w₀ : ℝ) / 2) ⊆ (R_shrunk j.val).packet.window := by
    have hDist := (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₁ m).mp hm
    obtain ⟨q, hqB, hqCell⟩ := hDist
    have hqC : dist q (R_shrunk j.val).center ≤ 16 * (d₀ : ℝ) := by
      have h1 := mem_closedBall.mp hqB
      have hW1Eq : E₁.width j.val = 16 * (d₀ : ℝ) := by
        rw [congrFun hW₁ j.val]; change (32 * (d₀ : ℝ)) / 2 = 16 * (d₀ : ℝ); ring
      rwa [hW1Eq] at h1
    have hmQ : dist (physicalLatticeSite (step₁ : ℝ) m) q ≤ Real.sqrt (n : ℝ) * (step₁ : ℝ) := by
      have hcell : dist q (physicalLatticeSite (step₁ : ℝ) m) ≤ Real.sqrt (n : ℝ) * (step₁ : ℝ) := by
        simpa only [dist_comm] using physicalLatticeSite_dist_le_of_mem_cell step₁ m hqCell
      rwa [dist_comm] at hcell
    intro y hy
    change y ∈ (R j.val).packet.window
    rw [hWinBall j.val, mem_ball]
    have hyM := mem_closedBall.mp hy
    have hTri : dist y (R j.val).center ≤ dist y (physicalLatticeSite (step₁ : ℝ) m) +
        dist (physicalLatticeSite (step₁ : ℝ) m) q + dist q (R j.val).center :=
      (dist_triangle y (physicalLatticeSite (step₁ : ℝ) m) (R j.val).center).trans
        (add_le_add_left (dist_triangle _ q _) _)
    linarith only [hTri, hyM, hmQ, hqC, hStepFit₁, hd₀LeW₀, hw₀Def, htPos]
  have hAdm₀ := room_admitsBand_of_window_ball R E₀ hW₀ hWinBall hWinObs hObsWin
    (fun xm => by rw [hRadR xm]; linarith only [htPos]) 0 stage par (Or.inl rfl)
    (fun xm => by rw [hRadR xm]; exact hAdm0Price)
  have hAdm₁ := room_admitsBand_of_window_ball R_shrunk E₁ hW₁ hWinBall hWinObs hObsWin
    (fun xm => by change 2 * (32 * (d₀ : ℝ)) < t; linarith only [h256 xm, hRadR xm, d₀.property])
    0 stage par (Or.inr rfl)
    (fun xm => by
      change 8 * site.amplitude ^ ((blockExponent stage + 2 * par.β) / 2 - par.β) ≤ 32 * (d₀ : ℝ)
      have hExpEq : (blockExponent stage + 2 * par.β) / 2 - par.β = blockExponent stage / 2 := by ring
      have hPowEq : site.amplitude ^ (blockExponent stage / 2) = (d₀ : ℝ) := by
        rw [hd₀Def, Real.sqrt_eq_rpow, ← Real.rpow_mul site.positive.le]; congr 1; ring
      rw [hExpEq, hPowEq]
      linarith only [d₀.property])
  exact ⟨hTrace₁, E₀, E₁, hW₀, hB₀, hCov₀, hW₁, hB₁, hCov₁, hCoarseWin₁,
    hBall8Win₀, hBall8Win₁, hLatWin₀, hLatWin₁, hAdm₀, hAdm₁⟩

end RoomPartitions

/-! ## Section 3: Master Single-Stage Closure Pack (`exists_stage_twoBand_closure_pack`) -/

section StageClosurePack

universe uM uL

/-- **Master Single-Stage Unconditional Two-Band Closure Pack (`exists_stage_twoBand_closure_pack`)**:
Invoked identically at `stage = 0` inside Stage B (folded into `request 0`) and at `stage = k + 1`
inside Stage C (folded into `extraCap (k + 1)`). Produces ONE pre-state amplitude ceiling
`stageCap < 1` such that ANY reached failed state `(stage, state)` with `state.amplitude ≤ stageCap`
admits a full `PhysicalQuarticPacketSolve` with ZERO extra premises! -/
theorem exists_stage_twoBand_closure_pack
    {n : ℕ} (hn : originalMeasuredThreshold ≤ n)
    {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L] (hMne : Nonempty M)
    {g : Reference.Draft.Metric n M}
    {refF : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := refF) weight weak}
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, E n) M n hpos}
    {Cm : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ} {ε : ℝ}
    {code : Fin ((«D».beforePulse + 1) * colors n) → ℝ}
    {z_inv : NativeInteger n hpos (fun _ => 0)} {mM : MasterChoices n}
    {raw : «D».Inputs → M → ℝ}
    {Bf : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code (f := refF)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) Bf}
    {p_param : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {atlas : BufferedScalarAtlas L n M}
    (hcut : ∀ i w, |atlas.cutoff i w| ≤ 1)
    {chart : L → M}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {radius δ₁ : ℝ} (hradius : 0 < radius) {hδ : 0 < δ₁} {hsmall : δ₁ ≤ radius / 2}
    (cbk : OriginalTerminalTemplates (names := inventoryMeasuredRowNames «D»)
      (atlas := atlas) (g := g) (spray := live) (q := p_param) (fields := fields)
      (registeredMaterialTensor n) basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (fun _ _ k => nativeSamplingUnitBall k) radius)
    (bank : (twoPartitionHalfRadius cbk hradius).Anchors δ₁ hδ hsmall)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun q => nominalPacketShape basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
        (fun _ _ => 1) Bf (spray := live) p_param (fun a x => (fields.2.1 a x).2)
        (chart i) (registeredMaterialTensor n) (Prod.fst q))
      (nominalUnitChartCore basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
        (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2)
        (chart i) (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun q => nominalPacketDerivative basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
        (fun _ _ => 1) Bf (spray := live) p_param (fun a x => (fields.2.1 a x).2)
        (chart i) (registeredMaterialTensor n) (Prod.fst q))
      (nominalUnitChartCore basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
        (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2)
        (chart i) (registeredMaterialTensor n) g (originalCutoffBody atlas chart i)))
    (geometry : MixedPriceGeometry atlas)
    (hpartCarry : ∀ a, tsupport (atlas.part a) ⊆ geometry.window a)
    -- Pre-computed Stage-A `cbk` conditioning, ratio & Joint-LLL parameters
    (stage dv : ℕ) (c_exp : Pos) (hc1 : (c_exp : ℝ) ≤ 1)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hOpenStrata :
      ∀ (inverseBound gain : ℝ), 1 ≤ inverseBound → 0 ≤ gain →
      ∃ single pair : ℝ≥0, ∀ (par : PhysicalFeedbackParameters n stage),
        ∀ {site : MixedPhysicalSite Reg L n M}, site.amplitude ^ (par.η / 2) < ε₀ →
        ∀ (own₀ own₁ : M → L)
          (R₀ : ∀ p : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own₀ p)
            (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
            (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code
              weight (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) (registeredMaterialTensor n) g
              (originalCutoffBody atlas chart (own₀ p))) k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code
              weight (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) (registeredMaterialTensor n) g
              (originalCutoffBody atlas chart (own₀ p))) k => nativeSamplingUnitBall k))
            ((radius / 2) * site.amplitude ^ (par.β / 2)) p)
          (E₀ : ReachedGaussianPartition R₀)
          (trace₀ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₀ p) true)
          (R₁ : ∀ p : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own₁ p)
            (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
            (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code
              weight (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) (registeredMaterialTensor n) g
              (originalCutoffBody atlas chart (own₁ p))) k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code
              weight (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) (registeredMaterialTensor n) g
              (originalCutoffBody atlas chart (own₁ p))) k => nativeSamplingUnitBall k))
            ((radius / 2) * site.amplitude ^ (par.β / 2)) p)
          (E₁ : ReachedGaussianPartition R₁)
          (trace₁ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₁ p) true)
          (w₀ : ℝ) (bumps₀ : E₀.PhysicalBumps R₀ w₀) (widths₀ : ∀ x, E₀.width x ≤ 16 * w₀)
          (w₁ : ℝ) (bumps₁ : E₁.PhysicalBumps R₁ w₁) (widths₁ : ∀ x, E₁.width x ≤ 16 * w₁)
          (step₀ step₁ : Pos)
          (slots₀ : ℕ) (reserve₀ : ℝ≥0) (slots₁ : ℕ) (reserve₁ : ℝ≥0),
          0 < reserve₀ → 0 < reserve₁ →
          (∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ ∑ o : L, Fintype.card (bank.Label o true)) →
          (∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ ∑ o : L, Fintype.card (bank.Label o true)) →
          ∀ (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
            (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
            (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
            (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1),
            (∀ i j, arity₀ i j ≤ bank.momentArityBound) → (∀ i j, arity₁ i j ≤ bank.momentArityBound) →
          ∀ (U₀ : ∀ i : ↥E₀.labels, Fin slots₀ → Set (radialMomentBody (arity₀ i)))
            (U₁ : ∀ i : ↥E₁.labels, Fin slots₁ → Set (radialMomentBody (arity₁ i))),
            (∀ i j, IsOpen (U₀ i j) ∧ ENNReal.ofReal (reserve₀ : ℝ) ≤ radialMomentHaar (arity₀ i) (U₀ i j)) →
            (∀ i j, IsOpen (U₁ i j) ∧ ENNReal.ofReal (reserve₁ : ℝ) ≤ radialMomentHaar (arity₁ i) (U₁ i j)) →
          ∀ halo : ℝ, 0 ≤ halo → halo ≤ w₀ →
          let Sites₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀
          let Sites₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁
          let Bank₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀ × Fin slots₀
          let Bank₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁ × Fin slots₁
          let Node := Bank₀ ⊕ Bank₁
          let centers : Node → E n := Sum.elim
            (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
            (fun b => physicalLatticeSite (step₁ : ℝ) b.2.1.2.val)
          let owner : Node → L := Sum.elim (fun a => own₀ a.1.val) (fun b => own₁ b.1.val)
          let anchor : Node → M := Sum.elim (fun a => a.1.val) (fun b => b.1.val)
          let roomOf : ∀ a : Node, OriginalSpatialSiteRoom (h := criticalDim n - n) site (owner a)
            (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
            (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code
              weight (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart (owner a)) (registeredMaterialTensor n) g
              (originalCutoffBody atlas chart (owner a))) k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code
              weight (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart (owner a)) (registeredMaterialTensor n) g
              (originalCutoffBody atlas chart (owner a))) k => nativeSamplingUnitBall k))
            ((radius / 2) * site.amplitude ^ (par.β / 2)) (anchor a) :=
            fun a => match a with | .inl a => R₀ a.1.val | .inr b => R₁ b.1.val
          let traceOf : ∀ a : Node, OriginalRadialRoomTrace (δ₁ := δ₁) bank (roomOf a) true :=
            fun a => match a with | .inl a => trace₀ a.1.val | .inr b => trace₁ b.1.val
          let ticket : ∀ a : Node, Fin (roomOf a).packet.count :=
            fun a => match a with | .inl a => a.2.1.1 | .inr b => b.2.1.1
          let arityOf : ∀ a : Node, Fin (roomOf a).packet.count → ℕ :=
            fun a => match a with | .inl a => arity₀ a.1 | .inr b => arity₁ b.1
          let shapeOf : ∀ a : Node, (roomOf a).packet.arity = fun j => arityOf a j + 1 :=
            fun a => match a with | .inl a => shape₀ a.1 | .inr b => shape₁ b.1
          let zone := chargedVisibleClusterZone site.chart owner centers (fun a => (roomOf a).packet.window) halo
          let ref := fun a k : Node => (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
          let reading := fun a : Node => (traceOf a).registered_sheet (anchors := bank) (ticket a)
          let ratio := fun a : Node => (roomOf a).packet.fieldRatio (ticket a) (centers a) ∘
            (roomOf a).packet.key (ticket a) ∘ radialMomentCommonRead (roomOf a).packet.sheet
              (roomOf a).packet.arity (arityOf a) (shapeOf a)
          let roomCap₀ := materialClusterRoomPrice (n := n) M L
          let roomBase₁ := Fintype.card L * physicalMaterialOverlap (n := n) M L
          let sheetsCap := ∑ o : L, Fintype.card (bank.Label o true)
          let bound₀ := ((roomCap₀ * sheetsCap * slots₀ : ℕ) : ℝ) * (2 * (halo / (step₀ : ℝ)) + 5) ^ n
          let bound₁ := ((roomBase₁ * sheetsCap * slots₁ : ℕ) : ℝ) *
            (2 * ((n : ℝ) + 1) * (halo / w₁ + 16) + 5) ^ n *
            (2 * (16 * w₁ / (step₁ : ℝ)) + 5) ^ n
          let cap := ⌈bound₀ + bound₁⌉₊
          let reserve : ℝ≥0 := min reserve₀ reserve₁
          let h₀ := site.amplitude
          let cost₁ := (single : ℝ) * h₀ ^ (par.η - par.β)
          let cost₂ := (pair : ℝ) * h₀ ^ ((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β)
          Real.exp 1 * (cost₁ / reserve + cost₂ / (reserve : ℝ) ^ 2) *
            ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 →
          ∀ (coord : Node → Node → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)) (fine : Node → Bool),
          let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
          let chartRead := fun a k => if a = k then idv else
            if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
          let rf := fun a k => if ref a k ∈ (roomOf k).packet.window then
            fun t : radialMomentBody (arityOf k) => chartRead a k
              (twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) t)
            else fun _ => 0
          let wave := fun t : Bool => if t then h₀ ^ (blockExponent stage + 2 * par.β) else h₀ ^ (blockExponent stage)
          ∃ (node₀ : ∀ v : Sites₀, Fin slots₀ → radialMomentBody (arity₀ v.1))
            (node₁ : ∀ v : Sites₁, Fin slots₁ → radialMomentBody (arity₁ v.1)),
            (∀ v j, node₀ v j ∈ U₀ v.1 j) ∧
            (∀ v j, node₁ v j ∈ U₁ v.1 j) ∧
            let draw : ∀ a : Node, radialMomentBody (arityOf a) := fun a => match a with
              | .inl a => node₀ ⟨a.1, a.2.1⟩ a.2.2
              | .inr b => node₁ ⟨b.1, b.2.1⟩ b.2.2
            (∀ a, a ∈ zone a → draw a ∉ spectralFailure (ratio a) (h₀ ^ par.η)) ∧
            ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
              (some sg, letters) ∈ registeredClusterTests zone →
              let word := quarticOccurrenceWord sg letters
              ∃ a ∈ word.support, ∃ visible : ref a a ∈ (roomOf a).packet.window,
                let frame := twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visible
                gain * h₀ ^ par.detLoss <
                  |(materialGridCenterMatrix (registeredMaterialTensor n) (canonicalDualBasis n)
                    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis ((roomOf a).normal.row (ref a a)) frame
                    (∑ k ∈ word.support, ((word k : ℝ) * (wave true / wave (fine k))) • rf a k (draw k))).det|)
    (floor cap_ang freq_r Bβ B_left : ℝ)
    (hfloor : 0 < floor) (hcap_ang : 0 < cap_ang) (hfreq_r : 0 < freq_r) (hBβ : 0 < Bβ) (hBleft : 0 < B_left)
    (hCbkCondA :
      let Out := E (criticalDim n - n)
      ∀ (i : L) (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let T := cbk.template i true room; let cell := T.cell k; let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
                (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart i) (registeredMaterialTensor n) w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
                (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart i) (registeredMaterialTensor n) w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w_pt, dist w_pt (nominal z_anc.val) ≤ radius / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (radius / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + radius / 2),
              let pt := (w_pt, cell.sectionPoint w_pt + scale • t)
              let ξ := src.chart (1, cell.angle pt)
              let gain := radialGainFactor n α / α
              (∀ u : E n,
                floor * ‖u‖ ^ 2 ≤ markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
              ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
              ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
              ‖α • ξ‖ ≤ freq_r ∧
              ‖(fun l : Fin 2 => gain • cell.right pt l)‖ ≤ Bβ ∧
              (∀ l : Fin 2, ‖gain⁻¹ • cell.left pt l‖ ≤ B_left))
    (hCbkCondB_fn : ∀ (I_row : ℝ), 0 ≤ I_row →
      ∃ B_gram B_comp : ℝ, 0 < B_gram ∧ 0 < B_comp ∧
        let Out := E (criticalDim n - n)
        let met := registeredStressCoordinateMetric n
        let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        ∀ (i : L) (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
          let T := cbk.template i true room; let cell := T.cell k; let src := T.source k.val
          let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
            (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
                  (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart i) (registeredMaterialTensor n) w.1)) q,
                 outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
                  (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart i) (registeredMaterialTensor n) w.1)) q))
          ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
            ∀ w_pt, dist w_pt (nominal z_anc.val) ≤ radius / 2 →
              (∃ R_inv : Out →L[ℝ] StressCoordinateModel n,
                w_pt.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
              ∀ scale ∈ Icc (0 : ℝ) (radius / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + radius / 2),
                let pt := (w_pt, cell.sectionPoint w_pt + scale • t)
                let ξ := src.chart (1, cell.angle pt)
                let pair := nativePhysicalPair (registeredMaterialTensor n) met eb w_pt.2.1 w_pt.2.2 ξ (cell.right pt) (cell.left pt)
                gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
                ContinuousLinearMap.opNorm (E := StrongDual ℝ (w_pt.2.1).ker) (F := StrongDual ℝ (E n))
                  (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection (registeredMaterialTensor n) w_pt.2.1 (α • ξ)) ≤ B_comp)
    (M_H_mat L_ratio : ℝ) (hMHpos : 0 < M_H_mat) (hLrNN : 0 ≤ L_ratio)
    (hCbkRatA :
      let Out := E (criticalDim n - n)
      let met := registeredStressCoordinateMetric n
      let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ∀ (i : L) (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let T := cbk.template i true room; let cell := T.cell k; let src := T.source k.val
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
                (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart i) (registeredMaterialTensor n) w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
                (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart i) (registeredMaterialTensor n) w.1)) q))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w, dist w (nominal z_anc.val) ≤ radius / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (radius / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + radius / 2),
              ∀ i' l' : Fin n, ‖(α • cell.hessian (w, cell.sectionPoint w + scale • t)) i' l'‖ ≤ M_H_mat) ∧
        (∀ z₁ z₂ : room.val.core ×ˢ orthogonalOutputActions Out, z₁ ∈ T.window k → z₂ ∈ T.window k →
          ∀ w₁ w₂, dist w₁ (nominal z₁.val) ≤ radius / 2 → dist w₂ (nominal z₂.val) ≤ radius / 2 →
            ∀ s₁ ∈ Icc (0 : ℝ) (radius / 2), ∀ s₂ ∈ Icc (0 : ℝ) (radius / 2),
            ∀ t₁ ∈ nativeSamplingUnitBall cell.d, ∀ t₂ ∈ nativeSamplingUnitBall cell.d,
              let p₁ := (w₁, cell.sectionPoint w₁ + s₁ • t₁)
              let p₂ := (w₂, cell.sectionPoint w₂ + s₂ • t₂)
              |nativePhysicalRatio (registeredMaterialTensor n) met eb w₁.2.1 w₁.2.2 (src.chart (1, cell.angle p₁))
                  (cell.right p₁) (cell.left p₁) (cell.hessian p₁) -
               nativePhysicalRatio (registeredMaterialTensor n) met eb w₂.2.1 w₂.2.2 (src.chart (1, cell.angle p₂))
                  (cell.right p₂) (cell.left p₂) (cell.hessian p₂)| ≤
                L_ratio * (dist w₁ w₂ + dist (s₁ • t₁) (s₂ • t₂))))
    (hCbkRatB_fn : ∀ (I_row : ℝ), 0 ≤ I_row →
      ∃ M_minus c_U M_U : ℝ, 0 < M_minus ∧ 0 < c_U ∧ 0 < M_U ∧
        let Out := E (criticalDim n - n)
        let met := registeredStressCoordinateMetric n
        let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        ∀ (i : L) (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
          let T := cbk.template i true room; let cell := T.cell k; let src := T.source k.val
          let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
            (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
                  (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart i) (registeredMaterialTensor n) w.1)) q,
                 outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
                  (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart i) (registeredMaterialTensor n) w.1)) q))
          ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
            ∀ w, dist w (nominal z_anc.val) ≤ radius / 2 →
              (∃ R_inv : Out →L[ℝ] StressCoordinateModel n,
                w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
              ∀ scale ∈ Icc (0 : ℝ) (radius / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + radius / 2),
                let pt := (w, cell.sectionPoint w + scale • t)
                let ξ := src.chart (1, cell.angle pt)
                let pair := nativePhysicalPair (registeredMaterialTensor n) met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt)
                let G := α • phaseRowGram pair.1 pair.2
                spectralMinus ((G 0 1).im) G.det.re < 0 ∧
                M_minus ≤ |spectralMinus ((G 0 1).im) G.det.re| ∧
                (∀ v : EuclideanSpace ℂ (Fin 2),
                  c_U * ‖v‖ ^ 2 ≤ (star (fun l : Fin 2 => v l) ⬝ᵥ G *ᵥ (fun l : Fin 2 => v l)).re) ∧
                Real.sqrt ((G 0 0).re + (G 1 1).re) ≤ M_U)
    -- Stage-B/C installed blocks, quote, strata & per-stage fees
    {L_an α guard : ℝ} (hL_an : 0 < L_an) (hα : 0 < α)
    (chosen : PhysicalTransferBlocks atlas)
    (hobs : ObservedQuarticBlockPrices chosen twoBandStageAComparison twoBandStageAVelocity)
    {tolerance physical γ scalar : ℝ} (hγ : 0 < γ)
    (quote : bank.WeakMaterialQuote tolerance physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade))
    (slots : ℕ) (reserveSlot velocitySlot : ℝ)
    (hslots : 0 < slots) (hResPos : 0 < reserveSlot) (hVelPos : 0 < velocitySlot)
    (hstrata_st :
      let sheetsCap := ∑ i : L, Fintype.card (bank.Label i true)
      let ord := mkStageATwoBandOrders.{uM, 0} n stage dv c_exp M floor cap_ang hfloor hcap_ang.le
        sheetsCap bank.momentArityBound
      ∀ c ≤ sheetsCap, ∀ arity : Fin c → ℕ, (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity ord.P_quad slots reserveSlot ∧
        Real.sqrt ((radialMomentHaar arity).real Set.univ) * Real.sqrt (slots : ℝ) ≤ velocitySlot)
    (R_row₂_st K_reader_st slowFee₂_st jointFee₂_st : ℝ)
    (hRrow₂NN : 0 ≤ R_row₂_st) (hKreaderPos : 0 < K_reader_st) (hslow₂Ge1 : 1 ≤ slowFee₂_st) :
    let sheetsCap := ∑ i : L, Fintype.card (bank.Label i true)
    let ord := mkStageATwoBandOrders.{uM, 0} n stage dv c_exp M floor cap_ang hfloor hcap_ang.le
      sheetsCap bank.momentArityBound
    let par := twoBandStageAPar n stage dv c_exp
    ∃ stageCap : Pos, (stageCap : ℝ) < 1 ∧
      ∀ {centers : L → E n} {Fout : M → E (criticalDim n)}
        (hsmoothFout : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fout)
        {eScale : Pos} (hsmallE : (eScale : ℝ) ≤ 1)
        {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
        {own : M → L}
        {state : PhysicalIterationState (n := n) (M := M)},
        let σ := (eScale : ℝ) * μ
        let t := (1 + 32 : ℝ) * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)
        let t_big := (1 + 32 : ℝ) * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 512)
        let d₀ : Pos := ⟨Real.sqrt (state.amplitude ^ blockExponent stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
        let M₀_raw := max quote.M₀ (max (‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖ * quote.K₀) 1) + 1
        PhysicalIterationStandard atlas centers eScale hsmallE chosen.block g Fout σ stage state →
        state.amplitude ≤ (stageCap : ℝ) →
        (t / 128 ≤ state.width * state.amplitude ^ (chosen.block stage).ε ∧
          2 * (state.width * state.amplitude ^ (chosen.block stage).ε) ≤ atlas.radius) →
        (∀ (phase : L → Reg → E n → ℝ) (wave : L → Reg → ℝ),
          let site := physicalMixedSite atlas geometry centers eScale hsmallE (chosen.block stage) g Fout
            hsmoothFout μ hμ hμ1 stage par.β par.beta_pos.le par.fine_width state phase wave
          ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm)
            (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
            (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
            ((radius / 2) * state.amplitude ^ (par.β / 2)) xm,
          (∀ xm : M, (R xm).radius = t / 4) ∧
          (∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius) ∧
          ((∀ xm : M, (R xm).active ⊆ site.obs (own xm)) ∧
            (∀ o : L, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)) ∧
          (∀ _xm : M, FirstArrayOrderAt atlas centers eScale chosen.block g Fout μ L_an α guard stage
            (ord.J₂_root + 514) state) ∧
          (∀ xm : M, (R xm).packet.window = ball (R xm).center t ∧
            (R xm).packet.window ⊆ site.obs (own xm) ∧
            PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) ord.J₂_root
              (R xm).packet.window t R_row₂_st K_reader_st ∧
            ∃ h2t_big : 0 < 2 * t_big,
              WeightedJetBound ord.J₂_root ⟨2 * t_big, h2t_big⟩ (closedBall (R xm).center (2 * t_big))
                (R xm).normal.row R_row₂_st ∧
              WeightedJetBound ord.J₂_root ⟨2 * t_big, h2t_big⟩ (closedBall (R xm).center (2 * t_big))
                (fderiv ℝ (R xm).normal.row) R_row₂_st ∧
              WeightedJetBound ord.J₂_root ⟨2 * t_big, h2t_big⟩ (closedBall (R xm).center (2 * t_big))
                (R xm).normal.frame 2) ∧
          (∀ xm : M, (R xm).packet.count ≤ sheetsCap) ∧
          (∀ xm : M, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R xm) true) ∧
          (∀ xm : M, (R xm).ground.cut = physicalGroundCutoff n ∧
            (R xm).packet.PolynomialGaussianBounds ((radius / 2) * state.amplitude ^ (par.β / 2)) quote.λ
              (radialMaterialValueFee n (radius / 2) quote.gaussianValue)) ∧
          (∃ hw : 0 < t / 128, let w : Pos := ⟨t / 128, hw⟩
            ∀ xm : M, ∃ (m₂ : ℕ) (slots₂ : Fin m₂ ≃ Fin (R xm).packet.count),
            m₂ ≤ sheetsCap ∧
            (∀ z ∈ (R xm).packet.window, ‖(R xm).packet.templateRaw slots₂ z‖ ≤ M₀_raw) ∧
            (∀ z ∈ (R xm).packet.window, ∀ a : Fin m₂, ∀ u : E n, ‖u‖ = 1 →
              let pRaw := (R xm).packet.templateRaw slots₂ z a
              ∃ qIdx, γ / 2 ≤ inner ℝ (pRaw.2.1 (pRaw.1 qIdx)) u) ∧
            WeightedJetBound ord.J₂_root w (R xm).packet.window ((R xm).packet.templateRaw slots₂) slowFee₂_st ∧
            ∀ K_set ⊆ (R xm).packet.window, (R xm).packet.JointCoefficientPrice ord.J₂_root w K_set jointFee₂_st)) →
        PhysicalQuarticPacketSolve atlas centers eScale hsmallE chosen.block g Fout σ stage par.β state := by
  classical
  intro sheetsCap ord par
  let q := criticalDim n - n
  let j₀ := registeredMaterialTensor n
  let met := registeredStressCoordinateMetric n
  let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let dual := canonicalDualBasis n
  let arityCap := bank.momentArityBound
  let m₀ := stageNextGrade stage
  let depthₛ := nativeGridFeedbackDepth n stage
  let L_cnt := twoBandStageACountLoss n stage dv c_exp
  let freq : ℝ≥0 := ⟨freq_r, hfreq_r.le⟩
  have hDimS : Module.finrank ℝ (StressCoordinateModel n) = q + n := stressCoordinateModel_finrank_eq hpos
  obtain ⟨hE_Nquad, hE_Kneu, hE_S0, hE_Ncut0, hE_Q0, hE_S1, hE_Q1,
      hE_PZ, hE_PY, hE_PU, hE_L22, hE_L21, hE_L20, hE_H2, hE_H1, hE_H0⟩ :=
    mkStageATwoBandOrders_exponents.{uM, 0} n stage dv c_exp M floor cap_ang hfloor hcap_ang.le
      sheetsCap arityCap
  have hIrow0 : 0 ≤ K_reader_st := hKreaderPos.le
  have hSlow2NN : 0 ≤ slowFee₂_st := zero_le_one.trans hslow₂Ge1
  let jointFee₂_nn : ℝ := max jointFee₂_st 0
  have hJoint2NN : 0 ≤ jointFee₂_nn := le_max_right _ _
  let valueFee : ℝ := radialMaterialValueFee n (radius / 2) quote.gaussianValue
  have hValNN : 0 ≤ valueFee := by
    unfold valueFee radialMaterialValueFee
    have h1 := quote.gaussianPos.le
    have h2 : 0 ≤ radius / 2 := (half_pos hradius).le
    positivity
  let M₀_raw : ℝ := max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖ * quote.K₀) 1) + 1
  have hM0NN : 0 ≤ M₀_raw := by
    have : (1 : ℝ) ≤ max (‖met.symm.toContinuousLinearMap‖ * quote.K₀) 1 := le_max_right _ _
    have : (1 : ℝ) ≤ max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖ * quote.K₀) 1) :=
      this.trans (le_max_right _ _)
    dsimp only [M₀_raw]; linarith only [this]
  let cG : ℝ := α ^ 2
  let G₀ : ℝ := max L_an 1
  have hcG : 0 < cG := sq_pos_of_pos hα
  have hG₀ : 0 ≤ G₀ := zero_le_one.trans (le_max_right _ _)
  -- 1. Pre-state collar, `cbk` Stage-B/C conditioning & ratio bounds, and uniform sub-ball constants
  obtain ⟨rim⟩ := exists_materialPhaseCollar atlas geometry.window geometry.closed geometry.inside
  obtain ⟨B_gram, B_comp, hBgramPos, hBcompPos, hCbkCondB⟩ := hCbkCondB_fn K_reader_st hIrow0
  obtain ⟨M_minus, c_U, M_U, hMminusPos, hcUPos, hMUPos, hCbkRatB⟩ := hCbkRatB_fn K_reader_st hIrow0
  let B_res : ℕ := max (3 * ord.S_ord_0 + n) (3 * ord.S_ord_1 + n)
  have hBord : 0 < bank.ordinaryRatioBudget := bank.ordinaryRatioBudget_pos
  let hUnif := exists_uniform_sheet_subBall_constants n arityCap bank.ordinaryRatioBudget M_minus L_ratio B_res
    hBord hMminusPos hLrNN
  let c_sep_min := hUnif.choose
  let c_sep_max := hUnif.choose_spec.choose
  let c_sub_min := hUnif.choose_spec.choose_spec.choose
  let c_gap_min := hUnif.choose_spec.choose_spec.choose_spec.choose
  have hUnifSpec := hUnif.choose_spec.choose_spec.choose_spec.choose_spec
  have hcSepMinPos : 0 < c_sep_min := hUnifSpec.1
  have hcSubPos : 0 < c_sub_min := hUnifSpec.2.2.1
  have hcSubHalf : c_sub_min ≤ 1 / 2 := hUnifSpec.2.2.2.1
  have hcGapPos : 0 < c_gap_min := hUnifSpec.2.2.2.2.1
  -- 2. Pre-state Band-0 demand jet price & Band-0 / Band-1 single-band transport packs
  obtain ⟨B_dem0, hBdem0Pos, hStdDem⟩ :=
    stage_standard_demand_jet atlas hcut geometry stage (ord.J_neu_0 + ord.K_neu)
  have hCbkRatPack :
      ∀ (o : L) (room : cbk.rooms o true) (k : (cbk.template o true room).centers),
        let T := cbk.template o true room; let cell := T.cell k; let src := T.source k.val
        let Out := E q
        let nominal := fun q' : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
          (q', (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
                (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart o) j₀ w.1)) q',
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ «D» raw z_inv mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
                (fun _ _ => 1) Bf p_param (fun a x => (fields.2.1 a x).2) (chart o) j₀ w.1)) q'))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w', dist w' (nominal z_anc.val) ≤ radius / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (radius / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α' ∈ Icc (1 : ℝ) (1 + radius / 2),
              let pt := (w', cell.sectionPoint w' + scale • t)
              ∀ r' c' : Fin n, ‖(α' • cell.hessian pt) r' c'‖ ≤ M_H_mat) ∧
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
          ∀ w', dist w' (nominal z_anc.val) ≤ radius / 2 →
            (∃ R_inv : Out →L[ℝ] StressCoordinateModel n, w'.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ K_reader_st) →
            ∀ scale ∈ Icc (0 : ℝ) (radius / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α' ∈ Icc (1 : ℝ) (1 + radius / 2),
              let pt := (w', cell.sectionPoint w' + scale • t)
              let ξ := src.chart (1, cell.angle pt)
              let pair := nativePhysicalPair j₀ met eb w'.2.1 w'.2.2 ξ (cell.right pt) (cell.left pt)
              let G := α' • phaseRowGram pair.1 pair.2
              ∀ v : EuclideanSpace ℂ (Fin 2), c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ G *ᵥ (fun l => v l)).re) :=
    fun o room k => ⟨(hCbkRatA o room k).1, fun z_anc hz w' hw hinv scale hs t ht α' hα' =>
      (hCbkRatB o room k z_anc hz w' hw hinv scale hs t ht α').2.2.1⟩
  have hNgeo0 : max (max (max (ord.S_ord_0 + 2 + max (ord.J_neu_0 + ord.K_neu + 2)
      (max (ord.P_quad + 1 + ord.J_obs_0) (ord.J_obs_0 + ord.N_quad + n + 1)))
      (ord.Q_ord_0 + max (ord.J_neu_0 + ord.K_neu + 2)
        (max (ord.P_quad + 1 + ord.J_obs_0) (ord.J_obs_0 + ord.N_quad + n + 1))))
      (ord.S_ord_0 + ord.m_prim)) (ord.J_neu_0 + ord.K_neu + 2) ≤ ord.N_geo_0 := by
    have h1 := ord.hNgeo0_hist; have h2 := ord.hNgeo0_hom; have h3 := ord.hNgeo0_seg
    rw [ord.hQdata0_eq, ord.hQquad0_eq] at h1 h2; omega
  have hNgeo1 : max (max (max (ord.S_ord_1 + 2 + max (ord.J_neu_1 + ord.K_neu + 2)
      (max (ord.P_quad + 1 + ord.J_obs_1) (ord.J_obs_1 + ord.N_quad + n + 1)))
      (ord.Q_ord_1 + max (ord.J_neu_1 + ord.K_neu + 2)
        (max (ord.P_quad + 1 + ord.J_obs_1) (ord.J_obs_1 + ord.N_quad + n + 1))))
      (ord.S_ord_1 + ord.m_prim)) (ord.J_neu_1 + ord.K_neu + 2) ≤ ord.N_geo_1 := by
    have h1 := ord.hNgeo1_hist; have h2 := ord.hNgeo1_hom; have h3 := ord.hNgeo1_seg
    rw [ord.hQdata1_eq, ord.hQquad1_eq] at h1 h2; omega
  obtain ⟨C_mean_coeff_0, B_mean_hi_0, attCoeff_0, bandCap_0, hCmean0NN, hBandCap0Lt1, hAtt0Ge1, hBand0Pack⟩ :=
    exists_singleBand_transport_pack (q := q) false hDimS geometry cbk hradius bank hsmoothShape hsmoothJet
      j₀ dual eb stage dv sheetsCap arityCap slots ord.D_max hslots c_exp
      ord.K_neu ord.J_obs_0 ord.J_neu_0 ord.L.N_Y ord.m_prim ord.S_ord_0 ord.Q_ord_0
      ord.P_quad ord.N_quad ord.N_cut_0 ord.N_geo_0
      ord.hK_pos ord.hJobs0_le_neu ord.hJobs0_ord ord.hNY_le_Jobs0
      (by rw [← ord.hQquad0_eq]; exact ord.hQquad0_le_neu) ord.hQord0_lo hNgeo0
      hE_Nquad hE_Kneu rfl hE_S0 hE_Ncut0 hE_Q0
      cG G₀ G₀ R_row₂_st K_reader_st B_dem0 M₀_raw γ slowFee₂_st c_sub_min c_gap_min M_H_mat c_U
      hcG hG₀ hG₀ hRrow₂NN hIrow0 hBdem0Pos.le hM0NN hγ hSlow2NN hcSubPos hcSubHalf hcGapPos hMHpos hcUPos
      hCbkRatPack
  obtain ⟨C_mean_coeff_1, B_mean_hi_1, attCoeff_1, bandCap_1, hCmean1NN, hBandCap1Lt1, hAtt1Ge1, hBand1Pack⟩ :=
    exists_singleBand_transport_pack (q := q) true hDimS geometry cbk hradius bank hsmoothShape hsmoothJet
      j₀ dual eb stage dv sheetsCap arityCap slots ord.D_max hslots c_exp
      ord.K_neu ord.J_obs_1 ord.J_neu_1 0 ord.m_prim ord.S_ord_1 ord.Q_ord_1
      ord.P_quad ord.N_quad ord.N_cut_1 ord.N_geo_1
      ord.hK_pos ord.hJobs1_le_neu ord.hJobs1_ord (Nat.zero_le _)
      (by rw [← ord.hQquad1_eq]; exact ord.hQquad1_le_neu) ord.hQord1_lo hNgeo1
      hE_Nquad hE_Kneu rfl hE_S1 ord.hNcut1_eq hE_Q1
      cG G₀ G₀ R_row₂_st K_reader_st 1 M₀_raw γ slowFee₂_st c_sub_min c_gap_min M_H_mat c_U
      hcG hG₀ hG₀ hRrow₂NN hIrow0 zero_le_one hM0NN hγ hSlow2NN hcSubPos hcSubHalf hcGapPos hMHpos hcUPos
      hCbkRatPack
  -- 3. Pre-state W2 carrier oracle, enlarged-support germ oracle, Joint-LLL cap & spatial-Lip cap
  let cmp := original_charged_chart_displacement atlas geometry
  let A_cmp := cmp.choose_spec.2.choose
  have hA1 : 1 ≤ A_cmp := cmp.choose_spec.2.choose_spec.1
  let R_harm : ℝ≥0 := twoBandHarmCoeff n A_cmp
  let C_cell_0 : ℝ := (2 * A_cmp * (A_cmp + 1) + 2) * (R_harm : ℝ) + Real.sqrt (n : ℝ)
  let C_cell_1 : ℝ := (2 * A_cmp + 3) * Real.sqrt (n : ℝ)
  have hCcell0 : 0 ≤ C_cell_0 := by dsimp only [C_cell_0]; positivity
  have hCcell1 : 0 ≤ C_cell_1 := by dsimp only [C_cell_1]; positivity
  let C_hit : ℝ := max ((n : ℝ) + 1) (max C_cell_0 C_cell_1)
  have hChit0 : 0 ≤ C_hit := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨A_w2, hAw2, P₀_w2, hP0w2, gain_w2, hGainPos, entry_car, hEntryCarPos, hEntryCar1, hCarrierW2⟩ :=
    twoPartition_subBall_carrier_of_covers (qFrame := q) (atlas := atlas) (windows := geometry)
      (cbk := cbk) hradius bank dual eb ord.J_car stage ord.hJcar_pos par
      ⟨2, by norm_num⟩ ⟨α, hα⟩ L_an R_row₂_st K_reader_st valueFee jointFee₂_nn
      hValNN hJoint2NN hRrow₂NN hIrow0 C_cell_0 C_cell_1 hCcell0 hCcell1
  let cost_w2 := fun j_idx : ℕ => ∑ l : Fin q, materialTensorPullbackPrice j_idx A_w2 * (‖physicalNormalColumnRead j₀ l‖ * R_row₂_st)
  let T_w2 : ℝ := atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside ord.J_car
  let rates_W2 : MixedInverseRates :=
    measuredGridInverseRates ⟨α, hα⟩ L_an (cost_w2 ord.J_car) (1 + P₀_w2 * K_reader_st)
      (((ord.J_car.factorial : ℝ) * A_w2 ^ ord.J_car) * 2) (valueFee + 1) T_w2 ord.J_car
  let budget_W2 : MaterialGridKernelCosts := measuredGridKernelCosts (cost_w2 1) (valueFee + 1) T_w2 4
  let rawRates : Fin 3 → MixedInverseRates := fun _ => MaterialGridKernelCosts.rates eb rates_W2
  let kernels : Fin 3 → MaterialGridKernelCosts := fun _ => budget_W2
  obtain ⟨entry_germ, hEntryGermPos, hEntryGerm1, hGermW2⟩ :=
    twoPartition_enlarged_support_membership_of_span_entry atlas geometry par C_cell_0 C_cell_1 hCcell0 hCcell1
  let Btrans : ℝ := twoPartitionTransitionPrice atlas geometry
  have hBtrans1 : 1 ≤ Btrans := (twoPartitionTransitionPrice_spec atlas geometry).1
  obtain ⟨single_lll, pair_lll, hOpenAtGain⟩ := hOpenStrata Btrans gain_w2 hBtrans1 hGainPos.le
  let cmpNear := original_charged_chart_displacement_near atlas geometry
  let cmpA := cmpNear.choose_spec.2.choose
  have hCmpA1 : 1 ≤ cmpA := cmpNear.choose_spec.2.choose_spec.1
  let C_span : ℝ := twoPartitionEnlargedSpan n cmpA C_hit
  have hCspanNN : 0 ≤ C_span := by
    unfold C_span twoPartitionEnlargedSpan; positivity
  let r_sub : ℝ≥0 := ⟨(c_sub_min / 2) ^ ord.D_max * reserveSlot, by
    have : 0 < c_sub_min / 2 := half_pos hcSubPos; positivity⟩
  have hrSubPos : 0 < r_sub := by
    change 0 < (c_sub_min / 2) ^ ord.D_max * reserveSlot
    have : 0 < c_sub_min / 2 := half_pos hcSubPos; positivity
  let roomCap₀ := materialClusterRoomPrice (n := n) M L
  let roomBase₁ := Fintype.card L * physicalMaterialOverlap (n := n) M L
  obtain ⟨cap_lll, hCapLllLt1, hCapLll⟩ :=
    exists_twoPartition_subBall_jointLLL_cap n stage dv hpos c_exp ε₀ hε₀
      single_lll pair_lll r_sub hrSubPos C_span hCspanNN roomCap₀ roomBase₁ sheetsCap sheetsCap slots slots
  obtain ⟨cap_lip, hCapLipLe1, hCapLip⟩ :=
    exists_subBall_spatial_lip_cap n stage B_res (halfBetaFeedbackPar par)
      radius c_sep_min L_ratio R_row₂_st hradius hcSepMinPos hLrNN hRrow₂NN
  obtain ⟨cap_geom, hCapGeomLt1, hCapGeom⟩ :=
    stage_geom_caps n stage dv c_exp atlas.radius radius c_sep_max atlas.radius_pos hradius
  -- 4. Acyclic post-Band-0/Band-1 book constants & 3-stage Weighted-Hermite master cap
  let C_cnt : ℝ≥0 := max (transportOccCountCoeff (n := n) M L sheetsCap slots)
    (band0EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA1) sheetsCap slots +
     band1EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA1) sheetsCap slots)
  let C_mean0 : ℝ≥0 := (max C_mean_coeff_0 C_mean_coeff_1).toNNReal
  let C_prim : ℝ≥0 := (attCoeff_0 ord.L.order₀ ord.L.P_U).toNNReal
  let C_P : ℝ≥0 := (attCoeff_1 ord.L.order₁ ord.L.P_Z).toNNReal
  let C_M : ℝ≥0 := 1
  let rawCost₀ : NativeGridSeedCosts := twoTierBaseCost n stage m₀ 1 1 L_cnt C_mean0 1 le_rfl
  let C_P1_val : ℝ := max (attCoeff_0 ord.L.N_U ord.L.P_U)
    (max (attCoeff_0 ord.L.L₂_stage0 (twoBandStageAReqMoment.{uM, 0} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang.le 0 ord.L.grade_hi₀ ord.L.P_Y))
         (attCoeff_0 ord.L.L₂_stage1 (twoBandStageAReqMoment.{uM, 0} n stage M (StressCoordinateModel n) par floor cap_ang hfloor hcap_ang.le 1 ord.L.grade_hi₁ ord.L.P_Z)))
  let P₁_hi : ForcingSeedRate := twoBandPrimaryHiRate n stage L_cnt C_P1_val.toNNReal
  let meanRate₀_hi : ForcingSeedRate := twoBandStage0MeanHiRate B_mean_hi_0
  let P_P0_hi : ForcingSeedRate := twoBandPrimaryHiRate n stage L_cnt (attCoeff_1 ord.L.N_P ord.L.P_Z).toNNReal
  let fraction : Pos := ⟨1 / 4, by norm_num⟩
  obtain ⟨K_slow_0, K_slow_1, _K_slow_2, masterCap, hMasterLt1, hMasterLeAtten, hStageCAll⟩ :=
    exists_threeStage_weighted_solves_and_caps.{uM, uL, 0, uL} (q := q)
      j₀ dual eb atlas geometry stage dv c_exp hc1 rawRates kernels
      C_prim C_cnt C_mean0 C_P C_M (rawCost₀.meanError 0) fraction 1 le_rfl
      ord.J₂_Tunit ord.L.L₂_stage2 ord.L.N_Y ord.L.N_Z ord.L.P_U ord.L.P_Y ord.L.P_Z
      (by rw [← ord.hL_J2]; exact ord.L.hJ₂Z) ord.L.hL₂Z
      (by rw [← ord.L.hdepth]; exact ord.L.hNZY)
      ord.L.hPZY ord.L.hPYU
      ord.L.grade_hi₀ ord.L.grade_hi₁ ord.L.grade₂
      (by rw [← ord.L.hm₀, ← ord.L.hdepth, ← ord.L.hgrade₀]; exact ord.L.hgrade₀_le)
      (by rw [← ord.L.hm₀, ← ord.L.hdepth, ← ord.L.hgrade₁]; exact ord.L.hgrade₁_le)
      (by rw [← ord.L.hm₀, ← ord.L.hdepth, ← ord.L.hgrade₂])
      P₁_hi meanRate₀_hi P_P0_hi
      (twoBandPrimaryHiRate_loss_le n stage C_prim C_cnt L_cnt C_mean0 _ 1 le_rfl)
      rfl
      (twoBandPrimaryHiRate_loss_le n stage C_prim C_cnt L_cnt C_mean0 _ 1 le_rfl)
      zero_le_one zero_le_one
      floor cap_ang R_row₂_st K_reader_st freq Bβ cG G₀ B_gram B_comp B_left
      hfloor hcap_ang.le hRrow₂NN hIrow0 hBβ.le hcG hG₀ hBgramPos.le hBcompPos.le hBleft.le
      0 0 0 0
  -- 5. Intersect ALL pre-state caps into ONE `stageCap < 1`
  let capVal : ℝ := min (bandCap_0 : ℝ) (min (bandCap_1 : ℝ) (min entry_car (min entry_germ
    (min (cap_lll : ℝ) (min (cap_lip : ℝ) (min (cap_geom : ℝ) (masterCap : ℝ)))))))
  have hCapPos : 0 < capVal :=
    lt_min bandCap_0.property (lt_min bandCap_1.property (lt_min hEntryCarPos (lt_min hEntryGermPos
      (lt_min cap_lll.property (lt_min cap_lip.property (lt_min cap_geom.property masterCap.property))))))
  have hCapLt1 : capVal < 1 := (min_le_left _ _).trans_lt hBandCap0Lt1
  refine ⟨⟨capVal, hCapPos⟩, hCapLt1, ?_⟩
  -- 6. Reached-state execution
  intro centers Fout hsmoothFout eScale hsmallE μ hμ hμ1 own state σ t t_big d₀ M₀_raw'
    hStd hAmpStage hWidthFit hRoomsAt
  have hAmpB0 : state.amplitude ≤ (bandCap_0 : ℝ) := hAmpStage.trans (min_le_left _ _)
  have hAmpB1 : state.amplitude ≤ (bandCap_1 : ℝ) := hAmpStage.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hAmpCar : state.amplitude ≤ entry_car := hAmpStage.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hAmpGerm : state.amplitude ≤ entry_germ := hAmpStage.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hAmpLll : state.amplitude ≤ (cap_lll : ℝ) := hAmpStage.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hAmpLip : state.amplitude ≤ (cap_lip : ℝ) := hAmpStage.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hAmpGeom : state.amplitude ≤ (cap_geom : ℝ) := hAmpStage.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
  have hAmpMaster : state.amplitude ≤ (masterCap : ℝ) := hAmpStage.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
  have hAmp1 : state.amplitude ≤ 1 := hAmpStage.trans hCapLt1.le
  -- Dummy initial `windows` & `site` (remember `site.withMaterialPhases` replaces phase/wave anyway!)
  let ph0 : L → Reg → E n → ℝ := fun _ _ _ => 0
  let wv0 : L → Reg → ℝ := fun _ _ => 1
  let windows : FeedbackMaterialWindows atlas Reg := ⟨geometry, ph0, wv0⟩
  let site := reachedMixedPhysicalSite atlas chosen centers eScale hsmallE g Fout hsmoothFout μ hμ hμ1 stage par state windows
  obtain ⟨R, hRadR, h256, ⟨hActObs, hObsWin⟩, hFirstAll, hRowGeomAll, hCntLeAll, hTraceAll, hCutEarlyAll, hwPos, hRawAll⟩ :=
    hRoomsAt ph0 wv0
  have hFirst : FirstArrayOrderAt atlas centers eScale chosen.block g Fout μ L_an α guard stage
      (ord.J₂_root + 514) state := hFirstAll hMne.some
  let w₀ : Pos := ⟨33 * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128, by
    have := Real.rpow_pos_of_pos state.positive (blockExponent stage / 2 - blockExponent stage / 640); positivity⟩
  let d₁ : Pos := ⟨Real.sqrt (state.amplitude ^ (blockExponent stage + 2 * par.β)),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
  let step₀ : Pos := ⟨(d₀ : ℝ) * state.amplitude ^ par.β,
    mul_pos d₀.property (Real.rpow_pos_of_pos state.positive _)⟩
  let step₁ : Pos := ⟨(d₁ : ℝ) * state.amplitude ^ par.β,
    mul_pos d₁.property (Real.rpow_pos_of_pos state.positive _)⟩
  let w_big : Pos := ⟨2 * t_big, by
    dsimp only [t_big]; have := Real.rpow_pos_of_pos state.positive (blockExponent stage / 2 - blockExponent stage / 512); positivity⟩
  have hw₀T : (w₀ : ℝ) = t / 128 := by dsimp only [w₀, t]; ring
  have hGeom := hCapGeom state.amplitude state.positive hAmpGeom
  have hLll := hCapLll state.amplitude state.positive hAmpLll
  have hLip := hCapLip state.amplitude state.positive hAmpLip
  -- 6A. Build `R_shrunk`, `trace₁`, `E₀`, `E₁`
  obtain ⟨trace₁, E₀, E₁, hW₀, hB₀, hCov₀, hW₁, hB₁, hCov₁, hCoarseWin₁,
      hBall8Win₀, hBall8Win₁, hLatWin₀, hLatWin₁, hAdm₀, hAdm₁⟩ :=
    stage_twoBand_room_partitions hradius bank par R hTraceAll w₀ d₀ step₀ step₁ hw₀T rfl
      hRadR h256 (fun xm => (hRowGeomAll xm).1) (fun xm => (hRowGeomAll xm).2.1) hObsWin
      hGeom.1 hGeom.2.1 hGeom.2.2.1 hGeom.2.2.2.2.2.1 hGeom.2.2.2.2.2.2.1 hGeom.2.2.2.2.2.2.2.1
  let R₁ := fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
    (by positivity) (by linarith only [h256 xm, d₀.property])
  -- 6B. Extract per-room angular arities & `RadialMomentStrata`
  obtain ⟨arity₀, shape₀, hArityLe₀, hStrata₀, _⟩ :=
    exists_radial_moment_strata_for_rooms (twoPartitionHalfRadius cbk hradius) bank E₀
      ord.P_quad slots reserveSlot velocitySlot hCntLeAll hTraceAll hstrata_st
  obtain ⟨arity₁, shape₁, hArityLe₁, hStrata₁, _⟩ :=
    exists_radial_moment_strata_for_rooms (twoPartitionHalfRadius cbk hradius) bank E₁
      ord.P_quad slots reserveSlot velocitySlot hCntLeAll trace₁ hstrata_st
  have hCntPos₀ (i : ↥E₀.labels) : 0 < (R i.val).packet.count :=
    (R i.val).packet.positiveCount
  have hCntPos₁ (j : ↥E₁.labels) : 0 < (R₁ j.val).packet.count :=
    (R j.val).packet.positiveCount
  -- 6C. First-array `site.G` bounds at both `w₀` and `d₀`
  have hw₀Fit : (w₀ : ℝ) ≤ state.width * state.amplitude ^ (chosen.block stage).ε := by
    rw [hw₀T]; exact hWidthFit.1
  have hd₀Fit : (d₀ : ℝ) ≤ state.width * state.amplitude ^ (chosen.block stage).ε :=
    hGeom.2.2.1.trans hw₀Fit
  have hG0Bds := stage_firstArray_G_bounds hsmallE hsmoothFout hμ hμ1 hα hFirst ph0 wv0
    (m := ord.J₂_root) (by omega) w₀ hGeom.1 hw₀Fit
  have hG1Bds := stage_firstArray_G_bounds hsmallE hsmoothFout hμ hμ1 hα hFirst ph0 wv0
    (m := ord.J₂_root) (by omega) d₀ hGeom.2.1 hd₀Fit
  have hRowJetAll (xm : M) :
      WeightedJetBound ord.J₂_root w_big (closedBall (R xm).center (w_big : ℝ)) (R xm).normal.row R_row₂_st ∧
      WeightedJetBound ord.J₂_root w_big (closedBall (R xm).center (w_big : ℝ)) (fderiv ℝ (R xm).normal.row) R_row₂_st ∧
      WeightedJetBound ord.J₂_root w_big (closedBall (R xm).center (w_big : ℝ)) (R xm).normal.frame 2 := by
    obtain ⟨_, h2tb, hR1, hR2, hR3⟩ := (hRowGeomAll xm).2.2
    exact ⟨hR1, hR2, hR3⟩
  have hBall8InWbig₀ (i : ↥E₀.labels) : ball (R i.val).center (8 * (w₀ : ℝ)) ⊆ closedBall (R i.val).center (w_big : ℝ) := by
    refine ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)
    have hTle : t ≤ 2 * t_big := hLip.2.1
    change 8 * (w₀ : ℝ) ≤ 2 * t_big
    linarith only [hw₀T, hTle, w₀.property]
  have hBall8InWbig₁ (j : ↥E₁.labels) : ball (R₁ j.val).center (8 * (d₀ : ℝ)) ⊆ closedBall (R₁ j.val).center (w_big : ℝ) := by
    refine (ball_subset_ball (by linarith only [hGeom.2.2.1])).trans ?_
    change ball (R j.val).center (8 * (w₀ : ℝ)) ⊆ closedBall (R j.val).center (w_big : ℝ)
    refine ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)
    have hTle : t ≤ 2 * t_big := hLip.2.1
    change 8 * (w₀ : ℝ) ≤ 2 * t_big
    linarith only [hw₀T, hTle, w₀.property]
  -- 6D. Specialized Joint-LLL & W2 carrier+germ oracles for `elect_twoBand_subBall_rules_and_carriers`
  let halo : ℝ := C_span * state.amplitude ^ (blockExponent stage / 2 - par.β)
  have hHaloNN : 0 ≤ halo := mul_nonneg hCspanNN (Real.rpow_nonneg state.positive.le _)
  let R_hit : ℝ := C_hit * state.amplitude ^ (blockExponent stage / 2 - par.β)
  let origin : L → E n := fun _ => 0
  let O_cell : L → (Fin n → ℤ) → Set (E n) := fun o idx => twoPartitionEnlargedWindow site origin d₀ o idx R_hit
  let c_cell : L → (Fin n → ℤ) → E n := fun o idx => nativeGridCenter (origin o) d₀ idx
  let r_cell : ℝ := materialGridRadius n d₀
  have hrCellNN : 0 ≤ r_cell := by unfold r_cell materialGridRadius; positivity
  let Live : L → (Fin n → ℤ) → Prop := fun o idx =>
    (physicalGridSourceBody atlas site.center site.scale origin d₀ o idx).Nonempty
  have hW0WidthGe8 (i : ↥E₀.labels) : 8 * (w₀ : ℝ) ≤ E₀.width i.val := by
    rw [congrFun hW₀ i.val, hRadR i.val, hw₀T]; linarith only [w₀.property, hw₀T]
  have hW0WidthLe16 (x : M) : E₀.width x ≤ 16 * (w₀ : ℝ) := by
    rw [congrFun hW₀ x, hRadR x, hw₀T]; linarith only [w₀.property, hw₀T]
  have hW1WidthLe16 (x : M) : E₁.width x ≤ 16 * (d₀ : ℝ) := by
    rw [congrFun hW₁ x]; change (32 * (d₀ : ℝ)) / 2 ≤ 16 * (d₀ : ℝ); linarith only [d₀.property]
  have hW1WidthGe4 (j : ↥E₁.labels) : 4 * (d₀ : ℝ) ≤ E₁.width j.val := by
    rw [congrFun hW₁ j.val]; change 4 * (d₀ : ℝ) ≤ (32 * (d₀ : ℝ)) / 2; linarith only [d₀.property]
  have hGradeStage : (chosen.block stage).grade = Checks.outputGrade (blockExponent stage) := (hobs.prices stage).1
  have hGradeNext : (chosen.block (stage + 1)).grade = m₀ := (hobs.prices (stage + 1)).1
  have hEpsStage : (chosen.block stage).ε = blockExponent stage / 2048 := (hobs.prices stage).2.1
  have hExpSite : site.exponent = blockExponent stage + 2 * par.β := rfl
  have hExp16 : site.exponent ≤ 1 / 16 := by
    have h1 := blockExponent_le stage
    have h2 := par.fine_width
    change blockExponent stage + 2 * par.β ≤ 1 / 16
    linarith only [h1, h2]
  -- Run `elect_twoBand_subBall_rules_and_carriers`
  obtain ⟨t₀, t₁, node₀, node₁, pack₀, pack₁, pack_def₀, pack_def₁, hPos₀, hPos₁, src₀, src₁,
      hSubGap₀, hSubGap₁, hPull₀, hPull₁, hRegMeta₀, hRegMeta₁, hCarTransferRaw, hKeyWit_L, hKeyWit_both⟩ :=
    elect_twoBand_subBall_rules_and_carriers (q := q) hMne cbk hradius bank dual eb (site := site) rim
      rates_W2 budget_W2 ord.J_car stage par (materialCenterReserve state.amplitude par.detLoss 1)
      hsmallE hExpSite R E₀ hTraceAll R₁ E₁ trace₁
      sheetsCap arityCap ord.P_quad slots sheetsCap ord.P_quad slots hslots hslots
      arity₀ shape₀ arity₁ shape₁ hCntPos₀ hCntPos₁
      (fun i => hCntLeAll i.val) (fun j => hCntLeAll j.val) hArityLe₀ hArityLe₁
      reserveSlot reserveSlot hResPos hResPos hStrata₀ hStrata₁
      (freq := freq) (ord := ord.J₂_root) (B_res := B_res)
      hLrNN hMminusPos hBord hcG w₀ d₀ w_big step₀ step₁ (t_row := t) (R_row₂ := R_row₂_st)
      rfl rfl hGeom.2.2.1 hGeom.2.2.2.1 (by rw [hw₀T]; linarith only [w₀.property, hw₀T])
      hB₀ (fun i => by linarith only [hW0WidthGe8 i, w₀.property])
      hB₁ hW1WidthGe4 hCoarseWin₁ hBall8Win₀ hBall8Win₁
      (fun i => by rw [congrFun hW₀ i.val, hRadR i.val, hw₀T]; linarith only [hGeom.2.2.2.2.2.2.1, hw₀T])
      (fun j => by rw [congrFun hW₁ j.val]; change Real.sqrt (n : ℝ) * (step₁ : ℝ) ≤ (32 * (d₀ : ℝ)) / 2; linarith only [hGeom.2.2.2.2.2.2.2.1])
      hLatWin₀ hLatWin₁
      (fun i => (hCutEarlyAll i.val).1) (fun j => (hCutEarlyAll j.val).1)
      quote.λ valueFee quote.λ valueFee quote.lambdaPos quote.lambdaPos
      (fun i => (hCutEarlyAll i.val).2) (fun j => (hCutEarlyAll j.val).2)
      hAdm₀ hAdm₁
      (fun xm => (hRowGeomAll xm).2.2.1) (fun xm => (hRowGeomAll xm).2.2.1)
      (fun i => ⟨weightedJetBound_mono_order_set (by have := ord.hJ2root_pos; omega) (hBall8InWbig₀ i) (hRowJetAll i.val).1,
        weightedJetBound_mono_order_set (by have := ord.hJ2root_pos; omega) (hBall8InWbig₀ i) (hRowJetAll i.val).2.1⟩)
      (fun j => ⟨weightedJetBound_mono_order_set (by have := ord.hJ2root_pos; omega) (hBall8InWbig₁ j) (hRowJetAll j.val).1,
        weightedJetBound_mono_order_set (by have := ord.hJ2root_pos; omega) (hBall8InWbig₁ j) (hRowJetAll j.val).2.1⟩)
      (fun xm => (hRowGeomAll xm).2.1) (fun xm => (hRowGeomAll xm).2.1)
      hG0Bds.1 hG0Bds.2.1 hCbkRatA hCbkRatB hCbkCondA hCbkCondB
      hGeom.2.2.2.2.2.2.2.2
      (by
        have hL := hLip.2.2.1
        have hW8 : (8 * (w₀ : ℝ)) / (w_big : ℝ) ≤ t / (2 * t_big) := by
          change (8 * (w₀ : ℝ)) / (2 * t_big) ≤ t / (2 * t_big)
          exact div_le_div_of_nonneg_right (by linarith only [hw₀T, w₀.property]) w_big.property.le
        have hEq : (L_ratio * (R_row₂_st / (w_big : ℝ))) * (8 * (w₀ : ℝ)) =
            L_ratio * R_row₂_st * ((8 * (w₀ : ℝ)) / (w_big : ℝ)) := by ring
        rw [hEq]
        exact (mul_le_mul_of_nonneg_left hW8 (mul_nonneg hLrNN hRrow₂NN)).trans hL)
      (by
        have hL := hLip.2.2.1
        have hW8 : (8 * (d₀ : ℝ)) / (w_big : ℝ) ≤ t / (2 * t_big) := by
          change (8 * (d₀ : ℝ)) / (2 * t_big) ≤ t / (2 * t_big)
          exact div_le_div_of_nonneg_right (by linarith only [hGeom.2.2.1, hw₀T, w₀.property]) w_big.property.le
        have hEq : (L_ratio * (R_row₂_st / (w_big : ℝ))) * (8 * (d₀ : ℝ)) =
            L_ratio * R_row₂_st * ((8 * (d₀ : ℝ)) / (w_big : ℝ)) := by ring
        rw [hEq]
        exact (mul_le_mul_of_nonneg_left hW8 (mul_nonneg hLrNN hRrow₂NN)).trans hL)
      gain_w2 halo hHaloNN
      -- `hOpenStrataElect`
      (by
        intro U₀ U₁ hU₀ hU₁
        let resH : ℝ≥0 := ⟨(r_sub : ℝ) * state.amplitude ^ (par.β / 4),
          mul_nonneg r_sub.property (Real.rpow_nonneg state.positive.le _)⟩
        have hResHPos : 0 < resH := by
          change 0 < (r_sub : ℝ) * state.amplitude ^ (par.β / 4)
          exact mul_pos (NNReal.coe_pos.mpr hrSubPos) (Real.rpow_pos_of_pos state.positive _)
        exact hOpenAtGain par (site := site) hLll.1 own own R E₀ hTraceAll R₁ E₁ trace₁
          (w₀ : ℝ) hB₀ hW0WidthLe16 (d₀ : ℝ) hB₁ hW1WidthLe16 step₀ step₁
          slots resH slots resH hResHPos hResHPos
          (fun i => hCntLeAll i.val) (fun j => hCntLeAll j.val)
          arity₀ shape₀ arity₁ shape₁ hArityLe₀ hArityLe₁ U₀ U₁ hU₀ hU₁
          halo hHaloNN hLll.2.1 (by simpa only [min_self] using hLll.2.2)
          (fun a k => twoPartitionCoordPullback site (Sum.elim (fun a => own a.1.val) (fun b => own b.1.val) a)
            (Sum.elim (fun a => own a.1.val) (fun b => own b.1.val) k)
            (Sum.elim (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
              (fun b => physicalLatticeSite (step₁ : ℝ) b.2.1.2.val) a))
          (Sum.elim (fun _ => false) (fun _ => true)))
      -- `hW2CarrierAndGerm`
      (fun _ _ => 0) (fun _ => 1) O_cell c_cell r_cell hrCellNN Live
      (by
        intro node₀' weight₀' hpos₀' htot₀' node₁' weight₁' hpos₁' htot₁' hAvoid'
          src₀' src₁' hSrc₁' cover₀' cover₁' hLay₀' hLay₁' hBod₀' hBod₁' hCtr₀' hCtr₁' o idx hLive
        have hCar := hCarrierW2 centers eScale hsmallE chosen.block g Fout hsmoothFout μ guard hμ hμ1 state
          ⟨hFirst.1, fun i z hz j hj2 hj => hFirst.2 i z hz j hj2 (hj.trans (by have := ord.hJcar_le_J2; omega))⟩
          hStd hEpsStage hAmpCar ph0 wv0 ((radius / 2) * state.amplitude ^ (par.β / 2)) own own
          R E₀ hTraceAll R₁ E₁ trace₁ 0 0 slots hslots 0 0 0 slots hslots 0 step₀ step₁ w₀ d₀ rfl hGeom.2.2.1
          hB₀ hW0WidthGe8 hB₁ hCoarseWin₁ quote.λ quote.λ
          (fun i => (hCutEarlyAll i.val).2) (fun j => (hCutEarlyAll j.val).2)
          (fun i Z hZ => jointCoefficientPrice_mono_fee (R i.val).packet (le_max_left _ _)
            (jointCoefficientPrice_mono_order_scale (R i.val).packet ord.hJ2root_pos (le_of_eq hw₀T)
              ((hRawAll i.val).choose_spec.choose_spec.2.2.2.2.2 Z hZ)))
          (fun j Z hZ => jointCoefficientPrice_mono_fee (R j.val).packet (le_max_left _ _)
            (jointCoefficientPrice_mono_order_scale (R j.val).packet ord.hJ2root_pos (le_of_eq hw₀T)
              ((hRawAll j.val).choose_spec.choose_spec.2.2.2.2.2 Z hZ)))
          (fun i => purchasedNormalRowBounds_mono ord.hJcar_le_J2 (by rw [hw₀T]; linarith only [w₀.property, hw₀T]) (hRowGeomAll i.val).2.2.1)
          (fun j => purchasedNormalRowBounds_mono ord.hJcar_le_J2 (by rw [hw₀T]; linarith only [w₀.property, hw₀T]) (hRowGeomAll j.val).2.2.1)
          hpartCarry arity₀ shape₀ arity₁ shape₁
          node₀' weight₀' hpos₀' htot₀' node₁' weight₁' hpos₁' htot₁' hAvoid'
          (fun _ _ => 0) (fun _ => 1) src₀' src₁' hSrc₁' cover₀' cover₁' hLay₀' hLay₁' hBod₀' hBod₁'
          hCtr₀' hCtr₁' origin o idx hLive hGeom.2.2.2.2.1
        have hΔEq : state.amplitude ^ par.detLoss / ((⟨2, by norm_num⟩ : Pos) : ℝ) =
            materialCenterReserve state.amplitude par.detLoss 1 := by
          unfold materialCenterReserve; ring
        have hGerm := hGermW2 (site := site) cmpNear.choose_spec.2.choose_spec.2 hsmallE hAmpGerm
          R E₀ R₁ E₁ src₀' (E₀.chargedGridPhaseData R 0 step₀ (d₀ : ℝ) _) _
          src₁' (E₁.chargedGridPhaseData R₁ 0 step₁ (d₁ : ℝ) _) _
          w₀ d₀ rfl hGeom.2.2.1 hB₀ hW0WidthGe8 hB₁ hCoarseWin₁ hSrc₁'
          (fun _ _ => 0) _ cover₀' hLay₀' (fun _ => rfl) cover₁' hLay₁' (fun _ => rfl)
          hpartCarry origin o idx hLive hGeom.2.2.2.2.1
        refine ⟨fun m hm hMass hCard => ?_, fun m hm l hl z hz => ?_⟩
        · have hC := hCar m hm hMass hCard
          rw [hΔEq] at hC
          exact hC
        · obtain ⟨hTgt, hCase⟩ := hGerm m hm l hl z hz
          refine ⟨hTgt, hCase.imp (fun ⟨u, hlEq, _, hWin, _, _, hEq⟩ => ⟨u, hlEq, hWin, hEq⟩)
            (fun ⟨k, hlEq, _, hWin, _, hEq⟩ => ⟨k, hlEq, hWin, hEq⟩)⟩)
  -- Local register abbreviations matching `elect_twoBand_subBall_rules_and_carriers`
  let index₀ := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R i step₀)).symm
  let index₁ := fun i : ↥E₁.labels => (Fintype.equivFin (E₁.chargedGridIndex R₁ i step₁)).symm
  let atoms₀ := fun i l => E₀.radialSiteMomentAtoms R 0 i (arity₀ i) (shape₀ i) (pack₀ ⟨i, index₀ i l⟩)
  let atoms₁ := fun i l => E₁.radialSiteMomentAtoms R₁ 0 i (arity₁ i) (shape₁ i) (pack₁ ⟨i, index₁ i l⟩)
  let lay₀ := Σ q' : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))), Fin 1 × Fin slots
  let lay₁ := Σ q' : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))), Fin 1 × Fin slots
  let room₀ := fun u : Fin (Fintype.card lay₀) => ((Fintype.equivFin lay₀).symm u).1.1
  let room₁ := fun v : Fin (Fintype.card lay₁) => ((Fintype.equivFin lay₁).symm v).1.1
  let pick₀ := fun u : Fin (Fintype.card lay₀) => index₀ (room₀ u) ((Fintype.equivFin lay₀).symm u).1.2
  let pick₁ := fun v : Fin (Fintype.card lay₁) => index₁ (room₁ v) ((Fintype.equivFin lay₁).symm v).1.2
  let φ_L : Reg → M → ℝ := fun k => rimAffineOfMat rim (src₀ (idxClamp hPos₀ (Sum.elim id id k)))
  let tune_L : Reg → ℝ := fun _ => (d₀ : ℝ) ^ 2
  let keyOwner_L : Reg → L := fun k => own (room₀ (idxClamp hPos₀ (Sum.elim id id k))).val
  let keyCenter_L : Reg → E n := fun k => physicalLatticeSite (step₀ : ℝ) (pick₀ (idxClamp hPos₀ (Sum.elim id id k))).2.val
  let keyScale_L : Reg → Pos := fun _ => d₀
  let φ_R : Reg → M → ℝ := fun k => rimAffineOfMat rim (src₁ (idxClamp hPos₁ (Sum.elim id id k)))
  let tune_R : Reg → ℝ := fun _ => (d₁ : ℝ) ^ 2
  let keyOwner_R : Reg → L := fun k => own (room₁ (idxClamp hPos₁ (Sum.elim id id k))).val
  let keyCenter_R : Reg → E n := fun k => physicalLatticeSite (step₁ : ℝ) (pick₁ (idxClamp hPos₁ (Sum.elim id id k))).2.val
  let keyScale_R : Reg → Pos := fun _ => d₁
  let φ_both := mergeLeftRightPhases φ_L φ_R
  let tune_both := mergeLeftRightWaves tune_L tune_R
  let keyOwner_both := mergeLeftRightKeys keyOwner_L keyOwner_R
  let keyCenter_both := mergeLeftRightKeys keyCenter_L keyCenter_R
  let keyScale_both := mergeLeftRightKeys keyScale_L keyScale_R
  have hTuneLEq (k : Reg) : tune_L k = state.amplitude ^ blockExponent stage := by
    change (Real.sqrt (state.amplitude ^ blockExponent stage)) ^ 2 = _
    exact Real.sq_sqrt (Real.rpow_nonneg state.positive.le _)
  -- Common `cost₁` / `K₁p` abbreviations matching `assemble_twoBand_physicalQuarticPacketSolve`
  let cost₁ := twoTierBaseCost n stage m₀ C_prim C_cnt L_cnt C_mean0 1 le_rfl
  let fixed₀_hi := prestateHarmonicFixedOfOrder ord.L.grade_hi₀ freq K_slow_0
  let fixed₁_hi := prestateHarmonicFixedOfOrder ord.L.grade_hi₁ freq K_slow_1
  let pricesOf := fun K : NativeGridSeedCosts =>
    K.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m₀
  let bookOf := fun K : NativeGridSeedCosts =>
    prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual eb m₀ depthₛ
      (fun t => (rawRates t).buffered) (pricesOf K) (nativeGridCountRate L n)
  let extra₀ := (pricesOf cost₁).chart 0 *
    ((enlargedHistoryCellRate L n R_harm (pricesOf cost₁).primaryCount).times
      (historyFineSingleRate (((bookOf cost₁).1 0).positiveRate)
        (quarticFeedbackBase m₀ depthₛ 0) fixed₀_hi twoBandDrivenGrowth)).coefficient
  let middle₁ := historyFineReturnBook cost₁ 0 extra₀
  let extra₁ := (pricesOf middle₁).chart 1 *
    ((enlargedHistoryCellRate L n R_harm (pricesOf middle₁).primaryCount).times
      (historyFineSingleRate (((bookOf middle₁).1 1).positiveRate)
        (quarticFeedbackBase m₀ depthₛ 1) fixed₁_hi twoBandDrivenGrowth)).coefficient
  let K₁p := twoTierCost₁Padded (q := q) j₀ dual eb atlas geometry stage m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hLossCovLe : (((((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ : ℝ≥0) : ℝ)) ≤
      (cost₁.primary.loss : ℝ) * (par.β + par.η) := by
    have h2n : ((n : ℝ≥0) * 2 : ℝ≥0) ≤ L_cnt := by
      rw [mul_comm]; exact twoBandStageACountLoss_ge_two_n n stage dv c_exp
    have h2nP : ((n : ℝ≥0) * 2 : ℝ≥0) ≤ cost₁.primary.loss := h2n.trans (le_add_of_nonneg_right bot_le)
    have hR : (((n : ℝ≥0) * 2 : ℝ≥0) : ℝ) ≤ (cost₁.primary.loss : ℝ) := by exact_mod_cast h2nP
    calc
      ((((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ : ℝ≥0) : ℝ)
          = (((n : ℝ≥0) * 2 : ℝ≥0) : ℝ) * par.β := by rw [NNReal.coe_mul]; rfl
      _ ≤ (cost₁.primary.loss : ℝ) * (par.β + par.η) :=
          mul_le_mul hR (le_add_of_nonneg_right par.eta_pos.le) par.beta_pos.le cost₁.primary.loss.property
  -- 6E. Execute Band 0 (`isBand1 = false`) on `site` with `T_dem = site.demand` and `rawCost = K₁p`
  have hDem0All := hStdDem centers eScale hsmallE chosen.block hGradeStage g Fout hsmoothFout μ hμ hμ1 par state hStd ph0 wv0 w₀ hw₀Fit hWidthFit.2
  have hRawEx0 (i : ↥E₀.labels) := hRawAll i.val
  choose m₂_0 slots₂_0 _hm2Le0 hRawNorm0 hRawCone0 hRawJet0 _hJoint0 using hRawEx0
  obtain ⟨U, coverU, md₀_raw, emb₀, hEmb₀Inj, hUmean, _hUimSm, hUmeta, hCovUcntEq, hCovUlossEq,
      hKeySuppU, hUprice0, _hUmarg0, _hMd0Val, hMean0_hi, hUattAll⟩ :=
    hBand0Pack site rim rfl rfl hsmallE hμ hμ1 hExpSite hAmpB0 φ_L tune_L rawRates K₁p
      (by norm_num [K₁p, twoTierCost₁Padded, cost₁, twoTierBaseCost])
      (by norm_num [K₁p, twoTierCost₁Padded, cost₁, twoTierBaseCost])
      (by
        change C_mean_coeff_0 ≤ ((C_mean0 : ℝ≥0) : ℝ)
        exact (le_max_left C_mean_coeff_0 C_mean_coeff_1).trans (Real.le_coe_toNNReal _))
      site.demand emptyMixedWeight emptyMixedWeight R E₀ (fun i => hTraceAll i.val)
      arity₀ shape₀ hCntPos₀ (fun i => hCntLeAll i.val) hArityLe₀
      (fun i => radialMomentAmbient_finrank_le (arity₀ i) (hCntLeAll i.val) (hArityLe₀ i))
      hB₀ hW0WidthLe16 (fun i => by linarith only [hW0WidthGe8 i, w₀.property]) hCov₀
      (fun i => (hRowGeomAll i.val).1) (fun i => (hRowGeomAll i.val).2.1) hObsWin
      (fun i => purchasedNormalRowBounds_mono ord.hNgeo0_le_J2 le_rfl (hRowGeomAll i.val).2.2.1)
      (fun i => ⟨weightedJetBound_le_order ord.hNgeo0_le_J2 (hRowJetAll i.val).1,
        weightedJetBound_le_order ord.hNgeo0_le_J2 (hRowJetAll i.val).2.1,
        weightedJetBound_le_order ord.hNgeo0_le_J2 (hRowJetAll i.val).2.2⟩)
      hG0Bds.1 (fun o m hm z hz => hG0Bds.2.1 o m (hm.trans ord.hNgeo0_le_J2) z hz)
      (fun i =>
        let hH := hG0Bds.2.2.2 (own i.val) (ball (R i.val).center (8 * (w₀ : ℝ))) isOpen_ball
          ((hBall8Win₀ i).trans (hRowGeomAll i.val).2.1)
        ⟨hH.smooth, hH.budget.1, hH.budget.2.1, fun k hk z hz => hH.budget.2.2 k (hk.trans ord.hNgeo0_le_J2) z hz⟩)
      (fun b => (hDem0All b).smooth) (fun b => (hDem0All b).budget.2)
      m₂_0 slots₂_0 hRawNorm0 hRawCone0
      (fun i => weightedJetBound_mono_order_scale (by have := ord.hNgeo0_neu; have := ord.hNgeo0_le_J2; omega)
        (le_of_eq hw₀T) (hRawJet0 i))
      t₀ (fun i => (hSubGap₀ i).1)
      (fun i j_r z hz u hu u₁ hu₁ v₁ hv₁ =>
        (hSubGap₀ i).2 j_r z hz u hu u₁ (hu₁.trans (le_max_left _ _)) v₁ (hv₁.trans (le_max_left _ _)))
      node₀ pack₀ hPull₀ pack_def₀ Sum.inl Sum.inl_injective src₀ keyOwner_L keyCenter_L keyScale_L
      (fun u => ⟨(hRegMeta₀ u).1, (hRegMeta₀ u).2.1, (hRegMeta₀ u).2.2.1, (hRegMeta₀ u).2.2.2.1,
        (hRegMeta₀ u).2.2.2.2.1.trans (hRegMeta₀ u).2.1, rfl, rfl, (hRegMeta₀ u).2.2.2.2.2⟩)
      (par.β + par.η)
  let md₀ : MaterialGridMeanData (q := q) j₀ dual eb site φ_L tune_L stage m₀ rawRates K₁p U U U 0 :=
    materialGridMeanData_stage0_change_aux md₀_raw
  -- 6F. Build Band-1 execution callback `hBand1Runner`
  have hRawEx1 (j : ↥E₁.labels) := hRawAll j.val
  choose m₂_1 slots₂_1 _hm2Le1 hRawNorm1 hRawCone1 hRawJet1 _hJoint1 using hRawEx1
  have hBand1Runner :
      let live_both := site.withMaterialPhases φ_both tune_both
      let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
      let N_inR := ord.L.L₂_stage2 + 3 + depthₛ
      let N_P := max order₁ N_inR
      ∀ (T_unit : symTensorSubmodule n M),
        (∀ o : L, ForcingJet ord.J₂_Tunit d₀ (site.chart o).target (site.obs o)
          (chartTensorField (site.chart o) T_unit.val) 1) →
        ∃ (P₀ : MixedPhysicalWeight Reg n M) (coverP₀ : MixedPrimaryCover live_both P₀)
          (mean₀ : MaterialGridMeanData (q := q) j₀ dual eb
            ({ site with demand := T_unit }) φ_both tune_both stage m₀ rawRates rawCost₀ P₀ U U 0)
          (emb₁ : Fin P₀.weight.count → Fin (Fintype.card lay₁)),
          Injective emb₁ ∧
          P₀.weight.mean = 0 ∧
          (∀ l, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (P₀.weight.imagField l)) ∧
          (∀ v, P₀.label v = Finsupp.single (.inr (emb₁ v).val) 1 ∧
            coverP₀.primary v = .inr (emb₁ v).val ∧
            coverP₀.source v = own (room₁ (emb₁ v)).val ∧
            coverP₀.body v ⊆ (site.chart (coverP₀.source v)).target ∧
            (site.chart (coverP₀.source v)).symm '' coverP₀.body v ⊆ site.window (coverP₀.source v) ∧
            coverP₀.body v ⊆ closedBall (R₁ (room₁ (emb₁ v)).val).center (4 * (d₀ : ℝ)) ∩
              closedBall (src₁ (emb₁ v)).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)))) ∧
          KeyCenteredSupport site keyOwner_both keyCenter_both
            (2 * Real.sqrt (n : ℝ) * (d₁ : ℝ) * state.amplitude ^ (-par.β)) P₀ ∧
          (∀ a z, z ∈ site.obs a →
            Nonempty (Stage0MarginPrices P₀.weight site.reference (site.chart a) z (chosen.block (stage + 1)).grade
              site.σ state.amplitude site.δ 1 1 (1 / 80 : ℝ))) ∧
          (∀ key : Reg, ∀ a z, z ∈ site.obs a →
            LetterAttenuatedVelocityWindow live_both P₀ a order₁ ord.L.P_Z d₁ ⟨C_P, cost₁.primary.loss⟩ (par.β + par.η) 0
              keyOwner_both keyCenter_both keyScale_both key 1 z) ∧
          (∀ key : Reg, ∀ a z, z ∈ site.obs a →
            LetterAttenuatedVelocityWindow live_both P₀ a N_P ord.L.P_Z d₁ P_P0_hi (par.β + par.η) 0
              keyOwner_both keyCenter_both keyScale_both key 1 z) ∧
          (∀ a z, z ∈ live_both.obs a →
            state.amplitude * mean₀.value a z ≤
              (C_M : ℝ) * (state.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) := by
    intro live_both order₁ N_inR N_P T_unit hTunit
    obtain ⟨P₀, coverP₀, mean₀, emb₁, hEmb₁Inj, hP₀mean, hP₀imSm, hP₀meta, _hCovPcnt, _hCovPloss,
        hKeySuppP₀, _hP0qp, hP0marg, hMean1Val, _hMean1Hi, hP0attAll⟩ :=
      hBand1Pack site rim rfl rfl hsmallE hμ hμ1 hExpSite hAmpB1 φ_both tune_both rawRates rawCost₀
        (by norm_num [rawCost₀, twoTierBaseCost])
        (by norm_num [rawCost₀, twoTierBaseCost])
        (by
          change C_mean_coeff_1 ≤ ((C_mean0 : ℝ≥0) : ℝ)
          exact (le_max_right C_mean_coeff_0 C_mean_coeff_1).trans (Real.le_coe_toNNReal _))
        T_unit U U R₁ E₁ (fun j => trace₁ j.val)
        arity₁ shape₁ hCntPos₁ (fun j => hCntLeAll j.val) hArityLe₁
        (fun j => radialMomentAmbient_finrank_le (arity₁ j) (hCntLeAll j.val) (hArityLe₁ j))
        hB₁ hW1WidthLe16 hW1WidthGe4 hCov₁
        (fun j => (hRowGeomAll j.val).1) (fun j => (hRowGeomAll j.val).2.1) hObsWin
        (fun j => purchasedNormalRowBounds_mono ord.hNgeo1_le_J2 le_rfl (hRowGeomAll j.val).2.2.1)
        (fun j => ⟨weightedJetBound_le_order ord.hNgeo1_le_J2 (hRowJetAll j.val).1,
          weightedJetBound_le_order ord.hNgeo1_le_J2 (hRowJetAll j.val).2.1,
          weightedJetBound_le_order ord.hNgeo1_le_J2 (hRowJetAll j.val).2.2⟩)
        hG1Bds.1 (fun o m hm z hz => hG1Bds.2.1 o m (hm.trans ord.hNgeo1_le_J2) z hz)
        (fun j =>
          let hH := hG1Bds.2.2.2 (own j.val) (ball (R₁ j.val).center (8 * (d₀ : ℝ))) isOpen_ball
            ((hBall8Win₁ j).trans (hRowGeomAll j.val).2.1)
          ⟨hH.smooth, hH.budget.1, hH.budget.2.1, fun k hk z hz => hH.budget.2.2 k (hk.trans ord.hNgeo1_le_J2) z hz⟩)
        (fun b => (hTunit b).smooth) (fun b => by rw [← ord.hJ2Tunit_eq]; exact (hTunit b).budget.2)
        m₂_1 slots₂_1 hRawNorm1 hRawCone1
        (fun j => weightedJetBound_mono_order_scale (by have := ord.hNgeo1_neu; have := ord.hNgeo1_le_J2; omega)
          (hGeom.2.2.1.trans_eq hw₀T) (hRawJet1 j))
        t₁ (fun j => (hSubGap₁ j).1)
        (fun j j_r z hz u hu u₁ hu₁ v₁ hv₁ =>
          (hSubGap₁ j).2 j_r z hz u hu u₁ (hu₁.trans (le_max_right _ _)) v₁ (hv₁.trans (le_max_right _ _)))
        node₁ pack₁ hPull₁ pack_def₁ Sum.inr Sum.inr_injective src₁ keyOwner_both keyCenter_both keyScale_both
        (fun v => ⟨(hRegMeta₁ v).1, (hRegMeta₁ v).2.1, (hRegMeta₁ v).2.2.1, (hRegMeta₁ v).2.2.2.1,
          (hRegMeta₁ v).2.2.2.2.1.trans (hRegMeta₁ v).2.1, rfl, rfl, (hRegMeta₁ v).2.2.2.2.2⟩)
        (par.β + par.η)
    refine ⟨P₀, coverP₀, mean₀, emb₁, hEmb₁Inj, hP₀mean, hP₀imSm, hP₀meta, hKeySuppP₀,
      fun a z hz => by rw [hGradeNext]; exact hP0marg a z hz,
      hP0attAll order₁ ord.L.P_Z (by
        have h1 := ord.hQord1_NP
        have h2 : order₁ ≤ ord.L.N_P := by
          rw [ord.L.hNP, ord.L.horder₁, ord.L.hm₀, ord.L.hdepth]; exact le_max_left _ _
        omega)
        ⟨C_P, cost₁.primary.loss⟩ (by
          have hEq : ord.L.order₁ = order₁ := by rw [ord.L.horder₁, ord.L.hm₀, ord.L.hdepth]; rfl
          rw [← hEq]; exact Real.le_coe_toNNReal _) hLossCovLe,
      hP0attAll N_P ord.L.P_Z (by
        have hEq : ord.L.N_P = N_P := by rw [ord.L.hNP, ord.L.horder₁, ord.L.hNinR, ord.L.hNR, ord.L.hm₀, ord.L.hdepth]; rfl
        rw [← hEq]; exact ord.hQord1_NP) P_P0_hi (by
        have hEq : ord.L.N_P = N_P := by rw [ord.L.hNP, ord.L.horder₁, ord.L.hNinR, ord.L.hNR, ord.L.hm₀, ord.L.hdepth]; rfl
        rw [← hEq]; exact Real.le_coe_toNNReal _) hLossCovLe,
      fun a z _ => hMean1Val a z⟩
  -- 6G. Assemble `PhysicalQuarticPacketSolve` via `assemble_twoBand_physicalQuarticPacketSolve`
  have hStageC := hStageCAll site rfl rfl hExp16 hAmpMaster
  have hSampEq : twoTierSampling (q := q) j₀ dual eb atlas geometry stage m₀ rawRates cost₁ extra₀ extra₁ C_P = par :=
    twoBandStageAPar_eq_twoTierSampling q j₀ dual eb atlas geometry stage dv c_exp rawRates cost₁ extra₀ extra₁ C_P
      rfl rfl rfl (by
        change ((if (1 : Fin 2) = 0 then _ else _ : ForcingSeedRate)).loss = _
        simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false])
  have hRhit0 : ((2 * A_cmp * (A_cmp + 1) + 2) * (R_harm : ℝ) + Real.sqrt (n : ℝ)) *
      Real.sqrt (state.amplitude ^ blockExponent stage) * state.amplitude ^ (-par.β) ≤ R_hit := by
    have hPow : Real.sqrt (state.amplitude ^ blockExponent stage) * state.amplitude ^ (-par.β) =
        state.amplitude ^ (blockExponent stage / 2 - par.β) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul state.positive.le, ← Real.rpow_add state.positive]
      congr 1; ring
    rw [mul_assoc, hPow]
    exact mul_le_mul_of_nonneg_right ((le_max_left C_cell_0 C_cell_1).trans (le_max_right _ _))
      (Real.rpow_nonneg state.positive.le _)
  have hRhit1 : (2 * A_cmp + 3) * Real.sqrt (n : ℝ) *
      Real.sqrt (state.amplitude ^ blockExponent stage) ≤ R_hit := by
    have hPow : Real.sqrt (state.amplitude ^ blockExponent stage) ≤
        state.amplitude ^ (blockExponent stage / 2 - par.β) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul state.positive.le]
      have : blockExponent stage * (1 / 2 : ℝ) = blockExponent stage / 2 := by ring
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_ge state.positive hAmp1 (by linarith only [par.beta_pos])
    calc
      (2 * A_cmp + 3) * Real.sqrt (n : ℝ) * Real.sqrt (state.amplitude ^ blockExponent stage)
          = C_cell_1 * Real.sqrt (state.amplitude ^ blockExponent stage) := by dsimp only [C_cell_1]; ring
      _ ≤ C_hit * state.amplitude ^ (blockExponent stage / 2 - par.β) :=
          mul_le_mul ((le_max_right C_cell_0 C_cell_1).trans (le_max_right _ _)) hPow
            (Real.sqrt_nonneg _) hChit0
  have hRhitCross : ((n : ℝ) + 1) * Real.sqrt (state.amplitude ^ blockExponent stage) ≤ R_hit := by
    have hPow : Real.sqrt (state.amplitude ^ blockExponent stage) ≤
        state.amplitude ^ (blockExponent stage / 2 - par.β) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul state.positive.le]
      have : blockExponent stage * (1 / 2 : ℝ) = blockExponent stage / 2 := by ring
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_ge state.positive hAmp1 (by linarith only [par.beta_pos])
    exact mul_le_mul (le_max_left _ _) hPow (Real.sqrt_nonneg _) hChit0
  exact assemble_twoBand_physicalQuarticPacketSolve.{uM, uL, 0} (q := q)
    j₀ dual eb atlas chosen centers eScale hsmallE g Fout hsmoothFout μ hμ hμ1 stage dv c_exp hc1
    (le_of_eq hGradeNext) state windows rim hpartCarry (twoBandStageA_hbook16 hobs.prices stage)
    rates_W2 budget_W2 C_prim C_cnt C_mean0 C_P C_M rawCost₀ fraction le_rfl
    ord.J₂_Tunit ord.L.L₂_stage2 ord.L.N_Y ord.L.N_Z ord.L.P_U ord.L.P_Y ord.L.P_Z
    (by rw [← ord.hL_J2]; exact ord.L.hJ₂Z) ord.L.hL₂Z
    (by rw [← ord.L.hdepth]; exact ord.L.hNZY)
    ord.L.hPZY ord.L.hPYU
    ord.L.grade_hi₀ ord.L.grade_hi₁ ord.L.grade₂
    (by rw [← ord.L.hm₀, ← ord.L.hdepth, ← ord.L.hgrade₀]; exact ord.L.hgrade₀_le)
    (by rw [← ord.L.hm₀, ← ord.L.hdepth, ← ord.L.hgrade₁]; exact ord.L.hgrade₁_le)
    (by rw [← ord.L.hm₀, ← ord.L.hdepth, ← ord.L.hgrade₂])
    (ord.L.hNY_le_grade₀.trans (Nat.le_add_right _ 2))
    (ord.L.hNZ_le_grade₁.trans (Nat.le_add_right _ 2))
    P₁_hi meanRate₀_hi P_P0_hi
    (twoBandPrimaryHiRate_loss_le n stage C_prim C_cnt L_cnt C_mean0 _ 1 le_rfl) rfl
    (twoBandPrimaryHiRate_loss_le n stage C_prim C_cnt L_cnt C_mean0 _ 1 le_rfl)
    zero_le_one zero_le_one
    floor cap_ang R_row₂_st K_reader_st freq Bβ cG G₀ B_gram B_comp B_left
    hfloor hcap_ang.le K_slow_0 K_slow_1 par rfl hSampEq
    (hAmpMaster.trans hMasterLeAtten)
    R E₀ R₁ E₁ sheetsCap slots sheetsCap slots
    (fun i => hCntLeAll i.val) (fun j => hCntLeAll j.val)
    w₀ step₀ step₁ rfl rfl rfl hB₀ hW0WidthLe16 hB₁ hW1WidthLe16
    atoms₀ (fun _ _ => rfl) atoms₁ (fun _ _ => rfl)
    origin ord.J_car ord.J₂_root
    (by rw [← ord.L.hm₀, ← ord.L.hdepth, ← ord.L.horder₀, ← ord.L.hNin0]; exact ord.hJcar_0)
    (by rw [← ord.L.hm₀, ← ord.L.hdepth, ← ord.L.horder₁, ← ord.L.hNin1]; exact ord.hJcar_1)
    (by rw [← ord.L.hm₀, ← ord.L.hdepth, ← ord.L.horder₁, ← ord.L.hNR, ← ord.L.hNinR]; exact ord.hJcar_R)
    (by rw [← ord.L.hm₀, ← ord.L.hdepth, ← ord.L.horder₂]; exact ord.hJcar_2)
    (by rw [← hE_H0]; have := ord.L.hHrow0_le_root; have := ord.hLroot_le_J2; omega)
    (by rw [← hE_H1]; have := ord.L.hHrow1_le_root; have := ord.hLroot_le_J2; omega)
    (by rw [← hE_H2]; have := ord.L.hHrow2_le_root; have := ord.hLroot_le_J2; omega)
    R_hit hRhit0 hRhit1 hRhitCross
    φ_L φ_R tune_L tune_R keyOwner_L keyOwner_R keyCenter_L keyCenter_R keyScale_L keyScale_R
    hTuneLEq (fun _ => rfl) (fun _ => rfl) src₀ src₁
    (fun u => ⟨(hRegMeta₀ u).2.2.2.1, (hRegMeta₀ u).2.2.2.2.1⟩)
    (fun v => ⟨(hRegMeta₁ v).2.2.2.1, (hRegMeta₁ v).2.2.2.2.1⟩)
    (fun u => (hRegMeta₀ u).2.1) (fun v => (hRegMeta₁ v).2.1) hObsWin
    hCarTransferRaw hKeyWit_L hKeyWit_both
    U coverU emb₀ hEmb₀Inj hUmean hUmeta
    (by rw [hCovUcntEq]; exact le_max_left _ _) hCovUlossEq (le_max_right _ _)
    (fun a z hz => by rw [hGradeNext]; exact hUprice0 a z hz)
    (by
      have hOrd0Eq : quarticFeedbackSourceOrder m₀ depthₛ 0 = ord.L.order₀ := by
        rw [ord.L.horder₀, ord.L.hm₀, ord.L.hdepth]; rfl
      rw [hOrd0Eq]
      exact hUattAll ord.L.order₀ ord.L.P_U (by
        have h1 := ord.hQord0_NU; have h2 : ord.L.order₀ ≤ ord.L.N_U := by rw [ord.L.hNU]; exact le_max_left _ _
        omega) ((bookOf cost₁).2 0) (Real.le_coe_toNNReal _) hLossCovLe)
    (by
      have hNUeq : max (quarticFeedbackSourceOrder m₀ depthₛ 0) (max (ord.L.N_Y + 3 + depthₛ) (ord.L.L₂_stage2 + 3 + depthₛ)) = ord.L.N_U := by
        rw [ord.L.hNU, ord.L.horder₀, ord.L.hNin0, ord.L.hNinR, ord.L.hNR, ord.L.hm₀, ord.L.hdepth]; rfl
      rw [hNUeq]
      exact hUattAll ord.L.N_U ord.L.P_U ord.hQord0_NU P₁_hi
        ((le_max_left _ _).trans (Real.le_coe_toNNReal _)) hLossCovLe)
    (hUattAll _ _ (by rw [← hE_L20]; exact ord.hQord0_L20) P₁_hi
      (by rw [← hE_L20]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (Real.le_coe_toNNReal _)) hLossCovLe)
    (hUattAll _ _ (by rw [← hE_L21]; exact ord.hQord0_L21) P₁_hi
      (by rw [← hE_L21]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (Real.le_coe_toNNReal _)) hLossCovLe)
    ⟨by rw [← hE_L21]; exact ord.L.hL₁Y, hE_PY⟩
    ⟨le_of_eq hE_L22.symm, hE_PZ⟩
    md₀ hMean0_hi hBand1Runner
    ⟨hStageC.1.1, hStageC.2.1, hStageC.2.2.1, hStageC.2.2.2⟩

end StageClosurePack

#print axioms materialGridMeanData_stage0_change_aux
#print axioms purchasedNormalRowBounds_mono
#print axioms jointCoefficientPrice_mono_fee
#print axioms stressCoordinateModel_finrank_eq
#print axioms stage_geom_caps
#print axioms stage_twoBand_room_partitions
#print axioms exists_stage_twoBand_closure_pack

end CriticalEmbedding.Feedback.Neon2MainStageClosure
