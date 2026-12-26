import CriticalEmbedding.Endpoint.InstalledQuarticEndpoint
import CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
import CriticalEmbedding.Feedback.Neon2KeySupportGeometry
import CriticalEmbedding.Feedback.Neon2StageSupportBridge

/-!
# Stage-A Non-Circular Parameter Selection & Room-Ball Helpers (`Neon2StageAParameters`)

Ultra-lightweight zero-`Coefficients/` helper module providing the pure Stage-A choices and
elementary geometric/mean-jet bridges consumed by `Neon2UnconditionalMain.lean`:

1. **Fixed `16`-Book Block Prices** (`twoBandBook16Velocity`, `twoBandBook16Comparison`,
   `hbook16_of_quarticBlockPrices`):
   Deterministically fixes the Stage-A `(comparison, velocity)` tables passed to
   `Neon2TwoBandRootEntrance.prescribedMetricTarget_of_twoBand_radial_step`, proving `hbook16` for
   every stage `r : ℕ`.
2. **Non-Circular Descending 3-Moment & Order Ladder** (`TwoBandStageALadder`,
   `mkTwoBandStageALadder`):
   Computes `(P_Z, L₂_stage2) → (N_Z, grade_hi₁, P_Y, L₂_stage1) → (N_Y, grade_hi₀, P_U, L₂_stage0)
   → (N_R, N_in0, N_in1, N_inR, N_U, N_P, J_root)` purely backwards at Stage A BEFORE `shapeOrder`,
   verifying EVERY inequality needed by `Neon2TwoBandRootEntrance`, `Neon2AttenuatedDrivenClosure`,
   W1, W2, and W3 in one opaque bundle.
3. **Room-Window Ball Inclusion** (`room_window_ball_inclusions`):
   Turns any lattice key center `c ∈ Metric.ball y₀ (t / 4)` inside `P_win = Metric.ball y₀ t ⊆ site.obs o`
   (with `w = t / 128`) into `closedBall c (w / 2) ⊆ P_win ∩ (site.chart o).target` and
   `(site.chart o).symm '' closedBall c (w / 2) ⊆ site.window o`, directly discharging `hballP` and
   `hballWin` of `Neon2StageSupportBridge.stage_singleLetter_room_geometry`.
4. **Stage-0 Mean Arbitrary-Order `N_Y` Rate Bridge** (`exists_stage0_mean_width_cap`,
   `stage0_mean_hi_jet_of_weightedJet`):
   Converts W1's `WeightedJetBound (N_Y + 1) w O f B_mean` (at `w = (33 / 128) * h^(e/2 - e/640)`)
   directly into the zero-loss `meanRate₀_hi.Pays site.amplitude site.δ τ 1 mf` jet hypothesis
   `hMean0_hi` of `Neon2AttenuatedDrivenClosure.physicalQuarticPacketSolve_of_twoBand_attenuated_driven`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2StageAParameters

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2StageSupportBridge

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Fixed Stage-A `16`-Book Prices -/

section Book16

/-- Deterministic Stage-A `16`-book velocity price (`4 * 16`). -/
def twoBandBook16Velocity (_r : ℕ) : ℝ≥0 := 4 * 16

/-- Deterministic Stage-A `16`-book comparison price
(`4 * 16 + 2 ^ (outputGrade (blockExponent (r + 1))) * (10 * 16 ^ 2)`). -/
def twoBandBook16Comparison (r : ℕ) : ℝ≥0 :=
  4 * 16 + (2 : ℝ≥0) ^ (Convergence.Checks.outputGrade (blockExponent (r + 1))) * (10 * 16 ^ 2)

theorem hbook16_of_quarticBlockPrices
    {«ι» M : Type*} {n : ℕ} [Fintype «ι»]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    (hprices : QuarticBlockPrices B twoBandBook16Comparison twoBandBook16Velocity) (r : ℕ) :
    4 * (16 : ℝ) ≤ (B.block r).velocityPrice ∧
    4 * 16 + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ (B.block r).comparisonPrice := by
  have hr := hprices r
  have hr1 := hprices (r + 1)
  refine ⟨?_, ?_⟩
  · rw [hr.2.2.2]; unfold twoBandBook16Velocity; norm_num
  · rw [hr.2.2.1, hr1.1]; unfold twoBandBook16Comparison; norm_num

/-- Deterministic Stage-A moment degree ensuring `(9 / 8 : ℝ) < ((degree + 1 : ℕ) : ℝ) * par.β`. -/
def twoBandStageADegree {n stage : ℕ} (par : PhysicalFeedbackParameters n stage) : ℕ :=
  Nat.ceil ((2 : ℝ) / par.β) + 1

theorem twoBandStageADegree_spec {n stage : ℕ} (par : PhysicalFeedbackParameters n stage) :
    (9 / 8 : ℝ) < ((twoBandStageADegree par + 1 : ℕ) : ℝ) * par.β := by
  have hβ : 0 < par.β := par.beta_pos
  have hceil : (2 : ℝ) / par.β ≤ (Nat.ceil ((2 : ℝ) / par.β) : ℝ) := Nat.le_ceil _
  have h2 : (2 : ℝ) ≤ (Nat.ceil ((2 : ℝ) / par.β) : ℝ) * par.β := (div_le_iff₀ hβ).mp hceil
  have hcast : ((twoBandStageADegree par + 1 : ℕ) : ℝ) = (Nat.ceil ((2 : ℝ) / par.β) : ℝ) + 2 := by
    unfold twoBandStageADegree; push_cast; ring
  rw [hcast]
  nlinarith only [h2, hβ]

end Book16

/-! ## Section 2: Non-Circular Stage-A Descending 3-Moment & Order Ladder -/

section DescendingLadder

/-- Complete Stage-A non-circular order and descending 3-moment ladder (`P_U ≥ P_Y ≥ P_Z`)
for a fixed stage `(n, stage)`. -/
structure TwoBandStageALadder (n stage : ℕ) where
  m₀ : ℕ
  depthₛ : ℕ
  grade₀ : ℕ
  grade₁ : ℕ
  grade₂ : ℕ
  order₀ : ℕ
  order₁ : ℕ
  order₂ : ℕ
  J₂_Tunit : ℕ
  P_Z : ℕ
  L₂_stage2 : ℕ
  N_Z : ℕ
  grade_hi₁ : ℕ
  P_Y : ℕ
  L₂_stage1 : ℕ
  N_Y : ℕ
  grade_hi₀ : ℕ
  P_U : ℕ
  L₂_stage0 : ℕ
  H_row0 : ℕ
  H_row1 : ℕ
  H_row2 : ℕ
  N_R : ℕ
  N_in0 : ℕ
  N_in1 : ℕ
  N_inR : ℕ
  N_U : ℕ
  N_P : ℕ
  J_root : ℕ
  hm₀ : m₀ = Convergence.Checks.outputGrade (blockExponent (stage + 1))
  hdepth : depthₛ = nativeGridFeedbackDepth n stage
  hgrade₀ : grade₀ = quarticFeedbackBase m₀ depthₛ 0
  hgrade₁ : grade₁ = quarticFeedbackBase m₀ depthₛ 1
  hgrade₂ : grade₂ = quarticFeedbackBase m₀ depthₛ 2
  horder₀ : order₀ = quarticFeedbackSourceOrder m₀ depthₛ 0
  horder₁ : order₁ = quarticFeedbackSourceOrder m₀ depthₛ 1
  horder₂ : order₂ = quarticFeedbackSourceOrder m₀ depthₛ 2
  hNR : N_R = L₂_stage2
  hNin0 : N_in0 = N_Y + 3 + depthₛ
  hNin1 : N_in1 = N_Z + 3 + depthₛ
  hNinR : N_inR = N_R + 3 + depthₛ
  hNU : N_U = max order₀ (max N_in0 N_inR)
  hNP : N_P = max order₁ N_inR
  hJroot_pos : 1 ≤ J_root
  hJ₂Z : J₂_Tunit ≤ N_Z
  hL₂Z : L₂_stage2 ≤ N_Z
  hNZY : N_Z + 3 + depthₛ ≤ N_Y
  hL₁Y : L₂_stage1 ≤ N_Y
  hPZY : P_Z ≤ P_Y
  hPYU : P_Y ≤ P_U
  hgrade₀_le : grade₀ ≤ grade_hi₀
  hNY_le_grade₀ : N_Y ≤ grade_hi₀
  hgrade₁_le : grade₁ ≤ grade_hi₁
  hNZ_le_grade₁ : N_Z ≤ grade_hi₁
  hmax0_le_grade₀ : max (grade₀ + 2) N_Y ≤ grade_hi₀ + 2
  hmax1_le_grade₁ : max (grade₁ + 2) N_Z ≤ grade_hi₁ + 2
  hL₂_0_le_root : L₂_stage0 ≤ J_root
  hL₂_1_le_root : L₂_stage1 ≤ J_root
  hL₂_2_le_root : L₂_stage2 ≤ J_root
  hJ₂_le_root : J₂_Tunit ≤ J_root
  hNU_le_root : N_U ≤ J_root
  hNP_le_root : N_P ≤ J_root
  hmaxOrd0_le_root : max order₀ N_in0 ≤ J_root
  hmaxOrd1_le_root : max order₁ N_in1 ≤ J_root
  hmaxOrdR_le_root : max order₁ N_inR ≤ J_root
  hord2_le_root : order₂ ≤ J_root
  hgrade0_le_root : grade_hi₀ + 2 ≤ J_root
  hgrade1_le_root : grade_hi₁ + 2 ≤ J_root
  hgrade2_le_root : grade₂ + 2 ≤ J_root
  hHrow0_le_root : H_row0 + 1 ≤ J_root
  hHrow1_le_root : H_row1 + 1 ≤ J_root
  hHrow2_le_root : H_row2 + 1 ≤ J_root

/-- Construct the Stage-A descending 3-moment & order ladder backwards from pure Stage-A
integer moment/order requirement functions `(reqMoment, reqOrder)` (W3) and `J₂_Tunit` (W1). -/
def mkTwoBandStageALadder (n stage : ℕ)
    (reqMoment : Fin 3 → ℕ → ℕ → ℕ)
    (reqOrder : Fin 3 → ℕ → ℕ → ℕ)
    (reqRowOrd : Fin 3 → ℕ → ℕ → ℕ)
    (J₂_Tunit : ℕ) : TwoBandStageALadder n stage :=
  let m₀ := Convergence.Checks.outputGrade (blockExponent (stage + 1))
  let depthₛ := nativeGridFeedbackDepth n stage
  let grade₀ := quarticFeedbackBase m₀ depthₛ 0
  let grade₁ := quarticFeedbackBase m₀ depthₛ 1
  let grade₂ := quarticFeedbackBase m₀ depthₛ 2
  let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
  let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
  let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
  let P_Z := reqMoment 2 grade₂ 0
  let L₂_stage2 := reqOrder 2 grade₂ 0
  let H_row2 := reqRowOrd 2 grade₂ 0
  let N_Z := max L₂_stage2 J₂_Tunit
  let grade_hi₁ := max grade₁ N_Z
  let P_Y := max P_Z (reqMoment 1 grade_hi₁ P_Z)
  let L₂_stage1 := reqOrder 1 grade_hi₁ P_Z
  let H_row1 := reqRowOrd 1 grade_hi₁ P_Z
  let N_Y := max (N_Z + 3 + depthₛ) L₂_stage1
  let grade_hi₀ := max grade₀ N_Y
  let P_U := max P_Y (reqMoment 0 grade_hi₀ P_Y)
  let L₂_stage0 := reqOrder 0 grade_hi₀ P_Y
  let H_row0 := reqRowOrd 0 grade_hi₀ P_Y
  let N_R := L₂_stage2
  let N_in0 := N_Y + 3 + depthₛ
  let N_in1 := N_Z + 3 + depthₛ
  let N_inR := N_R + 3 + depthₛ
  let N_U := max order₀ (max N_in0 N_inR)
  let N_P := max order₁ N_inR
  let J_root := max (max (max grade_hi₀ grade_hi₁) grade₂ + 2)
    (max (max (max L₂_stage0 L₂_stage1) (max (max H_row0 H_row1) H_row2 + 1))
      (max (max N_U N_P) (max order₂ N_in1))) + 20
  have hLeftRoot : max (max grade_hi₀ grade_hi₁) grade₂ + 2 ≤ J_root :=
    (le_max_left _ _).trans (Nat.le_add_right _ 20)
  have hRightRoot : max (max (max L₂_stage0 L₂_stage1) (max (max H_row0 H_row1) H_row2 + 1))
      (max (max N_U N_P) (max order₂ N_in1)) ≤ J_root :=
    (le_max_right _ _).trans (Nat.le_add_right _ 20)
  have hNZRoot : N_Z ≤ J_root :=
    (le_max_right _ _).trans (((le_max_right _ _).trans (le_max_left _ _)).trans ((Nat.le_add_right _ 2).trans hLeftRoot))
  have hNURoot : N_U ≤ J_root :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hRightRoot))
  have hNPRoot : N_P ≤ J_root :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hRightRoot))
  have hHRoot : max (max H_row0 H_row1) H_row2 + 1 ≤ J_root :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hRightRoot)
  { m₀ := m₀
    depthₛ := depthₛ
    grade₀ := grade₀
    grade₁ := grade₁
    grade₂ := grade₂
    order₀ := order₀
    order₁ := order₁
    order₂ := order₂
    J₂_Tunit := J₂_Tunit
    P_Z := P_Z
    L₂_stage2 := L₂_stage2
    N_Z := N_Z
    grade_hi₁ := grade_hi₁
    P_Y := P_Y
    L₂_stage1 := L₂_stage1
    N_Y := N_Y
    grade_hi₀ := grade_hi₀
    P_U := P_U
    L₂_stage0 := L₂_stage0
    H_row0 := H_row0
    H_row1 := H_row1
    H_row2 := H_row2
    N_R := N_R
    N_in0 := N_in0
    N_in1 := N_in1
    N_inR := N_inR
    N_U := N_U
    N_P := N_P
    J_root := J_root
    hm₀ := rfl
    hdepth := rfl
    hgrade₀ := rfl
    hgrade₁ := rfl
    hgrade₂ := rfl
    horder₀ := rfl
    horder₁ := rfl
    horder₂ := rfl
    hNR := rfl
    hNin0 := rfl
    hNin1 := rfl
    hNinR := rfl
    hNU := rfl
    hNP := rfl
    hJroot_pos := Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 20) (Nat.le_add_left 20 _))
    hJ₂Z := le_max_right _ _
    hL₂Z := le_max_left _ _
    hNZY := le_max_left _ _
    hL₁Y := le_max_right _ _
    hPZY := le_max_left _ _
    hPYU := le_max_left _ _
    hgrade₀_le := le_max_left _ _
    hNY_le_grade₀ := le_max_right _ _
    hgrade₁_le := le_max_left _ _
    hNZ_le_grade₁ := le_max_right _ _
    hmax0_le_grade₀ := max_le (Nat.add_le_add_right (le_max_left _ _) 2)
      ((le_max_right _ _).trans (Nat.le_add_right _ 2))
    hmax1_le_grade₁ := max_le (Nat.add_le_add_right (le_max_left _ _) 2)
      ((le_max_right _ _).trans (Nat.le_add_right _ 2))
    hL₂_0_le_root := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hRightRoot))
    hL₂_1_le_root := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hRightRoot))
    hL₂_2_le_root := (le_max_left _ _).trans hNZRoot
    hJ₂_le_root := (le_max_right _ _).trans hNZRoot
    hNU_le_root := hNURoot
    hNP_le_root := hNPRoot
    hmaxOrd0_le_root := max_le ((le_max_left _ _).trans hNURoot) ((le_max_left _ _).trans ((le_max_right _ _).trans hNURoot))
    hmaxOrd1_le_root := max_le ((le_max_left _ _).trans hNPRoot)
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRightRoot)))
    hmaxOrdR_le_root := max_le ((le_max_left _ _).trans hNPRoot) ((le_max_right _ _).trans hNPRoot)
    hord2_le_root := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRightRoot))
    hgrade0_le_root := (Nat.add_le_add_right ((le_max_left _ _).trans (le_max_left _ _)) 2).trans hLeftRoot
    hgrade1_le_root := (Nat.add_le_add_right ((le_max_right _ _).trans (le_max_left _ _)) 2).trans hLeftRoot
    hgrade2_le_root := (Nat.add_le_add_right (le_max_right _ _) 2).trans hLeftRoot
    hHrow0_le_root := (Nat.add_le_add_right ((le_max_left _ _).trans (le_max_left _ _)) 1).trans hHRoot
    hHrow1_le_root := (Nat.add_le_add_right ((le_max_right _ _).trans (le_max_left _ _)) 1).trans hHRoot
    hHrow2_le_root := (Nat.add_le_add_right (le_max_right _ _) 1).trans hHRoot }

theorem mkTwoBandStageALadder_reqs (n stage : ℕ)
    (reqMoment : Fin 3 → ℕ → ℕ → ℕ)
    (reqOrder : Fin 3 → ℕ → ℕ → ℕ)
    (reqRowOrd : Fin 3 → ℕ → ℕ → ℕ)
    (J₂_Tunit : ℕ) :
    let L := mkTwoBandStageALadder n stage reqMoment reqOrder reqRowOrd J₂_Tunit
    reqMoment 2 L.grade₂ 0 ≤ L.P_Z ∧
    reqMoment 1 L.grade_hi₁ L.P_Z ≤ L.P_Y ∧
    reqMoment 0 L.grade_hi₀ L.P_Y ≤ L.P_U ∧
    L.L₂_stage2 = reqOrder 2 L.grade₂ 0 ∧
    L.L₂_stage1 = reqOrder 1 L.grade_hi₁ L.P_Z ∧
    L.L₂_stage0 = reqOrder 0 L.grade_hi₀ L.P_Y ∧
    L.H_row2 = reqRowOrd 2 L.grade₂ 0 ∧
    L.H_row1 = reqRowOrd 1 L.grade_hi₁ L.P_Z ∧
    L.H_row0 = reqRowOrd 0 L.grade_hi₀ L.P_Y := by
  dsimp only [mkTwoBandStageALadder]
  exact ⟨le_rfl, le_max_right _ _, le_max_right _ _, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DescendingLadder

/-! ## Section 3: Room-Window Ball Inclusions (`hballP`, `hballWin`) -/

section RoomBallInclusions

variable {«ι» M : Type*} {n : ℕ} [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n

omit [Fintype «ι»] in
/-- Every lattice key center `c ∈ Metric.ball y₀ (t / 4)` inside a room window
`P_win = Metric.ball y₀ t ⊆ site.obs o` (with `w = t / 128`) satisfies
`closedBall c (w / 2) ⊆ P_win ∩ (site.chart o).target` AND
`(site.chart o).symm '' closedBall c (w / 2) ⊆ site.window o`! -/
theorem room_window_ball_inclusions
    (site : MixedPhysicalSite Reg «ι» n M)
    (hObsInWin : ∀ o : «ι», ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)
    (o : «ι») (y₀ c : X) (t : ℝ) (ht : 0 < t)
    (P_win : Set X) (hPwinEq : P_win = Metric.ball y₀ t) (hPwinObs : P_win ⊆ site.obs o)
    (hc : c ∈ Metric.ball y₀ (t / 4)) :
    Metric.closedBall c ((t / 128) / 2) ⊆ P_win ∩ (site.chart o).target ∧
    (site.chart o).symm '' Metric.closedBall c ((t / 128) / 2) ⊆ site.window o := by
  have hSubP : Metric.closedBall c ((t / 128) / 2) ⊆ P_win := by
    intro z hz
    rw [hPwinEq, Metric.mem_ball]
    have h1 : dist z c ≤ (t / 128) / 2 := Metric.mem_closedBall.mp hz
    have h2 : dist c y₀ < t / 4 := Metric.mem_ball.mp hc
    have htri := dist_triangle z c y₀
    linarith only [htri, h1, h2, ht]
  have hObsTgt : site.obs o ⊆ (site.chart o).target := fun z hz =>
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  refine ⟨fun z hz => ⟨hSubP hz, hObsTgt (hPwinObs (hSubP hz))⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hObsInWin o z (hPwinObs (hSubP hz))

end RoomBallInclusions

/-! ## Section 4: Stage-0 Mean Zero-Loss Arbitrary-Order `N_Y` Rate Bridge -/

section Stage0MeanJet

variable {«ι» M : Type*} {n : ℕ} [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Target" => E (criticalDim n)

/-- Pure Stage-A cap guaranteeing BOTH `coarse ≤ w` AND `w⁻¹ ≤ (h ^ (e + 2 * par.β)) ^ (-3 / 2)`
for `w = (33 / 128) * h ^ (e / 2 - e / 640)` and `coarse = √(h ^ e)`. -/
theorem exists_stage0_mean_width_cap (n stage : ℕ) (par : PhysicalFeedbackParameters n stage) :
    ∃ cap : Pos, (cap : ℝ) ≤ 1 ∧
      ∀ (h : ℝ), 0 < h → h ≤ (cap : ℝ) →
        let e := blockExponent stage
        let w : ℝ := 33 * h ^ (e / 2 - e / 640) / 128
        Real.sqrt (h ^ e) ≤ w ∧
        w⁻¹ ≤ (h ^ (e + 2 * par.β)) ^ (-3 / 2 : ℝ) := by
  let e := blockExponent stage
  have hePos : 0 < e := blockExponent_pos stage
  let γ : ℝ := e / 640
  have hγPos : 0 < γ := by dsimp only [γ]; positivity
  let B : ℝ := 128 / 33
  have hB1 : 1 ≤ B := by dsimp only [B]; norm_num
  have hBpos : 0 < B := zero_lt_one.trans_le hB1
  let cVal : ℝ := B⁻¹ ^ (γ⁻¹)
  have hcPos : 0 < cVal := Real.rpow_pos_of_pos (inv_pos.mpr hBpos) _
  have hc1 : cVal ≤ 1 :=
    Real.rpow_le_one (inv_nonneg.mpr hBpos.le) (inv_le_one_of_one_le₀ hB1) (inv_nonneg.mpr hγPos.le)
  refine ⟨⟨cVal, hcPos⟩, hc1, fun h hh hle => ?_⟩
  intro e' w
  have hh1 : h ≤ 1 := hle.trans hc1
  have hBpow : B * h ^ γ ≤ 1 := by
    have hp : h ^ γ ≤ B⁻¹ := by
      calc
        h ^ γ ≤ cVal ^ γ := Real.rpow_le_rpow hh.le hle hγPos.le
        _ = (B⁻¹) ^ (γ⁻¹ * γ) := by dsimp only [cVal]; rw [← Real.rpow_mul (inv_nonneg.mpr hBpos.le)]
        _ = B⁻¹ := by rw [inv_mul_cancel₀ hγPos.ne', Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left hp hBpos.le).trans_eq (mul_inv_cancel₀ hBpos.ne')
  have hsqrtEq : Real.sqrt (h ^ e) = h ^ (e / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring
  have hwPos : 0 < w := by dsimp only [w, e']; positivity
  refine ⟨?_, ?_⟩
  · rw [hsqrtEq]
    have hsplit : h ^ (e / 2) = h ^ γ * h ^ (e / 2 - e / 640) := by
      rw [← Real.rpow_add hh]; congr 1; dsimp only [γ]; ring
    rw [hsplit]
    have hle33 : h ^ γ ≤ 33 / 128 := by
      dsimp only [B] at hBpow; linarith only [hBpow]
    have hmul := mul_le_mul_of_nonneg_right hle33 (Real.rpow_nonneg hh.le (e / 2 - e / 640))
    dsimp only [w, e']; linarith only [hmul]
  · have hδ32 : (h ^ (e + 2 * par.β)) ^ (-3 / 2 : ℝ) = h ^ (-(3 / 2 : ℝ) * e - 3 * par.β) := by
      rw [← Real.rpow_mul hh.le]; congr 1; ring
    rw [hδ32, inv_le_comm₀ hwPos (Real.rpow_pos_of_pos hh _)]
    have hpowLe : h ^ (e + 3 * par.β + e / 640) ≤ h ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (by
        have hβ := par.beta_pos; dsimp only [γ]; linarith only [hePos, hβ])
    have hprod : (h ^ (-(3 / 2 : ℝ) * e - 3 * par.β))⁻¹ = h ^ ((3 / 2 : ℝ) * e + 3 * par.β) := by
      rw [← Real.rpow_neg hh.le]; congr 1; ring
    rw [hprod]
    have hsplit2 : h ^ ((3 / 2 : ℝ) * e + 3 * par.β) =
        h ^ (e + 3 * par.β + e / 640) * h ^ (e / 2 - e / 640) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    rw [hsplit2]
    have hle33 : h ^ (e + 3 * par.β + e / 640) ≤ 33 / 128 := by
      dsimp only [B] at hBpow; linarith only [hpowLe, hBpow]
    have hmul := mul_le_mul_of_nonneg_right hle33 (Real.rpow_nonneg hh.le (e / 2 - e / 640))
    dsimp only [w, e']; linarith only [hmul]

omit [Fintype «ι»] in
/-- Turns `WeightedJetBound (N_Y + 1) w (site.obs a) (mean ∘ (site.chart a).symm) B_mean`
into the EXACT zero-loss `meanRate₀_hi.Pays site.amplitude site.δ τ 1 mf` jet bound consumed by
`Neon2AttenuatedDrivenClosure.physicalQuarticPacketSolve_of_twoBand_attenuated_driven`! -/
theorem stage0_mean_hi_jet_of_weightedJet
    (site : MixedPhysicalSite Reg «ι» n M)
    (coarse w : Pos) (hcoarseLe : (coarse : ℝ) ≤ (w : ℝ))
    (hwInvLe : (w : ℝ)⁻¹ ≤ site.δ ^ (-3 / 2 : ℝ))
    (N_Y : ℕ) (B_mean : ℝ≥0) (τ : ℝ)
    (meanField : M → Target) (a : «ι») (z : X) (hz : z ∈ site.obs a)
    (hJet : WeightedJetBound (N_Y + 1) w (site.obs a) (meanField ∘ ((site.chart a).symm : X → M)) (B_mean : ℝ)) :
    let meanRate₀_hi : ForcingSeedRate := ⟨B_mean, 0⟩
    meanRate₀_hi.loss = 0 ∧
    ∃ mf : ℝ, meanRate₀_hi.Pays site.amplitude site.δ τ 1 mf ∧
      ∀ k ≤ N_Y, (coarse : ℝ) ^ k *
        ‖iteratedFDeriv ℝ (k + 1) (meanField ∘ ((site.chart a).symm : X → M)) z‖ ≤ mf := by
  intro meanRate₀_hi
  refine ⟨rfl, (B_mean : ℝ) * (w : ℝ)⁻¹, ?_, ?_⟩
  · refine ⟨mul_nonneg B_mean.2 (inv_nonneg.mpr w.property.le), ?_⟩
    unfold meanRate₀_hi ForcingSeedRate.value
    simp only [NNReal.coe_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left hwInvLe B_mean.2
  · intro k hk
    have hbd := hJet.2 (k + 1) (Nat.succ_le_succ hk) z hz
    have hpow : (coarse : ℝ) ^ k ≤ (w : ℝ) ^ k := pow_le_pow_left₀ coarse.property.le hcoarseLe k
    have hstep : (w : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (meanField ∘ ((site.chart a).symm : X → M)) z‖ ≤
        (B_mean : ℝ) * (w : ℝ)⁻¹ := by
      rw [le_mul_inv_iff₀ w.property]
      calc
        (w : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (meanField ∘ ((site.chart a).symm : X → M)) z‖ * (w : ℝ)
            = (w : ℝ) ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) (meanField ∘ ((site.chart a).symm : X → M)) z‖ := by
              rw [pow_succ]; ring
        _ ≤ (B_mean : ℝ) := hbd
    exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hstep

end Stage0MeanJet

#print axioms hbook16_of_quarticBlockPrices
#print axioms twoBandStageADegree_spec
#print axioms mkTwoBandStageALadder_reqs
#print axioms room_window_ball_inclusions
#print axioms exists_stage0_mean_width_cap
#print axioms stage0_mean_hi_jet_of_weightedJet

end CriticalEmbedding.Feedback.Neon2StageAParameters
