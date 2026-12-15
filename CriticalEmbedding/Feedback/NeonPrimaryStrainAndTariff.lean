import CriticalEmbedding.Feedback.NeonPrimaryInstallationBridge
import CriticalEmbedding.Feedback.ActualTerminalExit
import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryBudgets
import CriticalEmbedding.Endpoint.PrimaryGaussianTransport

/-!
# Primary homogeneous linear strain bounds and menu tariff capacity discharge

Eliminates the two remaining analytic and tariff premises of
`exists_same_site_primary_package_at_menu_and_failure`:

1. **Unconditional primary strain-exponent margin**:
   For any `pricedGridParameters`, `13 / 8 + primaryCount.loss * (par.β + par.η) < γ` holds
   unconditionally whenever `33 / 20 ≤ γ` (in particular for `γ = 2` and for
   `γ = registeredTerminalLateExponent par depth` at a pre-chosen finite `depth`), and
   `baseSite.δ ≤ (bandWidth par levels h t.succ.val) ^ 2` holds on every band level `t`.
2. **Menu tariff capacity discharge (`roomCapFit`)**:
   Discharges `(levels * normalRegionCount n (Fintype.card idx) overlap) * maxSheet * maxSlot ≤
   common.multiplicity * common.nodes` both for an unmodified `HistoryMenu` via paying tags
   (`roomCapFit_of_menu_tags`, `roomCapFit_of_menu_totals`) and unconditionally via the
   lightweight wrapper `HistoryMenu.withPrimaryCapacity` + `exists_primary_capacity_menu_history_plan`.
3. **Per-slot owner-chart homogeneous linear strain bounds**:
   Proves the exact owner-chart inequality
   `baseSite.δ ^ q' * ‖iteratedFDeriv ℝ q' (fun w => quarticPacketComponent ob a d'
     (linearStrain site.σ site.reference f) w) x‖ ≤ (strainCoeff * h ^ γ) * ‖a‖ * ‖d'‖`
   from all three canonical primary constructions:
   - depth-`S` reconstruction remainder (`nativeGridFeedbackDepth n r + 1 ≤ S`,
     `d / buffer ≤ h ^ (physicalFeedbackMargin r)` from `PhysicalIterationStandard.spatialPrimary_ratio`),
   - reconstructed `FixedGaussianSite` via `PrimaryGaussianTransport.placed_source_projection_eq_kernel`,
   - delayed homogeneous terminal return packets via `ActualTerminalProjection` /
     `ActualTerminalStrain` / `ActualTerminalError` / `ActualTerminalExit` (with `rows = (0, 0)`
     and carrier `ForcingJet` proved unconditionally for `doubleVisitPhase`).
4. **Unified end-to-end installation theorems**:
   Wires both discharges directly into `exists_same_site_primary_package_at_menu_and_failure`,
   producing `SameSitePrimaryPackage` on `live := baseSite.withMaterialPhases φ tune` with
   strictly fewer premises (`roomCapFit`, `strainMargin`, and raw owner-chart `linearStrain`
   derivative bounds eliminated).
-/

noncomputable section
open Set Function Filter Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical

namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths SignedPencils.P04
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

universe uRoom uTag uTest

private theorem pos33_st : (0 : ℝ) < 33 := by norm_num
private theorem pos128_st : (0 : ℝ) < 128 := by norm_num

/-! ### Section 1: Unconditional primary strain-exponent margin and band-width comparisons -/

section StrainMarginAndBandWidth

variable {n q : ℕ} {M idx S F J : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- For any `pricedGridParameters`, every strain exponent `γ ≥ 33 / 20` unconditionally beats
`13 / 8 + primaryCount.loss * (par.β + par.η)`. -/
theorem pricedGridParameters_primary_strain_margin
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {γ : ℝ} (hγ : (33 / 20 : ℝ) ≤ γ) :
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win r m rates cost
    13 / 8 + (cost.primaryCount.loss : ℝ) * (par.β + par.η) < γ := by
  intro par
  have hloss := pricedGridParameters_primary_loss_margin (q := q) j dual basis atlas win r m rates cost
  have heta : 0 < par.η := par.eta_pos
  linarith only [hloss, heta, hγ]

/-- Special case `γ = 2`: `13 / 8 + primaryCount.loss * (par.β + par.η) < 2` holds
unconditionally for `pricedGridParameters`. -/
theorem pricedGridParameters_primary_strain_margin_two
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) :
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win r m rates cost
    13 / 8 + (cost.primaryCount.loss : ℝ) * (par.β + par.η) < 2 :=
  pricedGridParameters_primary_strain_margin (q := q) j dual basis atlas win r m rates cost
    (by norm_num : (33 / 20 : ℝ) ≤ 2)

/-- Whenever `par.η < blockExponent r / 400000`, there exists a finite terminal depth
`depth ≥ 1` whose `registeredTerminalLateExponent par depth` exceeds any prescribed `target`. -/
theorem exists_terminal_depth_for_primary_margin
    {r : ℕ} (par : PhysicalFeedbackParameters n r)
    (heta : par.η < blockExponent r / 400000) (target : ℝ) :
    ∃ depth : ℕ, 1 ≤ depth ∧ target < registeredTerminalLateExponent par depth := by
  let e := blockExponent r
  have he : 0 < e := blockExponent_pos r
  let step := 7 * (e / 5120) - par.η
  have hstep : 0 < step := by
    dsimp only [step, e]
    linarith only [he, heta]
  obtain ⟨k, hk⟩ := exists_nat_gt ((max 0 target + 2 * par.η) / step)
  refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), ?_⟩
  have hmul : max 0 target + 2 * par.η < (k : ℝ) * step := by
    have hlt := (div_lt_iff₀ hstep).mp hk
    linarith only [hlt]
  have hcalc : registeredTerminalLateExponent par (k + 1) = (k : ℝ) * step - 2 * par.η := by
    unfold registeredTerminalLateExponent
    simp only [Nat.add_sub_cancel]
    push_cast
    dsimp only [step, e]
    ring
  rw [hcalc]
  have hmax : target ≤ max 0 target := le_max_right 0 target
  linarith only [hmul, hmax]

/-- Unconditional pre-state existence of a terminal return depth `depth ≥ 1` whose
`registeredTerminalLateExponent` beats `13 / 8 + primaryCount.loss * (par.β + par.η)` for
`pricedGridParameters`. -/
theorem pricedGridParameters_exists_terminal_depth
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) :
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win r m rates cost
    ∃ depth : ℕ, 1 ≤ depth ∧
      (33 / 20 : ℝ) ≤ registeredTerminalLateExponent par depth ∧
      13 / 8 + (cost.primaryCount.loss : ℝ) * (par.β + par.η) <
        registeredTerminalLateExponent par depth := by
  intro par
  have heta : par.η < blockExponent r / 400000 :=
    (history_priced_reserve (κ := Reg) (q := q) j dual basis atlas win r m rates cost).1
  obtain ⟨depth, hge, hgt⟩ := exists_terminal_depth_for_primary_margin par heta (33 / 20)
  exact ⟨depth, hge, hgt.le,
    pricedGridParameters_primary_strain_margin (q := q) j dual basis atlas win r m rates cost hgt.le⟩

/-- On every refined band `t : Fin levels`, the squared band width `(bandWidth par levels h t.succ.val)^2`
is at least the block-exponent observation width `h ^ (blockExponent r + 2 * par.β)`, and the band
width itself is at most `1`. -/
theorem bandWidth_sq_ge_blockDelta
    {r levels : ℕ} (par : PhysicalFeedbackParameters n r) (pos : 0 < levels)
    {h : ℝ} (hh : 0 < h) (small : h ≤ 1) (t : Fin levels) :
    h ^ (blockExponent r + 2 * par.β) ≤ (bandWidth par levels h t.succ.val) ^ 2 ∧
    bandWidth par levels h t.succ.val ≤ 1 := by
  have hle : (t.succ.val : ℝ) ≤ (levels : ℝ) := by exact_mod_cast Nat.succ_le_of_lt t.isLt
  have hlv : (0 : ℝ) < (levels : ℝ) := by exact_mod_cast pos
  have hstep : stepExponent par levels * (t.succ.val : ℝ) ≤ par.β := by
    unfold stepExponent
    calc
      (par.β / (levels : ℝ)) * (t.succ.val : ℝ)
          ≤ (par.β / (levels : ℝ)) * (levels : ℝ) :=
            mul_le_mul_of_nonneg_left hle (div_nonneg par.beta_pos.le hlv.le)
      _ = par.β := div_mul_cancel₀ _ hlv.ne'
  have hexp : blockExponent r + 2 * stepExponent par levels * (t.succ.val : ℝ) ≤
      blockExponent r + 2 * par.β := by
    linarith only [hstep]
  have hpow0 : 0 ≤ blockExponent r + 2 * stepExponent par levels * (t.succ.val : ℝ) := by
    have hsp := (step_range par pos).1
    have he := blockExponent_pos r
    positivity
  constructor
  · unfold bandWidth
    rw [Real.sq_sqrt (Real.rpow_nonneg hh.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge hh small hexp
  · unfold bandWidth
    exact Real.sqrt_le_one.mpr (Real.rpow_le_one hh.le small hpow0)

/-- A standard attained physical state automatically yields the buffer ratio
`bandWidth / buffer ≤ h ^ (physicalFeedbackMargin r)` and both `h^2` and `h^4` depth-`S`
decay estimates on every refined band `t : Fin levels`. -/
theorem bandWidth_spatialPrimary_ratio
    {A : BufferedScalarAtlas idx n M} {c : idx → X} {s : Pos} {hs : (s : ℝ) ≤ 1}
    {blocks : ℕ → TransferBlock}
    {metric : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)}
    {Fstar : M → Y} {σ : ℝ} {r levels : ℕ} {p : PhysicalIterationState (n := n) (M := M)}
    (std : PhysicalIterationStandard A c s hs blocks metric Fstar σ r p)
    (reserve : (blocks r).ε = blockExponent r / 2048)
    (par : PhysicalFeedbackParameters n r) (pos : 0 < levels) (t : Fin levels) :
    let h := p.amplitude
    let d := bandWidth par levels h t.succ.val
    let b := p.width * h ^ (blocks r).ε
    d / b ≤ h ^ (physicalFeedbackMargin r) ∧
      d ^ 2 * (d / b) ^ (nativeGridFeedbackDepth n r + 1) ≤ h ^ (2 : ℝ) ∧
      d ^ 2 * (d / b) ^ (nativeGridFeedbackDepth n r + 1) ≤ h ^ (4 : ℝ) := by
  intro h d b
  let x := blockExponent r + 2 * stepExponent par levels * (t.succ.val : ℝ)
  have hcoarse : blockExponent r ≤ x := by
    have hsp := (step_range par pos).1
    have hnn : 0 ≤ 2 * stepExponent par levels * (t.succ.val : ℝ) := by positivity
    dsimp only [x]
    linarith only [hnn]
  have hrat := std.spatialPrimary_ratio reserve hcoarse
  have hd_eq : d = Real.sqrt (h ^ x) := rfl
  have hd_sq : d ^ 2 = h ^ x := by
    rw [hd_eq, Real.sq_sqrt (Real.rpow_nonneg p.positive.le _)]
  have hd_sq_le_one : d ^ 2 ≤ 1 := by
    rw [hd_sq]
    exact Real.rpow_le_one p.positive.le p.small.le ((blockExponent_pos r).le.trans hcoarse)
  have hb_pos : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have hdb_nn : 0 ≤ d / b := div_nonneg (Real.sqrt_nonneg _) hb_pos.le
  have h4 : d ^ 2 * (d / b) ^ (nativeGridFeedbackDepth n r + 1) ≤ h ^ (4 : ℝ) := by
    have hdepth : (4 : ℝ) ≤ physicalFeedbackMargin r * ((nativeGridFeedbackDepth n r + 1 : ℕ) : ℝ) := by
      have hspec := (nativeGridFeedbackDepth_spec n r).1
      linarith only [hspec]
    calc
      d ^ 2 * (d / b) ^ (nativeGridFeedbackDepth n r + 1)
          ≤ (d / b) ^ (nativeGridFeedbackDepth n r + 1) :=
            mul_le_of_le_one_left (pow_nonneg hdb_nn _) hd_sq_le_one
      _ ≤ (h ^ (physicalFeedbackMargin r)) ^ (nativeGridFeedbackDepth n r + 1) :=
            pow_le_pow_left₀ hdb_nn hrat.1 _
      _ = h ^ (physicalFeedbackMargin r * ((nativeGridFeedbackDepth n r + 1 : ℕ) : ℝ)) :=
            (Real.rpow_mul_natCast p.positive.le _ _).symm
      _ ≤ h ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le hdepth
  refine ⟨hrat.1, ?_, h4⟩
  rw [hd_sq]
  exact hrat.2

end StrainMarginAndBandWidth

/-! ### Section 2: Menu tariff capacity discharge for `roomCapFit` -/

section MenuTariffCapacity

local notation "Pos" => {s : ℝ // 0 < s}

private def primaryCapacityRequest (Test : Type*) (mult nodes : ℕ) : SamplingPrices Test where
  inverse := fun _ => ⟨0, 0, 0, 0, 0, 0, 0, ⟨1, zero_lt_one⟩, 0⟩
  kernel := fun _ => ⟨0, 0, 0⟩
  determinant := fun _ => ⟨1, zero_lt_one⟩
  source := 0
  position := 0
  velocity := 0
  second := 0
  movement := fun _ => 0
  comparison := fun _ => 0
  multiplicity := mult
  nodes := nodes
  mass := 0
  intensity := 0
  shape := 0
  frequency := 0
  projection := 0
  ordinary := fun _ => 0
  angular := fun _ => 0
  dependence := fun _ => 0
  target := ⟨1, zero_lt_one⟩
  allowance := ⟨1, zero_lt_one⟩

/-- Extend any `HistoryMenu` with one lightweight capacity request `(mult i, nodes i)` carrying
zero mass/intensity/shape/frequency/projection inflation, compatible with
`HistoryMenu.withPrimaryUnit` and `GridSecondPrimaryMenu.exists_primary_menu_history_plan`. -/
def HistoryMenu.withPrimaryCapacity {Tag Test : Type*} (menu : HistoryMenu Tag Test)
    (mult nodes : ℕ → ℕ) : HistoryMenu (Option Tag) Test :=
  fun i past k tag => match tag with
    | none => primaryCapacityRequest Test (mult i) (nodes i)
    | some t => menu i past k t

/-- Any pair of tags in an unmodified `HistoryMenu` whose multiplicity and node requests cover
the room capacity and sheet/slot budget immediately discharges `roomCapFit` for
`HistoryMenu.withPrimaryUnit menu`. -/
theorem roomCapFit_of_menu_tags
    {Tag Test : Type*} [Fintype Tag] (menu : HistoryMenu Tag Test)
    (r k : ℕ) (past : Fin r → StageQuote)
    (n cardIdx levels maxSheet maxSlot overlap : ℕ)
    (t₁ t₂ : Tag)
    (hmult : levels * normalRegionCount n cardIdx overlap ≤ (menu r past k t₁).multiplicity)
    (hnodes : maxSheet * maxSlot ≤ (menu r past k t₂).nodes) :
    (levels * normalRegionCount n cardIdx overlap) * maxSheet * maxSlot ≤
      (HistoryMenu.tariff (HistoryMenu.withPrimaryUnit menu) r past k).multiplicity *
      (HistoryMenu.tariff (HistoryMenu.withPrimaryUnit menu) r past k).nodes := by
  have h1 := (HistoryMenu.pays (HistoryMenu.withPrimaryUnit menu) r past k (some t₁)).multiplicity
  have h2 := (HistoryMenu.pays (HistoryMenu.withPrimaryUnit menu) r past k (some t₂)).nodes
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul (hmult.trans h1) (hnodes.trans h2)

/-- Exact finite-sum form of the tariff multiplicity and nodes for `HistoryMenu.withPrimaryUnit`,
discharging `roomCapFit` from the summed menu requests across all tags. -/
theorem roomCapFit_of_menu_totals
    {Tag Test : Type*} [Fintype Tag] (menu : HistoryMenu Tag Test)
    (r k : ℕ) (past : Fin r → StageQuote)
    (n cardIdx levels maxSheet maxSlot overlap : ℕ)
    (hfit : (levels * normalRegionCount n cardIdx overlap) * maxSheet * maxSlot ≤
      (∑ t : Tag, (menu r past k t).multiplicity) * (∑ t : Tag, (menu r past k t).nodes)) :
    (levels * normalRegionCount n cardIdx overlap) * maxSheet * maxSlot ≤
      (HistoryMenu.tariff (HistoryMenu.withPrimaryUnit menu) r past k).multiplicity *
      (HistoryMenu.tariff (HistoryMenu.withPrimaryUnit menu) r past k).nodes := by
  have htot := HistoryMenu.tariff_totals (HistoryMenu.withPrimaryUnit menu) r past k
  have hmult : (HistoryMenu.tariff (HistoryMenu.withPrimaryUnit menu) r past k).multiplicity =
      ∑ t : Tag, (menu r past k t).multiplicity := by
    rw [htot.multiplicity, Fintype.sum_option]
    change 0 + ∑ t : Tag, (menu r past k t).multiplicity = _
    exact Nat.zero_add _
  have hnodes : (HistoryMenu.tariff (HistoryMenu.withPrimaryUnit menu) r past k).nodes =
      ∑ t : Tag, (menu r past k t).nodes := by
    rw [htot.nodes, Fintype.sum_option]
    change 0 + ∑ t : Tag, (menu r past k t).nodes = _
    exact Nat.zero_add _
  rw [hmult, hnodes]
  exact hfit

/-- Unconditional multiplicity and node lower bounds on the tariff of
`HistoryMenu.withPrimaryUnit (HistoryMenu.withPrimaryCapacity menu mult nodes)`. -/
theorem HistoryMenu.withPrimaryCapacity_tariff_bounds
    {Tag Test : Type*} [Fintype Tag] (menu : HistoryMenu Tag Test)
    (mult nodes : ℕ → ℕ) (r k : ℕ) (past : Fin r → StageQuote) :
    let full := HistoryMenu.withPrimaryUnit (HistoryMenu.withPrimaryCapacity menu mult nodes)
    mult r ≤ (HistoryMenu.tariff full r past k).multiplicity ∧
    nodes r ≤ (HistoryMenu.tariff full r past k).nodes ∧
    mult r * nodes r ≤
      (HistoryMenu.tariff full r past k).multiplicity *
      (HistoryMenu.tariff full r past k).nodes := by
  intro full
  have hpay := HistoryMenu.pays full r past k (some none)
  exact ⟨hpay.multiplicity, hpay.nodes, Nat.mul_le_mul hpay.multiplicity hpay.nodes⟩

/-- Unconditional `roomCapFit` discharge for any capacity-wrapped menu whose stage-`r`
schedule satisfies `(levels * normalRegionCount n cardIdx overlap) * maxSheet * maxSlot ≤ mult r * nodes r`. -/
theorem roomCapFit_of_capacity_menu
    {Tag Test : Type*} [Fintype Tag] (menu : HistoryMenu Tag Test)
    (mult nodes : ℕ → ℕ) (r k : ℕ) (past : Fin r → StageQuote)
    (n cardIdx levels maxSheet maxSlot overlap : ℕ)
    (hsched : (levels * normalRegionCount n cardIdx overlap) * maxSheet * maxSlot ≤ mult r * nodes r) :
    let full := HistoryMenu.withPrimaryUnit (HistoryMenu.withPrimaryCapacity menu mult nodes)
    (levels * normalRegionCount n cardIdx overlap) * maxSheet * maxSlot ≤
      (HistoryMenu.tariff full r past k).multiplicity *
      (HistoryMenu.tariff full r past k).nodes :=
  hsched.trans (HistoryMenu.withPrimaryCapacity_tariff_bounds menu mult nodes r k past).2.2

/-- Extension of `GridSecondPrimaryMenu.exists_primary_menu_history_plan`: elects `orders`
before the menu and capacity schedules `(mult, nodes)`, funding every original tag together
with both the unit primary velocity lower bounds (`1 ≤ mass, intensity, shape`) and the
explicit capacity lower bounds (`mult i ≤ common.multiplicity`, `nodes i ≤ common.nodes`). -/
theorem exists_primary_capacity_menu_history_plan
    {Test : Type*} [Fintype Test] {n q : ℕ}
    {M idx S F J : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [Fintype idx] [DecidableEq idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (loss : ℕ → SamplingLosses Test) (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) :
    ∃ orders : ℕ → SamplingOrders,
    ∀ {Tag : Type uTag} [Fintype Tag] (menu : HistoryMenu Tag Test)
      (mult nodes : ℕ → ℕ) (required : HistoryFloor),
    let capMenu := HistoryMenu.withPrimaryCapacity menu mult nodes
    let full := HistoryMenu.withPrimaryUnit capMenu
    let allowed := QuotedModeEntry (q := q) j dual basis ag geometry collar orders loss minimum raw metric
    let paid := HistoryModeEntry (q := q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.tariff full) required
    let receipt := MenuReceipt (q := q) j dual basis ag geometry collar orders loss minimum raw metric
      full required
    ∃ plan : SpatialGridPriceBook, plan.InitialMeanPaid ∧ (∀ i, allowed i plan) ∧
      (∀ i, paid i plan) ∧ ∃ index : ℕ → ℕ, (∀ i, receipt i (index i) plan) ∧
      ∀ i (other : SpatialGridPriceBook), (∀ t ≤ i, other.AgreesAt plan t) →
        let history := other.quoteHistory i
        let common := HistoryMenu.tariff full i history (index i)
        receipt i (index i) other ∧
          1 ≤ common.mass ∧ 1 ≤ common.intensity ∧ 1 ≤ common.shape ∧
          mult i ≤ common.multiplicity ∧ nodes i ≤ common.nodes ∧
          ∀ t : Tag, ChargedSamplingPrice (q := q) j dual basis ag geometry collar
            (orders i) (loss i) i other (menu i history (index i) t) := by
  obtain ⟨orders, buy⟩ := exists_primary_menu_history_plan.{uTag} (q := q)
    j dual basis ag geometry collar loss minimum raw metric
  refine ⟨orders, ?_⟩
  intro Tag _ menu mult nodes required capMenu full allowed paid receipt
  obtain ⟨plan, hinit, hall, hpaid, index, hcur, hthrough⟩ := buy capMenu required
  refine ⟨plan, hinit, hall, hpaid, index, hcur, ?_⟩
  intro i other hagree history common
  obtain ⟨hrec, hmass, hint, hshape, hcharged⟩ := hthrough i other hagree
  obtain ⟨hmult, hnodes, _⟩ := HistoryMenu.withPrimaryCapacity_tariff_bounds menu mult nodes i (index i) history
  exact ⟨hrec, hmass, hint, hshape, hmult, hnodes, fun t => hcharged (some t)⟩

end MenuTariffCapacity

/-! ### Section 3: Owner-chart homogeneous linear strain bounds for primary packets -/

section OwnerChartLinearStrain

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {s : ℝ // 0 < s}

private theorem doubleVisitPhase_re_im_st (d : Pos) (c : X) (ξ : StrongDual ℝ X) (x : X) :
    let d₀ := registeredPrimaryWidth d
    let w : ℝ := (d : ℝ) ^ 2
    (doubleVisitPhase d₀ c ξ x).re = Real.cos (GaussianPrimary.phase ξ c x / w) ∧
    (doubleVisitPhase d₀ c ξ x).im = Real.sin (GaussianPrimary.phase ξ c x / w) := by
  intro d₀ w
  have hw : w ≠ 0 := pow_ne_zero 2 d.property.ne'
  have hsq : (d₀ : ℝ) ^ 2 = 2 * w := registeredPrimaryWidth_sq d
  have harg : (2 : ℂ) * (Complex.I * ((ξ (x - c) / (2 * w) : ℝ) : ℂ)) =
      ((ξ (x - c) / w : ℝ) : ℂ) * Complex.I := by
    have hr : (2 : ℝ) * (ξ (x - c) / (2 * w)) = ξ (x - c) / w := by
      field_simp [hw]
    calc
      (2 : ℂ) * (Complex.I * ((ξ (x - c) / (2 * w) : ℝ) : ℂ))
          = (((2 : ℝ) * (ξ (x - c) / (2 * w)) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
      _ = ((ξ (x - c) / w : ℝ) : ℂ) * Complex.I := by rw [hr]
  have hexp : doubleVisitPhase d₀ c ξ x = Complex.exp (((ξ (x - c) / w : ℝ) : ℂ) * Complex.I) := by
    unfold doubleVisitPhase materialIntegerPhase
    rw [Finsupp.prod_single_index (zpow_zero _),
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hsq, ← Complex.exp_nat_mul]
    exact congrArg Complex.exp harg
  rw [hexp]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

/-- Unconditional `ForcingJet` for the complex primary carrier
`doubleVisitPhase (registeredPrimaryWidth d) c ξ` at squared width `δ = d^2`, with constant
`2 * (max 1 freq) ^ m` whenever `‖ξ‖ ≤ freq`. -/
theorem doubleVisitPhase_forcingJet (d : Pos) (c : X) (ξ : StrongDual ℝ X)
    (m : ℕ) {O : Set X} (opO : IsOpen O) {freq : ℝ} (hξ : ‖ξ‖ ≤ freq) :
    let w : Pos := ⟨(d : ℝ) ^ 2, pow_pos d.property 2⟩
    ForcingJet m w O O (doubleVisitPhase (registeredPrimaryWidth d) c ξ) (2 * (max 1 freq) ^ m) := by
  intro w
  let reL : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  let imL : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I
  have hreL : ‖reL‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro r
    simp [reL]
  have himL : ‖imL‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro r
    simp [imL]
  have hmax : max 1 ‖ξ‖ ≤ max 1 freq := max_le_max_left 1 hξ
  have hpow : (max 1 ‖ξ‖) ^ m ≤ (max 1 freq) ^ m :=
    pow_le_pow_left₀ (le_max_of_le_left zero_le_one) hmax m
  have hcos := spatialPrimary_affine_trig Real.cos Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
    ξ c w m O O
  have hsin := spatialPrimary_affine_trig Real.sin Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one
    ξ c w m O O
  have hreJet : ForcingJet m w O O (fun x => reL (Real.cos (GaussianPrimary.phase ξ c x / (w : ℝ))))
      ((max 1 freq) ^ m) :=
    (ForcingJet.linear opO Subset.rfl reL hcos).increase
      ((mul_le_of_le_one_left (pow_nonneg (le_max_of_le_left zero_le_one) m) hreL).trans hpow)
  have himJet : ForcingJet m w O O (fun x => imL (Real.sin (GaussianPrimary.phase ξ c x / (w : ℝ))))
      ((max 1 freq) ^ m) :=
    (ForcingJet.linear opO Subset.rfl imL hsin).increase
      ((mul_le_of_le_one_left (pow_nonneg (le_max_of_le_left zero_le_one) m) himL).trans hpow)
  have hsum := ForcingJet.add opO Subset.rfl hreJet himJet
  have htwo : (max 1 freq) ^ m + (max 1 freq) ^ m = 2 * (max 1 freq) ^ m := by ring
  rw [htwo] at hsum
  refine ForcingJet.congr opO Subset.rfl hsum ?_
  intro x _
  have hri := doubleVisitPhase_re_im_st d c ξ x
  change doubleVisitPhase (registeredPrimaryWidth d) c ξ x =
    (Real.cos (GaussianPrimary.phase ξ c x / (w : ℝ)) : ℂ) +
      (Real.sin (GaussianPrimary.phase ξ c x / (w : ℝ))) • Complex.I
  rw [← hri.1, ← hri.2, Complex.real_smul]
  exact (Complex.re_add_im _).symm

/-- Depth-`S` reconstruction remainder bound on the owner chart: whenever the owner-chart linear
strain factors locally as `(d^2 * (d / buffer)^S) • row a d'` with `S ≥ nativeGridFeedbackDepth n r + 1`,
`d / buffer ≤ h ^ (physicalFeedbackMargin r)`, and bounded `δObs`-jets on `row`, the exact
owner-chart linear strain inequality holds for every `γ ≤ 4` (in particular `γ = 2` and `γ = 4`). -/
theorem owner_homogeneous_strain_of_depth_reconstruction
    (ob : OpenPartialHomeomorph M X) (σ : ℝ) (F f : M → Y) (body : Set M)
    (m r S : ℕ) (hS : nativeGridFeedbackDepth n r + 1 ≤ S)
    (d buffer : Pos) (hd1 : (d : ℝ) ≤ 1)
    {h δObs E γ : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hE : 0 ≤ E) (hγ : γ ≤ 4)
    (ratio : (d : ℝ) / (buffer : ℝ) ≤ h ^ (physicalFeedbackMargin r))
    (row : X → X → X → ℝ)
    (reconstructed : ∀ x ∈ ob '' body, ∀ a d' : X,
      (fun w => quarticPacketComponent ob a d' (linearStrain (I := IM) σ F f) w) =ᶠ[𝓝 x]
        (((d : ℝ) ^ 2 * ((d : ℝ) / (buffer : ℝ)) ^ S) • row a d'))
    (smooth : ∀ x ∈ ob '' body, ∀ a d' : X, ContDiffAt ℝ m (row a d') x)
    (jets : ∀ x ∈ ob '' body, ∀ q' ≤ m, ∀ a d' : X,
      δObs ^ q' * ‖iteratedFDeriv ℝ q' (row a d') x‖ ≤ E * ‖a‖ * ‖d'‖) :
    ∀ x ∈ ob '' body, ∀ q' ≤ m, ∀ a d' : X,
      δObs ^ q' * ‖iteratedFDeriv ℝ q' (fun w => quarticPacketComponent ob a d'
        (linearStrain (I := IM) σ F f) w) x‖ ≤ (E * h ^ γ) * ‖a‖ * ‖d'‖ := by
  let gain := (d : ℝ) ^ 2 * ((d : ℝ) / (buffer : ℝ)) ^ S
  have hdb_nn : 0 ≤ (d : ℝ) / (buffer : ℝ) := div_nonneg d.property.le buffer.property.le
  have hgain_nn : 0 ≤ gain := mul_nonneg (sq_nonneg _) (pow_nonneg hdb_nn _)
  have hsq_le_one : (d : ℝ) ^ 2 ≤ 1 := pow_le_one₀ d.property.le hd1
  have hmargin : γ ≤ physicalFeedbackMargin r * (S : ℝ) := by
    have hspec := (nativeGridFeedbackDepth_spec n r).1
    have hSreal : ((nativeGridFeedbackDepth n r + 1 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hmul := mul_le_mul_of_nonneg_left hSreal (physicalFeedbackMargin_pos r).le
    linarith only [hγ, hspec, hmul]
  have hgain_le : gain ≤ h ^ γ := calc
    gain ≤ ((d : ℝ) / (buffer : ℝ)) ^ S :=
      mul_le_of_le_one_left (pow_nonneg hdb_nn _) hsq_le_one
    _ ≤ (h ^ (physicalFeedbackMargin r)) ^ S := pow_le_pow_left₀ hdb_nn ratio S
    _ = h ^ (physicalFeedbackMargin r * (S : ℝ)) := (Real.rpow_mul_natCast hh.le _ _).symm
    _ ≤ h ^ γ := Real.rpow_le_rpow_of_exponent_ge hh h1 hmargin
  intro x hx q' hq' a d'
  have hreg : ContDiffAt ℝ q' (row a d') x :=
    (smooth x hx a d').of_le (by exact_mod_cast hq')
  have hgerm : (fun w => quarticPacketComponent ob a d' (linearStrain (I := IM) σ F f) w) =ᶠ[𝓝 x]
      (fun w => gain • row a d' w) := reconstructed x hx a d'
  rw [(hgerm.iteratedFDeriv ℝ q').eq_of_nhds, iteratedFDeriv_const_smul_apply' hreg,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hgain_nn]
  calc
    δObs ^ q' * (gain * ‖iteratedFDeriv ℝ q' (row a d') x‖)
        = gain * (δObs ^ q' * ‖iteratedFDeriv ℝ q' (row a d') x‖) := by ring
    _ ≤ gain * (E * ‖a‖ * ‖d'‖) := mul_le_mul_of_nonneg_left (jets x hx q' hq' a d') hgain_nn
    _ ≤ h ^ γ * (E * ‖a‖ * ‖d'‖) :=
      mul_le_mul_of_nonneg_right hgain_le (mul_nonneg (mul_nonneg hE (norm_nonneg _)) (norm_nonneg _))
    _ = (E * h ^ γ) * ‖a‖ * ‖d'‖ := by ring

/-- For a `FixedGaussianSite` whose local real field agrees with
`PrimaryGaussianTransport.reconstructedPosition`, the owner-chart linear strain equals
`2 * homogeneousStress j G C · (t - R · (B · t))`, so a depth-`S` factorization of that
kernel stress immediately yields the owner-chart linear strain bound for every `γ ≤ 4`. -/
theorem owner_homogeneous_strain_of_reconstructed_gaussian
    {S : Type*} {k : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (gs : FixedGaussianSite n M) (F : M → Y) (smoothF : ContMDiff IM IY ∞ F)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (σ α : ℝ) (hσ : σ ≠ 0) (C : X → X)
    (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    {Ω : Set X} (opΩ : IsOpen Ω) (hbuf : gs.footprint ⊆ Ω) (hΩ : Ω ⊆ gs.chart.target)
    (source : PhysicalShapeRowSource σ α (F ∘ (gs.chart.symm : X → M))
      frame strength Ω)
    (imm : ∀ x ∈ Ω, Function.Injective (fderiv ℝ (F ∘ (gs.chart.symm : X → M)) x))
    (hC : ContDiffOn ℝ ∞ C Ω) (hframe : ContDiffOn ℝ ∞ frame Ω) (hstr : ContDiffOn ℝ ∞ strength Ω)
    (hnorm : ∀ x ∈ Ω, ∀ v : E k,
      frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ (F ∘ (gs.chart.symm : X → M)) x).toLinearMap)ᗮ)
    (hplaced : EqOn gs.localReal
      (PrimaryGaussianTransport.reconstructedPosition j σ (F ∘ (gs.chart.symm : X → M)) C frame strength) Ω)
    (body : Set M) (hbody : gs.chart '' body ⊆ gs.footprint)
    (m r depthS : ℕ) (hS : nativeGridFeedbackDepth n r + 1 ≤ depthS)
    (buffer : Pos) (hd1 : (gs.width : ℝ) ≤ 1)
    {h δObs E γ : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hE : 0 ≤ E) (hγ : γ ≤ 4)
    (ratio : (gs.width : ℝ) / (buffer : ℝ) ≤ h ^ (physicalFeedbackMargin r))
    (row : X → X → X → ℝ)
    (hkernel : ∀ x ∈ gs.footprint, ∀ a d' : X,
      let G := F ∘ (gs.chart.symm : X → M)
      let B := physicalMaterialShapeRow j σ G frame strength
      let R := fun z => metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B z)
      let t := j.symm (symmetricSquareProduct X a d')
      (fun z => 2 * PrimaryGaussianTransport.homogeneousStress j G C z (t - R z (B z t))) =ᶠ[𝓝 x]
        (((gs.width : ℝ) ^ 2 * ((gs.width : ℝ) / (buffer : ℝ)) ^ depthS) • row a d'))
    (smoothRow : ∀ x ∈ gs.chart '' body, ∀ a d' : X, ContDiffAt ℝ m (row a d') x)
    (jetsRow : ∀ x ∈ gs.chart '' body, ∀ q' ≤ m, ∀ a d' : X,
      δObs ^ q' * ‖iteratedFDeriv ℝ q' (row a d') x‖ ≤ E * ‖a‖ * ‖d'‖) :
    ∀ x ∈ gs.chart '' body, ∀ q' ≤ m, ∀ a d' : X,
      δObs ^ q' * ‖iteratedFDeriv ℝ q' (fun w => quarticPacketComponent gs.chart a d'
        (linearStrain (I := IM) σ F gs.realPosition) w) x‖ ≤ (E * h ^ γ) * ‖a‖ * ‖d'‖ := by
  have hproj := PrimaryGaussianTransport.placed_source_projection_eq_kernel gs F smoothF
    j σ α hσ C frame strength opΩ hbuf hΩ source imm hC hframe hstr hnorm hplaced
  apply owner_homogeneous_strain_of_depth_reconstruction gs.chart σ F gs.realPosition body
    m r depthS hS gs.width buffer hd1 hh h1 hE hγ ratio row _ smoothRow jetsRow
  intro x hx a d'
  have hxf : x ∈ gs.footprint := hbody hx
  have hxt : x ∈ gs.chart.target := gs.footprintIn hxf
  have hsrc : (fun w => quarticPacketComponent gs.chart a d'
      (linearStrain (I := IM) σ F gs.realPosition) w) =ᶠ[𝓝 x]
      gs.sourceProjection F σ a d' :=
    Filter.eventuallyEq_of_mem (gs.chart.open_target.mem_nhds hxt) (gs.sourceProjection_eqOn F σ a d')
  exact (hsrc.trans (hproj x hxf a d')).trans (hkernel x hxf a d')

end OwnerChartLinearStrain

/-! ### Section 3b: Delayed / terminal homogeneous return packets on the owner chart -/

section TerminalHomogeneousStrain

open GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "Pos" => {s : ℝ // 0 < s}

private theorem zero_rows_principal {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare X) (a d' y : X) :
    integerReturnPrincipal j ((0 : X → StrongDual ℝ S), (0 : X → StrongDual ℝ S)) a d' y = 0 := by
  simp [integerReturnPrincipal]

/-- Extract the exact owner-chart `linearStrain` derivative bound from a `ForcingJet` on the
complexified homogeneous linear strain `(strain f + i * strain g)` using
`ActualTerminalError.registered_terminal_real_strain` with zero principal (`rows = (0, 0)`). -/
theorem owner_homogeneous_strain_of_complex_defect
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (ob : OpenPartialHomeomorph M X)
    (σ : ℝ) (F f g : M → Y) {O : Set X} (opO : IsOpen O)
    (body : Set M) (hbody : ob '' body ⊆ O)
    (m : ℕ) (d : Pos) {δObs price E : ℝ}
    (hδ0 : 0 ≤ δObs) (hδLe : δObs ≤ (d : ℝ) ^ 2) (hprice : 0 ≤ price) (hE : 0 ≤ E)
    (hcomplex : ∀ a d' : X,
      let s := j.symm (symmetricSquareProduct X a d')
      ForcingJet m ⟨(d : ℝ) ^ 2, pow_pos d.property 2⟩ O O (fun y =>
        (quarticPacketComponent ob a d' (linearStrain (I := IM) σ F f) y : ℂ) +
        Complex.I * (quarticPacketComponent ob a d' (linearStrain (I := IM) σ F g) y : ℂ))
        (price * E * ‖s‖)) :
    ∀ x ∈ ob '' body, ∀ q' ≤ m, ∀ a d' : X,
      δObs ^ q' * ‖iteratedFDeriv ℝ q' (fun w => quarticPacketComponent ob a d'
        (linearStrain (I := IM) σ F f) w) x‖ ≤
        (registeredTerminalReaderPrice j price * E) * ‖a‖ * ‖d'‖ := by
  let rows : (X → StrongDual ℝ S) × (X → StrongDual ℝ S) := (0, 0)
  let phase : X → ℂ := fun _ => 0
  have hzero : ∀ a d' : X,
      let s := j.symm (symmetricSquareProduct X a d')
      ForcingJet m ⟨(d : ℝ) ^ 2, pow_pos d.property 2⟩ O O (fun y =>
        (quarticPacketComponent ob a d' (linearStrain (I := IM) σ F f) y : ℂ) +
        Complex.I * (quarticPacketComponent ob a d' (linearStrain (I := IM) σ F g) y : ℂ) -
        phase y * ((rows.1 y s : ℂ) + Complex.I * (rows.2 y s : ℂ))) (price * E * ‖s‖) := by
    intro a d' s
    refine ForcingJet.congr opO Subset.rfl (hcomplex a d') ?_
    intro y _
    simp [phase, rows]
  obtain ⟨_, err, _, hread, hslots, _⟩ :=
    registered_terminal_real_strain j ob σ F f g opO rows phase d hprice hE hzero
  intro x hx q' hq' a d'
  have hxO : x ∈ O := hbody hx
  have hEqOn : EqOn (fun w => quarticPacketComponent ob a d' (linearStrain (I := IM) σ F f) w)
      (fun w => err w a d') O := by
    intro y hy
    have h1 := hread y hy a d'
    have h0 : integerReturnPrincipal j rows a d' y = 0 := zero_rows_principal j a d' y
    rw [h0, mul_zero, Complex.zero_re, sub_zero] at h1
    exact h1
  have hgerm : (fun w => quarticPacketComponent ob a d' (linearStrain (I := IM) σ F f) w) =ᶠ[𝓝 x]
      (fun w => err w a d') :=
    Filter.eventuallyEq_of_mem (opO.mem_nhds hxO) hEqOn
  have hjet := (hslots m le_rfl a d').budget.2.2 q' hq' x hxO
  have hpow : δObs ^ q' ≤ ((d : ℝ) ^ 2) ^ q' := pow_le_pow_left₀ hδ0 hδLe q'
  rw [(hgerm.iteratedFDeriv ℝ q').eq_of_nhds]
  calc
    δObs ^ q' * ‖iteratedFDeriv ℝ q' (fun w => err w a d') x‖
        ≤ ((d : ℝ) ^ 2) ^ q' * ‖iteratedFDeriv ℝ q' (fun w => err w a d') x‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ (registeredTerminalReaderPrice j price * E) * ‖a‖ * ‖d'‖ := hjet

/-- General owner-chart homogeneous linear strain bound from a terminal projection readout
(`ActualTerminalProjection.registered_terminal_projection` +
`ActualTerminalStrain.registered_terminal_strain_jet` + `registered_terminal_real_strain`):
works on any open neighborhood `O ⊇ ob '' body` and any stress space `S`. -/
theorem owner_homogeneous_strain_of_terminal_projection
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (ob : OpenPartialHomeomorph M X)
    (σ : ℝ) (F f g : M → Y) {O : Set X} (opO : IsOpen O)
    (body : Set M) (hbody : ob '' body ⊆ O)
    (m : ℕ) (c : X) (d : Pos) (hd1 : (d : ℝ) ≤ 1)
    {δObs C D₀ E₀ : ℝ} (hδ0 : 0 ≤ δObs) (hδLe : δObs ≤ (d : ℝ) ^ 2)
    (hD0 : 0 ≤ D₀) (hE0 : 0 ≤ E₀)
    (A : X → S →L[ℝ] S) (B : S →L[ℝ] S) (K : Submodule ℝ S)
    (hmem : ∀ v, B v ∈ K) (hidem : ∀ y ∈ O, ∀ v, A y (A y v) = A y v)
    (hmoving : ForcingJet m ⟨(d : ℝ) ^ 2, pow_pos d.property 2⟩ O O A C)
    (hfixed : ‖B‖ ≤ C) (hsmall : ∀ y ∈ O, ‖A y - B‖ ≤ 1 / 2)
    (dst : X → K →L[ℝ] ℂ) (actual phase : X → ℂ) (gate : X → ℝ)
    (hkept : ∀ y, gate (c + (d : ℝ) • y) • dst y = dst y)
    (hsame : EqOn actual phase (tsupport gate))
    (hlast : ForcingJet m d univ univ (fun y => dst ((d : ℝ)⁻¹ • (y - c))) E₀)
    (hosc : ForcingJet m ⟨(d : ℝ) ^ 2, pow_pos d.property 2⟩ O O phase D₀)
    (hread : ∀ y ∈ O, ∀ a d' : X, ∀ q : K,
      A y q.val = A y (j.symm (symmetricSquareProduct X a d')) →
      (quarticPacketComponent ob a d' (linearStrain (I := IM) σ F f) y : ℂ) +
        Complex.I * (quarticPacketComponent ob a d' (linearStrain (I := IM) σ F g) y : ℂ) =
        -(2 * (actual y * dst ((d : ℝ)⁻¹ • (y - c)) q))) :
    let T := registeredTerminalTestPrice n S m C
    let price := registeredTerminalStrainPrice m D₀ T
    ∀ x ∈ ob '' body, ∀ q' ≤ m, ∀ a d' : X,
      δObs ^ q' * ‖iteratedFDeriv ℝ q' (fun w => quarticPacketComponent ob a d'
        (linearStrain (I := IM) σ F f) w) x‖ ≤
        (registeredTerminalReaderPrice j price * E₀) * ‖a‖ * ‖d'‖ := by
  intro T price
  have hC0 : 0 ≤ C := hmoving.budget.2.1
  have hT0 : 0 ≤ T := registered_terminal_test_price_nonneg m hC0
  have hprice0 : 0 ≤ price := by
    dsimp only [price, registeredTerminalStrainPrice]
    positivity
  apply owner_homogeneous_strain_of_complex_defect j ob σ F f g opO body hbody m d hδ0 hδLe hprice0 hE0
  intro a d' s
  have htest := registered_terminal_projection opO A B K hmem hidem hmoving hfixed hsmall s
  exact registered_terminal_strain_jet le_rfl opO c d hd1 A s dst actual phase _ gate
    hkept hsame hlast (fun y hy q hq => hread y hy a d' q hq) hosc htest

/-- Direct specialization to `ActualTerminalExit.registered_terminal_charged_strain` with zero
principal (`rows = (0, 0)`): turns a charged delayed homogeneous return packet `(∑ i, U i, ∑ i, V i)`
on a `MaterialHaarRoom` directly into the exact owner-chart `linearStrain` derivative bound
with exponent `γ = registeredTerminalLateExponent par depth`. -/
theorem owner_homogeneous_strain_of_charged_delayed_return
    {L Host : Type*} [Fintype L]
    {law : Host → ∀ k, MeasureTheory.Measure (NativeMarkSource 96 k)}
    {bodyH : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : X}
    {stage depth : ℕ}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law bodyH N₁ yc)
    (metricEq : N₁.metric = fun _ => registeredStressCoordinateMetric n)
    {ord : ℕ} {t B I : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t B I)
    (m : ℕ) (order : m + 1 ≤ ord) (w : Pos) (fit : (w : ℝ) ≤ 2 * t)
    (scale : (w : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    {A x : ℝ} {c z : X} (moment : RegisteredActualSlotMomentBound site par A x c z)
    (band : Real.sqrt (site.amplitude ^ x) ≤ Real.sqrt (site.amplitude ^ blockExponent stage))
    {ownerPt : X} {space : ℝ} (center : c ∈ closedBall ownerPt space)
    (buffer : closedBall ownerPt space ⊆ P.window)
    (D₀ : ℝ) (nonnegD : 0 ≤ D₀) (B₁ B₂ : ℝ)
    (body : Set M) :
    let h := site.amplitude
    let d : Pos := ⟨Real.sqrt (h ^ x), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let δ : Pos := ⟨(d : ℝ) ^ 2, pow_pos d.property 2⟩
    let mesh := Real.sqrt (h ^ blockExponent stage)
    let A₀ := (original_charged_chart_displacement_near site.atlas
      ⟨site.window, site.closed, site.inside⟩).choose_spec.2.choose
    let factor := 4 * ((n : ℝ) + 1) * (1 + A * (A * 2 + 2))
    let O := ball z (2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh)))
    let H := 1 + (4 * A₀ + 2 * A * factor) * ((n : ℝ) + 1) + 2 * Real.sqrt (n : ℝ)
    let C := registeredActualProjectionPrice n (m + 1) B I
    let T := registeredTerminalTestPrice n (StressCoordinateModel n) m C
    let cut := min (fixedSourceThreshold (C * H * (128 / 33)) (blockExponent stage / 640 - par.β) (1 / 2))
      (fixedSourceThreshold (1 * 1 * (128 / 33)) (blockExponent stage / 640 - par.β) (1 / 2))
    let price := registeredTerminalStrainPrice m D₀ T
    let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
    let K := (N₁.row c).ker
    let γ := registeredTerminalLateExponent par depth
    site.chart o '' body ⊆ O →
    O ⊆ closedBall ownerPt space → h ≤ cut →
    ∀ {δObs : ℝ}, 0 ≤ δObs → δObs ≤ (d : ℝ) ^ 2 →
    ∀ (seed : SchwartzMap X (K →L[ℝ] ℂ)) (inc : ℕ → SchwartzMap X (K →L[ℝ] ℂ))
      (balance : Fin (depth + 1 + 1) → SchwartzMap X (K →L[ℝ] ℂ))
      (actual phase : X → ℂ) (gate : X → ℝ),
    let pref := fun i : Fin (depth + 1 + 1) => registeredDelayedPrefix inc i.val
    let atEnd := Fin.last (depth + 1)
    let last := registeredDelayedRemainder seed balance pref atEnd
    ((∀ y, gate (c + (d : ℝ) • y) • last y = last y) ∧
      ForcingJet m d univ univ (fun y => last ((d : ℝ)⁻¹ • (y - c))) (B₁ * h ^ γ + B₂ * h ^ γ)) →
    EqOn actual phase (tsupport gate) → ForcingJet m δ O O phase D₀ →
    ∀ (U V : Fin (depth + 1) → M → Y),
    (∀ y ∈ O, ∀ a d' : X,
      let s := N₁.stress.symm (symmetricSquareProduct X a d')
      ∀ q : K, proj y q.val = proj y s →
        let aPt := (d : ℝ)⁻¹ • (y - c)
        (quarticPacketComponent (site.chart o) a d' (linearStrain (I := IM) site.σ site.reference (∑ i, U i)) y : ℂ) +
        Complex.I * (quarticPacketComponent (site.chart o) a d' (linearStrain (I := IM) site.σ site.reference (∑ i, V i)) y : ℂ) =
          -(2 * (actual y * (balance atEnd aPt q + (seed aPt q - pref atEnd aPt q))))) →
    ∀ pt ∈ site.chart o '' body, ∀ q' ≤ m, ∀ a d' : X,
      δObs ^ q' * ‖iteratedFDeriv ℝ q' (fun w' => quarticPacketComponent (site.chart o) a d'
        (linearStrain (I := IM) site.σ site.reference (∑ i, U i)) w') pt‖ ≤
        ((registeredTerminalReaderPrice N₁.stress price * (B₁ + B₂)) * h ^ γ) * ‖a‖ * ‖d'‖ := by
  intro h d δ mesh A₀ factor O H C T cut price proj K γ hbody hO hcut δObs hδ0 hδLe
    seed inc balance actual phase gate pref atEnd last hsrc hsame hosc U V hread
  obtain ⟨hprice0, _, hrun⟩ := registered_terminal_charged_strain (depth := depth)
    site par o P metricEq paid m order w fit scale moment band center buffer D₀ nonnegD B₁ B₂
  let rows : (X → StrongDual ℝ (StressCoordinateModel n)) × (X → StrongDual ℝ (StressCoordinateModel n)) := (0, 0)
  have hread' : ∀ y ∈ O, ∀ a d' : X,
      let s := N₁.stress.symm (symmetricSquareProduct X a d')
      ∀ q : K, proj y q.val = proj y s →
        let aPt := (d : ℝ)⁻¹ • (y - c)
        (quarticPacketComponent (site.chart o) a d' (linearStrain (I := IM) site.σ site.reference (∑ i, U i)) y : ℂ) +
        Complex.I * (quarticPacketComponent (site.chart o) a d' (linearStrain (I := IM) site.σ site.reference (∑ i, V i)) y : ℂ) -
        actual y * ((rows.1 y s : ℂ) + Complex.I * (rows.2 y s : ℂ)) =
          -(2 * (actual y * (balance atEnd aPt q + (seed aPt q - pref atEnd aPt q)))) := by
    intro y hy a d' s q hq aPt
    simpa [rows] using hread y hy a d' q hq
  obtain ⟨hE0, hdef⟩ := hrun hO hcut seed inc balance actual phase gate hsrc hsame hosc U V rows hread'
  have hcomplex : ∀ a d' : X,
      let s := N₁.stress.symm (symmetricSquareProduct X a d')
      ForcingJet m δ O O (fun y =>
        (quarticPacketComponent (site.chart o) a d' (linearStrain (I := IM) site.σ site.reference (∑ i, U i)) y : ℂ) +
        Complex.I * (quarticPacketComponent (site.chart o) a d' (linearStrain (I := IM) site.σ site.reference (∑ i, V i)) y : ℂ))
        (price * (B₁ * h ^ γ + B₂ * h ^ γ) * ‖s‖) := by
    intro a d' s
    refine ForcingJet.congr isOpen_ball Subset.rfl (hdef a d') ?_
    intro y _
    simp [rows]
  have hbound := owner_homogeneous_strain_of_complex_defect N₁.stress (site.chart o) site.σ site.reference
    (∑ i, U i) (∑ i, V i) isOpen_ball body hbody m d hδ0 hδLe hprice0 hE0 hcomplex
  intro pt hpt q' hq' a d'
  refine (hbound pt hpt q' hq' a d').trans_eq ?_
  ring

end TerminalHomogeneousStrain

/-! ### Section 4: Unified end-to-end wiring back into `exists_same_site_primary_package_at_menu_and_failure` -/

section EndToEndPrimaryInstallation

variable {n q : ℕ} {M idx S F J : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- Same-site primary installation conclusion taking depth-`S` reconstruction remainders per slot
(eliminating `roomCapFit`, `strainMargin`, and the raw owner-chart `linearStrain` derivative
inequality from `SameSiteBlockDrawInstallable`). -/
def SameSiteReconstructionInstallable
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag)
    {r levels : ℕ} (m : ℕ) (par : PhysicalFeedbackParameters n r)
    (maxSheet maxSlot overlap : ℕ)
    (freq : ℝ) (base atom rowCoeff : Fin levels → ℝ)
    (count price : ForcingSeedRate) : Prop :=
  let depth := nativeGridFeedbackDepth n r
  let J₀ := quarticFeedbackOrder m depth
  let τ := par.β + par.η
  let e := blockExponent r
  ∃ limit : Pos, (limit : ℝ) < 1 ∧
    ∀ (site : MixedPhysicalSite Reg idx n M),
      site.atlas = ag → site.window = geometry.window →
      site.amplitude ≤ (limit : ℝ) →
    let baseSite := site.withBlockExponent r par.β par.beta_pos.le par.fine_width
    let h := site.amplitude
    let u : Pos := ⟨33 * h ^ (e / 2 - e / 640) / 128,
      div_pos (mul_pos pos33_st (Real.rpow_pos_of_pos site.positive _)) pos128_st⟩
    let s := fun t : Fin levels => (h ^ (e / 4096)) ^ t.val
    let d := fun t : Fin levels => (⟨bandWidth par levels h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let step := fun t => (⟨(d t : ℝ) * h ^ par.β,
      mul_pos (d t).property (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    ∀ {cnt : ℕ} {Room : Type uRoom} [Fintype Room], (Fin cnt ≃ Room) →
      ∀ (owner : Room → idx) (center : Room → X),
    (∀ i, closedBall (center i) (4 * (u : ℝ)) ⊆ (site.chart (owner i)).target) →
    (∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) →
    ∀ (K : Room → Set X) (compact : ∀ i, IsCompact (K i)) (sheets slots : Room → ℕ),
    (∀ i, sheets i ≤ maxSheet) → (∀ i, slots i ≤ maxSlot) →
    ∀ (family : Fin levels → PhysicalBand n M),
    let label := fun t => HistoryLayerLabels K compact sheets slots (step t)
    let U := total family s
    (∀ t, ∃ (locate : Fin (family t).count ↪ label t)
        (body : Fin (family t).count → Set M), ∀ p,
      let y := locate p
      let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
      let ob := site.chart (owner y.1)
      let O := ball (center y.1) (8 * (u : ℝ))
      (IsClosed (body p) ∧ body p ⊆ site.window (owner y.1) ∧
        tsupport ((family t).primary.realPosition p) ⊆ body p ∧
        tsupport ((family t).primary.imagPosition p) ⊆ body p ∧
        z ∈ closedBall (center y.1) (4 * (u : ℝ)) ∧
        ∀ x ∈ body p, ‖ob x - z‖ ≤ (d t : ℝ) * (2 / h ^ par.β)) ∧
      (family t).wavelength p = (d t : ℝ) ^ 2 ∧
      ∃ (wt : ℝ) (f g : M → Y),
        wt ∈ Ioc (0 : ℝ) (((step t : ℝ) / d t) ^ n * atom t) ∧
        (family t).primary.realPosition p = Real.sqrt wt • f ∧
        (family t).primary.imagPosition p = Real.sqrt wt • g ∧
        tsupport f ⊆ body p ∧ tsupport g ⊆ body p ∧
        O ⊆ ob.target ∧ 0 ≤ base t ∧
        ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
          SlowPair J₀ (registeredPrimaryWidth (d t)) z ξ O
            (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base t * h ^ (-par.η)) ∧
          ∃ (depthS : ℕ) (buffer : Pos) (row : X → X → X → ℝ),
            nativeGridFeedbackDepth n r + 1 ≤ depthS ∧
            (d t : ℝ) / (buffer : ℝ) ≤ h ^ (physicalFeedbackMargin r) ∧
            (∀ x ∈ ob '' body p, ∀ a d' : X,
              (fun w => quarticPacketComponent ob a d'
                (linearStrain (I := IM) site.σ site.reference f) w) =ᶠ[𝓝 x]
                (((d t : ℝ) ^ 2 * ((d t : ℝ) / (buffer : ℝ)) ^ depthS) • row a d')) ∧
            (∀ x ∈ ob '' body p, ∀ a d' : X, ContDiffAt ℝ m (row a d') x) ∧
            (∀ x ∈ ob '' body p, ∀ q' ≤ m, ∀ a d' : X,
              baseSite.δ ^ q' * ‖iteratedFDeriv ℝ q' (row a d') x‖ ≤
                rowCoeff t * ‖a‖ * ‖d'‖)) →
    let v : Pos := ⟨Real.sqrt (h ^ (e + 2 * par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∃ (φ : Reg → M → ℝ) (tune : Reg → ℝ),
      let live := baseSite.withMaterialPhases φ tune
      ∃ pkg : SameSitePrimaryPackage live m depth count price v τ,
        pkg.primary.selected = U ∧
        live.demand = site.demand ∧ live.reference = site.reference ∧
        live.chart = site.chart ∧ live.obs = site.obs ∧
        (∀ j', pkg.cover.primary j' = Sum.inl j'.val)

private theorem reconstruction_installable_of_block_draw
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag)
    {r levels : ℕ} (pos : 0 < levels) (m : ℕ) (par : PhysicalFeedbackParameters n r)
    (maxSheet maxSlot overlap : ℕ)
    (freq : ℝ) (base atom rowCoeff : Fin levels → ℝ) (rnn : ∀ t, 0 ≤ rowCoeff t)
    (count price : ForcingSeedRate)
    (hblock : SameSiteBlockDrawInstallable.{uRoom, _, _} ag geometry m par maxSheet maxSlot overlap
      freq base atom rowCoeff count price 2) :
    SameSiteReconstructionInstallable.{uRoom, _, _} ag geometry m par maxSheet maxSlot overlap
      freq base atom rowCoeff count price := by
  obtain ⟨lim, hlim1, hrun⟩ := hblock
  refine ⟨lim, hlim1, ?_⟩
  intro site hA hW hle _ _ _ _ _ _ cnt Room _ index owner center hball hover K compact sheets slots
    hs ha family _ _ hrec
  apply hrun site hA hW hle index owner center hball hover K compact sheets slots hs ha family
  intro t
  obtain ⟨locate, body, hp⟩ := hrec t
  refine ⟨locate, body, ?_⟩
  intro p
  obtain ⟨hgeo, hwave, wt, f, g, hwt, hrf, hig, htf, htg, hO, hbase, ξ, hξ, hslow,
    depthS, buffer, row, hS, hrat, hgerm, hsm, hjet⟩ := hp p
  refine ⟨hgeo, hwave, wt, f, g, hwt, hrf, hig, htf, htg, hO, hbase, ξ, hξ, hslow, ?_⟩
  have hd1 : (bandWidth par levels site.amplitude t.succ.val) ≤ 1 :=
    (bandWidth_sq_ge_blockDelta par pos site.positive site.small t).2
  exact owner_homogeneous_strain_of_depth_reconstruction (site.chart (owner (locate p).1))
    site.σ site.reference f (body p) m r depthS hS
    ⟨bandWidth par levels site.amplitude t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    buffer hd1 site.positive site.small (rnn t) (by norm_num : (2 : ℝ) ≤ 4) hrat
    row hgerm hsm hjet

/-- End-to-end same-site primary package from a capacity-wrapped `MenuReceipt` and depth-`S`
reconstruction remainders: eliminates `roomCapFit`, `strainMargin`, and raw owner-chart
`linearStrain` derivative bounds completely. -/
theorem exists_same_site_primary_package_of_capacity_menu_and_reconstruction
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag)
    (collar : MaterialPhaseCollar ag geometry.window)
    {Tag : Type uTag} {Test : Type uTest} [Fintype Tag] [Fintype Test]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test}
    {mult nodes : ℕ → ℕ} {required : HistoryFloor}
    {r k : ℕ} {plan : SpatialGridPriceBook}
    (receipt : MenuReceipt (q := q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit (HistoryMenu.withPrimaryCapacity menu mult nodes)) required r k plan)
    {levels : ℕ} (pos : 0 < levels) (maxSheet maxSlot overlap : ℕ)
    (hsched : (levels * normalRegionCount n (Fintype.card idx) overlap) * maxSheet * maxSlot ≤
      mult r * nodes r)
    (freq : ℝ) (base atom rowCoeff : Fin levels → ℝ)
    (an : ∀ t, 0 ≤ atom t) (rnn : ∀ t, 0 ≤ rowCoeff t) :
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let rawRates := fun i => MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis ag geometry r m rawRates (plan.seed r)
    let R := fun i => (rawRates i).buffered
    let cost := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let book := prepaidGridBook (κ := Reg) («ι» := idx) (q := q) (M := M)
      j dual basis m depth R cost (nativeGridCountRate idx n)
    SameSiteReconstructionInstallable.{uRoom, _, _} ag geometry m par maxSheet maxSlot overlap
      freq base atom rowCoeff (plan.seed r).primaryCount (book.2 0) := by
  intro m depth rawRates par R cost book
  have hcap := roomCapFit_of_capacity_menu menu mult nodes r k (plan.quoteHistory r)
    n (Fintype.card idx) levels maxSheet maxSlot overlap hsched
  have hmargin := pricedGridParameters_primary_strain_margin_two (q := q)
    j dual basis ag geometry r m rawRates (plan.seed r)
  exact reconstruction_installable_of_block_draw ag geometry pos m par
    maxSheet maxSlot overlap freq base atom rowCoeff rnn
    (plan.seed r).primaryCount (book.2 0)
    (exists_same_site_primary_package_at_menu_and_failure (q := q)
      j dual basis ag geometry collar receipt pos maxSheet maxSlot overlap hcap
      freq base atom rowCoeff an rnn 2 hmargin)

/-- End-to-end same-site primary package from an **unmodified** `MenuReceipt` whose tags `t₁, t₂`
pay the multiplicity and node capacities, together with depth-`S` reconstruction remainders. -/
theorem exists_same_site_primary_package_of_menu_tags_and_reconstruction
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag)
    (collar : MaterialPhaseCollar ag geometry.window)
    {Tag : Type uTag} {Test : Type uTest} [Fintype Tag] [Fintype Test]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test} {required : HistoryFloor}
    {r k : ℕ} {plan : SpatialGridPriceBook}
    (receipt : MenuReceipt (q := q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit menu) required r k plan)
    {levels : ℕ} (pos : 0 < levels) (maxSheet maxSlot overlap : ℕ)
    (t₁ t₂ : Tag)
    (hmult : levels * normalRegionCount n (Fintype.card idx) overlap ≤
      (menu r (plan.quoteHistory r) k t₁).multiplicity)
    (hnodes : maxSheet * maxSlot ≤ (menu r (plan.quoteHistory r) k t₂).nodes)
    (freq : ℝ) (base atom rowCoeff : Fin levels → ℝ)
    (an : ∀ t, 0 ≤ atom t) (rnn : ∀ t, 0 ≤ rowCoeff t) :
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let rawRates := fun i => MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis ag geometry r m rawRates (plan.seed r)
    let R := fun i => (rawRates i).buffered
    let cost := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let book := prepaidGridBook (κ := Reg) («ι» := idx) (q := q) (M := M)
      j dual basis m depth R cost (nativeGridCountRate idx n)
    SameSiteReconstructionInstallable.{uRoom, _, _} ag geometry m par maxSheet maxSlot overlap
      freq base atom rowCoeff (plan.seed r).primaryCount (book.2 0) := by
  intro m depth rawRates par R cost book
  have hcap := roomCapFit_of_menu_tags menu r k (plan.quoteHistory r)
    n (Fintype.card idx) levels maxSheet maxSlot overlap t₁ t₂ hmult hnodes
  have hmargin := pricedGridParameters_primary_strain_margin_two (q := q)
    j dual basis ag geometry r m rawRates (plan.seed r)
  exact reconstruction_installable_of_block_draw ag geometry pos m par
    maxSheet maxSlot overlap freq base atom rowCoeff rnn
    (plan.seed r).primaryCount (book.2 0)
    (exists_same_site_primary_package_at_menu_and_failure (q := q)
      j dual basis ag geometry collar receipt pos maxSheet maxSlot overlap hcap
      freq base atom rowCoeff an rnn 2 hmargin)

end EndToEndPrimaryInstallation

/-! ### Section 4b: Unified end-to-end wiring for delayed / terminal homogeneous return packets -/

section EndToEndTerminalReturn

variable {n q : ℕ} {M idx F J : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- Same-site primary installation conclusion taking per-slot terminal homogeneous projection
readouts (with `doubleVisitPhase` carrier `ForcingJet`, `ob '' body p ⊆ O`, and
`baseSite.δ ≤ (d t)^2` all discharged internally). -/
def SameSiteTerminalReturnInstallable
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag)
    {r levels : ℕ} (m : ℕ) (par : PhysicalFeedbackParameters n r)
    (maxSheet maxSlot overlap : ℕ)
    (freq projCap : ℝ) (base atom tailCoeff : Fin levels → ℝ)
    (count price : ForcingSeedRate) (γ : ℝ) : Prop :=
  let depth := nativeGridFeedbackDepth n r
  let J₀ := quarticFeedbackOrder m depth
  let τ := par.β + par.η
  let e := blockExponent r
  ∃ limit : Pos, (limit : ℝ) < 1 ∧
    ∀ (site : MixedPhysicalSite Reg idx n M),
      site.atlas = ag → site.window = geometry.window →
      site.amplitude ≤ (limit : ℝ) →
    let baseSite := site.withBlockExponent r par.β par.beta_pos.le par.fine_width
    let h := site.amplitude
    let u : Pos := ⟨33 * h ^ (e / 2 - e / 640) / 128,
      div_pos (mul_pos pos33_st (Real.rpow_pos_of_pos site.positive _)) pos128_st⟩
    let s := fun t : Fin levels => (h ^ (e / 4096)) ^ t.val
    let d := fun t : Fin levels => (⟨bandWidth par levels h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let step := fun t => (⟨(d t : ℝ) * h ^ par.β,
      mul_pos (d t).property (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    ∀ {cnt : ℕ} {Room : Type uRoom} [Fintype Room], (Fin cnt ≃ Room) →
      ∀ (owner : Room → idx) (center : Room → X),
    (∀ i, closedBall (center i) (4 * (u : ℝ)) ⊆ (site.chart (owner i)).target) →
    (∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) →
    ∀ (K : Room → Set X) (compact : ∀ i, IsCompact (K i)) (sheets slots : Room → ℕ),
    (∀ i, sheets i ≤ maxSheet) → (∀ i, slots i ≤ maxSlot) →
    ∀ (family : Fin levels → PhysicalBand n M),
    let label := fun t => HistoryLayerLabels K compact sheets slots (step t)
    let U := total family s
    (∀ t, ∃ (locate : Fin (family t).count ↪ label t)
        (body : Fin (family t).count → Set M), ∀ p,
      let y := locate p
      let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
      let ob := site.chart (owner y.1)
      let O := ball (center y.1) (8 * (u : ℝ))
      (IsClosed (body p) ∧ body p ⊆ site.window (owner y.1) ∧
        tsupport ((family t).primary.realPosition p) ⊆ body p ∧
        tsupport ((family t).primary.imagPosition p) ⊆ body p ∧
        z ∈ closedBall (center y.1) (4 * (u : ℝ)) ∧
        ∀ x ∈ body p, ‖ob x - z‖ ≤ (d t : ℝ) * (2 / h ^ par.β)) ∧
      (family t).wavelength p = (d t : ℝ) ^ 2 ∧
      ∃ (wt : ℝ) (f g : M → Y),
        wt ∈ Ioc (0 : ℝ) (((step t : ℝ) / d t) ^ n * atom t) ∧
        (family t).primary.realPosition p = Real.sqrt wt • f ∧
        (family t).primary.imagPosition p = Real.sqrt wt • g ∧
        tsupport f ⊆ body p ∧ tsupport g ⊆ body p ∧
        O ⊆ ob.target ∧ 0 ≤ base t ∧
        ∃ ξ : StrongDual ℝ X, ‖ξ‖ ≤ freq ∧
          SlowPair J₀ (registeredPrimaryWidth (d t)) z ξ O
            (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (base t * h ^ (-par.η)) ∧
          ∃ (A : X → S →L[ℝ] S) (B : S →L[ℝ] S) (kerS : Submodule ℝ S)
            (dst : X → kerS →L[ℝ] ℂ) (actual : X → ℂ) (gate : X → ℝ),
            (∀ v, B v ∈ kerS) ∧
            (∀ w ∈ O, ∀ v, A w (A w v) = A w v) ∧
            ForcingJet m ⟨(d t : ℝ) ^ 2, pow_pos (d t).property 2⟩ O O A projCap ∧
            ‖B‖ ≤ projCap ∧
            (∀ w ∈ O, ‖A w - B‖ ≤ 1 / 2) ∧
            (∀ w, gate (z + (d t : ℝ) • w) • dst w = dst w) ∧
            EqOn actual (doubleVisitPhase (registeredPrimaryWidth (d t)) z ξ) (tsupport gate) ∧
            ForcingJet m (d t) univ univ (fun w => dst ((d t : ℝ)⁻¹ • (w - z)))
              (tailCoeff t * h ^ γ) ∧
            (∀ w ∈ O, ∀ a d' : X, ∀ qv : kerS,
              A w qv.val = A w (j.symm (symmetricSquareProduct X a d')) →
              (quarticPacketComponent ob a d' (linearStrain (I := IM) site.σ site.reference f) w : ℂ) +
                Complex.I * (quarticPacketComponent ob a d'
                  (linearStrain (I := IM) site.σ site.reference g) w : ℂ) =
                -(2 * (actual w * dst ((d t : ℝ)⁻¹ • (w - z)) qv)))) →
    let v : Pos := ⟨Real.sqrt (h ^ (e + 2 * par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∃ (φ : Reg → M → ℝ) (tune : Reg → ℝ),
      let live := baseSite.withMaterialPhases φ tune
      ∃ pkg : SameSitePrimaryPackage live m depth count price v τ,
        pkg.primary.selected = U ∧
        live.demand = site.demand ∧ live.reference = site.reference ∧
        live.chart = site.chart ∧ live.obs = site.obs ∧
        (∀ j', pkg.cover.primary j' = Sum.inl j'.val)

private theorem body_image_subset_room_ball
    {r levels : ℕ} (par : PhysicalFeedbackParameters n r) {h : ℝ} (u : Pos)
    (hflight : ∀ t : Fin levels, bandWidth par levels h t.succ.val * (2 / h ^ par.β) ≤ (u : ℝ))
    (ob : OpenPartialHomeomorph M X) (body : Set M) (center z : X) (t : Fin levels)
    (hz : z ∈ closedBall center (4 * (u : ℝ)))
    (hnear : ∀ x ∈ body, ‖ob x - z‖ ≤ bandWidth par levels h t.succ.val * (2 / h ^ par.β)) :
    ob '' body ⊆ ball center (8 * (u : ℝ)) := by
  rintro _ ⟨x, hx, rfl⟩
  have h1 : dist (ob x) z ≤ (u : ℝ) := by
    rw [dist_eq_norm]
    exact (hnear x hx).trans (hflight t)
  have h2 : dist z center ≤ 4 * (u : ℝ) := mem_closedBall.mp hz
  have hup : 0 < (u : ℝ) := u.property
  exact mem_ball.mpr ((dist_triangle (ob x) z center).trans_lt (by linarith only [h1, h2, hup]))

private theorem terminal_return_installable_of_block_draw
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag)
    {r levels : ℕ} (pos : 0 < levels) (m : ℕ) (par : PhysicalFeedbackParameters n r)
    (maxSheet maxSlot overlap : ℕ)
    (freq projCap : ℝ)
    (base atom tailCoeff : Fin levels → ℝ) (tnn : ∀ t, 0 ≤ tailCoeff t)
    (count price : ForcingSeedRate) (γ : ℝ)
    (hblock : SameSiteBlockDrawInstallable.{uRoom, _, _} ag geometry m par maxSheet maxSlot overlap
      freq base atom
      (fun t => registeredTerminalReaderPrice j
        (registeredTerminalStrainPrice m (2 * (max 1 freq) ^ m)
          (registeredTerminalTestPrice n S m projCap)) * tailCoeff t)
      count price γ) :
    SameSiteTerminalReturnInstallable.{uRoom, _, _} j ag geometry m par maxSheet maxSlot overlap
      freq projCap base atom tailCoeff count price γ := by
  obtain ⟨lim, hlim1, hrun⟩ := hblock
  obtain ⟨entry, hready⟩ := history_cluster_collar par (δ := 1) one_pos 1 le_rfl
  let cap : Pos := ⟨min (lim : ℝ) (entry : ℝ), lt_min lim.property entry.property⟩
  refine ⟨cap, (min_le_left _ _).trans_lt hlim1, ?_⟩
  intro site hA hW hle _ _ u _ _ _ cnt Room _ index owner center hball hover K compact sheets slots
    hs ha family _ _ hterm
  have hle_lim : site.amplitude ≤ (lim : ℝ) := hle.trans (min_le_left _ _)
  have hle_entry : site.amplitude ≤ (entry : ℝ) := hle.trans (min_le_right _ _)
  obtain ⟨_, hhalo, _, hreach⟩ := hready site.amplitude site.positive hle_entry
  have hflight (t : Fin levels) :
      bandWidth par levels site.amplitude t.succ.val * (2 / site.amplitude ^ par.β) ≤ (u : ℝ) := by
    have hhi := (band_range par pos site.positive site.small t.succ.val
      (Nat.le_of_lt_succ t.succ.isLt)).2.2.1
    exact (hreach ⟨bandWidth par levels site.amplitude t.succ.val,
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ hhi).trans
      ((mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ (1 + 1) * 2)
        (Real.rpow_nonneg site.positive.le _)).trans hhalo)
  apply hrun site hA hW hle_lim index owner center hball hover K compact sheets slots hs ha family
  intro t
  obtain ⟨locate, body, hp⟩ := hterm t
  refine ⟨locate, body, ?_⟩
  intro p
  obtain ⟨hgeo, hwave, wt, f, g, hwt, hrf, hig, htf, htg, hO, hbase, ξ, hξ, hslow,
    A, B, kerS, dst, actual, gate, hmem, hidem, hmoving, hfixed, hsmall, hkept, hsame, hlast, hread⟩ :=
    hp p
  refine ⟨hgeo, hwave, wt, f, g, hwt, hrf, hig, htf, htg, hO, hbase, ξ, hξ, hslow, ?_⟩
  let dPos : Pos := ⟨bandWidth par levels site.amplitude t.succ.val,
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let z := physicalLatticeSite ((dPos : ℝ) * site.amplitude ^ par.β) (locate p).2.2.1.val
  have hbw := bandWidth_sq_ge_blockDelta par pos site.positive site.small t
  have hbodySub : site.chart (owner (locate p).1) '' body p ⊆ ball (center (locate p).1) (8 * (u : ℝ)) :=
    body_image_subset_room_ball par u hflight
      (site.chart (owner (locate p).1)) (body p) (center (locate p).1) z t hgeo.2.2.2.2.1 hgeo.2.2.2.2.2
  have hosc := doubleVisitPhase_forcingJet dPos z ξ m
    (O := ball (center (locate p).1) (8 * (u : ℝ))) isOpen_ball hξ
  have hD0 : 0 ≤ 2 * (max 1 freq) ^ m := by
    have : 0 ≤ max 1 freq := le_max_of_le_left zero_le_one
    positivity
  have hE0 : 0 ≤ tailCoeff t * site.amplitude ^ γ :=
    mul_nonneg (tnn t) (Real.rpow_nonneg site.positive.le γ)
  have hδ0 : 0 ≤ (site.withBlockExponent r par.β par.beta_pos.le par.fine_width).δ :=
    Real.rpow_nonneg site.positive.le _
  have hδLe : (site.withBlockExponent r par.β par.beta_pos.le par.fine_width).δ ≤ (dPos : ℝ) ^ 2 :=
    hbw.1
  have hstrain := owner_homogeneous_strain_of_terminal_projection j (site.chart (owner (locate p).1))
    site.σ site.reference f g isOpen_ball (body p) hbodySub m z dPos hbw.2 hδ0 hδLe hD0 hE0
    A B kerS hmem hidem hmoving hfixed hsmall dst actual
    (doubleVisitPhase (registeredPrimaryWidth dPos) z ξ) gate hkept hsame hlast hosc hread
  intro x hx q' hq' a d'
  refine (hstrain x hx q' hq' a d').trans_eq ?_
  ring

/-- End-to-end same-site primary package from a capacity-wrapped `MenuReceipt` and per-slot
terminal homogeneous return packets at any exponent `γ ≥ 33 / 20` (for example
`γ = registeredTerminalLateExponent par depth` obtained before the state from
`pricedGridParameters_exists_terminal_depth`): eliminates `roomCapFit`, `strainMargin`,
carrier `ForcingJet`, and raw owner-chart `linearStrain` derivative bounds completely. -/
theorem exists_same_site_primary_package_of_capacity_menu_and_terminal_return
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag)
    (collar : MaterialPhaseCollar ag geometry.window)
    {Tag : Type uTag} {Test : Type uTest} [Fintype Tag] [Fintype Test]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test}
    {mult nodes : ℕ → ℕ} {required : HistoryFloor}
    {r k : ℕ} {plan : SpatialGridPriceBook}
    (receipt : MenuReceipt (q := q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit (HistoryMenu.withPrimaryCapacity menu mult nodes)) required r k plan)
    {levels : ℕ} (pos : 0 < levels) (maxSheet maxSlot overlap : ℕ)
    (hsched : (levels * normalRegionCount n (Fintype.card idx) overlap) * maxSheet * maxSlot ≤
      mult r * nodes r)
    (freq projCap : ℝ) (hproj : 0 ≤ projCap)
    (base atom tailCoeff : Fin levels → ℝ)
    (an : ∀ t, 0 ≤ atom t) (tnn : ∀ t, 0 ≤ tailCoeff t)
    {γ : ℝ} (hγ : (33 / 20 : ℝ) ≤ γ) :
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let rawRates := fun i => MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis ag geometry r m rawRates (plan.seed r)
    let R := fun i => (rawRates i).buffered
    let cost := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let book := prepaidGridBook (κ := Reg) («ι» := idx) (q := q) (M := M)
      j dual basis m depth R cost (nativeGridCountRate idx n)
    SameSiteTerminalReturnInstallable.{uRoom, _, _} j ag geometry m par maxSheet maxSlot overlap
      freq projCap base atom tailCoeff (plan.seed r).primaryCount (book.2 0) γ := by
  intro m depth rawRates par R cost book
  have hcap := roomCapFit_of_capacity_menu menu mult nodes r k (plan.quoteHistory r)
    n (Fintype.card idx) levels maxSheet maxSlot overlap hsched
  have hmargin := pricedGridParameters_primary_strain_margin (q := q)
    j dual basis ag geometry r m rawRates (plan.seed r) hγ
  have hsnn : ∀ t, 0 ≤ registeredTerminalReaderPrice j
      (registeredTerminalStrainPrice m (2 * (max 1 freq) ^ m)
        (registeredTerminalTestPrice n S m projCap)) * tailCoeff t := by
    intro t
    have hD0 : 0 ≤ 2 * (max 1 freq) ^ m := by
      have : 0 ≤ max 1 freq := le_max_of_le_left zero_le_one
      positivity
    have hT0 : 0 ≤ registeredTerminalTestPrice n S m projCap :=
      registered_terminal_test_price_nonneg m hproj
    have hP0 : 0 ≤ registeredTerminalStrainPrice m (2 * (max 1 freq) ^ m)
        (registeredTerminalTestPrice n S m projCap) := by
      unfold registeredTerminalStrainPrice
      positivity
    exact mul_nonneg (registered_terminal_reader_nonneg j hP0) (tnn t)
  exact terminal_return_installable_of_block_draw j ag geometry pos m par
    maxSheet maxSlot overlap freq projCap base atom tailCoeff tnn
    (plan.seed r).primaryCount (book.2 0) γ
    (exists_same_site_primary_package_at_menu_and_failure (q := q)
      j dual basis ag geometry collar receipt pos maxSheet maxSlot overlap hcap
      freq base atom
      (fun t => registeredTerminalReaderPrice j
        (registeredTerminalStrainPrice m (2 * (max 1 freq) ^ m)
          (registeredTerminalTestPrice n S m projCap)) * tailCoeff t)
      an hsnn γ hmargin)

/-- End-to-end same-site primary package from an **unmodified** `MenuReceipt` whose tags `t₁, t₂`
pay the multiplicity and node capacities, together with per-slot terminal homogeneous return
packets at any exponent `γ ≥ 33 / 20`. -/
theorem exists_same_site_primary_package_of_menu_tags_and_terminal_return
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag)
    (collar : MaterialPhaseCollar ag geometry.window)
    {Tag : Type uTag} {Test : Type uTest} [Fintype Tag] [Fintype Test]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test} {required : HistoryFloor}
    {r k : ℕ} {plan : SpatialGridPriceBook}
    (receipt : MenuReceipt (q := q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit menu) required r k plan)
    {levels : ℕ} (pos : 0 < levels) (maxSheet maxSlot overlap : ℕ)
    (t₁ t₂ : Tag)
    (hmult : levels * normalRegionCount n (Fintype.card idx) overlap ≤
      (menu r (plan.quoteHistory r) k t₁).multiplicity)
    (hnodes : maxSheet * maxSlot ≤ (menu r (plan.quoteHistory r) k t₂).nodes)
    (freq projCap : ℝ) (hproj : 0 ≤ projCap)
    (base atom tailCoeff : Fin levels → ℝ)
    (an : ∀ t, 0 ≤ atom t) (tnn : ∀ t, 0 ≤ tailCoeff t)
    {γ : ℝ} (hγ : (33 / 20 : ℝ) ≤ γ) :
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let rawRates := fun i => MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis ag geometry r m rawRates (plan.seed r)
    let R := fun i => (rawRates i).buffered
    let cost := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let book := prepaidGridBook (κ := Reg) («ι» := idx) (q := q) (M := M)
      j dual basis m depth R cost (nativeGridCountRate idx n)
    SameSiteTerminalReturnInstallable.{uRoom, _, _} j ag geometry m par maxSheet maxSlot overlap
      freq projCap base atom tailCoeff (plan.seed r).primaryCount (book.2 0) γ := by
  intro m depth rawRates par R cost book
  have hcap := roomCapFit_of_menu_tags menu r k (plan.quoteHistory r)
    n (Fintype.card idx) levels maxSheet maxSlot overlap t₁ t₂ hmult hnodes
  have hmargin := pricedGridParameters_primary_strain_margin (q := q)
    j dual basis ag geometry r m rawRates (plan.seed r) hγ
  have hsnn : ∀ t, 0 ≤ registeredTerminalReaderPrice j
      (registeredTerminalStrainPrice m (2 * (max 1 freq) ^ m)
        (registeredTerminalTestPrice n S m projCap)) * tailCoeff t := by
    intro t
    have hD0 : 0 ≤ 2 * (max 1 freq) ^ m := by
      have : 0 ≤ max 1 freq := le_max_of_le_left zero_le_one
      positivity
    have hT0 : 0 ≤ registeredTerminalTestPrice n S m projCap :=
      registered_terminal_test_price_nonneg m hproj
    have hP0 : 0 ≤ registeredTerminalStrainPrice m (2 * (max 1 freq) ^ m)
        (registeredTerminalTestPrice n S m projCap) := by
      unfold registeredTerminalStrainPrice
      positivity
    exact mul_nonneg (registered_terminal_reader_nonneg j hP0) (tnn t)
  exact terminal_return_installable_of_block_draw j ag geometry pos m par
    maxSheet maxSlot overlap freq projCap base atom tailCoeff tnn
    (plan.seed r).primaryCount (book.2 0) γ
    (exists_same_site_primary_package_at_menu_and_failure (q := q)
      j dual basis ag geometry collar receipt pos maxSheet maxSlot overlap hcap
      freq base atom
      (fun t => registeredTerminalReaderPrice j
        (registeredTerminalStrainPrice m (2 * (max 1 freq) ^ m)
          (registeredTerminalTestPrice n S m projCap)) * tailCoeff t)
      an hsnn γ hmargin)

/-- End-to-end same-site primary package from a capacity-wrapped `MenuReceipt` and per-slot
terminal homogeneous return packets at an **automatically chosen pre-state terminal depth**
`termDepth ≥ 1` (eliminating `roomCapFit`, `strainMargin`, the `γ ≥ 33/20` side condition,
carrier `ForcingJet`, and raw owner-chart `linearStrain` derivative bounds completely). -/
theorem exists_same_site_primary_package_of_capacity_menu_at_terminal_depth
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag)
    (collar : MaterialPhaseCollar ag geometry.window)
    {Tag : Type uTag} {Test : Type uTest} [Fintype Tag] [Fintype Test]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test}
    {mult nodes : ℕ → ℕ} {required : HistoryFloor}
    {r k : ℕ} {plan : SpatialGridPriceBook}
    (receipt : MenuReceipt (q := q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit (HistoryMenu.withPrimaryCapacity menu mult nodes)) required r k plan)
    {levels : ℕ} (pos : 0 < levels) (maxSheet maxSlot overlap : ℕ)
    (hsched : (levels * normalRegionCount n (Fintype.card idx) overlap) * maxSheet * maxSlot ≤
      mult r * nodes r)
    (freq projCap : ℝ) (hproj : 0 ≤ projCap)
    (base atom tailCoeff : Fin levels → ℝ)
    (an : ∀ t, 0 ≤ atom t) (tnn : ∀ t, 0 ≤ tailCoeff t) :
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let rawRates := fun i => MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis ag geometry r m rawRates (plan.seed r)
    let R := fun i => (rawRates i).buffered
    let cost := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let book := prepaidGridBook (κ := Reg) («ι» := idx) (q := q) (M := M)
      j dual basis m depth R cost (nativeGridCountRate idx n)
    ∃ termDepth : ℕ, 1 ≤ termDepth ∧
      SameSiteTerminalReturnInstallable.{uRoom, _, _} j ag geometry m par maxSheet maxSlot overlap
        freq projCap base atom tailCoeff (plan.seed r).primaryCount (book.2 0)
        (registeredTerminalLateExponent par termDepth) := by
  intro m depth rawRates par R cost book
  obtain ⟨termDepth, hge, h33, _⟩ := pricedGridParameters_exists_terminal_depth (q := q)
    j dual basis ag geometry r m rawRates (plan.seed r)
  exact ⟨termDepth, hge,
    exists_same_site_primary_package_of_capacity_menu_and_terminal_return (q := q)
      j dual basis ag geometry collar receipt pos maxSheet maxSlot overlap hsched
      freq projCap hproj base atom tailCoeff an tnn h33⟩

end EndToEndTerminalReturn

end CriticalEmbedding.Feedback.PhysicalBand
