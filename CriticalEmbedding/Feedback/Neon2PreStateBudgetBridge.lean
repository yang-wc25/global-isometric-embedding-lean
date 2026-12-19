import CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
import CriticalEmbedding.Feedback.Neon2TwoScaleFourthAssembly
import CriticalEmbedding.Endpoint.InstalledQuarticEndpoint

/-!
# Stage-A / Stage-B Pure Pre-State Budget Bridge (`Neon2PreStateBudgetBridge`)

Eliminates Stage-A vs Stage-B circularity between `Neon2TwoBandRootEntrance`,
`Neon2TwoTierUnifiedBudget`, and `Neon2TwoBandDrivenClosure`:

1. **`twoTierTotalLossPure`** & **`twoTierSamplingPure`**:
   Closed-form formulas depending ONLY on `(n, r, m₀, L_cnt)` — **100% independent** of
   `atlas, win, j, β, basis, rawRates, C_prim, C_cnt, C_mean0, fee, extra₀, extra₁, C_P`,
   `chosen`, `quote`, `slots`, `angular`, and `Fout`!
2. **`twoTierSampling_eq_pure`**:
   Proves `twoTierSampling ... (twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee) extra₀ extra₁ C_P = twoTierSamplingPure n r m₀ L_cnt`,
   so Stage A of `Neon2TwoBandRootEntrance.prescribedMetricTarget_of_twoBand_radial_step` can fix
   `parAt k := twoTierSamplingPure n k (Checks.outputGrade (blockExponent (k + 1))) (twoBandPureLossCount n k)`
   BEFORE `shapeOrder`, `chosen`, `quote`, or `Fout` are even constructed!
3. **`stageBook16Comparison`**, **`stageBook16Velocity`**, **`stageBook16_satisfied`**:
   Deterministic Stage-A block price schedules discharging `hbook16` identically from
   `QuarticBlockPrices chosen stageBook16Comparison stageBook16Velocity`.
4. **`twoBandPureLossCount`**, **`stageDegreesPure`**:
   Deterministic Stage-A choices satisfying `2 * n ≤ L_cnt`, `n + depthₛ ≤ L_cnt`, and
   `9 / 8 < (stageDegreesPure + 1) * par.β`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open scoped NNReal

namespace CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge

open CriticalEmbedding.Convergence
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2TwoScale

local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Pure Closed-Form Stage-A Parameter & Schedule Definitions -/

/-- Deterministic Stage-A output grade `(chosen.block (r + 1)).grade`. -/
def stageNextGrade (r : ℕ) : ℕ :=
  Convergence.Checks.outputGrade (blockExponent (r + 1))

/-- Deterministic Stage-A primary-count loss budget `L_cnt = 2 * n + depthₛ`:
simultaneously funds W1's `2 * n * β` room palette count AND Coordinator's `n + depthₛ`
enlarged harmonic cell count! -/
def twoBandPureLossCount (n r : ℕ) : ℝ≥0 :=
  2 * (n : ℝ≥0) + (nativeGridFeedbackDepth n r : ℝ≥0)

theorem two_mul_n_le_twoBandPureLossCount (n r : ℕ) :
    2 * (n : ℝ≥0) ≤ twoBandPureLossCount n r :=
  le_add_of_nonneg_right bot_le

theorem n_add_depth_le_twoBandPureLossCount (n r : ℕ) :
    (n : ℝ≥0) + (nativeGridFeedbackDepth n r : ℝ≥0) ≤ twoBandPureLossCount n r := by
  unfold twoBandPureLossCount
  have h1 : (n : ℝ≥0) ≤ 2 * (n : ℝ≥0) := by
    rw [two_mul]; exact le_add_of_nonneg_right bot_le
  exact add_le_add h1 le_rfl

/-- Deterministic Stage-A primary-count loss budget including W2's Joint-LLL spectral
calibration `spectralCalibration n dv c`: simultaneously funds:
1. W1's `2 * n * β` room palette count (`2 * n ≤ L_cnt`),
2. Coordinator's `n + depthₛ` enlarged harmonic cell count (`n + depthₛ ≤ L_cnt`), AND
3. W2's `exists_twoPartition_sampling_entry` strict spectral gap
   `12 * n * (3 * β) < min (η - β) (c * η - 2 * dv * β)`! -/
def twoBandCalibratedLossCount (n r dv : ℕ) (c : {s : ℝ // 0 < s}) : ℝ≥0 :=
  twoBandPureLossCount n r + spectralCalibration n dv c

theorem two_mul_n_le_twoBandCalibratedLossCount (n r dv : ℕ) (c : {s : ℝ // 0 < s}) :
    2 * (n : ℝ≥0) ≤ twoBandCalibratedLossCount n r dv c :=
  (two_mul_n_le_twoBandPureLossCount n r).trans (le_add_of_nonneg_right bot_le)

theorem n_add_depth_le_twoBandCalibratedLossCount (n r dv : ℕ) (c : {s : ℝ // 0 < s}) :
    (n : ℝ≥0) + (nativeGridFeedbackDepth n r : ℝ≥0) ≤ twoBandCalibratedLossCount n r dv c :=
  (n_add_depth_le_twoBandPureLossCount n r).trans (le_add_of_nonneg_right bot_le)

theorem spectralCalibration_le_twoBandCalibratedLossCount (n r dv : ℕ) (c : {s : ℝ // 0 < s}) :
    spectralCalibration n dv c ≤ twoBandCalibratedLossCount n r dv c :=
  le_add_of_nonneg_left bot_le

/-- Closed-form `ℝ≥0` total parameter-loss inventory of `twoTierCost₂` for any
`cost₁ = twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee`, completely
independent of coefficients, `rawRates`, `atlas`, `extra₀`, `extra₁`, `C_P`, and `Fout`. -/
def twoTierTotalLossPure (n r m₀ : ℕ) (L_cnt : ℝ≥0) : ℝ≥0 :=
  let depthₛ := nativeGridFeedbackDepth n r
  let p : ℝ≥0 := L_cnt + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0)
  let C : ℝ≥0 := L_cnt
  let g₀ : ℝ≥0 := ((quarticFeedbackBase m₀ depthₛ 0 + 2 : ℕ) : ℝ≥0)
  let g₁ : ℝ≥0 := ((quarticFeedbackBase m₀ depthₛ 1 + 2 : ℕ) : ℝ≥0)
  let m₁ : ℝ≥0 := ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0)
  let S₀ : ℝ≥0 := p + p
  let V₁_1 : ℝ≥0 := max 0 (2 * C + (S₀ + g₀))
  let S₁_1 : ℝ≥0 := p + V₁_1
  let V₂_1 : ℝ≥0 := max m₁ (3 * C + (S₁_1 + g₁))
  let S₂_1 : ℝ≥0 := max (p + V₂_1) (V₁_1 + V₁_1)
  let L_A : ℝ≥0 := S₂_1 / 2 + 1
  let L_P : ℝ≥0 := p + L_A
  let V₁_2 : ℝ≥0 := max (max V₁_1 L_P) (2 * C + (S₀ + g₀))
  let S₁_2 : ℝ≥0 := p + V₁_2
  let V₂_2 : ℝ≥0 := max (max V₂_1 m₁) (3 * C + (S₁_2 + g₁))
  let S₂_2 : ℝ≥0 := max (p + V₂_2) (V₁_2 + V₁_2)
  (2 * C + S₀) + (3 * C + S₁_2) + (4 * C + S₂_2)

/-- Pure Stage-A unified sampling parameters depending ONLY on `(n, r, m₀, L_cnt)`. -/
def twoTierSamplingPure (n r m₀ : ℕ) (L_cnt : ℝ≥0) : PhysicalFeedbackParameters n r :=
  physicalSamplingParameters n r (twoTierTotalLossPure n r m₀ L_cnt : ℝ) (NNReal.coe_nonneg _)

/-- Every `L_cnt` is bounded by `twoTierTotalLossPure n r m₀ L_cnt`. -/
theorem lossCount_le_twoTierTotalLossPure (n r m₀ : ℕ) (L_cnt : ℝ≥0) :
    L_cnt ≤ twoTierTotalLossPure n r m₀ L_cnt := by
  unfold twoTierTotalLossPure
  dsimp only
  have h2 : L_cnt ≤ 2 * L_cnt := by rw [two_mul]; exact le_add_of_nonneg_right bot_le
  exact h2.trans ((le_add_of_nonneg_right bot_le).trans
    ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)))

/-- **Exact Joint-LLL Spectral Gap for `twoTierSamplingPure`**:
Whenever `spectralCalibration n dv c ≤ L_cnt` (in particular for `twoBandCalibratedLossCount`),
`par := twoTierSamplingPure n r m₀ L_cnt` directly satisfies W2's `exists_twoPartition_sampling_entry`
`gap` inequality `12 * n * (β + β + β) < min (η - β) (c * η - 2 * dv * β)`! -/
theorem twoTierSamplingPure_spectral_gap (n r m₀ dv : ℕ) (c : {s : ℝ // 0 < s}) (L_cnt : ℝ≥0)
    (hcal : spectralCalibration n dv c ≤ L_cnt) :
    let par := twoTierSamplingPure n r m₀ L_cnt
    12 * (n : ℝ) * (par.β + par.β + par.β) <
      min (par.η - par.β) ((c : ℝ) * par.η - 2 * (dv : ℝ) * par.β) := by
  intro par
  let K : ℝ := (twoTierTotalLossPure n r m₀ L_cnt : ℝ)
  have hK : 0 ≤ K := NNReal.coe_nonneg _
  let D : ℝ := feedbackSamplingDenominator n K
  have hbal : par.η = D * par.β := physicalSamplingParameters_balance n r K hK
  have hden := feedbackSamplingDenominator_bounds n hK
  have hβ : 0 < par.β := par.beta_pos
  have hcalK : (spectralCalibration n dv c : ℝ) ≤ K :=
    NNReal.coe_le_coe.mpr (hcal.trans (lossCount_le_twoTierTotalLossPure n r m₀ L_cnt))
  have hDgt : (36 * (n : ℝ) + 2 * (dv : ℝ)) / (c : ℝ) < D := by
    rw [← spectralCalibration_spec n dv c]
    exact hcalK.trans_lt hden.2.2
  have hcD : 36 * (n : ℝ) + 2 * (dv : ℝ) < (c : ℝ) * D := (div_lt_iff₀ c.property).mp hDgt
  refine lt_min ?_ ?_
  · rw [hbal]
    nlinarith only [hden.2.1, hβ]
  · rw [hbal]
    nlinarith only [hcD, hβ]

/-- Stage-A velocity price matching `4 * 16 ≤ (B.block r).velocityPrice`. -/
def stageBook16Velocity (_ : ℕ) : ℝ≥0 := 64

/-- Stage-A comparison price matching `4 * 16 + 2 ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ (B.block r).comparisonPrice`. -/
def stageBook16Comparison (r : ℕ) : ℝ≥0 :=
  64 + (2 : ℝ≥0) ^ stageNextGrade r * 2560

/-- Discharges `hbook16` directly from `QuarticBlockPrices chosen stageBook16Comparison stageBook16Velocity`. -/
theorem stageBook16_satisfied {«ι» M : Type*} {n : ℕ}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    (hprices : QuarticBlockPrices B stageBook16Comparison stageBook16Velocity) (r : ℕ) :
    4 * (16 : ℝ) ≤ (B.block r).velocityPrice ∧
    4 * 16 + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ (B.block r).comparisonPrice := by
  have hr := hprices r
  have hr1 := hprices (r + 1)
  constructor
  · rw [hr.2.2.2]
    dsimp only [stageBook16Velocity]
    norm_num
  · rw [hr.2.2.1, hr1.1]
    dsimp only [stageBook16Comparison, stageNextGrade]
    push_cast
    linarith

/-- Deterministic Stage-A moment degree ensuring `9 / 8 < (d + 1) * par.β`. -/
def stageDegreesPure (n r m₀ : ℕ) (L_cnt : ℝ≥0) : ℕ :=
  Nat.ceil ((9 / 8 : ℝ) / (twoTierSamplingPure n r m₀ L_cnt).β) + 1

theorem stageDegreesPure_spec (n r m₀ : ℕ) (L_cnt : ℝ≥0) :
    (9 / 8 : ℝ) < ((stageDegreesPure n r m₀ L_cnt + 1 : ℕ) : ℝ) * (twoTierSamplingPure n r m₀ L_cnt).β := by
  let β := (twoTierSamplingPure n r m₀ L_cnt).β
  have hβ : 0 < β := (twoTierSamplingPure n r m₀ L_cnt).beta_pos
  have hceil : (9 / 8 : ℝ) / β ≤ (Nat.ceil ((9 / 8 : ℝ) / β) : ℝ) := Nat.le_ceil _
  have hlt : (9 / 8 : ℝ) / β < ((stageDegreesPure n r m₀ L_cnt + 1 : ℕ) : ℝ) := by
    dsimp only [stageDegreesPure]
    push_cast
    linarith only [hceil]
  exact (div_lt_iff₀ hβ).mp hlt

/-! ## Section 2: Exact Identification `twoTierSampling = twoTierSamplingPure` -/

section SamplingEquality

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis (Fin n) ℝ (E n))
  (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
  (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)

private lemma book_losses_of_any (K : NativeGridSeedCosts) :
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let pricesₛ := K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let bk := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ pricesₛ cutsₛ
    let p := K.primary.loss
    let C := K.primaryCount.loss
    let g₀ : ℝ≥0 := ((quarticFeedbackBase m₀ depthₛ 0 + 2 : ℕ) : ℝ≥0)
    let g₁ : ℝ≥0 := ((quarticFeedbackBase m₀ depthₛ 1 + 2 : ℕ) : ℝ≥0)
    (bk.2 0).loss = p ∧
    (bk.1 0).loss = p + p ∧
    (bk.2 1).loss = max (K.mean 0).loss (2 * C + ((p + p) + g₀)) ∧
    (bk.1 1).loss = p + (bk.2 1).loss ∧
    (bk.2 2).loss = max (K.mean 1).loss (3 * C + ((bk.1 1).loss + g₁)) ∧
    (bk.1 2).loss = max (p + (bk.2 2).loss) ((bk.2 1).loss + (bk.2 1).loss) := by
  intro depthₛ ratesₛ cutsₛ pricesₛ bk p C g₀ g₁
  have hw0 : (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ (Fin.castSucc 0)) (quarticFeedbackBase m₀ depthₛ (Fin.castSucc 0)) depthₛ
      (pricesₛ.det (Fin.castSucc 0))).2.loss = g₀ :=
    (prepaidGridReturn_spec (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ (Fin.castSucc 0)) (quarticFeedbackBase m₀ depthₛ (Fin.castSucc 0)) depthₛ
      (pricesₛ.det (Fin.castSucc 0))).2
  have hw1 : (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ (Fin.castSucc 1)) (quarticFeedbackBase m₀ depthₛ (Fin.castSucc 1)) depthₛ
      (pricesₛ.det (Fin.castSucc 1))).2.loss = g₁ :=
    (prepaidGridReturn_spec (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ (Fin.castSucc 1)) (quarticFeedbackBase m₀ depthₛ (Fin.castSucc 1)) depthₛ
      (pricesₛ.det (Fin.castSucc 1))).2
  have h20 : (bk.2 0).loss = p := rfl
  have h10 : (bk.1 0).loss = p + p := by
    change (0 + 0) + max (0 + p + p) (0 + p + p) = p + p; simp
  have h21 : (bk.2 1).loss = max (K.mean 0).loss (2 * C + ((p + p) + g₀)) := by
    change max (K.mean 0).loss ((0 + ((2 : ℕ) : ℝ≥0) * C) + (0 + ((bk.1 0).loss + _))) = _
    dsimp only; rw [h10, hw0]; simp
  have h11 : (bk.1 1).loss = p + (bk.2 1).loss := by
    change (0 + 0) + max (max (0 + p + (bk.2 1).loss) (0 + (bk.2 1).loss + p))
      (max (0 + p + (bk.2 1).loss) (0 + (bk.2 1).loss + p)) = p + (bk.2 1).loss
    simp [add_comm ((bk.2 1).loss) p]
  have h22 : (bk.2 2).loss = max (K.mean 1).loss (3 * C + ((bk.1 1).loss + g₁)) := by
    change max (K.mean 1).loss ((0 + ((3 : ℕ) : ℝ≥0) * C) + (0 + ((bk.1 1).loss + _))) = _
    dsimp only; rw [hw1]; simp
  have h12 : (bk.1 2).loss = max (p + (bk.2 2).loss) ((bk.2 1).loss + (bk.2 1).loss) := by
    change (0 + 0) + max
      (max (max (0 + p + (bk.2 2).loss) (0 + (bk.2 2).loss + p)) (0 + (bk.2 1).loss + (bk.2 1).loss))
      (max (max (0 + p + (bk.2 2).loss) (0 + (bk.2 2).loss + p)) (0 + (bk.2 1).loss + (bk.2 1).loss)) = _
    simp [add_comm ((bk.2 2).loss) p]
  exact ⟨h20, h10, h21, h11, h22, h12⟩

private lemma returnBook_losses_eq (K : NativeGridSeedCosts) (t : Fin 2) (extra : ℝ≥0) (i : Fin 3) :
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let pricesOf := fun K' : NativeGridSeedCosts =>
      K'.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let bookOf := fun K' : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K') cutsₛ
    ((bookOf (historyFineReturnBook K t extra)).1 i).loss = ((bookOf K).1 i).loss ∧
    ((bookOf (historyFineReturnBook K t extra)).2 i).loss = ((bookOf K).2 i).loss := by
  have hm (u : Fin 2) : ((historyFineReturnBook K t extra).mean u).loss = (K.mean u).loss := by
    unfold historyFineReturnBook
    by_cases h : u = t <;> simp [h]
  exact Coefficients.FlagStarRows.SmallPaths.original_prepaid_grid_book_losses
    (Key₁ := Reg) (Atlas₁ := «ι») (codim₁ := q) (Manifold₁ := M)
    j β basis m₀ (nativeGridFeedbackDepth n r) (fun s => (rawRates s).buffered) (fun s => (rawRates s).buffered)
    ((historyFineReturnBook K t extra).physicalAtlasPrices atlas win.window win.closed win.inside r m₀)
    (K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀)
    (nativeGridCountRate «ι» n) (nativeGridCountRate «ι» n)
    (fun _ => rfl) rfl rfl hm i

/-- **Exact Stage-A / Stage-B Parameter Identification**:
`twoTierSampling` for ANY `twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee` and ANY
`extra₀, extra₁, C_P` is **literally equal** to the pure Stage-A formula `twoTierSamplingPure n r m₀ L_cnt`! -/
theorem twoTierSampling_eq_pure
    (C_prim C_cnt L_cnt C_mean0 extra₀ extra₁ C_P : ℝ≥0) {fee : ℝ} (hfee : 1 ≤ fee) :
    twoTierSampling (q := q) j β basis atlas win r m₀ rawRates
      (twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee) extra₀ extra₁ C_P =
    twoTierSamplingPure n r m₀ L_cnt := by
  let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
  let K₂ := twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  let depthₛ := nativeGridFeedbackDepth n r
  let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
  let cutsₛ := nativeGridCountRate «ι» n
  let pricesOf := fun K : NativeGridSeedCosts =>
    K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
  let bookOf := fun K : NativeGridSeedCosts =>
    prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
  have hb1 := book_losses_of_any (q := q) j β basis atlas win r m₀ rawRates cost₁
  have hb2 := book_losses_of_any (q := q) j β basis atlas win r m₀ rawRates K₂
  have hmid := returnBook_losses_eq (q := q) j β basis atlas win r m₀ rawRates cost₁ 0 extra₀
  have hlast := returnBook_losses_eq (q := q) j β basis atlas win r m₀ rawRates
    (historyFineReturnBook cost₁ 0 extra₀) 1 extra₁
  have hmean0_K2 : (K₂.mean 0).loss =
      max ((bookOf cost₁).2 1).loss (cost₁.primary.loss + (((bookOf cost₁).1 2).loss / 2 + 1)) := by
    change max ((bookOf (historyFineReturnBook cost₁ 0 extra₀)).2 1).loss
      (cost₁.primary.loss + (((bookOf cost₁).1 2).loss / 2 + 1)) = _
    rw [(hmid 1).2]
  have hmean1_K2 : (K₂.mean 1).loss = max ((bookOf cost₁).2 2).loss (cost₁.mean 1).loss := by
    change max ((bookOf (historyFineReturnBook (historyFineReturnBook cost₁ 0 extra₀) 1 extra₁)).2 2).loss
      (cost₁.mean 1).loss = _
    rw [(hlast 2).2, (hmid 2).2]
  have hinv := twoTierBaseCost_invariants n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
  have htotNN : bookTotalLossNN (q := q) j β basis atlas win r m₀ rawRates K₂ =
      twoTierTotalLossPure n r m₀ L_cnt := by
    unfold bookTotalLossNN twoTierTotalLossPure
    dsimp only [K₂]
    have hCeq : K₂.primaryCount.loss = L_cnt := rfl
    have hPeq : K₂.primary.loss = L_cnt + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0) := rfl
    have hP1eq : cost₁.primary.loss = L_cnt + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0) := rfl
    have hC1eq : cost₁.primaryCount.loss = L_cnt := rfl
    have hM0_1 : (cost₁.mean 0).loss = 0 := hinv.1
    have hM1_1 : (cost₁.mean 1).loss = ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) := rfl
    change (2 * K₂.primaryCount.loss + ((bookOf K₂).1 0).loss) +
      (3 * K₂.primaryCount.loss + ((bookOf K₂).1 1).loss) +
      (4 * K₂.primaryCount.loss + ((bookOf K₂).1 2).loss) = _
    rw [hb2.2.1, hb2.2.2.2.1, hb2.2.2.2.2.2, hb2.2.2.2.2.1, hb2.2.2.1,
      hmean0_K2, hmean1_K2, hb1.2.2.2.2.2, hb1.2.2.2.2.1, hb1.2.2.2.1, hb1.2.2.1,
      hCeq, hPeq, hP1eq, hC1eq, hM0_1, hM1_1]
  have htotR : feedbackLossTotal Finset.univ
      (nativeGridParameterLoss (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis r m₀ ratesₛ (pricesOf K₂) cutsₛ) =
      (twoTierTotalLossPure n r m₀ L_cnt : ℝ) := by
    rw [← htotNN]
    unfold feedbackLossTotal nativeGridParameterLoss bookTotalLossNN
    rw [Fin.sum_univ_three]
    have h0 : 0 ≤ ((((0 : Fin 3).val + 2 : ℕ) : ℝ) * ((pricesOf K₂).primaryCount.loss : ℝ) +
        (((bookOf K₂).1 0).loss : ℝ)) := by positivity
    have h1 : 0 ≤ ((((1 : Fin 3).val + 2 : ℕ) : ℝ) * ((pricesOf K₂).primaryCount.loss : ℝ) +
        (((bookOf K₂).1 1).loss : ℝ)) := by positivity
    have h2 : 0 ≤ ((((2 : Fin 3).val + 2 : ℕ) : ℝ) * ((pricesOf K₂).primaryCount.loss : ℝ) +
        (((bookOf K₂).1 2).loss : ℝ)) := by positivity
    rw [max_eq_right h0, max_eq_right h1, max_eq_right h2]
    change (2 * (K₂.primaryCount.loss : ℝ) + (((bookOf K₂).1 0).loss : ℝ)) +
        (3 * (K₂.primaryCount.loss : ℝ) + (((bookOf K₂).1 1).loss : ℝ)) +
        (4 * (K₂.primaryCount.loss : ℝ) + (((bookOf K₂).1 2).loss : ℝ)) = _
    push_cast
    ring
  unfold twoTierSampling twoTierSamplingPure pricedGridParameters nativeGridFeedbackParameters
  have hfun : ∀ (L₁ L₂ : ℝ) (h₁ : 0 ≤ L₁) (h₂ : 0 ≤ L₂), L₁ = L₂ →
      physicalSamplingParameters n r L₁ h₁ = physicalSamplingParameters n r L₂ h₂ := by
    rintro L _ h₁ h₂ rfl; rfl
  exact hfun _ _ _ _ htotR

end SamplingEquality

/-- Discharges `hcarry : ∀ i, tsupport (atlas.part i) ⊆ geometry.window i` directly from
`BufferedScalarAtlas.plateau` and `originalCutoffBody ⊆ interior (geometry.window i)`. -/
theorem atlas_part_subset_window_of_cutoff {«ι» M : Type*} {n : ℕ}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (atlas : BufferedScalarAtlas «ι» n M) (c : «ι» → M)
    (hcharts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (c i))
    (geometry : MixedPriceGeometry atlas)
    (hcover : ∀ i, (extChartAt 𝓘(ℝ, E n) (c i)).symm '' tsupport (atlas.cutoff i) ⊆ interior (geometry.window i)) :
    ∀ i, tsupport (atlas.part i) ⊆ geometry.window i := by
  intro i x hx
  have hsrc : x ∈ (atlas.chart i).source := atlas.subordinate i hx
  have hval : atlas.cutoff i (atlas.chart i x) = 1 :=
    atlas.plateau i x hx (Metric.mem_ball_self atlas.radius_pos)
  have hcut : atlas.chart i x ∈ tsupport (atlas.cutoff i) :=
    subset_tsupport (atlas.cutoff i) (by rw [hval]; exact one_ne_zero)
  have hmem : x ∈ (extChartAt 𝓘(ℝ, E n) (c i)).symm '' tsupport (atlas.cutoff i) := by
    refine ⟨atlas.chart i x, hcut, ?_⟩
    have hpe := hcharts i
    have hsymm : (extChartAt 𝓘(ℝ, E n) (c i)).symm (atlas.chart i x) = (atlas.chart i).symm (atlas.chart i x) := by
      rw [← hpe]; rfl
    rw [hsymm, (atlas.chart i).left_inv hsrc]
  exact interior_subset (hcover i hmem)

/-! ## Section 3: Two-Scale Enlarged-Room Palette Pullback & `roomPaletteBound` Combinators -/

section PalettePullback

variable {κ «ι» Cut M : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut] [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- Pulling occupied letters back through `carriedByRooms` onto any palette bound `P`. -/
theorem carriedByRooms_occupiedLetters_subset {W : MixedPhysicalWeight κ n M}
    {window : Cut → Set M} {palette : Cut → Finset κ}
    (hcar : W.carriedByRooms window palette) (B : Set M) (P : Finset κ)
    (hpay : ∀ c, (∃ x ∈ B, x ∈ window c) → palette c ⊆ P) :
    W.occupiedLetters B ⊆ P := by
  classical
  intro l hl
  obtain ⟨a, ha, hmem⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨_, x, hx, hact⟩ := Finset.mem_filter.mp ha
  obtain ⟨c, hpal, hwin⟩ := hcar a
  exact hpay c ⟨x, hx, hwin hact⟩ (hpal hmem)

/-- `occupiedLetters` distributes cleanly over `appendMixedWeight`. -/
theorem occupiedLetters_append (W₁ W₂ : MixedPhysicalWeight κ n M) (B : Set M) :
    (appendMixedWeight W₁ W₂).occupiedLetters B ⊆ W₁.occupiedLetters B ∪ W₂.occupiedLetters B := by
  classical
  intro l hl
  obtain ⟨a, ha, hmem⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨_, x, hx, hact⟩ := Finset.mem_filter.mp ha
  dsimp only [appendMixedWeight, appendQuarticWeight] at hmem hact
  cases he : finSumFinEquiv.symm a with
  | inl a₁ =>
    rw [he, Sum.elim_inl] at hmem hact
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a₁, ?_, hmem⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hact⟩
  | inr a₂ =>
    rw [he, Sum.elim_inr] at hmem hact
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a₂, ?_, hmem⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hact⟩

/-- **Two-Scale Enlarged-Room Stage-2 Palette Pullback**:
Pulls `occupiedFeedbackPalette U (Y + P) (Z + R) 2 B` back through TWO hops of `win₀`
for Band-0 `(Y, Z)` (`returnSourceRegion room win₀ (returnSourceRegion room win₀ B)`),
leaving ONLY `U.occupiedLetters` on the 2-hop region, `P.occupiedLetters B`, and `R.occupiedLetters B`! -/
theorem twoScale_stage2_palette_pullback (U Y P Z R : MixedPhysicalWeight κ n M)
    (room win₀ : Cut → Set M)
    (hYcar : Y.carriedByRooms win₀ (fun c => U.occupiedLetters (room c)))
    (hZcar : Z.carriedByRooms win₀ (fun c => U.occupiedLetters (room c) ∪ Y.occupiedLetters (room c)))
    (B : Set M) :
    occupiedFeedbackPalette U (appendMixedWeight Y P) (appendMixedWeight Z R) 2 B ⊆
      U.occupiedLetters (returnSourceRegion room win₀ (returnSourceRegion room win₀ B)) ∪
        P.occupiedLetters B ∪ R.occupiedLetters B := by
  classical
  have hBase := occupiedFeedbackPalette_pullback U Y Z room win₀ win₀ hYcar hZcar B 2
  intro l hl
  change l ∈ (U.occupiedLetters B ∪ (if 1 ≤ (2 : ℕ) then (appendMixedWeight Y P).occupiedLetters B else ∅)) ∪
    (if 2 ≤ (2 : ℕ) then (appendMixedWeight Z R).occupiedLetters B else ∅) at hl
  rw [if_pos (by decide : 1 ≤ (2 : ℕ)), if_pos le_rfl] at hl
  rcases Finset.mem_union.mp hl with hUV | hZR
  · rcases Finset.mem_union.mp hUV with hU | hYP
    · have h0 : l ∈ occupiedFeedbackPalette U Y Z 2 B := by
        change l ∈ (U.occupiedLetters B ∪ _) ∪ _
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hU)
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (hBase h0))
    · rcases Finset.mem_union.mp (occupiedLetters_append Y P B hYP) with hY | hP
      · have h0 : l ∈ occupiedFeedbackPalette U Y Z 2 B := by
          change l ∈ (U.occupiedLetters B ∪ (if 1 ≤ (2 : ℕ) then Y.occupiedLetters B else ∅)) ∪ _
          rw [if_pos (by decide : 1 ≤ (2 : ℕ))]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hY)
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hBase h0))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hP)
  · rcases Finset.mem_union.mp (occupiedLetters_append Z R B hZR) with hZ | hR
    · have h0 : l ∈ occupiedFeedbackPalette U Y Z 2 B := by
        change l ∈ _ ∪ (if 2 ≤ (2 : ℕ) then Z.occupiedLetters B else ∅)
        rw [if_pos le_rfl]
        exact Finset.mem_union_right _ hZ
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (hBase h0))
    · exact Finset.mem_union_right _ hR

/-- Combine separate Band-0 (`PU`) and Band-1 (`PP`) palette bounds into `roomPaletteBound`
for any `RegisteredGridSpectrum` under the unified enlarged cover `(C, L')`. -/
theorem roomPaletteBound_of_union
    {site : MixedPhysicalSite κ «ι» n M} {φ : κ → M → ℝ} {tune : κ → ℝ}
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases φ tune) U V Z i Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (CU CP LU LP : ℝ≥0)
    (hCsum : CU + CP ≤ cover.countRate) (hLU : LU ≤ cover.loss) (hLP : LP ≤ cover.loss)
    (hbound : ∀ x : M, ∃ PU PP : Finset κ,
      (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
      (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
      ∀ t, x ∈ tsupport (G.partition t) → G.palette t ⊆ PU ∪ PP) :
    roomPaletteBound site φ tune G cover := by
  classical
  intro x
  obtain ⟨PU, PP, hPU, hPP, hsub⟩ := hbound x
  refine ⟨PU ∪ PP, ?_, hsub⟩
  have hpowU : site.amplitude ^ (-(LU : ℝ)) ≤ site.amplitude ^ (-(cover.loss : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_le_neg hLU)
  have hpowP : site.amplitude ^ (-(LP : ℝ)) ≤ site.amplitude ^ (-(cover.loss : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_le_neg hLP)
  have hcard : ((PU ∪ PP).card : ℝ) ≤ (PU.card : ℝ) + (PP.card : ℝ) := by
    exact_mod_cast Finset.card_union_le PU PP
  have hCsumR : (CU : ℝ) + (CP : ℝ) ≤ (cover.countRate : ℝ) := by exact_mod_cast hCsum
  calc
    ((PU ∪ PP).card : ℝ) ≤ (PU.card : ℝ) + (PP.card : ℝ) := hcard
    _ ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) + (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) :=
        add_le_add hPU hPP
    _ ≤ (CU : ℝ) * site.amplitude ^ (-(cover.loss : ℝ)) + (CP : ℝ) * site.amplitude ^ (-(cover.loss : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hpowU CU.property) (mul_le_mul_of_nonneg_left hpowP CP.property)
    _ = ((CU : ℝ) + (CP : ℝ)) * site.amplitude ^ (-(cover.loss : ℝ)) := by ring
    _ ≤ (cover.countRate : ℝ) * site.amplitude ^ (-(cover.loss : ℝ)) :=
        mul_le_mul_of_nonneg_right hCsumR (Real.rpow_nonneg site.positive.le _)

end PalettePullback

#print axioms two_mul_n_le_twoBandPureLossCount
#print axioms n_add_depth_le_twoBandPureLossCount
#print axioms two_mul_n_le_twoBandCalibratedLossCount
#print axioms n_add_depth_le_twoBandCalibratedLossCount
#print axioms spectralCalibration_le_twoBandCalibratedLossCount
#print axioms lossCount_le_twoTierTotalLossPure
#print axioms twoTierSamplingPure_spectral_gap
#print axioms stageBook16_satisfied
#print axioms stageDegreesPure_spec
#print axioms twoTierSampling_eq_pure
#print axioms atlas_part_subset_window_of_cutoff
#print axioms carriedByRooms_occupiedLetters_subset
#print axioms occupiedLetters_append
#print axioms twoScale_stage2_palette_pullback
#print axioms roomPaletteBound_of_union

end CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
