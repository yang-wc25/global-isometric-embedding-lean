import CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
import CriticalEmbedding.Feedback.HistoryFineReturnRead

/-!
# Arbitrary-Order `J₂` Band-0 Return Velocity Windows (`Neon2Band0HighOrderReturn`)

Zero-`Coefficients/` bridge connecting `RegisteredSplitStage` (`A₀` for Stage 0 `Y_w`, `A₁` for
Stage 1 `Z_w`) and `Neon2TwoTierUnifiedBudget` to arbitrary derivative order `J₂ : ℕ` on Band-0
coarse width `d₀ = √(h ^ blockExponent r)`, with **ZERO `J₂`-growth in any `h`-exponent**:

1. **`ModeVelocityWindow`**: mode-only velocity window (pays ONLY oscillatory modes
   `Fin W.weight.count`, requiring NO bound on `W.weight.mean`).
2. **`band0_highOrder_home`**: arbitrary-order `J₂` Band-0 `d₀` analogue of
   `history_fine_return_home`, showing that any single-letter harmonic at scale `u` with
   `h ^ blockExponent r ≤ 2 * u ^ 2` and `ForcingJet J₂ u` yields `ForcingJet J₂ d₀`
   with rate `⟨8 * 2 ^ J₂ * fixed, growth⟩` (ZERO `J₂`-growth in `h`-exponent!).
3. **`Band0HighOrderHarmonicReceipts`**, **`EnlargedBand0HighOrderHarmonicReceipts`**,
   **`Band0HighOrderMultiReceipts`**, **`TwoBandMixedReceipts`**: clean arbitrary-order `J₂`
   single-letter (from W3) and multi-letter (from Band-0 carriers) receipts on `RegisteredSplitStage`.
4. **`enlargedHistoryCellRate`**, **`enlarged_history_fine_return_cells`**,
   **`enlarged_history_fine_return_loss`**, **`enlarged_twoBand_return_read`**,
   **`enlarged_band0_highOrder_return_modeVelocityWindow`**: enlarged-room (`R_harm * mesh * h ^ (-β)`)
   cell counting and return readers at both standard feedback grade and arbitrary post-`par` `J₂`.
5. **`enlargedBand0HighOrderModeRatePre`** & **`twoTier_highOrder_gram_loss_le`**: pure pre-state
   mode rate and order-independent fourth-order Gram loss bound `(quarticGramSeedRate J₂ P₁ P₂ P₃ 2).loss ≤ ((bookₛ cost₁).1 2).loss`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2Band0HighOrderReturn

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance b0DualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance b0DualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance b0ChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance b0ChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 0: Mode-Only Velocity Window -/

/-- Mode-only velocity window at `(i, z)`: pays ONLY the oscillatory modes `Fin W.weight.count`
(requiring NO bound on `W.weight.mean`), directly matching `quarticFourth_zero_mode_jet` for Stage-1 `Z`. -/
def ModeVelocityWindow {κ «ι» M : Type*} {n : ℕ} [Fintype «ι»]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (L : MixedPhysicalSite κ «ι» n M) (W : MixedPhysicalWeight κ n M)
    (i : «ι») (N : ℕ) (ell : Pos) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ) (z : E n) : Prop :=
  ∃ O : Set (E n), ∃ fees : Fin W.weight.count → ℝ,
    IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart i).target ∧
    (∀ j : Fin W.weight.count,
      let tab := WeightCarrierTable.integer W.weight W.label (L.phase i) (L.wavelength i)
      ForcingJet N ell O {z} (fun y => (fullIntegerVelocityOperators tab (L.chart i) y (some j)).1) (fees j) ∧
      ForcingJet N ell O {z} (fun y => (fullIntegerVelocityOperators tab (L.chart i) y (some j)).2) (fees j)) ∧
    rate.Pays L.amplitude L.δ τ prior (∑ j, fees j)

/-! ## Section 1: Band-0 Arbitrary-Order `J₂` Harmonic Home Scaling -/

section HomeScaling

/-- Arbitrary-order `J₂` single-letter rate with ZERO `J₂`-growth in `h`-exponent. -/
def band0HighOrderSingleRate (source : ForcingSeedRate) (J₂ : ℕ) (fixed growth : ℝ≥0) :
    ForcingSeedRate :=
  source.times ⟨8 * 2 ^ J₂ * fixed, growth⟩

theorem band0HighOrderSingleRate_loss (source : ForcingSeedRate) (J₂ : ℕ) (fixed growth : ℝ≥0) :
    (band0HighOrderSingleRate source J₂ fixed growth).loss = source.loss + growth := rfl

/-- Band-0 coarse (`d₀ = √(h ^ blockExponent r)`) arbitrary-order `J₂` analogue of
`history_fine_return_home`: requires `h ^ blockExponent r ≤ 2 * u ^ 2` and `δ ≤ h ^ blockExponent r`,
and returns `ForcingJet J₂ d₀` paid by `band0HighOrderSingleRate source J₂ fixed growth` with
ZERO `J₂`-loss in the `h`-exponent! -/
theorem band0_highOrder_home
    {n J₂ i : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {domain sample : Set (CriticalEmbedding.E n)} {re im : CriticalEmbedding.E n → V}
    {u : Pos} {h δ d₀Sq τ f : ℝ}
    (hp : 0 < h) (dp : 0 < δ) (hd₀Sq : 0 < d₀Sq) (hδLe : δ ≤ d₀Sq)
    (width : d₀Sq ≤ 2 * (u : ℝ) ^ 2)
    (source : ForcingSeedRate) (fixed growth : ℝ≥0)
    (a : ForcingJet J₂ u domain sample re f) (b : ForcingJet J₂ u domain sample im f)
    (bound : (u : ℝ) ^ 3 * f ≤ source.value h δ τ i * h ^ (-(growth : ℝ) * τ) * (fixed : ℝ)) :
    let d₀ : Pos := ⟨Real.sqrt d₀Sq, Real.sqrt_pos.mpr hd₀Sq⟩
    ∃ fee : ℝ, ForcingJet J₂ d₀ domain sample re fee ∧ ForcingJet J₂ d₀ domain sample im fee ∧
      (band0HighOrderSingleRate source J₂ fixed growth).Pays h δ τ (i + 1) fee := by
  intro d₀
  have nn : 0 ≤ f := a.budget.2.1
  have half : (d₀ : ℝ) ≤ 2 * (u : ℝ) := by
    change Real.sqrt d₀Sq ≤ 2 * (u : ℝ)
    nlinarith [Real.sq_sqrt hd₀Sq.le, u.property]
  have ratio : max 1 ((d₀ : ℝ) / (u : ℝ)) ≤ 2 :=
    max_le (by norm_num) ((div_le_iff₀ u.property).mpr half)
  have ratio0 : 0 ≤ max 1 ((d₀ : ℝ) / (u : ℝ)) := zero_le_one.trans (le_max_left _ _)
  have cube : (Real.sqrt d₀Sq) ^ 3 ≤ 8 * (u : ℝ) ^ 3 :=
    (pow_le_pow_left₀ d₀.property.le half 3).trans_eq (by ring)
  have hSqrtMono : Real.sqrt δ ≤ Real.sqrt d₀Sq := Real.sqrt_le_sqrt hδLe
  have hCubeDelta : (Real.sqrt δ) ^ 3 ≤ (Real.sqrt d₀Sq) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg δ) hSqrtMono 3
  have hCubeU : (Real.sqrt δ) ^ 3 ≤ 8 * (u : ℝ) ^ 3 := hCubeDelta.trans cube
  let seed := source.value h δ τ i
  have charge : f ≤ 8 * (seed * h ^ (-(growth : ℝ) * τ) * (fixed : ℝ)) * ((Real.sqrt δ) ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr dp) 3)]
    exact (mul_le_mul_of_nonneg_left hCubeU nn).trans (by unfold seed; nlinarith only [bound])
  have paid : source.Pays h δ τ i seed := ⟨source.value_nonneg hp.le dp.le _ _, le_rfl⟩
  refine ⟨_, a.change_width (v := d₀) le_rfl Subset.rfl Subset.rfl,
    b.change_width (v := d₀) le_rfl Subset.rfl Subset.rfl, ?_⟩
  unfold band0HighOrderSingleRate
  apply paid.mul_slot hp dp (mul_nonneg (pow_nonneg ratio0 _) nn)
  have scale : (max 1 ((d₀ : ℝ) / (u : ℝ))) ^ J₂ ≤ (2 : ℝ) ^ J₂ :=
    pow_le_pow_left₀ ratio0 ratio J₂
  apply (mul_le_mul scale charge nn (by positivity)).trans_eq
  simp only [ForcingSeedRate.value, NNReal.coe_mul, NNReal.coe_ofNat,
    NNReal.coe_pow, Nat.cast_one, mul_one]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast dp.le, ← Real.rpow_neg dp.le]
  norm_num; ring

end HomeScaling

/-! ## Section 2: Band-0 Arbitrary-Order `J₂` Mode & Full Velocity Windows for `RegisteredSplitStage` -/

section Band0ReturnWindow

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => CriticalEmbedding.E n

/-- Arbitrary-order `J₂` single-letter harmonic receipts on Band-0 `d₀ = √(h ^ blockExponent r)`.
Zero `J₂`-growth in `h`-exponent (`growth` is independent of `J₂`). -/
def Band0HighOrderHarmonicReceipts
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {U V Z : MixedPhysicalWeight Reg n M} {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (J₂ : ℕ) (fixed growth : ℝ≥0) : Prop :=
  let live := site.withMaterialPhases phase wave
  let depthₛ := nativeGridFeedbackDepth n r
  let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
  let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
  let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
  let tauₛ := parsₛ.β + parsₛ.η
  let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
  let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
  ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
    let c := mixedGridCell A.spectrum.labels a
    let o := A.spectrum.origin c
    ∃ (owner : «ι») (domain sample : Set X) (u : Pos) (f : ℝ),
      let e := site.chart owner
      let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase owner) (live.wavelength owner)
      IsOpen domain ∧ sample ⊆ domain ∧ domain ⊆ e.target ∧
      e.symm '' sample ⊆ site.window owner ∧
      (∀ y ∈ tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField,
        site.chart o y ∈ closedBall (nativeGridCenter (origin o) mesh (idx c))
          (materialGridRadius n mesh)) ∧
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' sample ∧
      site.amplitude ^ blockExponent r ≤ 2 * (u : ℝ) ^ 2 ∧
      ForcingJet J₂ u domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
      ForcingJet J₂ u domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f ∧
      (u : ℝ) ^ 3 * f ≤ sourceₛ.value site.amplitude site.δ tauₛ t.val *
        site.amplitude ^ (-(growth : ℝ) * tauₛ) * (fixed : ℝ)

/-- Arbitrary-order `J₂` multi-letter word receipts on Band-0 `d₀ = √(h ^ blockExponent r)`.
The rate `mixedRate` carries the exact same loss as `(sourceₛ).times (offerₛ).2` (only its
coefficient depends on `J₂`). -/
def Band0HighOrderMultiReceipts
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {U V Z : MixedPhysicalWeight Reg n M} {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (J₂ : ℕ) (mixedRate : ForcingSeedRate) : Prop :=
  let live := site.withMaterialPhases phase wave
  let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
  let tauₛ := parsₛ.β + parsₛ.η
  let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
    ∃ (src : «ι») (domain samples body : Set X) (f : ℝ),
      let e := site.chart src
      let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase src) (live.wavelength src)
      (IsOpen domain ∧ body ⊆ samples ∧ samples ⊆ domain ∧
        domain ⊆ e.target ∧ e.symm '' body ⊆ site.window src) ∧
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body ∧
      e.symm '' body ⊆ tsupport (A.spectrum.partition (mixedGridCell A.spectrum.labels a)) ∧
      mixedRate.Pays site.amplitude site.δ tauₛ (t.val + 1) f ∧
      ForcingJet J₂ d₀ domain samples (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
      ForcingJet J₂ d₀ domain samples (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f

/-- Combined arbitrary-order `J₂` mode velocity rate for `A.output` on Band-0 `d₀`. -/
def band0HighOrderModeRate
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (J₂ : ℕ) (fixed growth : ℝ≥0) (mixedRate : ForcingSeedRate) :
    ForcingSeedRate :=
  let depthₛ := nativeGridFeedbackDepth n r
  let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
  let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
  let countₛ := nativeGridCountRate «ι» n
  let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    m₀ depthₛ ratesₛ pricesₛ countₛ
  let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
  let singleCount := historyFineCellRate «ι» n pricesₛ.primaryCount
  let chartJ₂ : ℝ≥0 := returnedVelocityChartPrice
    (site.atlas.returnedVelocityTransition site.window site.closed site.inside J₂) J₂
  let single := band0HighOrderSingleRate sourceₛ J₂ fixed growth
  let combined := (singleCount.times single).plus
    (mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed countₛ) mixedRate)
  (ForcingSeedRate.fixed chartJ₂).times combined

/-- **Arbitrary-Order `J₂` Band-0 Mode Velocity Window for `RegisteredSplitStage`**:
Combines `Band0HighOrderHarmonicReceipts` (single-letter words) and `Band0HighOrderMultiReceipts`
(multi-letter words) into a global `ModeVelocityWindow` on Band-0 `d₀ = √(h ^ blockExponent r)`
with **ZERO `J₂`-growth in `h`-exponent**! -/
theorem band0_highOrder_return_modeVelocityWindow
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {U V Z : MixedPhysicalWeight Reg n M} {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave A.spectrum cover)
    (overlap : ∀ x, (A.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (charged : cover.countRate ≤
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤
      ((cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.loss : ℝ) *
        ((pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β +
         (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).η))
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (A.spectrum.origin c, idx c)))
    (sourceBody : ∀ c, A.spectrum.body c =
      site.chart (A.spectrum.origin c) '' tsupport (A.spectrum.partition c))
    (width : site.exponent = blockExponent r +
      2 * (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β)
    (J₂ : ℕ) (fixed growth : ℝ≥0) (mixedRate : ForcingSeedRate)
    (hSingle : Band0HighOrderHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A
      origin mesh idx J₂ fixed growth)
    (hMulti : Band0HighOrderMultiReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A
      J₂ mixedRate) :
    let live := site.withMaterialPhases phase wave
    let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost
    let tauₛ := parsₛ.β + parsₛ.η
    let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let outRate := band0HighOrderModeRate (q := q) (t := t) j β basis site r m₀ rawRates cost J₂ fixed growth mixedRate
    ∀ b z, z ∈ site.obs b →
      ModeVelocityWindow live A.output b J₂ d₀ outRate tauₛ (t.val + 1) z := by
  classical
  intro live parsₛ tauₛ d₀ outRate b z hz
  let depthₛ := nativeGridFeedbackDepth n r
  let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
  let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
  let countₛ := nativeGridCountRate «ι» n
  let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    m₀ depthₛ ratesₛ pricesₛ countₛ
  let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
  let singleCount := historyFineCellRate «ι» n pricesₛ.primaryCount
  let p := (site.chart b).symm z
  let cells := Finset.univ.filter (fun c : Cut =>
    (tsupport (A.spectrum.partition c)).Nonempty ∧
    site.chart (A.spectrum.origin c) p ∈ closedBall
      (nativeGridCenter (origin (A.spectrum.origin c)) mesh (idx c)) (materialGridRadius n mesh))
  have bill := history_fine_return_cells site phase wave A.spectrum cover rooms tauₛ
    pricesₛ.primaryCount charged loss origin mesh idx unique p
  have hd₀SqPos : 0 < site.amplitude ^ blockExponent r :=
    Real.rpow_pos_of_pos site.positive _
  have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hδLe : site.δ ≤ site.amplitude ^ blockExponent r := by
    change site.amplitude ^ site.exponent ≤ site.amplitude ^ blockExponent r
    rw [width]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) parsₛ.beta_pos.le))
  have hd₀Le1 : (d₀ : ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small (blockExponent_pos r).le)).trans_eq
      Real.sqrt_one
  let single := band0HighOrderSingleRate sourceₛ J₂ fixed growth
  let combined := (singleCount.times single).plus
    (mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed countₛ) mixedRate)
  have per (a : Fin A.spectrum.count) :
      ∃ (o : «ι») (domain sample body : Set X) (f : ℝ),
        let e := site.chart o
        let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase o) (live.wavelength o)
        ((IsOpen domain ∧ body ⊆ sample ∧ sample ⊆ domain ∧
          domain ⊆ e.target ∧ e.symm '' body ⊆ site.window o) ∧
          tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body) ∧
        (ForcingJet J₂ d₀ domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
          ForcingJet J₂ d₀ domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f) ∧
        ((mixedGridLabel A.spectrum.labels a).support.card ≤ 1 → p ∈ e.symm '' body →
          mixedGridCell A.spectrum.labels a ∈ cells ∧ single.Pays site.amplitude site.δ tauₛ (t.val + 1) f) ∧
        (2 ≤ (mixedGridLabel A.spectrum.labels a).support.card → p ∈ e.symm '' body →
          p ∈ tsupport (A.spectrum.partition (mixedGridCell A.spectrum.labels a)) ∧
          mixedRate.Pays site.amplitude site.δ tauₛ (t.val + 1) f) := by
    by_cases hs : (mixedGridLabel A.spectrum.labels a).support.card ≤ 1
    · let c := mixedGridCell A.spectrum.labels a
      have active : (tsupport (A.spectrum.partition c)).Nonempty := by
        have selected : mixedGridLabel A.spectrum.labels a ∈ A.spectrum.labels c :=
          (mixedGridIndex A.spectrum.labels a).2.property
        unfold RegisteredGridSpectrum.labels at selected
        obtain ⟨_, _, _, w, hw, _⟩ := selectedReturnWordSet_spec selected
        rw [sourceBody] at hw
        obtain ⟨x, hx, _⟩ := hw
        exact ⟨x, hx⟩
      obtain ⟨owner, D₀, B₀, u, f, op, inside, target, window, ball, carried, span, re, im, amount⟩ :=
        hSingle a hs
      let e := site.chart owner
      let held := tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField
      let body := B₀ ∩ e.symm ⁻¹' held
      have supported : held ⊆ e.symm '' body := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := carried hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      obtain ⟨pay, first, second, spent⟩ :=
        band0_highOrder_home site.positive hδPos hd₀SqPos hδLe span sourceₛ fixed growth re im amount
      refine ⟨owner, D₀, B₀, body, pay,
        ⟨⟨op, inter_subset_left, inside, target, (Set.image_mono inter_subset_left).trans window⟩, supported⟩,
        ⟨first, second⟩, ?_, fun h => False.elim (Nat.not_succ_le_self 1 (h.trans hs))⟩
      intro _ touched
      obtain ⟨x, hx, eq⟩ := touched
      have present : p ∈ held := by rw [← eq]; exact hx.2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, active, ball p present⟩, spent⟩
    · have hge2 : 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card := Nat.lt_of_not_ge hs
      obtain ⟨src, D₀, S₀, B₀, f, geo, supp, mask, paid, re, im⟩ := hMulti a hge2
      exact ⟨src, D₀, S₀, B₀, f, ⟨geo, supp⟩, ⟨re, im⟩,
        fun h => False.elim (hs h), fun _ hp => ⟨mask hp, paid⟩⟩
  choose owner domain samples body fee rows using per
  let active := activeIntegerPacketModes site.chart owner body b z
  have occupied (a) (ha : a ∈ active) : p ∈ (site.chart (owner a)).symm '' body a :=
    (Finset.mem_filter.mp ha).2
  have tauNN : 0 ≤ tauₛ := add_nonneg parsₛ.beta_pos.le parsₛ.eta_pos.le
  have spent : combined.Pays site.amplitude site.δ tauₛ (t.val + 1) (∑ a ∈ active, fee a) :=
    history_fine_return_active site phase wave A.spectrum cover rooms overlap
      tauₛ tauNN pricesₛ.primaryCount singleCount single mixedRate charged loss p active fee cells
      bill (fun a ha h => (rows a).2.2.1 h (occupied a ha))
        (fun a ha h => (rows a).2.2.2 h (occupied a ha))
  let chartJ₂ : ℝ≥0 := returnedVelocityChartPrice
    (site.atlas.returnedVelocityTransition site.window site.closed site.inside J₂) J₂
  obtain ⟨O, fees, op, hit, target, observed, total⟩ :=
    MixedPhysicalWeight.returned_velocity_mode_window A.output site phase wave J₂ d₀ hd₀Le1
      owner domain samples body (fun a => (rows a).1.1) (fun a => (rows a).1.2)
      fee (fun a => (rows a).2.1) chartJ₂ le_rfl combined tauₛ (t.val + 1) b z hz spent
  exact ⟨O, fees, op, hit, target, observed, total⟩

/-- Exact loss bound for `band0HighOrderModeRate`: when `mixedRate.loss ≤ ((sourceₛ).times (offerₛ).2).loss`
and `growth ≤ 2 * depthₛ + 3` (with standard `cost` loss invariants), `band0HighOrderModeRate.loss`
is bounded by `(bookₛ.2 (t.val + 1)).loss` — **100% independent of `J₂`!** -/
theorem band0HighOrderModeRate_loss_le
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (hzero : (cost.mean 0).loss = 0)
    (hinit : cost.primary.loss = cost.primaryCount.loss + ((quarticFeedbackOrder m₀ (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0))
    (hreserve : ((8 * (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss)
    (J₂ : ℕ) (fixed growth : ℝ≥0) (mixedRate : ForcingSeedRate)
    (hgrowth : growth ≤ ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ≥0)) :
    let depthₛ := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let countₛ := nativeGridCountRate «ι» n
    let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      m₀ depthₛ ratesₛ pricesₛ countₛ
    let offerₛ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)
    let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
    mixedRate.loss ≤ (sourceₛ.times offerₛ.2).loss →
    (band0HighOrderModeRate (q := q) (t := t) j β basis site r m₀ rawRates cost J₂ fixed growth mixedRate).loss ≤
      (bookₛ.2 t.succ).loss := by
  intro depthₛ grade₀ ratesₛ pricesₛ countₛ bookₛ offerₛ sourceₛ hmixed
  let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  let singleCount := historyFineCellRate «ι» n pricesₛ.primaryCount
  have hraw := history_fine_return_loss (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
    hzero hinit hreserve t (s := 2 * depthₛ + 2) le_rfl
  have hSingleLoss : (singleCount.times (band0HighOrderSingleRate sourceₛ J₂ fixed growth)).loss ≤
      max (cost.mean t).loss
        (mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed countₛ)
          (sourceₛ.times offerₛ.2)).loss := by
    have hcnt : singleCount.loss = pricesₛ.primaryCount.loss := by
      change 0 + pricesₛ.primaryCount.loss = _; exact zero_add _
    have hprod : (singleCount.times (band0HighOrderSingleRate sourceₛ J₂ fixed growth)).loss =
        pricesₛ.primaryCount.loss + (sourceₛ.loss + growth) := by
      change singleCount.loss + (sourceₛ.loss + growth) = _
      rw [hcnt]
    rw [hprod]
    exact (add_le_add le_rfl (add_le_add le_rfl hgrowth)).trans hraw
  have hMixedLoss :
      (mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed countₛ) mixedRate).loss ≤
      (mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed countₛ)
        (sourceₛ.times offerₛ.2)).loss := by
    change (0 + ((t.val + 2 : ℕ) : ℝ≥0) * pricesₛ.primaryCount.loss) + mixedRate.loss ≤
      (0 + ((t.val + 2 : ℕ) : ℝ≥0) * pricesₛ.primaryCount.loss) + (sourceₛ.times offerₛ.2).loss
    exact add_le_add le_rfl hmixed
  have hBookSlot : (bookₛ.2 t.succ).loss =
      max (cost.mean t).loss
        (mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed countₛ)
          (sourceₛ.times offerₛ.2)).loss := by
    fin_cases t <;>
      (change max (cost.mean _).loss (0 + _ * _ + (0 + _)) =
        max (cost.mean _).loss (0 + _ * _ + _); simp only [zero_add]; rfl)
  rw [hBookSlot]
  change 0 + max (singleCount.times (band0HighOrderSingleRate sourceₛ J₂ fixed growth)).loss
    (mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed countₛ) mixedRate).loss ≤ _
  rw [zero_add]
  exact max_le hSingleLoss (hMixedLoss.trans (le_max_right _ _))

/-! ### Section 2B: Enlarged Single-Letter Cell Counting (`R_harm * d₀ * h ^ (-par.β)`)

When W3's single-letter Hermite rooms use `ρ = h ^ par.β` (`HistoryFineFlight.history_fine_radius`),
each harmonic mode `A.modes a` is supported inside an enlarged cell ball of radius
`R_harm * mesh * h ^ (-par.β)`. Counting active grid cells within that radius costs only an
extra `h ^ (-n * par.β)` factor (loss `+ n`), which fits cleanly inside `many.loss` whenever
`n + depthₛ ≤ primaryCount.loss`, with **ZERO change** to `par`, `book`, or `A_tight`. -/

/-- Enlarged single-letter cell count rate for harmonic rooms of radius `R_harm * mesh * h ^ (-β)`. -/
def enlargedHistoryCellRate («ι» : Type*) [Fintype «ι»] (n : ℕ) (R_harm : ℝ≥0)
    (primary : ForcingSeedRate) : ForcingSeedRate :=
  let factor : ℝ≥0 := ⟨8 * ((Fintype.card «ι» : ℝ) * (2 * (R_harm : ℝ) + 5) ^ n), by positivity⟩
  (⟨factor, (n : ℝ≥0)⟩ : ForcingSeedRate).times primary

theorem enlargedHistoryCellRate_loss («ι» : Type*) [Fintype «ι»] (n : ℕ) (R_harm : ℝ≥0)
    (primary : ForcingSeedRate) :
    (enlargedHistoryCellRate «ι» n R_harm primary).loss = (n : ℝ≥0) + primary.loss := rfl

/-- Enlarged-ball analogue of `history_fine_return_cells` at radius `R_harm * mesh * h ^ (-β)`. -/
theorem enlarged_history_fine_return_cells
    {U V Z : MixedPhysicalWeight Reg n M} {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut}
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave G cover)
    (β_val τ : ℝ) (hβ : 0 ≤ β_val) (hβLe : β_val ≤ τ) (R_harm : ℝ≥0)
    (primary : ForcingSeedRate)
    (charged : cover.countRate ≤ primary.coefficient)
    (loss : (cover.loss : ℝ) ≤ (primary.loss : ℝ) * τ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (G.origin c, idx c)))
    (p : M) :
    let rad := (R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-β_val)
    let cells := Finset.univ.filter (fun c : Cut =>
      (tsupport (G.partition c)).Nonempty ∧
      site.chart (G.origin c) p ∈ closedBall (nativeGridCenter (origin (G.origin c)) mesh (idx c)) rad)
    (enlargedHistoryCellRate «ι» n R_harm primary).Pays site.amplitude site.δ τ 0
      ((∑ c ∈ cells, 8 * (G.palette c).card : ℕ) : ℝ) := by
  intro rad cells
  have hβpowGe1 : 1 ≤ site.amplitude ^ (-β_val) := by
    rw [Real.rpow_neg site.positive.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos site.positive _)).mpr
      (Real.rpow_le_one site.positive.le site.small hβ)
  have hrad_nn : 0 ≤ (R_harm : ℝ) * site.amplitude ^ (-β_val) :=
    mul_nonneg R_harm.property (Real.rpow_nonneg site.positive.le _)
  have hits (c : Cut) (h : c ∈ cells) := (Finset.mem_filter.mp h).2
  have cnt := primary_grid_card_of_real_coordinate_bounds cells G.origin idx unique
    (fun o k => nativeChart (site.chart o) (origin o) mesh p k) hrad_nn (by
      intro c hc k
      let o := G.origin c
      let z := nativeGridCenter (origin o) mesh (idx c)
      have close : dist (site.chart o p) z ≤ rad := mem_closedBall.mp (hits c hc).2
      rw [dist_eq_norm] at close
      have coord : |(site.chart o p - z) k| ≤ rad := by
        simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (site.chart o p - z) k).trans close
      rw [← nativeGridChart_coord]
      change |(((mesh : ℝ)⁻¹ • (site.chart o p - z)) : X) k| ≤ _
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr mesh.property)]
      refine (inv_mul_le_iff₀ mesh.property).mpr ?_
      exact coord.trans_eq (by dsimp only [rad]; ring))
  have hPowPull : (2 * ((R_harm : ℝ) * site.amplitude ^ (-β_val)) + 5) ^ n ≤
      (2 * (R_harm : ℝ) + 5) ^ n * site.amplitude ^ (-((n : ℝ) * τ)) := by
    have hBase : 2 * ((R_harm : ℝ) * site.amplitude ^ (-β_val)) + 5 ≤
        (2 * (R_harm : ℝ) + 5) * site.amplitude ^ (-β_val) := by
      nlinarith only [hβpowGe1, R_harm.property]
    have h1 := pow_le_pow_left₀ (by positivity) hBase n
    rw [mul_pow, ← Real.rpow_mul_natCast site.positive.le] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (by nlinarith only [hβLe, Nat.cast_nonneg (α := ℝ) n])
  let factor : ℝ≥0 := ⟨8 * ((Fintype.card «ι» : ℝ) * (2 * (R_harm : ℝ) + 5) ^ n), by positivity⟩
  have cardinal : (⟨factor, (n : ℝ≥0)⟩ : ForcingSeedRate).Pays site.amplitude site.δ τ 0
      (8 * (cells.card : ℝ)) := by
    refine ⟨by positivity, ?_⟩
    unfold ForcingSeedRate.value
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one, NNReal.coe_natCast]
    have hNeg : -((n : ℝ) * τ) = -(n : ℝ) * τ := by ring
    rw [← hNeg]
    calc
      8 * (cells.card : ℝ) ≤ 8 * ((Fintype.card «ι» : ℝ) *
          (2 * ((R_harm : ℝ) * site.amplitude ^ (-β_val)) + 5) ^ n) :=
        mul_le_mul_of_nonneg_left cnt (by norm_num)
      _ ≤ 8 * ((Fintype.card «ι» : ℝ) * ((2 * (R_harm : ℝ) + 5) ^ n *
          site.amplitude ^ (-((n : ℝ) * τ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hPowPull (Nat.cast_nonneg _)) (by norm_num)
      _ = (factor : ℝ) * site.amplitude ^ (-((n : ℝ) * τ)) := by
        change 8 * ((Fintype.card «ι» : ℝ) * ((2 * (R_harm : ℝ) + 5) ^ n *
          site.amplitude ^ (-((n : ℝ) * τ)))) =
          (8 * ((Fintype.card «ι» : ℝ) * (2 * (R_harm : ℝ) + 5) ^ n)) *
            site.amplitude ^ (-((n : ℝ) * τ))
        ring
  let B := primary.value site.amplitude site.δ τ 0
  have one : primary.Pays site.amplitude site.δ τ 0 B :=
    ⟨primary.value_nonneg site.positive.le (Real.rpow_nonneg site.positive.le _) _ _, le_rfl⟩
  have each (c : Cut) (hc : c ∈ cells) : ((G.palette c).card : ℝ) ≤ B := by
    obtain ⟨x, hx⟩ := (hits c hc).1
    obtain ⟨pool, hpool, sub⟩ := rooms x
    have limit : ((G.palette c).card : ℝ) ≤ pool.card := by
      exact_mod_cast Finset.card_le_card (sub c hx)
    refine limit.trans (hpool.trans ?_)
    simpa [B, ForcingSeedRate.value] using mul_le_mul (by exact_mod_cast charged :
      (cover.countRate : ℝ) ≤ primary.coefficient)
      (Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (by linarith only [loss] : -(primary.loss : ℝ) * τ ≤ -(cover.loss : ℝ)))
      (Real.rpow_nonneg site.positive.le _) primary.coefficient.2
  apply (cardinal.mul site.positive (Real.rpow_pos_of_pos site.positive _) one).down (Nat.cast_nonneg _)
  push_cast
  calc
    _ ≤ ∑ _c ∈ cells, (8 : ℝ) * B := Finset.sum_le_sum
      (fun c hc => mul_le_mul_of_nonneg_left (each c hc) (by norm_num))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Enlarged-radius single-letter harmonic receipts (`R_harm * mesh * h ^ (-par.β)`) at standard
feedback grade `grade₀ + 2`, compatible with W3's `ρ = h ^ par.β` Hermite rooms. -/
def EnlargedHistoryHarmonicReceipts
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {U V Z : MixedPhysicalWeight Reg n M} {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (R_harm fixed growth : ℝ≥0) : Prop :=
  let live := site.withMaterialPhases phase wave
  let depthₛ := nativeGridFeedbackDepth n r
  let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
  let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
  let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
  let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
  let tauₛ := parsₛ.β + parsₛ.η
  let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
  let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
  ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
    let c := mixedGridCell A.spectrum.labels a
    let o := A.spectrum.origin c
    ∃ (owner : «ι») (domain sample : Set X) (u : Pos) (f : ℝ),
      let e := site.chart owner
      let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase owner) (live.wavelength owner)
      IsOpen domain ∧ sample ⊆ domain ∧ domain ⊆ e.target ∧
      e.symm '' sample ⊆ site.window owner ∧
      (∀ y ∈ tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField,
        site.chart o y ∈ closedBall (nativeGridCenter (origin o) mesh (idx c))
          ((R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-parsₛ.β))) ∧
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' sample ∧
      site.δ ≤ 2 * (u : ℝ) ^ 2 ∧
      ForcingJet (grade₀ + 2) u domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
      ForcingJet (grade₀ + 2) u domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f ∧
      (u : ℝ) ^ 3 * f ≤ sourceₛ.value site.amplitude site.δ tauₛ t.val *
        site.amplitude ^ (-(growth : ℝ) * tauₛ) * (fixed : ℝ)

/-- Enlarged-radius arbitrary-order `J₂` Band-0 single-letter harmonic receipts at `d₀`. -/
def EnlargedBand0HighOrderHarmonicReceipts
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {U V Z : MixedPhysicalWeight Reg n M} {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (R_harm : ℝ≥0) (J₂ : ℕ) (fixed growth : ℝ≥0) : Prop :=
  let live := site.withMaterialPhases phase wave
  let depthₛ := nativeGridFeedbackDepth n r
  let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
  let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
  let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
  let tauₛ := parsₛ.β + parsₛ.η
  let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
  let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
  ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
    let c := mixedGridCell A.spectrum.labels a
    let o := A.spectrum.origin c
    ∃ (owner : «ι») (domain sample : Set X) (u : Pos) (f : ℝ),
      let e := site.chart owner
      let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase owner) (live.wavelength owner)
      IsOpen domain ∧ sample ⊆ domain ∧ domain ⊆ e.target ∧
      e.symm '' sample ⊆ site.window owner ∧
      (∀ y ∈ tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField,
        site.chart o y ∈ closedBall (nativeGridCenter (origin o) mesh (idx c))
          ((R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-parsₛ.β))) ∧
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' sample ∧
      site.amplitude ^ blockExponent r ≤ 2 * (u : ℝ) ^ 2 ∧
      ForcingJet J₂ u domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
      ForcingJet J₂ u domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f ∧
      (u : ℝ) ^ 3 * f ≤ sourceₛ.value site.amplitude site.δ tauₛ t.val *
        site.amplitude ^ (-(growth : ℝ) * tauₛ) * (fixed : ℝ)

/-- Combined arbitrary-order `J₂` Band-0 mode velocity rate using `enlargedHistoryCellRate`. -/
def enlargedBand0HighOrderModeRate
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (R_harm : ℝ≥0) (J₂ : ℕ) (fixed growth : ℝ≥0) (mixedRate : ForcingSeedRate) :
    ForcingSeedRate :=
  let depthₛ := nativeGridFeedbackDepth n r
  let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
  let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
  let countₛ := nativeGridCountRate «ι» n
  let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    m₀ depthₛ ratesₛ pricesₛ countₛ
  let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
  let chartJ₂ : ℝ≥0 := returnedVelocityChartPrice
    (site.atlas.returnedVelocityTransition site.window site.closed site.inside J₂) J₂
  let cellCount := enlargedHistoryCellRate «ι» n R_harm pricesₛ.primaryCount
  let single := band0HighOrderSingleRate sourceₛ J₂ fixed growth
  let combined := (cellCount.times single).plus
    (mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed countₛ) mixedRate)
  (ForcingSeedRate.fixed chartJ₂).times combined

/-- Two-band analogue of `HistoryFineReceipts` allowing multi-letter words on EITHER Band 0
(`base.exponent = blockExponent r`) OR Band 1 (`base.exponent = blockExponent r + 2 * parsₛ.β`). -/
def TwoBandMixedReceipts
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {U V Z : MixedPhysicalWeight Reg n M} {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut) :
    Prop :=
  let live := site.withMaterialPhases phase wave
  let depthₛ := nativeGridFeedbackDepth n r
  let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
  let orderₛ := quarticFeedbackSourceOrder m₀ depthₛ t.castSucc
  let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
  let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
  let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
  let tauₛ := parsₛ.β + parsₛ.η
  let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
  let offerₛ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)
  ((∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1) ∨
  ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S (CriticalEmbedding.E n) n q,
    ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
      let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
      let mask := fun y : X => A.spectrum.partition (mixedGridCell A.spectrum.labels a)
        ((site.chart base.source).symm y)
      ((ratesₛ t.castSucc).words j β basis ({base.blank with seed := 1} : MixedIntegerWord Reg «ι» S X n q)
          (site.chart base.source) site.G site.slope site.amplitude orderₛ ∧
        base.domain ∩ tsupport mask ⊆ base.outerBody ∧
        (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
        (base.exponent = blockExponent r ∨ base.exponent = blockExponent r + 2 * parsₛ.β)) ∧
      let D₀ := base.prepaidMaterialCell j live U V Z t.castSucc mask orderₛ
        (pricesₛ.mask t.castSucc) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ
      let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase D₀.source) (live.wavelength D₀.source)
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
      ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * offerₛ.2.value site.amplitude site.δ 0 1 ∧
        ∀ N ≤ grade₀ + 2, ∀ v : Pos,
          let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
          let e := site.chart D₀.source
          ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
          ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e x (some a)).2) fee)

/-- Two-band analogue of `history_fine_return_slots`: at fine width `v = √(h ^ (e + 2β))`,
`v / √(h ^ D₀.exponent) ≤ 1` holds for BOTH `D₀.exponent = e` and `D₀.exponent = e + 2β`,
so `max 1 (...) = 1` with ZERO extra loss! -/
theorem twoBand_return_slots
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {U V Z : MixedPhysicalWeight Reg n M} {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (actual : TwoBandMixedReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A)
    (k : Fin 3) (later : t.castSucc < k) :
    let live := site.withMaterialPhases phase wave
    let depthₛ := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
    let tauₛ := parsₛ.β + parsₛ.η
    let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
    let offerₛ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)
    let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
    let N := quarticFeedbackSourceOrder m₀ depthₛ k
    let fineₛ := blockExponent r + 2 * parsₛ.β
    let v : Pos := ⟨Real.sqrt (site.amplitude ^ fineₛ),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
    ∃ (src : «ι») (domain samples body : Set X) (f : ℝ),
      let e := site.chart src
      let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase src) (live.wavelength src)
      (IsOpen domain ∧ body ⊆ samples ∧ samples ⊆ domain ∧
        domain ⊆ e.target ∧ e.symm '' body ⊆ site.window src) ∧
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body ∧
      e.symm '' body ⊆ tsupport (A.spectrum.partition (mixedGridCell A.spectrum.labels a)) ∧
      (sourceₛ.times offerₛ.2).Pays site.amplitude site.δ tauₛ (t.val + 1) f ∧
      ForcingJet N v domain samples (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
      ForcingJet N v domain samples (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f := by
  intro live depthₛ grade₀ ratesₛ windowsₛ pricesₛ parsₛ tauₛ bookₛ offerₛ sourceₛ N fineₛ v a ha
  rcases actual with pure | ⟨geometry, rows⟩
  · exact False.elim (Nat.not_succ_le_self 1 (ha.trans (pure a)))
  let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
  let c := mixedGridCell A.spectrum.labels a
  let e := site.chart base.source
  let mask := fun y : X => A.spectrum.partition c (e.symm y)
  let orderₛ := quarticFeedbackSourceOrder m₀ depthₛ t.castSucc
  let D₀ := base.prepaidMaterialCell j live U V Z t.castSucc mask orderₛ
    (pricesₛ.mask t.castSucc) (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) tauₛ
  obtain ⟨⟨geom, outer, inside, width⟩, carried, f, nn, bound, read⟩ := rows a ha
  have killed (y : X) (dead : mask y = 0) :
      D₀.forcing.1 y = 0 ∧ D₀.forcing.2 y = 0 := by
    simp only [D₀, MixedIntegerWord.prepaidMaterialCell, MixedIntegerWord.withFoldedSource,
      quarticFoldedSourceRows, dead, zero_smul, and_self]
  have placed : D₀.body ⊆ D₀.outerBody := by
    apply mixedWordBody_subset D₀.forcing geom.compact.isClosed
    intro y hy outside
    exact killed y
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => outside (outer ⟨hy, h⟩))).eq_of_nhds
  have target : D₀.body ⊆ e.target :=
    placed.trans (geom.sampledBody.trans (geom.sample.trans geom.inChart))
  refine ⟨D₀.source, D₀.domain, D₀.samples, D₀.body, f,
    ⟨geom.openDomain, placed.trans geom.sampledBody, geom.sample, geom.inChart,
      (Set.image_mono placed).trans inside⟩, carried, ?_, ?_, ?_⟩
  · exact mixedWordBody_subset_material_support e D₀ (A.spectrum.partition c) target
      (fun y _ zero => killed y zero)
  · have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have paid : sourceₛ.Pays site.amplitude site.δ tauₛ t.val
        (sourceₛ.value site.amplitude site.δ tauₛ t.val) :=
      ⟨sourceₛ.value_nonneg site.positive.le dp.le _ _, le_rfl⟩
    have proportional : f ≤ sourceₛ.value site.amplitude site.δ tauₛ t.val *
        offerₛ.2.value site.amplitude site.δ 0 1 := by
      dsimp only [sourceₛ, bookₛ]
      rw [prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n) t.castSucc]
      exact bound
    apply paid.mul_slot site.positive dp nn
    refine proportional.trans (mul_le_mul_of_nonneg_left ?_ paid.nonneg)
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dp.le _)
    apply mul_le_mul_of_nonneg_left _ offerₛ.2.coefficient.2
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (mul_le_mul_of_nonpos_left (add_nonneg parsₛ.beta_pos.le parsₛ.eta_pos.le)
        (neg_nonpos.mpr offerₛ.2.loss.2))
  · have below : N ≤ grade₀ + 2 := quarticFeedback_earlier_order m₀ depthₛ t.castSucc k later
    have hExpLe : D₀.exponent ≤ fineₛ := by
      have hW : D₀.exponent = base.exponent := rfl
      rw [hW]
      rcases width with h0 | h1
      · rw [h0]; exact le_add_of_nonneg_right (mul_nonneg (by norm_num) parsₛ.beta_pos.le)
      · exact h1.le
    have hPowLe : site.amplitude ^ fineₛ ≤ site.amplitude ^ D₀.exponent :=
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small hExpLe
    have hDenPos : 0 < Real.sqrt (site.amplitude ^ D₀.exponent) :=
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)
    have hDivLe : (v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent) ≤ 1 :=
      (div_le_one hDenPos).mpr (Real.sqrt_le_sqrt hPowLe)
    have ratio : max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent)) = 1 :=
      max_eq_left hDivLe
    have jets := read N below v
    dsimp only at jets
    rw [ratio, one_pow, one_mul] at jets
    exact jets

/-- Two-band fine-width return reader using `TwoBandMixedReceipts` +
`EnlargedHistoryHarmonicReceipts` + `enlargedHistoryCellRate`. Works seamlessly whether
multi-letter words sit on Band 0 (`blockExponent r`) OR Band 1 (`blockExponent r + 2 * β`)! -/
theorem enlarged_twoBand_return_read
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {U V Z : MixedPhysicalWeight Reg n M} {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (actual : TwoBandMixedReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave A.spectrum cover)
    (overlap : ∀ x, (A.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (charged : cover.countRate ≤
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤
      ((cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.loss : ℝ) *
        ((pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β +
         (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).η))
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (A.spectrum.origin c, idx c)))
    (sourceBody : ∀ c, A.spectrum.body c =
      site.chart (A.spectrum.origin c) '' tsupport (A.spectrum.partition c))
    (width : site.exponent = blockExponent r +
      2 * (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β)
    (R_harm fixed growth : ℝ≥0)
    (one : EnlargedHistoryHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A
      origin mesh idx R_harm fixed growth) :
    let live := site.withMaterialPhases phase wave
    let depthₛ := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let countₛ := nativeGridCountRate «ι» n
    let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost
    let tauₛ := parsₛ.β + parsₛ.η
    let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      m₀ depthₛ ratesₛ pricesₛ countₛ
    let offerₛ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)
    let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
    let finePower := site.amplitude ^ (blockExponent r + 2 * parsₛ.β)
    let meshFine : Pos := ⟨Real.sqrt finePower,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let cellCount := enlargedHistoryCellRate «ι» n R_harm pricesₛ.primaryCount
    let rate := historyFineSingleRate sourceₛ grade₀ fixed growth
    let manyₛ := mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed countₛ)
      (sourceₛ.times offerₛ.2)
    let combined := (cellCount.times rate).plus manyₛ
    let fee := (cost.mean t).plus ((ForcingSeedRate.fixed (pricesₛ.chart t)).times combined)
    ∀ k : Fin 3, t.castSucc < k → ∀ b z, z ∈ site.obs b →
      live.observedVelocityWindow A.output b (quarticFeedbackSourceOrder m₀ depthₛ k)
        meshFine fee tauₛ (t.val + 1) z := by
  classical
  intro live depthₛ grade₀ ratesₛ pricesₛ countₛ parsₛ tauₛ bookₛ offerₛ sourceₛ
    finePower meshFine cellCount rate manyₛ combined fee k later b z hz
  let N := quarticFeedbackSourceOrder m₀ depthₛ k
  let p := (site.chart b).symm z
  let rad := (R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-parsₛ.β)
  let cells := Finset.univ.filter (fun c : Cut =>
    (tsupport (A.spectrum.partition c)).Nonempty ∧
    site.chart (A.spectrum.origin c) p ∈ closedBall
      (nativeGridCenter (origin (A.spectrum.origin c)) mesh (idx c)) rad)
  have bill := enlarged_history_fine_return_cells (t := t) site phase wave cover rooms
    parsₛ.β tauₛ parsₛ.beta_pos.le (le_add_of_nonneg_right parsₛ.eta_pos.le) R_harm
    pricesₛ.primaryCount charged loss origin mesh idx unique p
  have below := quarticFeedback_earlier_order m₀ depthₛ t.castSucc k later
  have mixed := twoBand_return_slots (q := q) j β basis site phase wave r m₀ rawRates cost A actual k later
  have per (a : Fin A.spectrum.count) :
      ∃ (o : «ι») (domain sample body : Set X) (f : ℝ),
        let e := site.chart o
        let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase o) (live.wavelength o)
        ((IsOpen domain ∧ body ⊆ sample ∧ sample ⊆ domain ∧
          domain ⊆ e.target ∧ e.symm '' body ⊆ site.window o) ∧
          tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body) ∧
        (ForcingJet N meshFine domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
          ForcingJet N meshFine domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f) ∧
        ((mixedGridLabel A.spectrum.labels a).support.card ≤ 1 → p ∈ e.symm '' body →
          mixedGridCell A.spectrum.labels a ∈ cells ∧ rate.Pays site.amplitude site.δ tauₛ (t.val + 1) f) ∧
        (2 ≤ (mixedGridLabel A.spectrum.labels a).support.card → p ∈ e.symm '' body →
          p ∈ tsupport (A.spectrum.partition (mixedGridCell A.spectrum.labels a)) ∧
          (sourceₛ.times offerₛ.2).Pays site.amplitude site.δ tauₛ (t.val + 1) f) := by
    by_cases hs : (mixedGridLabel A.spectrum.labels a).support.card ≤ 1
    · let c := mixedGridCell A.spectrum.labels a
      have active : (tsupport (A.spectrum.partition c)).Nonempty := by
        have selected : mixedGridLabel A.spectrum.labels a ∈ A.spectrum.labels c :=
          (mixedGridIndex A.spectrum.labels a).2.property
        unfold RegisteredGridSpectrum.labels at selected
        obtain ⟨_, _, _, w, hw, _⟩ := selectedReturnWordSet_spec selected
        rw [sourceBody] at hw
        obtain ⟨x, hx, _⟩ := hw
        exact ⟨x, hx⟩
      obtain ⟨owner, D₀, B₀, u, f, op, inside, target, window, ball, carried, span, re, im, amount⟩ :=
        one a hs
      let e := site.chart owner
      let held := tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField
      let body := B₀ ∩ e.symm ⁻¹' held
      have supported : held ⊆ e.symm '' body := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := carried hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      have delta : site.δ = finePower := by unfold MixedPhysicalSite.δ; rw [width]
      have clock : finePower ≤ 2 * (u : ℝ) ^ 2 := by rw [← delta]; exact span
      have price : (u : ℝ) ^ 3 * f ≤ sourceₛ.value site.amplitude finePower tauₛ t.val *
          site.amplitude ^ (-(growth : ℝ) * tauₛ) * (fixed : ℝ) := by rw [← delta]; exact amount
      obtain ⟨pay, first, second, spent⟩ := history_fine_return_home site.positive
        (Real.rpow_pos_of_pos site.positive _) clock sourceₛ fixed growth below re im price
      refine ⟨owner, D₀, B₀, body, pay, ⟨⟨op, inter_subset_left, inside, target,
          (Set.image_mono inter_subset_left).trans window⟩, supported⟩, ⟨first, second⟩, ?_,
          fun h => False.elim (Nat.not_succ_le_self 1 (h.trans hs))⟩
      intro _ touched
      obtain ⟨x, hx, eq⟩ := touched
      have present : p ∈ held := by rw [← eq]; exact hx.2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, active, ball p present⟩, by rw [delta]; exact spent⟩
    · obtain ⟨o, D₀, S₀, B₀, f, geo, support, mask, paid, rows⟩ := mixed a (Nat.lt_of_not_ge hs)
      exact ⟨o, D₀, S₀, B₀, f, ⟨geo, support⟩, rows,
        fun h => False.elim (hs h), fun _ h => ⟨mask h, paid⟩⟩
  choose owner domain samples body fee rows using per
  let active := activeIntegerPacketModes site.chart owner body b z
  have occupied (a) (ha : a ∈ active) : p ∈ (site.chart (owner a)).symm '' body a :=
    (Finset.mem_filter.mp ha).2
  have tauNN : 0 ≤ tauₛ := add_nonneg parsₛ.beta_pos.le parsₛ.eta_pos.le
  have spent : combined.Pays site.amplitude site.δ tauₛ (t.val + 1) (∑ a ∈ active, fee a) :=
    history_fine_return_active site phase wave A.spectrum cover rooms overlap
      tauₛ tauNN pricesₛ.primaryCount cellCount rate (sourceₛ.times offerₛ.2) charged loss
      p active fee cells bill (fun a ha h => (rows a).2.2.1 h (occupied a ha))
        (fun a ha h => (rows a).2.2.2 h (occupied a ha))
  have smaller : (meshFine : ℝ) ≤ Real.sqrt (site.amplitude ^ blockExponent r) :=
    Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) parsₛ.beta_pos.le)))
  have unit : (meshFine : ℝ) ≤ 1 :=
    smaller.trans ((Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small
      (blockExponent_pos r).le)).trans_eq Real.sqrt_one)
  have transition := (cost.physicalAtlasPrices_spec live r m₀).2.2 t k
  obtain ⟨O, f, op, hit, target, observed, total⟩ :=
    MixedPhysicalWeight.returned_velocity_mode_window A.output site phase wave N meshFine unit
      owner domain samples body (fun a => (rows a).1.1) (fun a => (rows a).1.2)
      fee (fun a => (rows a).2.1) (pricesₛ.chart t) transition combined tauₛ (t.val + 1) b z hz spent
  obtain ⟨meanFee, paidMean, derivatives⟩ := A.mean.jets t rfl b z hz
  obtain ⟨fees, table, price⟩ := MixedPhysicalWeight.returned_velocity_window_of_modes
    A.output site phase wave N meshFine (cost.mean t) ((ForcingSeedRate.fixed (pricesₛ.chart t)).times combined)
    tauNN (t.val + 1) b z (∑ u, meanFee u) paidMean
    (fun l hl => finiteNormalMean_observed_jet live A.mean.summands b z hz l _ _
      meshFine.property.le smaller meanFee (fun u => derivatives u l (hl.trans below)))
    O f op hit target observed total
  exact ⟨O, fees, op, hit, target, table, price⟩

/-- Arbitrary-order `J₂` Band-0 `d₀` mode velocity window using `EnlargedBand0HighOrderHarmonicReceipts`
+ `enlargedHistoryCellRate`. -/
theorem enlarged_band0_highOrder_return_modeVelocityWindow
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {U V Z : MixedPhysicalWeight Reg n M} {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave A.spectrum cover)
    (overlap : ∀ x, (A.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (charged : cover.countRate ≤
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤
      ((cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.loss : ℝ) *
        ((pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β +
         (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
          ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).η))
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (A.spectrum.origin c, idx c)))
    (sourceBody : ∀ c, A.spectrum.body c =
      site.chart (A.spectrum.origin c) '' tsupport (A.spectrum.partition c))
    (width : site.exponent = blockExponent r +
      2 * (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β)
    (R_harm : ℝ≥0) (J₂ : ℕ) (fixed growth : ℝ≥0) (mixedRate : ForcingSeedRate)
    (hSingle : EnlargedBand0HighOrderHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A
      origin mesh idx R_harm J₂ fixed growth)
    (hMulti : Band0HighOrderMultiReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A
      J₂ mixedRate) :
    let live := site.withMaterialPhases phase wave
    let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost
    let tauₛ := parsₛ.β + parsₛ.η
    let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let outRate := enlargedBand0HighOrderModeRate (q := q) (t := t) j β basis site r m₀ rawRates cost
      R_harm J₂ fixed growth mixedRate
    ∀ b z, z ∈ site.obs b →
      ModeVelocityWindow live A.output b J₂ d₀ outRate tauₛ (t.val + 1) z := by
  classical
  intro live parsₛ tauₛ d₀ outRate b z hz
  let depthₛ := nativeGridFeedbackDepth n r
  let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
  let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
  let countₛ := nativeGridCountRate «ι» n
  let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    m₀ depthₛ ratesₛ pricesₛ countₛ
  let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
  let p := (site.chart b).symm z
  let rad := (R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-parsₛ.β)
  let cells := Finset.univ.filter (fun c : Cut =>
    (tsupport (A.spectrum.partition c)).Nonempty ∧
    site.chart (A.spectrum.origin c) p ∈ closedBall
      (nativeGridCenter (origin (A.spectrum.origin c)) mesh (idx c)) rad)
  have bill := enlarged_history_fine_return_cells (t := t) site phase wave cover rooms
    parsₛ.β tauₛ parsₛ.beta_pos.le (le_add_of_nonneg_right parsₛ.eta_pos.le) R_harm
    pricesₛ.primaryCount charged loss origin mesh idx unique p
  have hd₀SqPos : 0 < site.amplitude ^ blockExponent r := Real.rpow_pos_of_pos site.positive _
  have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hδLe : site.δ ≤ site.amplitude ^ blockExponent r := by
    change site.amplitude ^ site.exponent ≤ site.amplitude ^ blockExponent r
    rw [width]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) parsₛ.beta_pos.le))
  have hd₀Le1 : (d₀ : ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small (blockExponent_pos r).le)).trans_eq
      Real.sqrt_one
  let cellCount := enlargedHistoryCellRate «ι» n R_harm pricesₛ.primaryCount
  let single := band0HighOrderSingleRate sourceₛ J₂ fixed growth
  let combined := (cellCount.times single).plus
    (mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed countₛ) mixedRate)
  have per (a : Fin A.spectrum.count) :
      ∃ (o : «ι») (domain sample body : Set X) (f : ℝ),
        let e := site.chart o
        let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase o) (live.wavelength o)
        ((IsOpen domain ∧ body ⊆ sample ∧ sample ⊆ domain ∧
          domain ⊆ e.target ∧ e.symm '' body ⊆ site.window o) ∧
          tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body) ∧
        (ForcingJet J₂ d₀ domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
          ForcingJet J₂ d₀ domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f) ∧
        ((mixedGridLabel A.spectrum.labels a).support.card ≤ 1 → p ∈ e.symm '' body →
          mixedGridCell A.spectrum.labels a ∈ cells ∧ single.Pays site.amplitude site.δ tauₛ (t.val + 1) f) ∧
        (2 ≤ (mixedGridLabel A.spectrum.labels a).support.card → p ∈ e.symm '' body →
          p ∈ tsupport (A.spectrum.partition (mixedGridCell A.spectrum.labels a)) ∧
          mixedRate.Pays site.amplitude site.δ tauₛ (t.val + 1) f) := by
    by_cases hs : (mixedGridLabel A.spectrum.labels a).support.card ≤ 1
    · let c := mixedGridCell A.spectrum.labels a
      have active : (tsupport (A.spectrum.partition c)).Nonempty := by
        have selected : mixedGridLabel A.spectrum.labels a ∈ A.spectrum.labels c :=
          (mixedGridIndex A.spectrum.labels a).2.property
        unfold RegisteredGridSpectrum.labels at selected
        obtain ⟨_, _, _, w, hw, _⟩ := selectedReturnWordSet_spec selected
        rw [sourceBody] at hw
        obtain ⟨x, hx, _⟩ := hw
        exact ⟨x, hx⟩
      obtain ⟨owner, D₀, B₀, u, f, op, inside, target, window, ball, carried, span, re, im, amount⟩ :=
        hSingle a hs
      let e := site.chart owner
      let held := tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField
      let body := B₀ ∩ e.symm ⁻¹' held
      have supported : held ⊆ e.symm '' body := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := carried hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      obtain ⟨pay, first, second, spent⟩ :=
        band0_highOrder_home site.positive hδPos hd₀SqPos hδLe span sourceₛ fixed growth re im amount
      refine ⟨owner, D₀, B₀, body, pay,
        ⟨⟨op, inter_subset_left, inside, target, (Set.image_mono inter_subset_left).trans window⟩, supported⟩,
        ⟨first, second⟩, ?_, fun h => False.elim (Nat.not_succ_le_self 1 (h.trans hs))⟩
      intro _ touched
      obtain ⟨x, hx, eq⟩ := touched
      have present : p ∈ held := by rw [← eq]; exact hx.2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, active, ball p present⟩, spent⟩
    · have hge2 : 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card := Nat.lt_of_not_ge hs
      obtain ⟨src, D₀, S₀, B₀, f, geo, supp, mask, paid, re, im⟩ := hMulti a hge2
      exact ⟨src, D₀, S₀, B₀, f, ⟨geo, supp⟩, ⟨re, im⟩,
        fun h => False.elim (hs h), fun _ hp => ⟨mask hp, paid⟩⟩
  choose owner domain samples body fee rows using per
  let active := activeIntegerPacketModes site.chart owner body b z
  have occupied (a) (ha : a ∈ active) : p ∈ (site.chart (owner a)).symm '' body a :=
    (Finset.mem_filter.mp ha).2
  have tauNN : 0 ≤ tauₛ := add_nonneg parsₛ.beta_pos.le parsₛ.eta_pos.le
  have spent : combined.Pays site.amplitude site.δ tauₛ (t.val + 1) (∑ a ∈ active, fee a) :=
    history_fine_return_active site phase wave A.spectrum cover rooms overlap
      tauₛ tauNN pricesₛ.primaryCount cellCount single mixedRate charged loss p active fee cells
      bill (fun a ha h => (rows a).2.2.1 h (occupied a ha))
        (fun a ha h => (rows a).2.2.2 h (occupied a ha))
  let chartJ₂ : ℝ≥0 := returnedVelocityChartPrice
    (site.atlas.returnedVelocityTransition site.window site.closed site.inside J₂) J₂
  obtain ⟨O, fees, op, hit, target, observed, total⟩ :=
    MixedPhysicalWeight.returned_velocity_mode_window A.output site phase wave J₂ d₀ hd₀Le1
      owner domain samples body (fun a => (rows a).1.1) (fun a => (rows a).1.2)
      fee (fun a => (rows a).2.1) chartJ₂ le_rfl combined tauₛ (t.val + 1) b z hz spent
  exact ⟨O, fees, op, hit, target, observed, total⟩

/-- Pure pre-state loss arithmetic for `enlargedHistoryCellRate`: whenever
`(n : ℝ≥0) + (depthₛ : ℝ≥0) ≤ cost.primaryCount.loss` and `growth ≤ 2 * depthₛ + 3`,
the enlarged single-letter loss `((n + C) + (src.loss + growth))` fits directly inside `many.loss`
for BOTH `t = 0` and `t = 1` — with ZERO change to `par`, `book`, or `A_tight`! -/
theorem enlarged_history_fine_return_loss
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (hCnt : (n : ℝ≥0) + (nativeGridFeedbackDepth n r : ℝ≥0) ≤ cost.primaryCount.loss)
    (R_harm : ℝ≥0) {growth : ℝ≥0} (hgrowth : growth ≤ ((2 * nativeGridFeedbackDepth n r + 3 : ℕ) : ℝ≥0)) :
    let depthₛ := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let countₛ := nativeGridCountRate «ι» n
    let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      m₀ depthₛ ratesₛ pricesₛ countₛ
    let offerₛ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)
    let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
    let cellCount := enlargedHistoryCellRate «ι» n R_harm pricesₛ.primaryCount
    let manyₛ := mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed countₛ)
      (sourceₛ.times offerₛ.2)
    cellCount.loss + (sourceₛ.loss + growth) ≤ max (cost.mean t).loss manyₛ.loss := by
  intro depthₛ grade₀ ratesₛ pricesₛ countₛ bookₛ offerₛ sourceₛ cellCount manyₛ
  have hword : offerₛ.2.loss = ((grade₀ + 2 : ℕ) : ℝ≥0) :=
    (prepaidGridReturn_spec (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)).2
  apply le_trans _ (le_max_right _ _)
  change ((n : ℝ≥0) + cost.primaryCount.loss) + (sourceₛ.loss + growth) ≤
    (0 + ((t.val + 2 : ℕ) : ℝ≥0) * cost.primaryCount.loss) + (sourceₛ.loss + offerₛ.2.loss)
  rw [zero_add, hword]
  have hCntR : (n : ℝ) + (depthₛ : ℝ) ≤ (cost.primaryCount.loss : ℝ) := by exact_mod_cast hCnt
  have hGrR : (growth : ℝ) ≤ 2 * (depthₛ : ℝ) + 3 := by
    have := NNReal.coe_le_coe.mpr hgrowth
    push_cast at this
    exact this
  fin_cases t
  · have hg0 : grade₀ = m₀ + 2 * (depthₛ + 1) := (quarticFeedbackBase_values m₀ depthₛ).1
    apply NNReal.coe_le_coe.mp
    dsimp only [Fin.val_zero, zero_add]
    rw [hg0]
    push_cast
    linarith only [hCntR, hGrR, Nat.cast_nonneg (α := ℝ) m₀, Nat.cast_nonneg (α := ℝ) depthₛ]
  · have hg1 : grade₀ = m₀ + (depthₛ + 1) := (quarticFeedbackBase_values m₀ depthₛ).2.1
    apply NNReal.coe_le_coe.mp
    dsimp only [Fin.val_one]
    rw [hg1]
    push_cast
    linarith only [hCntR, hGrR, Nat.cast_nonneg (α := ℝ) m₀, Nat.cast_nonneg (α := ℝ) depthₛ,
      Nat.cast_nonneg (α := ℝ) n]

/-- Exact loss bound for `enlargedBand0HighOrderModeRate`: **100% independent of `J₂`** and
bounded by `(bookₛ.2 (t.val + 1)).loss`! -/
theorem enlargedBand0HighOrderModeRate_loss_le
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (hCnt : (n : ℝ≥0) + (nativeGridFeedbackDepth n r : ℝ≥0) ≤ cost.primaryCount.loss)
    (R_harm : ℝ≥0) (J₂ : ℕ) (fixed growth : ℝ≥0) (mixedRate : ForcingSeedRate)
    (hgrowth : growth ≤ ((2 * nativeGridFeedbackDepth n r + 3 : ℕ) : ℝ≥0)) :
    let depthₛ := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let countₛ := nativeGridCountRate «ι» n
    let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      m₀ depthₛ ratesₛ pricesₛ countₛ
    let offerₛ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)
    let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
    mixedRate.loss ≤ (sourceₛ.times offerₛ.2).loss →
    (enlargedBand0HighOrderModeRate (q := q) (t := t) j β basis site r m₀ rawRates cost
      R_harm J₂ fixed growth mixedRate).loss ≤
      (bookₛ.2 t.succ).loss := by
  intro depthₛ grade₀ ratesₛ pricesₛ countₛ bookₛ offerₛ sourceₛ hmixed
  have hSingle := enlarged_history_fine_return_loss (q := q) (t := t) j β basis site r m₀ rawRates cost
    hCnt R_harm hgrowth
  have hMixedLoss :
      (mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed countₛ) mixedRate).loss ≤
      (mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed countₛ)
        (sourceₛ.times offerₛ.2)).loss := by
    change (0 + ((t.val + 2 : ℕ) : ℝ≥0) * pricesₛ.primaryCount.loss) + mixedRate.loss ≤
      (0 + ((t.val + 2 : ℕ) : ℝ≥0) * pricesₛ.primaryCount.loss) + (sourceₛ.times offerₛ.2).loss
    exact add_le_add le_rfl hmixed
  have hBookSlot : (bookₛ.2 t.succ).loss =
      max (cost.mean t).loss
        (mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed countₛ)
          (sourceₛ.times offerₛ.2)).loss := by
    fin_cases t <;>
      (change max (cost.mean _).loss (0 + _ * _ + (0 + _)) =
        max (cost.mean _).loss (0 + _ * _ + _); simp only [zero_add]; rfl)
  rw [hBookSlot]
  change 0 + max ((enlargedHistoryCellRate «ι» n R_harm pricesₛ.primaryCount).loss + (sourceₛ.loss + growth))
    (mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed countₛ) mixedRate).loss ≤ _
  rw [zero_add]
  exact max_le hSingle (hMixedLoss.trans (le_max_right _ _))

end Band0ReturnWindow

/-! ## Section 3: Pure Pre-State Mode Rate & Zero-`J₂`-Growth Gram Loss Bound -/

section TwoTierIdentification

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => CriticalEmbedding.E n

/-- Pure pre-state version of `enlargedBand0HighOrderModeRate` depending ONLY on `(atlas, win)`
(ZERO dependence on `p : PhysicalIterationState` or `site`!), definitionally equal to
`enlargedBand0HighOrderModeRate` whenever `atlas = site.atlas` and
`win = ⟨site.window, site.closed, site.inside⟩`. -/
def enlargedBand0HighOrderModeRatePre
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts) (t : Fin 2)
    (R_harm : ℝ≥0) (J₂ : ℕ) (fixed growth : ℝ≥0) (mixedRate : ForcingSeedRate) : ForcingSeedRate :=
  let depthₛ := nativeGridFeedbackDepth n r
  let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
  let cutsₛ := nativeGridCountRate «ι» n
  let pricesₛ := cost.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
  let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    m₀ depthₛ ratesₛ pricesₛ cutsₛ
  let chartJ₂ : ℝ≥0 := returnedVelocityChartPrice
    (atlas.returnedVelocityTransition win.window win.closed win.inside J₂) J₂
  let cellCount := enlargedHistoryCellRate «ι» n R_harm pricesₛ.primaryCount
  let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
  let single := band0HighOrderSingleRate sourceₛ J₂ fixed growth
  let combined := (cellCount.times single).plus
    (mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed cutsₛ) mixedRate)
  (ForcingSeedRate.fixed chartJ₂).times combined

/-- Exact definitional identification between `enlargedBand0HighOrderModeRate` and its pure
pre-state form `enlargedBand0HighOrderModeRatePre`. -/
theorem enlargedBand0HighOrderModeRate_eq_pre
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts) (t : Fin 2)
    (R_harm : ℝ≥0) (J₂ : ℕ) (fixed growth : ℝ≥0) (mixedRate : ForcingSeedRate) :
    enlargedBand0HighOrderModeRate (q := q) (t := t) j β basis site r m₀ rawRates cost
      R_harm J₂ fixed growth mixedRate =
    enlargedBand0HighOrderModeRatePre (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost t
      R_harm J₂ fixed growth mixedRate := rfl

/-- **Zero-`J₂`-Growth Fourth-Order Gram Loss Bound**:
For ANY `J₂ : ℕ`, if Band-0 high-order rates `P₁, P₂, P₃` have losses bounded by
`(bookₛ.2 0).loss`, `(bookₛ.2 1).loss`, and `(bookₛ.2 2).loss`, then
`(quarticGramSeedRate J₂ P₁ P₂ P₃ 2).loss ≤ (bookₛ.1 2).loss`! -/
theorem twoTier_highOrder_gram_loss_le
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (cost₁ : NativeGridSeedCosts) (J₂ : ℕ)
    {P₁ P₂ P₃ : ForcingSeedRate} :
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let pricesₛ := cost₁.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      m₀ depthₛ ratesₛ pricesₛ cutsₛ
    P₁.loss ≤ (bookₛ.2 0).loss →
    P₂.loss ≤ (bookₛ.2 1).loss →
    P₃.loss ≤ (bookₛ.2 2).loss →
    (quarticGramSeedRate J₂ P₁ P₂ P₃ 2).loss ≤ (bookₛ.1 2).loss := by
  intro depthₛ ratesₛ cutsₛ pricesₛ bookₛ h1 h2 h3
  have hgram :
      (quarticGramSeedRate J₂ P₁ P₂ P₃ 2).loss =
        max (max (P₁.loss + P₃.loss) (P₃.loss + P₁.loss)) (P₂.loss + P₂.loss) := by
    change max (max ((0 + P₁.loss) + P₃.loss) ((0 + P₃.loss) + P₁.loss)) ((0 + P₂.loss) + P₂.loss) = _
    simp only [zero_add]
  rw [hgram]
  have hS2 : (bookₛ.1 2).loss =
      max ((bookₛ.2 0).loss + (bookₛ.2 2).loss)
          ((bookₛ.2 1).loss + (bookₛ.2 1).loss) := by
    change (0 + 0) + max
      (max (max (0 + (bookₛ.2 0).loss + (bookₛ.2 2).loss)
                (0 + (bookₛ.2 2).loss + (bookₛ.2 0).loss))
           (0 + (bookₛ.2 1).loss + (bookₛ.2 1).loss))
      (max (max (0 + (bookₛ.2 0).loss + (bookₛ.2 2).loss)
                (0 + (bookₛ.2 2).loss + (bookₛ.2 0).loss))
           (0 + (bookₛ.2 1).loss + (bookₛ.2 1).loss)) = _
    simp [add_comm (bookₛ.2 2).loss (bookₛ.2 0).loss]
  rw [hS2]
  have h13 : P₁.loss + P₃.loss ≤ (bookₛ.2 0).loss + (bookₛ.2 2).loss :=
    add_le_add h1 h3
  have h31 : P₃.loss + P₁.loss ≤ (bookₛ.2 0).loss + (bookₛ.2 2).loss := by
    rw [add_comm]; exact h13
  have h22 : P₂.loss + P₂.loss ≤ (bookₛ.2 1).loss + (bookₛ.2 1).loss :=
    add_le_add h2 h2
  exact max_le (max_le (h13.trans (le_max_left _ _)) (h31.trans (le_max_left _ _)))
    (h22.trans (le_max_right _ _))

end TwoTierIdentification

#print axioms ModeVelocityWindow
#print axioms band0_highOrder_home
#print axioms band0_highOrder_return_modeVelocityWindow
#print axioms band0HighOrderModeRate_loss_le
#print axioms enlarged_history_fine_return_cells
#print axioms twoBand_return_slots
#print axioms enlarged_twoBand_return_read
#print axioms enlarged_band0_highOrder_return_modeVelocityWindow
#print axioms enlarged_history_fine_return_loss
#print axioms enlargedBand0HighOrderModeRate_loss_le
#print axioms twoTier_highOrder_gram_loss_le

end CriticalEmbedding.Feedback.Neon2Band0HighOrderReturn
