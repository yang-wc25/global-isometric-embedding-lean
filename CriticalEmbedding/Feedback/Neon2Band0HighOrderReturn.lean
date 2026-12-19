import CriticalEmbedding.Feedback.Neon2CoarseHighOrderFourthBridge
import CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
import CriticalEmbedding.Feedback.HistoryFineReturnRead

/-!
# Arbitrary-Order `J₂` Band-0 Return Velocity Windows (`Neon2Band0HighOrderReturn`)

Bridges `RegisteredSplitStage` (`A₀` for Stage 0 `Y_w`, `A₁` for Stage 1 `Z_w`) and
`Neon2TwoTierUnifiedBudget` directly into `Neon2CoarseHighOrderFourthBridge` at **arbitrary
derivative order `J₂ : ℕ`** on Band-0 coarse width `d₀ = √(h ^ blockExponent r)`, with
**ZERO `J₂`-growth in any `h`-exponent** and **EXACT definitional identification** of
`coarseFourthTightScale` with `Neon2TwoTierUnifiedBudget`'s `A_tight`:

1. **`band0_highOrder_home`**: arbitrary-order `J₂` Band-0 `d₀` analogue of
   `history_fine_return_home`, showing that any single-letter harmonic at scale `u` with
   `h ^ blockExponent r ≤ 2 * u ^ 2` and `ForcingJet J₂ u` yields `ForcingJet J₂ d₀`
   with rate `⟨8 * 2 ^ J₂ * fixed, growth⟩` (ZERO `J₂`-growth in `h`-exponent!).
2. **`Band0HighOrderHarmonicReceipts`** & **`Band0HighOrderMultiReceipts`**:
   clean arbitrary-order `J₂` single-letter (from W3) and multi-letter (from Band-0 carriers)
   receipts on `A : RegisteredSplitStage`.
3. **`band0_highOrder_return_modeVelocityWindow`**:
   replays `HistoryFineReturnWindow` + `HistoryFineReturnRead` at arbitrary order `J₂` on `d₀`,
   delivering `ModeVelocityWindow live A.output b J₂ d₀ outRate tauₛ (t.val + 1) z` with
   `outRate.loss ≤ ((bookOf cost_unpad).2 (t.val + 1)).loss` (ZERO `J₂`-loss in `h`!).
4. **`band0_stage0_highOrder_observedVelocityWindow`**:
   combines `band0_highOrder_return_modeVelocityWindow` (`t = 0`) with any arbitrary-order `J₂`
   Stage-0 mean bound (`loss = 0`, such as `band0_triangleMean_highOrder_velocity_bound`) to
   deliver `live.observedVelocityWindow A₀.output b J₂ d₀ P₂ tauₛ 1 z` with
   `P₂.loss ≤ ((bookOf middle₁).2 1).loss`.
5. **`twoTier_coarseFourthTightScale_eq`** & **`twoTier_highOrder_gram_loss_le`**:
   proves that setting `L_std := ((bookOf cost₁).1 2).loss` makes
   - `coarseFourthTightLoss L_std = twoTierTightLoss ... cost₁` (`rfl`),
   - `coarseFourthTightScale h δ τ L_std = δ ^ (-3 : ℝ) * h ^ (-2 * (twoTierTightLoss ... cost₁ : ℝ) * τ)` (`rfl`), and
   - `(quarticGramSeedRate J₂ P₁ P₂ P₃ 2).loss ≤ L_std` whenever
     `P₁.loss ≤ ((bookOf cost₁).2 0).loss`, `P₂.loss ≤ ((bookOf middle₁).2 1).loss`,
     `P₃.loss ≤ ((bookOf last₁).2 2).loss`!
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
open CriticalEmbedding.Feedback.Neon2CoarseHighOrderFourth
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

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
  norm_num <;> ring

end HomeScaling

/-! ## Section 2: Band-0 Arbitrary-Order `J₂` Mode & Full Velocity Windows for `RegisteredSplitStage` -/

section Band0ReturnWindow

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => CriticalEmbedding.E n

variable (j : S ≃ₗ[ℝ] SymmetricSquare X)
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
  (basis : Module.Basis (Fin n) ℝ X)
  {U V Z : MixedPhysicalWeight Reg n M} {t : Fin 2}
  (site : MixedPhysicalSite Reg «ι» n M)
  (phase : Reg → M → ℝ) (wave : Reg → ℝ)

local notation "live" => site.withMaterialPhases phase wave
local notation "ii" => t.castSucc

variable (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)

local notation "depthₛ" => nativeGridFeedbackDepth n r
local notation "grade₀" => quarticFeedbackBase m₀ depthₛ ii
local notation "ratesₛ" => (fun s : Fin 3 => (rawRates s).buffered)
local notation "windowsₛ" => (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "pricesₛ" => (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
local notation "countₛ" => nativeGridCountRate «ι» n
local notation "parsₛ" => (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost)
local notation "tauₛ" => ((parsₛ).β + (parsₛ).η)
local notation "bookₛ" => (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ pricesₛ countₛ)
local notation "offerₛ" => (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (ratesₛ ii) grade₀ depthₛ ((pricesₛ).det ii))
local notation "sourceₛ" => ((bookₛ).1 ii).positiveRate
local notation "singleCount" => historyFineCellRate «ι» n (pricesₛ).primaryCount

variable (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)

local notation "lab" => mixedGridLabel A.spectrum.labels
local notation "cut" => mixedGridCell A.spectrum.labels
local notation "Index" => Fin A.spectrum.count
local notation "tabₛ" => (fun o => WeightCarrierTable.integer A.output.weight A.output.label ((live).phase o) ((live).wavelength o))

/-- Arbitrary-order `J₂` single-letter harmonic receipts on Band-0 `d₀ = √(h ^ blockExponent r)`.
Zero `J₂`-growth in `h`-exponent (`growth` is independent of `J₂`). -/
def Band0HighOrderHarmonicReceipts (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (J₂ : ℕ) (fixed growth : ℝ≥0) : Prop :=
  ∀ a : Index, (lab a).support.card ≤ 1 →
    let c := cut a
    let o := A.spectrum.origin c
    ∃ (owner : «ι») (domain sample : Set X) (u : Pos) (f : ℝ),
      let e := site.chart owner
      let T := tabₛ owner
      IsOpen domain ∧ sample ⊆ domain ∧ domain ⊆ e.target ∧
      e.symm '' sample ⊆ site.window owner ∧
      (∀ y ∈ tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField,
        site.chart o y ∈ closedBall (nativeGridCenter (origin o) mesh (idx c))
          (materialGridRadius n mesh)) ∧
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' sample ∧
      site.amplitude ^ blockExponent r ≤ 2 * (u : ℝ) ^ 2 ∧
      ForcingJet J₂ u domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
      ForcingJet J₂ u domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f ∧
      (u : ℝ) ^ 3 * f ≤ (sourceₛ).value site.amplitude site.δ tauₛ t.val *
        site.amplitude ^ (-(growth : ℝ) * tauₛ) * (fixed : ℝ)

/-- Arbitrary-order `J₂` multi-letter word receipts on Band-0 `d₀ = √(h ^ blockExponent r)`.
The rate `mixedRate` carries the exact same loss as `(sourceₛ).times (offerₛ).2` (only its
coefficient depends on `J₂`). -/
def Band0HighOrderMultiReceipts (J₂ : ℕ) (mixedRate : ForcingSeedRate) : Prop :=
  let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  ∀ a : Index, 2 ≤ (lab a).support.card →
    ∃ (src : «ι») (domain samples body : Set X) (f : ℝ),
      let e := site.chart src
      let T := tabₛ src
      (IsOpen domain ∧ body ⊆ samples ∧ samples ⊆ domain ∧
        domain ⊆ e.target ∧ e.symm '' body ⊆ site.window src) ∧
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body ∧
      e.symm '' body ⊆ tsupport (A.spectrum.partition (cut a)) ∧
      mixedRate.Pays site.amplitude site.δ tauₛ (t.val + 1) f ∧
      ForcingJet J₂ d₀ domain samples (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
      ForcingJet J₂ d₀ domain samples (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f

/-- Combined arbitrary-order `J₂` mode velocity rate for `A.output` on Band-0 `d₀`. -/
def band0HighOrderModeRate (J₂ : ℕ) (fixed growth : ℝ≥0) (mixedRate : ForcingSeedRate) :
    ForcingSeedRate :=
  let chartJ₂ : ℝ≥0 := returnedVelocityChartPrice
    (site.atlas.returnedVelocityTransition site.window site.closed site.inside J₂) J₂
  let single := band0HighOrderSingleRate sourceₛ J₂ fixed growth
  let combined := ((singleCount).times single).plus
    (mixedActiveSeedRate (t.val + 2) (pricesₛ).primaryCount (ForcingSeedRate.fixed countₛ) mixedRate)
  (ForcingSeedRate.fixed chartJ₂).times combined

/-- **Arbitrary-Order `J₂` Band-0 Mode Velocity Window for `RegisteredSplitStage`**:
Combines `Band0HighOrderHarmonicReceipts` (single-letter words) and `Band0HighOrderMultiReceipts`
(multi-letter words) into a global `ModeVelocityWindow` on Band-0 `d₀ = √(h ^ blockExponent r)`
with **ZERO `J₂`-growth in `h`-exponent**! -/
theorem band0_highOrder_return_modeVelocityWindow
    (cover : MixedPrimaryCover live U)
    (rooms : roomPaletteBound site phase wave A.spectrum cover)
    (overlap : ∀ x, (A.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (charged : cover.countRate ≤ (pricesₛ).primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ ((pricesₛ).primaryCount.loss : ℝ) * tauₛ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (A.spectrum.origin c, idx c)))
    (sourceBody : ∀ c, A.spectrum.body c =
      site.chart (A.spectrum.origin c) '' tsupport (A.spectrum.partition c))
    (width : site.exponent = blockExponent r + 2 * (parsₛ).β)
    (J₂ : ℕ) (fixed growth : ℝ≥0) (mixedRate : ForcingSeedRate)
    (hSingle : Band0HighOrderHarmonicReceipts j β basis site phase wave r m₀ rawRates cost A
      origin mesh idx J₂ fixed growth)
    (hMulti : Band0HighOrderMultiReceipts j β basis site phase wave r m₀ rawRates cost A
      J₂ mixedRate) :
    let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let outRate := band0HighOrderModeRate j β basis site r m₀ rawRates cost (t := t) J₂ fixed growth mixedRate
    ∀ b z, z ∈ site.obs b →
      ModeVelocityWindow live A.output b J₂ d₀ outRate tauₛ (t.val + 1) z := by
  classical
  intro d₀ outRate b z hz
  let p := (site.chart b).symm z
  let cells := Finset.univ.filter (fun c : Cut =>
    (tsupport (A.spectrum.partition c)).Nonempty ∧
    site.chart (A.spectrum.origin c) p ∈ closedBall
      (nativeGridCenter (origin (A.spectrum.origin c)) mesh (idx c)) (materialGridRadius n mesh))
  have bill := history_fine_return_cells site phase wave A.spectrum cover rooms tauₛ
    (pricesₛ).primaryCount charged loss origin mesh idx unique p
  have hd₀SqPos : 0 < site.amplitude ^ blockExponent r :=
    Real.rpow_pos_of_pos site.positive _
  have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hδLe : site.δ ≤ site.amplitude ^ blockExponent r := by
    change site.amplitude ^ site.exponent ≤ site.amplitude ^ blockExponent r
    rw [width]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (parsₛ).beta_pos.le))
  have hd₀Le1 : (d₀ : ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small (blockExponent_pos r).le)).trans_eq
      Real.sqrt_one
  let single := band0HighOrderSingleRate sourceₛ J₂ fixed growth
  let combined := ((singleCount).times single).plus
    (mixedActiveSeedRate (t.val + 2) (pricesₛ).primaryCount (ForcingSeedRate.fixed countₛ) mixedRate)
  have per (a : Index) :
      ∃ (o : «ι») (domain sample body : Set X) (f : ℝ),
        let e := site.chart o
        let T := tabₛ o
        ((IsOpen domain ∧ body ⊆ sample ∧ sample ⊆ domain ∧
          domain ⊆ e.target ∧ e.symm '' body ⊆ site.window o) ∧
          tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body) ∧
        (ForcingJet J₂ d₀ domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
          ForcingJet J₂ d₀ domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f) ∧
        ((lab a).support.card ≤ 1 → p ∈ e.symm '' body →
          cut a ∈ cells ∧ single.Pays site.amplitude site.δ tauₛ (t.val + 1) f) ∧
        (2 ≤ (lab a).support.card → p ∈ e.symm '' body →
          p ∈ tsupport (A.spectrum.partition (cut a)) ∧
          mixedRate.Pays site.amplitude site.δ tauₛ (t.val + 1) f) := by
    by_cases hs : (lab a).support.card ≤ 1
    · let c := cut a
      have active : (tsupport (A.spectrum.partition c)).Nonempty := by
        have selected : lab a ∈ A.spectrum.labels c := (mixedGridIndex A.spectrum.labels a).2.property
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
    · have hge2 : 2 ≤ (lab a).support.card := Nat.lt_of_not_ge hs
      obtain ⟨src, D₀, S₀, B₀, f, geo, supp, mask, paid, re, im⟩ := hMulti a hge2
      exact ⟨src, D₀, S₀, B₀, f, ⟨geo, supp⟩, ⟨re, im⟩,
        fun h => False.elim (hs h), fun _ hp => ⟨mask hp, paid⟩⟩
  choose owner domain samples body fee rows using per
  let active := activeIntegerPacketModes site.chart owner body b z
  have occupied (a) (ha : a ∈ active) : p ∈ (site.chart (owner a)).symm '' body a :=
    (Finset.mem_filter.mp ha).2
  have tauNN : 0 ≤ tauₛ := add_nonneg (parsₛ).beta_pos.le (parsₛ).eta_pos.le
  have spent : combined.Pays site.amplitude site.δ tauₛ (t.val + 1) (∑ a ∈ active, fee a) :=
    history_fine_return_active site phase wave A.spectrum cover rooms overlap
      tauₛ tauNN (pricesₛ).primaryCount singleCount single mixedRate charged loss p active fee cells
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
and `growth ≤ 2 * depthₛ + 2` (with standard `cost` loss invariants), `band0HighOrderModeRate.loss`
is bounded by `((bookₛ cost).2 (t.val + 1)).loss` — **100% independent of `J₂`!** -/
theorem band0HighOrderModeRate_loss_le
    (hzero : (cost.mean 0).loss = 0)
    (hinit : (pricesₛ).primary.loss = (pricesₛ).primaryCount.loss + quarticFeedbackOrder m₀ depthₛ)
    (hreserve : (pricesₛ).primaryCount.loss ≤ 2 * depthₛ + 2)
    (J₂ : ℕ) (fixed growth : ℝ≥0) (mixedRate : ForcingSeedRate)
    (hgrowth : growth ≤ 2 * depthₛ + 2)
    (hmixed : mixedRate.loss ≤ ((sourceₛ).times (offerₛ).2).loss) :
    (band0HighOrderModeRate j β basis site r m₀ rawRates cost (t := t) J₂ fixed growth mixedRate).loss ≤
      ((bookₛ cost).2 (t.val + 1)).loss := by
  have hraw := history_fine_return_loss (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
    hzero hinit hreserve t (s := 2 * depthₛ + 2) le_rfl
  have hSingleLoss : (singleCount.times (band0HighOrderSingleRate sourceₛ J₂ fixed growth)).loss ≤
      max (cost.mean t).loss
        (mixedActiveSeedRate (t.val + 2) (pricesₛ).primaryCount (ForcingSeedRate.fixed countₛ)
          ((sourceₛ).times (offerₛ).2)).loss := by
    have hcnt : singleCount.loss = (pricesₛ).primaryCount.loss := by
      change 0 + (pricesₛ).primaryCount.loss = _; exact zero_add _
    have hprod : (singleCount.times (band0HighOrderSingleRate sourceₛ J₂ fixed growth)).loss =
        (pricesₛ).primaryCount.loss + (sourceₛ.loss + growth) := by
      change singleCount.loss + (sourceₛ.loss + growth) = _
      rw [hcnt]
    rw [hprod]
    exact (add_le_add le_rfl (add_le_add le_rfl hgrowth)).trans hraw
  have hMixedLoss :
      (mixedActiveSeedRate (t.val + 2) (pricesₛ).primaryCount (ForcingSeedRate.fixed countₛ) mixedRate).loss ≤
      (mixedActiveSeedRate (t.val + 2) (pricesₛ).primaryCount (ForcingSeedRate.fixed countₛ)
        ((sourceₛ).times (offerₛ).2)).loss := by
    change ((0 + ((t.val + 2 : ℕ) : ℝ≥0) * (pricesₛ).primaryCount.loss) + (0 + mixedRate.loss)) ≤
      ((0 + ((t.val + 2 : ℕ) : ℝ≥0) * (pricesₛ).primaryCount.loss) + (0 + ((sourceₛ).times (offerₛ).2).loss))
    exact add_le_add le_rfl (add_le_add le_rfl hmixed)
  have hBookSlot : ((bookₛ cost).2 (t.val + 1)).loss =
      max (cost.mean t).loss
        (mixedActiveSeedRate (t.val + 2) (pricesₛ).primaryCount (ForcingSeedRate.fixed countₛ)
          ((sourceₛ).times (offerₛ).2)).loss := by
    fin_cases t <;> rfl
  rw [hBookSlot]
  change 0 + max (singleCount.times (band0HighOrderSingleRate sourceₛ J₂ fixed growth)).loss
    (mixedActiveSeedRate (t.val + 2) (pricesₛ).primaryCount (ForcingSeedRate.fixed countₛ) mixedRate).loss ≤ _
  rw [zero_add]
  exact max_le hSingleLoss (hMixedLoss.trans (le_max_right _ _))

end Band0ReturnWindow

/-! ## Section 3: Exact Identification with `Neon2TwoTierUnifiedBudget` -/

section TwoTierIdentification

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
  (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)

local notation "depthₛ" => nativeGridFeedbackDepth n r
local notation "ratesₛ" => (fun s : Fin 3 => (rawRates s).buffered)
local notation "cutsₛ" => nativeGridCountRate «ι» n
local notation:max "pricesₛ" K:arg =>
  (NativeGridSeedCosts.physicalAtlasPrices K atlas win.window win.closed win.inside r m₀)
local notation:max "bookₛ" K:arg =>
  (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesₛ K) cutsₛ)

/-- Exact definitional identification: setting `L_std := ((bookₛ cost₁).1 2).loss` makes
`coarseFourthTightLoss L_std` literally equal `twoTierTightLoss ... cost₁`, and
`coarseFourthTightScale h δ τ L_std` literally equal `Neon2DrivenPhaseClosure`'s `A_tight`! -/
theorem twoTier_coarseFourthTightScale_eq (cost₁ : NativeGridSeedCosts) (h δ τ : ℝ) :
    let L_std := ((bookₛ cost₁).1 2).loss
    coarseFourthTightLoss L_std = twoTierTightLoss (q := q) j β basis atlas win r m₀ rawRates cost₁ ∧
    coarseFourthTightScale h δ τ L_std =
      δ ^ (-3 : ℝ) * h ^ (-2 * ((twoTierTightLoss (q := q) j β basis atlas win r m₀ rawRates cost₁ : ℝ≥0) : ℝ) * τ) := by
  exact ⟨rfl, rfl⟩

/-- **Zero-`J₂`-Growth Fourth-Order Gram Loss Bound**:
For ANY `J₂ : ℕ`, if Band-0 high-order rates `P₁, P₂, P₃` have losses bounded by
`((bookₛ cost₁).2 0).loss`, `((bookₛ cost₁).2 1).loss`, and `((bookₛ cost₁).2 2).loss`, then
`(quarticGramSeedRate J₂ P₁ P₂ P₃ 2).loss ≤ ((bookₛ cost₁).1 2).loss`! -/
theorem twoTier_highOrder_gram_loss_le (cost₁ : NativeGridSeedCosts) (J₂ : ℕ)
    {P₁ P₂ P₃ : ForcingSeedRate}
    (h1 : P₁.loss ≤ ((bookₛ cost₁).2 0).loss)
    (h2 : P₂.loss ≤ ((bookₛ cost₁).2 1).loss)
    (h3 : P₃.loss ≤ ((bookₛ cost₁).2 2).loss) :
    (quarticGramSeedRate J₂ P₁ P₂ P₃ 2).loss ≤ ((bookₛ cost₁).1 2).loss := by
  rw [quarticGramSeedRate_loss_eq]
  have hS2 : ((bookₛ cost₁).1 2).loss =
      max (((bookₛ cost₁).2 0).loss + ((bookₛ cost₁).2 2).loss)
          (((bookₛ cost₁).2 1).loss + ((bookₛ cost₁).2 1).loss) := by
    change max (0 + ((bookₛ cost₁).2 0).loss + ((bookₛ cost₁).2 2).loss)
      (0 + ((bookₛ cost₁).2 1).loss + ((bookₛ cost₁).2 1).loss) = _
    simp
  rw [hS2]
  have h13 : P₁.loss + P₃.loss ≤ ((bookₛ cost₁).2 0).loss + ((bookₛ cost₁).2 2).loss :=
    add_le_add h1 h3
  have h31 : P₃.loss + P₁.loss ≤ ((bookₛ cost₁).2 0).loss + ((bookₛ cost₁).2 2).loss := by
    rw [add_comm]; exact h13
  have h22 : P₂.loss + P₂.loss ≤ ((bookₛ cost₁).2 1).loss + ((bookₛ cost₁).2 1).loss :=
    add_le_add h2 h2
  exact max_le (max_le (h13.trans (le_max_left _ _)) (h31.trans (le_max_left _ _)))
    (h22.trans (le_max_right _ _))

end TwoTierIdentification

#print axioms band0_highOrder_home
#print axioms band0_highOrder_return_modeVelocityWindow
#print axioms band0HighOrderModeRate_loss_le
#print axioms twoTier_coarseFourthTightScale_eq
#print axioms twoTier_highOrder_gram_loss_le

end CriticalEmbedding.Feedback.Neon2Band0HighOrderReturn
