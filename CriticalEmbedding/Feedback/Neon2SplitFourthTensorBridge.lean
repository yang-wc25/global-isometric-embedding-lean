import CriticalEmbedding.Feedback.HistoryFineReturnRead
import CriticalEmbedding.Feedback.HistoryFineReturnTables
import CriticalEmbedding.Feedback.HistoryFineReturnGrowth
import CriticalEmbedding.Feedback.HistoryParameterReserve
import CriticalEmbedding.Feedback.BandResidual
import CriticalEmbedding.Feedback.SpatialSamplingTariff

/-!
# Split-stage fourth-order zero-frequency tensor bridge & unified pre-state budget seam

Connects the real split-stage pipeline (`RegisteredSplitStage`, `history_fine_return_read`,
`history_fine_return_book`, `history_fine_return_tables`, `history_fine_return_loss`)
directly to the same-state normalized fourth-order zero-frequency tensor
`A₀⁻¹ • mixedFourthZeroTensor live U A₀.output A₁.output` (where
`A₀ = (h ^ coarse)^(-3) * h ^ (-(coarse / 32))`, `coarse = blockExponent r`),
WITHOUT passing through legacy `MixedStageInput`:

1. **Sharp coarse-width reserve (`pricedGridParameters_fourth_coarse_reserve`)**:
   Combines `physicalSamplingParameters_stage_total_fee`, `history_priced_reserve`
   (`((base 0 + 3 : ℕ) : ℝ) * P.β ≤ P.η < e / 400000`), `nativeGridFeedbackParameters_separated`
   (`P.β < P.η`), and `quarticFeedbackSourceOrder m d 2 ≤ quarticFeedbackBase m d 0 + 3`
   to prove
     `(rate.loss : ℝ) * (P.β + P.η) + 6 * P.β + (order 2 : ℝ) * P.β < blockExponent r / 64`
   for EVERY `NativeGridSeedCosts` book (in particular for the harmonic-upgraded `last` book).
   Consequently, upgrading `ForcingJet (order 2)` from `meshFine = √(h ^ (e + 2 * P.β))`
   to `coarse = √(h ^ e)` via `ForcingJet.change_width` pays `(h ^ (-P.β)) ^ (order 2)`
   with **zero loss in the `e / 64` exponent**.
2. **Pre-state upgraded book cap (`splitFourthGramRate`, `splitFourthTensorCap`,
   `splitHarmonicFourthCap`)**:
   Although `history_fine_return_tables` preserves `pricedGridParameters` and ALL losses
   (`((bookₛ last).2 i).loss = ((bookₛ cost).2 i).loss`), upgrading `cost → middle → last`
   increases the `.coefficient` of `(bookₛ last).2 1` and `(bookₛ last).2 2` strictly above
   the un-upgraded `fourthAt` rate of `cost`. Because `splitHarmonicExtra` depends ONLY on
   pre-state data `(atlas, win, r, m, rawRates, cost, fixed₀, growth₀, fixed₁, growth₁)`,
   `splitFourthTensorCap` / `splitHarmonicFourthCap` is strictly pre-state and enforces
   `(rate_last.coefficient : ℝ) * h ^ (e / 64) ≤ 1` at the same failed state `(r, p)`.
3. **Same-state fourth-order tensor theorems (from velocity windows & directly from
   `RegisteredSplitStage` outputs `A₀, A₁`)**:
   - `split_fourth_zero_tensor_forcingJet_at_fine` (unit `ForcingJet (order 2) meshFine`),
   - `split_fourth_zero_tensor_forcingJet_at_coarse` (unit `ForcingJet (order 2) coarse`),
   - `split_fourth_zero_tensor_regular` (`ContDiffOn ℝ ∞` on every maximal chart),
   - `split_fourth_zero_tensor_priced` (global `PhysicalBand.Priced` at BOTH `coarse` and
     `meshFine` for both `+A₀⁻¹ • T` and `-A₀⁻¹ • T`, ready for `PhysicalBand` / `NormalPlan` /
     two-scale fourth-order mean solvers).
4. **Unified `SpatialGridPriceBook` (`SamplingEntry`) seam (`SplitSamplingEntry`,
   `splitSamplingEntry_local`, `exists_prepaid_split_sampling_prefix`)**:
   Uses `SpatialGridPriceBook.exists_funded_kernel` to fold `splitHarmonicFourthCap` into
   `fundedCap` by increasing only `kernel.hessian` (leaving `seed`, `inverse`, `samplingAt`,
   `fourthAt`, and all losses unchanged), yielding a `LocalTariff` and `FirstBlockedPrefix`
   whose `fundedCap` simultaneously pays BOTH `SamplingEntry` and the harmonic-upgraded
   fourth-order Gram rate.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2SplitFourthTensor

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Parameter-stripped scalar, order, and symmetric-tensor helpers -/

section PureHelpers

private theorem coarse_div_fine_eq_rpow_neg_beta {h e β : ℝ} (hp : 0 < h) :
    Real.sqrt (h ^ e) / Real.sqrt (h ^ (e + 2 * β)) = h ^ (-β) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, ← Real.rpow_sub hp]
  congr 1
  ring

private theorem max_one_coarse_div_fine {h e β : ℝ} (hp : 0 < h) (h1 : h ≤ 1) (hβ : 0 ≤ β) :
    max (1 : ℝ) (Real.sqrt (h ^ e) / Real.sqrt (h ^ (e + 2 * β))) = h ^ (-β) := by
  rw [coarse_div_fine_eq_rpow_neg_beta hp]
  have hge : (1 : ℝ) ≤ h ^ (-β) := by
    rw [← Real.rpow_zero h]
    exact Real.rpow_le_rpow_of_exponent_ge hp h1 (neg_nonpos.mpr hβ)
  exact max_eq_right hge

private theorem fourth_width_change_exponent_bound
    {h e β η loss coeff : ℝ} {N : ℕ}
    (hp : 0 < h) (h1 : h ≤ 1) (hcoeff : 0 ≤ coeff)
    (hres : loss * (β + η) + 6 * β + (N : ℝ) * β < e / 64) :
    (h ^ (-β)) ^ N * (coeff * h ^ (e / 32 - loss * (β + η) - 3 * (e + 2 * β - e))) ≤
      coeff * h ^ (e / 64) := by
  have hpow : (h ^ (-β)) ^ N = h ^ (-(N : ℝ) * β) := by
    rw [← Real.rpow_natCast (h ^ (-β)) N, ← Real.rpow_mul hp.le]
    congr 1
    ring
  rw [hpow, mul_left_comm, ← Real.rpow_add hp]
  apply mul_le_mul_of_nonneg_left _ hcoeff
  exact Real.rpow_le_rpow_of_exponent_ge hp h1 (by linarith only [hres])

private theorem split_fourth_order_le_base0_add_three (m d : ℕ) :
    quarticFeedbackSourceOrder m d 2 ≤ quarticFeedbackBase m d 0 + 3 := by
  have h1 := (quarticFeedbackSourceOrder_values m d).2.2
  have h2 := (quarticFeedbackBase_values m d).1
  omega

/-- Negate a symmetric tensor section fiberwise while preserving symmetry. -/
def negSymmetricTensor {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M]
    (T : SymmetricTensorSection (I := 𝓘(ℝ, CriticalEmbedding.E n)) (M := M)) :
    SymmetricTensorSection (I := 𝓘(ℝ, CriticalEmbedding.E n)) (M := M) :=
  ⟨-T.val, fun x ↦ ⟨fun a b ↦ by
    change -(T.val x a b) = -(T.val x b a)
    rw [(T.property x).eq a b]⟩⟩

private theorem chartTensorField_neg {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M]
    (e : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (T : TensorSection (I := 𝓘(ℝ, CriticalEmbedding.E n)) (M := M)) :
    chartTensorField e (-T) = -chartTensorField e T := by
  funext z
  ext v w
  rfl

/-- Tight pre-state loss exponent `L_A = rate.loss / 2 + 1` matching `ForcingSeedRate.Pays h δ τ 1`
so that `A_tight = δ^(-3) * h^(-2 * L_A * τ)` has `√A_tight = δ^(-3/2) * h^(-L_A * τ)`. -/
def splitFourthTightLoss (rate : ForcingSeedRate) : ℝ≥0 :=
  rate.loss / 2 + 1

/-- Exact square-root identity `√(δ^(-3) * h^(-2 * L_A * τ)) = δ^(-3/2) * h^(-L_A * τ)`,
connecting `A_tight` directly to slot-1 `ForcingSeedRate.Pays h δ τ 1`. -/
theorem splitFourthTightScale_sqrt {h δ τ : ℝ} (hp : 0 < h) (dp : 0 < δ) (L_A : ℝ) :
    Real.sqrt (δ ^ (-3 : ℝ) * h ^ (-2 * L_A * τ)) =
      δ ^ (-3 / 2 : ℝ) * h ^ (-L_A * τ) := by
  rw [Real.sqrt_mul (Real.rpow_nonneg dp.le _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul dp.le, ← Real.rpow_mul hp.le]
  congr 1 <;> congr 1 <;> ring

private theorem tight_fourth_jet_scale_bound
    {h δ τ loss coeff : ℝ} (hp : 0 < h) (dp : 0 < δ) :
    let L_A : ℝ := loss / 2 + 1
    let A_tight : ℝ := δ ^ (-3 : ℝ) * h ^ (-2 * L_A * τ)
    0 < A_tight ∧
    |A_tight⁻¹| * (coeff * h ^ (-loss * τ) * δ ^ (-3 * (2 : ℝ) / 2)) =
      coeff * h ^ (2 * τ) := by
  intro L_A A_tight
  have hA : 0 < A_tight :=
    mul_pos (Real.rpow_pos_of_pos dp _) (Real.rpow_pos_of_pos hp _)
  refine ⟨hA, ?_⟩
  rw [abs_of_pos (inv_pos.mpr hA)]
  have hmul : A_tight * (δ ^ (3 : ℝ) * h ^ (2 * L_A * τ)) = 1 := by
    dsimp only [A_tight]
    calc
      (δ ^ (-3 : ℝ) * h ^ (-2 * L_A * τ)) * (δ ^ (3 : ℝ) * h ^ (2 * L_A * τ))
        = (δ ^ (-3 : ℝ) * δ ^ (3 : ℝ)) * (h ^ (-2 * L_A * τ) * h ^ (2 * L_A * τ)) := by ring
      _ = 1 * 1 := by
          rw [← Real.rpow_add dp, ← Real.rpow_add hp,
            show (-3 : ℝ) + 3 = 0 by norm_num,
            show -2 * L_A * τ + 2 * L_A * τ = 0 by ring,
            Real.rpow_zero, Real.rpow_zero]
      _ = 1 := one_mul 1
  have hinv : A_tight⁻¹ = δ ^ (3 : ℝ) * h ^ (2 * L_A * τ) := by
    rw [← mul_one A_tight⁻¹, ← hmul, inv_mul_cancel_left₀ hA.ne']
  rw [hinv]
  have hδ : δ ^ (3 : ℝ) * δ ^ (-3 * (2 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add dp, show (3 : ℝ) + -3 * (2 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero]
  have hh : h ^ (2 * L_A * τ) * h ^ (-loss * τ) = h ^ (2 * τ) := by
    rw [← Real.rpow_add hp]
    congr 1
    dsimp only [L_A]
    ring
  calc
    δ ^ (3 : ℝ) * h ^ (2 * L_A * τ) * (coeff * h ^ (-loss * τ) * δ ^ (-3 * (2 : ℝ) / 2))
      = coeff * (h ^ (2 * L_A * τ) * h ^ (-loss * τ)) * (δ ^ (3 : ℝ) * δ ^ (-3 * (2 : ℝ) / 2)) := by
          ring
    _ = coeff * h ^ (2 * τ) * 1 := by rw [hh, hδ]
    _ = coeff * h ^ (2 * τ) := mul_one _

private theorem tight_fourth_width_change_bound
    {h β η coeff : ℝ} {N : ℕ}
    (hp : 0 < h) (h1 : h ≤ 1) (hcoeff : 0 ≤ coeff)
    (hβ : 0 ≤ β) (hord : (N : ℝ) * β ≤ η) :
    (h ^ (-β)) ^ N * (coeff * h ^ (2 * (β + η))) ≤ coeff * h ^ (β + η) := by
  have hpow : (h ^ (-β)) ^ N = h ^ (-(N : ℝ) * β) := by
    rw [← Real.rpow_natCast (h ^ (-β)) N, ← Real.rpow_mul hp.le]
    congr 1
    ring
  rw [hpow, mul_left_comm, ← Real.rpow_add hp]
  apply mul_le_mul_of_nonneg_left _ hcoeff
  exact Real.rpow_le_rpow_of_exponent_ge hp h1 (by linarith only [hβ, hord])

end PureHelpers

/-! ## Section 2: Pre-state upgraded books, sharp coarse-width reserve, and pre-state cap -/

section PreStateBook

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
  (r m : ℕ) (rawRates : Fin 3 → MixedInverseRates)

local notation "depthₛ" => nativeGridFeedbackDepth n r
local notation "ratesₛ" => (fun t : Fin 3 ↦ (rawRates t).buffered)
local notation "cutsₛ" => nativeGridCountRate «ι» n
local notation:max "pricesₛ" K:arg =>
  (NativeGridSeedCosts.physicalAtlasPrices K atlas win.window win.closed win.inside r m)
local notation:max "bookₛ" K:arg =>
  (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m depthₛ ratesₛ (pricesₛ K) cutsₛ)
local notation:max "parₛ" K:arg =>
  (pricedGridParameters (κ := Reg) (q := q) j β basis atlas win r m rawRates K)

/-- Middle book after the stage-0 harmonic upgrade `extra₀`. -/
def splitFourthMiddleBook (cost : NativeGridSeedCosts) (extra₀ : ℝ≥0) : NativeGridSeedCosts :=
  historyFineReturnBook cost 0 extra₀

/-- Final book after both the stage-0 (`extra₀`) and stage-1 (`extra₁`) harmonic upgrades. -/
def splitFourthLastBook (cost : NativeGridSeedCosts) (extra₀ extra₁ : ℝ≥0) : NativeGridSeedCosts :=
  historyFineReturnBook (splitFourthMiddleBook cost extra₀) 1 extra₁

/-- The exact fourth-order Gram seed rate of the upgraded split-stage book `last`.
Depends strictly on pre-state data `(atlas, win, r, m, rawRates, cost, extra₀, extra₁)`. -/
def splitFourthGramRate (cost : NativeGridSeedCosts) (extra₀ extra₁ : ℝ≥0) : ForcingSeedRate :=
  let last := splitFourthLastBook cost extra₀ extra₁
  let bk := bookₛ last
  quarticGramSeedRate (quarticFeedbackSourceOrder m depthₛ 2) (bk.2 0) (bk.2 1) (bk.2 2) 2

/-- Upgrading `cost → middle → last` preserves `pricedGridParameters`, all book losses, and
therefore the exact loss exponent of the fourth-order Gram seed rate. -/
theorem splitFourthGramRate_loss_eq (cost : NativeGridSeedCosts) (extra₀ extra₁ : ℝ≥0) :
    let last := splitFourthLastBook cost extra₀ extra₁
    parₛ last = parₛ cost ∧
    (splitFourthGramRate (q := q) j β basis atlas win r m rawRates cost extra₀ extra₁).loss =
      (quarticGramSeedRate (quarticFeedbackSourceOrder m depthₛ 2)
        ((bookₛ cost).2 0) ((bookₛ cost).2 1) ((bookₛ cost).2 2) 2).loss := by
  intro last
  have ht := history_fine_return_tables (q := q) j β basis atlas win r m rawRates cost extra₀ extra₁
  refine ⟨ht.2.1, ?_⟩
  have h0 : ((bookₛ last).2 0).loss = ((bookₛ cost).2 0).loss := (ht.2.2.2.2.2.2.2.2 0).2
  have h1 : ((bookₛ last).2 1).loss = ((bookₛ cost).2 1).loss := (ht.2.2.2.2.2.2.2.2 1).2
  have h2 : ((bookₛ last).2 2).loss = ((bookₛ cost).2 2).loss := (ht.2.2.2.2.2.2.2.2 2).2
  change max (max ((0 + ((bookₛ last).2 0).loss) + ((bookₛ last).2 2).loss)
      ((0 + ((bookₛ last).2 2).loss) + ((bookₛ last).2 0).loss))
      ((0 + ((bookₛ last).2 1).loss) + ((bookₛ last).2 1).loss) =
    max (max ((0 + ((bookₛ cost).2 0).loss) + ((bookₛ cost).2 2).loss)
      ((0 + ((bookₛ cost).2 2).loss) + ((bookₛ cost).2 0).loss))
      ((0 + ((bookₛ cost).2 1).loss) + ((bookₛ cost).2 1).loss)
  rw [h0, h1, h2]

/-- **Sharp coarse-width fourth-order reserve**: for any `NativeGridSeedCosts` book `K`
(including the harmonic-upgraded `last` book), the stage-2 Gram loss, the fine-to-coarse
amplitude shift `6 * P.β`, AND the full derivative width-upgrade cost `(order 2) * P.β`
all fit strictly inside `blockExponent r / 64`. -/
theorem pricedGridParameters_fourth_coarse_reserve (K : NativeGridSeedCosts) :
    let order₂ := quarticFeedbackSourceOrder m depthₛ 2
    let bk := bookₛ K
    let rate := quarticGramSeedRate order₂ (bk.2 0) (bk.2 1) (bk.2 2) 2
    let P := parₛ K
    (rate.loss : ℝ) * (P.β + P.η) + 6 * P.β + (order₂ : ℝ) * P.β < blockExponent r / 64 := by
  intro order₂ bk rate P
  let inv := nativeGridParameterLoss (κ := Reg) («ι» := «ι») (q := q) (M := M)
    j β basis r m ratesₛ (pricesₛ K) cutsₛ
  let total := feedbackLossTotal Finset.univ inv
  have htotal : 0 ≤ total := feedbackLossTotal_nonneg _ _
  have stage : bk.1 2 = foldedPhysicalSeedRate j order₂ 1 ((pricesₛ K).mask 2)
      (bk.2 0) (bk.2 1) (bk.2 2) 2 :=
    prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis m depthₛ ratesₛ (pricesₛ K) cutsₛ 2
  have fold : rate.loss ≤ (bk.1 2).loss := by
    rw [stage]
    change rate.loss ≤ (0 + ((pricesₛ K).mask 2).loss) + max rate.loss rate.loss
    rw [zero_add, max_self]
    exact le_add_of_nonneg_left bot_le
  have budget : (rate.loss : ℝ) ≤ total := by
    apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ (2 : Fin 3)))
    change (rate.loss : ℝ) ≤ 4 * ((pricesₛ K).primaryCount.loss : ℝ) + ((bk.1 2).loss : ℝ)
    have bound : (rate.loss : ℝ) ≤ ((bk.1 2).loss : ℝ) := by exact_mod_cast fold
    linarith only [bound, (pricesₛ K).primaryCount.loss.property]
  have fee : (rate.loss : ℝ) * (P.β + P.η) ≤ blockExponent r / 160 :=
    (mul_le_mul_of_nonneg_right budget (add_nonneg P.beta_pos.le P.eta_pos.le)).trans
      (physicalSamplingParameters_stage_total_fee n r total htotal)
  have hres := history_priced_reserve (κ := Reg) (q := q)
    j β basis atlas win r m rawRates K
  have hsep : P.β < P.η :=
    nativeGridFeedbackParameters_separated (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis r m ratesₛ (pricesₛ K) cutsₛ
  have hord : order₂ ≤ quarticFeedbackBase m depthₛ 0 + 3 :=
    split_fourth_order_le_base0_add_three m depthₛ
  have hordBeta : (order₂ : ℝ) * P.β ≤ P.η := by
    have hcast : (order₂ : ℝ) ≤ ((quarticFeedbackBase m depthₛ 0 + 3 : ℕ) : ℝ) := by
      exact_mod_cast hord
    exact (mul_le_mul_of_nonneg_right hcast P.beta_pos.le).trans hres.2
  have he : 0 < blockExponent r := blockExponent_pos r
  linarith only [fee, hres.1, hsep, hordBeta, he]

/-- Strictly pre-state amplitude cap paying the upgraded split-stage fourth-order Gram
coefficient against `h ^ (blockExponent r / 64)`. -/
def splitFourthTensorCap (cost : NativeGridSeedCosts) (extra₀ extra₁ : ℝ≥0)
    (target : ℝ) (ht : 0 < target) : Pos :=
  installedSpatialGramLimit r
    (splitFourthGramRate (q := q) j β basis atlas win r m rawRates cost extra₀ extra₁) target ht

theorem splitFourthTensorCap_spec (cost : NativeGridSeedCosts) (extra₀ extra₁ : ℝ≥0)
    (target : ℝ) (ht : 0 < target) {h : ℝ} (hp : 0 < h)
    (hcap : h ≤ (splitFourthTensorCap (q := q) j β basis atlas win r m rawRates
      cost extra₀ extra₁ target ht : ℝ)) :
    ((splitFourthGramRate (q := q) j β basis atlas win r m rawRates
      cost extra₀ extra₁).coefficient : ℝ) * h ^ (blockExponent r / 64) ≤ min target 1 :=
  installedSpatialGramLimit_spec r _ target ht hp hcap

/-- The tight loss exponent `L_A = rate.loss / 2 + 1` is invariant under `cost → middle → last`
and satisfies `(L_A : ℝ) * (P.β + P.η) < blockExponent r / 300 < blockExponent r / 160`,
so `√A_tight = δ^(-3/2) * h^(-L_A * τ)` fits natively inside slot 1 of `prepaidGridBook`. -/
theorem splitFourthTightLoss_eq (cost : NativeGridSeedCosts) (extra₀ extra₁ : ℝ≥0) :
    splitFourthTightLoss
        (splitFourthGramRate (q := q) j β basis atlas win r m rawRates cost extra₀ extra₁) =
      splitFourthTightLoss
        (quarticGramSeedRate (quarticFeedbackSourceOrder m depthₛ 2)
          ((bookₛ cost).2 0) ((bookₛ cost).2 1) ((bookₛ cost).2 2) 2) := by
  unfold splitFourthTightLoss
  rw [(splitFourthGramRate_loss_eq (q := q) j β basis atlas win r m rawRates cost extra₀ extra₁).2]

theorem pricedGridParameters_fourth_tight_loss_bound (K : NativeGridSeedCosts) :
    let order₂ := quarticFeedbackSourceOrder m depthₛ 2
    let bk := bookₛ K
    let rate := quarticGramSeedRate order₂ (bk.2 0) (bk.2 1) (bk.2 2) 2
    let P := parₛ K
    ((splitFourthTightLoss rate : ℝ≥0) : ℝ) * (P.β + P.η) < blockExponent r / 300 := by
  intro order₂ bk rate P
  let inv := nativeGridParameterLoss (κ := Reg) («ι» := «ι») (q := q) (M := M)
    j β basis r m ratesₛ (pricesₛ K) cutsₛ
  let total := feedbackLossTotal Finset.univ inv
  have htotal : 0 ≤ total := feedbackLossTotal_nonneg _ _
  have stage : bk.1 2 = foldedPhysicalSeedRate j order₂ 1 ((pricesₛ K).mask 2)
      (bk.2 0) (bk.2 1) (bk.2 2) 2 :=
    prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis m depthₛ ratesₛ (pricesₛ K) cutsₛ 2
  have fold : rate.loss ≤ (bk.1 2).loss := by
    rw [stage]
    change rate.loss ≤ (0 + ((pricesₛ K).mask 2).loss) + max rate.loss rate.loss
    rw [zero_add, max_self]
    exact le_add_of_nonneg_left bot_le
  have budget : (rate.loss : ℝ) ≤ total := by
    apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ (2 : Fin 3)))
    change (rate.loss : ℝ) ≤ 4 * ((pricesₛ K).primaryCount.loss : ℝ) + ((bk.1 2).loss : ℝ)
    have bound : (rate.loss : ℝ) ≤ ((bk.1 2).loss : ℝ) := by exact_mod_cast fold
    linarith only [bound, (pricesₛ K).primaryCount.loss.property]
  have fee : (rate.loss : ℝ) * (P.β + P.η) ≤ blockExponent r / 160 :=
    (mul_le_mul_of_nonneg_right budget (add_nonneg P.beta_pos.le P.eta_pos.le)).trans
      (physicalSamplingParameters_stage_total_fee n r total htotal)
  have hres := history_priced_reserve (κ := Reg) (q := q)
    j β basis atlas win r m rawRates K
  have hsep : P.β < P.η :=
    nativeGridFeedbackParameters_separated (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis r m ratesₛ (pricesₛ K) cutsₛ
  have hcoe : ((splitFourthTightLoss rate : ℝ≥0) : ℝ) = (rate.loss : ℝ) / 2 + 1 := by
    unfold splitFourthTightLoss
    push_cast
    rfl
  rw [hcoe]
  have he : 0 < blockExponent r := blockExponent_pos r
  linarith only [fee, hres.1, hsep, he]

/-- Strictly pre-state amplitude cap for the tight normalization `A_tight = δ^(-3) * h^(-2 * L_A * τ)`:
pays `rate.coefficient * h ^ (P.β + P.η) ≤ min target 1`. -/
def splitFourthTightCap (cost : NativeGridSeedCosts) (extra₀ extra₁ : ℝ≥0)
    (target : ℝ) (ht : 0 < target) : Pos :=
  let rate := splitFourthGramRate (q := q) j β basis atlas win r m rawRates cost extra₀ extra₁
  let P := parₛ cost
  let hτ : 0 < P.β + P.η := add_pos P.beta_pos P.eta_pos
  ⟨fixedSourceThreshold (rate.coefficient : ℝ) (P.β + P.η) (min target 1),
    (fixedSourceThreshold_spec rate.coefficient.property hτ (lt_min ht zero_lt_one)).1⟩

theorem splitFourthTightCap_spec (cost : NativeGridSeedCosts) (extra₀ extra₁ : ℝ≥0)
    (target : ℝ) (ht : 0 < target) {h : ℝ} (hp : 0 < h)
    (hcap : h ≤ (splitFourthTightCap (q := q) j β basis atlas win r m rawRates
      cost extra₀ extra₁ target ht : ℝ)) :
    ((splitFourthGramRate (q := q) j β basis atlas win r m rawRates
      cost extra₀ extra₁).coefficient : ℝ) * h ^ ((parₛ cost).β + (parₛ cost).η) ≤ min target 1 := by
  let rate := splitFourthGramRate (q := q) j β basis atlas win r m rawRates cost extra₀ extra₁
  let P := parₛ cost
  have hτ : 0 < P.β + P.η := add_pos P.beta_pos P.eta_pos
  have buy := fixedSourceThreshold_spec rate.coefficient.property hτ (lt_min ht zero_lt_one)
  simpa only [one_mul, pow_one, mul_comm] using
    buy.2.2 h 1 hp hcap zero_lt_one le_rfl 1 le_rfl
      (rate.coefficient : ℝ) rate.coefficient.property le_rfl

/-- Exact harmonic count rate for `history_fine_return_read` at stage `t`. -/
def splitHarmonicCount (cost : NativeGridSeedCosts) : ForcingSeedRate :=
  historyFineCellRate «ι» n (pricesₛ cost).primaryCount

/-- Exact harmonic single-mode rate for `history_fine_return_read` at stage `t`. -/
def splitHarmonicRate (cost : NativeGridSeedCosts) (t : Fin 2)
    (fixed growth : ℝ≥0) : ForcingSeedRate :=
  let src := ((bookₛ cost).1 t.castSucc).positiveRate
  historyFineSingleRate src (quarticFeedbackBase m depthₛ t.castSucc) fixed growth

/-- Exact pre-state chart-tariff upgrade added to `cost.mean t` by `history_fine_return_book`. -/
def splitHarmonicExtra (cost : NativeGridSeedCosts) (t : Fin 2)
    (fixed growth : ℝ≥0) : ℝ≥0 :=
  (pricesₛ cost).chart t *
    ((splitHarmonicCount atlas win r m cost).times
      (splitHarmonicRate (q := q) j β basis atlas win r m rawRates cost t fixed growth)).coefficient

/-- Canonical stage-0 upgraded book (`middle`) determined strictly before installation. -/
def splitHarmonicMiddleBook (cost : NativeGridSeedCosts) (fixed₀ growth₀ : ℝ≥0) :
    NativeGridSeedCosts :=
  splitFourthMiddleBook cost
    (splitHarmonicExtra (q := q) j β basis atlas win r m rawRates cost 0 fixed₀ growth₀)

/-- Canonical stage-1 upgraded book (`last`) determined strictly before installation. -/
def splitHarmonicLastBook (cost : NativeGridSeedCosts) (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0) :
    NativeGridSeedCosts :=
  let middle := splitHarmonicMiddleBook (q := q) j β basis atlas win r m rawRates cost fixed₀ growth₀
  historyFineReturnBook middle 1
    (splitHarmonicExtra (q := q) j β basis atlas win r m rawRates middle 1 fixed₁ growth₁)

/-- Canonical fourth-order Gram rate for `(fixed₀, growth₀, fixed₁, growth₁)`. -/
def splitHarmonicFourthGramRate (cost : NativeGridSeedCosts)
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0) : ForcingSeedRate :=
  let middle := splitHarmonicMiddleBook (q := q) j β basis atlas win r m rawRates cost fixed₀ growth₀
  splitFourthGramRate (q := q) j β basis atlas win r m rawRates cost
    (splitHarmonicExtra (q := q) j β basis atlas win r m rawRates cost 0 fixed₀ growth₀)
    (splitHarmonicExtra (q := q) j β basis atlas win r m rawRates middle 1 fixed₁ growth₁)

/-- Canonical pre-state amplitude cap for the harmonic-upgraded fourth-order tensor (`A₀`). -/
def splitHarmonicFourthCap (cost : NativeGridSeedCosts)
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0) (target : ℝ) (ht : 0 < target) : Pos :=
  installedSpatialGramLimit r
    (splitHarmonicFourthGramRate (q := q) j β basis atlas win r m rawRates
      cost fixed₀ growth₀ fixed₁ growth₁) target ht

/-- Canonical pre-state amplitude cap for the tight normalization `A_tight = δ^(-3) * h^(-2 * L_A * τ)`. -/
def splitHarmonicFourthTightCap (cost : NativeGridSeedCosts)
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0) (target : ℝ) (ht : 0 < target) : Pos :=
  let middle := splitHarmonicMiddleBook (q := q) j β basis atlas win r m rawRates cost fixed₀ growth₀
  splitFourthTightCap (q := q) j β basis atlas win r m rawRates cost
    (splitHarmonicExtra (q := q) j β basis atlas win r m rawRates cost 0 fixed₀ growth₀)
    (splitHarmonicExtra (q := q) j β basis atlas win r m rawRates middle 1 fixed₁ growth₁)
    target ht

private theorem splitHarmonic_book_upgrade
    (cost : NativeGridSeedCosts)
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss =
      cost.primaryCount.loss + ((quarticFeedbackOrder m depthₛ : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss)
    (t : Fin 2) (fixed growth : ℝ≥0)
    (hgrowth : growth ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0)) :
    let word := (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (ratesₛ t.castSucc) (quarticFeedbackBase m depthₛ t.castSucc) depthₛ
      ((pricesₛ cost).det t.castSucc)).2
    let src := ((bookₛ cost).1 t.castSucc).positiveRate
    let many := mixedActiveSeedRate (t.val + 2) (pricesₛ cost).primaryCount
      (ForcingSeedRate.fixed cutsₛ) (src.times word)
    let cnt := splitHarmonicCount atlas win r m cost
    let rate := splitHarmonicRate (q := q) j β basis atlas win r m rawRates cost t fixed growth
    let fee := (cost.mean t).plus ((ForcingSeedRate.fixed ((pricesₛ cost).chart t)).times
      ((cnt.times rate).plus many))
    let raised := historyFineReturnBook cost t
      (splitHarmonicExtra (q := q) j β basis atlas win r m rawRates cost t fixed growth)
    parₛ raised = parₛ cost ∧
    (∀ a, a < t.succ → (bookₛ raised).2 a = (bookₛ cost).2 a) ∧
    (bookₛ raised).2 t.succ = fee ∧
    (raised.mean 0).loss = 0 ∧
    raised.primary.loss =
      raised.primaryCount.loss + ((quarticFeedbackOrder m depthₛ : ℕ) : ℝ≥0) ∧
    ((8 * (quarticFeedbackBase m depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (raised.mean 1).loss := by
  intro word src many cnt rate fee raised
  have hbook := history_fine_return_book (q := q) j β basis atlas win r m rawRates cost t cnt rate
  have hloss := history_fine_return_loss (q := q) j β basis atlas win r m rawRates cost
    zero initial reserve t (s := 2 * depthₛ + 2) le_rfl
  have hcnt : cnt.loss = (pricesₛ cost).primaryCount.loss := zero_add _
  have hprod : (cnt.times rate).loss = (pricesₛ cost).primaryCount.loss + (src.loss + growth) := by
    change cnt.loss + rate.loss = _
    rw [hcnt]
    rfl
  have hle : (cnt.times rate).loss ≤ max (cost.mean t).loss many.loss := by
    rw [hprod]
    calc
      (pricesₛ cost).primaryCount.loss + (src.loss + growth)
        ≤ (pricesₛ cost).primaryCount.loss + (src.loss + ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0)) := by
          gcongr
      _ ≤ max (cost.mean t).loss many.loss := hloss
  refine ⟨hbook.1, hbook.2.1, hbook.2.2.2 hle, ?_, initial, ?_⟩
  · fin_cases t <;>
      simpa only [raised, historyFineReturnBook, Fin.isValue, ↓reduceIte, Fin.zero_eta,
        Fin.mk_one, Fin.reduceEq] using zero
  · fin_cases t <;>
      simpa only [raised, historyFineReturnBook, Fin.isValue, ↓reduceIte, Fin.zero_eta,
        Fin.mk_one, Fin.reduceEq] using reserve

end PreStateBook

/-! ## Section 3: Same-state fourth-order tensor jets, regularity, and `Priced` from velocity windows -/

section WindowFourthTensor

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Reg «ι» n M)
  (phase : Reg → M → ℝ) (wave : Reg → ℝ)
  (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "live" => site.withMaterialPhases phase wave
local notation "winₛ" => (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "depthₛ" => nativeGridFeedbackDepth n r
local notation "order₂" => quarticFeedbackSourceOrder m₀ depthₛ 2
local notation "ratesₛ" => (fun t : Fin 3 ↦ (rawRates t).buffered)
local notation "cutsₛ" => nativeGridCountRate «ι» n
local notation:max "pricesₛ" K:arg =>
  (NativeGridSeedCosts.physicalAtlasPrices K site.atlas site.window site.closed site.inside r m₀)
local notation:max "bookₛ" K:arg =>
  (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesₛ K) cutsₛ)
local notation:max "parₛ" K:arg =>
  (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas winₛ r m₀ rawRates K)

/-- Raw fine-width `ForcingJet` of the normalized fourth-order zero-frequency tensor
before rounding the reserve exponent down to `e / 64`. Works for ANY three weights `U, V, Z`
and ANY book `K` (in particular `last`), with zero legacy `MixedStageInput` dependence. -/
private theorem fourth_zero_tensor_raw_fine_jet_of_windows
    (K : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight Reg n M)
    (width : site.exponent = blockExponent r + 2 * (parₛ K).β)
    (a : «ι») (z : X) (_hz : z ∈ site.obs a)
    (velU : (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 0) ((parₛ K).β + (parₛ K).η) 0 z)
    (velV : (live).observedVelocityWindow V a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 1) ((parₛ K).β + (parₛ K).η) 1 z)
    (velZ : (live).observedVelocityWindow Z a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 2) ((parₛ K).β + (parₛ K).η) 2 z) :
    let e := blockExponent r
    let fine := e + 2 * (parₛ K).β
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (site.amplitude ^ e) ^ (-3 : ℝ) * site.amplitude ^ (-(e / 32))
    let rate := quarticGramSeedRate order₂ ((bookₛ K).2 0) ((bookₛ K).2 1) ((bookₛ K).2 2) 2
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((live).chart a).target ∧
      ForcingJet order₂ meshFine O {z}
        (A₀⁻¹ • chartTensorField ((live).chart a) (mixedFourthZeroTensor live U V Z).val)
        ((rate.coefficient : ℝ) *
          site.amplitude ^ (e / 32 - (rate.loss : ℝ) * ((parₛ K).β + (parₛ K).η) - 3 * (fine - e))) := by
  intro e fine meshFine A₀ rate
  obtain ⟨O₁, f₁, op₁, in₁, target₁, j₁, p₁⟩ := velU
  obtain ⟨O₂, f₂, op₂, in₂, _, j₂, p₂⟩ := velV
  obtain ⟨O₃, f₃, op₃, in₃, _, j₃, p₃⟩ := velZ
  let O := (O₁ ∩ O₂) ∩ O₃
  have opened : IsOpen O := (op₁.inter op₂).inter op₃
  have inside : z ∈ O := ⟨⟨in₁, in₂⟩, in₃⟩
  have hzO : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.2 inside
  have sub₁ : O ⊆ O₁ := fun _ hy ↦ hy.1.1
  have sub₂ : O ⊆ O₂ := fun _ hy ↦ hy.1.2
  have sub₃ : O ⊆ O₃ := fun _ hy ↦ hy.2
  have target : O ⊆ ((live).chart a).target := sub₁.trans target₁
  have sourceWidth : (live).δ = site.amplitude ^ fine :=
    congrArg (fun y : ℝ ↦ site.amplitude ^ y) width
  rw [sourceWidth] at p₁ p₂ p₃
  have jet := normalized_fourth_seed_fee (e := e) (x := fine)
    (U.carriers ((live).phase a) ((live).wavelength a))
    (V.carriers ((live).phase a) ((live).wavelength a))
    (Z.carriers ((live).phase a) ((live).wavelength a))
    ((live).chart a) order₂ meshFine O {z} opened hzO f₁ f₂ f₃
    ((bookₛ K).2 0) ((bookₛ K).2 1) ((bookₛ K).2 2)
    site.positive site.small (add_nonneg (parₛ K).beta_pos.le (parₛ K).eta_pos.le)
    (fullVelocityJetTable_restrict_domain j₁ sub₁)
    (fullVelocityJetTable_restrict_domain j₂ sub₂)
    (fullVelocityJetTable_restrict_domain j₃ sub₃) p₁ p₂ p₃
  refine ⟨O, opened, inside, target, ForcingJet.congr opened hzO jet ?_⟩
  intro y hy
  change A₀⁻¹ • chartTensorField ((live).chart a) (mixedFourthZeroTensor live U V Z).val y =
    A₀⁻¹ • mixedFourthZeroForm live U V Z a y
  exact congrArg (A₀⁻¹ • ·) (mixed_fourth_zero_tensor_chart site phase wave U V Z a y (target hy))

/-- Pointwise fine-width `ForcingJet` of the normalized fourth-order zero-frequency tensor
directly from fine-width `observedVelocityWindow`s on any book `K`. -/
theorem fourth_zero_tensor_forcingJet_at_fine_of_windows
    (K : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight Reg n M)
    (width : site.exponent = blockExponent r + 2 * (parₛ K).β)
    (a : «ι») (z : X) (hz : z ∈ site.obs a)
    (velU : (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 0) ((parₛ K).β + (parₛ K).η) 0 z)
    (velV : (live).observedVelocityWindow V a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 1) ((parₛ K).β + (parₛ K).η) 1 z)
    (velZ : (live).observedVelocityWindow Z a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 2) ((parₛ K).β + (parₛ K).η) 2 z) :
    let e := blockExponent r
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (e + 2 * (parₛ K).β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (site.amplitude ^ e) ^ (-3 : ℝ) * site.amplitude ^ (-(e / 32))
    let rate := quarticGramSeedRate order₂ ((bookₛ K).2 0) ((bookₛ K).2 1) ((bookₛ K).2 2) 2
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((live).chart a).target ∧
      ForcingJet order₂ meshFine O {z}
        (A₀⁻¹ • chartTensorField ((live).chart a) (mixedFourthZeroTensor live U V Z).val)
        ((rate.coefficient : ℝ) * site.amplitude ^ (e / 64)) := by
  intro e meshFine A₀ rate
  obtain ⟨O, op, hit, target, raw⟩ :=
    fourth_zero_tensor_raw_fine_jet_of_windows (q := q) j β basis site phase wave r m₀ rawRates
      K U V Z width a z hz velU velV velZ
  have hres := pricedGridParameters_fourth_coarse_reserve (q := q) j β basis site.atlas winₛ r m₀ rawRates K
  have hnn : 0 ≤ (order₂ : ℝ) * (parₛ K).β := mul_nonneg (Nat.cast_nonneg _) (parₛ K).beta_pos.le
  refine ⟨O, op, hit, target, raw.increase ?_⟩
  apply mul_le_mul_of_nonneg_left _ rate.coefficient.property
  exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [hres, hnn])

/-- Pointwise **coarse-width** (`w = √(h ^ blockExponent r)`) `ForcingJet` of the normalized
fourth-order zero-frequency tensor directly from fine-width `observedVelocityWindow`s on any
book `K`, with **zero loss** in the `blockExponent r / 64` exponent. -/
theorem fourth_zero_tensor_forcingJet_at_coarse_of_windows
    (K : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight Reg n M)
    (width : site.exponent = blockExponent r + 2 * (parₛ K).β)
    (a : «ι») (z : X) (hz : z ∈ site.obs a)
    (velU : (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 0) ((parₛ K).β + (parₛ K).η) 0 z)
    (velV : (live).observedVelocityWindow V a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 1) ((parₛ K).β + (parₛ K).η) 1 z)
    (velZ : (live).observedVelocityWindow Z a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 2) ((parₛ K).β + (parₛ K).η) 2 z) :
    let e := blockExponent r
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (site.amplitude ^ e) ^ (-3 : ℝ) * site.amplitude ^ (-(e / 32))
    let rate := quarticGramSeedRate order₂ ((bookₛ K).2 0) ((bookₛ K).2 1) ((bookₛ K).2 2) 2
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((live).chart a).target ∧
      ForcingJet order₂ coarse O {z}
        (A₀⁻¹ • chartTensorField ((live).chart a) (mixedFourthZeroTensor live U V Z).val)
        ((rate.coefficient : ℝ) * site.amplitude ^ (e / 64)) := by
  intro e coarse A₀ rate
  obtain ⟨O, op, hit, target, raw⟩ :=
    fourth_zero_tensor_raw_fine_jet_of_windows (q := q) j β basis site phase wave r m₀ rawRates
      K U V Z width a z hz velU velV velZ
  have hres := pricedGridParameters_fourth_coarse_reserve (q := q) j β basis site.atlas winₛ r m₀ rawRates K
  have lifted := raw.change_width (v := coarse) le_rfl Subset.rfl Subset.rfl
  refine ⟨O, op, hit, target, lifted.increase ?_⟩
  have hmax : max (1 : ℝ) ((coarse : ℝ) / Real.sqrt (site.amplitude ^ (e + 2 * (parₛ K).β))) =
      site.amplitude ^ (-(parₛ K).β) :=
    max_one_coarse_div_fine site.positive site.small (parₛ K).beta_pos.le
  change (max (1 : ℝ) ((coarse : ℝ) / Real.sqrt (site.amplitude ^ (e + 2 * (parₛ K).β)))) ^ order₂ * _ ≤ _
  rw [hmax]
  exact fourth_width_change_exponent_bound site.positive site.small rate.coefficient.property hres

/-- Global `ContDiffOn ℝ ∞` regularity of the normalized fourth-order zero-frequency tensor
on every maximal chart `ob`, directly from fine-width `observedVelocityWindow`s on any book `K`. -/
theorem fourth_zero_tensor_regular_of_windows
    (K : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight Reg n M)
    (width : site.exponent = blockExponent r + 2 * (parₛ K).β)
    (velU : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 0) ((parₛ K).β + (parₛ K).η) 0 z)
    (velV : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow V a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 1) ((parₛ K).β + (parₛ K).η) 1 z)
    (velZ : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow Z a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 2) ((parₛ K).β + (parₛ K).η) 2 z)
    (ob : OpenPartialHomeomorph M X) (ho : ob ∈ maximalAtlas IM ∞ M) :
    let e := blockExponent r
    let A₀ := (site.amplitude ^ e) ^ (-3 : ℝ) * site.amplitude ^ (-(e / 32))
    ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob (mixedFourthZeroTensor live U V Z).val) ob.target := by
  intro e A₀
  refine mixed_fourth_zero_tensor_regular live U V Z A₀⁻¹ ?_ ob ho
  intro a z hz
  obtain ⟨O, op, hit, _, jet⟩ :=
    fourth_zero_tensor_forcingJet_at_fine_of_windows (q := q) j β basis site phase wave r m₀ rawRates
      K U V Z width a z hz (velU a z hz) (velV a z hz) (velZ a z hz)
  exact ⟨O, op, hit, jet.smooth⟩

/-- Upgrade pointwise `ForcingJet N w O {z}` bounds + `mixed_fourth_zero_tensor_regular`
to global `PhysicalBand.Priced` on both `+A₀⁻¹ • T` (`renormalize T A₀`) and `-A₀⁻¹ • T`. -/
private theorem priced_of_pointwise_fourth_jets
    (U V Z : MixedPhysicalWeight Reg n M)
    (N : ℕ) (w : Pos) (A₀ C : ℝ) (hC : 0 ≤ C)
    (pointwise : ∀ a z, z ∈ site.obs a →
      ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((live).chart a).target ∧
        ForcingJet N w O {z}
          (A₀⁻¹ • chartTensorField ((live).chart a) (mixedFourthZeroTensor live U V Z).val) C) :
    let T := mixedFourthZeroTensor live U V Z
    PhysicalBand.Priced site (PhysicalBand.renormalize T A₀) N w C ∧
    PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A₀)) N w C := by
  intro T
  have hreg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target := by
    refine mixed_fourth_zero_tensor_regular live U V Z A₀⁻¹ ?_
    intro a z hz
    obtain ⟨O, op, hit, _, jet⟩ := pointwise a z hz
    exact ⟨O, op, hit, jet.smooth⟩
  have hpos : PhysicalBand.Priced site (PhysicalBand.renormalize T A₀) N w C := by
    intro a
    change ForcingJet N w (site.chart a).target (site.obs a)
      (chartTensorField (site.chart a) (A₀⁻¹ • T.val)) C
    rw [chartTensorField_smul]
    have hsmooth : ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField (site.chart a) T.val) (site.chart a).target :=
      hreg (site.chart a) (nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale)
    refine ⟨hsmooth, hsmooth.of_le (by simp), hC, ?_⟩
    intro k hk z hz
    obtain ⟨O, _, _, _, jet⟩ := pointwise a z hz
    exact jet.budget.2.2 k hk z (Set.mem_singleton z)
  refine ⟨hpos, ?_⟩
  intro a
  have hsub : site.obs a ⊆ (site.chart a).target := fun _ hx ↦
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hx
  have hjet := ForcingJet.neg (site.chart a).open_target hsub (hpos a)
  change ForcingJet N w (site.chart a).target (site.obs a)
    (chartTensorField (site.chart a) (-(PhysicalBand.renormalize T A₀).val)) C
  rw [chartTensorField_neg]
  exact hjet

/-- Global `PhysicalBand.Priced` certificates at BOTH `coarse` and `meshFine` widths (and
for both signs `±A₀⁻¹ • T`) directly from fine-width `observedVelocityWindow`s on any book `K`. -/
theorem fourth_zero_tensor_priced_of_windows
    (K : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight Reg n M)
    (width : site.exponent = blockExponent r + 2 * (parₛ K).β)
    (velU : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 0) ((parₛ K).β + (parₛ K).η) 0 z)
    (velV : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow V a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 1) ((parₛ K).β + (parₛ K).η) 1 z)
    (velZ : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow Z a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 2) ((parₛ K).β + (parₛ K).η) 2 z) :
    let e := blockExponent r
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (e + 2 * (parₛ K).β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (site.amplitude ^ e) ^ (-3 : ℝ) * site.amplitude ^ (-(e / 32))
    let rate := quarticGramSeedRate order₂ ((bookₛ K).2 0) ((bookₛ K).2 1) ((bookₛ K).2 2) 2
    let price := (rate.coefficient : ℝ) * site.amplitude ^ (e / 64)
    let T := mixedFourthZeroTensor live U V Z
    PhysicalBand.Priced site (PhysicalBand.renormalize T A₀) order₂ coarse price ∧
    PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A₀)) order₂ coarse price ∧
    PhysicalBand.Priced site (PhysicalBand.renormalize T A₀) order₂ meshFine price ∧
    PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A₀)) order₂ meshFine price := by
  intro e coarse meshFine A₀ rate price T
  have hprice : 0 ≤ price :=
    mul_nonneg rate.coefficient.property (Real.rpow_nonneg site.positive.le _)
  have hcoarse := priced_of_pointwise_fourth_jets site phase wave U V Z order₂ coarse A₀ price hprice
    (fun a z hz ↦ fourth_zero_tensor_forcingJet_at_coarse_of_windows (q := q)
      j β basis site phase wave r m₀ rawRates K U V Z width a z hz (velU a z hz) (velV a z hz) (velZ a z hz))
  have hfine := priced_of_pointwise_fourth_jets site phase wave U V Z order₂ meshFine A₀ price hprice
    (fun a z hz ↦ fourth_zero_tensor_forcingJet_at_fine_of_windows (q := q)
      j β basis site phase wave r m₀ rawRates K U V Z width a z hz (velU a z hz) (velV a z hz) (velZ a z hz))
  exact ⟨hcoarse.1, hcoarse.2, hfine.1, hfine.2⟩

/-- Raw tight-normalized fine-width `ForcingJet` of `mixedFourthZeroTensor` at
`A_tight = site.δ ^ (-3) * site.amplitude ^ (-2 * L_A * τ)` with `L_A = rate.loss / 2 + 1`. -/
private theorem fourth_zero_tensor_tight_raw_fine_jet_of_windows
    (K : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight Reg n M)
    (a : «ι») (z : X) (_hz : z ∈ site.obs a)
    (velU : (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 0) ((parₛ K).β + (parₛ K).η) 0 z)
    (velV : (live).observedVelocityWindow V a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 1) ((parₛ K).β + (parₛ K).η) 1 z)
    (velZ : (live).observedVelocityWindow Z a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 2) ((parₛ K).β + (parₛ K).η) 2 z) :
    let e := blockExponent r
    let τ := (parₛ K).β + (parₛ K).η
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (e + 2 * (parₛ K).β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let rate := quarticGramSeedRate order₂ ((bookₛ K).2 0) ((bookₛ K).2 1) ((bookₛ K).2 2) 2
    let L_A := splitFourthTightLoss rate
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((live).chart a).target ∧
      ForcingJet order₂ meshFine O {z}
        (A_tight⁻¹ • chartTensorField ((live).chart a) (mixedFourthZeroTensor live U V Z).val)
        ((rate.coefficient : ℝ) * site.amplitude ^ (2 * τ)) := by
  intro e τ meshFine rate L_A A_tight
  obtain ⟨O₁, f₁, op₁, in₁, target₁, j₁, p₁⟩ := velU
  obtain ⟨O₂, f₂, op₂, in₂, _, j₂, p₂⟩ := velV
  obtain ⟨O₃, f₃, op₃, in₃, _, j₃, p₃⟩ := velZ
  let O := (O₁ ∩ O₂) ∩ O₃
  have opened : IsOpen O := (op₁.inter op₂).inter op₃
  have inside : z ∈ O := ⟨⟨in₁, in₂⟩, in₃⟩
  have hzO : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.2 inside
  have sub₁ : O ⊆ O₁ := fun _ hy ↦ hy.1.1
  have sub₂ : O ⊆ O₂ := fun _ hy ↦ hy.1.2
  have sub₃ : O ⊆ O₃ := fun _ hy ↦ hy.2
  have target : O ⊆ ((live).chart a).target := sub₁.trans target₁
  have jet := (quarticIntegerBinary_jet
    (U.carriers ((live).phase a) ((live).wavelength a))
    (V.carriers ((live).phase a) ((live).wavelength a))
    (Z.carriers ((live).phase a) ((live).wavelength a))
    ((live).chart a) order₂ meshFine O {z} opened hzO f₁ f₂ f₃ 0 2
    (fullVelocityJetTable_restrict_domain j₁ sub₁)
    (fun _ ↦ fullVelocityJetTable_restrict_domain j₂ sub₂)
    (fun _ ↦ fullVelocityJetTable_restrict_domain j₃ sub₃)).1
  have hδ : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hpaid := quarticSourcePrice_pays
    (U.carriers ((live).phase a) ((live).wavelength a))
    (V.carriers ((live).phase a) ((live).wavelength a))
    (Z.carriers ((live).phase a) ((live).wavelength a))
    order₂ 2 0 f₁ f₂ f₃ site.positive site.small hδ
    (add_nonneg (parₛ K).beta_pos.le (parₛ K).eta_pos.le)
    ⟨fun l ↦ (j₁ l).1.budget.2.1, p₁⟩
    (fun _ ↦ ⟨fun l ↦ (j₂ l).1.budget.2.1, p₂⟩)
    (fun _ ↦ ⟨fun l ↦ (j₃ l).1.budget.2.1, p₃⟩)
  have hscaled := ForcingJet.scale opened hzO A_tight⁻¹ (jet.increase hpaid.bound)
  have hcoe : (L_A : ℝ) = (rate.loss : ℝ) / 2 + 1 := by
    dsimp only [L_A, splitFourthTightLoss]
    push_cast
    rfl
  have htight := (tight_fourth_jet_scale_bound (τ := τ) (loss := (rate.loss : ℝ))
    (coeff := (rate.coefficient : ℝ)) site.positive hδ).2
  have hfee : |A_tight⁻¹| * rate.value site.amplitude site.δ τ 2 =
      (rate.coefficient : ℝ) * site.amplitude ^ (2 * τ) := by
    change |A_tight⁻¹| * ((rate.coefficient : ℝ) * site.amplitude ^ (-(rate.loss : ℝ) * τ) *
      site.δ ^ (-3 * ((2 : ℕ) : ℝ) / 2)) = _
    dsimp only [A_tight]
    rw [hcoe]
    simpa only [Nat.cast_ofNat] using htight
  refine ⟨O, opened, inside, target, ForcingJet.congr opened hzO (hscaled.increase (le_of_eq hfee)) ?_⟩
  intro y hy
  change A_tight⁻¹ • chartTensorField ((live).chart a) (mixedFourthZeroTensor live U V Z).val y =
    A_tight⁻¹ • mixedFourthZeroForm live U V Z a y
  exact congrArg (A_tight⁻¹ • ·) (mixed_fourth_zero_tensor_chart site phase wave U V Z a y (target hy))

/-- Pointwise tight-normalized `ForcingJet` at `meshFine` from fine-width velocity windows. -/
theorem fourth_zero_tensor_tight_forcingJet_at_fine_of_windows
    (K : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight Reg n M)
    (a : «ι») (z : X) (hz : z ∈ site.obs a)
    (velU : (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 0) ((parₛ K).β + (parₛ K).η) 0 z)
    (velV : (live).observedVelocityWindow V a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 1) ((parₛ K).β + (parₛ K).η) 1 z)
    (velZ : (live).observedVelocityWindow Z a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 2) ((parₛ K).β + (parₛ K).η) 2 z) :
    let e := blockExponent r
    let τ := (parₛ K).β + (parₛ K).η
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (e + 2 * (parₛ K).β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let rate := quarticGramSeedRate order₂ ((bookₛ K).2 0) ((bookₛ K).2 1) ((bookₛ K).2 2) 2
    let L_A := splitFourthTightLoss rate
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((live).chart a).target ∧
      ForcingJet order₂ meshFine O {z}
        (A_tight⁻¹ • chartTensorField ((live).chart a) (mixedFourthZeroTensor live U V Z).val)
        ((rate.coefficient : ℝ) * site.amplitude ^ τ) := by
  intro e τ meshFine rate L_A A_tight
  obtain ⟨O, op, hit, target, raw⟩ :=
    fourth_zero_tensor_tight_raw_fine_jet_of_windows (q := q) j β basis site phase wave r m₀ rawRates
      K U V Z a z hz velU velV velZ
  have hτ : 0 ≤ τ := add_nonneg (parₛ K).beta_pos.le (parₛ K).eta_pos.le
  refine ⟨O, op, hit, target, raw.increase ?_⟩
  apply mul_le_mul_of_nonneg_left _ rate.coefficient.property
  exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [hτ])

/-- Pointwise tight-normalized **coarse-width** `ForcingJet` at `A_tight = δ^(-3) * h^(-2 * L_A * τ)`
from fine-width velocity windows: `(order 2) * P.β ≤ P.η` leaves a full `h ^ (P.β + P.η)` factor. -/
theorem fourth_zero_tensor_tight_forcingJet_at_coarse_of_windows
    (K : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight Reg n M)
    (a : «ι») (z : X) (hz : z ∈ site.obs a)
    (velU : (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 0) ((parₛ K).β + (parₛ K).η) 0 z)
    (velV : (live).observedVelocityWindow V a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 1) ((parₛ K).β + (parₛ K).η) 1 z)
    (velZ : (live).observedVelocityWindow Z a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 2) ((parₛ K).β + (parₛ K).η) 2 z) :
    let e := blockExponent r
    let τ := (parₛ K).β + (parₛ K).η
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let rate := quarticGramSeedRate order₂ ((bookₛ K).2 0) ((bookₛ K).2 1) ((bookₛ K).2 2) 2
    let L_A := splitFourthTightLoss rate
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((live).chart a).target ∧
      ForcingJet order₂ coarse O {z}
        (A_tight⁻¹ • chartTensorField ((live).chart a) (mixedFourthZeroTensor live U V Z).val)
        ((rate.coefficient : ℝ) * site.amplitude ^ τ) := by
  intro e τ coarse rate L_A A_tight
  obtain ⟨O, op, hit, target, raw⟩ :=
    fourth_zero_tensor_tight_raw_fine_jet_of_windows (q := q) j β basis site phase wave r m₀ rawRates
      K U V Z a z hz velU velV velZ
  have hres := history_priced_reserve (κ := Reg) (q := q)
    j β basis site.atlas winₛ r m₀ rawRates K
  have hord : (order₂ : ℝ) * (parₛ K).β ≤ (parₛ K).η := by
    have hcast : (order₂ : ℝ) ≤ ((quarticFeedbackBase m₀ depthₛ 0 + 3 : ℕ) : ℝ) := by
      exact_mod_cast split_fourth_order_le_base0_add_three m₀ depthₛ
    exact (mul_le_mul_of_nonneg_right hcast (parₛ K).beta_pos.le).trans hres.2
  have lifted := raw.change_width (v := coarse) le_rfl Subset.rfl Subset.rfl
  refine ⟨O, op, hit, target, lifted.increase ?_⟩
  have hmax : max (1 : ℝ) ((coarse : ℝ) / Real.sqrt (site.amplitude ^ (e + 2 * (parₛ K).β))) =
      site.amplitude ^ (-(parₛ K).β) :=
    max_one_coarse_div_fine site.positive site.small (parₛ K).beta_pos.le
  change (max (1 : ℝ) ((coarse : ℝ) / Real.sqrt (site.amplitude ^ (e + 2 * (parₛ K).β)))) ^ order₂ * _ ≤ _
  rw [hmax]
  exact tight_fourth_width_change_bound site.positive site.small rate.coefficient.property
    (parₛ K).beta_pos.le hord

/-- Global tight-normalized `PhysicalBand.Priced` certificates at BOTH `coarse` and `meshFine`
(and both signs `±A_tight⁻¹ • T`) directly from fine-width velocity windows. -/
theorem fourth_zero_tensor_tight_priced_of_windows
    (K : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight Reg n M)
    (velU : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 0) ((parₛ K).β + (parₛ K).η) 0 z)
    (velV : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow V a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 1) ((parₛ K).β + (parₛ K).η) 1 z)
    (velZ : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow Z a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ K).2 2) ((parₛ K).β + (parₛ K).η) 2 z) :
    let e := blockExponent r
    let τ := (parₛ K).β + (parₛ K).η
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (e + 2 * (parₛ K).β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let rate := quarticGramSeedRate order₂ ((bookₛ K).2 0) ((bookₛ K).2 1) ((bookₛ K).2 2) 2
    let L_A := splitFourthTightLoss rate
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let price := (rate.coefficient : ℝ) * site.amplitude ^ τ
    let T := mixedFourthZeroTensor live U V Z
    PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ coarse price ∧
    PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ coarse price ∧
    PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ meshFine price ∧
    PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ meshFine price := by
  intro e τ coarse meshFine rate L_A A_tight price T
  have hprice : 0 ≤ price :=
    mul_nonneg rate.coefficient.property (Real.rpow_nonneg site.positive.le _)
  have hcoarse := priced_of_pointwise_fourth_jets site phase wave U V Z order₂ coarse A_tight price hprice
    (fun a z hz ↦ fourth_zero_tensor_tight_forcingJet_at_coarse_of_windows (q := q)
      j β basis site phase wave r m₀ rawRates K U V Z a z hz (velU a z hz) (velV a z hz) (velZ a z hz))
  have hfine := priced_of_pointwise_fourth_jets site phase wave U V Z order₂ meshFine A_tight price hprice
    (fun a z hz ↦ fourth_zero_tensor_tight_forcingJet_at_fine_of_windows (q := q)
      j β basis site phase wave r m₀ rawRates K U V Z a z hz (velU a z hz) (velV a z hz) (velZ a z hz))
  exact ⟨hcoarse.1, hcoarse.2, hfine.1, hfine.2⟩

end WindowFourthTensor

/-! ## Section 4: Direct `RegisteredSplitStage` (`A₀, A₁`) → same-state normalized fourth tensor -/

section SplitStageFourthTensor

variable {«ι» Cut₀ Cut₁ M : Type*} {S : Type} {n q : ℕ}
  [DecidableEq Cut₀] [Fintype Cut₀] [DecidableEq Cut₁] [Fintype Cut₁]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Reg «ι» n M)
  (phase : Reg → M → ℝ) (wave : Reg → ℝ)
  (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "live" => site.withMaterialPhases phase wave
local notation "winₛ" => (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "depthₛ" => nativeGridFeedbackDepth n r
local notation "order₂" => quarticFeedbackSourceOrder m₀ depthₛ 2
local notation "ratesₛ" => (fun t : Fin 3 ↦ (rawRates t).buffered)
local notation "cutsₛ" => nativeGridCountRate «ι» n
local notation:max "pricesₛ" K:arg =>
  (NativeGridSeedCosts.physicalAtlasPrices K site.atlas site.window site.closed site.inside r m₀)
local notation:max "bookₛ" K:arg =>
  (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesₛ K) cutsₛ)
local notation:max "parₛ" K:arg =>
  (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas winₛ r m₀ rawRates K)

/-- Helper: extract the three synchronized `observedVelocityWindow`s on the final book `last`
from actual stage-0 (`A₀`) and stage-1 (`A₁`) `RegisteredSplitStage`s and their fine + harmonic
receipts. -/
private theorem split_stages_velocity_windows_on_last
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss =
      cost.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss)
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hgrowth₁ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover live U)
    (charged : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * ((parₛ cost).β + (parₛ cost).η))
    (width : site.exponent = blockExponent r + 2 * (parₛ cost).β)
    (velU : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ cost).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ cost).2 0) ((parₛ cost).β + (parₛ cost).η) 0 z)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U U U 0 Cut₀)
    (fine₀ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A₀)
    (rooms₀ : roomPaletteBound site phase wave A₀.spectrum cover)
    (overlap₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₀ : «ι» → X) (mesh₀ : Pos) (idx₀ : Cut₀ → Fin n → ℤ)
    (unique₀ : Injective (fun c ↦ (A₀.spectrum.origin c, idx₀ c)))
    (sourceBody₀ : ∀ c, A₀.spectrum.body c =
      site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c))
    (harm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave
      r m₀ rawRates cost A₀ origin₀ mesh₀ idx₀ fixed₀ growth₀)
    (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      U A₀.output U 1 Cut₁)
    (fine₁ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀) A₁)
    (rooms₁ : roomPaletteBound site phase wave A₁.spectrum cover)
    (overlap₁ : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₁ : «ι» → X) (mesh₁ : Pos) (idx₁ : Cut₁ → Fin n → ℤ)
    (unique₁ : Injective (fun c ↦ (A₁.spectrum.origin c, idx₁ c)))
    (sourceBody₁ : ∀ c, A₁.spectrum.body c =
      site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c))
    (harm₁ : HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave
      r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      A₁ origin₁ mesh₁ idx₁ fixed₁ growth₁) :
    let last := splitHarmonicLastBook (q := q) j β basis site.atlas winₛ r m₀ rawRates
      cost fixed₀ growth₀ fixed₁ growth₁
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ last).β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    parₛ last = parₛ cost ∧
    site.exponent = blockExponent r + 2 * (parₛ last).β ∧
    (∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a order₂ meshFine ((bookₛ last).2 0)
        ((parₛ last).β + (parₛ last).η) 0 z) ∧
    (∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow A₀.output a order₂ meshFine ((bookₛ last).2 1)
        ((parₛ last).β + (parₛ last).η) 1 z) ∧
    (∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow A₁.output a order₂ meshFine ((bookₛ last).2 2)
        ((parₛ last).β + (parₛ last).η) 2 z) := by
  intro last meshFine
  let middle := splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀
  have hup₀ := splitHarmonic_book_upgrade (q := q) j β basis site.atlas winₛ r m₀ rawRates cost
    zero initial reserve 0 fixed₀ growth₀ hgrowth₀
  have hparMid : parₛ middle = parₛ cost := hup₀.1
  have hup₁ := splitHarmonic_book_upgrade (q := q) j β basis site.atlas winₛ r m₀ rawRates middle
    hup₀.2.2.2.1 hup₀.2.2.2.2.1 hup₀.2.2.2.2.2 1 fixed₁ growth₁ hgrowth₁
  have hparLastMid : parₛ last = parₛ middle := hup₁.1
  have hparLast : parₛ last = parₛ cost := hparLastMid.trans hparMid
  have hwidthMid : site.exponent = blockExponent r + 2 * (parₛ middle).β := by
    rw [hparMid]; exact width
  have hwidthLast : site.exponent = blockExponent r + 2 * (parₛ last).β := by
    rw [hparLast]; exact width
  have hlossMid : (cover.loss : ℝ) ≤ (middle.primaryCount.loss : ℝ) * ((parₛ middle).β + (parₛ middle).η) := by
    change (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * ((parₛ middle).β + (parₛ middle).η)
    rw [hparMid]; exact loss
  have hread₀ := history_fine_return_read (q := q) (t := (0 : Fin 2))
    j β basis site phase wave r m₀ rawRates cost A₀
    fine₀ cover rooms₀ overlap₀ charged loss origin₀ mesh₀ idx₀ unique₀ sourceBody₀ width fixed₀ growth₀ harm₀
  have hread₁ := history_fine_return_read (q := q) (t := (1 : Fin 2))
    j β basis site phase wave r m₀ rawRates middle A₁
    fine₁ cover rooms₁ overlap₁ charged hlossMid origin₁ mesh₁ idx₁ unique₁ sourceBody₁ hwidthMid fixed₁ growth₁ harm₁
  have hbook0 : (bookₛ last).2 0 = (bookₛ cost).2 0 :=
    (hup₁.2.1 0 (by decide)).trans (hup₀.2.1 0 (by decide))
  have hbook1 : (bookₛ last).2 1 =
      (cost.mean 0).plus ((ForcingSeedRate.fixed ((pricesₛ cost).chart 0)).times
        (((splitHarmonicCount site.atlas winₛ r m₀ cost).times
          (splitHarmonicRate (q := q) j β basis site.atlas winₛ r m₀ rawRates cost 0 fixed₀ growth₀)).plus
          (mixedActiveSeedRate ((0 : Fin 2).val + 2) (pricesₛ cost).primaryCount (ForcingSeedRate.fixed cutsₛ)
            (((bookₛ cost).1 (0 : Fin 2).castSucc).positiveRate.times
              (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M)
                j β basis (ratesₛ (0 : Fin 2).castSucc) (quarticFeedbackBase m₀ depthₛ (0 : Fin 2).castSucc) depthₛ
                ((pricesₛ cost).det (0 : Fin 2).castSucc)).2)))) :=
    (hup₁.2.1 1 (by decide)).trans hup₀.2.2.1
  have hbook2 : (bookₛ last).2 2 =
      (middle.mean 1).plus ((ForcingSeedRate.fixed ((pricesₛ middle).chart 1)).times
        (((splitHarmonicCount site.atlas winₛ r m₀ middle).times
          (splitHarmonicRate (q := q) j β basis site.atlas winₛ r m₀ rawRates middle 1 fixed₁ growth₁)).plus
          (mixedActiveSeedRate ((1 : Fin 2).val + 2) (pricesₛ middle).primaryCount (ForcingSeedRate.fixed cutsₛ)
            (((bookₛ middle).1 (1 : Fin 2).castSucc).positiveRate.times
              (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M)
                j β basis (ratesₛ (1 : Fin 2).castSucc) (quarticFeedbackBase m₀ depthₛ (1 : Fin 2).castSucc) depthₛ
                ((pricesₛ middle).det (1 : Fin 2).castSucc)).2)))) :=
    hup₁.2.2.1
  have hmeshCost : meshFine = ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ cost).β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ :=
    Subtype.ext (by dsimp only [meshFine]; rw [hparLast])
  have hmeshMid : meshFine = ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ middle).β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ :=
    Subtype.ext (by dsimp only [meshFine]; rw [hparLastMid])
  refine ⟨hparLast, hwidthLast, ?_, ?_, ?_⟩
  · intro a z hz
    rw [hbook0, hmeshCost, hparLast]
    exact velU a z hz
  · intro a z hz
    rw [hbook1, hmeshCost, hparLast]
    exact hread₀ 2 (by decide) a z hz
  · intro a z hz
    rw [hbook2, hmeshMid, hparLastMid]
    exact hread₁ 2 (by decide) a z hz

/-- **Split-stage normalized fourth-order zero-frequency tensor at `meshFine` with unit jet cost `≤ 1`**,
directly from real `RegisteredSplitStage` outputs `A₀` (on `cost`) and `A₁` (on `middle`)
under the strictly pre-state amplitude cap `splitHarmonicFourthCap`. -/
theorem split_fourth_zero_tensor_forcingJet_at_fine
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss =
      cost.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss)
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hgrowth₁ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hcap : site.amplitude ≤ (splitHarmonicFourthCap (q := q) j β basis site.atlas winₛ r m₀ rawRates
      cost fixed₀ growth₀ fixed₁ growth₁ 1 one_pos : ℝ))
    (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover live U)
    (charged : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * ((parₛ cost).β + (parₛ cost).η))
    (width : site.exponent = blockExponent r + 2 * (parₛ cost).β)
    (velU : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ cost).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ cost).2 0) ((parₛ cost).β + (parₛ cost).η) 0 z)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U U U 0 Cut₀)
    (fine₀ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A₀)
    (rooms₀ : roomPaletteBound site phase wave A₀.spectrum cover)
    (overlap₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₀ : «ι» → X) (mesh₀ : Pos) (idx₀ : Cut₀ → Fin n → ℤ)
    (unique₀ : Injective (fun c ↦ (A₀.spectrum.origin c, idx₀ c)))
    (sourceBody₀ : ∀ c, A₀.spectrum.body c =
      site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c))
    (harm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave
      r m₀ rawRates cost A₀ origin₀ mesh₀ idx₀ fixed₀ growth₀)
    (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      U A₀.output U 1 Cut₁)
    (fine₁ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀) A₁)
    (rooms₁ : roomPaletteBound site phase wave A₁.spectrum cover)
    (overlap₁ : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₁ : «ι» → X) (mesh₁ : Pos) (idx₁ : Cut₁ → Fin n → ℤ)
    (unique₁ : Injective (fun c ↦ (A₁.spectrum.origin c, idx₁ c)))
    (sourceBody₁ : ∀ c, A₁.spectrum.body c =
      site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c))
    (harm₁ : HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave
      r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      A₁ origin₁ mesh₁ idx₁ fixed₁ growth₁)
    (a : «ι») (z : X) (hz : z ∈ site.obs a) :
    let e := blockExponent r
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (e + 2 * (parₛ cost).β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let amp₀ := (site.amplitude ^ e) ^ (-3 : ℝ) * site.amplitude ^ (-(e / 32))
    let T := mixedFourthZeroTensor live U A₀.output A₁.output
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((live).chart a).target ∧
      ForcingJet order₂ meshFine O {z} (amp₀⁻¹ • chartTensorField ((live).chart a) T.val) 1 := by
  intro e meshFine amp₀ T
  let last := splitHarmonicLastBook (q := q) j β basis site.atlas winₛ r m₀ rawRates
    cost fixed₀ growth₀ fixed₁ growth₁
  obtain ⟨hpar, hwidthLast, hU, hV, hZ⟩ :=
    split_stages_velocity_windows_on_last (q := q) j β basis site phase wave r m₀ rawRates cost
      zero initial reserve fixed₀ growth₀ fixed₁ growth₁ hgrowth₀ hgrowth₁
      U cover charged loss width velU A₀ fine₀ rooms₀ overlap₀ origin₀ mesh₀ idx₀ unique₀ sourceBody₀ harm₀
      A₁ fine₁ rooms₁ overlap₁ origin₁ mesh₁ idx₁ unique₁ sourceBody₁ harm₁
  obtain ⟨O, op, hit, target, jet⟩ :=
    fourth_zero_tensor_forcingJet_at_fine_of_windows (q := q) j β basis site phase wave r m₀ rawRates
      last U A₀.output A₁.output hwidthLast a z hz (hU a z hz) (hV a z hz) (hZ a z hz)
  have hrate : quarticGramSeedRate order₂ ((bookₛ last).2 0) ((bookₛ last).2 1) ((bookₛ last).2 2) 2 =
      splitHarmonicFourthGramRate (q := q) j β basis site.atlas winₛ r m₀ rawRates
        cost fixed₀ growth₀ fixed₁ growth₁ := rfl
  have hunit : ((quarticGramSeedRate order₂ ((bookₛ last).2 0) ((bookₛ last).2 1) ((bookₛ last).2 2) 2).coefficient : ℝ) *
      site.amplitude ^ (e / 64) ≤ 1 := by
    rw [hrate]
    have hs := installedSpatialGramLimit_spec r _ 1 one_pos site.positive hcap
    simpa only [min_self] using hs
  have hmesh : meshFine = ⟨Real.sqrt (site.amplitude ^ (e + 2 * (parₛ last).β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ :=
    Subtype.ext (by rw [hpar])
  rw [hmesh]
  exact ⟨O, op, hit, target, jet.increase hunit⟩

/-- **Split-stage normalized fourth-order zero-frequency tensor at `coarse = √(h ^ blockExponent r)`
with unit jet cost `≤ 1`**, directly from real `RegisteredSplitStage` outputs `A₀` and `A₁`
under the strictly pre-state amplitude cap `splitHarmonicFourthCap`. -/
theorem split_fourth_zero_tensor_forcingJet_at_coarse
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss =
      cost.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss)
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hgrowth₁ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hcap : site.amplitude ≤ (splitHarmonicFourthCap (q := q) j β basis site.atlas winₛ r m₀ rawRates
      cost fixed₀ growth₀ fixed₁ growth₁ 1 one_pos : ℝ))
    (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover live U)
    (charged : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * ((parₛ cost).β + (parₛ cost).η))
    (width : site.exponent = blockExponent r + 2 * (parₛ cost).β)
    (velU : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ cost).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ cost).2 0) ((parₛ cost).β + (parₛ cost).η) 0 z)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U U U 0 Cut₀)
    (fine₀ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A₀)
    (rooms₀ : roomPaletteBound site phase wave A₀.spectrum cover)
    (overlap₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₀ : «ι» → X) (mesh₀ : Pos) (idx₀ : Cut₀ → Fin n → ℤ)
    (unique₀ : Injective (fun c ↦ (A₀.spectrum.origin c, idx₀ c)))
    (sourceBody₀ : ∀ c, A₀.spectrum.body c =
      site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c))
    (harm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave
      r m₀ rawRates cost A₀ origin₀ mesh₀ idx₀ fixed₀ growth₀)
    (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      U A₀.output U 1 Cut₁)
    (fine₁ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀) A₁)
    (rooms₁ : roomPaletteBound site phase wave A₁.spectrum cover)
    (overlap₁ : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₁ : «ι» → X) (mesh₁ : Pos) (idx₁ : Cut₁ → Fin n → ℤ)
    (unique₁ : Injective (fun c ↦ (A₁.spectrum.origin c, idx₁ c)))
    (sourceBody₁ : ∀ c, A₁.spectrum.body c =
      site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c))
    (harm₁ : HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave
      r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      A₁ origin₁ mesh₁ idx₁ fixed₁ growth₁)
    (a : «ι») (z : X) (hz : z ∈ site.obs a) :
    let e := blockExponent r
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let amp₀ := (site.amplitude ^ e) ^ (-3 : ℝ) * site.amplitude ^ (-(e / 32))
    let T := mixedFourthZeroTensor live U A₀.output A₁.output
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((live).chart a).target ∧
      ForcingJet order₂ coarse O {z} (amp₀⁻¹ • chartTensorField ((live).chart a) T.val) 1 := by
  intro e coarse amp₀ T
  let last := splitHarmonicLastBook (q := q) j β basis site.atlas winₛ r m₀ rawRates
    cost fixed₀ growth₀ fixed₁ growth₁
  obtain ⟨_, hwidthLast, hU, hV, hZ⟩ :=
    split_stages_velocity_windows_on_last (q := q) j β basis site phase wave r m₀ rawRates cost
      zero initial reserve fixed₀ growth₀ fixed₁ growth₁ hgrowth₀ hgrowth₁
      U cover charged loss width velU A₀ fine₀ rooms₀ overlap₀ origin₀ mesh₀ idx₀ unique₀ sourceBody₀ harm₀
      A₁ fine₁ rooms₁ overlap₁ origin₁ mesh₁ idx₁ unique₁ sourceBody₁ harm₁
  obtain ⟨O, op, hit, target, jet⟩ :=
    fourth_zero_tensor_forcingJet_at_coarse_of_windows (q := q) j β basis site phase wave r m₀ rawRates
      last U A₀.output A₁.output hwidthLast a z hz (hU a z hz) (hV a z hz) (hZ a z hz)
  have hrate : quarticGramSeedRate order₂ ((bookₛ last).2 0) ((bookₛ last).2 1) ((bookₛ last).2 2) 2 =
      splitHarmonicFourthGramRate (q := q) j β basis site.atlas winₛ r m₀ rawRates
        cost fixed₀ growth₀ fixed₁ growth₁ := rfl
  have hunit : ((quarticGramSeedRate order₂ ((bookₛ last).2 0) ((bookₛ last).2 1) ((bookₛ last).2 2) 2).coefficient : ℝ) *
      site.amplitude ^ (e / 64) ≤ 1 := by
    rw [hrate]
    have hs := installedSpatialGramLimit_spec r _ 1 one_pos site.positive hcap
    simpa only [min_self] using hs
  exact ⟨O, op, hit, target, jet.increase hunit⟩

/-- **Split-stage global regularity**: `A₀⁻¹ • chartTensorField ob (mixedFourthZeroTensor live U A₀.output A₁.output).val`
is `ContDiffOn ℝ ∞` on every maximal chart `ob`. -/
theorem split_fourth_zero_tensor_regular
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss =
      cost.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss)
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hgrowth₁ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover live U)
    (charged : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * ((parₛ cost).β + (parₛ cost).η))
    (width : site.exponent = blockExponent r + 2 * (parₛ cost).β)
    (velU : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ cost).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ cost).2 0) ((parₛ cost).β + (parₛ cost).η) 0 z)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U U U 0 Cut₀)
    (fine₀ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A₀)
    (rooms₀ : roomPaletteBound site phase wave A₀.spectrum cover)
    (overlap₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₀ : «ι» → X) (mesh₀ : Pos) (idx₀ : Cut₀ → Fin n → ℤ)
    (unique₀ : Injective (fun c ↦ (A₀.spectrum.origin c, idx₀ c)))
    (sourceBody₀ : ∀ c, A₀.spectrum.body c =
      site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c))
    (harm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave
      r m₀ rawRates cost A₀ origin₀ mesh₀ idx₀ fixed₀ growth₀)
    (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      U A₀.output U 1 Cut₁)
    (fine₁ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀) A₁)
    (rooms₁ : roomPaletteBound site phase wave A₁.spectrum cover)
    (overlap₁ : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₁ : «ι» → X) (mesh₁ : Pos) (idx₁ : Cut₁ → Fin n → ℤ)
    (unique₁ : Injective (fun c ↦ (A₁.spectrum.origin c, idx₁ c)))
    (sourceBody₁ : ∀ c, A₁.spectrum.body c =
      site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c))
    (harm₁ : HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave
      r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      A₁ origin₁ mesh₁ idx₁ fixed₁ growth₁)
    (ob : OpenPartialHomeomorph M X) (ho : ob ∈ maximalAtlas IM ∞ M) :
    let e := blockExponent r
    let amp₀ := (site.amplitude ^ e) ^ (-3 : ℝ) * site.amplitude ^ (-(e / 32))
    ContDiffOn ℝ ∞
      (amp₀⁻¹ • chartTensorField ob (mixedFourthZeroTensor live U A₀.output A₁.output).val)
      ob.target := by
  intro e amp₀
  let last := splitHarmonicLastBook (q := q) j β basis site.atlas winₛ r m₀ rawRates
    cost fixed₀ growth₀ fixed₁ growth₁
  obtain ⟨_, hwidthLast, hU, hV, hZ⟩ :=
    split_stages_velocity_windows_on_last (q := q) j β basis site phase wave r m₀ rawRates cost
      zero initial reserve fixed₀ growth₀ fixed₁ growth₁ hgrowth₀ hgrowth₁
      U cover charged loss width velU A₀ fine₀ rooms₀ overlap₀ origin₀ mesh₀ idx₀ unique₀ sourceBody₀ harm₀
      A₁ fine₁ rooms₁ overlap₁ origin₁ mesh₁ idx₁ unique₁ sourceBody₁ harm₁
  exact fourth_zero_tensor_regular_of_windows (q := q) j β basis site phase wave r m₀ rawRates
    last U A₀.output A₁.output hwidthLast hU hV hZ ob ho

/-- **Split-stage `PhysicalBand.Priced` package**: delivers unit (`≤ 1`) global `Priced`
certificates on the exact same site `site` (definitionally identical on `live`) at BOTH
`coarse = √(h ^ blockExponent r)` AND `meshFine = √(h ^ (blockExponent r + 2 * (parₛ cost).β))`,
for both `+A₀⁻¹ • T` (`PhysicalBand.renormalize T amp₀`) and `-A₀⁻¹ • T` (`negSymmetricTensor ...`),
ready for direct consumption by `PhysicalBand` / `NormalPlan` / fourth-order mean solvers. -/
theorem split_fourth_zero_tensor_priced
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss =
      cost.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss)
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hgrowth₁ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hcap : site.amplitude ≤ (splitHarmonicFourthCap (q := q) j β basis site.atlas winₛ r m₀ rawRates
      cost fixed₀ growth₀ fixed₁ growth₁ 1 one_pos : ℝ))
    (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover live U)
    (charged : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * ((parₛ cost).β + (parₛ cost).η))
    (width : site.exponent = blockExponent r + 2 * (parₛ cost).β)
    (velU : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ cost).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ cost).2 0) ((parₛ cost).β + (parₛ cost).η) 0 z)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U U U 0 Cut₀)
    (fine₀ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A₀)
    (rooms₀ : roomPaletteBound site phase wave A₀.spectrum cover)
    (overlap₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₀ : «ι» → X) (mesh₀ : Pos) (idx₀ : Cut₀ → Fin n → ℤ)
    (unique₀ : Injective (fun c ↦ (A₀.spectrum.origin c, idx₀ c)))
    (sourceBody₀ : ∀ c, A₀.spectrum.body c =
      site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c))
    (harm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave
      r m₀ rawRates cost A₀ origin₀ mesh₀ idx₀ fixed₀ growth₀)
    (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      U A₀.output U 1 Cut₁)
    (fine₁ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀) A₁)
    (rooms₁ : roomPaletteBound site phase wave A₁.spectrum cover)
    (overlap₁ : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₁ : «ι» → X) (mesh₁ : Pos) (idx₁ : Cut₁ → Fin n → ℤ)
    (unique₁ : Injective (fun c ↦ (A₁.spectrum.origin c, idx₁ c)))
    (sourceBody₁ : ∀ c, A₁.spectrum.body c =
      site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c))
    (harm₁ : HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave
      r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      A₁ origin₁ mesh₁ idx₁ fixed₁ growth₁) :
    let e := blockExponent r
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (e + 2 * (parₛ cost).β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let amp₀ := (site.amplitude ^ e) ^ (-3 : ℝ) * site.amplitude ^ (-(e / 32))
    let T := mixedFourthZeroTensor live U A₀.output A₁.output
    PhysicalBand.Priced site (PhysicalBand.renormalize T amp₀) order₂ coarse 1 ∧
    PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T amp₀)) order₂ coarse 1 ∧
    PhysicalBand.Priced site (PhysicalBand.renormalize T amp₀) order₂ meshFine 1 ∧
    PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T amp₀)) order₂ meshFine 1 := by
  intro e coarse meshFine amp₀ T
  have hcoarse := priced_of_pointwise_fourth_jets site phase wave U A₀.output A₁.output
    order₂ coarse amp₀ 1 zero_le_one
    (split_fourth_zero_tensor_forcingJet_at_coarse (q := q) j β basis site phase wave r m₀ rawRates cost
      zero initial reserve fixed₀ growth₀ fixed₁ growth₁ hgrowth₀ hgrowth₁ hcap
      U cover charged loss width velU A₀ fine₀ rooms₀ overlap₀ origin₀ mesh₀ idx₀ unique₀ sourceBody₀ harm₀
      A₁ fine₁ rooms₁ overlap₁ origin₁ mesh₁ idx₁ unique₁ sourceBody₁ harm₁)
  have hfine := priced_of_pointwise_fourth_jets site phase wave U A₀.output A₁.output
    order₂ meshFine amp₀ 1 zero_le_one
    (split_fourth_zero_tensor_forcingJet_at_fine (q := q) j β basis site phase wave r m₀ rawRates cost
      zero initial reserve fixed₀ growth₀ fixed₁ growth₁ hgrowth₀ hgrowth₁ hcap
      U cover charged loss width velU A₀ fine₀ rooms₀ overlap₀ origin₀ mesh₀ idx₀ unique₀ sourceBody₀ harm₀
      A₁ fine₁ rooms₁ overlap₁ origin₁ mesh₁ idx₁ unique₁ sourceBody₁ harm₁)
  exact ⟨hcoarse.1, hcoarse.2, hfine.1, hfine.2⟩

/-- **Tight-normalized split-stage fourth-order zero-frequency tensor at `coarse` width** with
unit jet cost `≤ 1`: uses `A_tight = site.δ ^ (-3) * site.amplitude ^ (-2 * L_A * τ)` where
`L_A = rate.loss / 2 + 1` (so `√A_tight = δ^(-3/2) * h^(-L_A * τ)` promotes directly into
slot 1 of `prepaidGridBook` for Stage-2 cross-response assembly). -/
theorem split_fourth_zero_tensor_tight_forcingJet_at_coarse
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss =
      cost.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss)
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hgrowth₁ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hcapTight : site.amplitude ≤ (splitHarmonicFourthTightCap (q := q) j β basis site.atlas winₛ r m₀ rawRates
      cost fixed₀ growth₀ fixed₁ growth₁ 1 one_pos : ℝ))
    (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover live U)
    (charged : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * ((parₛ cost).β + (parₛ cost).η))
    (width : site.exponent = blockExponent r + 2 * (parₛ cost).β)
    (velU : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ cost).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ cost).2 0) ((parₛ cost).β + (parₛ cost).η) 0 z)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U U U 0 Cut₀)
    (fine₀ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A₀)
    (rooms₀ : roomPaletteBound site phase wave A₀.spectrum cover)
    (overlap₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₀ : «ι» → X) (mesh₀ : Pos) (idx₀ : Cut₀ → Fin n → ℤ)
    (unique₀ : Injective (fun c ↦ (A₀.spectrum.origin c, idx₀ c)))
    (sourceBody₀ : ∀ c, A₀.spectrum.body c =
      site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c))
    (harm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave
      r m₀ rawRates cost A₀ origin₀ mesh₀ idx₀ fixed₀ growth₀)
    (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      U A₀.output U 1 Cut₁)
    (fine₁ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀) A₁)
    (rooms₁ : roomPaletteBound site phase wave A₁.spectrum cover)
    (overlap₁ : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₁ : «ι» → X) (mesh₁ : Pos) (idx₁ : Cut₁ → Fin n → ℤ)
    (unique₁ : Injective (fun c ↦ (A₁.spectrum.origin c, idx₁ c)))
    (sourceBody₁ : ∀ c, A₁.spectrum.body c =
      site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c))
    (harm₁ : HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave
      r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      A₁ origin₁ mesh₁ idx₁ fixed₁ growth₁)
    (a : «ι») (z : X) (hz : z ∈ site.obs a) :
    let e := blockExponent r
    let τ := (parₛ cost).β + (parₛ cost).η
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let rate := splitHarmonicFourthGramRate (q := q) j β basis site.atlas winₛ r m₀ rawRates
      cost fixed₀ growth₀ fixed₁ growth₁
    let L_A := splitFourthTightLoss rate
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let T := mixedFourthZeroTensor live U A₀.output A₁.output
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((live).chart a).target ∧
      ForcingJet order₂ coarse O {z} (A_tight⁻¹ • chartTensorField ((live).chart a) T.val) 1 := by
  intro e τ coarse rate L_A A_tight T
  let last := splitHarmonicLastBook (q := q) j β basis site.atlas winₛ r m₀ rawRates
    cost fixed₀ growth₀ fixed₁ growth₁
  obtain ⟨hpar, _, hU, hV, hZ⟩ :=
    split_stages_velocity_windows_on_last (q := q) j β basis site phase wave r m₀ rawRates cost
      zero initial reserve fixed₀ growth₀ fixed₁ growth₁ hgrowth₀ hgrowth₁
      U cover charged loss width velU A₀ fine₀ rooms₀ overlap₀ origin₀ mesh₀ idx₀ unique₀ sourceBody₀ harm₀
      A₁ fine₁ rooms₁ overlap₁ origin₁ mesh₁ idx₁ unique₁ sourceBody₁ harm₁
  obtain ⟨O, op, hit, target, jet⟩ :=
    fourth_zero_tensor_tight_forcingJet_at_coarse_of_windows (q := q) j β basis site phase wave r m₀ rawRates
      last U A₀.output A₁.output a z hz (hU a z hz) (hV a z hz) (hZ a z hz)
  have hrate : quarticGramSeedRate order₂ ((bookₛ last).2 0) ((bookₛ last).2 1) ((bookₛ last).2 2) 2 =
      rate := rfl
  have hunit : ((quarticGramSeedRate order₂ ((bookₛ last).2 0) ((bookₛ last).2 1) ((bookₛ last).2 2) 2).coefficient : ℝ) *
      site.amplitude ^ ((parₛ last).β + (parₛ last).η) ≤ 1 := by
    rw [hrate, hpar]
    have hs := splitFourthTightCap_spec (q := q) j β basis site.atlas winₛ r m₀ rawRates cost
      (splitHarmonicExtra (q := q) j β basis site.atlas winₛ r m₀ rawRates cost 0 fixed₀ growth₀)
      (splitHarmonicExtra (q := q) j β basis site.atlas winₛ r m₀ rawRates
        (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
        1 fixed₁ growth₁)
      1 one_pos site.positive hcapTight
    exact hs.trans (min_le_left 1 1)
  have hjet := jet.increase hunit
  have hAt : site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * ((splitFourthTightLoss
      (quarticGramSeedRate order₂ ((bookₛ last).2 0) ((bookₛ last).2 1) ((bookₛ last).2 2) 2) : ℝ≥0) : ℝ) *
      ((parₛ last).β + (parₛ last).η)) = A_tight := by
    dsimp only [A_tight, τ]
    rw [hrate, hpar]
  rw [hAt] at hjet
  exact ⟨O, op, hit, target, hjet⟩

/-- **Tight-normalized split-stage fourth-order zero-frequency tensor at `meshFine` width** with
unit jet cost `≤ 1` under `splitHarmonicFourthTightCap`. -/
theorem split_fourth_zero_tensor_tight_forcingJet_at_fine
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss =
      cost.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss)
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hgrowth₁ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hcapTight : site.amplitude ≤ (splitHarmonicFourthTightCap (q := q) j β basis site.atlas winₛ r m₀ rawRates
      cost fixed₀ growth₀ fixed₁ growth₁ 1 one_pos : ℝ))
    (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover live U)
    (charged : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * ((parₛ cost).β + (parₛ cost).η))
    (width : site.exponent = blockExponent r + 2 * (parₛ cost).β)
    (velU : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ cost).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ cost).2 0) ((parₛ cost).β + (parₛ cost).η) 0 z)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U U U 0 Cut₀)
    (fine₀ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A₀)
    (rooms₀ : roomPaletteBound site phase wave A₀.spectrum cover)
    (overlap₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₀ : «ι» → X) (mesh₀ : Pos) (idx₀ : Cut₀ → Fin n → ℤ)
    (unique₀ : Injective (fun c ↦ (A₀.spectrum.origin c, idx₀ c)))
    (sourceBody₀ : ∀ c, A₀.spectrum.body c =
      site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c))
    (harm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave
      r m₀ rawRates cost A₀ origin₀ mesh₀ idx₀ fixed₀ growth₀)
    (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      U A₀.output U 1 Cut₁)
    (fine₁ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀) A₁)
    (rooms₁ : roomPaletteBound site phase wave A₁.spectrum cover)
    (overlap₁ : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₁ : «ι» → X) (mesh₁ : Pos) (idx₁ : Cut₁ → Fin n → ℤ)
    (unique₁ : Injective (fun c ↦ (A₁.spectrum.origin c, idx₁ c)))
    (sourceBody₁ : ∀ c, A₁.spectrum.body c =
      site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c))
    (harm₁ : HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave
      r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      A₁ origin₁ mesh₁ idx₁ fixed₁ growth₁)
    (a : «ι») (z : X) (hz : z ∈ site.obs a) :
    let e := blockExponent r
    let τ := (parₛ cost).β + (parₛ cost).η
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (e + 2 * (parₛ cost).β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let rate := splitHarmonicFourthGramRate (q := q) j β basis site.atlas winₛ r m₀ rawRates
      cost fixed₀ growth₀ fixed₁ growth₁
    let L_A := splitFourthTightLoss rate
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let T := mixedFourthZeroTensor live U A₀.output A₁.output
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((live).chart a).target ∧
      ForcingJet order₂ meshFine O {z} (A_tight⁻¹ • chartTensorField ((live).chart a) T.val) 1 := by
  intro e τ meshFine rate L_A A_tight T
  let last := splitHarmonicLastBook (q := q) j β basis site.atlas winₛ r m₀ rawRates
    cost fixed₀ growth₀ fixed₁ growth₁
  obtain ⟨hpar, _, hU, hV, hZ⟩ :=
    split_stages_velocity_windows_on_last (q := q) j β basis site phase wave r m₀ rawRates cost
      zero initial reserve fixed₀ growth₀ fixed₁ growth₁ hgrowth₀ hgrowth₁
      U cover charged loss width velU A₀ fine₀ rooms₀ overlap₀ origin₀ mesh₀ idx₀ unique₀ sourceBody₀ harm₀
      A₁ fine₁ rooms₁ overlap₁ origin₁ mesh₁ idx₁ unique₁ sourceBody₁ harm₁
  obtain ⟨O, op, hit, target, jet⟩ :=
    fourth_zero_tensor_tight_forcingJet_at_fine_of_windows (q := q) j β basis site phase wave r m₀ rawRates
      last U A₀.output A₁.output a z hz (hU a z hz) (hV a z hz) (hZ a z hz)
  have hrate : quarticGramSeedRate order₂ ((bookₛ last).2 0) ((bookₛ last).2 1) ((bookₛ last).2 2) 2 =
      rate := rfl
  have hunit : ((quarticGramSeedRate order₂ ((bookₛ last).2 0) ((bookₛ last).2 1) ((bookₛ last).2 2) 2).coefficient : ℝ) *
      site.amplitude ^ ((parₛ last).β + (parₛ last).η) ≤ 1 := by
    rw [hrate, hpar]
    have hs := splitFourthTightCap_spec (q := q) j β basis site.atlas winₛ r m₀ rawRates cost
      (splitHarmonicExtra (q := q) j β basis site.atlas winₛ r m₀ rawRates cost 0 fixed₀ growth₀)
      (splitHarmonicExtra (q := q) j β basis site.atlas winₛ r m₀ rawRates
        (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
        1 fixed₁ growth₁)
      1 one_pos site.positive hcapTight
    exact hs.trans (min_le_left 1 1)
  have hjet := jet.increase hunit
  have hAt : site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * ((splitFourthTightLoss
      (quarticGramSeedRate order₂ ((bookₛ last).2 0) ((bookₛ last).2 1) ((bookₛ last).2 2) 2) : ℝ≥0) : ℝ) *
      ((parₛ last).β + (parₛ last).η)) = A_tight := by
    dsimp only [A_tight, τ]
    rw [hrate, hpar]
  have hmesh : meshFine = ⟨Real.sqrt (site.amplitude ^ (e + 2 * (parₛ last).β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ :=
    Subtype.ext (by dsimp only [meshFine]; rw [hpar])
  rw [hAt] at hjet
  rw [hmesh]
  exact ⟨O, op, hit, target, hjet⟩

/-- **Tight-normalized split-stage `PhysicalBand.Priced` package**: delivers unit (`≤ 1`) global
`Priced` certificates at `A_tight = site.δ ^ (-3) * site.amplitude ^ (-2 * L_A * τ)` (with
`L_A = rate.loss / 2 + 1`) at BOTH `coarse` and `meshFine`, for both `±A_tight⁻¹ • T`, directly
consumable by Subagent #2's `observedVelocityWindow_scale_promote` two-scale assembly. -/
theorem split_fourth_zero_tensor_tight_priced
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss =
      cost.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss)
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hgrowth₁ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hcapTight : site.amplitude ≤ (splitHarmonicFourthTightCap (q := q) j β basis site.atlas winₛ r m₀ rawRates
      cost fixed₀ growth₀ fixed₁ growth₁ 1 one_pos : ℝ))
    (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover live U)
    (charged : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * ((parₛ cost).β + (parₛ cost).η))
    (width : site.exponent = blockExponent r + 2 * (parₛ cost).β)
    (velU : ∀ a z, z ∈ site.obs a → (live).observedVelocityWindow U a order₂
      ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ cost).β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ((bookₛ cost).2 0) ((parₛ cost).β + (parₛ cost).η) 0 z)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U U U 0 Cut₀)
    (fine₀ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A₀)
    (rooms₀ : roomPaletteBound site phase wave A₀.spectrum cover)
    (overlap₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₀ : «ι» → X) (mesh₀ : Pos) (idx₀ : Cut₀ → Fin n → ℤ)
    (unique₀ : Injective (fun c ↦ (A₀.spectrum.origin c, idx₀ c)))
    (sourceBody₀ : ∀ c, A₀.spectrum.body c =
      site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c))
    (harm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave
      r m₀ rawRates cost A₀ origin₀ mesh₀ idx₀ fixed₀ growth₀)
    (A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      U A₀.output U 1 Cut₁)
    (fine₁ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀) A₁)
    (rooms₁ : roomPaletteBound site phase wave A₁.spectrum cover)
    (overlap₁ : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin₁ : «ι» → X) (mesh₁ : Pos) (idx₁ : Cut₁ → Fin n → ℤ)
    (unique₁ : Injective (fun c ↦ (A₁.spectrum.origin c, idx₁ c)))
    (sourceBody₁ : ∀ c, A₁.spectrum.body c =
      site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c))
    (harm₁ : HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave
      r m₀ rawRates
      (splitHarmonicMiddleBook (q := q) j β basis site.atlas winₛ r m₀ rawRates cost fixed₀ growth₀)
      A₁ origin₁ mesh₁ idx₁ fixed₁ growth₁) :
    let e := blockExponent r
    let τ := (parₛ cost).β + (parₛ cost).η
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (e + 2 * (parₛ cost).β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let rate := splitHarmonicFourthGramRate (q := q) j β basis site.atlas winₛ r m₀ rawRates
      cost fixed₀ growth₀ fixed₁ growth₁
    let L_A := splitFourthTightLoss rate
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let T := mixedFourthZeroTensor live U A₀.output A₁.output
    PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ coarse 1 ∧
    PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ coarse 1 ∧
    PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ meshFine 1 ∧
    PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ meshFine 1 := by
  intro e τ coarse meshFine rate L_A A_tight T
  have hcoarse := priced_of_pointwise_fourth_jets site phase wave U A₀.output A₁.output
    order₂ coarse A_tight 1 zero_le_one
    (split_fourth_zero_tensor_tight_forcingJet_at_coarse (q := q) j β basis site phase wave r m₀ rawRates cost
      zero initial reserve fixed₀ growth₀ fixed₁ growth₁ hgrowth₀ hgrowth₁ hcapTight
      U cover charged loss width velU A₀ fine₀ rooms₀ overlap₀ origin₀ mesh₀ idx₀ unique₀ sourceBody₀ harm₀
      A₁ fine₁ rooms₁ overlap₁ origin₁ mesh₁ idx₁ unique₁ sourceBody₁ harm₁)
  have hfine := priced_of_pointwise_fourth_jets site phase wave U A₀.output A₁.output
    order₂ meshFine A_tight 1 zero_le_one
    (split_fourth_zero_tensor_tight_forcingJet_at_fine (q := q) j β basis site phase wave r m₀ rawRates cost
      zero initial reserve fixed₀ growth₀ fixed₁ growth₁ hgrowth₀ hgrowth₁ hcapTight
      U cover charged loss width velU A₀ fine₀ rooms₀ overlap₀ origin₀ mesh₀ idx₀ unique₀ sourceBody₀ harm₀
      A₁ fine₁ rooms₁ overlap₁ origin₁ mesh₁ idx₁ unique₁ sourceBody₁ harm₁)
  exact ⟨hcoarse.1, hcoarse.2, hfine.1, hfine.2⟩

end SplitStageFourthTensor

/-! ## Section 5: Unified `SpatialGridPriceBook` (`SamplingEntry`) ↔ split-stage fourth-order budget seam -/

section SpatialTariffSeam

variable {Test idx M : Type*} {S : Type} {n q : ℕ}
  [Fintype Test] [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag)
  (collar : MaterialPhaseCollar ag geometry.window)

/-- The exact harmonic-upgraded fourth-order Gram rate evaluated on a `SpatialGridPriceBook`
at stage `r`, using the same `MaterialGridKernelCosts.rates basis (plan.inverse r i)` and
`samplingGrade r` as `samplingAt` and `fourthAt`. -/
def splitFourthAt (plan : SpatialGridPriceBook) (r : ℕ)
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0) : ForcingSeedRate :=
  let rates := fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
  splitHarmonicFourthGramRate (q := q) j β basis ag geometry r (samplingGrade r)
    rates (plan.seed r) fixed₀ growth₀ fixed₁ growth₁

theorem AgreesAt.splitFourthAt {a b : SpatialGridPriceBook} {r : ℕ}
    (agree : a.AgreesAt b r) (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0) :
    splitFourthAt (q := q) j β basis ag geometry a r fixed₀ growth₀ fixed₁ growth₁ =
      splitFourthAt (q := q) j β basis ag geometry b r fixed₀ growth₀ fixed₁ growth₁ := by
  unfold Neon2SplitFourthTensor.splitFourthAt
  rw [agree.2.2.1, agree.2.2.2.2]

/-- Strengthened `SamplingEntry` that simultaneously guarantees all original `SpatialSamplingTariff`
bounds AND pays the harmonic-upgraded split-stage fourth-order Gram coefficient at BOTH the
standard (`e / 64`) and tight (`P.β + P.η`) exponents for every amplitude `0 < h ≤ fundedCap`. -/
def SplitSamplingEntry (orders : ℕ → SamplingOrders) (loss : ℕ → SamplingLosses Test)
    (price : ℕ → SamplingPrices Test) (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos)
    (fixed₀ growth₀ fixed₁ growth₁ : ℕ → ℝ≥0)
    (r : ℕ) (plan : SpatialGridPriceBook) : Prop :=
  SamplingEntry (q := q) j β basis ag geometry collar orders loss price minimum raw metric r plan ∧
  ∀ h : ℝ, 0 < h → h ≤ fundedCap (q := q) j β basis ag geometry collar plan r →
    let rate := splitFourthAt (q := q) j β basis ag geometry plan r
      (fixed₀ r) (growth₀ r) (fixed₁ r) (growth₁ r)
    let P := samplingAt (q := q) j β basis ag geometry plan r
    (rate.coefficient : ℝ) * h ^ (blockExponent r / 64) ≤ 1 ∧
    (rate.coefficient : ℝ) * h ^ (P.β + P.η) ≤ 1

theorem splitSamplingEntry_local (orders : ℕ → SamplingOrders) (loss : ℕ → SamplingLosses Test)
    (price : ℕ → SamplingPrices Test) (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos)
    (fixed₀ growth₀ fixed₁ growth₁ : ℕ → ℝ≥0) :
    LocalTariff (SplitSamplingEntry (q := q) j β basis ag geometry collar
      orders loss price minimum raw metric fixed₀ growth₀ fixed₁ growth₁) := by
  intro r a b agree ⟨hbase, hfourth⟩
  refine ⟨samplingEntry_local (q := q) j β basis ag geometry collar
    orders loss price minimum raw metric r a b agree hbase, ?_⟩
  rw [← AgreesAt.cap (q := q) j β basis ag geometry collar agree,
    ← AgreesAt.splitFourthAt (q := q) j β basis ag geometry agree,
    ← AgreesAt.parameters (q := q) j β basis ag geometry agree]
  exact hfourth

/-- **Unified pre-state budget seam**: for ANY pre-state `(loss, minimum, raw, metric)` and
ANY pre-state harmonic quote schedules `(fixed₀, growth₀, fixed₁, growth₁)`, the exact
`SamplingEntry` supply + `FirstBlockedPrefix` theorem upgrades cleanly via
`SpatialGridPriceBook.exists_funded_kernel` (increasing only `kernel.hessian`) so that
every admissible plan's `fundedCap` ALSO pays the harmonic-upgraded split-stage fourth-order
Gram rate at BOTH `e / 64` (standard `A₀`) and `P.β + P.η` (tight `A_tight`). -/
theorem exists_prepaid_split_sampling_prefix
    (loss : ℕ → SamplingLosses Test) (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos)
    (fixed₀ growth₀ fixed₁ growth₁ : ℕ → ℝ≥0) :
    ∃ orders : ℕ → SamplingOrders, ∀ price : ℕ → SamplingPrices Test,
      let eligible := SplitSamplingEntry (q := q) j β basis ag geometry collar
        orders loss price minimum raw metric fixed₀ growth₀ fixed₁ growth₁
      (∀ (k : ℕ → ℕ), (∀ r, minimum r ≤ (k r : ℝ)) →
        ∃ kernel : ℕ → Fin 3 → MaterialGridKernelCosts,
          ∀ r, eligible r (samplingPlan ag geometry loss
            (fun i ↦ (price i).reserve n i (k i) (raw i) metric) kernel)) ∧
      ∀ bad : SpatialGridPriceBook → ℕ → Prop,
        (∀ plan, (∀ i, eligible i plan) → ∃ i, bad plan i) →
        FirstBlockedPrefix eligible bad := by
  obtain ⟨orders, base⟩ := SpatialGridPriceBook.exists_prepaid_sampling_prefix (q := q)
    j β basis ag geometry collar loss minimum raw metric
  refine ⟨orders, ?_⟩
  intro price eligible
  have supply (k : ℕ → ℕ) (large : ∀ r, minimum r ≤ (k r : ℝ)) :
      ∃ kernel : ℕ → Fin 3 → MaterialGridKernelCosts,
        ∀ r, eligible r (samplingPlan ag geometry loss
          (fun i ↦ (price i).reserve n i (k i) (raw i) metric) kernel) := by
    let raised := fun i ↦ (price i).reserve n i (k i) (raw i) metric
    obtain ⟨kernel₀, ok₀⟩ := (base price).1 k large
    let plan₀ := samplingPlan ag geometry loss raised kernel₀
    let limA0 (r : ℕ) : Pos :=
      installedSpatialGramLimit r
        (splitFourthAt (q := q) j β basis ag geometry plan₀ r
          (fixed₀ r) (growth₀ r) (fixed₁ r) (growth₁ r)) 1 one_pos
    let limTight (r : ℕ) : Pos :=
      splitHarmonicFourthTightCap (q := q) j β basis ag geometry r (samplingGrade r)
        (fun i ↦ MaterialGridKernelCosts.rates basis (plan₀.inverse r i)) (plan₀.seed r)
        (fixed₀ r) (growth₀ r) (fixed₁ r) (growth₁ r) 1 one_pos
    let lim (r : ℕ) : Pos :=
      ⟨min (limA0 r : ℝ) (limTight r : ℝ), lt_min (limA0 r).2 (limTight r).2⟩
    obtain ⟨kernel, hker, hcap⟩ := SpatialGridPriceBook.exists_funded_kernel (q := q)
      j β basis ag geometry collar plan₀ (fun r ↦ (lim r : ℝ)) (fun r ↦ (lim r).2)
    refine ⟨kernel, ?_⟩
    intro r
    let plan₁ := samplingPlan ag geometry loss raised kernel
    have hplanEq : plan₁ = {plan₀ with kernel := kernel} := rfl
    have hcap₁ : fundedCap (q := q) j β basis ag geometry collar plan₁ r ≤
        min (fundedCap (q := q) j β basis ag geometry collar plan₀ r) (lim r : ℝ) := by
      rw [hplanEq]; exact hcap r
    obtain ⟨k₀, hk₀, hres₀, hpk, hpf, hseed, hinv, hker₀, hcov, _, hbounds₀⟩ := ok₀ r
    refine ⟨⟨k₀, hk₀, hres₀, hpk, hpf, hseed, hinv, ?_, hcov,
      fundedCap_pos (q := q) j β basis ag geometry collar plan₁ r, ?_⟩, ?_⟩
    · intro i
      exact ⟨(hker r i).1.trans (hker₀ i).1, (hker r i).2.1.trans (hker₀ i).2.1,
        (hker₀ i).2.2.trans (hker r i).2.2⟩
    · intro h hp hle
      exact hbounds₀ h hp (hle.trans (hcap₁.trans (min_le_left _ _)))
    · intro h hp hle
      have hlim : h ≤ (lim r : ℝ) := hle.trans (hcap₁.trans (min_le_right _ _))
      have hsame : splitFourthAt (q := q) j β basis ag geometry plan₁ r
            (fixed₀ r) (growth₀ r) (fixed₁ r) (growth₁ r) =
          splitFourthAt (q := q) j β basis ag geometry plan₀ r
            (fixed₀ r) (growth₀ r) (fixed₁ r) (growth₁ r) := rfl
      have hparSame : samplingAt (q := q) j β basis ag geometry plan₁ r =
          samplingAt (q := q) j β basis ag geometry plan₀ r := rfl
      constructor
      · have hspec := installedSpatialGramLimit_spec r
          (splitFourthAt (q := q) j β basis ag geometry plan₀ r
            (fixed₀ r) (growth₀ r) (fixed₁ r) (growth₁ r)) 1 one_pos hp
          (hlim.trans (min_le_left _ _))
        change ((splitFourthAt (q := q) j β basis ag geometry plan₁ r
          (fixed₀ r) (growth₀ r) (fixed₁ r) (growth₁ r)).coefficient : ℝ) *
          h ^ (blockExponent r / 64) ≤ 1
        rw [hsame]
        simpa only [min_self] using hspec
      · have hspec := splitFourthTightCap_spec (q := q) j β basis ag geometry r (samplingGrade r)
          (fun i ↦ MaterialGridKernelCosts.rates basis (plan₀.inverse r i)) (plan₀.seed r)
          (splitHarmonicExtra (q := q) j β basis ag geometry r (samplingGrade r)
            (fun i ↦ MaterialGridKernelCosts.rates basis (plan₀.inverse r i)) (plan₀.seed r)
            0 (fixed₀ r) (growth₀ r))
          (splitHarmonicExtra (q := q) j β basis ag geometry r (samplingGrade r)
            (fun i ↦ MaterialGridKernelCosts.rates basis (plan₀.inverse r i))
            (splitHarmonicMiddleBook (q := q) j β basis ag geometry r (samplingGrade r)
              (fun i ↦ MaterialGridKernelCosts.rates basis (plan₀.inverse r i)) (plan₀.seed r)
              (fixed₀ r) (growth₀ r))
            1 (fixed₁ r) (growth₁ r))
          1 one_pos hp (hlim.trans (min_le_right _ _))
        change ((splitFourthAt (q := q) j β basis ag geometry plan₁ r
          (fixed₀ r) (growth₀ r) (fixed₁ r) (growth₁ r)).coefficient : ℝ) *
          h ^ ((samplingAt (q := q) j β basis ag geometry plan₁ r).β +
               (samplingAt (q := q) j β basis ag geometry plan₁ r).η) ≤ 1
        rw [hsame, hparSame]
        exact hspec.trans (min_le_left 1 1)
  refine ⟨supply, ?_⟩
  intro bad every
  refine funded_first_blocked_prefix eligible
    (splitSamplingEntry_local (q := q) j β basis ag geometry collar
      orders loss price minimum raw metric fixed₀ growth₀ fixed₁ growth₁) ?_ bad every
  choose k large using fun r ↦ exists_nat_ge (minimum r)
  obtain ⟨kernel, ok⟩ := supply k large
  exact fun r ↦ ⟨samplingPlan ag geometry loss
    (fun i ↦ (price i).reserve n i (k i) (raw i) metric) kernel, ok r⟩

end SpatialTariffSeam

#print axioms negSymmetricTensor
#print axioms splitFourthTightLoss
#print axioms splitFourthTightScale_sqrt
#print axioms splitFourthMiddleBook
#print axioms splitFourthLastBook
#print axioms splitFourthGramRate
#print axioms splitFourthGramRate_loss_eq
#print axioms pricedGridParameters_fourth_coarse_reserve
#print axioms splitFourthTensorCap
#print axioms splitFourthTensorCap_spec
#print axioms splitFourthTightLoss_eq
#print axioms pricedGridParameters_fourth_tight_loss_bound
#print axioms splitFourthTightCap
#print axioms splitFourthTightCap_spec
#print axioms splitHarmonicCount
#print axioms splitHarmonicRate
#print axioms splitHarmonicExtra
#print axioms splitHarmonicMiddleBook
#print axioms splitHarmonicLastBook
#print axioms splitHarmonicFourthGramRate
#print axioms splitHarmonicFourthCap
#print axioms splitHarmonicFourthTightCap
#print axioms fourth_zero_tensor_forcingJet_at_fine_of_windows
#print axioms fourth_zero_tensor_forcingJet_at_coarse_of_windows
#print axioms fourth_zero_tensor_regular_of_windows
#print axioms fourth_zero_tensor_priced_of_windows
#print axioms fourth_zero_tensor_tight_forcingJet_at_fine_of_windows
#print axioms fourth_zero_tensor_tight_forcingJet_at_coarse_of_windows
#print axioms fourth_zero_tensor_tight_priced_of_windows
#print axioms split_fourth_zero_tensor_forcingJet_at_fine
#print axioms split_fourth_zero_tensor_forcingJet_at_coarse
#print axioms split_fourth_zero_tensor_regular
#print axioms split_fourth_zero_tensor_priced
#print axioms split_fourth_zero_tensor_tight_forcingJet_at_fine
#print axioms split_fourth_zero_tensor_tight_forcingJet_at_coarse
#print axioms split_fourth_zero_tensor_tight_priced
#print axioms splitFourthAt
#print axioms AgreesAt.splitFourthAt
#print axioms SplitSamplingEntry
#print axioms splitSamplingEntry_local
#print axioms exists_prepaid_split_sampling_prefix

end CriticalEmbedding.Feedback.Neon2SplitFourthTensor
