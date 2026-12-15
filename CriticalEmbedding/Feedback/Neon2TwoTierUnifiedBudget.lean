import CriticalEmbedding.Feedback.HistoryFineReturnRead
import CriticalEmbedding.Feedback.HistoryFineReturnBudget
import CriticalEmbedding.Feedback.HistoryFineReturnGrowth
import CriticalEmbedding.Feedback.HistoryFineReturnTables
import CriticalEmbedding.Feedback.HistoryFineReturnGate
import CriticalEmbedding.Feedback.HistoryParameterReserve

/-!
# Two-Tier Unified Pre-State Budget with Exact Single-Sampling Equalization

In the two-scale fourth-order scheme `![X, Y + P, Z + R, U_4]`, the primary stage `X`,
stage-0 return `Y`, and stage-1 return `Z` generate the fourth-order zero-frequency
tensor `mixedFourthZeroTensor live X Y Z` with `ForcingJet` loss `S₂ = ((book last₁).1 2).loss`.
Normalizing by the tight amplitude `A_tight = δ^(-3) * h^(-2 * L_A * τ)` with `L_A = S₂ / 2 + 1`
yields a unit-priced tensor solved by a fresh right-register primary layer `P = √A_tight • P₀`
whose velocity window has slot-1 loss `L_P = cost₁.primary.loss + L_A`.

Because `S₂ ≥ 2 * L₁`, we necessarily have `L_P > L₁`, so `P` cannot enter slot 1 of `cost₁`
directly without raising `(mean 0).loss` to `L_P` in a second-tier book `cost₂`. Naively,
raising `(mean 0).loss` changes `pricedGridParameters`, which would change `site.exponent`
between `(X, Y, Z)` and `(P, R, U_4)`.

## Exact Resolution (Zero Modification to `origin/main`)
Given any pre-state base book `cost₁`, harmonic extras `(extra₀, extra₁)`, and auxiliary
primary velocity coefficient `C_P`:
1. Construct the second-tier books `cost₂` (for cross-response `R`) and `cost₂Final`
   (for stage-2 `U_4` with `Z + R`), and fix ONE single pre-state sampling parameter
   `sampling := pricedGridParameters ... cost₂`.
2. Construct the equalized first-tier book `cost₁Padded` by setting ONLY
   `(cost₁Padded.mean 1).loss := M₁_pad` where `M₁_pad := tot₂ - (base₁ + cost₁.primary.loss)`.
3. Prove the **exact literal equalities**:
   - `pricedGridParameters ... cost₁Padded = sampling`
   - `pricedGridParameters ... middle₁Padded = sampling`
   - `pricedGridParameters ... last₁Padded = sampling`
   - `pricedGridParameters ... cost₂ = sampling`
   - `pricedGridParameters ... cost₂Final = sampling`
   so ALL five books share ONE identical `sampling`, ONE identical `site.exponent`, and
   ONE identical `δ = h^(blockExponent r + 2 * sampling.β)` at the SAME reached state!
4. Prove that `cost₁Padded` leaves `(book.2 0)`, `(book.1 0)`, `(book middle.2 1)`, and
   `(book middle.1 1)` **literally unchanged** (zero padding on `X`, `Y`, and stage-1 source
   for `Z`!), AND for any zero-mean stage-1 `RegisteredSplitStage` `A_Z` on `middle₁Padded`
   (`A_Z.mean.count = 0`), recover `observedVelocityWindow A_Z.output` at the **unpadded**
   `((book last₁).2 2)` rate and unified `sampling`!
5. Prove all tight-amplitude reserves (`2 * L_A * τ ≤ 1 / 160`, `2 * L_A * τ ≤ e / 160`,
   `S₂ * τ + 6β + order₂ * β < e / 64`, `2 * L_A * τ - S₂ * τ - order₂ * β ≥ τ`), slot-1
   absorption of `Y`, `P`, and `Y + P`, slot-2 absorption of `Z`, `R`, and `Z + R`, and
   a single unified pre-state amplitude cap `cap : Pos` across all five books.
-/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section RateMonotonicity

/-- Componentwise order on `ForcingSeedRate` (`r₁.coefficient ≤ r₂.coefficient` and
`r₁.loss ≤ r₂.loss`) implies `r₁.value ≤ r₂.value` and transfers `Pays`. -/
theorem forcingSeedRate_value_mono {r₁ r₂ : ForcingSeedRate}
    (hC : r₁.coefficient ≤ r₂.coefficient) (hL : r₁.loss ≤ r₂.loss)
    {h δ τ : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (d : ℕ) :
    r₁.value h δ τ d ≤ r₂.value h δ τ d := by
  unfold ForcingSeedRate.value
  have hpow : h ^ (-(r₁.loss : ℝ) * τ) ≤ h ^ (-(r₂.loss : ℝ) * τ) :=
    Real.rpow_le_rpow_of_exponent_ge hh h1
      (mul_le_mul_of_nonneg_right (neg_le_neg (by exact_mod_cast hL)) hτ)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by exact_mod_cast hC) hpow (Real.rpow_nonneg hh.le _) r₂.coefficient.property)
    (Real.rpow_nonneg hδ _)

theorem forcingSeedRate_pays_mono {r₁ r₂ : ForcingSeedRate}
    (hC : r₁.coefficient ≤ r₂.coefficient) (hL : r₁.loss ≤ r₂.loss)
    {h δ τ x : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) {d : ℕ}
    (hp : r₁.Pays h δ τ d x) : r₂.Pays h δ τ d x :=
  ⟨hp.nonneg, hp.bound.trans (forcingSeedRate_value_mono hC hL hh h1 hδ hτ d)⟩

theorem observedVelocityWindow_mono_rate
    {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    {L : MixedPhysicalSite κ «ι» n M} {W : MixedPhysicalWeight κ n M}
    {i : «ι»} {N : ℕ} {ell : Pos} {r₁ r₂ : ForcingSeedRate} {τ : ℝ} {prior : ℕ} {z : CriticalEmbedding.E n}
    (hC : r₁.coefficient ≤ r₂.coefficient) (hL : r₁.loss ≤ r₂.loss) (hτ : 0 ≤ τ)
    (hw : L.observedVelocityWindow W i N ell r₁ τ prior z) :
    L.observedVelocityWindow W i N ell r₂ τ prior z := by
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays⟩ := hw
  exact ⟨O, fees, hO, hz, hsub, htab,
    forcingSeedRate_pays_mono hC hL L.positive L.small (Real.rpow_nonneg L.positive.le _) hτ hpays⟩

end RateMonotonicity

section TwoTierBooks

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

local notation "X" => CriticalEmbedding.E n
local notation "depthₛ" => nativeGridFeedbackDepth n r
local notation "ratesₛ" => (fun t : Fin 3 => (rawRates t).buffered)
local notation "cutsₛ" => nativeGridCountRate «ι» n
local notation:max "pricesₛ" K:arg =>
  (NativeGridSeedCosts.physicalAtlasPrices K atlas win.window win.closed win.inside r m₀)
local notation:max "bookₛ" K:arg =>
  (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesₛ K) cutsₛ)
local notation:max "parₛ" K:arg =>
  (pricedGridParameters (κ := Reg) (q := q) j β basis atlas win r m₀ rawRates K)

/-! ### Exact `ℝ≥0` loss decomposition of `prepaidGridBook` and `feedbackLossTotal` -/

omit [CompactSpace M] in
private lemma book_losses_exact (K : NativeGridSeedCosts) :
    let bk := bookₛ K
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
  intro bk p C g₀ g₁
  have hw0 : (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (rawRates (Fin.castSucc 0)).buffered (quarticFeedbackBase m₀ depthₛ (Fin.castSucc 0)) depthₛ
      ((pricesₛ K).det (Fin.castSucc 0))).2.loss = g₀ :=
    (prepaidGridReturn_spec (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (rawRates (Fin.castSucc 0)).buffered (quarticFeedbackBase m₀ depthₛ (Fin.castSucc 0)) depthₛ
      ((pricesₛ K).det (Fin.castSucc 0))).2
  have hw1 : (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (rawRates (Fin.castSucc 1)).buffered (quarticFeedbackBase m₀ depthₛ (Fin.castSucc 1)) depthₛ
      ((pricesₛ K).det (Fin.castSucc 1))).2.loss = g₁ :=
    (prepaidGridReturn_spec (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis (rawRates (Fin.castSucc 1)).buffered (quarticFeedbackBase m₀ depthₛ (Fin.castSucc 1)) depthₛ
      ((pricesₛ K).det (Fin.castSucc 1))).2
  have h20 : (bk.2 0).loss = p := rfl
  have h10 : (bk.1 0).loss = p + p := by
    change (0 + 0) + max (0 + p + p) (0 + p + p) = p + p
    simp
  have h21 : (bk.2 1).loss = max (K.mean 0).loss (2 * C + ((p + p) + g₀)) := by
    change max (K.mean 0).loss ((0 + ((2 : ℕ) : ℝ≥0) * C) + (0 + ((bk.1 0).loss + _))) = _
    dsimp only
    rw [h10, hw0]
    simp
  have h11 : (bk.1 1).loss = p + (bk.2 1).loss := by
    change (0 + 0) + max (max (0 + p + (bk.2 1).loss) (0 + (bk.2 1).loss + p))
      (max (0 + p + (bk.2 1).loss) (0 + (bk.2 1).loss + p)) = p + (bk.2 1).loss
    simp [add_comm ((bk.2 1).loss) p]
  have h22 : (bk.2 2).loss = max (K.mean 1).loss (3 * C + ((bk.1 1).loss + g₁)) := by
    change max (K.mean 1).loss ((0 + ((3 : ℕ) : ℝ≥0) * C) + (0 + ((bk.1 1).loss + _))) = _
    dsimp only
    rw [hw1]
    simp
  have h12 : (bk.1 2).loss = max (p + (bk.2 2).loss) ((bk.2 1).loss + (bk.2 1).loss) := by
    change (0 + 0) + max
      (max (max (0 + p + (bk.2 2).loss) (0 + (bk.2 2).loss + p)) (0 + (bk.2 1).loss + (bk.2 1).loss))
      (max (max (0 + p + (bk.2 2).loss) (0 + (bk.2 2).loss + p)) (0 + (bk.2 1).loss + (bk.2 1).loss)) = _
    simp [add_comm ((bk.2 2).loss) p]
  exact ⟨h20, h10, h21, h11, h22, h12⟩

/-- Exact `ℝ≥0` total parameter-loss inventory of a book `K`. -/
def bookTotalLossNN (K : NativeGridSeedCosts) : ℝ≥0 :=
  let bk := bookₛ K
  let C := K.primaryCount.loss
  (2 * C + (bk.1 0).loss) + (3 * C + (bk.1 1).loss) + (4 * C + (bk.1 2).loss)

omit [CompactSpace M] in
private lemma feedbackLossTotal_eq_coe_bookTotalLossNN (K : NativeGridSeedCosts) :
    feedbackLossTotal Finset.univ
      (nativeGridParameterLoss (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis r m₀ ratesₛ (pricesₛ K) cutsₛ) =
    (bookTotalLossNN (q := q) j β basis atlas win r m₀ rawRates K : ℝ) := by
  unfold feedbackLossTotal nativeGridParameterLoss bookTotalLossNN
  rw [Fin.sum_univ_three]
  have h0 : 0 ≤ ((((0 : Fin 3).val + 2 : ℕ) : ℝ) * ((pricesₛ K).primaryCount.loss : ℝ) +
      (((bookₛ K).1 0).loss : ℝ)) := by positivity
  have h1 : 0 ≤ ((((1 : Fin 3).val + 2 : ℕ) : ℝ) * ((pricesₛ K).primaryCount.loss : ℝ) +
      (((bookₛ K).1 1).loss : ℝ)) := by positivity
  have h2 : 0 ≤ ((((2 : Fin 3).val + 2 : ℕ) : ℝ) * ((pricesₛ K).primaryCount.loss : ℝ) +
      (((bookₛ K).1 2).loss : ℝ)) := by positivity
  rw [max_eq_right h0, max_eq_right h1, max_eq_right h2]
  change (2 * (K.primaryCount.loss : ℝ) + (((bookₛ K).1 0).loss : ℝ)) +
      (3 * (K.primaryCount.loss : ℝ) + (((bookₛ K).1 1).loss : ℝ)) +
      (4 * (K.primaryCount.loss : ℝ) + (((bookₛ K).1 2).loss : ℝ)) = _
  push_cast
  ring

omit [CompactSpace M] in
theorem pricedGridParameters_eq_of_bookTotalLossNN_eq {K₁ K₂ : NativeGridSeedCosts}
    (heq : bookTotalLossNN (q := q) j β basis atlas win r m₀ rawRates K₁ =
           bookTotalLossNN (q := q) j β basis atlas win r m₀ rawRates K₂) :
    parₛ K₁ = parₛ K₂ := by
  have hR : feedbackLossTotal Finset.univ
      (nativeGridParameterLoss (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis r m₀ ratesₛ (pricesₛ K₁) cutsₛ) =
    feedbackLossTotal Finset.univ
      (nativeGridParameterLoss (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis r m₀ ratesₛ (pricesₛ K₂) cutsₛ) := by
    rw [feedbackLossTotal_eq_coe_bookTotalLossNN, feedbackLossTotal_eq_coe_bookTotalLossNN, heq]
  unfold pricedGridParameters nativeGridFeedbackParameters
  have hfun : ∀ (L₁ L₂ : ℝ) (h₁ : 0 ≤ L₁) (h₂ : 0 ≤ L₂), L₁ = L₂ →
      physicalSamplingParameters n r L₁ h₁ = physicalSamplingParameters n r L₂ h₂ := by
    rintro L _ h₁ h₂ rfl
    rfl
  exact hfun _ _ _ _ hR

/-! ### Two-tier pre-state book definitions -/

/-- Tight fourth-order amplitude loss `L_A = S₂ / 2 + 1` so `2 * L_A = S₂ + 2`,
matching `A_tight = δ^(-3) * h^(-2 * L_A * τ)` and `√A_tight = δ^(-3/2) * h^(-L_A * τ)`. -/
def twoTierTightLoss (cost₁ : NativeGridSeedCosts) : ℝ≥0 :=
  ((bookₛ cost₁).1 2).loss / 2 + 1

/-- Slot-1 velocity-window loss `L_P = cost₁.primary.loss + L_A` of the fine primary `P = √A_tight • P₀`. -/
def twoTierAuxPrimaryLoss (cost₁ : NativeGridSeedCosts) : ℝ≥0 :=
  cost₁.primary.loss + twoTierTightLoss (q := q) j β basis atlas win r m₀ rawRates cost₁

/-- Second-tier book `cost₂` funding `Y`, `P`, and `Y + P` at slot 1, and `Z` and `R` at slot 2. -/
def twoTierCost₂ (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0) : NativeGridSeedCosts :=
  let middle₁ := historyFineReturnBook cost₁ 0 extra₀
  let last₁ := historyFineReturnBook middle₁ 1 extra₁
  let L_P := twoTierAuxPrimaryLoss (q := q) j β basis atlas win r m₀ rawRates cost₁
  let slot1 := (bookₛ middle₁).2 1
  let slot2 := (bookₛ last₁).2 2
  { cost₁ with
    mean := fun t =>
      if t = 0 then ⟨slot1.coefficient + C_P, max slot1.loss L_P⟩
      else ⟨slot2.coefficient, max slot2.loss (cost₁.mean 1).loss⟩ }

/-- Final stage-2 book `cost₂Final` obtained from `cost₂` by adding `((bookₛ cost₂).2 2).coefficient`
to `mean 1`, so `Z + R` fits slot 2 with identical losses and identical `pricedGridParameters`. -/
def twoTierCost₂Final (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0) : NativeGridSeedCosts :=
  let K₂ := twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  historyFineReturnBook K₂ 1 ((bookₛ K₂).2 2).coefficient

/-- Exact `ℝ≥0` stage-1 mean-loss padding `M₁_pad` equalizing `bookTotalLossNN` of `cost₁Padded`
with `bookTotalLossNN` of `twoTierCost₂`. -/
def twoTierPadLoss (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0) : ℝ≥0 :=
  let K₂ := twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  let C := cost₁.primaryCount.loss
  let bk₁ := bookₛ cost₁
  let baseNN := (2 * C + (bk₁.1 0).loss) + (3 * C + (bk₁.1 1).loss) + 4 * C
  bookTotalLossNN (q := q) j β basis atlas win r m₀ rawRates K₂ - (baseNN + cost₁.primary.loss)

/-- Equalized first-tier base book `cost₁Padded`: identical to `cost₁` everywhere except
`(cost₁Padded.mean 1).loss = twoTierPadLoss`. -/
def twoTierCost₁Padded (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0) : NativeGridSeedCosts :=
  let M₁ := twoTierPadLoss (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  { cost₁ with
    mean := fun t =>
      if t = 1 then ⟨(cost₁.mean 1).coefficient, M₁⟩ else cost₁.mean t }

def twoTierMiddle₁Padded (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0) : NativeGridSeedCosts :=
  historyFineReturnBook (twoTierCost₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P) 0 extra₀

def twoTierLast₁Padded (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0) : NativeGridSeedCosts :=
  historyFineReturnBook (twoTierMiddle₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P) 1 extra₁

/-- The ONE unified pre-state `PhysicalFeedbackParameters n r` shared by ALL stages
`X, Y, Z, P, R, U_4` at the same reached state. -/
def twoTierSampling (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0) :
    PhysicalFeedbackParameters n r :=
  parₛ (twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P)

/-! ### Exact arithmetic & single-sampling equalization theorems -/

omit [CompactSpace M] in
private lemma historyFineReturnBook_loss_invariants (K : NativeGridSeedCosts) (t : Fin 2) (extra : ℝ≥0) :
    (∀ i, ((bookₛ (historyFineReturnBook K t extra)).1 i).loss = ((bookₛ K).1 i).loss ∧
      ((bookₛ (historyFineReturnBook K t extra)).2 i).loss = ((bookₛ K).2 i).loss) := by
  have hm (i : Fin 2) : ((historyFineReturnBook K t extra).mean i).loss = (K.mean i).loss := by
    unfold historyFineReturnBook
    by_cases h : i = t <;> simp [h]
  exact Coefficients.FlagStarRows.SmallPaths.original_prepaid_grid_book_losses
    (Key₁ := Reg) (Atlas₁ := «ι») (codim₁ := q) (Manifold₁ := M)
    j β basis m₀ depthₛ ratesₛ ratesₛ (pricesₛ (historyFineReturnBook K t extra)) (pricesₛ K) cutsₛ cutsₛ
    (fun _ => rfl) rfl rfl hm

omit [CompactSpace M] in
private lemma twoTier_loss_order_facts (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0) :
    let K₂ := twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let bk₁ := bookₛ cost₁
    let bk₂ := bookₛ K₂
    let L_A := twoTierTightLoss (q := q) j β basis atlas win r m₀ rawRates cost₁
    let L_P := twoTierAuxPrimaryLoss (q := q) j β basis atlas win r m₀ rawRates cost₁
    let C := cost₁.primaryCount.loss
    let baseNN := (2 * C + (bk₁.1 0).loss) + (3 * C + (bk₁.1 1).loss) + 4 * C
    let M₁ := twoTierPadLoss (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    2 * L_A = (bk₁.1 2).loss + 2 ∧
    (bk₁.2 1).loss ≤ L_P ∧
    L_P ≤ (bk₂.2 1).loss ∧
    (bk₁.2 1).loss ≤ (bk₂.2 1).loss ∧
    2 * L_A ≤ (bk₂.1 2).loss ∧
    baseNN + cost₁.primary.loss ≤ bookTotalLossNN (q := q) j β basis atlas win r m₀ rawRates K₂ ∧
    (bk₁.2 2).loss ≤ M₁ ∧
    (cost₁.mean 1).loss ≤ M₁ ∧
    (bk₁.2 1).loss + (bk₁.2 1).loss ≤ cost₁.primary.loss + M₁ := by
  intro K₂ bk₁ bk₂ L_A L_P C baseNN M₁
  have hb1 := book_losses_exact (q := q) j β basis atlas win r m₀ rawRates cost₁
  have hb2 := book_losses_exact (q := q) j β basis atlas win r m₀ rawRates K₂
  have hmidLoss := historyFineReturnBook_loss_invariants (q := q) j β basis atlas win r m₀ rawRates cost₁ 0 extra₀
  have h2LA : 2 * L_A = (bk₁.1 2).loss + 2 := by
    dsimp only [L_A, twoTierTightLoss]
    rw [mul_add, mul_one, mul_div_cancel₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0)]
  have h2L1_le_S2 : (bk₁.2 1).loss + (bk₁.2 1).loss ≤ (bk₁.1 2).loss := by
    rw [hb1.2.2.2.2.2]
    exact le_max_right _ _
  have hL1_le_LA : (bk₁.2 1).loss ≤ L_A := by
    apply NNReal.coe_le_coe.mp
    have h1 : ((bk₁.2 1).loss : ℝ) + ((bk₁.2 1).loss : ℝ) ≤ ((bk₁.1 2).loss : ℝ) := by
      exact_mod_cast h2L1_le_S2
    have h2 : 2 * (L_A : ℝ) = ((bk₁.1 2).loss : ℝ) + 2 := by exact_mod_cast h2LA
    linarith
  have hL1_le_LP : (bk₁.2 1).loss ≤ L_P := hL1_le_LA.trans (le_add_of_nonneg_left bot_le)
  have hLP_le_L1' : L_P ≤ (bk₂.2 1).loss := by
    rw [hb2.2.2.1]
    have hmean0 : (K₂.mean 0).loss = max ((bookₛ (historyFineReturnBook cost₁ 0 extra₀)).2 1).loss L_P := by
      dsimp only [K₂, twoTierCost₂, L_P]
      simp only [ite_true]
    rw [hmean0]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hL1_le_L1' : (bk₁.2 1).loss ≤ (bk₂.2 1).loss := hL1_le_LP.trans hLP_le_L1'
  have h2LP_le_S2' : 2 * L_P ≤ (bk₂.1 2).loss := by
    rw [hb2.2.2.2.2.2]
    have h2 : 2 * L_P = L_P + L_P := two_mul L_P
    exact (h2 ▸ add_le_add hLP_le_L1' hLP_le_L1').trans (le_max_right _ _)
  have h2LA_le_2LP : 2 * L_A ≤ 2 * L_P := by
    dsimp only [L_P, twoTierAuxPrimaryLoss]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left bot_le) bot_le
  have h2LA_le_S2' : 2 * L_A ≤ (bk₂.1 2).loss := h2LA_le_2LP.trans h2LP_le_S2'
  have hS2_le_S2' : (bk₁.1 2).loss ≤ (bk₂.1 2).loss := by
    have h1 : (bk₁.1 2).loss ≤ 2 * L_A := by rw [h2LA]; exact le_self_add
    exact h1.trans h2LA_le_S2'
  have hK2prim : K₂.primary.loss = cost₁.primary.loss := rfl
  have hK2cnt : K₂.primaryCount.loss = C := rfl
  have hbk10_eq : (bk₂.1 0).loss = (bk₁.1 0).loss := by
    rw [hb2.2.1, hb1.2.1, hK2prim]
  have hbk11_le : (bk₁.1 1).loss ≤ (bk₂.1 1).loss := by
    rw [hb1.2.2.2.1, hb2.2.2.2.1, hK2prim]
    exact add_le_add le_rfl hL1_le_L1'
  have hp_add_S2_le_S2' : cost₁.primary.loss + (bk₁.1 2).loss ≤ (bk₂.1 2).loss := by
    have h1 : cost₁.primary.loss + (bk₁.1 2).loss ≤ 2 * L_P := by
      apply NNReal.coe_le_coe.mp
      have h2 : 2 * (L_A : ℝ) = ((bk₁.1 2).loss : ℝ) + 2 := by exact_mod_cast h2LA
      have h3 : (L_P : ℝ) = (cost₁.primary.loss : ℝ) + (L_A : ℝ) := by
        dsimp only [L_P, twoTierAuxPrimaryLoss]
        push_cast
        rfl
      have hp0 : (0 : ℝ) ≤ (cost₁.primary.loss : ℝ) := cost₁.primary.loss.2
      push_cast
      linarith
    exact h1.trans h2LP_le_S2'
  have hbase_le_tot2 : baseNN + cost₁.primary.loss ≤
      bookTotalLossNN (q := q) j β basis atlas win r m₀ rawRates K₂ := by
    unfold bookTotalLossNN
    dsimp only
    change baseNN + cost₁.primary.loss ≤ (2 * C + (bk₂.1 0).loss) + (3 * C + (bk₂.1 1).loss) + (4 * C + (bk₂.1 2).loss)
    rw [hbk10_eq]
    dsimp only [baseNN]
    have hstep : ((2 * C + (bk₁.1 0).loss) + (3 * C + (bk₁.1 1).loss) + 4 * C) + cost₁.primary.loss =
        (2 * C + (bk₁.1 0).loss) + (3 * C + (bk₁.1 1).loss) + (4 * C + cost₁.primary.loss) := by ring
    rw [hstep]
    have h1 : (3 * C + (bk₁.1 1).loss) ≤ (3 * C + (bk₂.1 1).loss) := add_le_add le_rfl hbk11_le
    have h2 : (4 * C + cost₁.primary.loss) ≤ (4 * C + (bk₂.1 2).loss) :=
      add_le_add le_rfl (le_trans le_self_add hp_add_S2_le_S2')
    exact add_le_add (add_le_add le_rfl h1) h2
  have hS2_le_M1 : (bk₁.1 2).loss ≤ M₁ := by
    dsimp only [M₁, twoTierPadLoss]
    refine le_tsub_of_add_le_left ?_
    unfold bookTotalLossNN
    dsimp only
    change (baseNN + cost₁.primary.loss) + (bk₁.1 2).loss ≤
      (2 * C + (bk₂.1 0).loss) + (3 * C + (bk₂.1 1).loss) + (4 * C + (bk₂.1 2).loss)
    rw [hbk10_eq]
    have hstep : (baseNN + cost₁.primary.loss) + (bk₁.1 2).loss =
        (2 * C + (bk₁.1 0).loss) + (3 * C + (bk₁.1 1).loss) + (4 * C + (cost₁.primary.loss + (bk₁.1 2).loss)) := by
      dsimp only [baseNN]; ring
    rw [hstep]
    exact add_le_add (add_le_add le_rfl (add_le_add le_rfl hbk11_le))
      (add_le_add le_rfl hp_add_S2_le_S2')
  have hL2_le_S2 : (bk₁.2 2).loss ≤ (bk₁.1 2).loss := by
    rw [hb1.2.2.2.2.2]
    exact (le_add_of_nonneg_left bot_le).trans (le_max_left _ _)
  have hL2_le_M1 : (bk₁.2 2).loss ≤ M₁ := hL2_le_S2.trans hS2_le_M1
  have hmean1_le_M1 : (cost₁.mean 1).loss ≤ M₁ := by
    have h1 : (cost₁.mean 1).loss ≤ (bk₁.2 2).loss := by
      rw [hb1.2.2.2.2.1]; exact le_max_left _ _
    exact h1.trans hL2_le_M1
  have h2L1_le_pM1 : (bk₁.2 1).loss + (bk₁.2 1).loss ≤ cost₁.primary.loss + M₁ :=
    (h2L1_le_S2.trans hS2_le_M1).trans (le_add_of_nonneg_left bot_le)
  exact ⟨h2LA, hL1_le_LP, hLP_le_L1', hL1_le_L1', h2LA_le_S2', hbase_le_tot2,
    hL2_le_M1, hmean1_le_M1, h2L1_le_pM1⟩

/-- **Exact single-sampling equalization theorem**: `cost₁Padded`, `middle₁Padded`, `last₁Padded`,
`cost₂`, and `cost₂Final` ALL have the **literally identical** `pricedGridParameters`! -/
theorem twoTier_same_sampling_eq (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0) :
    let samp := twoTierSampling (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    parₛ (twoTierCost₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P) = samp ∧
    parₛ (twoTierMiddle₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P) = samp ∧
    parₛ (twoTierLast₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P) = samp ∧
    parₛ (twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P) = samp ∧
    parₛ (twoTierCost₂Final (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P) = samp := by
  intro samp
  let K₁p := twoTierCost₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  let K₂ := twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hfacts := twoTier_loss_order_facts (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hb1 := book_losses_exact (q := q) j β basis atlas win r m₀ rawRates cost₁
  have hb1p := book_losses_exact (q := q) j β basis atlas win r m₀ rawRates K₁p
  have hm0 : K₁p.mean 0 = cost₁.mean 0 := by simp [K₁p, twoTierCost₁Padded]
  have hm1 : (K₁p.mean 1).loss = twoTierPadLoss (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P := by
    simp [K₁p, twoTierCost₁Padded]
  have h10 : ((bookₛ K₁p).1 0).loss = ((bookₛ cost₁).1 0).loss := by
    rw [hb1p.2.1, hb1.2.1]; rfl
  have h21 : ((bookₛ K₁p).2 1).loss = ((bookₛ cost₁).2 1).loss := by
    rw [hb1p.2.2.1, hb1.2.2.1, hm0]; rfl
  have h11 : ((bookₛ K₁p).1 1).loss = ((bookₛ cost₁).1 1).loss := by
    rw [hb1p.2.2.2.1, hb1.2.2.2.1, h21]; rfl
  have h22 : ((bookₛ K₁p).2 2).loss = twoTierPadLoss (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P := by
    rw [hb1p.2.2.2.2.1, hm1, h11]
    have hmany_le : 3 * cost₁.primaryCount.loss +
        (((bookₛ cost₁).1 1).loss + ((quarticFeedbackBase m₀ depthₛ 1 + 2 : ℕ) : ℝ≥0)) ≤
        ((bookₛ cost₁).2 2).loss := by
      rw [hb1.2.2.2.2.1]; exact le_max_right _ _
    exact max_eq_left (hmany_le.trans hfacts.2.2.2.2.2.2.1)
  have h12 : ((bookₛ K₁p).1 2).loss =
      cost₁.primary.loss + twoTierPadLoss (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P := by
    rw [hb1p.2.2.2.2.2, h22, h21]
    exact max_eq_left hfacts.2.2.2.2.2.2.2.2
  have htot : bookTotalLossNN (q := q) j β basis atlas win r m₀ rawRates K₁p =
      bookTotalLossNN (q := q) j β basis atlas win r m₀ rawRates K₂ := by
    unfold bookTotalLossNN
    change (2 * cost₁.primaryCount.loss + ((bookₛ K₁p).1 0).loss) +
        (3 * cost₁.primaryCount.loss + ((bookₛ K₁p).1 1).loss) +
        (4 * cost₁.primaryCount.loss + ((bookₛ K₁p).1 2).loss) = _
    rw [h10, h11, h12]
    let C := cost₁.primaryCount.loss
    let baseNN := (2 * C + ((bookₛ cost₁).1 0).loss) + (3 * C + ((bookₛ cost₁).1 1).loss) + 4 * C
    have hrearr : (2 * C + ((bookₛ cost₁).1 0).loss) + (3 * C + ((bookₛ cost₁).1 1).loss) +
        (4 * C + (cost₁.primary.loss + twoTierPadLoss (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P)) =
        (baseNN + cost₁.primary.loss) +
          (bookTotalLossNN (q := q) j β basis atlas win r m₀ rawRates K₂ - (baseNN + cost₁.primary.loss)) := by
      dsimp only [baseNN, twoTierPadLoss]
      ring
    rw [hrearr]
    exact add_tsub_cancel_of_le hfacts.2.2.2.2.2.1
  have hpar1p : parₛ K₁p = samp :=
    pricedGridParameters_eq_of_bookTotalLossNN_eq (q := q) j β basis atlas win r m₀ rawRates htot
  have hmid := (history_fine_return_tables (q := q) j β basis atlas win r m₀ rawRates K₁p extra₀ extra₁).1
  have hlast := (history_fine_return_tables (q := q) j β basis atlas win r m₀ rawRates K₁p extra₀ extra₁).2.1
  have hfinEq' : parₛ (twoTierCost₂Final (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P) = samp :=
    (history_fine_return_parameters (q := q) j β basis atlas win r m₀ rawRates K₂ 1
      ((bookₛ K₂).2 2).coefficient).1
  exact ⟨hpar1p, hmid.trans hpar1p, hlast.trans hpar1p, rfl, hfinEq'⟩

/-- `cost₁Padded` and `middle₁Padded` preserve all stage-0 and stage-1 source/velocity tables
and all `history_fine_return_loss` preconditions literally! -/
theorem twoTier_padded_preserves_early_stages (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0) :
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let K₁p := twoTierCost₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    (bookₛ K₁p).2 0 = (bookₛ cost₁).2 0 ∧
    (bookₛ K₁p).1 0 = (bookₛ cost₁).1 0 ∧
    (bookₛ K₁p).2 1 = (bookₛ cost₁).2 1 ∧
    (bookₛ K₁p).1 1 = (bookₛ cost₁).1 1 ∧
    (bookₛ mid₁p).2 0 = (bookₛ middle₁).2 0 ∧
    (bookₛ mid₁p).2 1 = (bookₛ middle₁).2 1 ∧
    (bookₛ mid₁p).1 1 = (bookₛ middle₁).1 1 ∧
    K₁p.mean 0 = cost₁.mean 0 ∧
    ((cost₁.mean 0).loss = 0 → (K₁p.mean 0).loss = 0) ∧
    (cost₁.primary.loss = cost₁.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0) →
      K₁p.primary.loss = K₁p.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0)) ∧
    (((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost₁.mean 1).loss →
      ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (K₁p.mean 1).loss) := by
  intro middle₁ K₁p mid₁p
  have hm0 : K₁p.mean 0 = cost₁.mean 0 := by simp [K₁p, twoTierCost₁Padded]
  have hmidm0 : mid₁p.mean 0 = middle₁.mean 0 := by
    dsimp only [mid₁p, twoTierMiddle₁Padded, middle₁, historyFineReturnBook]
    simp only [ite_true]
    change ({ coefficient := (K₁p.mean 0).coefficient + extra₀, loss := (K₁p.mean 0).loss } : ForcingSeedRate) = _
    rw [hm0]
  have hfacts := twoTier_loss_order_facts (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have h20 : (bookₛ K₁p).2 0 = (bookₛ cost₁).2 0 := rfl
  have h10 : (bookₛ K₁p).1 0 = (bookₛ cost₁).1 0 := rfl
  have h21 : (bookₛ K₁p).2 1 = (bookₛ cost₁).2 1 := by
    have hpm0 : (pricesₛ K₁p).mean 0 = (pricesₛ cost₁).mean 0 := hm0
    unfold prepaidGridBook quarticSuccessiveSeedRates
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hpm0]
    rfl
  have h11 : (bookₛ K₁p).1 1 = (bookₛ cost₁).1 1 := by
    have hst1 := prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis m₀ depthₛ ratesₛ (pricesₛ K₁p) cutsₛ 1
    have hst2 := prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis m₀ depthₛ ratesₛ (pricesₛ cost₁) cutsₛ 1
    rw [hst1, hst2]
    change foldedPhysicalSeedRate j _ 1 ((pricesₛ cost₁).mask 1) ((bookₛ K₁p).2 0) ((bookₛ K₁p).2 1) ((bookₛ K₁p).2 2) 1 = _
    rw [h20, h21]
    rfl
  have hm20 : (bookₛ mid₁p).2 0 = (bookₛ middle₁).2 0 := rfl
  have hm21 : (bookₛ mid₁p).2 1 = (bookₛ middle₁).2 1 := by
    have hmidpm0 : (pricesₛ mid₁p).mean 0 = (pricesₛ middle₁).mean 0 := hmidm0
    unfold prepaidGridBook quarticSuccessiveSeedRates
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hmidpm0]
    rfl
  have hm11 : (bookₛ mid₁p).1 1 = (bookₛ middle₁).1 1 := by
    have hst1 := prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis m₀ depthₛ ratesₛ (pricesₛ mid₁p) cutsₛ 1
    have hst2 := prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j β basis m₀ depthₛ ratesₛ (pricesₛ middle₁) cutsₛ 1
    rw [hst1, hst2]
    change foldedPhysicalSeedRate j _ 1 ((pricesₛ middle₁).mask 1) ((bookₛ mid₁p).2 0) ((bookₛ mid₁p).2 1) ((bookₛ mid₁p).2 2) 1 = _
    rw [hm20, hm21]
    rfl
  refine ⟨h20, h10, h21, h11, hm20, hm21, hm11, hm0, fun hz => by rw [hm0]; exact hz, fun hi => hi, fun hr => ?_⟩
  have hle : (cost₁.mean 1).loss ≤ (K₁p.mean 1).loss := by
    simpa [K₁p, twoTierCost₁Padded] using hfacts.2.2.2.2.2.2.2.1
  exact hr.trans hle

/-- **Tight-amplitude & fourth-order reserves at the ONE unified `twoTierSampling`**.
Simultaneously proves:
1. `(2 * L_A) * τ ≤ 1 / 160` (leaving massive `h^(1/40 - 2 L_A τ)` margin for `M_fine = A_tight • M₀`),
2. `(2 * L_A) * τ ≤ e / 160` and `L_A * τ < e / 300`,
3. `(order 2) * β ≤ η < e / 400000`,
4. `S₂ * τ + 6 * β + (order 2) * β < e / 64`,
5. `S₂ * τ + (order 2) * β ≤ (2 * L_A) * τ - τ` (exact tight-amplitude exponent cancellation!). -/
theorem twoTier_tightAmplitude_reserves (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0) :
    let samp := twoTierSampling (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let S₂ := ((bookₛ cost₁).1 2).loss
    let L_A := twoTierTightLoss (q := q) j β basis atlas win r m₀ rawRates cost₁
    let ord₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    ((2 * L_A : ℝ≥0) : ℝ) * τ ≤ 1 / 160 ∧
    ((2 * L_A : ℝ≥0) : ℝ) * τ ≤ blockExponent r / 160 ∧
    (L_A : ℝ) * τ < blockExponent r / 300 ∧
    ((ord₂ : ℕ) : ℝ) * samp.β ≤ samp.η ∧
    samp.η < blockExponent r / 400000 ∧
    (S₂ : ℝ) * τ + 6 * samp.β + ((ord₂ : ℕ) : ℝ) * samp.β < blockExponent r / 64 ∧
    (S₂ : ℝ) * τ + ((ord₂ : ℕ) : ℝ) * samp.β ≤ ((2 * L_A : ℝ≥0) : ℝ) * τ - τ := by
  intro samp τ S₂ L_A ord₂
  let K₂ := twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  let inv := nativeGridParameterLoss (κ := Reg) («ι» := «ι») (q := q) (M := M)
    j β basis r m₀ ratesₛ (pricesₛ K₂) cutsₛ
  let Ktot := feedbackLossTotal Finset.univ inv
  have hKtot : 0 ≤ Ktot := feedbackLossTotal_nonneg _ _
  have hfacts := twoTier_loss_order_facts (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have h2LA_le_S2' : ((2 * L_A : ℝ≥0) : ℝ) ≤ (((bookₛ K₂).1 2).loss : ℝ) := by
    exact_mod_cast hfacts.2.2.2.2.1
  have hS2'_le_Ktot : (((bookₛ K₂).1 2).loss : ℝ) ≤ Ktot := by
    apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ (2 : Fin 3)))
    change (((bookₛ K₂).1 2).loss : ℝ) ≤ 4 * (K₂.primaryCount.loss : ℝ) + (((bookₛ K₂).1 2).loss : ℝ)
    linarith [K₂.primaryCount.loss.property]
  have h2LA_le_Ktot : ((2 * L_A : ℝ≥0) : ℝ) ≤ Ktot := h2LA_le_S2'.trans hS2'_le_Ktot
  have hτpos : 0 < τ := add_pos samp.beta_pos samp.eta_pos
  have hfee1 : Ktot * τ ≤ 1 / 160 := physicalSamplingParameters_total_fee n r Ktot hKtot
  have hfeeE : Ktot * τ ≤ blockExponent r / 160 := physicalSamplingParameters_stage_total_fee n r Ktot hKtot
  have h2LA_1 : ((2 * L_A : ℝ≥0) : ℝ) * τ ≤ 1 / 160 :=
    (mul_le_mul_of_nonneg_right h2LA_le_Ktot hτpos.le).trans hfee1
  have h2LA_E : ((2 * L_A : ℝ≥0) : ℝ) * τ ≤ blockExponent r / 160 :=
    (mul_le_mul_of_nonneg_right h2LA_le_Ktot hτpos.le).trans hfeeE
  have hLA_300 : (L_A : ℝ) * τ < blockExponent r / 300 := by
    have h2 : ((2 * L_A : ℝ≥0) : ℝ) = 2 * (L_A : ℝ) := by push_cast; ring
    have he : 0 < blockExponent r := blockExponent_pos r
    rw [h2] at h2LA_E
    linarith
  have hres := history_priced_reserve (κ := Reg) (q := q) j β basis atlas win r m₀ rawRates K₂
  have hordLe : ord₂ ≤ quarticFeedbackBase m₀ depthₛ 0 + 3 := by
    change m₀ + (2 - 2) * (depthₛ + 1) + 3 + depthₛ ≤ m₀ + (2 - 0) * (depthₛ + 1) + 3
    omega
  have hordβ : ((ord₂ : ℕ) : ℝ) * samp.β ≤ samp.η :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hordLe) samp.beta_pos.le).trans hres.2
  have hβltη : samp.β < samp.η := physicalSamplingParameters_separated n r Ktot hKtot
  have h2LA_eq : ((2 * L_A : ℝ≥0) : ℝ) = (S₂ : ℝ) + 2 := by
    have h := hfacts.1
    exact_mod_cast h
  have hS2_E : (S₂ : ℝ) * τ ≤ blockExponent r / 160 := by
    rw [h2LA_eq] at h2LA_E
    linarith
  have hcoarse : (S₂ : ℝ) * τ + 6 * samp.β + ((ord₂ : ℕ) : ℝ) * samp.β < blockExponent r / 64 := by
    have he : 0 < blockExponent r := blockExponent_pos r
    have hη : samp.η < blockExponent r / 400000 := hres.1
    linarith [hS2_E, hη, hordβ, hβltη, he]
  have hcancel : (S₂ : ℝ) * τ + ((ord₂ : ℕ) : ℝ) * samp.β ≤ ((2 * L_A : ℝ≥0) : ℝ) * τ - τ := by
    rw [h2LA_eq]
    have h2 : ((S₂ : ℝ) + 2) * τ - τ = (S₂ : ℝ) * τ + τ := by ring
    rw [h2]
    linarith [hordβ, samp.beta_pos]
  exact ⟨h2LA_1, h2LA_E, hLA_300, hordβ, hres.1, hcoarse, hcancel⟩

/-- **Slot-1 and slot-2 dominance**:
- `Y`'s rate `(book middle₁).2 1`, `P`'s rate `⟨C_P, L_P⟩`, AND their sum `Y + P` all fit `(book cost₂).2 1 = (book cost₂Final).2 1`.
- `Z`'s rate `(book last₁).2 2` fits `(book cost₂).2 2`, AND `Z + R` (`((book last₁).2 2).plus ((book cost₂).2 2)`) fits `(book cost₂Final).2 2`! -/
theorem twoTier_slot1_and_slot2_dominance (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0) :
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let last₁ := historyFineReturnBook middle₁ 1 extra₁
    let K₂ := twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂f := twoTierCost₂Final (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let pRate : ForcingSeedRate := ⟨C_P, twoTierAuxPrimaryLoss (q := q) j β basis atlas win r m₀ rawRates cost₁⟩
    let yRate := (bookₛ middle₁).2 1
    let zRate := (bookₛ last₁).2 2
    let rRate := (bookₛ K₂).2 2
    -- Slot 0 identical everywhere
    (bookₛ K₂).2 0 = (bookₛ cost₁).2 0 ∧
    (bookₛ K₂f).2 0 = (bookₛ cost₁).2 0 ∧
    -- Slot 1 identical between `K₂` and `K₂f`, absorbing `Y`, `P`, and `Y + P`
    (bookₛ K₂f).2 1 = (bookₛ K₂).2 1 ∧
    (yRate.plus pRate).coefficient ≤ ((bookₛ K₂).2 1).coefficient ∧
    (yRate.plus pRate).loss ≤ ((bookₛ K₂).2 1).loss ∧
    yRate.coefficient ≤ ((bookₛ K₂).2 1).coefficient ∧
    yRate.loss ≤ ((bookₛ K₂).2 1).loss ∧
    pRate.coefficient ≤ ((bookₛ K₂).2 1).coefficient ∧
    pRate.loss ≤ ((bookₛ K₂).2 1).loss ∧
    -- Slot 2 of `K₂` absorbs `Z`, and slot 2 of `K₂f` absorbs `Z + R`
    zRate.coefficient ≤ rRate.coefficient ∧
    zRate.loss ≤ rRate.loss ∧
    (zRate.plus rRate).coefficient ≤ ((bookₛ K₂f).2 2).coefficient ∧
    (zRate.plus rRate).loss ≤ ((bookₛ K₂f).2 2).loss := by
  intro middle₁ last₁ K₂ K₂f pRate yRate zRate rRate
  have hprior := history_fine_return_prior (q := q) j β basis atlas win r m₀ rawRates K₂ 1 rRate.coefficient
  have hK2f_0 : (bookₛ K₂f).2 0 = (bookₛ K₂).2 0 := hprior.1 0 (by decide)
  have hK2f_1 : (bookₛ K₂f).2 1 = (bookₛ K₂).2 1 := hprior.1 1 (by decide)
  have hK2f_loss := historyFineReturnBook_loss_invariants (q := q) j β basis atlas win r m₀ rawRates K₂ 1 rRate.coefficient
  have hmean0_coeff : (K₂.mean 0).coefficient = yRate.coefficient + C_P := by simp [K₂, twoTierCost₂, yRate, middle₁]
  have hmean0_loss : (K₂.mean 0).loss = max yRate.loss pRate.loss := by simp [K₂, twoTierCost₂, yRate, pRate, middle₁]
  have hmean1_coeff : (K₂.mean 1).coefficient = zRate.coefficient := by simp [K₂, twoTierCost₂, zRate, last₁, middle₁]
  have hmean1_loss : (K₂.mean 1).loss = max zRate.loss (cost₁.mean 1).loss := by simp [K₂, twoTierCost₂, zRate, last₁, middle₁]
  have hslot1_coeff : (K₂.mean 0).coefficient ≤ ((bookₛ K₂).2 1).coefficient := by
    change (K₂.mean 0).coefficient ≤ (K₂.mean 0).coefficient + _
    exact le_self_add
  have hslot1_loss : (K₂.mean 0).loss ≤ ((bookₛ K₂).2 1).loss := by
    change (K₂.mean 0).loss ≤ max (K₂.mean 0).loss _
    exact le_max_left _ _
  have hslot2_coeff : (K₂.mean 1).coefficient ≤ rRate.coefficient := by
    change (K₂.mean 1).coefficient ≤ (K₂.mean 1).coefficient + _
    exact le_self_add
  have hslot2_loss : (K₂.mean 1).loss ≤ rRate.loss := by
    change (K₂.mean 1).loss ≤ max (K₂.mean 1).loss _
    exact le_max_left _ _
  have hYP_coeff : (yRate.plus pRate).coefficient ≤ ((bookₛ K₂).2 1).coefficient := by
    change yRate.coefficient + C_P ≤ _
    rw [← hmean0_coeff]
    exact hslot1_coeff
  have hYP_loss : (yRate.plus pRate).loss ≤ ((bookₛ K₂).2 1).loss := by
    change max yRate.loss pRate.loss ≤ _
    rw [← hmean0_loss]
    exact hslot1_loss
  have hz_coeff : zRate.coefficient ≤ rRate.coefficient := hmean1_coeff ▸ hslot2_coeff
  have hz_loss : zRate.loss ≤ rRate.loss := (le_max_left _ _).trans (hmean1_loss ▸ hslot2_loss)
  have hZR_coeff : (zRate.plus rRate).coefficient ≤ ((bookₛ K₂f).2 2).coefficient := by
    have hK2f_c : ((bookₛ K₂f).2 2).coefficient = rRate.coefficient + rRate.coefficient := by
      have hsrc1 : (bookₛ K₂f).1 1 = (bookₛ K₂).1 1 := hprior.2
      have hmean1 : (pricesₛ K₂f).mean 1 = ⟨(K₂.mean 1).coefficient + rRate.coefficient, (K₂.mean 1).loss⟩ := by
        change (historyFineReturnBook K₂ 1 rRate.coefficient).mean 1 = _
        simp [historyFineReturnBook]
      have hpc : (pricesₛ K₂f).primaryCount = (pricesₛ K₂).primaryCount := rfl
      have hch : (pricesₛ K₂f).chart 1 = (pricesₛ K₂).chart 1 := rfl
      have hdt : (pricesₛ K₂f).det 1 = (pricesₛ K₂).det 1 := rfl
      have h22_f : ((bookₛ K₂f).2 2).coefficient =
          ((pricesₛ K₂f).mean 1).coefficient +
            (mixedActiveSeedRate 3 (pricesₛ K₂f).primaryCount (ForcingSeedRate.fixed cutsₛ)
              ((ForcingSeedRate.fixed ((pricesₛ K₂f).chart 1)).times
                (((bookₛ K₂f).1 1).positiveRate.times
                  (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (ratesₛ 1)
                    (quarticFeedbackBase m₀ depthₛ 1) depthₛ ((pricesₛ K₂f).det 1)).2))).coefficient := rfl
      have h22_2 : rRate.coefficient =
          ((pricesₛ K₂).mean 1).coefficient +
            (mixedActiveSeedRate 3 (pricesₛ K₂).primaryCount (ForcingSeedRate.fixed cutsₛ)
              ((ForcingSeedRate.fixed ((pricesₛ K₂).chart 1)).times
                (((bookₛ K₂).1 1).positiveRate.times
                  (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (ratesₛ 1)
                    (quarticFeedbackBase m₀ depthₛ 1) depthₛ ((pricesₛ K₂).det 1)).2))).coefficient := rfl
      rw [h22_f, hmean1, hpc, hch, hdt, hsrc1]
      change ((K₂.mean 1).coefficient + rRate.coefficient) + _ = rRate.coefficient + rRate.coefficient
      have hK2m : ((pricesₛ K₂).mean 1).coefficient = (K₂.mean 1).coefficient := rfl
      rw [h22_2, hK2m]
      ring
    rw [hK2f_c]
    exact add_le_add hz_coeff le_rfl
  have hZR_loss : (zRate.plus rRate).loss ≤ ((bookₛ K₂f).2 2).loss := by
    change max zRate.loss rRate.loss ≤ ((bookₛ (historyFineReturnBook K₂ 1 rRate.coefficient)).2 2).loss
    rw [(hK2f_loss 2).2]
    exact max_le hz_loss le_rfl
  exact ⟨rfl, hK2f_0, hK2f_1, hYP_coeff, hYP_loss,
    le_self_add.trans hYP_coeff, (le_max_left _ _).trans hYP_loss,
    (le_add_of_nonneg_left bot_le).trans hYP_coeff, (le_max_right _ _).trans hYP_loss,
    hz_coeff, hz_loss, hZR_coeff, hZR_loss⟩

end TwoTierBooks

section SiteStage1

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
  (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)

local notation "X" => CriticalEmbedding.E n
local notation "live" => site.withMaterialPhases phase wave
local notation "winₛ" => (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "depthₛ" => nativeGridFeedbackDepth n r
local notation "ratesₛ" => (fun t : Fin 3 => (rawRates t).buffered)
local notation "cutsₛ" => nativeGridCountRate «ι» n
local notation:max "pricesₛ" K:arg =>
  (NativeGridSeedCosts.physicalAtlasPrices K site.atlas site.window site.closed site.inside r m₀)
local notation:max "bookₛ" K:arg =>
  (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesₛ K) cutsₛ)
local notation:max "parₛ" K:arg =>
  (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas winₛ r m₀ rawRates K)

set_option linter.constructorNameAsVariable false in
/-- Opaque-book helper preventing `isDefEq` unfolding of `twoTierMiddle₁Padded` / `twoTierSampling`. -/
private theorem zeroMean_stage1_velocity_of_book_match
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (K_actual K_unpad : NativeGridSeedCosts)
    (samp : PhysicalFeedbackParameters n r)
    (hparEq : parₛ K_actual = samp)
    (hsrcEq : (bookₛ K_actual).1 1 = (bookₛ K_unpad).1 1)
    (hdetP : (pricesₛ K_actual).det 1 = (pricesₛ K_unpad).det 1)
    (hzero : (K_unpad.mean 0).loss = 0)
    (hinit : K_unpad.primary.loss = K_unpad.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (hreserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (K_unpad.mean 1).loss)
    (fixed₁ growth₁ : ℝ≥0)
    (hgrowth₁ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    {U V Z : MixedPhysicalWeight Reg n M}
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U V Z 1 Cut)
    (hcount : A.mean.count = 0)
    (hfine : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K_actual A)
    (cover : MixedPrimaryCover (live) U)
    (hrooms : roomPaletteBound site phase wave A.spectrum cover)
    (hoverlap : ∀ x, (A.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (hmany : cover.countRate ≤ K_unpad.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (K_unpad.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (hunique : Injective (fun c => (A.spectrum.origin c, idx c)))
    (hbody : ∀ c, A.spectrum.body c = site.chart (A.spectrum.origin c) '' tsupport (A.spectrum.partition c))
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (hharm : HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave r m₀ rawRates
      K_actual A origin mesh idx fixed₁ growth₁)
    (b : «ι») (z : X) (hz : z ∈ site.obs b) :
    let singleCount := historyFineCellRate «ι» n (pricesₛ K_unpad).primaryCount
    let src₁ := ((bookₛ K_unpad).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ growth₁
    let extra₁ := (pricesₛ K_unpad).chart 1 * (singleCount.times rate₁).coefficient
    let last₁ := historyFineReturnBook K_unpad 1 extra₁
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (live).observedVelocityWindow A.output b (quarticFeedbackSourceOrder m₀ depthₛ 2)
      meshFine ((bookₛ last₁).2 2) (samp.β + samp.η) 2 z := by
  intro singleCount src₁ rate₁ extra₁ last₁ meshFine
  let τ := samp.β + samp.η
  have hτnn : 0 ≤ τ := add_nonneg samp.beta_pos.le samp.eta_pos.le
  let N := quarticFeedbackSourceOrder m₀ depthₛ 2
  let grade₁ := quarticFeedbackBase m₀ depthₛ 1
  have hbelow : N ≤ grade₁ + 2 := quarticFeedback_earlier_order m₀ depthₛ 1 2 (by decide)
  have hmixed := history_fine_return_slots (q := q) j β basis site phase wave r m₀ rawRates K_actual
    A hfine 2 (by decide)
  let p := (site.chart b).symm z
  let cells := Finset.univ.filter (fun c : Cut =>
    (tsupport (A.spectrum.partition c)).Nonempty ∧
    site.chart (A.spectrum.origin c) p ∈ closedBall
      (nativeGridCenter (origin (A.spectrum.origin c)) mesh (idx c)) (materialGridRadius n mesh))
  have hbill := history_fine_return_cells site phase wave A.spectrum cover hrooms τ
    (pricesₛ K_unpad).primaryCount hmany hloss origin mesh idx hunique p
  let offer₁ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    (ratesₛ 1) grade₁ depthₛ ((pricesₛ K_unpad).det 1)
  let pairs := src₁.times offer₁.2
  have hper : ∀ a : Fin A.spectrum.count,
      ∃ (o : «ι») (domain sample body : Set X) (f : ℝ),
        let e := site.chart o
        let T := WeightCarrierTable.integer A.output.weight A.output.label ((live).phase o) ((live).wavelength o)
        ((IsOpen domain ∧ body ⊆ sample ∧ sample ⊆ domain ∧
          domain ⊆ e.target ∧ e.symm '' body ⊆ site.window o) ∧
          tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body) ∧
        (ForcingJet N meshFine domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
         ForcingJet N meshFine domain sample (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f) ∧
        ((mixedGridLabel A.spectrum.labels a).support.card ≤ 1 → p ∈ e.symm '' body →
          mixedGridCell A.spectrum.labels a ∈ cells ∧ rate₁.Pays site.amplitude site.δ τ 2 f) ∧
        (2 ≤ (mixedGridLabel A.spectrum.labels a).support.card → p ∈ e.symm '' body →
          p ∈ tsupport (A.spectrum.partition (mixedGridCell A.spectrum.labels a)) ∧
          pairs.Pays site.amplitude site.δ τ 2 f) := by
    intro a
    by_cases hs : (mixedGridLabel A.spectrum.labels a).support.card ≤ 1
    · have hactive : (tsupport (A.spectrum.partition (mixedGridCell A.spectrum.labels a))).Nonempty := by
        have hsel : mixedGridLabel A.spectrum.labels a ∈
            A.spectrum.labels (mixedGridCell A.spectrum.labels a) :=
          (mixedGridIndex A.spectrum.labels a).2.property
        unfold RegisteredGridSpectrum.labels at hsel
        obtain ⟨_, _, _, w, hw, _⟩ := selectedReturnWordSet_spec hsel
        rw [hbody] at hw
        obtain ⟨x, hx, _⟩ := hw
        exact ⟨x, hx⟩
      obtain ⟨owner, D₀, B₀, u, f, op, inside, target, window, ball, carried, span, re, im, amount⟩ :=
        hharm a hs
      let e := site.chart owner
      let held := tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField
      let body := B₀ ∩ e.symm ⁻¹' held
      have hsupp : held ⊆ e.symm '' body := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := carried hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      have hdelta : site.δ = site.amplitude ^ (blockExponent r + 2 * samp.β) := by
        unfold MixedPhysicalSite.δ; rw [hwidth]
      have hclock : site.amplitude ^ (blockExponent r + 2 * samp.β) ≤ 2 * (u : ℝ) ^ 2 := by
        rw [← hdelta]; exact span
      have hprice : (u : ℝ) ^ 3 * f ≤ src₁.value site.amplitude
          (site.amplitude ^ (blockExponent r + 2 * samp.β)) τ 1 *
          site.amplitude ^ (-(growth₁ : ℝ) * τ) * (fixed₁ : ℝ) := by
        rw [← hdelta]
        have h1 : (u : ℝ) ^ 3 * f ≤ ((bookₛ K_actual).1 1).positiveRate.value site.amplitude site.δ
            ((parₛ K_actual).β + (parₛ K_actual).η) 1 *
            site.amplitude ^ (-(growth₁ : ℝ) * ((parₛ K_actual).β + (parₛ K_actual).η)) * (fixed₁ : ℝ) := amount
        rw [hsrcEq, hparEq] at h1
        exact h1
      obtain ⟨pay, first, second, spent⟩ := history_fine_return_home site.positive
        (Real.rpow_pos_of_pos site.positive _) hclock src₁ fixed₁ growth₁ hbelow re im hprice
      refine ⟨owner, D₀, B₀, body, pay,
        ⟨⟨op, inter_subset_left, inside, target, (Set.image_mono inter_subset_left).trans window⟩, hsupp⟩,
        ⟨first, second⟩, ?_, fun h => False.elim (Nat.not_succ_le_self 1 (h.trans hs))⟩
      intro _ htouched
      obtain ⟨x, hx, heq⟩ := htouched
      have hpHeld : p ∈ held := by rw [← heq]; exact hx.2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hactive, ball p hpHeld⟩, ?_⟩
      rw [hdelta]; exact spent
    · obtain ⟨o, D₀, S₀, B₀, f, geo, supp, mask, paid, rows⟩ := hmixed a (Nat.lt_of_not_ge hs)
      refine ⟨o, D₀, S₀, B₀, f, ⟨geo, supp⟩, ?_, fun h => False.elim (hs h), fun _ htouched => ⟨mask htouched, ?_⟩⟩
      · have hrow : ForcingJet N ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K_actual).β)),
              Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ D₀ S₀ _ f ∧
            ForcingJet N ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parₛ K_actual).β)),
              Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ D₀ S₀ _ f := rows
        rw [hparEq] at hrow
        exact hrow
      · have hp : (((bookₛ K_actual).1 1).positiveRate.times
              (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
                (ratesₛ 1) grade₁ depthₛ ((pricesₛ K_actual).det 1)).2).Pays
            site.amplitude site.δ ((parₛ K_actual).β + (parₛ K_actual).η) 2 f := paid
        rw [hsrcEq, hdetP, hparEq] at hp
        exact hp
  choose owner domain samples body fee hrows using hper
  let active := activeIntegerPacketModes site.chart owner body b z
  have hocc (a) (ha : a ∈ active) : p ∈ (site.chart (owner a)).symm '' body a :=
    (Finset.mem_filter.mp ha).2
  let combined := (singleCount.times rate₁).plus
    (mixedActiveSeedRate 3 (pricesₛ K_unpad).primaryCount (ForcingSeedRate.fixed cutsₛ) pairs)
  have hspent : combined.Pays site.amplitude site.δ τ 2 (∑ a ∈ active, fee a) :=
    history_fine_return_active site phase wave A.spectrum cover hrooms hoverlap
      τ hτnn (pricesₛ K_unpad).primaryCount singleCount rate₁ pairs hmany hloss p active fee cells
      hbill (fun a ha h => (hrows a).2.2.1 h (hocc a ha))
        (fun a ha h => (hrows a).2.2.2 h (hocc a ha))
  have hsmaller : (meshFine : ℝ) ≤ Real.sqrt (site.amplitude ^ blockExponent r) :=
    Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) samp.beta_pos.le)))
  have hunit : (meshFine : ℝ) ≤ 1 :=
    hsmaller.trans ((Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small
      (blockExponent_pos r).le)).trans_eq Real.sqrt_one)
  have htrans := (K_unpad.physicalAtlasPrices_spec live r m₀).2.2 1 2
  obtain ⟨O, f, op, hit, target, observed, total⟩ :=
    MixedPhysicalWeight.returned_velocity_mode_window A.output site phase wave N meshFine hunit
      owner domain samples body (fun a => (hrows a).1.1) (fun a => (hrows a).1.2)
      fee (fun a => (hrows a).2.1) ((pricesₛ K_unpad).chart 1) htrans combined τ 2 b z hz hspent
  have hmeanZeroField : (finiteNormalMean Finset.univ A.mean.summands).field = 0 := by
    change ∑ u : Fin A.mean.count, (A.mean.summands u).field = 0
    refine Finset.sum_eq_zero fun u _ => False.elim ?_
    exact (Nat.not_lt_zero u.val) (hcount ▸ u.isLt)
  have hmeanZeroDeriv : ∀ l ≤ N,
      (meshFine : ℝ) ^ l * ‖iteratedFDeriv ℝ (l + 1)
        ((finiteNormalMean Finset.univ A.mean.summands).field ∘ ((site.chart b).symm : X → M)) z‖ ≤ 0 := by
    intro l _
    rw [hmeanZeroField]
    have h0 : ((0 : M → CriticalEmbedding.E (criticalDim n)) ∘ ((site.chart b).symm : X → M)) =
        fun _ : X => (0 : CriticalEmbedding.E (criticalDim n)) := rfl
    rw [h0, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l)]
    simp only [Pi.zero_apply, norm_zero, mul_zero, le_refl]
  have hpaidMean : (K_unpad.mean 1).Pays site.amplitude site.δ τ 2 0 :=
    ⟨le_rfl, (K_unpad.mean 1).value_nonneg site.positive.le (Real.rpow_nonneg site.positive.le _) τ 2⟩
  obtain ⟨fees, htab, hprice⟩ := MixedPhysicalWeight.returned_velocity_window_of_modes
    A.output site phase wave N meshFine (K_unpad.mean 1)
    ((ForcingSeedRate.fixed ((pricesₛ K_unpad).chart 1)).times combined)
    hτnn 2 b z 0 hpaidMean hmeanZeroDeriv O f op hit target observed total
  have hbookUp := history_fine_return_book (q := q) j β basis site.atlas winₛ r m₀ rawRates K_unpad 1 singleCount rate₁
  have hlossUp : (singleCount.times rate₁).loss ≤
      max (K_unpad.mean 1).loss
        (mixedActiveSeedRate 3 (pricesₛ K_unpad).primaryCount (ForcingSeedRate.fixed cutsₛ) pairs).loss := by
    have hraw := history_fine_return_loss (q := q) j β basis site.atlas winₛ r m₀ rawRates K_unpad
      hzero hinit hreserve 1 (s := 2 * depthₛ + 2) le_rfl
    have hcnt : singleCount.loss = (pricesₛ K_unpad).primaryCount.loss := by
      change 0 + (pricesₛ K_unpad).primaryCount.loss = _; exact zero_add _
    have hrt : rate₁.loss = src₁.loss + growth₁ := rfl
    have hprod : (singleCount.times rate₁).loss = (pricesₛ K_unpad).primaryCount.loss + (src₁.loss + growth₁) := by
      change singleCount.loss + rate₁.loss = _; rw [hcnt, hrt]
    rw [hprod]
    exact (add_le_add le_rfl (add_le_add le_rfl hgrowth₁)).trans hraw
  have hbookEq : (bookₛ last₁).2 2 =
      (K_unpad.mean 1).plus ((ForcingSeedRate.fixed ((pricesₛ K_unpad).chart 1)).times combined) :=
    hbookUp.2.2.2 hlossUp
  refine ⟨O, fees, op, hit, target, htab, ?_⟩
  rw [hbookEq]
  exact hprice

set_option linter.constructorNameAsVariable false in
/-- **Unpadded stage-1 velocity recovery at the unified `twoTierSampling`**:
When `A_Z` is solved on `middle₁Padded` (at the unified `sampling = twoTierSampling`) and has
zero mean (`A_Z.mean.count = 0`, automatic from `selectedQuadratic_cubicMeanData`), its output
`A_Z.output` satisfies `observedVelocityWindow` at the **unpadded** `((bookₛ last₁).2 2)` rate
and unified `sampling` — so `mixedFourthZeroTensor` never sees `M₁_pad`! -/
theorem twoTier_zeroMean_stage1_unpadded_velocity
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (cost₁ : NativeGridSeedCosts)
    (hzero : (cost₁.mean 0).loss = 0)
    (hinit : cost₁.primary.loss = cost₁.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (hreserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost₁.mean 1).loss)
    (extra₀ fixed₁ growth₁ C_P : ℝ≥0)
    (hgrowth₁ : growth₁ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    {U V Z : MixedPhysicalWeight Reg n M} :
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let singleCount := historyFineCellRate «ι» n (pricesₛ middle₁).primaryCount
    let src₁ := ((bookₛ middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ growth₁
    let extra₁ := (pricesₛ middle₁).chart 1 * (singleCount.times rate₁).coefficient
    let last₁ := historyFineReturnBook middle₁ 1 extra₁
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis site.atlas winₛ
      r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis site.atlas winₛ
      r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates mid₁p U V Z 1 Cut),
    A.mean.count = 0 →
    HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates mid₁p A →
    ∀ (cover : MixedPrimaryCover (live) U),
      roomPaletteBound site phase wave A.spectrum cover →
      (∀ x, (A.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) →
      cover.countRate ≤ cost₁.primaryCount.coefficient →
      (cover.loss : ℝ) ≤ (cost₁.primaryCount.loss : ℝ) * (samp.β + samp.η) →
      ∀ (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ),
        Injective (fun c => (A.spectrum.origin c, idx c)) →
        (∀ c, A.spectrum.body c = site.chart (A.spectrum.origin c) '' tsupport (A.spectrum.partition c)) →
        site.exponent = blockExponent r + 2 * samp.β →
        HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave r m₀ rawRates
          mid₁p A origin mesh idx fixed₁ growth₁ →
        ∀ b z, z ∈ site.obs b →
          (live).observedVelocityWindow A.output b (quarticFeedbackSourceOrder m₀ depthₛ 2)
            meshFine ((bookₛ last₁).2 2) (samp.β + samp.η) 2 z := by
  intro middle₁ singleCount src₁ rate₁ extra₁ last₁ mid₁p samp meshFine A
    hcount hfine cover hrooms hoverlap hmany hloss origin mesh idx hunique hbody hwidth hharm b z hz
  have hparEq : parₛ mid₁p = samp :=
    (twoTier_same_sampling_eq (q := q) j β basis site.atlas winₛ
      r m₀ rawRates cost₁ extra₀ extra₁ C_P).2.1
  have hearly := twoTier_padded_preserves_early_stages (q := q) j β basis site.atlas winₛ
    r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hmidZero : (middle₁.mean 0).loss = 0 := by
    simpa [middle₁, historyFineReturnBook] using hzero
  have hmidRes : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (middle₁.mean 1).loss := by
    simpa [middle₁, historyFineReturnBook] using hreserve
  exact zeroMean_stage1_velocity_of_book_match (q := q) j β basis site phase wave r m₀ rawRates
    mid₁p middle₁ samp hparEq hearly.2.2.2.2.2.2.1 rfl hmidZero hinit hmidRes
    fixed₁ growth₁ hgrowth₁ A hcount hfine cover hrooms hoverlap hmany hloss
    origin mesh idx hunique hbody hwidth hharm b z hz

end SiteStage1

section UnifiedCap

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
local notation "ratesₛ" => (fun t : Fin 3 => (rawRates t).buffered)
local notation "cutsₛ" => nativeGridCountRate «ι» n
local notation:max "pricesₛ" K:arg =>
  (NativeGridSeedCosts.physicalAtlasPrices K atlas win.window win.closed win.inside r m₀)
local notation:max "bookₛ" K:arg =>
  (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesₛ K) cutsₛ)

/-- **Unified pre-state amplitude entry cap** across ALL FIVE books
(`cost₁Padded`, `middle₁Padded`, `last₁Padded`, `cost₂`, `cost₂Final`), PLUS the tight-amplitude
fourth-order normalization contraction (`coeff * h^τ ≤ 1`) and stage-2 `M_fine` movement margin
(`C_M * h^(1/40 - 2 * L_A * τ) ≤ 3`). -/
theorem exists_twoTier_unified_cap
    (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0) (fraction : Pos) (C_M : ℝ≥0) :
    let K₁p := twoTierCost₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let last₁p := twoTierLast₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂ := twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂f := twoTierCost₂Final (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let L_A := twoTierTightLoss (q := q) j β basis atlas win r m₀ rawRates cost₁
    let last₁ := historyFineReturnBook (historyFineReturnBook cost₁ 0 extra₀) 1 extra₁
    let fourthRate := quarticGramSeedRate (quarticFeedbackSourceOrder m₀ depthₛ 2)
      ((bookₛ last₁).2 0) ((bookₛ last₁).2 1) ((bookₛ last₁).2 2) 2
    let amount := historyFineWeightQuote (q := q) j β basis atlas win r m₀ rawRates
    let entry := fun K => pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis atlas win r m₀ rawRates K fraction
    let cap := max 1 (max (amount K₁p) (max (amount mid₁p) (max (amount last₁p) (max (amount K₂) (amount K₂f)))))
    ∃ limit : Pos,
      (limit : ℝ) ≤ entry K₁p ∧ (limit : ℝ) ≤ entry mid₁p ∧ (limit : ℝ) ≤ entry last₁p ∧
      (limit : ℝ) ≤ entry K₂ ∧ (limit : ℝ) ≤ entry K₂f ∧
      amount K₁p ≤ cap ∧ amount mid₁p ≤ cap ∧ amount last₁p ≤ cap ∧
      amount K₂ ≤ cap ∧ amount K₂f ≤ cap ∧
      (∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
        ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * h ^ gain ≤ 1) ∧
      (∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
        (fourthRate.coefficient : ℝ) * h ^ τ ≤ 1) ∧
      (∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
        (C_M : ℝ) * h ^ (1 / 40 - ((2 * L_A : ℝ≥0) : ℝ) * τ) ≤ 3) := by
  intro K₁p mid₁p last₁p K₂ K₂f samp τ L_A last₁ fourthRate amount entry cap
  let uOne : Pos := ⟨1, one_pos⟩
  obtain ⟨lim1, hE1a, hE1b, hE1c, _, _, _, _⟩ :=
    history_fine_return_gate (q := q) j β basis atlas win r m₀ rawRates K₁p mid₁p last₁p fraction uOne
  obtain ⟨lim2, hE2a, hE2b, _, _, _, _, _⟩ :=
    history_fine_return_gate (q := q) j β basis atlas win r m₀ rawRates K₂ K₂f K₂f fraction uOne
  have hτpos : 0 < τ := add_pos samp.beta_pos samp.eta_pos
  have hres := twoTier_tightAmplitude_reserves (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hmargin : 0 < 1 / 40 - ((2 * L_A : ℝ≥0) : ℝ) * τ := by linarith [hres.1]
  -- Contraction cap for `(fourthRate.coefficient : ℝ) * h ^ τ ≤ 1`
  let B₄ : ℝ := max 1 (fourthRate.coefficient : ℝ)
  have hB₄ : 0 < B₄ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let cap₄ : ℝ := (1 / B₄) ^ τ⁻¹
  have hcap₄ : 0 < cap₄ := Real.rpow_pos_of_pos (div_pos zero_lt_one hB₄) _
  -- Contraction cap for `(C_M : ℝ) * h ^ (1 / 40 - 2 * L_A * τ) ≤ 3`
  let B_M : ℝ := max 1 (C_M : ℝ)
  have hB_M : 0 < B_M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let cap_M : ℝ := (3 / B_M) ^ (1 / 40 - ((2 * L_A : ℝ≥0) : ℝ) * τ)⁻¹
  have hcap_M : 0 < cap_M := Real.rpow_pos_of_pos (div_pos (by norm_num) hB_M) _
  -- Contraction cap for unified `cap * h ^ (1 / 40) ≤ 1`
  have hcapPos : 0 < cap := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let cap_G : ℝ := (1 / cap) ^ (40 : ℝ)
  have hcap_G : 0 < cap_G := Real.rpow_pos_of_pos (div_pos zero_lt_one hcapPos) _
  let lim : Pos := ⟨min (min (lim1 : ℝ) (lim2 : ℝ)) (min (min cap₄ cap_M) (min cap_G 1)), by
    exact lt_min (lt_min lim1.property lim2.property)
      (lt_min (lt_min hcap₄ hcap_M) (lt_min hcap_G zero_lt_one))⟩
  have hle1 : (lim : ℝ) ≤ (lim1 : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
  have hle2 : (lim : ℝ) ≤ (lim2 : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
  have hle4 : (lim : ℝ) ≤ cap₄ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hleM : (lim : ℝ) ≤ cap_M := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hleG : (lim : ℝ) ≤ cap_G := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hleOne : (lim : ℝ) ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨lim, hle1.trans hE1a, hle1.trans hE1b, hle1.trans hE1c, hle2.trans hE2a, hle2.trans hE2b,
    (le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _),
    ?_, ?_, ?_⟩
  · intro h hp hle coeff gain hcoeff hgain
    have h1 : h ≤ 1 := hle.trans hleOne
    have hpow : h ^ (1 / 40 : ℝ) ≤ 1 / cap := by
      have hb := Real.rpow_le_rpow hp.le (hle.trans hleG) (by norm_num : (0 : ℝ) ≤ 1 / 40)
      dsimp only [cap_G] at hb
      rw [← Real.rpow_mul (div_pos zero_lt_one hcapPos).le,
        show (40 : ℝ) * (1 / 40 : ℝ) = 1 by norm_num, Real.rpow_one] at hb
      exact hb
    calc
      coeff * h ^ gain ≤ cap * h ^ gain := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hp.le _)
      _ ≤ cap * h ^ (1 / 40 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hp h1 hgain) hcapPos.le
      _ ≤ cap * (1 / cap) := mul_le_mul_of_nonneg_left hpow hcapPos.le
      _ = 1 := by field_simp [hcapPos.ne']
  · intro h hp hle
    have hpow : h ^ τ ≤ 1 / B₄ := by
      have hb := Real.rpow_le_rpow hp.le (hle.trans hle4) hτpos.le
      dsimp only [cap₄] at hb
      rwa [Real.rpow_inv_rpow (div_pos zero_lt_one hB₄).le hτpos.ne'] at hb
    calc
      (fourthRate.coefficient : ℝ) * h ^ τ ≤ B₄ * h ^ τ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _)
      _ ≤ B₄ * (1 / B₄) := mul_le_mul_of_nonneg_left hpow hB₄.le
      _ = 1 := by field_simp [hB₄.ne']
  · intro h hp hle
    have hpow : h ^ (1 / 40 - ((2 * L_A : ℝ≥0) : ℝ) * τ) ≤ 3 / B_M := by
      have hb := Real.rpow_le_rpow hp.le (hle.trans hleM) hmargin.le
      dsimp only [cap_M] at hb
      rwa [Real.rpow_inv_rpow (div_pos (by norm_num) hB_M).le hmargin.ne'] at hb
    calc
      (C_M : ℝ) * h ^ (1 / 40 - ((2 * L_A : ℝ≥0) : ℝ) * τ) ≤
          B_M * h ^ (1 / 40 - ((2 * L_A : ℝ≥0) : ℝ) * τ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _)
      _ ≤ B_M * (3 / B_M) := mul_le_mul_of_nonneg_left hpow hB_M.le
      _ = 3 := by field_simp [hB_M.ne']

#print axioms forcingSeedRate_pays_mono
#print axioms observedVelocityWindow_mono_rate
#print axioms pricedGridParameters_eq_of_bookTotalLossNN_eq
#print axioms twoTier_same_sampling_eq
#print axioms twoTier_padded_preserves_early_stages
#print axioms twoTier_tightAmplitude_reserves
#print axioms twoTier_slot1_and_slot2_dominance
#print axioms twoTier_zeroMean_stage1_unpadded_velocity
#print axioms exists_twoTier_unified_cap

end UnifiedCap

end CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget

namespace CriticalEmbedding.Feedback.Neon2TwoTierAtomicClosure

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers


/-- Concrete pre-state base book `NativeGridSeedCosts` satisfying ALL two-tier book invariants
unconditionally (`hzero`, `hinit`, `hreserve`, `hmove*`, `herr*`, `hdet*`). -/
def twoTierBaseCost (n r m₀ : ℕ) (C_prim C_cnt L_cnt C_mean0 : ℝ≥0)
    (fee : ℝ) (hfee : 1 ≤ fee) : NativeGridSeedCosts where
  mask := fun _ => ForcingSeedRate.fixed 1
  primary := ⟨C_prim, L_cnt + ((quarticFeedbackOrder m₀ (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0)⟩
  primaryCount := ⟨C_cnt, L_cnt⟩
  mean := fun t =>
    if t = 0 then ⟨C_mean0, 0⟩
    else ⟨1, ((8 * (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0)⟩
  chart := fun _ => 1
  determinant := fun _ => ⟨2 * fee, by linarith⟩
  meanMovement := fun _ => 3
  meanError := fun _ => 3

theorem twoTierBaseCost_invariants (n r m₀ : ℕ) (C_prim C_cnt L_cnt C_mean0 : ℝ≥0)
    (fee : ℝ) (hfee : 1 ≤ fee) :
    let K := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
    let depthₛ := nativeGridFeedbackDepth n r
    (K.mean 0).loss = 0 ∧
    K.primary.loss = K.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0) ∧
    ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (K.mean 1).loss ∧
    (∀ i : Fin 3, (K.meanMovement i : ℝ) = 3) ∧
    (∀ i : Fin 3, (K.meanError i : ℝ) = 3) ∧
    (∀ i : Fin 3, 2 * fee ≤ (K.det i : ℝ)) := by
  intro K depthₛ
  refine ⟨rfl, rfl, ?_, fun _ => by norm_num [K, twoTierBaseCost],
    fun _ => by norm_num [K, twoTierBaseCost], fun _ => le_rfl⟩
  simpa only [K,twoTierBaseCost,show (1 : Fin 2) ≠ 0 by decide,ite_false] using
    (le_refl ((8*(quarticFeedbackBase m₀ depthₛ 0+3):ℕ):ℝ≥0))

#print axioms twoTierBaseCost
#print axioms twoTierBaseCost_invariants

end CriticalEmbedding.Feedback.Neon2TwoTierAtomicClosure
