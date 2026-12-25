import CriticalEmbedding.Feedback.Neon2TwoBandDrivenClosure

/-! Elect the common two-band sampling parameter before the coefficient quote.
The loss inventory is exact; positivity caps still have to be purchased using the
actual coefficients, not the dummy coefficients used by the election. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2RootSamplingLossTransport

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2TwoBandDrivenClosure

section

variable {ι M S : Type*} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  [Fintype ι] [DecidableEq ι]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (atlas : BufferedScalarAtlas ι n M) (win : MixedPriceGeometry atlas)

local notation "Reg" => (ℕ ⊕ ℕ)

section FixedStage

variable (r m : ℕ) (rate : Fin 3 → MixedInverseRates)

local notation "depth" => nativeGridFeedbackDepth n r
local notation:max "rates" R:arg => (fun t : Fin 3 => (R t).buffered)
local notation "cuts" => nativeGridCountRate ι n
local notation:max "prices" K:arg =>
  (NativeGridSeedCosts.physicalAtlasPrices K atlas win.window win.closed win.inside r m)
local notation:max "book" R:arg K:arg =>
  (prepaidGridBook (κ := Reg) («ι» := ι) (q := q) (M := M) j dual basis m depth (rates R) (prices K) cuts)

omit [CompactSpace M] in
private theorem book_loss_congr (rate' : Fin 3 → MixedInverseRates) {K K' : NativeGridSeedCosts}
    (hp : K.primary.loss = K'.primary.loss)
    (hc : K.primaryCount.loss = K'.primaryCount.loss)
    (hm : ∀ i, (K.mean i).loss = (K'.mean i).loss) :
    ∀ i, ((book rate K).1 i).loss = ((book rate' K').1 i).loss ∧
      ((book rate K).2 i).loss = ((book rate' K').2 i).loss :=
  Coefficients.FlagStarRows.SmallPaths.original_prepaid_grid_book_losses
    (Key₁ := Reg) (Atlas₁ := ι) (codim₁ := q) (Manifold₁ := M)
    j dual basis m depth (rates rate) (rates rate') (prices K) (prices K') cuts cuts
    (fun _ => rfl) hp hc hm

omit [CompactSpace M] in
private theorem return_book_loss (K : NativeGridSeedCosts) (t : Fin 2) (x : ℝ≥0)
    (i : Fin 3) :
    ((book rate (historyFineReturnBook K t x)).2 i).loss = ((book rate K).2 i).loss := by
  have hm (a : Fin 2) : ((historyFineReturnBook K t x).mean a).loss = (K.mean a).loss := by
    unfold historyFineReturnBook
    by_cases h : a = t <;> simp [h]
  exact (book_loss_congr (q := q) j dual basis atlas win r m rate rate rfl rfl hm i).2

/-- Replacing the numerical prices, including the inverse rate, changes
neither sampling exponent if the three seed-book losses remain fixed. -/
omit [CompactSpace M] in
theorem pricedGridParameters_eq_of_fixed_losses
    (rate' : Fin 3 → MixedInverseRates) {K K' : NativeGridSeedCosts}
    (hp : K.primary.loss = K'.primary.loss)
    (hc : K.primaryCount.loss = K'.primaryCount.loss)
    (hm : ∀ i, (K.mean i).loss = (K'.mean i).loss) :
    pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win r m rate K =
      pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win r m rate' K' := by
  unfold pricedGridParameters
  exact Coefficients.FlagStarRows.SmallPaths.original_native_grid_parameters_of_losses
    (Key₁ := Reg) (Atlas₁ := ι) (codim₁ := q) (Manifold₁ := M)
    j dual basis r m (rates rate) (rates rate') (prices K) (prices K') cuts cuts
    (fun _ => rfl) hp hc hm

/-- Replacing the dummy rates and fees by actual rates and fees leaves the
unified stage parameters identical if the base seed-book losses are unchanged.
The two return surcharges and the right primary tariff may be chosen later. -/
omit [CompactSpace M] in
theorem twoTierSampling_eq_of_fixed_losses
    (rate' : Fin 3 → MixedInverseRates) {K K' : NativeGridSeedCosts}
    (hp : K.primary.loss = K'.primary.loss)
    (hc : K.primaryCount.loss = K'.primaryCount.loss)
    (hm : ∀ i, (K.mean i).loss = (K'.mean i).loss)
    (a b c a' b' c' : ℝ≥0) :
    twoTierSampling (q := q) j dual basis atlas win r m rate K a b c =
      twoTierSampling (q := q) j dual basis atlas win r m rate' K' a' b' c' := by
  let A := twoTierCost₂ (q := q) j dual basis atlas win r m rate K a b c
  let A' := twoTierCost₂ (q := q) j dual basis atlas win r m rate' K' a' b' c'
  have base := book_loss_congr (q := q) j dual basis atlas win r m rate rate' hp hc hm
  have later := return_book_loss (q := q) j dual basis atlas win r m
  have haux : twoTierAuxPrimaryLoss (q := q) j dual basis atlas win r m rate K =
      twoTierAuxPrimaryLoss (q := q) j dual basis atlas win r m rate' K' := by
    unfold twoTierAuxPrimaryLoss twoTierTightLoss
    rw [hp, (base 2).1]
  have hmean (i : Fin 2) : (A.mean i).loss = (A'.mean i).loss := by
    by_cases h : i = 0
    · subst i
      change (max ((book rate (historyFineReturnBook K 0 a)).2 1).loss
        (twoTierAuxPrimaryLoss (q := q) j dual basis atlas win r m rate K)) =
        max ((book rate' (historyFineReturnBook K' 0 a')).2 1).loss
          (twoTierAuxPrimaryLoss (q := q) j dual basis atlas win r m rate' K')
      rw [later rate K 0 a 1, later rate' K' 0 a' 1, (base 1).2, haux]
    · dsimp only [A, A', twoTierCost₂]
      simp only [if_neg h]
      change max ((book rate (historyFineReturnBook (historyFineReturnBook K 0 a) 1 b)).2 2).loss (K.mean 1).loss =
        max ((book rate' (historyFineReturnBook (historyFineReturnBook K' 0 a') 1 b')).2 2).loss (K'.mean 1).loss
      rw [later rate (historyFineReturnBook K 0 a) 1 b 2, later rate K 0 a 2,
        later rate' (historyFineReturnBook K' 0 a') 1 b' 2, later rate' K' 0 a' 2,
        (base 2).2, hm 1]
  change pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win r m rate A =
    pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win r m rate' A'
  exact pricedGridParameters_eq_of_fixed_losses (q := q) j dual basis atlas win r m rate rate'
    hp hc hmean

end FixedStage

/-- Stage A of the root entrance needs a sampling schedule, not a numerical
fee schedule. The grade here is the deterministic grade subsequently read
from the selected observed block. -/
def rootSamplingSchedule
    (rate : ℕ → Fin 3 → MixedInverseRates) (countLoss : ℕ → ℝ≥0) (r : ℕ) :
    PhysicalFeedbackParameters n r :=
  let m := Checks.outputGrade (blockExponent (r + 1))
  twoTierSampling (q := q) j dual basis atlas win r m (rate r)
    (twoTierBaseCost n r m 0 0 (countLoss r) 0 1 le_rfl) 0 0 0

/-- Exact Stage-B rewrite for the solver's actual selected grade and fees.
This transports the *parameter* and hence both widths, rather than changing
the reached state, the rates, or an installed field. -/
theorem rootSamplingSchedule_eq_executedBook
    (rate : ℕ → Fin 3 → MixedInverseRates) (countLoss : ℕ → ℝ≥0)
    (r m : ℕ) (actualRate : Fin 3 → MixedInverseRates)
    (grade : m = Checks.outputGrade (blockExponent (r + 1)))
    (C_prim C_cnt C_mean₀ a b c : ℝ≥0) (fee : ℝ) (hfee : 1 ≤ fee) :
    rootSamplingSchedule (q := q) j dual basis atlas win rate countLoss r =
      twoTierSampling (q := q) j dual basis atlas win r m actualRate
        (twoTierBaseCost n r m C_prim C_cnt (countLoss r) C_mean₀ fee hfee) a b c := by
  subst m
  unfold rootSamplingSchedule
  exact twoTierSampling_eq_of_fixed_losses (q := q) j dual basis atlas win r
    (Checks.outputGrade (blockExponent (r + 1))) (rate r) actualRate rfl rfl (fun _ => rfl)
    0 0 0 a b c

/-- The Band-1 producer requires a calibrated spatial seed while retaining
zero mean-0 loss. Its input is the padded *first-tier* book, not the
second-tier execution book. The calibration preserves both primary losses
and the padded mean losses, so the parametrization is exactly the one
selected before the amplitude cap. -/
theorem rootSamplingSchedule_eq_bandOneCalibration
    {Test : Type*} [Fintype Test]
    (rate : ℕ → Fin 3 → MixedInverseRates) (countLoss : ℕ → ℝ≥0)
    (r m : ℕ) (actualRate : Fin 3 → MixedInverseRates)
    (grade : m = Checks.outputGrade (blockExponent (r + 1)))
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (hcount : countLoss r = (n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent)
    (C_prim C_cnt C_mean₀ a b c : ℝ≥0) (fee : ℝ) (hfee : 1 ≤ fee) :
    let cost := twoTierBaseCost n r m C_prim C_cnt (countLoss r) C_mean₀ fee hfee
    let pad := twoTierCost₁Padded (q := q) j dual basis atlas win r m actualRate cost a b c
    let actual := Coefficients.FlagStarRows.SmallPaths.calibratedSpatialMomentGaussianSeedCosts
      pad atlas win r m 1 1 dimension exponent 1 1 1 1
    (pad.mean 0).loss = 0 ∧
    rootSamplingSchedule (q := q) j dual basis atlas win rate countLoss r =
      pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win r m actualRate actual := by
  intro cost pad actual
  have losses := Coefficients.FlagStarRows.SmallPaths.calibratedSpatialMomentGaussianSeedCosts_losses
    pad atlas win r m 1 1 dimension exponent 1 1 1 1
  have count : pad.primaryCount.loss = actual.primaryCount.loss := hcount.trans losses.1.symm
  have prim : pad.primary.loss = actual.primary.loss := by
    change countLoss r + (quarticFeedbackOrder m (nativeGridFeedbackDepth n r) : ℕ) =
      actual.primary.loss
    rw [hcount]
    exact losses.2.1.symm
  have same := pricedGridParameters_eq_of_fixed_losses (q := q) j dual basis atlas win r m
    actualRate actualRate prim count (fun i => (losses.2.2 i).symm)
  have padded := (twoTier_same_sampling_eq (q := q) j dual basis atlas win r m
    actualRate cost a b c).1
  have schedule := rootSamplingSchedule_eq_executedBook (q := q) j dual basis atlas win
    rate countLoss r m actualRate grade C_prim C_cnt C_mean₀ a b c fee hfee
  refine ⟨?_, (schedule.trans padded.symm).trans same⟩
  simp [pad, cost, twoTierCost₁Padded, twoTierBaseCost]

end

end CriticalEmbedding.Feedback.Neon2RootSamplingLossTransport
end
