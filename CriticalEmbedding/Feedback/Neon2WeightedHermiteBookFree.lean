import CriticalEmbedding.Feedback.Neon2WeightedHermiteClosure

/-!
# Book-Free Scale-Free Weighted Single-Letter Owner Solve (`Neon2WeightedHermiteBookFree`)

Cleanly isolates `raw_driven_weighted_ownerSolve_of_room_and_folded_source` from the 2500-line
`Neon2WeightedHermiteClosure.lean` with:
- Pure closed `.choose`-backed definitions (`weightedPrestateKslow`, `weightedPrestateCerr`) so NO
  `obtain`/`let` fvar ever enters nested existential witnesses,
- Flat worker theorem `raw_driven_weighted_ownerSolve_core` (ZERO nested `∃`),
- `{Cut : Type uCut} [Fintype Cut]` quantified INSIDE `∀ site` (so `(K_slow, entryCap, C_err)` are
  100% independent of `Cut`, matching `Neon2MainDrivenStages.lean` verbatim!).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical ComplexConjugate

universe uM uHost uIdx uCut

namespace CriticalEmbedding.Feedback.Neon2WeightedHermiteBookFree

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.NewBatch08
open CriticalEmbedding.NewBatch09
open CriticalEmbedding.Feedback
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2UnifiedBudget
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic
open CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve
open CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows
open CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
open CriticalEmbedding.Feedback.Neon2WeightedHermiteClosure
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open GlobalEmbedding.Continuation
open GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

section BookFreeOwnerSolve

variable {n q : ℕ} {M : Type uM} {idx : Type uIdx}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [Fintype idx] [DecidableEq idx]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "S₀" => StressCoordinateModel n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ ⊕ ℕ)

/-- Explicit raw slow-envelope constant. -/
def weightedPrestateKslowRaw
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (depth grade_hi L₂ : ℕ)
    (B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ Cχ C_row C_prof_max : ℝ)
    (cost_d feed_d : Fin (depth + 1) → ℝ) : ℝ :=
  let C_row_u : ℝ := (Real.sqrt 2) ^ L₂ * C_row
  let feed_eff : Fin (depth + 1) → ℝ := fun m ↦ feed_d m * (C_prof_max * C_row_u)
  registeredFineSlowLiftPrice j (criticalDim n - n) (grade_hi + 3) cG G₀ Cχ (freq : ℝ) Bβ B_row I_row *
      (∑ m : Fin (depth + 1), (registeredTerminalDrive cost_d feed_eff m.val + feed_eff m)) +
    forcedNormalLiftPrice (criticalDim n - n) (grade_hi + 3) B_row I_row * C_row_u

/-- Explicit `ℝ≥0` slow-envelope constant (100% independent of `costBook` and `Cut`). -/
def weightedPrestateKslow
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (depth grade_hi P_out L₂ : ℕ)
    (B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ Cχ C_row C_prof_max : ℝ)
    (cost_d feed_d : Fin (depth + 1) → ℝ) : ℝ≥0 :=
  (max 0 ((6 : ℝ) ^ P_out *
    weightedPrestateKslowRaw j depth grade_hi L₂ B_row I_row freq Bβ cG G₀ Cχ C_row C_prof_max cost_d feed_d)).toNNReal

/-- Explicit `ℝ≥0` owner-strain error constant (depends only on `src.coefficient`, independent of `Cut`). -/
def weightedPrestateCerr
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (depth grade₀ L₂ : ℕ)
    (B_row I_row : ℝ) (freq : ℝ≥0) (C_row : ℝ)
    (cost_d feed_d : Fin (depth + 1) → ℝ)
    (srcCoeff : ℝ≥0) : ℝ≥0 :=
  let C_row_u : ℝ := (Real.sqrt 2) ^ L₂ * C_row
  (max 0 (registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
    (2 * registeredTerminalDrive cost_d feed_d (depth + 1) * C_row_u * (srcCoeff : ℝ)))).toNNReal

/-- Closed pre-state grid helper for `Neon2WeightedHermiteBookFree` (semireducible `def` avoids `whnf` unfolding explosion). -/
def weightedDoubleGrid (n : ℕ) (M : Type uM)
    [TopologicalSpace M] [T2Space M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang) :=
  (exists_slot_double_rows_rectangle.{uM, uHost} (n := n) (M := M)
    (qFrame := criticalDim n - n) (Vg := StressCoordinateModel n) floor cap_ang hfloor hcap_ang).choose

/-- Closed pre-state gate constant `Cχ` (semireducible `def` avoids `whnf` unfolding explosion). -/
def weightedGateCχ (n : ℕ) (M : Type uM)
    [TopologicalSpace M] [T2Space M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    (r grade_hi P_out : ℕ) (par : PhysicalFeedbackParameters n r)
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang) : ℝ :=
  (prestate_nested_gate_jet_price n (2 * nativeGridFeedbackDepth n r + 1)
    (fun m : ℕ ↦ registeredPrimaryOrder (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang)
      (registeredPrimarySectionSlots (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang))
      (max 7 (max 1 (historyProfileMoments par))) (max (grade_hi + 3) P_out)
      (2 * nativeGridFeedbackDepth n r + 1 + 1 - m))).choose

private theorem weightedGateCχ_spec (n : ℕ) (M : Type uM)
    [TopologicalSpace M] [T2Space M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    (r grade_hi P_out : ℕ) (par : PhysicalFeedbackParameters n r)
    (floor cap_ang : ℝ) (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang) :
    1 ≤ weightedGateCχ.{uM, uHost} n M r grade_hi P_out par floor cap_ang hfloor hcap_ang ∧
    ∀ (c : CriticalEmbedding.E n) (b : {s : ℝ // 0 < s}),
      ∃ gate : ℕ → CriticalEmbedding.E n → ℝ,
        (∀ m, ContDiff ℝ ∞ (gate m)) ∧ (∀ m, HasCompactSupport (gate m)) ∧
        (∀ m, tsupport (gate m) ⊆ closedBall c (b : ℝ)) ∧
        (∀ m, ∀ x ∈ closedBall c ((b : ℝ) / 2), gate m x = 1) ∧
        (∀ m, ∀ x ∈ tsupport (gate m), gate (m + 1) x = 1) ∧
        (∀ m : Fin (2 * nativeGridFeedbackDepth n r + 1 + 1),
          ForcingJet
            (registeredPrimaryOrder (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang)
              (registeredPrimarySectionSlots (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang))
              (max 7 (max 1 (historyProfileMoments par))) (max (grade_hi + 3) P_out)
              (2 * nativeGridFeedbackDepth n r + 1 + 1 - m.val) + 1)
            b univ univ (gate m.val)
            (weightedGateCχ.{uM, uHost} n M r grade_hi P_out par floor cap_ang hfloor hcap_ang)) :=
  (prestate_nested_gate_jet_price n (2 * nativeGridFeedbackDepth n r + 1)
    (fun m : ℕ ↦ registeredPrimaryOrder (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang)
      (registeredPrimarySectionSlots (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang))
      (max 7 (max 1 (historyProfileMoments par))) (max (grade_hi + 3) P_out)
      (2 * nativeGridFeedbackDepth n r + 1 + 1 - m))).choose_spec

/-- Closed pre-state delayed-Hermite iteration triple `(cost_d, feed_d, C_prof_max)`. -/
def weightedIterCostD {n : ℕ} {M : Type uM}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (r grade_hi P_out : ℕ) (par : PhysicalFeedbackParameters n r)
    (floor cap_ang B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ B_gram B_comp B_left : ℝ)
    (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left) :
    Fin (2 * nativeGridFeedbackDepth n r + 1 + 1) → ℝ :=
  (exists_finite_delayed_hermite_iteration_weighted.{uM, uHost, 0} (M := M)
    j r (2 * nativeGridFeedbackDepth n r + 1)
    (max 7 (max 1 (historyProfileMoments par))) (max 1 (historyProfileMoments par))
    (max (grade_hi + 3) P_out) (by have := nativeGridFeedbackDepth_ge_one n r; omega)
    (le_max_left 7 _) (le_max_right 7 _) (by omega)
    floor cap_ang B_row I_row (freq : ℝ) Bβ cG G₀
    (weightedGateCχ.{uM, uHost} n M r grade_hi P_out par floor cap_ang hfloor hcap_ang)
    B_gram B_comp B_left (128 * Real.sqrt 2 / 33 : ℝ)
    hfloor hcap_ang hB0 hI0 (NNReal.coe_nonneg freq) hβ0 hcG hG₀
    (zero_le_one.trans (weightedGateCχ_spec.{uM, uHost} n M r grade_hi P_out par floor cap_ang hfloor hcap_ang).1)
    hBg0 hBc0 hBl0 (by positivity)).choose

def weightedIterFeedD {n : ℕ} {M : Type uM}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (r grade_hi P_out : ℕ) (par : PhysicalFeedbackParameters n r)
    (floor cap_ang B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ B_gram B_comp B_left : ℝ)
    (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left) :
    Fin (2 * nativeGridFeedbackDepth n r + 1 + 1) → ℝ :=
  (exists_finite_delayed_hermite_iteration_weighted.{uM, uHost, 0} (M := M)
    j r (2 * nativeGridFeedbackDepth n r + 1)
    (max 7 (max 1 (historyProfileMoments par))) (max 1 (historyProfileMoments par))
    (max (grade_hi + 3) P_out) (by have := nativeGridFeedbackDepth_ge_one n r; omega)
    (le_max_left 7 _) (le_max_right 7 _) (by omega)
    floor cap_ang B_row I_row (freq : ℝ) Bβ cG G₀
    (weightedGateCχ.{uM, uHost} n M r grade_hi P_out par floor cap_ang hfloor hcap_ang)
    B_gram B_comp B_left (128 * Real.sqrt 2 / 33 : ℝ)
    hfloor hcap_ang hB0 hI0 (NNReal.coe_nonneg freq) hβ0 hcG hG₀
    (zero_le_one.trans (weightedGateCχ_spec.{uM, uHost} n M r grade_hi P_out par floor cap_ang hfloor hcap_ang).1)
    hBg0 hBc0 hBl0 (by positivity)).choose_spec.choose

def weightedIterCprofMax {n : ℕ} {M : Type uM}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (r grade_hi P_out : ℕ) (par : PhysicalFeedbackParameters n r)
    (floor cap_ang B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ B_gram B_comp B_left : ℝ)
    (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left) : ℝ :=
  (exists_finite_delayed_hermite_iteration_weighted.{uM, uHost, 0} (M := M)
    j r (2 * nativeGridFeedbackDepth n r + 1)
    (max 7 (max 1 (historyProfileMoments par))) (max 1 (historyProfileMoments par))
    (max (grade_hi + 3) P_out) (by have := nativeGridFeedbackDepth_ge_one n r; omega)
    (le_max_left 7 _) (le_max_right 7 _) (by omega)
    floor cap_ang B_row I_row (freq : ℝ) Bβ cG G₀
    (weightedGateCχ.{uM, uHost} n M r grade_hi P_out par floor cap_ang hfloor hcap_ang)
    B_gram B_comp B_left (128 * Real.sqrt 2 / 33 : ℝ)
    hfloor hcap_ang hB0 hI0 (NNReal.coe_nonneg freq) hβ0 hcG hG₀
    (zero_le_one.trans (weightedGateCχ_spec.{uM, uHost} n M r grade_hi P_out par floor cap_ang hfloor hcap_ang).1)
    hBg0 hBc0 hBl0 (by positivity)).choose_spec.choose_spec.choose

/-- Book-dependent source rate helper (no nested `let` inside `∀`). -/
def weightedBookSrc {n q : ℕ} {M : Type uM} {idx : Type uIdx}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
    [Fintype idx] [DecidableEq idx]
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (i : Fin 3)
    (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts) : ForcingSeedRate :=
  ((prepaidGridBook (κ := (ℕ ⊕ ℕ)) («ι» := idx) (q := q) (M := M)
    j dual basis m₀ (nativeGridFeedbackDepth n r) (fun t : Fin 3 ↦ (rawRates t).buffered)
    (costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀)
    (nativeGridCountRate idx n)).1 i).positiveRate

/-- Book-dependent terminal error exponent helper (no nested `let` inside `∀`). -/
def weightedGammaErr {n q : ℕ} {M : Type uM} {idx : Type uIdx}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
    [Fintype idx] [DecidableEq idx]
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (i : Fin 3) (par : PhysicalFeedbackParameters n r)
    (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts) : ℝ :=
  registeredTerminalLateExponent par (2 * nativeGridFeedbackDepth n r + 1) -
    ((weightedBookSrc (q := q) j dual basis atlas win r m₀ i rawRates costBook).loss : ℝ) * (par.β + par.η) -
    (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ)

private theorem raw_driven_weighted_ownerSolve_core
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (i : Fin 3)
    (par : PhysicalFeedbackParameters n r)
    (R_supp : ℝ) (hRsupp1 : 1 ≤ R_supp) (R_harm : ℝ≥0)
    (grade_hi P_out : ℕ) (hgrade_ge : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i ≤ grade_hi)
    (floor cap_ang B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ B_gram B_comp B_left C_row : ℝ)
    (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left)
    (hCrow0 : 0 ≤ C_row)
    (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (hparBook : pricedGridParameters (κ := Key) (q := q) j dual basis atlas win r m₀ rawRates costBook = par)
    (site : MixedPhysicalSite Key idx n M)
    (hatlas : site.atlas = atlas) (hwin : site.window = win.window)
    (hexp16 : site.exponent ≤ 1 / 16)
    (henter : site.amplitude ≤ (prestateWeightedBallRoomEntry n R_supp hRsupp1 r
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i) B_row I_row : ℝ))
    {Cut : Type uCut} [Fintype Cut]
    (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (origin : idx → X) (meshGrid : Pos) (cellIdx : Cut → Fin n → ℤ)
    (a : Fin G.count)
    (o : idx) (key : Key) (k : ℤ) (hk_pos : 0 < k) (hk_le : k ≤ 4)
    (horient : mixedGridLabel G.labels a = Finsupp.single key k ∨
      mixedGridLabel G.labels a = -Finsupp.single key k)
    (x_exp : ℝ)
    (hband : x_exp = blockExponent r ∨ x_exp = blockExponent r + 2 * par.β)
    (hwave : wave key = (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
    (hdelta : site.δ ≤ (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
    {Host : Type uHost} {law : Host → ∀ l, MeasureTheory.Measure (NativeMarkSource 96 l)}
    {body : Host → ∀ l, Set (NativeMarkSource 96 l)} {yc : X}
    {N₁ : NormalMeanChart S₀ (criticalDim n - n) site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (stress : N₁.stress = j)
    (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    (cond : SlotInverseConditioning P j_slot c hc t (site.amplitude ^ par.η) floor cap_ang B_gram B_comp B_left)
    (hfreq : ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ (freq : ℝ))
    (hbeta : ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ)
    {ord : ℕ} {t_row R₀ R_B F₀ E₀ : ℝ}
    (hord :
      registeredPrimaryOrder (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang)
        (registeredPrimarySectionSlots (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang))
        (max 7 (max 1 (historyProfileMoments par))) (max (grade_hi + 3) P_out)
        (2 * nativeGridFeedbackDepth n r + 1 + 1 - 0) + 1 ≤ ord)
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
    (w : Pos) (fitW : (w : ℝ) ≤ 2 * t_row)
    (scaleW : (w : ℝ) = 33 * site.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) / 128)
    (registered : Set.EqOn (phase key)
      (rim.affine site.center site.scale o
        ((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val))
        (-((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) c))).phase
      ((site.chart o).symm '' closedBall c ((w : ℝ) / 2)))
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
      (P.window ∩ (site.chart o).target) (P.window ∩ (site.chart o).target) w 1 ord cG G₀ R₀ R_B F₀ E₀)
    (hballP : closedBall c ((w : ℝ) / 2) ⊆ P.window ∩ (site.chart o).target)
    (hballWin : (site.chart o).symm '' closedBall c ((w : ℝ) / 2) ⊆ site.window o)
    (hballRim : (site.chart o).symm '' closedBall c ((w : ℝ) / 2) ⊆ rim.body o)
    (hpartSrc : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ (site.chart o).source)
    (hpartBall : (site.chart o) '' tsupport (G.partition (mixedGridCell G.labels a)) ⊆
      closedBall c (R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)))
    (hballGrid : ∀ y ∈ (site.chart o).symm '' closedBall c
        (8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)),
      y ∈ (site.chart (G.origin (mixedGridCell G.labels a))).source ∧
      site.chart (G.origin (mixedGridCell G.labels a)) y ∈
        closedBall (nativeGridCenter (origin (G.origin (mixedGridCell G.labels a))) meshGrid
          (cellIdx (mixedGridCell G.labels a)))
          ((R_harm : ℝ) * (meshGrid : ℝ) * site.amplitude ^ (-par.β)))
    (hRsm : ContDiffOn ℝ ∞ (quarticFoldedSourceRows j
      (U.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
      (V.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
      (Z.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
      (site.chart o) (site.chart o) (Finsupp.single key k) i (G.ownerMask (mixedGridCell G.labels a) o)).1
      (P.window ∩ (site.chart o).target))
    (hIsm : ContDiffOn ℝ ∞ (quarticFoldedSourceRows j
      (U.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
      (V.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
      (Z.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
      (site.chart o) (site.chart o) (Finsupp.single key k) i (G.ownerMask (mixedGridCell G.labels a) o)).2
      (P.window ∩ (site.chart o).target))
    (hRjet_pt_d :
      ∀ x ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) o),
        ForcingJet
          ((registeredPrimaryRectangles (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang)
            (max 7 (max 1 (historyProfileMoments par))) (max (grade_hi + 3) P_out)
            (2 * nativeGridFeedbackDepth n r + 1 + 1) ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.snd)
          ⟨Real.sqrt (site.amplitude ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          (P.window ∩ (site.chart o).target) {x}
          (quarticFoldedSourceRows j
            (U.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
            (V.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
            (Z.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
            (site.chart o) (site.chart o) (Finsupp.single key k) i (G.ownerMask (mixedGridCell G.labels a) o)).1
          (C_row * (weightedBookSrc (q := q) j dual basis atlas win r m₀ i rawRates costBook).value site.amplitude site.δ (par.β + par.η) i.val /
            (1 + dist x c / Real.sqrt (site.amplitude ^ x_exp)) ^
              max P_out ((registeredPrimaryRectangles (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang)
                (max 7 (max 1 (historyProfileMoments par))) (max (grade_hi + 3) P_out)
                (2 * nativeGridFeedbackDepth n r + 1 + 1) ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.fst)))
    (hIjet_pt_d :
      ∀ x ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) o),
        ForcingJet
          ((registeredPrimaryRectangles (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang)
            (max 7 (max 1 (historyProfileMoments par))) (max (grade_hi + 3) P_out)
            (2 * nativeGridFeedbackDepth n r + 1 + 1) ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.snd)
          ⟨Real.sqrt (site.amplitude ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          (P.window ∩ (site.chart o).target) {x}
          (quarticFoldedSourceRows j
            (U.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
            (V.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
            (Z.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
            (site.chart o) (site.chart o) (Finsupp.single key k) i (G.ownerMask (mixedGridCell G.labels a) o)).2
          (C_row * (weightedBookSrc (q := q) j dual basis atlas win r m₀ i rawRates costBook).value site.amplitude site.δ (par.β + par.η) i.val /
            (1 + dist x c / Real.sqrt (site.amplitude ^ x_exp)) ^
              max P_out ((registeredPrimaryRectangles (weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang)
                (max 7 (max 1 (historyProfileMoments par))) (max (grade_hi + 3) P_out)
                (2 * nativeGridFeedbackDepth n r + 1 + 1) ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.fst))) :
    let depthG := nativeGridFeedbackDepth n r
    let depth := 2 * depthG + 1
    let G_ord := max (grade_hi + 3) P_out
    let grid := weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang
    let M_ann := max 1 (historyProfileMoments par)
    let N_ord := max 7 M_ann
    let hgrade := fun m : ℕ ↦ registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord (depth + 1 - m)
    let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
    let L₂ := (rect ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.snd
    let Cχ := weightedGateCχ.{uM, uHost} n M r grade_hi P_out par floor cap_ang hfloor hcap_ang
    let cost_d := weightedIterCostD.{uM, uHost} (M := M) j r grade_hi P_out par
      floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left
      hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0
    let feed_d := weightedIterFeedD.{uM, uHost} (M := M) j r grade_hi P_out par
      floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left
      hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0
    let C_prof_max := weightedIterCprofMax.{uM, uHost} (M := M) j r grade_hi P_out par
      floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left
      hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0
    let src := weightedBookSrc (q := q) j dual basis atlas win r m₀ i rawRates costBook
    let γ_err := weightedGammaErr (q := q) j dual basis atlas win r m₀ i par rawRates costBook
    let grade₀ := quarticFeedbackBase m₀ depthG i
    let K_slow := weightedPrestateKslow j depth grade_hi P_out L₂ B_row I_row freq Bβ cG G₀ Cχ C_row C_prof_max cost_d feed_d
    let C_err := weightedPrestateCerr j depth grade₀ L₂ B_row I_row freq C_row cost_d feed_d src.coefficient
    let d : Pos := ⟨Real.sqrt (site.amplitude ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∃ S : WeightedRawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates costBook
      origin meshGrid cellIdx R_harm grade_hi P_out freq K_slow C_err γ_err a,
      S.key = key ∧ S.owner = o ∧ S.center = c ∧ S.d = d ∧
      S.room ⊆ (site.chart o).symm '' closedBall c
        (8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)) := by
  intro depthG depth G_ord grid M_ann N_ord hgrade rect L₂ Cχ cost_d feed_d C_prof_max
    src γ_err grade₀ K_slow C_err d
  let rates := fun t : Fin 3 ↦ (rawRates t).buffered
  let prices := costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
  let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
    j dual basis m₀ depthG rates prices (nativeGridCountRate idx n)
  have hdepthG1 : 1 ≤ depthG := nativeGridFeedbackDepth_ge_one n r
  have hdepth2 : 2 ≤ depth := by dsimp only [depth]; omega
  have hCχ_gate := (weightedGateCχ_spec.{uM, uHost} n M r grade_hi P_out par floor cap_ang hfloor hcap_ang).2
  have hIterSpec := (exists_finite_delayed_hermite_iteration_weighted.{uM, uHost, 0} (M := M)
    j r depth N_ord M_ann G_ord (by have := nativeGridFeedbackDepth_ge_one n r; omega)
    (le_max_left 7 M_ann) (le_max_right 7 M_ann) (by dsimp only [G_ord]; omega)
    floor cap_ang B_row I_row (freq : ℝ) Bβ cG G₀ Cχ B_gram B_comp B_left (128 * Real.sqrt 2 / 33 : ℝ)
    hfloor hcap_ang hB0 hI0 (NNReal.coe_nonneg freq) hβ0 hcG hG₀
    (zero_le_one.trans (weightedGateCχ_spec.{uM, uHost} n M r grade_hi P_out par floor cap_ang hfloor hcap_ang).1)
    hBg0 hBc0 hBl0 (by positivity)).choose_spec.choose_spec.choose_spec
  obtain ⟨hnc, hnf, hCpmax0, hiter⟩ := hIterSpec
  change ∀ m, 0 ≤ cost_d m at hnc
  change ∀ m, 0 ≤ feed_d m at hnf
  change 0 ≤ C_prof_max at hCpmax0
  let P_ord := (rect ⟨2, by omega⟩).sup Prod.fst
  let P_req := max P_out P_ord
  let C_row_u : ℝ := (Real.sqrt 2) ^ L₂ * C_row
  have hCrow_u0 : 0 ≤ C_row_u := by positivity
  let feed_eff : Fin (depth + 1) → ℝ := fun m ↦ feed_d m * (C_prof_max * C_row_u)
  have hnf_eff : ∀ m, 0 ≤ feed_eff m := fun m ↦ mul_nonneg (hnf m) (mul_nonneg hCpmax0 hCrow_u0)
  let unit_d := registeredTerminalDrive cost_d feed_d
  let K_slow_raw : ℝ := weightedPrestateKslowRaw j depth grade_hi L₂ B_row I_row freq Bβ cG G₀ Cχ C_row C_prof_max cost_d feed_d
  let e := site.chart o
  let L := site.withMaterialPhases phase wave
  let row := Finsupp.single key k
  let kU := U.carriers (L.phase o) (L.wavelength o)
  let kV := V.carriers (L.phase o) (L.wavelength o)
  let kZ := Z.carriers (L.phase o) (L.wavelength o)
  let extended := quarticFoldedSourceRows j kU kV kZ e e row i (G.ownerMask (mixedGridCell G.labels a) o)
  let src_val := src.value site.amplitude site.δ (par.β + par.η) i.val
  have hcongr := pricedGridParameters_and_prices_congr (q := q) j dual basis r m₀
    rawRates costBook ⟨site.window, site.closed, site.inside⟩ win hatlas hwin
  have hpar_eq : pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates costBook = par :=
    hcongr.1.trans hparBook
  have hbook_eq : prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depthG rates
      (costBook.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
      (nativeGridCountRate idx n) = book := by
    dsimp only [book, prices]
    rw [hcongr.2]
  let ψ : X → ℝ := G.ownerMask (mixedGridCell G.labels a) o
  have hmask_eq_img : tsupport ψ = e '' tsupport (G.partition (mixedGridCell G.labels a)) :=
    (G.ownerMask_geometry (mixedGridCell G.labels a) o hpartSrc).1
  have hψBall : tsupport ψ ⊆ closedBall c (R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)) := by
    rw [hmask_eq_img]; exact hpartBall
  obtain ⟨u, bχ, R_ann, gate, hpulse, hd2_le_2u2, _, hd_le_s2u, hu_le_s2d, hd1, hu1, hw1,
      hd2_le_w, hubχ, huw, h2bχ_lt_w2, hbχ_le_mesh, hu_over_w, hu_over_Rann_pow, hprojSmall,
      hgateReg, hgateComp, hgateSupp, hgateNested, hgateAnn, hplateau, hgateJet⟩ :=
    slot_nested_gates_and_clock_weighted (depth := depth) site par R_supp hRsupp1 grade₀ B_row I_row
      hgrade hCχ_gate hband c k hk_pos hk_le w scaleW henter
  let O_room : Set X := ball c (2 * (bχ : ℝ))
  let sample : Set X := closedBall c (bχ : ℝ)
  let room : Set M := e.symm '' sample
  have hcb2_sub_w2 : closedBall c (2 * (bχ : ℝ)) ⊆ closedBall c ((w : ℝ) / 2) :=
    closedBall_subset_closedBall h2bχ_lt_w2.le
  have hcb1_sub_cb2 : sample ⊆ closedBall c (2 * (bχ : ℝ)) :=
    closedBall_subset_closedBall (by linarith only [bχ.property])
  have hcb2_P : closedBall c (2 * (bχ : ℝ)) ⊆ P.window ∩ e.target := hcb2_sub_w2.trans hballP
  have hcb2_win : closedBall c (2 * (bχ : ℝ)) ⊆ P.window := hcb2_P.trans inter_subset_left
  have hcb2_tgt : closedBall c (2 * (bχ : ℝ)) ⊆ e.target := hcb2_P.trans inter_subset_right
  have hO_cb2 : O_room ⊆ closedBall c (2 * (bχ : ℝ)) := ball_subset_closedBall
  have hO_P : O_room ⊆ P.window ∩ e.target := hO_cb2.trans hcb2_P
  have hO_tgt : O_room ⊆ e.target := hO_cb2.trans hcb2_tgt
  have hO_winM : e.symm '' O_room ⊆ site.window o :=
    (Set.image_mono (hO_cb2.trans hcb2_sub_w2)).trans hballWin
  have hsample_O : sample ⊆ O_room :=
    fun x hx ↦ mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith only [bχ.property]))
  have hcompRoom : IsCompact room :=
    (isCompact_closedBall c (bχ : ℝ)).image_of_continuousOn
      (e.continuousOn_symm.mono (hcb1_sub_cb2.trans hcb2_tgt))
  have hgate_cb2 (m : ℕ) : tsupport (gate m) ⊆ closedBall c (2 * (bχ : ℝ)) :=
    (hgateSupp m).trans hcb1_sub_cb2
  have hgate_held (m : ℕ) : tsupport (gate m) ⊆ P.window ∩ e.target := (hgate_cb2 m).trans hcb2_P
  have hgate_room : e.symm '' tsupport (gate depth) ⊆ room := Set.image_mono (hgateSupp depth)
  have hψ_sample : tsupport ψ ⊆ sample := fun x hx ↦ (hplateau x (hψBall hx)).1
  have hψ_cb2 : tsupport ψ ⊆ closedBall c (2 * (bχ : ℝ)) := hψ_sample.trans hcb1_sub_cb2
  have hψ_O : tsupport ψ ⊆ O_room := hψ_sample.trans hsample_O
  have hψ_flat (m : ℕ) (x : X) (hx : x ∈ tsupport ψ) : gate m x = 1 := (hplateau x (hψBall hx)).2 m
  let ξ := (P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)
  have haff_cb2 : ∀ x ∈ closedBall c (2 * (bχ : ℝ)), L.phase o key =ᶠ[𝓝 x] fun z ↦ ξ (z - c) :=
    local_phase_eq_of_eqOn_collar_w site rim phase wave o key ξ c h2bχ_lt_w2
      (hballP.trans inter_subset_right) hballRim registered
  have haff_O : ∀ x ∈ O_room, L.phase o key x = ξ (x - c) :=
    fun x hx ↦ (haff_cb2 x (hO_cb2 hx)).eq_of_nhds
  let carrier₀ : X → ℂ := doubleVisitPhase u c ξ
  have hcar_eq_O : ∀ y ∈ O_room,
      materialIntegerPhase row (L.phase o) (L.wavelength o) y = carrier₀ y := fun y hy ↦
    (materialIntegerPhase_single_orientations key k hk_pos (L.phase o) (L.wavelength o) u c ξ
      (by rw [show L.wavelength o key = wave key from rfl, hwave]; exact hpulse) haff_O).1 hy
  have hrowsZero : ∀ y, ψ y = 0 → extended.1 y = 0 ∧ extended.2 y = 0 := fun y hy ↦ by
    change G.ownerMask (mixedGridCell G.labels a) o y = 0 at hy
    simp [extended, quarticFoldedSourceRows, hy]
  have hpaid_Ω : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord
      (P.window ∩ e.target) t_row B_row I_row := purchasedNormalRowBounds_mono_w paid inter_subset_left
  have hgeoRef_full :=
    reference_hermite_geometry site o N₁ (registeredStressCoordinateMetric n)
      (P.window ∩ e.target) (P.window ∩ e.target) (P.openWindow.inter e.open_target)
      Subset.rfl (inter_subset_left.trans P.inDomain) hpaid_Ω w fitW geo
  have hplaced : site.reference = (site.scale : ℝ) • site.G := by
    funext z; exact (smul_inv_smul₀ site.scale.property.ne' (site.reference z)).symm
  let N₁_G := divideNormalChart N₁ (site.scale : ℝ) site.scale.property.ne' hplaced rfl
  let P_G := divideMaterialHaarRoom P (site.scale : ℝ) site.scale.property.ne' hplaced rfl
  have hcond_G : SlotInverseConditioning P_G j_slot c hc t (site.amplitude ^ par.η)
      floor cap_ang B_gram B_comp B_left :=
    ⟨cond.std, cond.hsep, cond.hgauss, cond.hcorank, cond.hgram,
      cond.T_comp, cond.hT_spec, cond.hT_norm, cond.hleft⟩
  have hpaid_G : PurchasedNormalRowBounds N₁_G (registeredStressCoordinateMetric n) ord
      P_G.window t_row B_row I_row := ⟨paid.1, paid.2⟩
  have hgeo_cb2 := physicalSourceRowGeometry_mono_sample_order_w geo hcb2_P hord
  rw [stress] at hgeo_cb2
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hsrc0 : 0 ≤ src_val := src.value_nonneg site.positive.le hδpos.le _ i.val
  have hM_w0 : 0 ≤ C_row_u * src_val := mul_nonneg hCrow_u0 hsrc0
  have hPord_le_Preq : P_ord ≤ P_req := le_max_right _ _
  have hPout_le_Preq : P_out ≤ P_req := le_max_left _ _
  have hpt_to_u (T_row : X → StrongDual ℝ S₀)
      (hT_pt : ∀ x ∈ tsupport ψ, ForcingJet L₂ d (P.window ∩ e.target) {x} T_row
        (C_row * src_val / (1 + dist x c / (d : ℝ)) ^ P_req))
      {P' : ℕ} (hP' : P' ≤ P_req) (x : X) (hx : x ∈ tsupport ψ) :
      ForcingJet L₂ u O_room {x} T_row (C_row_u * src_val / (1 + dist x c / (d : ℝ)) ^ P') := by
    have h1 := (hT_pt x hx).change_width_of_le_mul (B := Real.sqrt 2) (by norm_num) hu_le_s2d
    have h2 := h1.change_width (v := u) le_rfl hO_P Subset.rfl
    refine h2.increase ?_
    simp only [div_self u.property.ne', max_self, one_pow, one_mul, C_row_u]
    have hw1' : 1 ≤ 1 + dist x c / (d : ℝ) := le_add_of_nonneg_right (div_nonneg dist_nonneg d.property.le)
    have hpow : (1 + dist x c / (d : ℝ)) ^ P' ≤ (1 + dist x c / (d : ℝ)) ^ P_req :=
      pow_le_pow_right₀ hw1' hP'
    calc
      Real.sqrt 2 ^ L₂ * (C_row * src_val / (1 + dist x c / (d : ℝ)) ^ P_req)
        = (Real.sqrt 2 ^ L₂ * C_row * src_val) / (1 + dist x c / (d : ℝ)) ^ P_req := by ring
      _ ≤ (Real.sqrt 2 ^ L₂ * C_row * src_val) / (1 + dist x c / (d : ℝ)) ^ P' :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos (zero_lt_one.trans_le hw1') P') hpow
  obtain ⟨seed, inc, balance, A_all, B_all, a_cov, b_cov, hseedSum, hbal0, hinc_t1, hinc_t2,
      hseedEq, hprefZero, hbalSupp, hlink_G, hinject, hvisit, hprof⟩ :=
    hiter par P_G metricEq stress j_slot c hc t site.positive site.small hcond_G hord hpaid_G w bχ u d R_ann
      fitW hw1 huw hubχ hu1 hd_le_s2u hu_over_w hu_over_Rann_pow hcb2_P hgeo_cb2 hfreq hbeta
      gate hgateReg hgateComp hgate_cb2 hgateNested hgateJet (fun m ↦ hgateAnn m.val)
      (O_dom := O_room) isOpen_ball hO_P ψ hψ_cb2 hψ_O hψ_flat extended.1 extended.2 hRsm hIsm hrowsZero
      hM_w0 (fun x hx ↦ hpt_to_u extended.1 hRjet_pt_d hPord_le_Preq x hx)
      (fun x hx ↦ hpt_to_u extended.2 hIjet_pt_d hPord_le_Preq x hx)
      () (2 : ℤ) (by norm_num) (fun _ : Unit ↦ fun y ↦ ξ (y - c)) (fun _ : Unit ↦ (u : ℝ) ^ 2) c
      (by norm_num) (fun _ _ ↦ Filter.EventuallyEq.rfl)
  have hlink := transfer_hlink_const_smul P (site.scale : ℝ) site.scale.property.ne' hplaced rfl
    j_slot c u t carrier₀ gate hgate_held geo.smooth geo.immersion inc balance A_all B_all a_cov b_cov hlink_G
  let field := P.original j_slot
  let pt_ang := (c, field.offset c + P.samplingRadius • t.val)
  let β := field.angular.right pt_ang
  let phys := field.angular.physical pt_ang (field.inside c hc t)
  let tests : Fin 2 → (N₁.row c).ker := fun l ↦ ⟨field.angular.left pt_ang l, (phys.2.1 l).1⟩
  let feed_M : Fin (depth + 1) → ℝ := fun m ↦ feed_d m * (C_row_u * src_val)
  have hnf_M : ∀ m, 0 ≤ feed_M m := fun m ↦ mul_nonneg (hnf m) hM_w0
  have htail1 : ForcingJet grade₀ u univ univ (fun y ↦ inc (depth - 1) ((u : ℝ)⁻¹ • (y - c)))
      (0 * site.amplitude ^ registeredTerminalLateExponent par depth) := by
    rw [hinc_t1, zero_mul]
    change ForcingJet grade₀ u univ univ (0 : X → (N₁.row c).ker →L[ℝ] ℂ) 0
    exact ⟨contDiffOn_const, contDiffOn_const, le_rfl, fun l _ y _ ↦ by
      rw [norm_iteratedFDeriv_zero_fun, mul_zero]⟩
  have htail2 : ForcingJet grade₀ u univ univ (fun y ↦ inc depth ((u : ℝ)⁻¹ • (y - c)))
      (0 * site.amplitude ^ registeredTerminalLateExponent par depth) := by
    rw [hinc_t2, zero_mul]
    change ForcingJet grade₀ u univ univ (0 : X → (N₁.row c).ker →L[ℝ] ℂ) 0
    exact ⟨contDiffOn_const, contDiffOn_const, le_rfl, fun l _ y _ ↦ by
      rw [norm_iteratedFDeriv_zero_fun, mul_zero]⟩
  have hgradeGeG : ∀ m : Fin (depth + 1), G_ord ≤ hgrade m.val := by
    intro m
    have hmono : Monotone (registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord) := by
      refine monotone_nat_of_le_succ fun l ↦ ?_
      have hst := (registered_primary_orders grid (registeredPrimarySectionSlots grid) N_ord G_ord (l + 1)).2.2 0 (Nat.succ_pos l)
      have h1 : registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord l + 1 ≤
          registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord (l + 1) := by simpa using hst.2.2.2
      omega
    exact hmono (Nat.zero_le (depth + 1 - m.val))
  have hgradeGe : ∀ m : Fin (depth + 1), grade_hi + 2 + 1 ≤ hgrade m.val := fun m ↦
    (le_max_left (grade_hi + 3) P_out).trans (hgradeGeG m)
  have hPgrade : ∀ m : Fin (depth + 1), P_out ≤ hgrade m.val := fun m ↦
    (le_max_right (grade_hi + 3) P_out).trans (hgradeGeG m)
  have hg0_le_hi : grade₀ ≤ grade_hi := hgrade_ge
  have h0_le : grade_hi + 3 ≤ hgrade 0 := hgradeGe 0
  have hord0 : hgrade 0 + 1 ≤ ord := hord
  have hord_grade₀ : grade₀ + 1 ≤ ord := by omega
  have hG_ge_grade₀ : grade₀ ≤ G_ord := by dsimp only [G_ord]; omega
  obtain ⟨U_edge, V_edge, hUsm, hVsm, hUsupp, hVsupp, hreps, hUsumSupp, hVsumSupp,
      hUsumSm, hVsumSm, err, hdef, herrJet⟩ :=
    delayed_placement_to_ownerStrainError_on_ball (depth := depth) j site par (by omega) o P
      metricEq stress paid grade₀ hord_grade₀ w fitW c bχ hcb2_win hcb2_tgt hprojSmall
      phase wave key ξ hfreq U V Z i ψ k hk_le d u hd1 hd2_le_w hpulse β gate
      hgateReg hgateComp hgate_held hψ_flat hgateNested extended.1 extended.2 A_all B_all a_cov b_cov
      cost_d feed_M hnc hnf_M grid N_ord G_ord grade₀ le_rfl hG_ge_grade₀ tests
      seed inc balance hgeoRef_full hRsm hIsm hrowsZero
      (fun y hy v ↦ by rw [hcar_eq_O y hy])
      hseedSum hbal0 hseedEq hprefZero hbalSupp hlink hinject hvisit htail1 htail2
  have herr_le :
      registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
          ((2 * registeredTerminalDrive cost_d feed_M (depth + 1) + 0 + 0) *
            site.amplitude ^ registeredTerminalLateExponent par depth) ≤
      (C_err : ℝ) * site.amplitude ^ γ_err := by
    have hmulM : registeredTerminalDrive cost_d feed_M (depth + 1) =
        unit_d (depth + 1) * (C_row_u * src_val) :=
      registeredTerminalDrive_mul_right cost_d feed_d (C_row_u * src_val) (depth + 1)
    have hδ_pow : site.δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) =
        site.amplitude ^ (-(3 * (i.val : ℝ) / 2) * site.exponent) := by
      change (site.amplitude ^ site.exponent) ^ (-(3 : ℝ) * (i.val : ℝ) / 2) = _
      rw [← Real.rpow_mul site.positive.le]; congr 1; ring
    have hsrc_eq : src_val * site.amplitude ^ registeredTerminalLateExponent par depth =
        (src.coefficient : ℝ) *
          site.amplitude ^ (registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
            (3 * (i.val : ℝ) / 2) * site.exponent) := by
      dsimp only [src_val, ForcingSeedRate.value]
      rw [hδ_pow, mul_assoc, mul_assoc, ← Real.rpow_add site.positive, ← Real.rpow_add site.positive]
      congr 2; ring
    have hpow_le :
        site.amplitude ^ (registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
            (3 * (i.val : ℝ) / 2) * site.exponent) ≤ site.amplitude ^ γ_err := by
      apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      dsimp only [γ_err, weightedGammaErr, src]
      have h1 : (3 * (i.val : ℝ) / 2) * site.exponent ≤ (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp16 (by positivity)
      linarith only [h1]
    have hcoeff_le :
        registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
            (2 * unit_d (depth + 1) * C_row_u * (src.coefficient : ℝ)) ≤ (C_err : ℝ) := by
      dsimp only [C_err, weightedPrestateCerr, C_row_u, unit_d]
      rw [Real.coe_toNNReal _ (le_max_left 0 _)]; exact le_max_right _ _
    have hrew :
        registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
            ((2 * registeredTerminalDrive cost_d feed_M (depth + 1) + 0 + 0) *
              site.amplitude ^ registeredTerminalLateExponent par depth) =
        (registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
            (2 * unit_d (depth + 1) * C_row_u * (src.coefficient : ℝ))) *
          site.amplitude ^ (registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
            (3 * (i.val : ℝ) / 2) * site.exponent) := by
      rw [hmulM, add_zero, add_zero]
      calc
        registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
            (2 * (unit_d (depth + 1) * (C_row_u * src_val)) *
              site.amplitude ^ registeredTerminalLateExponent par depth)
          = registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
              (2 * unit_d (depth + 1) * C_row_u *
                (src_val * site.amplitude ^ registeredTerminalLateExponent par depth)) := by ring
        _ = _ := by rw [hsrc_eq]; ring
    rw [hrew]
    exact mul_le_mul hcoeff_le hpow_le (Real.rpow_nonneg site.positive.le _) (NNReal.coe_nonneg C_err)
  have hL2_ge : grade_hi + 3 ≤ L₂ :=
    (le_max_left (grade_hi + 3) P_out).trans (grade_le_rect2_snd_w grid hdepth2)
  have hpow3_ge1 : (1 : ℝ) ≤ site.amplitude ^ (-(3 : ℝ) * par.η) := by
    rw [neg_mul, Real.rpow_neg site.positive.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos site.positive _)).mpr
      (Real.rpow_le_one site.positive.le site.small (by linarith only [par.eta_pos]))
  have hmk_pt_O (T_row : X → StrongDual ℝ S₀) (hTsm : ContDiffOn ℝ ∞ T_row (P.window ∩ e.target))
      (hTvan : ∀ y, ψ y = 0 → T_row y = 0)
      (hT_pt : ∀ x ∈ tsupport ψ, ForcingJet L₂ d (P.window ∩ e.target) {x} T_row
        (C_row * src_val / (1 + dist x c / (d : ℝ)) ^ P_req))
      (x : X) (hx : x ∈ O_room) :
      ForcingJet (grade_hi + 3) u O_room {x} T_row
        (C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) / (1 + dist x c / (d : ℝ)) ^ P_out) := by
    by_cases hit : x ∈ tsupport ψ
    · have h1 := (hpt_to_u T_row hT_pt hPout_le_Preq x hit).change_width (v := u) hL2_ge Subset.rfl Subset.rfl
      refine h1.increase ?_
      simp only [div_self u.property.ne', max_self, one_pow, one_mul]
      have hnum : C_row_u * src_val ≤ C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) := by
        calc C_row_u * src_val = C_row_u * (1 * src_val) := by ring
          _ ≤ C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow3_ge1 hsrc0) hCrow_u0
      exact div_le_div_of_nonneg_right hnum (by positivity)
    · refine ⟨hTsm.mono hO_P, (hTsm.mono hO_P).of_le (by simp), by positivity, ?_⟩
      intro l _ y hy
      rw [mem_singleton_iff.mp hy]
      have hev : T_row =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hit] with z hz
        exact hTvan z (image_eq_zero_of_notMem_tsupport hz)
      rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds, norm_iteratedFDeriv_zero_fun, mul_zero]
      positivity
  have hR_pt_O := hmk_pt_O extended.1 hRsm (fun y hy ↦ (hrowsZero y hy).1) hRjet_pt_d
  have hI_pt_O := hmk_pt_O extended.2 hIsm (fun y hy ↦ (hrowsZero y hy).2) hIjet_pt_d
  have hR_O : ForcingJet (grade_hi + 3) u O_room O_room extended.1
      (C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) := by
    refine ⟨hRsm.mono hO_P, (hRsm.mono hO_P).of_le (by simp), by positivity, ?_⟩
    intro l hl x hx
    have h1 := (hR_pt_O x hx).budget.2.2 l hl x (mem_singleton _)
    have hw1' : (1 : ℝ) ≤ (1 + dist x c / (d : ℝ)) ^ P_out :=
      one_le_pow₀ (le_add_of_nonneg_right (div_nonneg dist_nonneg d.property.le))
    exact h1.trans (div_le_self (by positivity) hw1')
  have hI_O : ForcingJet (grade_hi + 3) u O_room O_room extended.2
      (C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) := by
    refine ⟨hIsm.mono hO_P, (hIsm.mono hO_P).of_le (by simp), by positivity, ?_⟩
    intro l hl x hx
    have h1 := (hI_pt_O x hx).budget.2.2 l hl x (mem_singleton _)
    have hw1' : (1 : ℝ) ≤ (1 + dist x c / (d : ℝ)) ^ P_out :=
      one_le_pow₀ (le_add_of_nonneg_right (div_nonneg dist_nonneg d.property.le))
    exact h1.trans (div_le_self (by positivity) hw1')
  let edgeBill : Fin (depth + 1) → ℝ := fun m ↦
    (registeredTerminalDrive cost_d feed_eff m.val + feed_eff m) *
      site.amplitude ^ (-(3 : ℝ) * par.η) * src_val
  have hprof_eff : ∀ m : Fin (depth + 1), ∀ deg ≤ hgrade m.val,
      RegisteredProfileCosts (hgrade m.val) deg (A_all m) (B_all m) (a_cov m) (b_cov m) (edgeBill m) := by
    intro m deg hdeg
    refine (hprof m deg hdeg).mono (le_of_eq ?_)
    have h1 : registeredTerminalDrive cost_d feed_M m.val = unit_d m.val * (C_row_u * src_val) :=
      registeredTerminalDrive_mul_right cost_d feed_d (C_row_u * src_val) m.val
    have h2 : registeredTerminalDrive cost_d feed_eff m.val = unit_d m.val * (C_prof_max * C_row_u) :=
      registeredTerminalDrive_mul_right cost_d feed_d (C_prof_max * C_row_u) m.val
    dsimp only [edgeBill]
    rw [h1, h2]
    dsimp only [feed_M, feed_eff]
    ring
  have hcut_O : ∀ m : Fin (depth + 1), ForcingJet (hgrade m.val + 1) bχ O_room O_room (gate m.val) Cχ :=
    fun m ↦ by
      simpa only [div_self bχ.property.ne', max_self, one_pow, one_mul] using
        (hgateJet m).change_width (v := bχ) le_rfl (subset_univ _) (subset_univ _)
  have hcar₀Sm : ContDiffOn ℝ ∞ carrier₀ (P.window ∩ e.target) := by
    let η_pos : Pos := ⟨(u : ℝ) ^ 2, sq_pos_of_pos u.property⟩
    have hclock : ((2 : ℤ) : ℝ) * (η_pos : ℝ) = 2 * (u : ℝ) ^ 2 := by norm_num [η_pos]
    exact (ForcingJet.harmonic_affine_carrier () 2 (by norm_num)
      (fun _ : Unit ↦ fun y ↦ ξ (y - c)) (fun _ ↦ (u : ℝ) ^ 2)
      0 η_pos hclock ξ c (Ω := P.window ∩ e.target) (Z := P.window ∩ e.target)
      (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
      (fun _ _ ↦ Filter.EventuallyEq.rfl)).smooth
  have hoff0 : ∀ y ∈ P.window ∩ e.target, y ∉ tsupport (gate 0) → extended.1 y = 0 ∧ extended.2 y = 0 := by
    intro y _ hout
    have hmz : ψ y = 0 := by
      by_contra hne
      exact hout (subset_tsupport (gate 0) ((hψ_flat 0 y (subset_tsupport _ hne)).trans_ne one_ne_zero))
    exact hrowsZero y hmz
  have hmet_c : N₁.metric c = registeredStressCoordinateMetric n := congrFun metricEq c
  have hreps_j : ∀ m : Fin (depth + 1),
      let first := fun (T : X → StrongDual ℝ S₀) (l : Fin (depth + 1)) ↦ if l = 0 then T else 0
      RegisteredSlotRepresentatives j (registeredStressCoordinateMetric n) site.σ
        (site.reference ∘ (e.symm : X → M)) N₁.frame
        (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n))) e
        (P.window ∩ e.target) (gate m.val) (ordinaryReturnCovectors c u β carrier₀ (A_all m) (B_all m) (a_cov m) (b_cov m))
        carrier₀ (first extended.1 m) (first extended.2 m) (U_edge m) (V_edge m) := by
    intro m; rw [← stress, ← hmet_c]; exact hreps m
  have hgeo_j : PhysicalSourceRowGeometry j site.slope (site.G ∘ (e.symm : X → M)) N₁.frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
      (P.window ∩ e.target) (P.window ∩ e.target) w 1 ord cG G₀ R₀ R_B F₀ E₀ := by
    rw [← stress]; exact geo
  have hgeoRef_j := hgeoRef_full
  rw [stress] at hgeoRef_j
  have hord_slow : grade_hi + 2 + 2 ≤ ord := by omega
  have hK6_le : (6 : ℝ) ^ P_out * K_slow_raw ≤ (K_slow : ℝ) := by
    dsimp only [K_slow, weightedPrestateKslow, K_slow_raw]
    rw [Real.coe_toNNReal _ (le_max_left 0 _)]; exact le_max_right _ _
  have hK1_le : K_slow_raw ≤ (K_slow : ℝ) := by
    have hK0 : 0 ≤ K_slow_raw := by
      dsimp only [K_slow_raw, weightedPrestateKslowRaw]
      have h1 : 0 ≤ registeredFineSlowLiftPrice j (criticalDim n - n) (grade_hi + 3) cG G₀ Cχ (freq : ℝ) Bβ B_row I_row := by
        unfold registeredFineSlowLiftPrice; exact abs_nonneg _
      have h2 := (registered_terminal_driven_balance par cost_d feed_eff hnc hnf_eff).1
      have h3 : 0 ≤ forcedNormalLiftPrice (criticalDim n - n) (grade_hi + 3) B_row I_row :=
        forcedNormalLiftPrice_nonneg _ _ _ _
      exact add_nonneg (mul_nonneg h1 (Finset.sum_nonneg fun m _ ↦ add_nonneg (h2 m.val) (hnf_eff m)))
        (mul_nonneg h3 hCrow_u0)
    have h6 : (1 : ℝ) ≤ (6 : ℝ) ^ P_out := one_le_pow₀ (by norm_num)
    exact (le_mul_of_one_le_left hK0 h6).trans hK6_le
  have hslow_global_raw := driven_terminal_sum_slowPair_raw (J := grade_hi + 2) (depth := depth)
    par N₁ j (registeredStressCoordinateMetric n) c (P.inDomain hc) stress hmet_c
    hgeo_j hgeoRef_j (P.openWindow.inter e.open_target) inter_subset_right isOpen_ball hO_P hO_P
    (hO_P.trans (inter_subset_left.trans P.inDomain)) hO_P hord_slow hubχ huw hu1 fitW hcG hG₀
    hpaid_Ω β ξ hbeta hfreq carrier₀ hcar₀Sm (fun _ _ ↦ rfl) extended.1 extended.2 hRsm hIsm
    gate (hgateComp 0) (hgate_held 0) (hgateReg 0).contDiffOn hoff0 hgrade hgradeGe hcut_O
    A_all B_all a_cov b_cov cost_d feed_eff hnc hnf_eff hsrc0 hCrow_u0 hR_O hI_O
    edgeBill (fun _ ↦ le_rfl) hprof_eff U_edge V_edge hUsm hVsm (hUsupp 0) (hVsupp 0) hreps_j
  have hslow_global' : SlowPair (grade_hi + 2) u c ξ O_room
      ((∑ m, U_edge m) ∘ (e.symm : X → M)) ((∑ m, V_edge m) ∘ (e.symm : X → M))
      (K_slow_raw * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3) :=
    hslow_global_raw
  have hslow_global : SlowPair (grade_hi + 2) u c ξ O_room
      ((∑ m, U_edge m) ∘ (e.symm : X → M)) ((∑ m, V_edge m) ∘ (e.symm : X → M))
      ((K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3) :=
    hslow_global'.increase (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK1_le (mul_nonneg (Real.rpow_nonneg site.positive.le _) hsrc0))
      (pow_nonneg u.property.le 3))
  have hslow_pt : ∀ z ∈ sample, ∃ U_z : Set X, IsOpen U_z ∧ z ∈ U_z ∧ U_z ⊆ O_room ∧
      SlowPair (grade_hi + 2) u c ξ U_z
        ((∑ m, U_edge m) ∘ (e.symm : X → M)) ((∑ m, V_edge m) ∘ (e.symm : X → M))
        ((K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) /
          ((u : ℝ) ^ 3 * (1 + dist z c / (d : ℝ)) ^ P_out)) := by
    intro z hz
    obtain ⟨hopz, hzz, hsubz, hspz⟩ :=
      driven_terminal_sum_slowPair_raw_attenuated (J := grade_hi + 2) (depth := depth) (P_out := P_out)
        par N₁ j (registeredStressCoordinateMetric n) c (P.inDomain hc) stress hmet_c
        hgeo_j hgeoRef_j (P.openWindow.inter e.open_target) inter_subset_right isOpen_ball hO_P hO_P
        (hO_P.trans (inter_subset_left.trans P.inDomain)) hord_slow hubχ huw hu1 fitW hu_le_s2d hcG hG₀
        hpaid_Ω β ξ hbeta hfreq carrier₀ hcar₀Sm (fun _ _ ↦ rfl) extended.1 extended.2 hRsm hIsm
        gate (hgateComp 0) (hgate_held 0) (hgateReg 0).contDiffOn hoff0 hgrade hgradeGe hPgrade hcut_O
        A_all B_all a_cov b_cov cost_d feed_eff hnc hnf_eff hsrc0 hCrow_u0 hR_pt_O hI_pt_O
        edgeBill (fun _ ↦ le_rfl) hprof_eff U_edge V_edge hUsm hVsm (hUsupp 0) (hVsupp 0) hreps_j
        (hsample_O hz)
    refine ⟨_, hopz, hzz, hsubz, hspz.increase ?_⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK6_le (mul_nonneg (Real.rpow_nonneg site.positive.le _) hsrc0))
      (mul_nonneg (pow_pos u.property 3).le
        (pow_nonneg (add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg d.property.le)).le _))
  have hpartRoom : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ room := by
    intro pt hpt
    have h1 : e.symm (e pt) ∈ room :=
      Set.image_mono hψ_sample ⟨e pt, by rw [hmask_eq_img]; exact ⟨pt, hpt, rfl⟩, rfl⟩
    rwa [e.left_inv (hpartSrc hpt)] at h1
  have hroom_sub_8 : room ⊆ e.symm '' closedBall c
      (8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)) :=
    Set.image_mono (closedBall_subset_closedBall hbχ_le_mesh)
  have hmask_agree := (G.ownerMask_geometry (mixedGridCell G.labels a) o hpartSrc).2.2.2
  have hdef_part : ∀ y ∈ O_room, ∀ v₁ v₂ : X,
      quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference (∑ m, U_edge m)) y -
        (materialIntegerPhase row (L.phase o) (L.wavelength o) y *
          integerReturnPrincipal j (quarticFoldedSourceRows j kU kV kZ e e row i
            (fun z ↦ G.partition (mixedGridCell G.labels a) (e.symm z))) v₁ v₂ y).re =
        err y v₁ v₂ := by
    intro y hy v₁ v₂
    have hyTgt : y ∈ e.target := hO_tgt hy
    have hag : ψ y = G.partition (mixedGridCell G.labels a) (e.symm y) :=
      (hmask_agree y hyTgt).eq_of_nhds
    have h1 := hdef y hy v₁ v₂
    simpa only [integerReturnPrincipal, quarticFoldedSourceRows, hag] using h1
  refine ⟨{
    owner := o, key := key, k := k, hk_pos := hk_pos, hk_le := hk_le, orient := horient
    d := d, u := u, hd1 := hd1, hu1 := hu1, hwave := hwave, hdelta := hdelta,
    hpulse := hpulse, hclock := hdelta.trans hd2_le_2u2, center := c, ξ := ξ,
    hfreq := hfreq, domain := O_room, sample := sample, room := room,
    openDomain := isOpen_ball, sampleSub := hsample_O, targetSub := hO_tgt,
    compactRoom := hcompRoom, partInRoom := hpartRoom, roomInSample := Subset.rfl,
    domainInWindow := hO_winM,
    roomInOrigin := fun y hy ↦ (hballGrid y (hroom_sub_8 hy)).1,
    roomInBall := by
      dsimp only; rw [hpar_eq]
      exact fun y hy ↦ (hballGrid y (hroom_sub_8 hy)).2,
    affinePhase := haff_O,
    posMode := ⟨∑ m, U_edge m, ∑ m, V_edge m, hUsumSm⟩,
    imagSmooth := hVsumSm,
    modeSupp := union_subset (hUsumSupp.trans hgate_room) (hVsumSupp.trans hgate_room),
    slowEnvelope := by dsimp only; rw [hpar_eq, hbook_eq]; exact hslow_global,
    ownerStrainError := ⟨err, hdef_part, herrJet.increase herr_le⟩,
    pointwiseSlowEnvelope := by dsimp only; rw [hpar_eq, hbook_eq]; exact hslow_pt
  }, rfl, rfl, rfl, rfl, hroom_sub_8⟩

/-- **BOOK-FREE MASTER SCALE-FREE `c = c_pkt` WEIGHTED SINGLE-LETTER CLOSURE**:
Zero nested-fvar issues: `K_slow` and `entryCap` are 100% independent of `costBook` AND `Cut`,
while `C_err` depends only on `(rawRates, costBook)` and is 100% independent of `Cut`. -/
theorem raw_driven_weighted_ownerSolve_of_room_and_folded_source
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (i : Fin 3)
    (par : PhysicalFeedbackParameters n r)
    (R_supp : ℝ) (hRsupp1 : 1 ≤ R_supp) (R_harm : ℝ≥0)
    (grade_hi P_out : ℕ) (hgrade_ge : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i ≤ grade_hi)
    (floor cap_ang B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ B_gram B_comp B_left C_row : ℝ)
    (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left)
    (hCrow0 : 0 ≤ C_row) :
    let depthG := nativeGridFeedbackDepth n r
    let depth := 2 * depthG + 1
    let G_ord := max (grade_hi + 3) P_out
    let grid := weightedDoubleGrid.{uM, uHost} n M floor cap_ang hfloor hcap_ang
    let M_ann := max 1 (historyProfileMoments par)
    let N_ord := max 7 M_ann
    let hgrade := fun m : ℕ ↦ registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord (depth + 1 - m)
    let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
    let P_req := max P_out ((rect ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.fst)
    let L₂ := (rect ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.snd
    ∃ (K_slow : ℝ≥0) (entryCap : Pos),
      ∀ (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
        (_hparBook : pricedGridParameters (κ := Key) (q := q) j dual basis atlas win r m₀ rawRates costBook = par),
        ∃ C_err : ℝ≥0,
          ∀ (site : MixedPhysicalSite Key idx n M)
            (hatlas : site.atlas = atlas) (hwin : site.window = win.window)
            (hexp16 : site.exponent ≤ 1 / 16)
            (henter : site.amplitude ≤ (entryCap : ℝ))
            {Cut : Type uCut} [Fintype Cut]
            (rim : MaterialPhaseCollar site.atlas site.window)
            (phase : Key → M → ℝ) (wave : Key → ℝ)
            {U V Z : MixedPhysicalWeight Key n M}
            (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
            (origin : idx → X) (meshGrid : Pos) (cellIdx : Cut → Fin n → ℤ)
            (a : Fin G.count)
            (o : idx) (key : Key) (k : ℤ) (hk_pos : 0 < k) (hk_le : k ≤ 4)
            (horient : mixedGridLabel G.labels a = Finsupp.single key k ∨
              mixedGridLabel G.labels a = -Finsupp.single key k)
            (x_exp : ℝ)
            (hband : x_exp = blockExponent r ∨ x_exp = blockExponent r + 2 * par.β)
            (hwave : wave key = (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
            (_hdelta : site.δ ≤ (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
            {Host : Type uHost} {law : Host → ∀ l, MeasureTheory.Measure (NativeMarkSource 96 l)}
            {body : Host → ∀ l, Set (NativeMarkSource 96 l)} {yc : X}
            {N₁ : NormalMeanChart S₀ (criticalDim n - n) site.reference (site.chart o) site.σ}
            (P : MaterialHaarRoom law body N₁ yc)
            (_metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (_stress : N₁.stress = j)
            (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
            (t : body (P.sheet j_slot) (P.arity j_slot))
            (_cond : SlotInverseConditioning P j_slot c hc t (site.amplitude ^ par.η) floor cap_ang B_gram B_comp B_left)
            (_hfreq : ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ (freq : ℝ))
            (_hbeta : ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ)
            {ord : ℕ} {t_row R₀ R_B F₀ E₀ : ℝ}
            (_hord : hgrade 0 + 1 ≤ ord)
            (_paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
            (w : Pos) (_fitW : (w : ℝ) ≤ 2 * t_row)
            (_scaleW : (w : ℝ) = 33 * site.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) / 128)
            (_registered : Set.EqOn (phase key)
              (rim.affine site.center site.scale o
                ((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val))
                (-((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) c))).phase
              ((site.chart o).symm '' closedBall c ((w : ℝ) / 2)))
            (_geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
              N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
              (P.window ∩ (site.chart o).target) (P.window ∩ (site.chart o).target) w 1 ord cG G₀ R₀ R_B F₀ E₀)
            (_hballP : closedBall c ((w : ℝ) / 2) ⊆ P.window ∩ (site.chart o).target)
            (_hballWin : (site.chart o).symm '' closedBall c ((w : ℝ) / 2) ⊆ site.window o)
            (_hballRim : (site.chart o).symm '' closedBall c ((w : ℝ) / 2) ⊆ rim.body o)
            (_hpartSrc : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ (site.chart o).source)
            (_hpartBall : (site.chart o) '' tsupport (G.partition (mixedGridCell G.labels a)) ⊆
              closedBall c (R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)))
            (_hballGrid : ∀ y ∈ (site.chart o).symm '' closedBall c
                (8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)),
              y ∈ (site.chart (G.origin (mixedGridCell G.labels a))).source ∧
              site.chart (G.origin (mixedGridCell G.labels a)) y ∈
                closedBall (nativeGridCenter (origin (G.origin (mixedGridCell G.labels a))) meshGrid
                  (cellIdx (mixedGridCell G.labels a)))
                  ((R_harm : ℝ) * (meshGrid : ℝ) * site.amplitude ^ (-par.β))),
            ContDiffOn ℝ ∞ (quarticFoldedSourceRows j
              (U.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
              (V.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
              (Z.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
              (site.chart o) (site.chart o) (Finsupp.single key k) i (G.ownerMask (mixedGridCell G.labels a) o)).1
              (P.window ∩ (site.chart o).target) →
            ContDiffOn ℝ ∞ (quarticFoldedSourceRows j
              (U.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
              (V.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
              (Z.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
              (site.chart o) (site.chart o) (Finsupp.single key k) i (G.ownerMask (mixedGridCell G.labels a) o)).2
              (P.window ∩ (site.chart o).target) →
            (∀ x ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) o),
              ForcingJet L₂ ⟨Real.sqrt (site.amplitude ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                (P.window ∩ (site.chart o).target) {x}
                (quarticFoldedSourceRows j
                  (U.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
                  (V.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
                  (Z.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
                  (site.chart o) (site.chart o) (Finsupp.single key k) i (G.ownerMask (mixedGridCell G.labels a) o)).1
                (C_row * (weightedBookSrc (q := q) j dual basis atlas win r m₀ i rawRates costBook).value site.amplitude site.δ (par.β + par.η) i.val /
                  (1 + dist x c / Real.sqrt (site.amplitude ^ x_exp)) ^ P_req)) →
            (∀ x ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) o),
              ForcingJet L₂ ⟨Real.sqrt (site.amplitude ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                (P.window ∩ (site.chart o).target) {x}
                (quarticFoldedSourceRows j
                  (U.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
                  (V.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
                  (Z.carriers ((site.withMaterialPhases phase wave).phase o) ((site.withMaterialPhases phase wave).wavelength o))
                  (site.chart o) (site.chart o) (Finsupp.single key k) i (G.ownerMask (mixedGridCell G.labels a) o)).2
                (C_row * (weightedBookSrc (q := q) j dual basis atlas win r m₀ i rawRates costBook).value site.amplitude site.δ (par.β + par.η) i.val /
                  (1 + dist x c / Real.sqrt (site.amplitude ^ x_exp)) ^ P_req)) →
            ∃ S : WeightedRawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates costBook
              origin meshGrid cellIdx R_harm grade_hi P_out freq K_slow C_err
              (weightedGammaErr (q := q) j dual basis atlas win r m₀ i par rawRates costBook) a,
              S.key = key ∧ S.owner = o ∧ S.center = c ∧
              S.d = ⟨Real.sqrt (site.amplitude ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ ∧
              S.room ⊆ (site.chart o).symm '' closedBall c
                (8 * R_supp * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)) := by
  intro depthG depth G_ord grid M_ann N_ord hgrade rect P_req L₂
  refine ⟨weightedPrestateKslow j depth grade_hi P_out L₂ B_row I_row freq Bβ cG G₀
      (weightedGateCχ.{uM, uHost} n M r grade_hi P_out par floor cap_ang hfloor hcap_ang)
      C_row
      (weightedIterCprofMax.{uM, uHost} (M := M) j r grade_hi P_out par
        floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left
        hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0)
      (weightedIterCostD.{uM, uHost} (M := M) j r grade_hi P_out par
        floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left
        hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0)
      (weightedIterFeedD.{uM, uHost} (M := M) j r grade_hi P_out par
        floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left
        hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0),
    prestateWeightedBallRoomEntry n R_supp hRsupp1 r (quarticFeedbackBase m₀ depthG i) B_row I_row,
    fun rawRates costBook hparBook =>
      ⟨weightedPrestateCerr j depth (quarticFeedbackBase m₀ depthG i) L₂ B_row I_row freq C_row
        (weightedIterCostD.{uM, uHost} (M := M) j r grade_hi P_out par
          floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left
          hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0)
        (weightedIterFeedD.{uM, uHost} (M := M) j r grade_hi P_out par
          floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left
          hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0)
        (weightedBookSrc (q := q) j dual basis atlas win r m₀ i rawRates costBook).coefficient,
       ?_⟩⟩
  intro site hatlas hwin hexp16 henter Cut _ rim phase wave G origin meshGrid cellIdx a
    o key k hk_pos hk_le horient x_exp hband hwave hdelta Host law body yc N₁ P metricEq stress
    j_slot c hc t cond hfreq hbeta ord t_row R₀ R_B F₀ E₀ hord paid w fitW scaleW registered geo
    hballP hballWin hballRim hpartSrc hpartBall hballGrid hRsm hIsm hRjet hIjet
  exact raw_driven_weighted_ownerSolve_core.{uM, uHost, uIdx, uCut} (q := q)
    j dual basis atlas win r m₀ i par R_supp hRsupp1 R_harm grade_hi P_out hgrade_ge
    floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left C_row
    hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0 hCrow0
    rawRates costBook hparBook site hatlas hwin hexp16 henter rim phase wave G origin
    meshGrid cellIdx a o key k hk_pos hk_le horient x_exp hband hwave hdelta P metricEq
    stress j_slot c hc t cond hfreq hbeta hord paid w fitW scaleW registered geo
    hballP hballWin hballRim hpartSrc hpartBall hballGrid hRsm hIsm hRjet hIjet

end BookFreeOwnerSolve

#print axioms raw_driven_weighted_ownerSolve_of_room_and_folded_source

end CriticalEmbedding.Feedback.Neon2WeightedHermiteBookFree
