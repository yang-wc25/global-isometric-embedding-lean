import CriticalEmbedding.Feedback.Neon2HermiteStepSolver
import CriticalEmbedding.Feedback.HistoryVisitMasks
import CriticalEmbedding.Feedback.HistoryFineFlight
import CriticalEmbedding.Feedback.ReachedOwnerGeometry
import CriticalEmbedding.Feedback.HistoryHermitePlacement


/-!
# Round 4: Delayed Hermite Slot Solver & Per-Slot Geometric/Gate Instantiation (`i : Fin 3`)

Closes the two remaining per-slot leaves of Round 3's `unscaled_driven_slot_to_ownerSolve`
(without modifying Round 1/2/3 files and without importing `AbsoluteEndpointThreshold`):

1. **Section 1 — Raw Zero-`u` Slow Envelope (`u^(-3)`), Movement Bill & Unconditional Late Gap**:
   - `raw_movement_bill_of_margin`: proves `(u : ℝ)^(-3) ≤ 3 * δ^(-3/2)` from `δ ≤ 2 * u^2`,
     matching `quarticModeBill`'s `δ^(-3 * i.succ / 2)` across all stages `i : Fin 3` with zero
     extra `h` or `δ` loss, while `(u : ℝ)^3 * (fee / u^3) = fee` cancels identically in
     `HistoryHarmonicReceipts`.
   - `late_exponent_unconditional_lower` & `raw_late_exponent_beats_error_bill`: proves
     `7 / 5 < registeredTerminalLateExponent par depth` unconditionally for every
     `par : PhysicalFeedbackParameters n r` at `depth = 2 * nativeGridFeedbackDepth n r + 1`,
     beating `9 / 8 + (cnt.loss + src.loss) * τ + (3 * i / 2) * e_δ` with room to spare.
   - `driven_terminal_sum_slowPair_raw`: lifts `driven_terminal_sum_slowPair_unscaled` to true
     zero-`u` profile costs `RegisteredProfileCosts ... (edgeBill m)` (`SlowPair` speed `/ u^3`).

2. **Section 2 — General-`k` (`1 ≤ k ≤ 4`) Strain Identity & Local Contraction Prices**:
   - `single_harmonic_character_speed` & `ordinary_double_kernel_strain_error_general`: extends
     `MaterialHaarRoom.ordinary_double_kernel_strain_error` from `k = 2` to ALL single-letter
     harmonics `k : ℤ` (`0 < k`) satisfying `(k : ℝ) * u^2 = 2 * wave key`.
   - `local_material_divided_difference_prices` & `local_ordinaryOffsetRemainder_cut_bound`:
     convex-ball local version of `material_divided_difference_prices` and
     `ordinaryOffsetRemainder_rectangle` on `closedBall c R ⊆ P.window ∩ e.target`.
   - `projection_fderiv_jet_of_purchased_rows`: proves `ForcingJet (J + 1) b Ω K (fderiv ℝ proj)`
     directly from `PurchasedNormalRowBounds` + `exists_metricKernelProjection_derivative_price_of_rightInverse`.
   - `ordinary_offset_symbols_local_price`: proves `OrdinaryOffsetCoefficientPriceOn` for
     `P.slotOrdinaryOffsetSymbols` from `projection_fderiv_jet_of_purchased_rows` +
     `PhysicalSourceRowGeometry.harmonic_connection`.

3. **Section 3 — Deliverable 1: Single-Step Hermite Solver & Finite Delayed Iteration (`m : Fin (depth + 1)`)**:
   - `SlotInverseConditioning`: pre-state finite-dimensional conditioning at the slot center
     (`B_gram`, `B_comp`, `B_left`, `corank`, `spectralSep`, `gaussBounds`).
   - `single_step_hermite_solve`: constructs `(A, B, a, b, nextBal)` from ANY gate-invariant
     `src : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)`, proving the exact hom-link identity,
     compact support inside `gate m`, `RegisteredProfileCosts`, and `h^(-par.η) * h^(7 e / 5120)`
     contraction across ALL 5 terms of `ordinaryDoubleKernelRemainder`.
   - `seed_from_folded_rows` & `finite_delayed_hermite_iteration`: builds `(seed, inc, balance, A, B, a, b)`
     from raw folded source rows `extended.1, extended.2` with single-step injection `inc 0 = seed`,
     `inc (k+1) = 0` (`B_tail₁ = B_tail₂ = 0`), discharging EVERY delayed-Hermite obligation with
     pre-state `(cost_d, feed_d)`.

4. **Section 4 — Deliverable 2: Concrete Nested Gates, Harmonic Clock, Ball Retune & End-to-End Consumers**:
   - `slot_nested_gates_and_clock`: wires `owner_harmonic_clock`, `owner_harmonic_on_gates`,
     `registered_actual_slot_moment_bound`, and concrete smooth nested gates `historyFineMask`
     at scale `bχ = 8 * √2 * H * u * h^(-(7 e / 5120))` (automatically giving `u / bχ ~ h^(7 e / 5120)`,
     `O_source ⊆` plateau of `gate 0`, and `tsupport (gate m) ⊆ closedBall c bχ ⊆ closedBall c (w/4)`!).
   - `owner_retuned_strain_on_ball`: proves `owner_retuned_strain` directly on `ball c (2 * bχ)`
     so `room := e.symm '' closedBall c bχ` contains BOTH `tsupport (G.partition cell)` AND
     `e.symm '' tsupport (gate depth)`.
   - `RawDrivenOwnerSolve` & `raw_driven_ownerSolve_of_room_and_folded_source` (`i : Fin 3`):
     proves `Nonempty (RawDrivenOwnerSolve ...)` directly from room geometry + raw folded source
     jets with NO opaque `(inc, balance, A, B, a_cov, b_cov)` or manual `owner_harmonic` /
     `slot_moment` / `gate` hypotheses!
   - `unscaled_driven_ownerSolve_of_room_and_folded_source`: also instantiates Round 3's
     `UnscaledDrivenOwnerSolve` directly via `unscaled_driven_slot_to_ownerSolve`.
   - End-to-end consumers `raw_driven_harmonic_complete_split_package` (`i : Fin 3`, all 5
     `history_complete_split` obligations) and `raw_driven_harmonic_receipts` (`t : Fin 2`,
     `HistoryHarmonicReceipts ... (prestateHarmonicFixed ...) 3` plugging straight into
     `history_fine_return_read`, `Neon2UnifiedBudget`, and `Neon2TwoTierUnifiedBudget`).
-/

noncomputable section

open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical ComplexConjugate

namespace CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver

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
open CriticalEmbedding.Feedback.Neon2UnifiedBudget
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic
open CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve
open CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open GlobalEmbedding.Continuation
open GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Key" => (ℕ ⊕ ℕ)
local notation "Pos" => {s : ℝ // 0 < s}

/-! ## Section 4: Deliverable 2 — Concrete Nested Gates, Harmonic Clock, Ball Retune & End-to-End Consumers -/

section Section4GateWiringAndEndToEndConsumers

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000

variable {n q : ℕ} {M idx Cut : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [Fintype idx] [DecidableEq idx] [Fintype Cut] [DecidableEq Cut]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "S₀" => StressCoordinateModel n

/-! ### 4.1 Pure Pre-State & Restriction Helpers -/

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Linearity of `registeredTerminalDrive` in the feed vector (factors `M_ext = C_row * src_val` cleanly). -/
theorem registeredTerminalDrive_mul_right {L : ℕ} (cost feed : Fin L → ℝ) (M_val : ℝ) (s : ℕ) :
    registeredTerminalDrive cost (fun m ↦ feed m * M_val) s =
      registeredTerminalDrive cost feed s * M_val := by
  induction s with
  | zero => simp [registeredTerminalDrive]
  | succ s ih =>
    simp only [registeredTerminalDrive]
    split_ifs
    · rw [ih]; ring
    · simp

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Every stage has feedback depth `≥ 1` (hence `2 ≤ 2 * nativeGridFeedbackDepth n r + 1`). -/
theorem nativeGridFeedbackDepth_ge_one (n r : ℕ) : 1 ≤ nativeGridFeedbackDepth n r := by
  have hslope := (nativeGridFeedbackDepth_spec n r).1
  change 4 < ((nativeGridFeedbackDepth n r + 1 : ℕ) : ℝ) * ((32 / 10000 : ℝ) * blockExponent r) at hslope
  have hble : blockExponent r ≤ 1 / 32768 := blockExponent_le r
  have hbpos : 0 < blockExponent r := blockExponent_pos r
  by_contra! hlt
  have h0 : nativeGridFeedbackDepth n r = 0 := by omega
  rw [h0] at hslope
  norm_num at hslope
  linarith

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Extending a `ForcingJet` from `tsupport mask` to the full open set `O` when `f` vanishes off `mask`. -/
private theorem forcingJet_of_vanish_off_tsupport
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : ℕ} {u : Pos} {O : Set X} (opO : IsOpen O)
    {mask : X → ℝ} {f : X → W} {C : ℝ}
    (hvan : ∀ x ∈ O, mask x = 0 → f x = 0)
    (hjet : ForcingJet L u O (tsupport mask) f C) :
    ForcingJet L u O O f C := by
  refine ⟨hjet.smooth, hjet.smooth.of_le (by simp), hjet.budget.2.1, ?_⟩
  intro k hk x hx
  by_cases hit : x ∈ tsupport mask
  · exact hjet.budget.2.2 k hk x hit
  · have hev : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [(opO.inter (isClosed_tsupport mask).isOpen_compl).mem_nhds ⟨hx, hit⟩] with y hy
      exact hvan y hy.1 (image_eq_zero_of_notMem_tsupport hy.2)
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, norm_iteratedFDeriv_zero_fun, mul_zero]
    exact hjet.budget.2.1

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Restricting the sample set and derivative order of a `PhysicalSourceRowGeometry`. -/
private theorem physicalSourceRowGeometry_mono_sample_order
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {dim ord ord' : ℕ} {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {G_map : X → Y}
    {frame : X → CriticalEmbedding.E dim →L[ℝ] Y}
    {strength : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim}
    {Ω Z Z' : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    (geo : PhysicalSourceRowGeometry j μ G_map frame strength Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (hZ : Z' ⊆ Z) (hord : ord' ≤ ord) :
    PhysicalSourceRowGeometry j μ G_map frame strength Ω Z' ℓ Δ ord' cG G₀ R₀ R_B F₀ E₀ where
  smooth := geo.smooth
  immersion := geo.immersion
  gram := fun x hx ↦ geo.gram x (hZ hx)
  position := fun j hj x hx ↦ geo.position j (hj.trans hord) x (hZ hx)
  rowSmooth := geo.rowSmooth
  onto := geo.onto
  reading := geo.reading
  normal := geo.normal
  components := geo.components
  rows := fun d hd1 hd x hx ↦ geo.rows d hd1 (hd.trans hord) x (hZ hx)
  frameSmooth := geo.frameSmooth
  strengthSmooth := geo.strengthSmooth
  inverse := fun x hx ↦ geo.inverse x (hZ hx)
  frameJets := fun j hj x hx ↦ geo.frameJets j (hj.trans hord) x (hZ hx)

omit [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Restricting the domain `Z` of `PurchasedNormalRowBounds` to any subset `Z' ⊆ Z`. -/
private theorem purchasedNormalRowBounds_mono
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {dim ord : ℕ} {F : M → Y} {chart : OpenPartialHomeomorph M X} {σ : ℝ}
    {N₁ : NormalMeanChart S dim F chart σ} {met : S ≃L[ℝ] StrongDual ℝ S}
    {Z Z' : Set X} {t B I : ℝ}
    (paid : PurchasedNormalRowBounds N₁ met ord Z t B I) (hZ : Z' ⊆ Z) :
    PurchasedNormalRowBounds N₁ met ord Z' t B I :=
  ⟨fun x hx ↦ paid.1 x (hZ hx), fun v hv U hU ↦ paid.2 v hv U (hU.trans hZ)⟩

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- The second-index rectangle of `registeredPrimaryRectangles` always covers derivative order `G_ord`. -/
private theorem grade_le_rect2_snd
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) {depth G_ord : ℕ} (hdepth : 2 ≤ depth) :
    G_ord ≤ (registeredPrimaryRectangles grid 7 G_ord (depth + 1) ⟨2, by omega⟩).sup Prod.snd := by
  let extra := registeredPrimarySectionSlots grid
  let J2 := registeredPrimaryOrder grid extra 7 G_ord (depth + 1 - 2)
  have hmono : Monotone (registeredPrimaryOrder grid extra 7 G_ord) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have hst := (registered_primary_orders grid extra 7 G_ord (k + 1)).2.2 0 (Nat.succ_pos k)
    have h1 : registeredPrimaryOrder grid extra 7 G_ord k + 1 ≤
        registeredPrimaryOrder grid extra 7 G_ord (k + 1) := by simpa using hst.2.2.2
    omega
  have hGJ : G_ord ≤ J2 := by
    have h0 := hmono (Nat.zero_le (depth + 1 - 2))
    simpa [J2, registeredPrimaryOrder] using h0
  have hmem : (J2, J2 + 1) ∈ registeredPrimaryRectangles grid 7 G_ord (depth + 1) ⟨2, by omega⟩ :=
    Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
  have hsup : J2 + 1 ≤ (registeredPrimaryRectangles grid 7 G_ord (depth + 1) ⟨2, by omega⟩).sup Prod.snd :=
    Finset.le_sup (f := Prod.snd) hmem
  omega

omit [CompactSpace M] [BoundarylessManifold IM M] [Fintype Cut] [DecidableEq Cut] in
/-- **Pre-State Reserve Verification (`pricedGridParameters_beta_eta_of_primaryCount_loss`)**:
Whenever the pre-chosen `costBook.primaryCount.loss` dominates the pre-state moment order `P_ord / 2`,
`pricedGridParameters` AUTOMATICALLY satisfies `P_ord * par.β ≤ 2 * par.η` (no separate
`RegisteredHermiteBudget` hypothesis needed!). -/
theorem pricedGridParameters_beta_eta_of_primaryCount_loss
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (P_ord : ℕ) (hres : (P_ord : ℝ) ≤ 2 * (costBook.primaryCount.loss : ℝ)) :
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis atlas win r m₀ rawRates costBook
    (P_ord : ℝ) * par.β ≤ 2 * par.η := by
  intro par
  let prices := costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
  let rates := fun t : Fin 3 ↦ (rawRates t).buffered
  let inv := nativeGridParameterLoss (κ := Key) («ι» := idx) (q := q) (M := M)
    j dual basis r m₀ rates prices (nativeGridCountRate idx n)
  let Ktot := feedbackLossTotal Finset.univ inv
  have hK0 : 0 ≤ Ktot := feedbackLossTotal_nonneg _ _
  have hP_le_K : (P_ord : ℝ) ≤ Ktot := by
    have hpc : (prices.primaryCount.loss : ℝ) = (costBook.primaryCount.loss : ℝ) := rfl
    have hinv0 : 2 * (costBook.primaryCount.loss : ℝ) ≤ inv 0 := by
      dsimp only [inv, nativeGridParameterLoss]
      rw [hpc]
      have h0 : (0 : ℝ) ≤ ((prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
          j dual basis m₀ (nativeGridFeedbackDepth n r) rates prices (nativeGridCountRate idx n)).1 0).loss :=
        NNReal.coe_nonneg _
      simp only [Fin.val_zero, zero_add, Nat.cast_ofNat]
      linarith
    exact (hres.trans hinv0).trans (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ 0))
  have hK_lt_D : Ktot < feedbackSamplingDenominator n Ktot :=
    (feedbackSamplingDenominator_bounds n hK0).2.2
  have hbal : par.η = feedbackSamplingDenominator n Ktot * par.β :=
    physicalSamplingParameters_balance n r Ktot hK0
  have h1 : (P_ord : ℝ) * par.β ≤ par.η := by
    rw [hbal]
    exact mul_le_mul_of_nonneg_right (hP_le_K.trans hK_lt_D.le) par.beta_pos.le
  linarith [par.eta_pos]

/-! ### 4.2 Deliverable 2A — Concrete Nested Gates, Clock & Moment Bound (`slot_nested_gates_and_clock`) -/

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- **Pre-State Nested Gate Jet Price**:
For ANY center `c`, base width `w_g`, and scale `ρ > 0`, the concrete smooth bump family
`historyVisitMask c w_g ρ m` satisfies `ForcingJet (hgrade m + 1) bχ univ univ` at its
exact physical radius `bχ = registeredPrimaryWidth w_g / ρ` with a PURELY TOPOLOGICAL
pre-state constant `Cχ` depending ONLY on `(n, depth, hgrade)`. -/
theorem prestate_nested_gate_jet_price (n depth : ℕ) (hgrade : ℕ → ℕ) :
    ∃ Cχ : ℝ, 1 ≤ Cχ ∧
      ∀ (c : CriticalEmbedding.E n) (w_g : Pos) (ρ : ℝ) (hρ : 0 < ρ),
        let bχ : Pos := ⟨(registeredPrimaryWidth w_g : ℝ) / ρ, div_pos (registeredPrimaryWidth w_g).property hρ⟩
        ∀ m : Fin (depth + 1),
          ForcingJet (hgrade m.val + 1) bχ univ univ (historyVisitMask c w_g ρ m.val) Cχ := by
  have hraw (m : Fin (depth + 1)) :=
    growingPrimary_cutoff_price (historyVisitProfile n m.val)
      (historyVisitProfile n m.val).hasCompactSupport (historyVisitProfile n m.val).contDiff
      (hgrade m.val + 1)
  choose C hCpaid using hraw
  let Cχ : ℝ := max 1 (∑ m : Fin (depth + 1), (C m : ℝ))
  refine ⟨Cχ, le_max_left _ _, ?_⟩
  intro c w_g ρ hρ bχ m
  have hC_le : (C m : ℝ) ≤ Cχ :=
    (Finset.single_le_sum (s := Finset.univ) (f := fun j ↦ (C j : ℝ))
      (fun j _ ↦ (C j).2) (Finset.mem_univ m)).trans (le_max_right _ _)
  have hbound (y : CriticalEmbedding.E n) (k : ℕ) (hk : k ≤ hgrade m.val + 1) :
      ‖iteratedFDeriv ℝ k (historyVisitProfile n m.val) y‖ ≤ (C m : ℝ) := by
    have h1 := (hCpaid m 1 ⟨zero_le_one, le_rfl⟩ univ).budget.2.2 k hk y (mem_univ _)
    have hfun : (fun z : CriticalEmbedding.E n ↦ historyVisitProfile n m.val ((1 : ℝ) • z)) =
        (historyVisitProfile n m.val : CriticalEmbedding.E n → ℝ) := by
      funext z; simp
    rw [hfun] at h1
    simpa only [one_pow, one_mul] using h1
  have hfun_eq : historyVisitMask c w_g ρ m.val =
      fun x ↦ historyVisitProfile n m.val (siteOffset bχ x c) := by
    funext x
    unfold historyVisitMask siteOffset
    congr 1
    rw [smul_smul]
    congr 1
    dsimp only [bχ]
    field_simp [(registeredPrimaryWidth w_g).property.ne', hρ.ne']
  rw [hfun_eq]
  have hsm : ContDiff ℝ ∞ (fun x ↦ historyVisitProfile n m.val (siteOffset bχ x c)) :=
    (historyVisitProfile n m.val).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)
  refine ⟨hsm.contDiffOn, hsm.contDiffOn.of_le (by simp), (C m).2.trans hC_le, ?_⟩
  intro k hk x _
  exact ((offset_profile_bound (J := hgrade m.val + 1) (historyVisitProfile n m.val)
    (historyVisitProfile n m.val).contDiff bχ c x (C m).2 (hbound _)).2.2 k hk x rfl).trans hC_le

omit [Fintype Cut] [DecidableEq Cut] in
/-- Pre-state moment factor `H` from `RegisteredActualSlotMomentBound` (at `A = 1`). -/
def prestateSlotMomentFactor (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas) : ℝ :=
  let A₀ := (original_charged_chart_displacement_near atlas win).choose_spec.2.choose
  let factor := 4 * ((n : ℝ) + 1) * (1 + 1 * (1 * 2 + 2))
  1 + (4 * A₀ + 2 * 1 * factor) * ((n : ℝ) + 1) + 2 * Real.sqrt (n : ℝ)

omit [Fintype Cut] [DecidableEq Cut] in
theorem prestateSlotMomentFactor_ge_one (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas) :
    1 ≤ prestateSlotMomentFactor atlas win := by
  have hA₀ : 1 ≤ (original_charged_chart_displacement_near atlas win).choose_spec.2.choose :=
    (original_charged_chart_displacement_near atlas win).choose_spec.2.choose_spec.1
  have hA₀0 : 0 ≤ (original_charged_chart_displacement_near atlas win).choose_spec.2.choose :=
    zero_le_one.trans hA₀
  unfold prestateSlotMomentFactor
  nlinarith [Real.sqrt_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]

omit [Fintype Cut] [DecidableEq Cut] in
/-- Single pre-state amplitude entry cap ensuring simultaneously:
1. `u ≤ 1` (`2 * h ^ (blockExponent stage) ≤ 1`),
2. `4 * bχ ≤ w` (so `2 * bχ ≤ w / 2`, `bχ ≤ w / 4`, and `δ ≤ w`),
3. `C_proj * (2 * bχ / w) ≤ 1 / 2` (so `‖proj y - proj c‖ ≤ 1 / 2` on the whole `ball c (2 * bχ)`!). -/
def prestateBallRoomEntry (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (stage J : ℕ) (B_row I_row : ℝ) : Pos :=
  let H := prestateSlotMomentFactor atlas win
  let C_proj := registeredActualProjectionPrice n (J + 1) B_row I_row
  let c1 := fixedSourceThreshold 2 (blockExponent stage) 1
  let c2 := fixedSourceThreshold ((64 * 128 / 33 : ℝ) * H) (blockExponent stage / 5120) 1
  let c3 := fixedSourceThreshold (C_proj * ((32 * 128 / 33 : ℝ) * H)) (blockExponent stage / 5120) (1 / 2)
  ⟨min c1 (min c2 c3), by
    have hH : 0 ≤ H := zero_le_one.trans (prestateSlotMomentFactor_ge_one atlas win)
    have hCp : 0 ≤ C_proj := registered_actual_projection_price_nonneg n (J + 1) B_row I_row
    have he : 0 < blockExponent stage := blockExponent_pos stage
    have he5 : 0 < blockExponent stage / 5120 := div_pos he (by norm_num)
    exact lt_min
      (fixedSourceThreshold_spec (by norm_num) he zero_lt_one).1
      (lt_min
        (fixedSourceThreshold_spec (by positivity) he5 zero_lt_one).1
        (fixedSourceThreshold_spec (by positivity) he5 (by norm_num)).1)⟩

omit [Fintype Cut] [DecidableEq Cut] in
/-- **Deliverable 2A (`slot_nested_gates_and_clock`)**:
Instantiates `owner_harmonic_clock`, `registered_actual_slot_moment_bound`, AND the concrete
smooth nested gate family `gate m := historyVisitMask c w_g ρ m` at scale
`bχ = 8 * √2 * H * u * h ^ (-(7 * blockExponent stage / 5120))` with ZERO free gate/clock/moment inputs! -/
theorem slot_nested_gates_and_clock
    {stage depth : ℕ}
    (site : MixedPhysicalSite Key idx n M)
    (par : PhysicalFeedbackParameters n stage)
    (J : ℕ) (B_row I_row : ℝ)
    (hgrade : ℕ → ℕ)
    {Cχ : ℝ} (hCχ_gate : ∀ (c : X) (w_g : Pos) (ρ : ℝ) (hρ : 0 < ρ),
      let bχ : Pos := ⟨(registeredPrimaryWidth w_g : ℝ) / ρ, div_pos (registeredPrimaryWidth w_g).property hρ⟩
      ∀ m : Fin (depth + 1),
        ForcingJet (hgrade m.val + 1) bχ univ univ (historyVisitMask c w_g ρ m.val) Cχ)
    {x_exp : ℝ} (hband : x_exp = blockExponent stage ∨ x_exp = blockExponent stage + 2 * par.β)
    (c z_pt : X)
    (toLattice : dist z_pt c ≤
      1 * ((2 * ((n : ℝ) + 1)) * (4 * ((n : ℝ) + 1) * (1 + 1 * (1 * 2 + 2)) *
        Real.sqrt (site.amplitude ^ blockExponent stage))) +
      Real.sqrt (n : ℝ) * (Real.sqrt (site.amplitude ^ x_exp) * (2 / site.amplitude ^ par.β)))
    (k : ℤ) (hk_pos : 0 < k) (hk_le : k ≤ 4)
    (w : Pos) (scaleW : (w : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (henter : site.amplitude ≤ (prestateBallRoomEntry site.atlas ⟨site.window, site.closed, site.inside⟩ stage J B_row I_row : ℝ)) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let h := site.amplitude
    let e := blockExponent stage
    let mesh := Real.sqrt (h ^ e)
    let d : Pos := ⟨Real.sqrt (h ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (original_charged_chart_displacement_near site.atlas win).choose_spec.2.choose
    let radius := 2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh))
    let H := prestateSlotMomentFactor site.atlas win
    ∃ (u bχ : Pos) (gate : ℕ → X → ℝ),
      RegisteredActualSlotMomentBound site par 1 x_exp c z_pt ∧
      (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 ∧
      (d : ℝ) ^ 2 ≤ 2 * (u : ℝ) ^ 2 ∧
      (u : ℝ) ^ 2 ≤ 2 * (d : ℝ) ^ 2 ∧
      (d : ℝ) ≤ Real.sqrt 2 * (u : ℝ) ∧
      (u : ℝ) ≤ Real.sqrt 2 * (d : ℝ) ∧
      (d : ℝ) ≤ 1 ∧ (u : ℝ) ≤ 1 ∧ (w : ℝ) ≤ 1 ∧
      (d : ℝ) ^ 2 ≤ (w : ℝ) ∧
      (u : ℝ) ≤ (bχ : ℝ) ∧ (u : ℝ) ≤ (w : ℝ) ∧
      2 * (bχ : ℝ) ≤ (w : ℝ) / 2 ∧
      (u : ℝ) / (w : ℝ) ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) ∧
      (u : ℝ) / (bχ : ℝ) ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) ∧
      registeredActualProjectionPrice n (J + 1) B_row I_row * (2 * (bχ : ℝ) / (w : ℝ)) ≤ 1 / 2 ∧
      (∀ m, ContDiff ℝ ∞ (gate m)) ∧
      (∀ m, HasCompactSupport (gate m)) ∧
      (∀ m, tsupport (gate m) ⊆ closedBall c (bχ : ℝ)) ∧
      (∀ m, ∀ x ∈ tsupport (gate m), gate (m + 1) x = 1) ∧
      (∀ x ∈ closedBall z_pt radius,
        dist x c ≤ H * Real.sqrt 2 * (u : ℝ) * h ^ (-par.β) ∧
        x ∈ closedBall c (bχ : ℝ) ∧
        ∀ m, gate m x = 1) ∧
      (∀ m : Fin (depth + 1), ForcingJet (hgrade m.val + 1) bχ univ univ (gate m.val) Cχ) := by
  intro win h e mesh d A₀ radius H
  have hh : 0 < h := site.positive
  have hh1 : h ≤ 1 := site.small
  have he_pos : 0 < e := blockExponent_pos stage
  have hH1 : 1 ≤ H := prestateSlotMomentFactor_ge_one site.atlas win
  have hH0 : 0 ≤ H := zero_le_one.trans hH1
  -- 1. Moment bound from `registered_actual_slot_moment_bound`
  let b_lat : Pos := ⟨4 * ((n : ℝ) + 1) * (1 + 1 * (1 * 2 + 2)) * mesh,
    by positivity⟩
  have hmoment : RegisteredActualSlotMomentBound site par 1 x_exp c z_pt :=
    registered_actual_slot_moment_bound site par hband 1 le_rfl b_lat rfl c z_pt toLattice
  -- 2. Clock `u` from `owner_harmonic_clock`
  let meshPos : Pos := ⟨mesh, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh e)⟩
  have hd_le_mesh : (d : ℝ) ≤ (meshPos : ℝ) := by
    apply Real.sqrt_le_sqrt
    rcases hband with h0 | h1
    · rw [h0]
    · rw [h1]
      exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith [par.beta_pos])
  have hmesh1 : (meshPos : ℝ) ≤ 1 :=
    Real.sqrt_le_one.mpr (Real.rpow_le_one hh.le hh1 he_pos.le)
  have hd1 : (d : ℝ) ≤ 1 := hd_le_mesh.trans hmesh1
  obtain ⟨u, hpulse, hd2_le_2u2, hu2_le_2d2, _, _⟩ :=
    owner_harmonic_clock meshPos d hd_le_mesh hmesh1 k hk_pos hk_le
  have hd_le_s2u : (d : ℝ) ≤ Real.sqrt 2 * (u : ℝ) := by
    have hsq : (d : ℝ) ^ 2 ≤ (Real.sqrt 2 * (u : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hd2_le_2u2
    exact (sq_le_sq₀ d.property.le (mul_nonneg (Real.sqrt_nonneg 2) u.property.le)).mp hsq
  have hu_le_s2d : (u : ℝ) ≤ Real.sqrt 2 * (d : ℝ) := by
    have hsq : (u : ℝ) ^ 2 ≤ (Real.sqrt 2 * (d : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hu2_le_2d2
    exact (sq_le_sq₀ u.property.le (mul_nonneg (Real.sqrt_nonneg 2) d.property.le)).mp hsq
  -- Extract the 3 thresholds from `prestateBallRoomEntry`
  have hcap1 : h ≤ fixedSourceThreshold 2 e 1 := henter.trans (min_le_left _ _)
  have hcap2 : h ≤ fixedSourceThreshold ((64 * 128 / 33 : ℝ) * H) (e / 5120) 1 :=
    (henter.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcap3 : h ≤ fixedSourceThreshold
      (registeredActualProjectionPrice n (J + 1) B_row I_row * ((32 * 128 / 33 : ℝ) * H)) (e / 5120) (1 / 2) :=
    (henter.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hu1 : (u : ℝ) ≤ 1 := by
    have h2he : 2 * h ^ e ≤ 1 := by
      have hsp := (fixedSourceThreshold_spec (K := 2) (ε := e) (target := 1)
        (by norm_num) he_pos zero_lt_one).2.2 h 1 hh hcap1 zero_lt_one le_rfl 1 le_rfl 2 (by norm_num) le_rfl
      simpa [mul_comm] using hsp
    have hu2_1 : (u : ℝ) ^ 2 ≤ 1 := calc
      (u : ℝ) ^ 2 ≤ 2 * (d : ℝ) ^ 2 := hu2_le_2d2
      _ ≤ 2 * (meshPos : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.property.le hd_le_mesh 2) (by norm_num)
      _ = 2 * h ^ e := by simp only [meshPos, mesh, Real.sq_sqrt (Real.rpow_nonneg hh.le e)]
      _ ≤ 1 := h2he
    exact (sq_le_sq₀ u.property.le zero_le_one).mp (by simpa using hu2_1)
  have hw1 : (w : ℝ) ≤ 1 := by
    rw [scaleW]
    have hexp : 0 ≤ e / 2 - e / 640 := by linarith
    have hr1 : h ^ (e / 2 - e / 640) ≤ 1 := Real.rpow_le_one hh.le hh1 hexp
    nlinarith
  -- 3. Define concrete nested gates `gate m := historyVisitMask c w_g ρ m`
  have hu_pos : 0 < (u : ℝ) := u.property
  let w_g : Pos := ⟨8 * H * (u : ℝ), mul_pos (mul_pos (by norm_num) (by linarith)) hu_pos⟩
  let ρ : ℝ := h ^ (7 * (e / 5120))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hh _
  have hρ_le1 : ρ ≤ 1 := Real.rpow_le_one hh.le hh1 (by positivity)
  let d₀ := registeredPrimaryWidth w_g
  have hd₀_eq : (d₀ : ℝ) = 8 * Real.sqrt 2 * H * (u : ℝ) := by
    have hsq : (d₀ : ℝ) ^ 2 = (8 * Real.sqrt 2 * H * (u : ℝ)) ^ 2 := by
      have h1 := registeredPrimaryWidth_sq w_g
      dsimp only [d₀, w_g] at h1 ⊢
      rw [h1]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [hs2]
    exact (sq_eq_sq₀ d₀.property.le (by positivity)).mp hsq
  let bχ : Pos := ⟨(d₀ : ℝ) / ρ, div_pos d₀.property hρ_pos⟩
  let gate : ℕ → X → ℝ := fun m ↦ historyVisitMask c w_g ρ m
  have hbχ_eq : (bχ : ℝ) = 8 * Real.sqrt 2 * H * (u : ℝ) * h ^ (-(7 * (e / 5120))) := by
    change (d₀ : ℝ) / ρ = _
    rw [hd₀_eq, Real.rpow_neg hh.le, div_eq_mul_inv]
  have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hubχ : (u : ℝ) ≤ (bχ : ℝ) := by
    change (u : ℝ) ≤ (d₀ : ℝ) / ρ
    rw [le_div_iff₀ hρ_pos, hd₀_eq]
    have h1 : (u : ℝ) * ρ ≤ (u : ℝ) * 1 := mul_le_mul_of_nonneg_left hρ_le1 hu_pos.le
    have h8 : 1 ≤ 8 * Real.sqrt 2 * H := by nlinarith [hs2_ge1, hH1]
    nlinarith [h1, h8, hu_pos]
  -- Exact ratio `bχ / w` bound
  have hmesh_rpow : (meshPos : ℝ) = h ^ (e / 2) := by
    change Real.sqrt (h ^ e) = h ^ (e / 2)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring
  have hu_le_rpow : (u : ℝ) ≤ Real.sqrt 2 * h ^ (e / 2) := by
    rw [← hmesh_rpow]; exact hu_le_s2d.trans (mul_le_mul_of_nonneg_left hd_le_mesh (Real.sqrt_nonneg _))
  have hscaleW' : (w : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 := scaleW
  have hbχ_over_w : (bχ : ℝ) / (w : ℝ) ≤ (16 * 128 / 33 : ℝ) * H * h ^ (e / 5120) := by
    have hbχ_hi : (bχ : ℝ) ≤ 16 * H * h ^ (e / 2 - 7 * (e / 5120)) := by
      rw [hbχ_eq]
      calc
        8 * Real.sqrt 2 * H * (u : ℝ) * h ^ (-(7 * (e / 5120)))
          ≤ 8 * Real.sqrt 2 * H * (Real.sqrt 2 * h ^ (e / 2)) * h ^ (-(7 * (e / 5120))) := by
            gcongr
        _ = 8 * (Real.sqrt 2 ^ 2) * H * (h ^ (e / 2) * h ^ (-(7 * (e / 5120)))) := by ring
        _ = 16 * H * h ^ (e / 2 - 7 * (e / 5120)) := by
            rw [Real.sq_sqrt (by norm_num), ← Real.rpow_add hh]; congr 2; ring
    have hw_pos : 0 < (w : ℝ) := w.property
    have hrpow_split : h ^ (e / 2 - 7 * (e / 5120)) =
        h ^ (e / 2 - e / 640) * h ^ (e / 5120) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    calc
      (bχ : ℝ) / (w : ℝ) ≤ (16 * H * h ^ (e / 2 - 7 * (e / 5120))) / (w : ℝ) :=
        div_le_div_of_nonneg_right hbχ_hi hw_pos.le
      _ = (16 * 128 / 33 : ℝ) * H * h ^ (e / 5120) := by
        rw [hrpow_split, hscaleW']
        have hpos' : h ^ (e / 2 - e / 640) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
        field_simp [hpos']
        ring
  have h2bχ_le_w2 : 2 * (bχ : ℝ) ≤ (w : ℝ) / 2 := by
    have h4 : 4 * ((bχ : ℝ) / (w : ℝ)) ≤ 1 := by
      have hsp := (fixedSourceThreshold_spec (K := (64 * 128 / 33 : ℝ) * H) (ε := e / 5120)
        (target := 1) (by positivity) (div_pos he_pos (by norm_num)) zero_lt_one).2.2
        h 1 hh hcap2 zero_lt_one le_rfl 1 le_rfl ((64 * 128 / 33 : ℝ) * H) (by positivity) le_rfl
      rw [one_mul, pow_one] at hsp
      calc
        4 * ((bχ : ℝ) / (w : ℝ)) ≤ 4 * ((16 * 128 / 33 : ℝ) * H * h ^ (e / 5120)) :=
          mul_le_mul_of_nonneg_left hbχ_over_w (by norm_num)
        _ = h ^ (e / 5120) * ((64 * 128 / 33 : ℝ) * H) := by ring
        _ ≤ 1 := hsp
    have h4' : 4 * (bχ : ℝ) ≤ (w : ℝ) := by
      have h1 : (4 * (bχ : ℝ)) / (w : ℝ) ≤ 1 := by rw [mul_div_assoc]; exact h4
      exact (div_le_one w.property).mp h1
    linarith
  have huw : (u : ℝ) ≤ (w : ℝ) := by linarith [hubχ, bχ.property, h2bχ_le_w2]
  have hd2_le_w : (d : ℝ) ^ 2 ≤ (w : ℝ) := by
    have hu2_le_u : (u : ℝ) ^ 2 ≤ (u : ℝ) := by nlinarith [u.property, hu1]
    linarith [hd2_le_2u2, hu2_le_u, hubχ, h2bχ_le_w2, w.property]
  -- Contraction ratios `u / w` and `u / bχ`
  have hu_over_w : (u : ℝ) / (w : ℝ) ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) := by
    have h1 : (u : ℝ) / (w : ℝ) ≤ (Real.sqrt 2 * h ^ (e / 2)) / (w : ℝ) :=
      div_le_div_of_nonneg_right hu_le_rpow w.property.le
    have hsplit : h ^ (e / 2) = h ^ (e / 2 - e / 640) * h ^ (e / 640) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have heq : (Real.sqrt 2 * h ^ (e / 2)) / (w : ℝ) = (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (e / 640) := by
      rw [hsplit, hscaleW']
      have hpos' : h ^ (e / 2 - e / 640) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
      field_simp [hpos']
    have hrpow : h ^ (e / 640) ≤ h ^ (7 * (e / 5120)) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
    exact (h1.trans_eq heq).trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
  have hu_over_bχ : (u : ℝ) / (bχ : ℝ) ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) := by
    have heq : (u : ℝ) / (bχ : ℝ) = (1 / (8 * Real.sqrt 2 * H)) * h ^ (7 * (e / 5120)) := by
      change (u : ℝ) / ((d₀ : ℝ) / ρ) = _
      rw [hd₀_eq]
      dsimp only [ρ]
      field_simp [u.property.ne', (show (0 : ℝ) < Real.sqrt 2 by positivity).ne', (show (0 : ℝ) < H by linarith).ne']
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hh.le _)
    have h1 : (1 : ℝ) / (8 * Real.sqrt 2 * H) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [hs2_ge1, hH1]
    have h2 : (1 : ℝ) ≤ 128 * Real.sqrt 2 / 33 := by nlinarith [hs2_ge1]
    exact h1.trans h2
  -- Projection drift `C_proj * (2 * bχ / w) ≤ 1 / 2`
  have hproj_small : registeredActualProjectionPrice n (J + 1) B_row I_row * (2 * (bχ : ℝ) / (w : ℝ)) ≤ 1 / 2 := by
    let C_proj := registeredActualProjectionPrice n (J + 1) B_row I_row
    have hCp : 0 ≤ C_proj := registered_actual_projection_price_nonneg n (J + 1) B_row I_row
    have hsp := (fixedSourceThreshold_spec (K := C_proj * ((32 * 128 / 33 : ℝ) * H)) (ε := e / 5120)
      (target := 1 / 2) (by positivity) (div_pos he_pos (by norm_num)) (by norm_num)).2.2
      h 1 hh hcap3 zero_lt_one le_rfl 1 le_rfl (C_proj * ((32 * 128 / 33 : ℝ) * H)) (by positivity) le_rfl
    rw [one_mul, pow_one] at hsp
    calc
      C_proj * (2 * (bχ : ℝ) / (w : ℝ)) = C_proj * (2 * ((bχ : ℝ) / (w : ℝ))) := by ring
      _ ≤ C_proj * (2 * ((16 * 128 / 33 : ℝ) * H * h ^ (e / 5120))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbχ_over_w (by norm_num)) hCp
      _ = h ^ (e / 5120) * (C_proj * ((32 * 128 / 33 : ℝ) * H)) := by ring
      _ ≤ 1 / 2 := hsp
  -- 4. Gate properties: support, compactness, nestedness, plateau on `closedBall z_pt radius`, jets
  have hgate_supp (m : ℕ) : tsupport (gate m) ⊆ closedBall c (bχ : ℝ) := by
    intro x hx
    have hnorm : ‖ρ • siteOffset d₀ x c‖ < 1 :=
      (history_visit_norm c w_g ρ m hx).trans_lt (history_visit_radius _).2.1
    rw [siteOffset, norm_smul, norm_smul, Real.norm_of_nonneg hρ_pos.le,
      Real.norm_of_nonneg (inv_nonneg.mpr d₀.property.le), ← mul_assoc] at hnorm
    have hinv : ρ * (d₀ : ℝ)⁻¹ = (bχ : ℝ)⁻¹ := by
      change ρ * (d₀ : ℝ)⁻¹ = ((d₀ : ℝ) / ρ)⁻¹
      field_simp [d₀.property.ne', hρ_pos.ne']
    rw [hinv] at hnorm
    have hlt : ‖x - c‖ < (bχ : ℝ) := by
      simpa only [mul_one] using (inv_mul_lt_iff₀ bχ.property).mp hnorm
    exact mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le)
  have hgate_comp (m : ℕ) : HasCompactSupport (gate m) :=
    (isCompact_closedBall c (bχ : ℝ)).of_isClosed_subset (isClosed_tsupport _) (hgate_supp m)
  have hgate_nested (m : ℕ) (x : X) (hx : x ∈ tsupport (gate m)) : gate (m + 1) x = 1 :=
    (history_visit_nested c w_g ρ m hx).eq_of_nhds
  have hrad_mono : ∀ k : ℕ, (1 / 4 : ℝ) ≤ historyVisitRadius k := by
    intro k
    induction k with
    | zero => simp [historyVisitRadius]
    | succ k ih => exact ih.trans (history_visit_radius k).2.2.le
  have hplateau : ∀ x ∈ closedBall z_pt radius,
      dist x c ≤ H * Real.sqrt 2 * (u : ℝ) * h ^ (-par.β) ∧
      x ∈ closedBall c (bχ : ℝ) ∧
      ∀ m, gate m x = 1 := by
    intro x hx
    have hdist_rad : dist x c ≤ H * (d : ℝ) * h ^ (-par.β) :=
      (dist_triangle x z_pt c).trans ((add_le_add (mem_closedBall.mp hx) le_rfl).trans hmoment.2.1)
    have hdist_u : dist x c ≤ H * Real.sqrt 2 * (u : ℝ) * h ^ (-par.β) := by
      calc
        dist x c ≤ H * (d : ℝ) * h ^ (-par.β) := hdist_rad
        _ ≤ H * (Real.sqrt 2 * (u : ℝ)) * h ^ (-par.β) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le_s2u hH0) (Real.rpow_nonneg hh.le _)
        _ = H * Real.sqrt 2 * (u : ℝ) * h ^ (-par.β) := by ring
    have hexp_pos : 0 ≤ 7 * (e / 5120) - par.β := by linarith [par.fine_width, he_pos]
    have hrpow_le1 : h ^ (7 * (e / 5120) - par.β) ≤ 1 := Real.rpow_le_one hh.le hh1 hexp_pos
    have hnorm_lt : ‖ρ • siteOffset d₀ x c‖ < 1 / 4 := by
      rw [siteOffset, norm_smul, norm_smul, Real.norm_of_nonneg hρ_pos.le,
        Real.norm_of_nonneg (inv_nonneg.mpr d₀.property.le), ← mul_assoc, ← dist_eq_norm]
      have hinv : ρ * (d₀ : ℝ)⁻¹ = (bχ : ℝ)⁻¹ := by
        change ρ * (d₀ : ℝ)⁻¹ = ((d₀ : ℝ) / ρ)⁻¹
        field_simp [d₀.property.ne', hρ_pos.ne']
      rw [hinv]
      calc
        (bχ : ℝ)⁻¹ * dist x c ≤ (bχ : ℝ)⁻¹ * (H * Real.sqrt 2 * (u : ℝ) * h ^ (-par.β)) :=
          mul_le_mul_of_nonneg_left hdist_u (inv_nonneg.mpr bχ.property.le)
        _ = (1 / 8 : ℝ) * h ^ (7 * (e / 5120) - par.β) := by
          rw [hbχ_eq, sub_eq_add_neg, Real.rpow_add hh, Real.rpow_neg hh.le]
          have hHpos : 0 < H := by linarith
          have hs2pos : 0 < Real.sqrt 2 := by positivity
          have hrp : 0 < h ^ (7 * (e / 5120)) := Real.rpow_pos_of_pos hh _
          field_simp [hHpos.ne', hs2pos.ne', u.property.ne', hrp.ne']
        _ ≤ (1 / 8 : ℝ) * 1 := mul_le_mul_of_nonneg_left hrpow_le1 (by norm_num)
        _ < 1 / 4 := by norm_num
    have hx_ball : x ∈ closedBall c (bχ : ℝ) := by
      rw [mem_closedBall]
      have h1 : (bχ : ℝ)⁻¹ * dist x c < 1 := by
        have hnorm' : (bχ : ℝ)⁻¹ * dist x c = ‖ρ • siteOffset d₀ x c‖ := by
          rw [siteOffset, norm_smul, norm_smul, Real.norm_of_nonneg hρ_pos.le,
            Real.norm_of_nonneg (inv_nonneg.mpr d₀.property.le), ← mul_assoc, ← dist_eq_norm]
          congr 1
          change ((d₀ : ℝ) / ρ)⁻¹ = ρ * (d₀ : ℝ)⁻¹
          field_simp [d₀.property.ne', hρ_pos.ne']
        rw [hnorm']; linarith
      exact ((inv_mul_lt_iff₀ bχ.property).mp h1).le.trans_eq (mul_one _)
    refine ⟨hdist_u, hx_ball, fun m ↦ ?_⟩
    exact (history_visit_plateau c w_g ρ m (hnorm_lt.trans_le (hrad_mono (2 * m)))).eq_of_nhds
  exact ⟨u, bχ, gate, hmoment, hpulse, hd2_le_2u2, hu2_le_2d2, hd_le_s2u, hu_le_s2d,
    hd1, hu1, hw1, hd2_le_w, hubχ, huw, h2bχ_le_w2, hu_over_w, hu_over_bχ, hproj_small,
    fun m ↦ history_visit_smooth c w_g ρ m, hgate_comp, hgate_supp, hgate_nested, hplateau,
    hCχ_gate c w_g ρ hρ_pos⟩

/-! ### 4.3 Deliverable 2B — Ball Retune (`owner_retuned_strain_on_ball` & Delayed Placement on `ball c (2 * bχ)`) -/

omit [DecidableEq Cut] in
/-- **Ball Retune (`owner_retuned_strain_on_ball`)**:
Proves `owner_retuned_strain` directly on the open room `O_room := ball c (2 * bχ)` across ALL stages
`i : Fin 3`, eliminating the radius gap between `O_source` (`~ h^(e/2)`) and the nested gate radius
`bχ` (`~ h^(e/2 - 7e/5120)`). -/
theorem owner_retuned_strain_on_ball
    {Host : Type*} {law : Host → ∀ k, MeasureTheory.Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : X}
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (site : MixedPhysicalSite Key idx n M)
    (rim : MaterialPhaseCollar site.atlas site.window) (o : idx)
    {N₁ : NormalMeanChart S₀ (criticalDim n - n) site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (stress : N₁.stress = j)
    {ord : ℕ} {t_row B_row I_row cap : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
    (J : ℕ) (order : J + 1 ≤ ord) (w : Pos) (fitW : (w : ℝ) ≤ 2 * t_row)
    (c : X) (bχ : Pos)
    (hballWin : closedBall c (2 * (bχ : ℝ)) ⊆ P.window)
    (hballTgt : closedBall c (2 * (bχ : ℝ)) ⊆ (site.chart o).target)
    (hprojSmall : registeredActualProjectionPrice n (J + 1) B_row I_row * (2 * (bχ : ℝ) / (w : ℝ)) ≤ 1 / 2)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (key : Key)
    (ξ : StrongDual ℝ X) (bounded : ‖ξ‖ ≤ cap)
    (registered : phase key = (rim.affine site.center site.scale o ξ (-(ξ c))).phase)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (cell : Cut) (k : ℤ) (hp : 0 < k) (hi : k ≤ 4) (d u : Pos)
    (hd1 : (d : ℝ) ≤ 1) (hδw : (d : ℝ) ^ 2 ≤ (w : ℝ))
    (hwave : wave key = (d : ℝ) ^ 2) (hpulse : (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2)
    (hpartSrc : tsupport (G.partition cell) ⊆ (site.chart o).source)
    (gate : X → ℝ) (hgateTgt : tsupport gate ⊆ (site.chart o).target)
    (hgateRim : (site.chart o).symm '' tsupport gate ⊆ rim.body o)
    (m_ord : ℕ) (hJm : J ≤ m_ord)
    (dst : X → (N₁.row c).ker →L[ℝ] ℂ) (E₀ : ℝ)
    (hkept : ∀ y, gate (c + (u : ℝ) • y) • dst y = dst y)
    (hlastJet : ForcingJet m_ord u univ univ (fun y ↦ dst ((u : ℝ)⁻¹ • (y - c))) E₀)
    (V_mode : QuarticModeField n M) :
    let e := site.chart o
    let L := site.withMaterialPhases phase wave
    let O_room := ball c (2 * (bχ : ℝ))
    let δ : Pos := ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.2⟩
    let row := Finsupp.single key k
    let carrier := materialIntegerPhase row (L.phase o) (L.wavelength o)
    let kU := U.carriers (L.phase o) (L.wavelength o)
    let kV := V.carriers (L.phase o) (L.wavelength o)
    let kZ := Z.carriers (L.phase o) (L.wavelength o)
    let pair := fun f ↦ quarticFoldedSourceRows j kU kV kZ e e row i f
    let rows := pair (fun y ↦ G.partition cell (e.symm y))
    let extended := pair (G.ownerMask cell o)
    let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
    let price := ownerResidualPrice n J B_row I_row cap
    let strain := fun a b f ↦ quarticPacketComponent e a b
      (linearStrain (I := IM) site.σ site.reference f)
    let total := registeredTerminalReaderPrice j price * E₀
    (∀ y ∈ P.window ∩ e.target, ∀ a b : X,
      let v := N₁.stress.symm (symmetricSquareProduct X a b)
      ∀ q : (N₁.row c).ker, proj y q.val = proj y v →
        (strain a b V_mode.realField y : ℂ) + Complex.I * (strain a b V_mode.imagField y : ℂ) -
          carrier y * ((extended.1 y v : ℂ) + Complex.I * (extended.2 y v : ℂ)) =
          -(2 * (carrier y * dst ((u : ℝ)⁻¹ • (y - c)) q))) →
    0 ≤ total ∧ ∃ err : X → ChartForm X,
      ContDiffOn ℝ ∞ err O_room ∧
      (∀ y ∈ O_room, ∀ a b, strain a b V_mode.realField y -
        (carrier y * integerReturnPrincipal j rows a b y).re = err y a b) ∧
      ForcingJet J δ O_room O_room err total := by
  intro e L O_room δ row carrier kU kV kZ pair rows extended proj price strain total hident
  have hO_cb : O_room ⊆ closedBall c (2 * (bχ : ℝ)) := ball_subset_closedBall
  have hO_win : O_room ⊆ P.window := hO_cb.trans hballWin
  have hO_tgt : O_room ⊆ e.target := hO_cb.trans hballTgt
  have hc_cb : c ∈ closedBall c (2 * (bχ : ℝ)) := mem_closedBall_self (by positivity)
  have hc_win : c ∈ P.window := hballWin hc_cb
  -- 1. Moving kernel test on `O_room` via `registered_terminal_projection`
  let C_proj := registeredActualProjectionPrice n (J + 1) B_row I_row
  let T_test := registeredTerminalTestPrice n S₀ J C_proj
  have hCp0 : 0 ≤ C_proj := registered_actual_projection_price_nonneg n (J + 1) B_row I_row
  have hT0 : 0 ≤ T_test := registered_terminal_test_price_nonneg J hCp0
  have hproj_jet : ForcingJet (J + 1) w P.window P.window proj C_proj :=
    registered_actual_projection_price site o P metricEq paid (J + 1) order w fitW
      P.window P.openWindow Subset.rfl
  have hmoving : ForcingJet J δ O_room O_room proj C_proj := by
    simpa only [max_eq_left ((div_le_one w.property).mpr hδw), one_pow, one_mul] using
      hproj_jet.change_width (v := δ) (Nat.le_succ J) hO_win hO_win
  have hfixed : ‖proj c‖ ≤ C_proj := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
      hproj_jet.budget.2.2 0 (Nat.zero_le _) c hc_win
  have hmem (y : X) (hy : y ∈ P.window) (v : S₀) : proj y v ∈ (N₁.row y).ker :=
    metricKernelProjection_mem _ (N₁.positive y (P.inDomain hy)) _ (N₁.onto y (P.inDomain hy)) v
  have hidem (y : X) (hy : y ∈ O_room) (v : S₀) : proj y (proj y v) = proj y v :=
    metricKernelProjection_of_mem _ _ _ (hmem y (hO_win hy) v)
  have hdrift_small : ∀ y ∈ O_room, ‖proj y - proj c‖ ≤ 1 / 2 := by
    intro y hy
    have hdrift : ‖proj y - proj c‖ ≤ C_proj * (‖y - c‖ / (w : ℝ)) := by
      apply spatial_reader_drift (convex_closedBall c (2 * (bχ : ℝ))) _ _ hc_cb (hO_cb hy)
      · intro x hx
        exact (hproj_jet.smooth.contDiffAt (P.openWindow.mem_nhds (hballWin hx))).differentiableAt (by simp)
      · intro x hx
        simpa only [pow_one, norm_iteratedFDeriv_one] using
          hproj_jet.budget.2.2 1 (Nat.succ_pos J) x (hballWin hx)
    have hy_dist : ‖y - c‖ ≤ 2 * (bχ : ℝ) := by
      rw [← dist_eq_norm]; exact (mem_ball.mp hy).le
    exact hdrift.trans ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hy_dist w.property.le) hCp0).trans hprojSmall)
  have htest (v : S₀) : ∃ q : X → (N₁.row c).ker,
      ForcingJet J δ O_room O_room q (T_test * ‖v‖) ∧ ∀ y ∈ O_room, proj y (q y).val = proj y v :=
    registered_terminal_projection isOpen_ball proj (proj c) (N₁.row c).ker
      (hmem c hc_win) hidem hmoving hfixed hdrift_small v
  -- 2. Retuned phase + jet on `O_room` via `owner_harmonic_on_gates` + `registered_terminal_retuned_jet`
  have hharm := owner_harmonic_on_gates site rim phase wave o key ξ c d registered hwave
    k hp u hpulse J bounded
  have hmodel := hharm.2.1 O_room
  have hsame := (hharm.2.2 gate hgateTgt hgateRim).1
  have hprice0 : 0 ≤ price := by
    unfold price ownerResidualPrice registeredTerminalStrainPrice
    have hpb0 : 0 ≤ ownerPhaseBudget J cap := by
      have hm0 : 0 ≤ max 1 (2 * cap) := zero_le_one.trans (le_max_left _ _)
      unfold ownerPhaseBudget; positivity
    positivity
  have hmask := (G.ownerMask_geometry cell o hpartSrc).2.2.2
  -- 3. Real strain readout via `registered_terminal_real_strain`
  obtain ⟨htot0, err, herrSm, herrDef, _, herrJet⟩ :=
    registered_terminal_real_strain j e site.σ site.reference V_mode.realField V_mode.imagField
      (O := O_room) isOpen_ball rows carrier (J := J) d hprice0 hlastJet.budget.2.1 (by
        intro a b v
        refine registered_terminal_retuned_jet hJm isOpen_ball c d u hd1 hi hpulse proj v dst
          carrier _ _ gate hkept hsame hlastJet ?_ hmodel (htest v)
        intro y hy q hq
        have hy_win := hO_win hy
        have hy_tgt := hO_tgt hy
        have hagree : G.ownerMask cell o y = G.partition cell (e.symm y) := (hmask y hy_tgt).eq_of_nhds
        have hread := hident y ⟨hy_win, hy_tgt⟩ a b
        rw [stress] at hread
        have h1 : extended.1 y = rows.1 y := by
          simp only [extended, rows, pair, quarticFoldedSourceRows, hagree]
        have h2 : extended.2 y = rows.2 y := by
          simp only [extended, rows, pair, quarticFoldedSourceRows, hagree]
        rw [h1, h2] at hread
        exact hread q hq)
  exact ⟨htot0, err, herrSm, herrDef, herrJet⟩

omit [DecidableEq Cut] in
/-- **Delayed Placement + Ball Retune (`delayed_placement_to_ownerStrainError_on_ball`)**:
Combines `P.registered_actual_delayed_terminal_placement` + `delayed_terminal_last_remainder_jet` +
`owner_retuned_strain_on_ball` on `O_room := ball c (2 * bχ)` and `room := e.symm '' closedBall c bχ`. -/
theorem delayed_placement_to_ownerStrainError_on_ball
    {stage depth : ℕ}
    {Host : Type*} {law : Host → ∀ k, MeasureTheory.Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : X}
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (site : MixedPhysicalSite Key idx n M) (par : PhysicalFeedbackParameters n stage)
    (hdepth : 1 ≤ depth)
    (rim : MaterialPhaseCollar site.atlas site.window) (o : idx)
    {N₁ : NormalMeanChart S₀ (criticalDim n - n) site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (stress : N₁.stress = j)
    {ord : ℕ} {t_row B_row I_row cap : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
    (J : ℕ) (order : J + 1 ≤ ord) (w : Pos) (fitW : (w : ℝ) ≤ 2 * t_row)
    (c : X) (bχ : Pos)
    (hballWin : closedBall c (2 * (bχ : ℝ)) ⊆ P.window)
    (hballTgt : closedBall c (2 * (bχ : ℝ)) ⊆ (site.chart o).target)
    (hprojSmall : registeredActualProjectionPrice n (J + 1) B_row I_row * (2 * (bχ : ℝ) / (w : ℝ)) ≤ 1 / 2)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (key : Key)
    (ξ : StrongDual ℝ X) (bounded : ‖ξ‖ ≤ cap)
    (registered : phase key = (rim.affine site.center site.scale o ξ (-(ξ c))).phase)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (cell : Cut) (k : ℤ) (hp : 0 < k) (hi : k ≤ 4) (d u : Pos)
    (hd1 : (d : ℝ) ≤ 1) (hδw : (d : ℝ) ^ 2 ≤ (w : ℝ))
    (hwave : wave key = (d : ℝ) ^ 2) (hpulse : (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2)
    (hpartSrc : tsupport (G.partition cell) ⊆ (site.chart o).source)
    (β : Fin 2 → StrongDual ℝ X)
    (gate : ℕ → X → ℝ)
    (hgateReg : ∀ m, ContDiff ℝ ∞ (gate m))
    (hgateComp : ∀ m, HasCompactSupport (gate m))
    (hgateHeld : ∀ m, tsupport (gate m) ⊆ P.window ∩ (site.chart o).target)
    (hgateFlat0 : ∀ y ∈ (site.chart o).target, (site.chart o).symm y ∈ tsupport (G.partition cell) → gate 0 y = 1)
    (hgateNested : ∀ m, ∀ y ∈ tsupport (gate m), gate (m + 1) y = 1)
    (hgateRim : (site.chart o).symm '' tsupport (gate (depth + 1)) ⊆ rim.body o)
    (A B : Fin (depth + 1) → SchwartzMap X ℂ)
    (a b : Fin (depth + 1) → SchwartzMap X (StrongDual ℝ X))
    (cost feed : Fin (depth + 1) → ℝ) (nc : ∀ m, 0 ≤ cost m) (nf : ∀ m, 0 ≤ feed m)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (N_ord G_ord m_ord : ℕ) (hJm : J ≤ m_ord) (hmG : m_ord ≤ G_ord)
    (tests : Fin 2 → (N₁.row c).ker)
    (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (inc : ℕ → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (balance : Fin (depth + 1 + 1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    {Z_geo : Set X} {ℓ_ref Δ_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref : ℝ} {ord_ref : ℕ}
    {B_tail₁ B_tail₂ : ℝ} :
    let e := site.chart o
    let L := site.withMaterialPhases phase wave
    let O_room := ball c (2 * (bχ : ℝ))
    let room := e.symm '' closedBall c (bχ : ℝ)
    let δ : Pos := ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.2⟩
    let row := Finsupp.single key k
    let carrier := materialIntegerPhase row (L.phase o) (L.wavelength o)
    let kU := U.carriers (L.phase o) (L.wavelength o)
    let kV := V.carriers (L.phase o) (L.wavelength o)
    let kZ := Z.carriers (L.phase o) (L.wavelength o)
    let pair := fun f ↦ quarticFoldedSourceRows j kU kV kZ e e row i f
    let rows := pair (fun y ↦ G.partition cell (e.symm y))
    let extended := pair (G.ownerMask cell o)
    let extRow := fun y v ↦ (extended.1 y v : ℂ) + Complex.I * (extended.2 y v : ℂ)
    let G_map := site.reference ∘ (e.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n))
    let cov := fun m ↦ ordinaryReturnCovectors c u β carrier (A m) (B m) (a m) (b m)
    let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
    let hom := fun (m : Fin (depth + 1)) y qv ↦
      (homogeneousStress N₁.stress G_map (fun t ↦ gate m.val t • (cov m t).1) y qv : ℂ) +
      Complex.I * (homogeneousStress N₁.stress G_map (fun t ↦ gate m.val t • (cov m t).2) y qv : ℂ)
    let pref := fun m : Fin (depth + 1 + 1) ↦ registeredDelayedPrefix inc m.val
    let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
    let unit := registeredTerminalDrive cost feed
    let γ := registeredTerminalLateExponent par depth
    let price := ownerResidualPrice n J B_row I_row cap
    let total := registeredTerminalReaderPrice j price * ((2 * unit (depth + 1) + B_tail₁ + B_tail₂) * site.amplitude ^ γ)
    PhysicalSourceRowGeometry N₁.stress site.σ G_map N₁.frame str
      (P.window ∩ e.target) Z_geo ℓ_ref Δ_ref ord_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref →
    ContDiffOn ℝ ∞ carrier (P.window ∩ e.target) →
    ContDiffOn ℝ ∞ extended.1 (P.window ∩ e.target) →
    ContDiffOn ℝ ∞ extended.2 (P.window ∩ e.target) →
    seed = ∑ m ∈ Finset.range (depth + 1), inc m →
    balance 0 = 0 →
    (∀ y (q : (N₁.row c).ker), seed y q = extRow (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) / 2) →
    (∀ y, G.ownerMask cell o (c + (u : ℝ) • y) = 0 → ∀ m : Fin (depth + 1 + 1), pref m y = 0) →
    (∀ m : Fin (depth + 1),
      tsupport (balance m.succ : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆
        (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport (gate m.val)) →
    (∀ m : Fin (depth + 1), ∀ y (q : (N₁.row c).ker),
      hom m (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) =
        carrier (c + (u : ℝ) • y) *
          (balance m.castSucc y q + (pref m.succ y q - pref m.castSucc y q) - balance m.succ y q)) →
    (∀ m : Fin (depth + 1),
      RegisteredFineReading (rect m.castSucc) tests (pref m.succ - pref m.castSucc)
        (feed m * site.amplitude ^ (registeredTerminalDriveExponent par m.val))) →
    (∀ m : Fin (depth + 1), ∀ value : ℝ,
      RegisteredFineReading (rect m.castSucc) tests (balance m.castSucc + (pref m.succ - pref m.castSucc)) value →
      RegisteredFineReading (rect m.succ) tests (balance m.succ)
        (cost m * site.amplitude ^ (-par.η) * site.amplitude ^ (7 * (blockExponent stage / 5120)) * value)) →
    ForcingJet m_ord u univ univ (fun y ↦ inc (depth - 1) ((u : ℝ)⁻¹ • (y - c))) (B_tail₁ * site.amplitude ^ γ) →
    ForcingJet m_ord u univ univ (fun y ↦ inc depth ((u : ℝ)⁻¹ • (y - c))) (B_tail₂ * site.amplitude ^ γ) →
    ∃ (U_edge V_edge : Fin (depth + 1) → M → Y),
      (∀ m, ContMDiff IM IY ∞ (U_edge m)) ∧
      (∀ m, ContMDiff IM IY ∞ (V_edge m)) ∧
      (∀ m, tsupport (U_edge m) ⊆ e.symm '' tsupport (gate m.val)) ∧
      (∀ m, tsupport (V_edge m) ⊆ e.symm '' tsupport (gate m.val)) ∧
      (∀ m,
        let first := fun (T : X → StrongDual ℝ S₀) (l : Fin (depth + 1)) ↦
          if l = 0 then T else 0
        RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G_map N₁.frame str e
          (P.window ∩ e.target) (gate m.val) (cov m) carrier
          (first extended.1 m) (first extended.2 m) (U_edge m) (V_edge m)) ∧
      tsupport (∑ m, U_edge m) ⊆ e.symm '' tsupport (gate depth) ∧
      tsupport (∑ m, V_edge m) ⊆ e.symm '' tsupport (gate depth) ∧
      ContMDiff IM IY ∞ (∑ m, U_edge m) ∧
      ContMDiff IM IY ∞ (∑ m, V_edge m) ∧
      ∃ err : X → ChartForm X,
        (∀ y ∈ O_room, ∀ v₁ v₂ : X,
          quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference (∑ m, U_edge m)) y -
            (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = err y v₁ v₂) ∧
        ForcingJet J δ O_room (e '' room) err total := by
  intro e L O_room room δ row carrier kU kV kZ pair rows extended extRow G_map str cov
    proj hom pref rect unit γ price total
    hgeoRef hcarSm hext1Sm hext2Sm hseedSum hbal0 hseedEq hprefZero hbalOut hlink hinject hvisit htail₁ htail₂
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hσ_ne : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have hcenterWin : c ∈ P.window := hballWin (mem_closedBall_self (by positivity))
  have hmetConst : ∀ y ∈ P.window ∩ e.target, N₁.metric y = N₁.metric c := fun y _ ↦ by rw [metricEq]
  obtain ⟨hflatMask, hmaskZero, _⟩ :=
    G.owner_masked_pair j cell o row gate hpartSrc hgateFlat0 hgateNested
  have hoff0 : ∀ y ∈ P.window ∩ e.target, y ∉ tsupport (gate 0) → extended.1 y = 0 ∧ extended.2 y = 0 := by
    intro y _ hout
    have hmz : G.ownerMask cell o y = 0 := by
      by_contra hne
      exact hout (subset_tsupport (gate 0) ((hflatMask 0 y (subset_tsupport _ hne)).trans_ne one_ne_zero))
    exact hmaskZero y hmz
  have hstart : balance 0 = pref 0 := hbal0.trans (registered_delayed_prefix_zero inc).symm
  obtain ⟨U_edge, V_edge, hUsm, hVsm, hUsupp, hVsupp, hreps, hUsumSupp, hVsumSupp,
      hUsumSm, hVsumSm, hstrainId⟩ :=
    P.registered_actual_delayed_terminal_placement (depth := depth) c hcenterWin u β he
      site.smooth hσ_ne gate hgateReg hgateComp hgateHeld
      (fun m _ ↦ hgateNested m) seed balance pref hstart A B a b carrier extended.1 extended.2
      hmetConst hgeoRef hcarSm hext1Sm hext2Sm hoff0 hseedEq hlink
  have hfoot : ∀ y, G.ownerMask cell o (c + (u : ℝ) • y) = 0 →
      seed y = 0 ∧ ∀ m : Fin (depth + 1 + 1), pref m y = 0 := by
    intro y hy
    refine ⟨?_, hprefZero y hy⟩
    ext q
    rw [hseedEq y q]
    obtain ⟨h1, h2⟩ := hmaskZero (c + (u : ℝ) • y) hy
    change extended.1 (c + (u : ℝ) • y) = 0 at h1
    change extended.2 (c + (u : ℝ) • y) = 0 at h2
    dsimp only [extRow]; rw [h1, h2]; simp
  obtain ⟨_, hkept, hlastJet⟩ :=
    delayed_terminal_last_remainder_jet (V := (N₁.row c).ker) par hdepth cost feed nc nf
      grid N_ord G_ord m_ord hmG site.positive site.small c u (G.ownerMask cell o) gate
      hflatMask (fun m _ ↦ hgateNested m) tests seed inc balance hseedSum hbal0 hfoot hbalOut
      hinject hvisit htail₁ htail₂
  let V_mode : QuarticModeField n M := ⟨∑ m, U_edge m, ∑ m, V_edge m, hUsumSm⟩
  have hgateTgt : tsupport (gate (depth + 1)) ⊆ e.target :=
    (hgateHeld (depth + 1)).trans inter_subset_right
  have hident : ∀ y ∈ P.window ∩ e.target, ∀ a₁ b₁ : X,
      let v := N₁.stress.symm (symmetricSquareProduct X a₁ b₁)
      ∀ q : (N₁.row c).ker, proj y q.val = proj y v →
        (quarticPacketComponent e a₁ b₁ (linearStrain (I := IM) site.σ site.reference V_mode.realField) y : ℂ) +
          Complex.I * (quarticPacketComponent e a₁ b₁ (linearStrain (I := IM) site.σ site.reference V_mode.imagField) y : ℂ) -
          carrier y * ((extended.1 y v : ℂ) + Complex.I * (extended.2 y v : ℂ)) =
          -(2 * (carrier y * registeredDelayedRemainder seed balance pref (Fin.last (depth + 1))
            ((u : ℝ)⁻¹ • (y - c)) q)) := by
    intro y hy a₁ b₁ v q hq
    have hread := hstrainId y hy a₁ b₁ q hq
    simpa only [V_mode, extRow, registeredDelayedRemainder, add_apply, sub_apply] using hread
  obtain ⟨_, err, _, hdef, herrJet⟩ :=
    owner_retuned_strain_on_ball j site rim o P metricEq stress paid J order w fitW c bχ
      hballWin hballTgt hprojSmall phase wave key ξ bounded registered G cell k hp hi d u
      hd1 hδw hwave hpulse hpartSrc (gate (depth + 1)) hgateTgt hgateRim m_ord hJm
      (registeredDelayedRemainder seed balance pref (Fin.last (depth + 1)))
      ((2 * unit (depth + 1) + B_tail₁ + B_tail₂) * site.amplitude ^ γ) hkept hlastJet V_mode hident
  have hroom_in_O : e '' room ⊆ O_room := by
    rintro _ ⟨pt, ⟨x, hx, rfl⟩, rfl⟩
    have hx_cb2 : x ∈ closedBall c (2 * (bχ : ℝ)) :=
      mem_closedBall.mpr ((mem_closedBall.mp hx).trans (by linarith [bχ.property]))
    rw [e.right_inv (hballTgt hx_cb2)]
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith [bχ.property]))
  have herrRoom : ForcingJet J δ O_room (e '' room) err total := by
    simpa only [div_self δ.property.ne', max_self, one_pow, one_mul] using
      herrJet.change_width (v := δ) le_rfl Subset.rfl hroom_in_O
  exact ⟨U_edge, V_edge, hUsm, hVsm, hUsupp, hVsupp, hreps, hUsumSupp, hVsumSupp,
    hUsumSm, hVsumSm, err, hdef, herrRoom⟩

/-! ### 4.4 Regime C (`RawDrivenOwnerSolve`) & Main Instantiation Theorems (`i : Fin 3`) -/

/-- **Regime C Structure (`RawDrivenOwnerSolve`)**:
Identical to Round 3's `UnscaledDrivenOwnerSolve`, with TRUE ZERO-`u` raw folded source scaling
`/ (u : ℝ)^3` in `slowEnvelope` (produced directly by `driven_terminal_sum_slowPair_raw`!).
- Cancels identically in `HistoryHarmonicReceipts` (`u^3 * (fee / u^3) = fee`)!
- Matches `quarticModeBill` at all stages `i : Fin 3` via `raw_movement_bill_of_margin` (`u^(-3) ≤ 3 * δ^(-3/2)`)! -/
structure RawDrivenOwnerSolve
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (a : Fin G.count) where
  owner : idx
  key : Key
  k : ℤ
  hk_pos : 0 < k
  hk_le : k ≤ 4
  orient : mixedGridLabel G.labels a = Finsupp.single key k ∨
    mixedGridLabel G.labels a = -Finsupp.single key k
  d : Pos
  u : Pos
  hd1 : (d : ℝ) ≤ 1
  hu1 : (u : ℝ) ≤ 1
  hwave : wave key = (d : ℝ) ^ 2
  hdelta : site.δ ≤ (d : ℝ) ^ 2
  hpulse : (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2
  hclock : site.δ ≤ 2 * (u : ℝ) ^ 2
  center : X
  ξ : StrongDual ℝ X
  hfreq : ‖ξ‖ ≤ (freq : ℝ)
  domain : Set X
  sample : Set X
  room : Set M
  openDomain : IsOpen domain
  sampleSub : sample ⊆ domain
  targetSub : domain ⊆ (site.chart owner).target
  compactRoom : IsCompact room
  partInRoom : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ room
  roomInSample : room ⊆ (site.chart owner).symm '' sample
  domainInWindow : (site.chart owner).symm '' domain ⊆ site.window owner
  roomInBall : ∀ y ∈ room,
    site.chart (G.origin (mixedGridCell G.labels a)) y ∈
      closedBall (nativeGridCenter (origin (G.origin (mixedGridCell G.labels a))) mesh
        (cellIdx (mixedGridCell G.labels a))) (materialGridRadius n mesh)
  affinePhase : ∀ x ∈ domain,
    (site.withMaterialPhases phase wave).phase owner key x = ξ (x - center)
  posMode : QuarticModeField n M
  imagSmooth : ContMDiff IM IY ∞ posMode.imagField
  modeSupp : tsupport posMode.realField ∪ tsupport posMode.imagField ⊆ room
  slowEnvelope :
    let depth := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depth i
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
    let tau := par.β + par.η
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
    let src := (book.1 i).positiveRate
    let speed := (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
      src.value site.amplitude site.δ tau i.val) / (u : ℝ) ^ 3
    SlowPair (grade₀ + 2) u center ξ domain
      (posMode.realField ∘ ((site.chart owner).symm : X → M))
      (posMode.imagField ∘ ((site.chart owner).symm : X → M)) speed
  ownerStrainError :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depth i
    let e := live.chart owner
    let c := mixedGridCell G.labels a
    let mask := fun y : X ↦ G.partition c (e.symm y)
    let row := Finsupp.single key k
    let carrier := materialIntegerPhase row (live.phase owner) (live.wavelength owner)
    let car := fun W : MixedPhysicalWeight Key n M ↦ W.carriers (live.phase owner) (live.wavelength owner)
    let rows := quarticFoldedSourceRows j (car U) (car V) (car Z) e e row i mask
    ∃ err : X → ChartForm X,
      (∀ y ∈ domain, ∀ v₁ v₂ : X,
        quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference posMode.realField) y -
          (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = err y v₁ v₂) ∧
      ForcingJet grade₀ ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.property⟩ domain (e '' room) err
        ((C_err : ℝ) * site.amplitude ^ γ_err)

def RawDrivenOwnerSolve.orientedMode
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)}
    {basis : Module.Basis (Fin n) ℝ X}
    {site : MixedPhysicalSite Key idx n M} {phase : Key → M → ℝ} {wave : Key → ℝ}
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {origin : idx → X} {mesh : Pos} {cellIdx : Cut → Fin n → ℤ}
    {freq K_slow C_err : ℝ≥0} {γ_err : ℝ} {a : Fin G.count}
    (S₁ : RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx freq K_slow C_err γ_err a) : QuarticModeField n M :=
  if mixedGridLabel G.labels a = Finsupp.single S₁.key S₁.k then S₁.posMode
  else ⟨S₁.posMode.realField, -S₁.posMode.imagField, S₁.posMode.realSmooth⟩

omit [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq Cut] in
theorem RawDrivenOwnerSolve.orientedMode_fields
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)}
    {basis : Module.Basis (Fin n) ℝ X}
    {site : MixedPhysicalSite Key idx n M} {phase : Key → M → ℝ} {wave : Key → ℝ}
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {origin : idx → X} {mesh : Pos} {cellIdx : Cut → Fin n → ℤ}
    {freq K_slow C_err : ℝ≥0} {γ_err : ℝ} {a : Fin G.count}
    (S₁ : RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx freq K_slow C_err γ_err a) :
    S₁.orientedMode.realField = S₁.posMode.realField ∧
    S₁.orientedMode.imagField =
      (if mixedGridLabel G.labels a = Finsupp.single S₁.key S₁.k
        then S₁.posMode.imagField else -S₁.posMode.imagField) ∧
    ContMDiff IM IY ∞ S₁.orientedMode.imagField ∧
    tsupport S₁.orientedMode.realField ∪ tsupport S₁.orientedMode.imagField ⊆ S₁.room := by
  unfold RawDrivenOwnerSolve.orientedMode
  split_ifs with h
  · exact ⟨rfl, rfl, S₁.imagSmooth, S₁.modeSupp⟩
  · refine ⟨rfl, rfl, S₁.imagSmooth.neg, ?_⟩
    simpa only [tsupport_neg] using S₁.modeSupp

omit [DecidableEq Cut] in
/-- **MAIN DELIVERABLE 2 THEOREM (`raw_driven_ownerSolve_of_room_and_folded_source`)**:
Directly constructs `Nonempty (RawDrivenOwnerSolve ...)` across ALL stages `i : Fin 3` from ONLY
room geometry (`MaterialHaarRoom`, `PurchasedNormalRowBounds`, `SlotInverseConditioning`,
`PhysicalSourceRowGeometry`) + raw stage-`i` folded source jets (`ForcingJet L₂ d ... (C_row * src_val)`),
with **ZERO** opaque `(seed, inc, balance, A, B, a_cov, b_cov, cost_d, feed_d, edgeBill)` or manual
`(u, bχ, gate, moment, affinePhase, geoRef, room, sample, domain)` hypotheses!

Every constant `(K_slow, C_err, entryCap)` AND `γ_err` is mechanically guaranteed **100% pre-state**
(quantified BEFORE `site`, `phase`, `wave`, `G`, `a`, `o`, `c`, `z_pt`, `P`, `t`)! -/
theorem raw_driven_ownerSolve_of_room_and_folded_source
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (s_scale : Pos) (r m₀ : ℕ) (i : Fin 3)
    (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (floor cap_ang B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ B_gram B_comp B_left C_row : ℝ)
    (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left)
    (hCrow0 : 0 ≤ C_row) :
    let depthG := nativeGridFeedbackDepth n r
    let depth := 2 * depthG + 1
    let grade₀ := quarticFeedbackBase m₀ depthG i
    let G_ord := grade₀ + 3
    let dbl := exists_slot_double_rows_rectangle (n := n) (M := M)
      (qFrame := criticalDim n - n) (Vg := S₀) floor cap_ang hfloor hcap_ang
    let grid := dbl.choose
    let hgrade := fun m : ℕ ↦ registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) 7 G_ord (depth + 1 - m)
    let rect := registeredPrimaryRectangles grid 7 G_ord (depth + 1)
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis atlas win r m₀ rawRates costBook
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let prices := costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depthG rates prices (nativeGridCountRate idx n)
    let src := (book.1 i).positiveRate
    let γ_err := registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
      (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ)
    let L₂ := (rect ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.snd
    let P_ord := (rect ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.fst
    ∃ (K_slow C_err : ℝ≥0) (entryCap : Pos),
      ∀ (site : MixedPhysicalSite Key idx n M)
        (hatlas : site.atlas = atlas) (hwin : site.window = win.window)
        (hscale : site.scale = s_scale) (hexp16 : site.exponent ≤ 1 / 16)
        (henter : site.amplitude ≤ (entryCap : ℝ))
        (hres : (P_ord : ℝ) ≤ 2 * (costBook.primaryCount.loss : ℝ))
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
        {Host : Type*} {law : Host → ∀ l, MeasureTheory.Measure (NativeMarkSource 96 l)}
        {body : Host → ∀ l, Set (NativeMarkSource 96 l)} {yc : X}
        {N₁ : NormalMeanChart S₀ (criticalDim n - n) site.reference (site.chart o) site.σ}
        (P : MaterialHaarRoom law body N₁ yc)
        (metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (stress : N₁.stress = j)
        (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
        (t : body (P.sheet j_slot) (P.arity j_slot))
        (cond : SlotInverseConditioning P j_slot c hc t (site.amplitude ^ par.η) floor cap_ang B_gram B_comp B_left)
        (hfreq : ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ (freq : ℝ))
        (hbeta : ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ)
        (registered : phase key = (rim.affine site.center site.scale o
          ((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val))
          (-((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) c))).phase)
        {ord : ℕ} {t_row R₀ R_B F₀ E₀ : ℝ}
        (hord : hgrade 0 + 1 ≤ ord)
        (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
        (w : Pos) (fitW : (w : ℝ) ≤ 2 * t_row)
        (scaleW : (w : ℝ) = 33 * site.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) / 128)
        (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
          N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
          (P.window ∩ (site.chart o).target) (P.window ∩ (site.chart o).target) w 1 ord cG G₀ R₀ R_B F₀ E₀)
        (z_pt : X)
        (toLattice : dist z_pt c ≤
          1 * ((2 * ((n : ℝ) + 1)) * (4 * ((n : ℝ) + 1) * (1 + 1 * (1 * 2 + 2)) *
            Real.sqrt (site.amplitude ^ blockExponent r))) +
          Real.sqrt (n : ℝ) * (Real.sqrt (site.amplitude ^ x_exp) * (2 / site.amplitude ^ par.β)))
        (hballP : closedBall c ((w : ℝ) / 2) ⊆ P.window ∩ (site.chart o).target)
        (hballWin : (site.chart o).symm '' closedBall c ((w : ℝ) / 2) ⊆ site.window o)
        (hballRim : (site.chart o).symm '' closedBall c ((w : ℝ) / 2) ⊆ rim.body o)
        (hpartSrc : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ (site.chart o).source)
        (hpartBall : (site.chart o) '' tsupport (G.partition (mixedGridCell G.labels a)) ⊆
          closedBall z_pt (2 * ((original_charged_chart_displacement_near site.atlas
            ⟨site.window, site.closed, site.inside⟩).choose_spec.2.choose *
              ((2 * ((n : ℝ) + 1)) * Real.sqrt (site.amplitude ^ blockExponent r)))))
        (hballGrid : ∀ y ∈ (site.chart o).symm '' closedBall c ((w : ℝ) / 2),
          site.chart (G.origin (mixedGridCell G.labels a)) y ∈
            closedBall (nativeGridCenter (origin (G.origin (mixedGridCell G.labels a))) meshGrid
              (cellIdx (mixedGridCell G.labels a))) (materialGridRadius n meshGrid)),
        let e := site.chart o
        let L := site.withMaterialPhases phase wave
        let d : Pos := ⟨Real.sqrt (site.amplitude ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let row := Finsupp.single key k
        let kU := U.carriers (L.phase o) (L.wavelength o)
        let kV := V.carriers (L.phase o) (L.wavelength o)
        let kZ := Z.carriers (L.phase o) (L.wavelength o)
        let extended := quarticFoldedSourceRows j kU kV kZ e e row i (G.ownerMask (mixedGridCell G.labels a) o)
        let src_val := src.value site.amplitude site.δ (par.β + par.η) i.val
        ForcingJet L₂ d (P.window ∩ e.target) (tsupport (G.ownerMask (mixedGridCell G.labels a) o))
          extended.1 (C_row * src_val) →
        ForcingJet L₂ d (P.window ∩ e.target) (tsupport (G.ownerMask (mixedGridCell G.labels a) o))
          extended.2 (C_row * src_val) →
        Nonempty (RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates costBook
          origin meshGrid cellIdx freq K_slow C_err γ_err a) := by
  intro depthG depth grade₀ G_ord dbl grid hgrade rect par rates prices book src γ_err L₂ P_ord
  have hdepthG1 : 1 ≤ depthG := nativeGridFeedbackDepth_ge_one n r
  have hdepth2 : 2 ≤ depth := by dsimp only [depth]; omega
  have hG1 : 1 ≤ G_ord := by dsimp only [G_ord]; omega
  -- Pre-state gate jet price `Cχ`
  obtain ⟨Cχ, hCχ1, hCχ_gate⟩ := prestate_nested_gate_jet_price n depth hgrade
  have hCχ0 : 0 ≤ Cχ := zero_le_one.trans hCχ1
  let H := prestateSlotMomentFactor atlas win
  have hH1 : 1 ≤ H := prestateSlotMomentFactor_ge_one atlas win
  let C_ratio : ℝ := 128 * Real.sqrt 2 / 33
  have hCrat0 : 0 ≤ C_ratio := by positivity
  -- Pre-state delayed Hermite solver constants (for `geoRef` constants `(s_scale^2 * cG, s_scale * G₀)`)
  have hcs_pos : 0 < (s_scale : ℝ) ^ 2 * cG := mul_pos (sq_pos_of_pos s_scale.property) hcG
  have hGs_nn : 0 ≤ (s_scale : ℝ) * G₀ := mul_nonneg s_scale.property.le hG₀
  obtain ⟨cost_d, feed_d, C_prof_max, hnc, hnf, hCpmax0, hiter⟩ :=
    exists_finite_delayed_hermite_iteration (M := M)
      j r depth G_ord hdepth2 hG1 floor cap_ang B_row I_row (freq : ℝ) Bβ
      ((s_scale : ℝ) ^ 2 * cG) ((s_scale : ℝ) * G₀) Cχ B_gram B_comp B_left H C_ratio
      hfloor hcap_ang hB0 hI0 (NNReal.coe_nonneg freq) hβ0 hcs_pos hGs_nn hCχ0 hBg0 hBc0 hBl0 hH1 hCrat0
  -- Scaled source multiplier `C_row_u := (√2)^L₂ * C_row` (to convert `d`-jet to `u`-jet via `u ≤ √2 * d`)
  let C_row_u : ℝ := (Real.sqrt 2) ^ L₂ * C_row
  have hCrow_u0 : 0 ≤ C_row_u := mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hCrow0
  let feed_eff : Fin (depth + 1) → ℝ := fun m ↦ feed_d m * (C_prof_max * C_row_u)
  have hnf_eff : ∀ m, 0 ≤ feed_eff m := fun m ↦ mul_nonneg (hnf m) (mul_nonneg hCpmax0 hCrow_u0)
  let unit_d := registeredTerminalDrive cost_d feed_d
  let K_slow : ℝ≥0 := prestateTotalDrivenSlowPrice j (criticalDim n - n) r m₀ i
    cG G₀ Cχ (freq : ℝ) Bβ B_row I_row C_row_u depth cost_d feed_eff
  let C_err : ℝ≥0 :=
    (max 0 (registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
      (2 * unit_d (depth + 1) * C_row_u * (src.coefficient : ℝ)))).toNNReal
  let entryCap : Pos := prestateBallRoomEntry atlas win r grade₀ B_row I_row
  refine ⟨K_slow, C_err, entryCap, ?_⟩
  intro site hatlas hwin hscale hexp16 henter hres rim phase wave U V Z G origin meshGrid cellIdx a
    o key k hk_pos hk_le horient x_exp hband hwave hdelta Host law body yc N₁ P metricEq stress
    j_slot c hc t cond hfreq hbeta registered ord t_row R₀ R_B F₀ E₀ hord paid w fitW scaleW geo
    z_pt toLattice hballP hballWin hballRim hpartSrc hpartBall hballGrid
    e L d row kU kV kZ extended src_val hRjet_d hIjet_d
  -- Align `site.atlas = atlas` and `site.window = win.window` cleanly
  have hwin_eq : (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas) =
      hatlas.symm ▸ win := by
    cases hatlas
    cases win with
    | mk ww wc wi =>
      simp only [MixedPriceGeometry.mk.injEq]
      exact hwin
  have hpar_eq : pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates costBook = par := by
    cases hatlas
    have h1 : (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas) = win := by
      simpa using hwin_eq
    rw [h1]
  have hprices_eq : costBook.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀ = prices := by
    cases hatlas
    cases win with
    | mk ww wc wi =>
      dsimp only at hwin
      subst hwin
      rfl
  have hbook_eq : prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depthG rates
      (costBook.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
      (nativeGridCountRate idx n) = book := by
    rw [hprices_eq]
  have hentry_site : site.amplitude ≤
      (prestateBallRoomEntry site.atlas ⟨site.window, site.closed, site.inside⟩ r grade₀ B_row I_row : ℝ) := by
    cases hatlas
    have h1 : (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas) = win := by
      simpa using hwin_eq
    rw [h1]; exact henter
  have hH_site : prestateSlotMomentFactor site.atlas ⟨site.window, site.closed, site.inside⟩ = H := by
    cases hatlas
    have h1 : (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas) = win := by
      simpa using hwin_eq
    rw [h1]
  -- 1. Concrete clock `u`, scale `bχ`, and nested smooth gates `gate` from `slot_nested_gates_and_clock`
  obtain ⟨u, bχ, gate, _, hpulse, hd2_le_2u2, _, hd_le_s2u, hu_le_s2d, hd1, hu1, hw1,
      hd2_le_w, hubχ, huw, h2bχ_le_w2, hu_over_w, hu_over_bχ, hprojSmall,
      hgateReg, hgateComp, hgateSupp, hgateNested, hplateau, hgateJet⟩ :=
    slot_nested_gates_and_clock (depth := depth) site par grade₀ B_row I_row hgrade hCχ_gate
      hband c z_pt toLattice k hk_pos hk_le w scaleW hentry_site
  -- Geometric containment derived from `2 * bχ ≤ w / 2` and `hballP / hballWin / hballRim / hballGrid`
  let O_room : Set X := ball c (2 * (bχ : ℝ))
  let sample : Set X := closedBall c (bχ : ℝ)
  let room : Set M := e.symm '' sample
  have hcb2_sub_w2 : closedBall c (2 * (bχ : ℝ)) ⊆ closedBall c ((w : ℝ) / 2) :=
    closedBall_subset_closedBall h2bχ_le_w2
  have hcb1_sub_cb2 : sample ⊆ closedBall c (2 * (bχ : ℝ)) :=
    closedBall_subset_closedBall (by linarith [bχ.property])
  have hcb1_sub_w2 : sample ⊆ closedBall c ((w : ℝ) / 2) := hcb1_sub_cb2.trans hcb2_sub_w2
  have hcb2_P : closedBall c (2 * (bχ : ℝ)) ⊆ P.window ∩ e.target := hcb2_sub_w2.trans hballP
  have hcb2_win : closedBall c (2 * (bχ : ℝ)) ⊆ P.window := hcb2_P.trans inter_subset_left
  have hcb2_tgt : closedBall c (2 * (bχ : ℝ)) ⊆ e.target := hcb2_P.trans inter_subset_right
  have hO_cb2 : O_room ⊆ closedBall c (2 * (bχ : ℝ)) := ball_subset_closedBall
  have hO_P : O_room ⊆ P.window ∩ e.target := hO_cb2.trans hcb2_P
  have hO_tgt : O_room ⊆ e.target := hO_cb2.trans hcb2_tgt
  have hO_winM : e.symm '' O_room ⊆ site.window o :=
    (Set.image_mono (hO_cb2.trans hcb2_sub_w2)).trans hballWin
  have hcb2_rim : e.symm '' closedBall c (2 * (bχ : ℝ)) ⊆ rim.body o :=
    (Set.image_mono hcb2_sub_w2).trans hballRim
  have hsample_O : sample ⊆ O_room :=
    fun x hx ↦ mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith [bχ.property]))
  have hcompRoom : IsCompact room :=
    (isCompact_closedBall c (bχ : ℝ)).image_of_continuousOn
      (e.continuousOn_symm.mono (hcb1_sub_cb2.trans hcb2_tgt))
  have hgate_cb2 (m : ℕ) : tsupport (gate m) ⊆ closedBall c (2 * (bχ : ℝ)) :=
    (hgateSupp m).trans hcb1_sub_cb2
  have hgate_held (m : ℕ) : tsupport (gate m) ⊆ P.window ∩ e.target :=
    (hgate_cb2 m).trans hcb2_P
  have hgate_rim : e.symm '' tsupport (gate (depth + 1)) ⊆ rim.body o :=
    (Set.image_mono (hgate_cb2 (depth + 1))).trans hcb2_rim
  have hgate_room : e.symm '' tsupport (gate depth) ⊆ room := Set.image_mono (hgateSupp depth)
  -- Partition & ownerMask containment inside `closedBall z_pt radius ⊆ sample ⊆ O_room`
  have hmask_eq_img : tsupport (G.ownerMask (mixedGridCell G.labels a) o) =
      e '' tsupport (G.partition (mixedGridCell G.labels a)) :=
    (G.ownerMask_geometry (mixedGridCell G.labels a) o hpartSrc).1
  have hmask_rad : tsupport (G.ownerMask (mixedGridCell G.labels a) o) ⊆
      closedBall z_pt (2 * ((original_charged_chart_displacement_near site.atlas
        ⟨site.window, site.closed, site.inside⟩).choose_spec.2.choose *
          ((2 * ((n : ℝ) + 1)) * Real.sqrt (site.amplitude ^ blockExponent r)))) := by
    rw [hmask_eq_img]; exact hpartBall
  have hmask_sample : tsupport (G.ownerMask (mixedGridCell G.labels a) o) ⊆ sample :=
    fun x hx ↦ (hplateau x (hmask_rad hx)).2.1
  have hmask_cb2 : tsupport (G.ownerMask (mixedGridCell G.labels a) o) ⊆ closedBall c (2 * (bχ : ℝ)) :=
    hmask_sample.trans hcb1_sub_cb2
  have hmask_O : tsupport (G.ownerMask (mixedGridCell G.labels a) o) ⊆ O_room :=
    hmask_sample.trans hsample_O
  have hpartRoom : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ room := by
    intro pt hpt
    have he_mem : e pt ∈ sample := hmask_sample (by rw [hmask_eq_img]; exact ⟨pt, hpt, rfl⟩)
    exact ⟨e pt, he_mem, e.left_inv (hpartSrc hpt)⟩
  have hgateFlat (m : ℕ) (x : X) (hx : x ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) o)) :
      gate m x = 1 := (hplateau x (hmask_rad hx)).2.2 m
  have hgateFlat0 : ∀ y ∈ e.target, e.symm y ∈ tsupport (G.partition (mixedGridCell G.labels a)) →
      gate 0 y = 1 := by
    intro y hy hpt
    have hy_mask : y ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) o) := by
      rw [hmask_eq_img]; exact ⟨e.symm y, hpt, e.right_inv hy⟩
    exact hgateFlat 0 y hy_mask
  have hmoment_mask : ∀ x ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) o),
      dist x c ≤ H * Real.sqrt 2 * (u : ℝ) * site.amplitude ^ (-par.β) := by
    intro x hx
    have h1 := (hplateau x (hmask_rad hx)).1
    rwa [hH_site] at h1
  -- Phase germ & smoothness from `registered` + `hcb2_rim`
  let field := P.original j_slot
  let pt_ang := (c, field.offset c + P.samplingRadius • t.val)
  let ξ := field.frequency pt_ang
  let β := field.angular.right pt_ang
  let carrier := materialIntegerPhase row (L.phase o) (L.wavelength o)
  have haff_cb2 : ∀ x ∈ closedBall c (2 * (bχ : ℝ)), L.phase o key =ᶠ[𝓝 x] fun z ↦ ξ (z - c) := by
    intro x hx
    let ext := rim.affine site.center site.scale o ξ (-(ξ c))
    have hreg : L.phase o key = ext.phase ∘ (e.symm : X → M) := by
      change phase key ∘ (e.symm : X → M) = _; rw [registered]
    have hins : x ∈ (rim.localAffine site.center site.scale o ξ (-(ξ c))).body :=
      ⟨e.symm x, hcb2_rim ⟨x, hx, rfl⟩, e.right_inv (hcb2_tgt hx)⟩
    rw [hreg]
    refine (ext.body_germ hins).symm.trans ?_
    filter_upwards with z
    change ξ z + -(ξ c) = ξ (z - c)
    rw [map_sub, sub_eq_add_neg]
  have haff_O : ∀ x ∈ O_room, L.phase o key x = ξ (x - c) :=
    fun x hx ↦ (haff_cb2 x (hO_cb2 hx)).eq_of_nhds
  have hcarSm : ContDiffOn ℝ ∞ carrier (P.window ∩ e.target) :=
    (owner_harmonic_on_gates site rim phase wave o key ξ c d registered hwave k hk_pos u hpulse
      grade₀ hfreq).1.mono inter_subset_right
  -- 2. Construct `geoRef` automatically from `geo` + `paid` via `reference_hermite_geometry`!
  have hpaid_Ω : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord
      (P.window ∩ e.target) t_row B_row I_row :=
    purchasedNormalRowBounds_mono paid inter_subset_left
  have hgeoRef_full :=
    reference_hermite_geometry site o N₁ (registeredStressCoordinateMetric n)
      (P.window ∩ e.target) (P.window ∩ e.target) (P.openWindow.inter e.open_target)
      Subset.rfl (inter_subset_left.trans P.inDomain) hpaid_Ω w fitW geo
  have hgeoRef_cb2 : PhysicalSourceRowGeometry j site.σ (site.reference ∘ (e.symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
      (P.window ∩ e.target) (closedBall c (2 * (bχ : ℝ))) w 1 (hgrade 0 + 1)
      ((s_scale : ℝ) ^ 2 * cG) ((s_scale : ℝ) * G₀)
      ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead N₁.stress l‖) * B_row)
      (1 + I_row) 2 1 := by
    rw [← stress, ← hscale]
    exact physicalSourceRowGeometry_mono_sample_order hgeoRef_full hcb2_P hord
  -- 3. Convert raw folded source jets from `d` to `u` (`u ≤ √2 * d`)
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hsrc0 : 0 ≤ src_val := src.value_nonneg site.positive.le hδpos.le _ i.val
  have hM_ext0 : 0 ≤ C_row_u * src_val := mul_nonneg hCrow_u0 hsrc0
  have hRjet_u : ForcingJet L₂ u O_room (tsupport (G.ownerMask (mixedGridCell G.labels a) o))
      extended.1 (C_row_u * src_val) := by
    have h1 := hRjet_d.change_width_of_le_mul (B := Real.sqrt 2) (by norm_num) hu_le_s2d
    have h2 := h1.change_width (v := u) le_rfl hO_P Subset.rfl
    refine h2.increase (le_of_eq ?_)
    simp only [div_self u.property.ne', max_self, one_pow, one_mul, C_row_u]; ring
  have hIjet_u : ForcingJet L₂ u O_room (tsupport (G.ownerMask (mixedGridCell G.labels a) o))
      extended.2 (C_row_u * src_val) := by
    have h1 := hIjet_d.change_width_of_le_mul (B := Real.sqrt 2) (by norm_num) hu_le_s2d
    have h2 := h1.change_width (v := u) le_rfl hO_P Subset.rfl
    refine h2.increase (le_of_eq ?_)
    simp only [div_self u.property.ne', max_self, one_pow, one_mul, C_row_u]; ring
  obtain ⟨_, hmaskZero, _⟩ :=
    G.owner_masked_pair j (mixedGridCell G.labels a) o row gate hpartSrc hgateFlat0 hgateNested
  have hbeta_eta : (P_ord : ℝ) * par.β ≤ 2 * par.η :=
    pricedGridParameters_beta_eta_of_primaryCount_loss (q := q) j dual basis atlas win r m₀
      rawRates costBook P_ord hres
  -- 4. Run Deliverable 1 (`exists_finite_delayed_hermite_iteration`) to construct `(seed, inc, balance, A, B, a_cov, b_cov)`!
  obtain ⟨seed, inc, balance, A_all, B_all, a_cov, b_cov, hseedSum, hbal0, hinc_t1, hinc_t2,
      hseedEq, hprefZero, hbalSupp, hlink, hinject, hvisit, hprof⟩ :=
    hiter par P metricEq stress j_slot c hc t site.positive site.small cond hord paid w bχ u
      fitW hw1 huw hubχ hu1 hu_over_w hu_over_bχ hcb2_P hgeoRef_cb2 hfreq hbeta
      gate hgateReg hgateComp hgate_cb2 hgateNested hgateJet O_room isOpen_ball hO_P
      (G.ownerMask (mixedGridCell G.labels a) o) hmask_cb2 hmask_O hgateFlat
      extended.1 extended.2 hRjet_d.smooth hIjet_d.smooth hmaskZero hM_ext0 hRjet_u hIjet_u
      hmoment_mask hbeta_eta key k hk_pos (L.phase o) (L.wavelength o) c
      (by rw [show L.wavelength o key = wave key from rfl, hwave]; exact hpulse) haff_cb2
  -- 5. Run Deliverable 2B (`delayed_placement_to_ownerStrainError_on_ball`) with `B_tail₁ = B_tail₂ = 0`!
  let phys := field.angular.physical pt_ang (field.inside c hc t)
  let tests : Fin 2 → (N₁.row c).ker := fun l ↦ ⟨field.angular.left pt_ang l, (phys.2.1 l).1⟩
  let feed_M : Fin (depth + 1) → ℝ := fun m ↦ feed_d m * (C_row_u * src_val)
  have hnf_M : ∀ m, 0 ≤ feed_M m := fun m ↦ mul_nonneg (hnf m) hM_ext0
  have htail1 : ForcingJet grade₀ u univ univ (fun y ↦ inc (depth - 1) ((u : ℝ)⁻¹ • (y - c)))
      (0 * site.amplitude ^ registeredTerminalLateExponent par depth) := by
    rw [hinc_t1, zero_mul]
    exact ForcingJet.const (0 : (N₁.row c).ker →L[ℝ] ℂ) |>.increase (by simp)
  have htail2 : ForcingJet grade₀ u univ univ (fun y ↦ inc depth ((u : ℝ)⁻¹ • (y - c)))
      (0 * site.amplitude ^ registeredTerminalLateExponent par depth) := by
    rw [hinc_t2, zero_mul]
    exact ForcingJet.const (0 : (N₁.row c).ker →L[ℝ] ℂ) |>.increase (by simp)
  obtain ⟨U_edge, V_edge, hUsm, hVsm, hUsupp, hVsupp, hreps, hUsumSupp, hVsumSupp,
      hUsumSm, hVsumSm, err, hdef, herrJet⟩ :=
    delayed_placement_to_ownerStrainError_on_ball (depth := depth) j site par (by omega) rim o P
      metricEq stress paid grade₀ (by
        have hge := grade_le_rect2_snd grid hdepth2 (G_ord := G_ord)
        have hst1 := (registered_primary_orders grid (registeredPrimarySectionSlots grid) 7 G_ord (depth + 1)).2.2 1 (by omega)
        have hcap1 := (registered_primary_orders grid (registeredPrimarySectionSlots grid) 7 G_ord (depth + 1)).2.1 1
        dsimp only [grade₀, G_ord] at hge hord ⊢; omega)
      w fitW c bχ hcb2_win hcb2_tgt hprojSmall phase wave key ξ hfreq registered G
      (mixedGridCell G.labels a) k hk_pos hk_le d u hd1 hd2_le_w hwave hpulse hpartSrc β gate
      hgateReg hgateComp hgate_held hgateFlat0 hgateNested hgate_rim A_all B_all a_cov b_cov
      cost_d feed_M hnc hnf_M grid 7 G_ord grade₀ le_rfl (by dsimp only [G_ord]; omega) tests
      seed inc balance hgeoRef_full hcarSm hRjet_d.smooth hIjet_d.smooth hseedSum hbal0
      hseedEq hprefZero hbalSupp hlink hinject hvisit htail1 htail2
  -- 6. Run Section 1 (`driven_terminal_sum_slowPair_raw`) for the raw zero-`u` `SlowPair`!
  have hL2_ge : grade₀ + 3 ≤ L₂ := grade_le_rect2_snd grid hdepth2
  have hpow3_ge1 : (1 : ℝ) ≤ site.amplitude ^ (-(3 : ℝ) * par.η) := by
    rw [Real.rpow_neg site.positive.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos site.positive _)).mpr
      (Real.rpow_le_one site.positive.le site.small (by linarith [par.eta_pos]))
  have hRjet_O : ForcingJet (grade₀ + 3) u O_room O_room extended.1
      (C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) := by
    have hfull := forcingJet_of_vanish_off_tsupport isOpen_ball
      (fun x _ hx ↦ (hmaskZero x hx).1) hRjet_u
    have hdeg := hfull.change_width (v := u) hL2_ge Subset.rfl Subset.rfl
    refine hdeg.increase ?_
    simp only [div_self u.property.ne', max_self, one_pow, one_mul]
    calc
      C_row_u * src_val = C_row_u * (1 * src_val) := by ring
      _ ≤ C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow3_ge1 hsrc0) hCrow_u0
  have hIjet_O : ForcingJet (grade₀ + 3) u O_room O_room extended.2
      (C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) := by
    have hfull := forcingJet_of_vanish_off_tsupport isOpen_ball
      (fun x _ hx ↦ (hmaskZero x hx).2) hIjet_u
    have hdeg := hfull.change_width (v := u) hL2_ge Subset.rfl Subset.rfl
    refine hdeg.increase ?_
    simp only [div_self u.property.ne', max_self, one_pow, one_mul]
    calc
      C_row_u * src_val = C_row_u * (1 * src_val) := by ring
      _ ≤ C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow3_ge1 hsrc0) hCrow_u0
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
    dsimp only [edgeBill, feed_M, feed_eff]
    rw [h1, h2]
    ring
  have hgradeGe : ∀ m : Fin (depth + 1), grade₀ + 2 + 1 ≤ hgrade m.val := by
    intro m
    have hmono : Monotone (registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) 7 G_ord) := by
      refine monotone_nat_of_le_succ fun l ↦ ?_
      have hst := (registered_primary_orders grid (registeredPrimarySectionSlots grid) 7 G_ord (l + 1)).2.2 0 (Nat.succ_pos l)
      have h1 : registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) 7 G_ord l + 1 ≤
          registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) 7 G_ord (l + 1) := by simpa using hst.2.2.2
      omega
    have h0 := hmono (Nat.zero_le (depth + 1 - m.val))
    simpa [hgrade, G_ord, registeredPrimaryOrder] using h0
  have hcut_O : ∀ m : Fin (depth + 1), ForcingJet (hgrade m.val + 1) bχ O_room O_room (gate m.val) Cχ :=
    fun m ↦ by
      simpa only [div_self bχ.property.ne', max_self, one_pow, one_mul] using
        (hgateJet m).change_width (v := bχ) le_rfl (subset_univ _) (subset_univ _)
  have hphaseEq : EqOn carrier (doubleVisitPhase u c ξ) O_room :=
    (materialIntegerPhase_single_orientations key k hk_pos (L.phase o) (L.wavelength o) u c ξ
      (by rw [show L.wavelength o key = wave key from rfl, hwave]; exact hpulse) haff_O).1
  have hoff0 : ∀ y ∈ P.window ∩ e.target, y ∉ tsupport (gate 0) → extended.1 y = 0 ∧ extended.2 y = 0 := by
    intro y _ hout
    have hmz : G.ownerMask (mixedGridCell G.labels a) o y = 0 := by
      by_contra hne
      exact hout (subset_tsupport (gate 0) ((hgateFlat 0 y (subset_tsupport _ hne)).trans_ne one_ne_zero))
    exact hmaskZero y hmz
  have hmet_c : N₁.metric c = registeredStressCoordinateMetric n := congrFun metricEq c
  have hreps_j : ∀ m : Fin (depth + 1),
      let first := fun (T : X → StrongDual ℝ S₀) (l : Fin (depth + 1)) ↦ if l = 0 then T else 0
      RegisteredSlotRepresentatives j (registeredStressCoordinateMetric n) site.σ
        (site.reference ∘ (e.symm : X → M)) N₁.frame
        (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n))) e
        (P.window ∩ e.target) (gate m.val) (ordinaryReturnCovectors c u β carrier (A_all m) (B_all m) (a_cov m) (b_cov m))
        carrier (first extended.1 m) (first extended.2 m) (U_edge m) (V_edge m) := by
    intro m; rw [← stress, ← hmet_c]; exact hreps m
  have hgeo_j : PhysicalSourceRowGeometry j site.slope (site.G ∘ (e.symm : X → M)) N₁.frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
      (P.window ∩ e.target) (P.window ∩ e.target) w 1 ord cG G₀ R₀ R_B F₀ E₀ := by
    rw [← stress]; exact geo
  have hgeoRef_j : PhysicalSourceRowGeometry j site.σ (site.reference ∘ (e.symm : X → M)) N₁.frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
      (P.window ∩ e.target) (P.window ∩ e.target) w 1 ord ((site.scale : ℝ) ^ 2 * cG) ((site.scale : ℝ) * G₀)
      ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead N₁.stress l‖) * B_row) (1 + I_row) 2 1 := by
    rw [← stress]; exact hgeoRef_full
  have hord_slow : grade₀ + 2 + 2 ≤ ord := by
    have h0 := hgradeGe 0
    have hcap0 := (registered_primary_orders grid (registeredPrimarySectionSlots grid) 7 G_ord (depth + 1)).2.1 0
    omega
  have hslow_raw := driven_terminal_sum_slowPair_raw (J := grade₀ + 2) (depth := depth)
    par N₁ j (registeredStressCoordinateMetric n) c (P.inDomain hc) stress hmet_c
    hgeo_j hgeoRef_j (P.openWindow.inter e.open_target) inter_subset_right isOpen_ball hO_P hO_P
    (hO_P.trans (inter_subset_left.trans P.inDomain)) hO_P hord_slow hubχ huw hu1 fitW hcG hG₀
    hpaid_Ω β ξ hbeta hfreq carrier hcarSm hphaseEq extended.1 extended.2 hRjet_d.smooth hIjet_d.smooth
    gate (hgateComp 0) (hgate_held 0) (hgateReg 0).contDiffOn hoff0 hgrade hgradeGe hcut_O
    A_all B_all a_cov b_cov cost_d feed_eff hnc hnf_eff hsrc0 hCrow_u0 hRjet_O hIjet_O
    edgeBill (fun _ ↦ le_rfl) hprof_eff U_edge V_edge hUsm hVsm (hUsupp 0) (hVsupp 0) hreps_j
  have hKtot_le :
      registeredFineSlowLiftPrice j (criticalDim n - n) (grade₀ + 3) cG G₀ Cχ (freq : ℝ) Bβ B_row I_row *
          (∑ m : Fin (depth + 1), (registeredTerminalDrive cost_d feed_eff m.val + feed_eff m)) +
        forcedNormalLiftPrice (criticalDim n - n) (grade₀ + 3) B_row I_row * C_row_u ≤
      (K_slow : ℝ) := by
    dsimp only [K_slow, prestateTotalDrivenSlowPrice, prestateDrivenSlowPrice, grade₀, depthG]
    push_cast
    rw [Real.coe_toNNReal _ (le_max_left 0 _), Real.coe_toNNReal _ (le_max_left 0 _)]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)
  have hslow : SlowPair (grade₀ + 2) u c ξ O_room
      ((∑ m, U_edge m) ∘ (e.symm : X → M)) ((∑ m, V_edge m) ∘ (e.symm : X → M))
      ((K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3) :=
    hslow_raw.increase (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKtot_le (mul_nonneg (Real.rpow_nonneg site.positive.le _) hsrc0))
      (pow_nonneg u.property.le 3))
  -- 7. Upgrade error jet bound from `2 * unit_M (depth + 1) * h ^ γ` to `(C_err : ℝ) * h ^ γ_err`!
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
            (3 * (i.val : ℝ) / 2) * site.exponent) ≤
        site.amplitude ^ γ_err := by
      apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      dsimp only [γ_err]
      have h1 : (3 * (i.val : ℝ) / 2) * site.exponent ≤ (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp16 (by positivity)
      linarith
    have hread0 : 0 ≤ registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) :=
      owner_reader_prepaid j grade₀ B_row I_row (freq : ℝ)
    have hunit0 : 0 ≤ unit_d (depth + 1) :=
      (registered_terminal_driven_balance par cost_d feed_d hnc hnf).1 (depth + 1)
    have hcoeff_le :
        registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
            (2 * unit_d (depth + 1) * C_row_u * (src.coefficient : ℝ)) ≤
        (C_err : ℝ) := by
      dsimp only [C_err]
      rw [Real.coe_toNNReal _ (le_max_left 0 _)]
      exact le_max_right _ _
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
  -- 8. Assemble `RawDrivenOwnerSolve`!
  refine ⟨{
    owner := o
    key := key
    k := k
    hk_pos := hk_pos
    hk_le := hk_le
    orient := horient
    d := d
    u := u
    hd1 := hd1
    hu1 := hu1
    hwave := hwave
    hdelta := hdelta
    hpulse := hpulse
    hclock := hdelta.trans hd2_le_2u2
    center := c
    ξ := ξ
    hfreq := hfreq
    domain := O_room
    sample := sample
    room := room
    openDomain := isOpen_ball
    sampleSub := hsample_O
    targetSub := hO_tgt
    compactRoom := hcompRoom
    partInRoom := hpartRoom
    roomInSample := Subset.rfl
    domainInWindow := hO_winM
    roomInBall := fun y hy ↦ hballGrid y (Set.image_mono hcb1_sub_w2 hy)
    affinePhase := haff_O
    posMode := ⟨∑ m, U_edge m, ∑ m, V_edge m, hUsumSm⟩
    imagSmooth := hVsumSm
    modeSupp := union_subset (hUsumSupp.trans hgate_room) (hVsumSupp.trans hgate_room)
    slowEnvelope := by
      dsimp only
      rw [hpar_eq, hbook_eq]
      exact hslow
    ownerStrainError := ⟨err, hdef, herrJet.increase herr_le⟩
  }⟩

omit [DecidableEq Cut] in
/-- **Regime B Compatibility Bridge**:
Converts any `RawDrivenOwnerSolve` into Round 3's `UnscaledDrivenOwnerSolve` whenever the caller
supplies an extra `(d : ℝ)` factor on the source (using `d ≤ √2 * u ≤ 2 * u`). -/
theorem rawDrivenOwnerSolve_to_unscaled_of_d_factor
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)}
    {basis : Module.Basis (Fin n) ℝ X}
    {site : MixedPhysicalSite Key idx n M} {phase : Key → M → ℝ} {wave : Key → ℝ}
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {origin : idx → X} {mesh : Pos} {cellIdx : Cut → Fin n → ℤ}
    {freq K_slow C_err : ℝ≥0} {γ_err : ℝ} {a : Fin G.count}
    (S₁ : RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx freq K_slow C_err γ_err a)
    (hscaled :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let rates := fun t : Fin 3 ↦ (rawRates t).buffered
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      let tau := par.β + par.η
      let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
        j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
      let src := (book.1 i).positiveRate
      SlowPair (grade₀ + 2) S₁.u S₁.center S₁.ξ S₁.domain
        (S₁.posMode.realField ∘ ((site.chart S₁.owner).symm : X → M))
        (S₁.posMode.imagField ∘ ((site.chart S₁.owner).symm : X → M))
        ((S₁.d : ℝ) * ((K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
          src.value site.amplitude site.δ tau i.val) / (S₁.u : ℝ) ^ 3))) :
    Nonempty (UnscaledDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx freq (2 * K_slow) C_err γ_err a) := by
  have hd_le_2u : (S₁.d : ℝ) ≤ 2 * (S₁.u : ℝ) := by
    have hk4 : (S₁.k : ℝ) ≤ 4 := by exact_mod_cast S₁.hk_le
    have hsq : (S₁.d : ℝ) ^ 2 ≤ (2 * (S₁.u : ℝ)) ^ 2 := by
      have h1 : 2 * (S₁.d : ℝ) ^ 2 ≤ 4 * (S₁.u : ℝ) ^ 2 := by
        rw [← S₁.hpulse]; exact mul_le_mul_of_nonneg_right hk4 (sq_nonneg _)
      nlinarith [sq_nonneg (S₁.u : ℝ)]
    exact (sq_le_sq₀ S₁.d.property.le (mul_nonneg (by norm_num) S₁.u.property.le)).mp hsq
  have hslow :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let rates := fun t : Fin 3 ↦ (rawRates t).buffered
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      let tau := par.β + par.η
      let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
        j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
      let src := (book.1 i).positiveRate
      SlowPair (grade₀ + 2) S₁.u S₁.center S₁.ξ S₁.domain
        (S₁.posMode.realField ∘ ((site.chart S₁.owner).symm : X → M))
        (S₁.posMode.imagField ∘ ((site.chart S₁.owner).symm : X → M))
        (((2 * K_slow : ℝ≥0) : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
          src.value site.amplitude site.δ tau i.val) / (S₁.u : ℝ) ^ 2) := by
    refine hscaled.increase ?_
    have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have hnn : 0 ≤ (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * _) *
        (((prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis m₀
          (nativeGridFeedbackDepth n r) (fun t ↦ (rawRates t).buffered)
          (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
          (nativeGridCountRate idx n)).1 i).positiveRate).value site.amplitude site.δ _ i.val) :=
      mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (Real.rpow_nonneg site.positive.le _)
        (ForcingSeedRate.value_nonneg _ site.positive.le hδpos.le _ i.val))
    push_cast
    calc
      (S₁.d : ℝ) * (_ / (S₁.u : ℝ) ^ 3) ≤ (2 * (S₁.u : ℝ)) * (_ / (S₁.u : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hd_le_2u (div_nonneg hnn (pow_nonneg S₁.u.property.le 3))
      _ = _ := by field_simp [S₁.u.property.ne']; ring
  exact ⟨{
    owner := S₁.owner, key := S₁.key, k := S₁.k, hk_pos := S₁.hk_pos, hk_le := S₁.hk_le,
    orient := S₁.orient, d := S₁.d, u := S₁.u, hd1 := S₁.hd1, hu1 := S₁.hu1,
    hwave := S₁.hwave, hdelta := S₁.hdelta, hpulse := S₁.hpulse, hclock := S₁.hclock,
    center := S₁.center, ξ := S₁.ξ, hfreq := S₁.hfreq, domain := S₁.domain, sample := S₁.sample,
    room := S₁.room, openDomain := S₁.openDomain, sampleSub := S₁.sampleSub,
    targetSub := S₁.targetSub, compactRoom := S₁.compactRoom, partInRoom := S₁.partInRoom,
    roomInSample := S₁.roomInSample, domainInWindow := S₁.domainInWindow,
    roomInBall := S₁.roomInBall, affinePhase := S₁.affinePhase, posMode := S₁.posMode,
    imagSmooth := S₁.imagSmooth, modeSupp := S₁.modeSupp, slowEnvelope := hslow,
    ownerStrainError := S₁.ownerStrainError
  }⟩

/-! ### 4.5 End-to-End Downstream Consumers (`history_complete_split` at `i : Fin 3` & `HistoryHarmonicReceipts` at `t : Fin 2`) -/

omit [BoundarylessManifold IM M] in
/-- **REGIME C END-TO-END CONSUMER 1: Complete Single-Letter Package for `history_complete_split` (`i : Fin 3`)**.
Consumes `RawDrivenOwnerSolve` (true zero-`u` raw folded sources!) and discharges ALL 5 single-letter
obligations of `history_complete_split` at stages `i = 0, 1, 2` via `raw_movement_bill_of_margin`
(`u^(-3) ≤ 3 * δ^(-3/2)`). -/
theorem raw_driven_harmonic_complete_split_package
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave G cover)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (uniqueCell : Injective (fun c ↦ (G.origin c, cellIdx c)))
    (sourceBody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
    (charged : cover.countRate ≤
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.coefficient)
    (lossBound :
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      (cover.loss : ℝ) ≤
        ((cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.loss : ℝ) *
          (par.β + par.η))
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmovGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let rates := fun t : Fin 3 ↦ (rawRates t).buffered
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
        j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
      let src := (book.1 i).positiveRate
      let cntRate := historyFineCellRate idx n prices.primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      (3 * (cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herrGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      let cntRate := historyFineCellRate idx n prices.primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (par.β + par.η)) ≤ 1)
    (solves : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx freq K_slow C_err γ_err a) :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depth i
    let single := fun a : Fin G.count ↦ (mixedGridLabel G.labels a).support.card ≤ 1
    ∃ (harm : QuarticComponentData n idx G.count) (p : Fin G.count → QuarticModeField n M),
      (∀ a (ha : single a), p a = (solves a ha).orientedMode) ∧
      (∀ a, single a →
        G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a)) ∧
      quarticModeBill live i.succ grade₀ harm single ∧
      (∃ W : Cut → Set M, (∀ c, IsClosed (W c)) ∧ (∀ c, tsupport (G.partition c) ⊆ W c) ∧
        ∀ a, single a → tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W (mixedGridCell G.labels a)) ∧
      (∀ a, single a → ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a)) ∧
      ((∀ a (ha : single a), (solves a ha).room ⊆ closure (localSourceSet site phase wave G a)) →
        ∀ a, single a →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
            closure (localSourceSet site phase wave G a)) := by
  intro live depth grade₀ single
  let rates := fun t : Fin 3 ↦ (rawRates t).buffered
  let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
  let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
  let tau := par.β + par.η
  let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
    j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
  let src := (book.1 i).positiveRate
  let cntRate := historyFineCellRate idx n prices.primaryCount
  let speedRaw : ℝ := (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
    src.value site.amplitude site.δ tau i.val)
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  let u_eff : ℝ := Real.sqrt (site.δ / 2)
  have hu_eff_pos : 0 < u_eff := Real.sqrt_pos.mpr (by positivity)
  have hu_eff_sq : u_eff ^ 2 = site.δ / 2 := Real.sq_sqrt (by positivity)
  -- Uniform slot-independent upper bound `speedRaw / u_eff ^ 3` (since `u_eff ≤ S₁.u` for every slot!)
  let priceMov : ℝ := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq *
    (speedRaw / u_eff ^ 3)
  let priceErr : ℝ := forcingTransitionPrice (site.transition grade₀) grade₀ *
    ((C_err : ℝ) * site.amplitude ^ γ_err)
  have hT_ge : 1 ≤ site.transition grade₀ :=
    (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside grade₀).1
  have hT0 : 0 ≤ site.transition grade₀ := zero_le_one.trans hT_ge
  have hCmov0 : 0 ≤ harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ) :=
    mul_nonneg (harmonicObservedMovementFactor_nonneg grade₀ hT0 freq) (NNReal.coe_nonneg K_slow)
  have hCtr0 : 0 ≤ forcingTransitionPrice (site.transition grade₀) grade₀ :=
    transport_price_nn site grade₀
  have hτ0 : 0 ≤ tau := add_nonneg par.beta_pos.le par.eta_pos.le
  have hspeedRaw0 : 0 ≤ speedRaw :=
    mul_nonneg (NNReal.coe_nonneg K_slow) (mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (src.value_nonneg site.positive.le hδpos.le tau i.val))
  have hpm0 : 0 ≤ priceMov :=
    mul_nonneg (harmonicObservedMovementFactor_nonneg grade₀ hT0 freq)
      (div_nonneg hspeedRaw0 (pow_nonneg hu_eff_pos.le 3))
  have hpe0 : 0 ≤ priceErr :=
    mul_nonneg hCtr0 (mul_nonneg (NNReal.coe_nonneg C_err) (Real.rpow_nonneg site.positive.le _))
  let p : Fin G.count → QuarticModeField n M := fun a ↦
    if ha : single a then (solves a ha).orientedMode else ⟨0, 0, contMDiff_const⟩
  let carrierFn : idx → Fin G.count → X → ℂ := fun b a ↦
    if ha : single a then
      materialIntegerPhase (Finsupp.single (solves a ha).key (solves a ha).k)
        (live.phase b) (live.wavelength b)
    else fun _ ↦ 1
  let principalFn : idx → Fin G.count → X → X → X → ℂ := fun b a v₁ v₂ z ↦
    if ha : single a then
      let S₁ := solves a ha
      let row := Finsupp.single S₁.key S₁.k
      let e := live.chart S₁.owner
      let ob := live.chart b
      let c := mixedGridCell G.labels a
      let mask := fun y : X ↦ G.partition c (e.symm y)
      let car := fun W : MixedPhysicalWeight Key n M ↦
        W.carriers (live.phase S₁.owner) (live.wavelength S₁.owner)
      let rows := quarticFoldedSourceRows j (car U) (car V) (car Z) e e row i mask
      let ownCarrier := materialIntegerPhase row (live.phase S₁.owner) (live.wavelength S₁.owner)
      (carrierFn b a z)⁻¹ *
        (observedIntegerCarrier e ob e.target ownCarrier z *
          observedIntegerPrincipal e ob e.target (integerReturnPrincipal j rows) v₁ v₂ z)
    else 0
  let harm : QuarticComponentData n idx G.count :=
    { wavelength := fun a ↦ if ha : single a then ((solves a ha).u : ℝ) ^ 2 else 1
      carrier := carrierFn
      principal := principalFn
      meanValue := fun _ _ ↦ 0
      packetValue := fun b z a ↦
        if ha : single a then if (site.chart b).symm z ∈ (solves a ha).room then priceMov else 0
        else 0
      meanError := fun _ _ _ ↦ 0
      packetError := fun b z _ a ↦
        if ha : single a then if (site.chart b).symm z ∈ (solves a ha).room then priceErr else 0
        else 0 }
  have hroom_geo : ∀ (a : Fin G.count) (ha : single a),
      let S₁ := solves a ha
      S₁.room ⊆ site.window S₁.owner ∧
      S₁.room ⊆ (site.chart S₁.owner).source ∧
      (site.chart S₁.owner) '' S₁.room ⊆ S₁.domain := by
    intro a ha S₁
    have hwin : S₁.room ⊆ site.window S₁.owner :=
      S₁.roomInSample.trans ((Set.image_mono S₁.sampleSub).trans S₁.domainInWindow)
    have hsrc : S₁.room ⊆ (site.chart S₁.owner).source := hwin.trans (site.inside S₁.owner)
    have hdom : (site.chart S₁.owner) '' S₁.room ⊆ S₁.domain := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := S₁.roomInSample hy
      have hxDom : x ∈ S₁.domain := S₁.sampleSub hx
      rwa [(site.chart S₁.owner).right_inv (S₁.targetSub hxDom)]
    exact ⟨hwin, hsrc, hdom⟩
  have hsingle_and_imag : ∀ (a : Fin G.count) (ha : single a),
      G.reads harm a ∧
      harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a) ∧
      ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a) := by
    intro a ha
    let S₁ := solves a ha
    let row := Finsupp.single S₁.key S₁.k
    obtain ⟨hwin, hsrc, hdom⟩ := hroom_geo a ha
    obtain ⟨hre_eq, him_eq, _, _⟩ := S₁.orientedMode_fields
    have hp_eq : p a = S₁.orientedMode := dite_eq_left ha
    have hc_nz : ∀ b z, harm.carrier b a z ≠ 0 := by
      intro b z
      simp only [harm, carrierFn, dite_eq_left ha]
      exact norm_ne_zero_iff.mp
        ((materialIntegerPhase_unit row (live.phase b) (live.wavelength b) z).trans_ne one_ne_zero)
    have hread : G.reads harm a := by
      intro b z hz v₁ v₂
      have hsr := (signed_receiver_principal j site phase wave G a S₁.owner row S₁.orient S₁.room
        S₁.partInRoom hsrc).2 b z hz v₁ v₂
      have hmul : harm.carrier b a z * harm.principal b a v₁ v₂ z =
          observedIntegerCarrier (live.chart S₁.owner) (live.chart b) (live.chart S₁.owner).target
            (materialIntegerPhase row (live.phase S₁.owner) (live.wavelength S₁.owner)) z *
          observedIntegerPrincipal (live.chart S₁.owner) (live.chart b) (live.chart S₁.owner).target
            (integerReturnPrincipal j
              (quarticFoldedSourceRows j
                (U.carriers (live.phase S₁.owner) (live.wavelength S₁.owner))
                (V.carriers (live.phase S₁.owner) (live.wavelength S₁.owner))
                (Z.carriers (live.phase S₁.owner) (live.wavelength S₁.owner))
                (live.chart S₁.owner) (live.chart S₁.owner) row i
                (fun y ↦ G.partition (mixedGridCell G.labels a) ((live.chart S₁.owner).symm y))))
            v₁ v₂ z := by
        simp only [harm, principalFn, dite_eq_left ha]
        rw [← mul_assoc, mul_inv_cancel₀ (hc_nz b z), one_mul]
      rw [hmul]; exact hsr
    have hu_eff_le : u_eff ≤ (S₁.u : ℝ) := by
      have hsq : u_eff ^ 2 ≤ (S₁.u : ℝ) ^ 2 := by rw [hu_eff_sq]; linarith [S₁.hclock]
      exact (sq_le_sq₀ hu_eff_pos.le S₁.u.property.le).mp hsq
    have hspeed_le : speedRaw / (S₁.u : ℝ) ^ 3 ≤ speedRaw / u_eff ^ 3 :=
      div_le_div_of_nonneg_left hspeedRaw0 (pow_pos hu_eff_pos 3)
        (pow_le_pow_left₀ hu_eff_pos.le hu_eff_le 3)
    have hslow_up := S₁.slowEnvelope.increase hspeed_le
    have hnat_pos := slowPair_to_observed_native site S₁.owner S₁.posMode S₁.imagSmooth
      S₁.hu1 S₁.hclock S₁.hfreq S₁.openDomain S₁.modeSupp hwin hdom
      (div_nonneg hspeedRaw0 (pow_nonneg hu_eff_pos.le 3)) hslow_up
    have hnat : ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).realField (harm.packetValue b z a) ∧
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a) := by
      intro b z hz
      obtain ⟨hR, hI⟩ := hnat_pos b z hz
      have hpv : harm.packetValue b z a =
          if (site.chart b).symm z ∈ S₁.room then priceMov else 0 := by
        dsimp only [harm, S₁]; rw [dite_eq_left ha]
      rw [hpv, hp_eq, hre_eq]
      refine ⟨hR, ?_⟩
      rw [him_eq]
      by_cases hpos : mixedGridLabel G.labels a = Finsupp.single S₁.key S₁.k
      · rw [ite_eq_left hpos]; exact hI
      · rw [ite_eq_right hpos]
        exact hI.registered_neg (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz)
    obtain ⟨err, hdef, herrJet⟩ := S₁.ownerStrainError
    have hready : harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a) := by
      intro b z hz
      refine ⟨(hnat b z hz).1, ?_⟩
      intro deg hdeg v₁ v₂
      have hw_ne : harm.wavelength a ≠ 0 := by
        simp only [harm, dite_eq_left ha]; exact pow_ne_zero 2 S₁.u.property.ne'
      by_cases hmem : (site.chart b).symm z ∈ S₁.room
      · have hpe : harm.packetError b z deg a = priceErr := by
          dsimp only [harm, S₁]; rw [dite_eq_left ha, ite_eq_left hmem]
        have hgerm_pos := owner_strain_pullback_to_modeGerm j site phase wave (i := i)
          S₁.owner row (fun y ↦ G.partition (mixedGridCell G.labels a) ((site.chart S₁.owner).symm y))
          S₁.posMode S₁.hd1 S₁.hdelta hw_ne S₁.openDomain S₁.targetSub hwin hdom
          err hdef herrJet b z hz hmem deg hdeg v₁ v₂
        rw [hpe]
        have hc_eq : harm.carrier b a = materialIntegerPhase row (live.phase b) (live.wavelength b) := by
          funext y; dsimp only [harm, carrierFn, row, S₁]; rw [dite_eq_left ha]
        have hpr_eq : harm.principal b a v₁ v₂ = fun y ↦
            (materialIntegerPhase row (live.phase b) (live.wavelength b) y)⁻¹ *
              (observedIntegerCarrier (live.chart S₁.owner) (live.chart b) (live.chart S₁.owner).target
                (materialIntegerPhase row (live.phase S₁.owner) (live.wavelength S₁.owner)) y *
              observedIntegerPrincipal (live.chart S₁.owner) (live.chart b) (live.chart S₁.owner).target
                (integerReturnPrincipal j
                  (quarticFoldedSourceRows j
                    (U.carriers (live.phase S₁.owner) (live.wavelength S₁.owner))
                    (V.carriers (live.phase S₁.owner) (live.wavelength S₁.owner))
                    (Z.carriers (live.phase S₁.owner) (live.wavelength S₁.owner))
                    (live.chart S₁.owner) (live.chart S₁.owner) row i
                    (fun t ↦ G.partition (mixedGridCell G.labels a) ((live.chart S₁.owner).symm t))))
                v₁ v₂ y) := by
          funext y; dsimp only [harm, principalFn, carrierFn, row, S₁]; rw [dite_eq_left ha, dite_eq_left ha]
        rw [hc_eq, hpr_eq]
        obtain ⟨g⟩ := hgerm_pos
        exact g.registered_change_imag (W := p a) (by rw [hp_eq, hre_eq])
          (mul_ne_zero site.scale.property.ne' site.slope_ne) hw_ne
      · have hpe : harm.packetError b z deg a = 0 := by
          dsimp only [harm, S₁]; rw [dite_eq_left ha, ite_eq_right hmem]
        rw [hpe, zero_mul]
        let ob := site.chart b
        have hz_tgt : z ∈ ob.target :=
          nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
        refine QuarticModeGerm.of_registered_real_error (p a) site.reference ob v₁ v₂ z deg
          site.σ site.δ (harm.wavelength a) 0 (harm.carrier b a) (harm.principal b a v₁ v₂)
          (mul_ne_zero site.scale.property.ne' site.slope_ne) hw_ne hz_tgt (fun y _ ↦ hc_nz b y) ?_
        let O := ob.target ∩ (ob.symm : X → M) ⁻¹' S₁.roomᶜ
        have opO : IsOpen O := ob.isOpen_inter_preimage_symm S₁.compactRoom.isClosed.isOpen_compl
        have hzO : z ∈ O := ⟨hz_tgt, hmem⟩
        have hzero : EqOn (fun y ↦
            deriv (fun t : ℝ ↦ quarticPacketComponent ob v₁ v₂
              (inducedMetric (I := IM) (fun x ↦ site.reference x + t • (p a).realField x)) y) 0 / site.σ -
            (harm.carrier b a y * harm.principal b a v₁ v₂ y).re) 0 O := by
          intro y hy
          have hout : ob.symm y ∉ tsupport (p a).realField := by
            rw [hp_eq, hre_eq]; exact fun h ↦ hy.2 (S₁.modeSupp (Or.inl h))
          have hpart : G.partition (mixedGridCell G.labels a) (ob.symm y) = 0 := by
            by_contra hne
            exact hy.2 (S₁.partInRoom (subset_tsupport (G.partition (mixedGridCell G.labels a) : M → ℝ) hne))
          have hvan : deriv (fun t : ℝ ↦ quarticPacketComponent ob v₁ v₂
              (inducedMetric (I := IM) (fun x ↦ site.reference x + t • (p a).realField x)) y) 0 = 0 :=
            quarticMetricPath_off_support site.reference (p a).realField (ob.symm y) hout
              (inverseChartTangent ob y v₁) (inverseChartTangent ob y v₂)
          have hent : ∀ s t : X, G.entry a b y s t = 0 := fun s t ↦ by
            dsimp only [RegisteredGridSpectrum.entry, MixedPhysicalSite.withMaterialPhases]
            change G.partition (mixedGridCell G.labels a) (ob.symm y) * _ = 0
            rw [hpart, zero_mul]
          change deriv _ 0 / site.σ - (harm.carrier b a y * harm.principal b a v₁ v₂ y).re = 0
          rw [hvan, hread b y hy.1 v₁ v₂, hent v₁ v₂, hent v₂ v₁]; simp
        have hreg0 : ContDiffWithinAt ℝ deg (0 : X → ℝ) O z := contDiffWithinAt_const
        refine ⟨⟨O, opO, hzO, hreg0.congr_of_mem (fun _ hy ↦ hzero hy) hzO, ?_⟩⟩
        rw [hzero.iteratedFDerivWithin (𝕜 := ℝ) deg hzO, iteratedFDerivWithin_zero]; simp
    exact ⟨hread, hready, fun b z hz ↦ (hnat b z hz).2⟩
  have hbill : quarticModeBill live i.succ grade₀ harm single := by
    intro b z hz
    let x := (site.chart b).symm z
    let cells := Finset.univ.filter (fun c : Cut ↦
      (tsupport (G.partition c)).Nonempty ∧
      site.chart (G.origin c) x ∈ closedBall
        (nativeGridCenter (origin (G.origin c)) mesh (cellIdx c)) (materialGridRadius n mesh))
    let active := Finset.univ.filter (fun a : Fin G.count ↦
      ∃ ha : single a, x ∈ (solves a ha).room)
    have hcard : (active.card : ℝ) ≤ cntRate.value site.amplitude site.δ tau 0 := by
      have hsub : active.card ≤ ∑ c ∈ cells, 8 * (G.palette c).card := by
        refine G.harmonic_count active cells ?_ ?_
        · intro a ha; exact (Finset.mem_filter.mp ha).2.choose
        · intro a ha
          obtain ⟨hsing, hmem⟩ := (Finset.mem_filter.mp ha).2
          have hnonempty : (tsupport (G.partition (mixedGridCell G.labels a))).Nonempty := by
            have hsel : mixedGridLabel G.labels a ∈ G.labels (mixedGridCell G.labels a) :=
              (mixedGridIndex G.labels a).2.property
            unfold RegisteredGridSpectrum.labels at hsel
            obtain ⟨_, _, _, w, hw, _⟩ := selectedReturnWordSet_spec hsel
            rw [sourceBody] at hw
            obtain ⟨pt, hpt, _⟩ := hw
            exact ⟨pt, hpt⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonempty, (solves a hsing).roomInBall x hmem⟩
      have hcells := history_fine_return_cells site phase wave G cover rooms tau
        prices.primaryCount charged lossBound origin mesh cellIdx uniqueCell x
      exact (Nat.cast_le.mpr hsub).trans hcells.bound
    have hcnt_val : cntRate.value site.amplitude site.δ tau 0 =
        (cntRate.coefficient : ℝ) * site.amplitude ^ (-(cntRate.loss : ℝ) * tau) := by
      unfold ForcingSeedRate.value
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one]
    rw [hcnt_val] at hcard
    have hact_sub : active ⊆ Finset.univ.filter single := fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.choose⟩
    have hsum_mov : (∑ a ∈ Finset.univ.filter single, harm.packetValue b z a) =
        (active.card : ℝ) * priceMov := by
      have heq : (∑ a ∈ Finset.univ.filter single, harm.packetValue b z a) = ∑ a ∈ active, priceMov := by
        symm
        calc
          ∑ a ∈ active, priceMov = ∑ a ∈ active, harm.packetValue b z a := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            obtain ⟨hsing, hmem⟩ := (Finset.mem_filter.mp ha).2
            dsimp only [harm]; rw [dite_eq_left hsing, ite_eq_left hmem]
          _ = ∑ a ∈ Finset.univ.filter single, harm.packetValue b z a := by
            refine Finset.sum_subset hact_sub fun a ha hnot ↦ ?_
            have hsing : single a := (Finset.mem_filter.mp ha).2
            have hmem : x ∉ (solves a hsing).room := fun h ↦
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsing, h⟩)
            dsimp only [harm]; rw [dite_eq_left hsing, ite_eq_right hmem]
      rw [heq, Finset.sum_const, nsmul_eq_mul]
    have hsum_err : ∀ deg, (∑ a ∈ Finset.univ.filter single, harm.packetError b z deg a) =
        (active.card : ℝ) * priceErr := by
      intro deg
      have heq : (∑ a ∈ Finset.univ.filter single, harm.packetError b z deg a) = ∑ a ∈ active, priceErr := by
        symm
        calc
          ∑ a ∈ active, priceErr = ∑ a ∈ active, harm.packetError b z deg a := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            obtain ⟨hsing, hmem⟩ := (Finset.mem_filter.mp ha).2
            dsimp only [harm]; rw [dite_eq_left hsing, ite_eq_left hmem]
          _ = ∑ a ∈ Finset.univ.filter single, harm.packetError b z deg a := by
            refine Finset.sum_subset hact_sub fun a ha hnot ↦ ?_
            have hsing : single a := (Finset.mem_filter.mp ha).2
            have hmem : x ∉ (solves a hsing).room := fun h ↦
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsing, h⟩)
            dsimp only [harm]; rw [dite_eq_left hsing, ite_eq_right hmem]
      rw [heq, Finset.sum_const, nsmul_eq_mul]
    let inv := nativeGridParameterLoss (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis r m₀ rates prices (nativeGridCountRate idx n)
    let Ktot := feedbackLossTotal Finset.univ inv
    have hK0 : 0 ≤ Ktot := feedbackLossTotal_nonneg _ _
    have hLsum_le : ((cntRate.loss : ℝ) + (src.loss : ℝ)) ≤ Ktot := by
      apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ i))
      dsimp only [inv, nativeGridParameterLoss]
      have hcl : (cntRate.loss : ℝ) = (prices.primaryCount.loss : ℝ) := by
        change ((0 + prices.primaryCount.loss : ℝ≥0) : ℝ) = _; rw [zero_add]
      have hsl : (src.loss : ℝ) = ((book.1 i).loss : ℝ) := rfl
      have h1le : (1 : ℝ) ≤ ((i.val + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.val + 2 by omega)
      rw [hcl, hsl]; nlinarith only [h1le, prices.primaryCount.loss.property]
    have hLfee : ((cntRate.loss : ℝ) + (src.loss : ℝ)) * tau ≤ blockExponent r / 160 :=
      (mul_le_mul_of_nonneg_right hLsum_le hτ0).trans
        (physicalSamplingParameters_stage_total_fee n r Ktot hK0)
    have hmargin := harmonic_movement_exponent_margin par hLfee (le_rfl : (3 : ℝ) ≤ 3)
    have hmovGate' : (3 * (cntRate.coefficient : ℝ) *
        (harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)) *
        (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1 := hmovGate
    have herrGate' : ((cntRate.coefficient : ℝ) *
        forcingTransitionPrice (site.transition grade₀) grade₀ * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * tau) ≤ 1 := herrGate
    constructor
    · rw [hsum_mov]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hpm0)
        (pow_nonneg (Real.sqrt_nonneg _) _)).trans ?_
      have hclock_eff : site.δ ≤ 2 * u_eff ^ 2 := by rw [hu_eff_sq]; linarith
      have hstep := raw_movement_bill_of_margin (i := i)
        site.positive site.small hδpos hu_eff_pos hclock_eff
        (NNReal.coe_nonneg cntRate.coefficient) hCmov0
        (NNReal.coe_nonneg src.coefficient) hmargin hmovGate'
      refine le_trans (le_of_eq ?_) hstep
      dsimp only [live, MixedPhysicalSite.withMaterialPhases, priceMov, speedRaw, ForcingSeedRate.value, tau]
      ring
    · intro deg _
      rw [hsum_err deg]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hpe0)
        (pow_nonneg (Real.sqrt_nonneg _) _)).trans ?_
      exact single_letter_error_bill_of_margin (i := i) site.positive site.small
        (NNReal.coe_nonneg cntRate.coefficient) hCtr0 (NNReal.coe_nonneg C_err) herrGate'
  have hrooms : ∃ W : Cut → Set M, (∀ c, IsClosed (W c)) ∧
      (∀ c, tsupport (G.partition c) ⊆ W c) ∧
      ∀ a, single a → tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W (mixedGridCell G.labels a) := by
    obtain ⟨W, hWcl, hWpart, _, hWmodes, _⟩ :=
      G.exists_harmonic_rooms (fun a ha ↦ (solves a ha).room) (fun a ha ↦ (solves a ha).compactRoom)
    refine ⟨W, hWcl, hWpart, hWmodes p ?_⟩
    intro a ha
    rw [show p a = (solves a ha).orientedMode from dite_eq_left ha]
    exact (solves a ha).orientedMode_fields.2.2.2
  have hloc : (∀ a (ha : single a), (solves a ha).room ⊆ closure (localSourceSet site phase wave G a)) →
      ∀ a, single a →
        tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
          closure (localSourceSet site phase wave G a) := by
    intro hsub a ha
    rw [show p a = (solves a ha).orientedMode from dite_eq_left ha]
    exact (solves a ha).orientedMode_fields.2.2.2.trans (hsub a ha)
  exact ⟨harm, p, fun a ha ↦ dite_eq_left ha,
    fun a ha ↦ ⟨(hsingle_and_imag a ha).1, (hsingle_and_imag a ha).2.1⟩,
    hbill, hrooms, fun a ha ↦ (hsingle_and_imag a ha).2.2, hloc⟩

omit [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq Cut] in
/-- **REGIME C END-TO-END CONSUMER 2: `HistoryHarmonicReceipts` Producer (`t : Fin 2`)**.
Uses the EXACT identity `(u : ℝ)^3 * (fee / (u : ℝ)^3) = fee`! Produces
`HistoryHarmonicReceipts ... (prestateHarmonicFixed n r m₀ t freq K_slow) prestateDrivenGrowth`
with `growth = 3`, plugging DIRECTLY into `history_fine_return_read`,
`Neon2UnifiedBudgetBridge.exists_unified_fourth_budget_cap`, and `Neon2TwoTierUnifiedBudget`! -/
theorem raw_driven_harmonic_receipts
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {t : Fin 2}
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j dual basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (harm : QuarticComponentData n idx G.count) (p : Fin G.count → QuarticModeField n M)
    (same : A.spectrum = G)
    (retained : ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      ∃ b : Fin G.count, mixedGridCell A.spectrum.labels a = mixedGridCell G.labels b ∧
        mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels b ∧
        A.modes a = p b ∧ A.data.wavelength a = harm.wavelength b)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (solves : ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
      RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx freq K_slow C_err γ_err b)
    (hp : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1), p b = (solves b hb).orientedMode) :
    HistoryHarmonicReceipts j dual basis site phase wave r m₀ rawRates cost A
      origin mesh cellIdx (prestateHarmonicFixed n r m₀ t freq K_slow) prestateDrivenGrowth := by
  intro a ha
  dsimp only
  obtain ⟨b, hcell, hlab, hmode, _⟩ := retained a ha
  have hb : (mixedGridLabel G.labels b).support.card ≤ 1 := hlab ▸ ha
  let S₁ := solves b hb
  have horig : A.spectrum.origin (mixedGridCell A.spectrum.labels a) = G.origin (mixedGridCell G.labels b) := by
    have hO := congrArg (fun H : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut ↦ H.origin) same
    exact (congrFun hO (mixedGridCell A.spectrum.labels a)).trans (congrArg G.origin hcell)
  let depth := nativeGridFeedbackDepth n r
  let grade₀ := quarticFeedbackBase m₀ depth t.castSucc
  let rates := fun l : Fin 3 ↦ (rawRates l).buffered
  let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
  let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
  let tau := par.β + par.η
  let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
    j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
  let src := (book.1 t.castSucc).positiveRate
  let speedRaw : ℝ := (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
    src.value site.amplitude site.δ tau t.val)
  let speed : ℝ := speedRaw / (S₁.u : ℝ) ^ 3
  let fee : ℝ := (harmonicVelocityFactor grade₀ freq : ℝ) * speed
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hspeedRaw0 : 0 ≤ speedRaw :=
    mul_nonneg (NNReal.coe_nonneg K_slow) (mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (src.value_nonneg site.positive.le hδpos.le tau t.val))
  have hspeed0 : 0 ≤ speed := div_nonneg hspeedRaw0 (pow_nonneg S₁.u.property.le 3)
  have hre_eq : A.output.weight.realField a = S₁.posMode.realField := by
    change (A.modes a).realField = _; rw [hmode, hp b hb]; exact S₁.orientedMode_fields.1
  have him_eq : A.output.weight.imagField a =
      if mixedGridLabel G.labels b = Finsupp.single S₁.key S₁.k
        then S₁.posMode.imagField else -S₁.posMode.imagField := by
    change (A.modes a).imagField = _; rw [hmode, hp b hb]; exact S₁.orientedMode_fields.2.1
  have hvel := slowPair_to_historyModeVelocity_jets site phase wave S₁.owner (grade := grade₀)
    S₁.key S₁.k S₁.hk_pos (mixedGridLabel G.labels b) S₁.orient S₁.u S₁.hu1 S₁.center S₁.ξ S₁.hfreq
    S₁.openDomain S₁.targetSub (by rw [S₁.hwave]; exact S₁.hpulse) S₁.affinePhase S₁.posMode
    hspeed0 S₁.slowEnvelope A.output.weight A.output.label a hlab hre_eq him_eq
  have hre_sub : ForcingJet (grade₀ + 2) S₁.u S₁.domain S₁.sample
      (fun x ↦ (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label
          ((site.withMaterialPhases phase wave).phase S₁.owner)
          ((site.withMaterialPhases phase wave).wavelength S₁.owner))
        (site.chart S₁.owner) x (some a)).1) fee := by
    simpa only [div_self S₁.u.property.ne', max_self, one_pow, one_mul] using
      hvel.1.change_width (v := S₁.u) le_rfl Subset.rfl S₁.sampleSub
  have him_sub : ForcingJet (grade₀ + 2) S₁.u S₁.domain S₁.sample
      (fun x ↦ (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label
          ((site.withMaterialPhases phase wave).phase S₁.owner)
          ((site.withMaterialPhases phase wave).wavelength S₁.owner))
        (site.chart S₁.owner) x (some a)).2) fee := by
    simpa only [div_self S₁.u.property.ne', max_self, one_pow, one_mul] using
      hvel.2.change_width (v := S₁.u) le_rfl Subset.rfl S₁.sampleSub
  have hsuppA : tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ S₁.room := by
    rw [hmode, hp b hb]; exact S₁.orientedMode_fields.2.2.2
  -- EXACT `(u : ℝ)^3 / (u : ℝ)^3 = 1` cancellation!
  have hcube : (S₁.u : ℝ) ^ 3 * fee ≤
      src.value site.amplitude site.δ tau t.val *
        site.amplitude ^ (-(prestateDrivenGrowth : ℝ) * tau) *
        (prestateHarmonicFixed n r m₀ t freq K_slow : ℝ) := by
    refine le_of_eq ?_
    have hu0 : (S₁.u : ℝ) ≠ 0 := S₁.u.property.ne'
    have h3 : (prestateDrivenGrowth : ℝ) = 3 := rfl
    rw [h3]
    dsimp only [fee, speed, speedRaw, prestateHarmonicFixed, grade₀, depth]
    push_cast
    field_simp [hu0]
    ring
  refine ⟨S₁.owner, S₁.domain, S₁.sample, S₁.u, fee,
    S₁.openDomain, S₁.sampleSub, S₁.targetSub,
    (Set.image_mono S₁.sampleSub).trans S₁.domainInWindow, ?_, hsuppA.trans S₁.roomInSample,
    S₁.hclock, hre_sub, him_sub, hcube⟩
  intro y hy
  rw [horig, hcell]
  exact S₁.roomInBall y (hsuppA hy)

/-- **ONE-CAP PRE-STATE MASTER CLOSURE (`exists_prestate_raw_harmonic_cap`)**:
Given pre-state `(K_slow, C_err, entryCap)` from `raw_driven_ownerSolve_of_room_and_folded_source`,
constructs ONE SINGLE strictly pre-state `masterCap : Pos` such that for ANY `site` with
`site.amplitude ≤ masterCap`, ALL THREE gates (`entryCap`, `hmovGate`, `herrGate`) hold
simultaneously across stages `i : Fin 3`! -/
theorem exists_prestate_raw_harmonic_cap
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (i : Fin 3)
    (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (freq K_slow C_err : ℝ≥0) (entryCap : Pos) :
    let depthG := nativeGridFeedbackDepth n r
    let depth := 2 * depthG + 1
    let grade₀ := quarticFeedbackBase m₀ depthG i
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let prices := costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis atlas win r m₀ rawRates costBook
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depthG rates prices (nativeGridCountRate idx n)
    let src := (book.1 i).positiveRate
    let cntRate := historyFineCellRate idx n prices.primaryCount
    let γ_err := registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
      (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ)
    ∃ masterCap : Pos,
      (masterCap : ℝ) ≤ (entryCap : ℝ) ∧
      ∀ (site : MixedPhysicalSite Key idx n M),
        site.atlas = atlas → site.window = win.window →
        site.amplitude ≤ (masterCap : ℝ) →
        site.amplitude ≤ (entryCap : ℝ) ∧
        (3 * (cntRate.coefficient : ℝ) *
            (harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)) *
            (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1 ∧
        ((cntRate.coefficient : ℝ) * forcingTransitionPrice (site.transition grade₀) grade₀ * (C_err : ℝ)) *
            site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (par.β + par.η)) ≤ 1 := by
  intro depthG depth grade₀ rates prices par book src cntRate γ_err
  let T_tr : ℝ := atlas.integerPacketTransitionCost win.window win.closed win.inside grade₀
  have hT_ge1 : 1 ≤ T_tr :=
    (atlas.integerPacketTransitionCost_spec win.window win.closed win.inside grade₀).1
  have hT0 : 0 ≤ T_tr := zero_le_one.trans hT_ge1
  let C_mov : ℝ := harmonicObservedMovementFactor grade₀ T_tr freq * (K_slow : ℝ)
  have hCmov0 : 0 ≤ C_mov := mul_nonneg (harmonicObservedMovementFactor_nonneg grade₀ hT0 freq) (NNReal.coe_nonneg K_slow)
  let C_tr : ℝ := forcingTransitionPrice T_tr grade₀
  have hCtr0 : 0 ≤ C_tr := by
    unfold C_tr forcingTransitionPrice
    exact Finset.sum_nonneg fun k _ ↦ by unfold packetTransportPrice; positivity
  let K_mov : ℝ := 3 * (cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)
  let K_err : ℝ := (cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)
  have hKmov0 : 0 ≤ K_mov := by positivity
  have hKerr0 : 0 ≤ K_err := by positivity
  -- Strictly positive error exponent via `raw_late_exponent_beats_error_bill`!
  let inv := nativeGridParameterLoss (κ := Key) («ι» := idx) (q := q) (M := M)
    j dual basis r m₀ rates prices (nativeGridCountRate idx n)
  let Ktot := feedbackLossTotal Finset.univ inv
  have hK0 : 0 ≤ Ktot := feedbackLossTotal_nonneg _ _
  have hLsum_le : ((cntRate.loss : ℝ) + (src.loss : ℝ)) ≤ Ktot := by
    apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ i))
    dsimp only [inv, nativeGridParameterLoss]
    have hcl : (cntRate.loss : ℝ) = (prices.primaryCount.loss : ℝ) := by
      change ((0 + prices.primaryCount.loss : ℝ≥0) : ℝ) = _; rw [zero_add]
    have hsl : (src.loss : ℝ) = ((book.1 i).loss : ℝ) := rfl
    have h1le : (1 : ℝ) ≤ ((i.val + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.val + 2 by omega)
    rw [hcl, hsl]; nlinarith only [h1le, prices.primaryCount.loss.property]
  have hLfee : ((cntRate.loss : ℝ) + (src.loss : ℝ)) * (par.β + par.η) ≤ 1 / 160 :=
    (mul_le_mul_of_nonneg_right hLsum_le (add_nonneg par.beta_pos.le par.eta_pos.le)).trans
      (physicalSamplingParameters_total_fee n r Ktot hK0)
  have hgap := raw_late_exponent_beats_error_bill par i (NNReal.coe_nonneg cntRate.loss)
    (NNReal.coe_nonneg src.loss) hLfee (le_rfl : (1 / 16 : ℝ) ≤ 1 / 16)
  have hε_err : 0 < γ_err - 9 / 8 - (cntRate.loss : ℝ) * (par.β + par.η) := by
    dsimp only [γ_err, depth, depthG]; linarith
  let movCap : Pos := ⟨fixedSourceThreshold K_mov (1 / 80 : ℝ) 1,
    (fixedSourceThreshold_spec hKmov0 (by norm_num) zero_lt_one).1⟩
  let errCap : Pos := ⟨fixedSourceThreshold K_err (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (par.β + par.η)) 1,
    (fixedSourceThreshold_spec hKerr0 hε_err zero_lt_one).1⟩
  let masterCap : Pos := ⟨min (entryCap : ℝ) (min (movCap : ℝ) (errCap : ℝ)),
    lt_min entryCap.property (lt_min movCap.property errCap.property)⟩
  refine ⟨masterCap, min_le_left _ _, ?_⟩
  intro site hatlas hwin hamp
  have hT_eq : site.transition grade₀ = T_tr := by
    cases hatlas
    cases win with
    | mk ww wc wi =>
      dsimp only at hwin
      subst hwin
      rfl
  have hentry : site.amplitude ≤ (entryCap : ℝ) := hamp.trans (min_le_left _ _)
  have hmov_cap : site.amplitude ≤ (movCap : ℝ) := (hamp.trans (min_le_right _ _)).trans (min_le_left _ _)
  have herr_cap : site.amplitude ≤ (errCap : ℝ) := (hamp.trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨hentry, ?_, ?_⟩
  · rw [hT_eq]
    have hsp := (fixedSourceThreshold_spec hKmov0 (by norm_num : (0 : ℝ) < 1 / 80) zero_lt_one).2.2
      site.amplitude 1 site.positive hmov_cap zero_lt_one le_rfl 1 le_rfl K_mov hKmov0 le_rfl
    simpa only [one_mul, pow_one, mul_comm K_mov] using hsp
  · rw [hT_eq]
    have hsp := (fixedSourceThreshold_spec hKerr0 hε_err zero_lt_one).2.2
      site.amplitude 1 site.positive herr_cap zero_lt_one le_rfl 1 le_rfl K_err hKerr0 le_rfl
    simpa only [one_mul, pow_one, mul_comm K_err] using hsp

end Section4GateWiringAndEndToEndConsumers

#print axioms raw_movement_bill_of_margin
#print axioms late_exponent_unconditional_lower
#print axioms raw_late_exponent_beats_error_bill
#print axioms driven_terminal_sum_slowPair_raw
#print axioms single_harmonic_character_speed
#print axioms ordinary_double_kernel_strain_error_general
#print axioms local_material_divided_difference_prices
#print axioms local_ordinaryOffsetRemainder_cut_bound
#print axioms exists_purchased_projection_fderiv_jet_price
#print axioms exists_ordinary_offset_symbols_local_price
#print axioms exists_single_step_hermite_solver
#print axioms exists_seed_from_folded_rows
#print axioms exists_finite_delayed_hermite_iteration
#print axioms registeredTerminalDrive_mul_right
#print axioms nativeGridFeedbackDepth_ge_one
#print axioms pricedGridParameters_beta_eta_of_primaryCount_loss
#print axioms prestate_nested_gate_jet_price
#print axioms prestateSlotMomentFactor
#print axioms prestateBallRoomEntry
#print axioms slot_nested_gates_and_clock
#print axioms owner_retuned_strain_on_ball
#print axioms delayed_placement_to_ownerStrainError_on_ball
#print axioms raw_driven_ownerSolve_of_room_and_folded_source
#print axioms rawDrivenOwnerSolve_to_unscaled_of_d_factor
#print axioms raw_driven_harmonic_complete_split_package
#print axioms raw_driven_harmonic_receipts
#print axioms exists_prestate_raw_harmonic_cap

end CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
end
