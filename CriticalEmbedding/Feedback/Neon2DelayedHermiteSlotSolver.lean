import CriticalEmbedding.Feedback.Neon2HermiteStepSolver
import CriticalEmbedding.Feedback.HistoryVisitMasks
import CriticalEmbedding.Feedback.HistoryFineFlight
import CriticalEmbedding.Feedback.HistoryProfileOrders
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
open CriticalEmbedding.Feedback.PhysicalBand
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

universe uM uIdx uCut uHost

variable {n q : ℕ} {M : Type uM} {idx : Type uIdx} {Cut : Type uCut}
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

omit [T2Space M] [CompactSpace M] [ChartedSpace X M]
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
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) {N_ord depth G_ord : ℕ} (hdepth : 2 ≤ depth) :
    G_ord ≤ (registeredPrimaryRectangles grid N_ord G_ord (depth + 1) ⟨2, by omega⟩).sup Prod.snd := by
  let extra := registeredPrimarySectionSlots grid
  let J2 := registeredPrimaryOrder grid extra N_ord G_ord (depth + 1 - 2)
  have hmono : Monotone (registeredPrimaryOrder grid extra N_ord G_ord) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have hst := (registered_primary_orders grid extra N_ord G_ord (k + 1)).2.2 0 (Nat.succ_pos k)
    have h1 : registeredPrimaryOrder grid extra N_ord G_ord k + 1 ≤
        registeredPrimaryOrder grid extra N_ord G_ord (k + 1) := by simpa using hst.2.2.2
    omega
  have hGJ : G_ord ≤ J2 := by
    have h0 := hmono (Nat.zero_le (depth + 1 - 2))
    simpa [J2, registeredPrimaryOrder] using h0
  have hmem : (J2, J2 + 1) ∈ registeredPrimaryRectangles grid N_ord G_ord (depth + 1) ⟨2, by omega⟩ :=
    Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
  have hsup : J2 + 1 ≤ (registeredPrimaryRectangles grid N_ord G_ord (depth + 1) ⟨2, by omega⟩).sup Prod.snd :=
    Finset.le_sup (f := Prod.snd) hmem
  omega

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Shifting the anchor point `c₁ → c₂` of `doubleVisitPhase u · ξ` multiplies by a constant unit
complex number `ζ = exp(i * 2 * ξ (c₂ - c₁) / u^2)`. -/
private theorem doubleVisitPhase_shift_center
    (u : Pos) (c₁ c₂ : X) (ξ : StrongDual ℝ X) (x : X) :
    doubleVisitPhase u c₁ ξ x =
      Complex.exp (Complex.I * (((2 : ℝ) * (ξ (c₂ - c₁) / (u : ℝ) ^ 2) : ℝ) : ℂ)) *
        doubleVisitPhase u c₂ ξ x := by
  have h2 : (2 : ℤ) ≠ 0 := by norm_num
  simp only [doubleVisitPhase, materialIntegerPhase, Finsupp.prod,
    Finsupp.support_single () h2, Finset.prod_singleton, Finsupp.single_eq_same]
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  have hsub : ξ (x - c₁) = ξ (c₂ - c₁) + ξ (x - c₂) := by
    rw [← map_add]; congr 1; abel
  rw [hsub]
  push_cast
  ring

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Shifting the center of a `SlowPair` from `c₁` to `c₂` costs at most a factor of `2`. -/
private theorem slowPair_shift_center
    {J : ℕ} {d : Pos} {c₁ c₂ : X} {ξ : StrongDual ℝ X} {O : Set X} (opO : IsOpen O)
    {F H : X → Y} {K : ℝ} (hsp : SlowPair J d c₁ ξ O F H K) :
    SlowPair J d c₂ ξ O F H (2 * K) := by
  rcases hsp with ⟨A, B, hA, hB, heq⟩
  let θ : ℝ := (2 : ℝ) * (ξ (c₂ - c₁) / (d : ℝ) ^ 2)
  let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ1 : ‖ζ‖ = 1 := by
    dsimp only [ζ]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hre1 : |ζ.re| ≤ 1 := (Complex.abs_re_le_norm ζ).trans_eq hζ1
  have him1 : |ζ.im| ≤ 1 := (Complex.abs_im_le_norm ζ).trans_eq hζ1
  let A' : X → Y := fun x ↦ ζ.re • A x + (-ζ.im) • B x
  let B' : X → Y := fun x ↦ ζ.im • A x + ζ.re • B x
  have hscale (a : ℝ) (ha : |a| ≤ 1) {g : X → Y} (hg : ForcingJet (J + 1) d O O g ((d : ℝ) ^ 2 * K)) :
      ForcingJet (J + 1) d O O (fun x ↦ a • g x) ((d : ℝ) ^ 2 * K) := by
    have hL := ForcingJet.linear opO Subset.rfl (a • ContinuousLinearMap.id ℝ Y) hg
    have hn : ‖a • ContinuousLinearMap.id ℝ Y‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v; rw [one_mul]; change ‖a • v‖ ≤ ‖v‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg v) ha
    exact ForcingJet.congr opO Subset.rfl (hL.increase (mul_le_of_le_one_left hg.budget.2.1 hn))
      (fun _ _ ↦ rfl)
  have hA' : ForcingJet (J + 1) d O O A' ((d : ℝ) ^ 2 * (2 * K)) := by
    have h1 := ForcingJet.add opO Subset.rfl (hscale ζ.re hre1 hA) (hscale (-ζ.im) (by simpa using him1) hB)
    exact h1.increase (le_of_eq (by ring))
  have hB' : ForcingJet (J + 1) d O O B' ((d : ℝ) ^ 2 * (2 * K)) := by
    have h1 := ForcingJet.add opO Subset.rfl (hscale ζ.im him1 hA) (hscale ζ.re hre1 hB)
    exact h1.increase (le_of_eq (by ring))
  refine ⟨A', B', hA', hB', fun x hx ↦ ?_⟩
  obtain ⟨hF, hH⟩ := heq x hx
  have hp : doubleVisitPhase d c₁ ξ x = ζ * doubleVisitPhase d c₂ ξ x :=
    doubleVisitPhase_shift_center d c₁ c₂ ξ x
  rw [hF, hH, hp, Complex.mul_re, Complex.mul_im]
  dsimp only [A', B']
  constructor <;> module

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Rotating a pair of real linear-functional fields `(R, I)` by a unit complex number `ζ`
doubles their `ForcingJet` budget and multiplies `R + i * I` pointwise by `ζ`. -/
private theorem forcingJet_rotate_real_imag
    {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {L : ℕ} {d : Pos} {Ω Z : Set X} (opΩ : IsOpen Ω) (hZ : Z ⊆ Ω)
    {R I : X → StrongDual ℝ S} {C : ℝ}
    (hR : ForcingJet L d Ω Z R C) (hI : ForcingJet L d Ω Z I C)
    (ζ : ℂ) (hζ1 : ‖ζ‖ = 1) :
    let R_rot : X → StrongDual ℝ S := fun x ↦ ζ.re • R x + (-ζ.im) • I x
    let I_rot : X → StrongDual ℝ S := fun x ↦ ζ.im • R x + ζ.re • I x
    ForcingJet L d Ω Z R_rot (2 * C) ∧
    ForcingJet L d Ω Z I_rot (2 * C) ∧
    (∀ x, R x = 0 ∧ I x = 0 → R_rot x = 0 ∧ I_rot x = 0) ∧
    (∀ x v, (R_rot x v : ℂ) + Complex.I * (I_rot x v : ℂ) =
      ζ * ((R x v : ℂ) + Complex.I * (I x v : ℂ))) := by
  intro R_rot I_rot
  have hre1 : |ζ.re| ≤ 1 := (Complex.abs_re_le_norm ζ).trans_eq hζ1
  have him1 : |ζ.im| ≤ 1 := (Complex.abs_im_le_norm ζ).trans_eq hζ1
  have hsc (a : ℝ) (ha : |a| ≤ 1) {g : X → StrongDual ℝ S} (hg : ForcingJet L d Ω Z g C) :
      ForcingJet L d Ω Z (fun x ↦ a • g x) C := by
    have hL := ForcingJet.linear opΩ hZ (a • ContinuousLinearMap.id ℝ (StrongDual ℝ S)) hg
    have hn : ‖a • ContinuousLinearMap.id ℝ (StrongDual ℝ S)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v; rw [one_mul]; change ‖a • v‖ ≤ ‖v‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg v) ha
    exact ForcingJet.congr opΩ hZ (hL.increase (mul_le_of_le_one_left hg.budget.2.1 hn)) (fun _ _ ↦ rfl)
  refine ⟨(ForcingJet.add opΩ hZ (hsc ζ.re hre1 hR) (hsc (-ζ.im) (by simpa using him1) hI)).increase (le_of_eq (by ring)),
    (ForcingJet.add opΩ hZ (hsc ζ.im him1 hR) (hsc ζ.re hre1 hI)).increase (le_of_eq (by ring)),
    fun x ⟨hr, hi⟩ ↦ by simp [R_rot, I_rot, hr, hi],
    fun x v ↦ ?_⟩
  simp only [R_rot, I_rot, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
  conv_rhs => rw [← Complex.re_add_im ζ]
  ring_nf
  simp only [Complex.I_sq]
  ring

omit [T2Space M] [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq idx] [DecidableEq Cut] in
/-- Enlarged-ball cell count bound keeping the exact `h ^ (-n * par.β)` factor (rather than
coarsening to `h ^ (-n * τ)`), so the movement & error bills stay 100% unconditional with
ZERO extra lower bound on `primaryCount.loss`. -/
private theorem enlarged_history_fine_return_cells_beta
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave G cover)
    (β_val τ : ℝ) (hβ : 0 ≤ β_val) (R_harm : ℝ≥0)
    (primary : ForcingSeedRate)
    (charged : cover.countRate ≤ primary.coefficient)
    (loss : (cover.loss : ℝ) ≤ (primary.loss : ℝ) * τ)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (unique : Injective (fun c ↦ (G.origin c, cellIdx c)))
    (p : M) :
    let rad := (R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-β_val)
    let cells := Finset.univ.filter (fun c : Cut ↦
      (tsupport (G.partition c)).Nonempty ∧
      site.chart (G.origin c) p ∈ closedBall (nativeGridCenter (origin (G.origin c)) mesh (cellIdx c)) rad)
    let coeff := 8 * ((Fintype.card idx : ℝ) * (2 * (R_harm : ℝ) + 5) ^ n) * (primary.coefficient : ℝ)
    ((∑ c ∈ cells, 8 * (G.palette c).card : ℕ) : ℝ) ≤
      coeff * site.amplitude ^ (-(primary.loss : ℝ) * τ - (n : ℝ) * β_val) := by
  intro rad cells coeff
  have hβpowGe1 : 1 ≤ site.amplitude ^ (-β_val) := by
    rw [Real.rpow_neg site.positive.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos site.positive _)).mpr
      (Real.rpow_le_one site.positive.le site.small hβ)
  have hrad_nn : 0 ≤ (R_harm : ℝ) * site.amplitude ^ (-β_val) :=
    mul_nonneg R_harm.property (Real.rpow_nonneg site.positive.le _)
  have hits (c : Cut) (h : c ∈ cells) := (Finset.mem_filter.mp h).2
  have cnt := primary_grid_card_of_real_coordinate_bounds cells G.origin cellIdx unique
    (fun o k ↦ nativeChart (site.chart o) (origin o) mesh p k) hrad_nn (by
      intro c hc k
      let o := G.origin c
      let z := nativeGridCenter (origin o) mesh (cellIdx c)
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
      (2 * (R_harm : ℝ) + 5) ^ n * site.amplitude ^ (-((n : ℝ) * β_val)) := by
    have hBase : 2 * ((R_harm : ℝ) * site.amplitude ^ (-β_val)) + 5 ≤
        (2 * (R_harm : ℝ) + 5) * site.amplitude ^ (-β_val) := by
      nlinarith only [hβpowGe1, R_harm.property]
    have h1 := pow_le_pow_left₀ (by positivity) hBase n
    rw [mul_pow, ← Real.rpow_mul_natCast site.positive.le] at h1
    simpa [mul_comm, neg_mul] using h1
  let B := (primary.coefficient : ℝ) * site.amplitude ^ (-(primary.loss : ℝ) * τ)
  have hB0 : 0 ≤ B := mul_nonneg primary.coefficient.2 (Real.rpow_nonneg site.positive.le _)
  have each (c : Cut) (hc : c ∈ cells) : ((G.palette c).card : ℝ) ≤ B := by
    obtain ⟨x, hx⟩ := (hits c hc).1
    obtain ⟨pool, hpool, sub⟩ := rooms x
    have limit : ((G.palette c).card : ℝ) ≤ pool.card := by
      exact_mod_cast Finset.card_le_card (sub c hx)
    refine limit.trans (hpool.trans ?_)
    exact mul_le_mul (by exact_mod_cast charged : (cover.countRate : ℝ) ≤ primary.coefficient)
      (Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (by linarith only [loss] : -(primary.loss : ℝ) * τ ≤ -(cover.loss : ℝ)))
      (Real.rpow_nonneg site.positive.le _) primary.coefficient.2
  push_cast
  calc
    (∑ c ∈ cells, (8 : ℝ) * ((G.palette c).card : ℝ))
      ≤ ∑ _c ∈ cells, (8 : ℝ) * B :=
        Finset.sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left (each c hc) (by norm_num)
    _ = 8 * (cells.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 8 * ((Fintype.card idx : ℝ) * (2 * ((R_harm : ℝ) * site.amplitude ^ (-β_val)) + 5) ^ n) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cnt (by norm_num)) hB0
    _ ≤ 8 * ((Fintype.card idx : ℝ) * ((2 * (R_harm : ℝ) + 5) ^ n * site.amplitude ^ (-((n : ℝ) * β_val)))) * B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPowPull (Nat.cast_nonneg _)) (by norm_num)) hB0
    _ = coeff * site.amplitude ^ (-(primary.loss : ℝ) * τ - (n : ℝ) * β_val) := by
        dsimp only [coeff, B]
        rw [sub_eq_add_neg, Real.rpow_add site.positive]
        ring

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Downgrading the derivative order of a `SlowPair` from `J₁` to `J₀ ≤ J₁`. -/
private theorem slowPair_lower_order
    {J₀ J₁ : ℕ} (hle : J₀ ≤ J₁) {d : Pos} {c : X} {ξ : StrongDual ℝ X} {O : Set X}
    {F H : X → Y} {K : ℝ} (hsp : SlowPair J₁ d c ξ O F H K) :
    SlowPair J₀ d c ξ O F H K := by
  rcases hsp with ⟨A, B, hA, hB, hrep⟩
  refine ⟨A, B, ?_, ?_, hrep⟩
  · simpa only [div_self d.property.ne', max_self, one_pow, one_mul] using
      hA.change_width (v := d) (Nat.succ_le_succ hle) Subset.rfl Subset.rfl
  · simpa only [div_self d.property.ne', max_self, one_pow, one_mul] using
      hB.change_width (v := d) (Nat.succ_le_succ hle) Subset.rfl Subset.rfl

omit [T2Space M] [CompactSpace M] [ChartedSpace X M] [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Zero field has `NativePacketBound` at cost `0`. -/
private theorem nativePacketBound_zero
    (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ) (δ : ℝ) :
    NativePacketBound e z m δ (0 : M → Y) 0 := by
  refine ⟨by simp, fun j _ ↦ ?_⟩
  have h0 : ((0 : M → Y) ∘ (e.symm : X → M)) = (0 : X → Y) := rfl
  rw [h0, iteratedFDerivWithin_zero]; simp

omit [T2Space M] [CompactSpace M] [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Finite sum of `NativePacketBound` for smooth fields on a chart `e`. -/
private theorem nativePacketBound_finset_sum
    {Idx : Type*} [DecidableEq Idx]
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (m : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (s : Finset Idx) (f : Idx → M → Y) (P : Idx → ℝ)
    (hsm : ∀ a ∈ s, ContMDiff IM IY ∞ (f a))
    (hbd : ∀ a ∈ s, NativePacketBound e z m δ (f a) (P a)) :
    NativePacketBound e z m δ (∑ a ∈ s, f a) (∑ a ∈ s, P a) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using nativePacketBound_zero e z m δ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa := hsm a (Finset.mem_insert_self a s)
    have hfs : ContMDiff IM IY ∞ (∑ b ∈ s, f b) := by
      have hEq : (∑ b ∈ s, f b) = fun x ↦ ∑ b ∈ s, f b x := funext fun x ↦ Finset.sum_apply x s f
      rw [hEq]
      exact ContMDiff.sum fun b hb ↦ hsm b (Finset.mem_insert_of_mem hb)
    have hP := hbd a (Finset.mem_insert_self a s)
    have hR := ih (fun b hb ↦ hsm b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ hbd b (Finset.mem_insert_of_mem hb))
    refine ⟨(norm_add_le _ _).trans (add_le_add hP.1 hR.1), fun j hj ↦ ?_⟩
    have reg (u : M → Y) (hu : ContMDiff IM IY ∞ u) :
        ContDiffWithinAt ℝ (j + 1 : ℕ) (u ∘ (e.symm : X → M)) e.target z :=
      ((hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).of_le (by simp)
    change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1)
      ((f a ∘ (e.symm : X → M)) + ((∑ b ∈ s, f b) ∘ (e.symm : X → M))) e.target z‖ ≤ P a + ∑ b ∈ s, P b
    rw [iteratedFDerivWithin_add_apply (reg _ hfa) (reg _ hfs) e.open_target.uniqueDiffOn hz]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ _)).trans
      (by rw [mul_add]; exact add_le_add (hP.2 j hj) (hR.2 j hj))

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Finite sum of `ForcingJet`s on the same open set `Ω` and sample set `Z`. -/
private theorem forcingJet_finset_sum
    {Idx : Type*} [DecidableEq Idx] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : ℕ} {d : Pos} {Ω Z : Set X} (opΩ : IsOpen Ω) (hZ : Z ⊆ Ω)
    (s : Finset Idx) (f : Idx → X → W) (C : Idx → ℝ)
    (hjet : ∀ a ∈ s, ForcingJet L d Ω Z (f a) (C a)) :
    ForcingJet L d Ω Z (fun x ↦ ∑ a ∈ s, f a x) (∑ a ∈ s, C a) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (ForcingJet.const (N := L) (ell := d) (U := Ω) (Z := Z) (0 : W)).increase (by rw [norm_zero])
  | @insert a s ha ih =>
    have hsum_eq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum_eq, Finset.sum_insert ha]
    exact ForcingJet.add opΩ hZ (hjet a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hjet b (Finset.mem_insert_of_mem hb))

omit [T2Space M] [CompactSpace M] [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Additivity of `quarticPacketComponent e v₁ v₂ (linearStrain σ F ·)` over a `Finset` of smooth fields. -/
private theorem quarticPacketComponent_linearStrain_finset_sum
    {Idx : Type*} [DecidableEq Idx]
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (σ : ℝ) (F : M → Y) (hF : ContMDiff IM IY ∞ F)
    (s : Finset Idx) (U : Idx → M → Y) (hU : ∀ a ∈ s, ContMDiff IM IY ∞ (U a))
    {y : X} (hy : y ∈ e.target) (v₁ v₂ : X) :
    quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) σ F (∑ a ∈ s, U a)) y =
      ∑ a ∈ s, quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) σ F (U a)) y := by
  have hsumSm : ContMDiff IM IY ∞ (∑ a ∈ s, U a) := by
    have hEq : (∑ a ∈ s, U a) = fun x ↦ ∑ a ∈ s, U a x := funext fun x ↦ Finset.sum_apply x s U
    rw [hEq]
    exact ContMDiff.sum hU
  have hcr (W : M → Y) (hW : ContMDiff IM IY ∞ W) :
      quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) σ F W) y =
        σ⁻¹ * (inner ℝ (fderiv ℝ (F ∘ (e.symm : X → M)) y v₁) (fderiv ℝ (W ∘ (e.symm : X → M)) y v₂) +
          inner ℝ (fderiv ℝ (W ∘ (e.symm : X → M)) y v₁) (fderiv ℝ (F ∘ (e.symm : X → M)) y v₂)) := by
    change σ⁻¹ * (inner ℝ (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y v₁))
        (actualVelocity (I := IM) W (e.symm y) (inverseChartTangent e y v₂)) +
      inner ℝ (actualVelocity (I := IM) W (e.symm y) (inverseChartTangent e y v₁))
        (actualVelocity (I := IM) F (e.symm y) (inverseChartTangent e y v₂))) = _
    simp only [fderiv_chart_repr_apply F e he hy (hF.contMDiffAt.mdifferentiableAt (by simp)),
      fderiv_chart_repr_apply W e he hy (hW.contMDiffAt.mdifferentiableAt (by simp))]
    rfl
  rw [hcr _ hsumSm]
  have hcomp : ((∑ a ∈ s, U a) ∘ (e.symm : X → M)) = fun z ↦ ∑ a ∈ s, (U a ∘ (e.symm : X → M)) z := by
    funext z; simp [Finset.sum_apply]
  have hdiff (a : Idx) (ha : a ∈ s) : DifferentiableAt ℝ (U a ∘ (e.symm : X → M)) y :=
    (((hU a ha).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn.contDiffAt
      (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hfd : fderiv ℝ ((∑ a ∈ s, U a) ∘ (e.symm : X → M)) y =
      ∑ a ∈ s, fderiv ℝ (U a ∘ (e.symm : X → M)) y := by
    rw [hcomp]; exact fderiv_fun_sum hdiff
  rw [hfd]
  simp only [sum_apply, inner_sum, sum_inner, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ (hcr (U a) (hU a ha)).symm

omit [T2Space M] [CompactSpace M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Linearity of `integerReturnPrincipal j (quarticFoldedSourceRows ...)` in a `Finset` sum of masks. -/
private theorem integerReturnPrincipal_mask_finset_sum
    {Idx : Type*} [DecidableEq Idx] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    {pc : WeightCarrierTable C}
    (ka : LiftedWeightCarriers pa (Key →₀ ℤ)) (kb : LiftedWeightCarriers pb (Key →₀ ℤ))
    (kc : LiftedWeightCarriers pc (Key →₀ ℤ))
    (e ob : OpenPartialHomeomorph M X) (row : Key →₀ ℤ) (i : Fin 3)
    (s : Finset Idx) (ψ : Idx → X → ℝ) (v₁ v₂ y : X) :
    integerReturnPrincipal j (quarticFoldedSourceRows j ka kb kc e ob row i (fun z ↦ ∑ a ∈ s, ψ a z)) v₁ v₂ y =
      ∑ a ∈ s, integerReturnPrincipal j (quarticFoldedSourceRows j ka kb kc e ob row i (ψ a)) v₁ v₂ y := by
  simp only [integerReturnPrincipal, quarticFoldedSourceRows, _root_.smul_apply,
    smul_eq_mul, Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    Finset.sum_add_distrib]

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Enlarged movement bill for Option B rooms (`h ^ (-Lcnt * τ - n_mul * β)` for any `n_mul ≤ 2 * n`,
handling BOTH Band-0 `n_mul = n` and Stage-2 Band-1 `d₁`-sub-partitioned `n_mul = 2 * n`!):
completely unconditional! -/
private theorem enlarged_raw_movement_bill_of_margin
    {stage : ℕ} {i : Fin 3} (par : PhysicalFeedbackParameters n stage)
    {h δ u cntCoeff Cmov srcCoeff Lcnt Lsrc n_mul : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hδ : 0 < δ) (hu : 0 < u) (hclock : δ ≤ 2 * u ^ 2)
    (hcnt0 : 0 ≤ cntCoeff) (hCmov0 : 0 ≤ Cmov) (hsrc0 : 0 ≤ srcCoeff)
    (hn_mul : n_mul ≤ 2 * (n : ℝ))
    (hLfee : (Lcnt + Lsrc) * (par.β + par.η) ≤ blockExponent stage / 160)
    (hgate : (3 * cntCoeff * Cmov * srcCoeff) * h ^ (1 / 80 : ℝ) ≤ 1) :
    let τ := par.β + par.η
    (Real.sqrt h) ^ 2 *
      ((cntCoeff * h ^ (-Lcnt * τ - n_mul * par.β)) *
        (Cmov * (h ^ (-(3 : ℝ) * τ) *
          (srcCoeff * h ^ (-Lsrc * τ) * δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2))) / u ^ 3)) ≤
      h ^ (1 - 1 / 40 : ℝ) * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2) := by
  intro τ
  have hhe : blockExponent stage ≤ 1 / 32768 := blockExponent_le stage
  have hhe_pos : 0 < blockExponent stage := blockExponent_pos stage
  have hdet := par.determinant_loss
  unfold physicalFeedbackMargin at hdet
  have hnβ : n_mul * par.β ≤ blockExponent stage / 1250 := by
    have h2 : 2 * (n : ℝ) * par.β ≤ blockExponent stage / 1250 := by linarith [par.eta_pos]
    exact (mul_le_mul_of_nonneg_right hn_mul par.beta_pos.le).trans h2
  have h3τ : 3 * τ ≤ blockExponent stage / 300 := by
    have hβ : par.β ≤ blockExponent stage / 8192 := by linarith [par.fine_width]
    have hη : par.η ≤ blockExponent stage / 1250 := by
      have : 0 ≤ 2 * (n : ℝ) * par.β := mul_nonneg (by positivity) par.beta_pos.le
      linarith
    dsimp only [τ]; linarith
  have hmargin : -(Lcnt * τ) - n_mul * par.β + -(3 * τ) + -(Lsrc * τ) ≥ -(1 / 80 : ℝ) := by
    linarith
  have h2sq : (2 * Real.sqrt 2 : ℝ) ≤ 3 := by
    have hsq : (2 * Real.sqrt 2 : ℝ) ^ 2 ≤ 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hu3_inv : (u ^ 3)⁻¹ ≤ 3 * δ ^ (-(3 : ℝ) / 2) := by
    have hsqrt_le : Real.sqrt δ ≤ Real.sqrt 2 * u := by
      calc Real.sqrt δ ≤ Real.sqrt (2 * u ^ 2) := Real.sqrt_le_sqrt hclock
        _ = Real.sqrt 2 * Real.sqrt (u ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * u := by rw [Real.sqrt_sq hu.le]
    have hcube : (Real.sqrt δ) ^ 3 ≤ 3 * u ^ 3 := by
      calc (Real.sqrt δ) ^ 3 ≤ (Real.sqrt 2 * u) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 3
        _ = (2 * Real.sqrt 2) * u ^ 3 := by rw [mul_pow, pow_succ, Real.sq_sqrt (by norm_num)]
        _ ≤ 3 * u ^ 3 := mul_le_mul_of_nonneg_right h2sq (pow_nonneg hu.le 3)
    rw [inv_le_iff_one_le_mul₀ (pow_pos hu 3)]
    have hδrpow : δ ^ (-(3 : ℝ) / 2) = ((Real.sqrt δ) ^ 3)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hδ.le, ← Real.rpow_neg hδ.le]
      congr 1; ring
    rw [hδrpow, mul_assoc, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr hδ) 3)]
    simpa [mul_comm] using hcube
  have hpow_le : h ^ (1 + (-Lcnt * τ - n_mul * par.β) + -(3 : ℝ) * τ + -Lsrc * τ) ≤
      h ^ ((1 / 80 : ℝ) + (1 - 1 / 40 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith)
  have hδ_succ : δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) * δ ^ (-(3 : ℝ) / 2) =
      δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2) := by
    rw [← Real.rpow_add hδ]; congr 1
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
  calc
    (Real.sqrt h) ^ 2 *
        ((cntCoeff * h ^ (-Lcnt * τ - n_mul * par.β)) *
          (Cmov * (h ^ (-(3 : ℝ) * τ) *
            (srcCoeff * h ^ (-Lsrc * τ) * δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2))) / u ^ 3))
      = (cntCoeff * Cmov * srcCoeff) *
          (h ^ (1 + (-Lcnt * τ - n_mul * par.β) + -(3 : ℝ) * τ + -Lsrc * τ)) *
          (u ^ 3)⁻¹ * δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) := by
        rw [Real.sq_sqrt hh.le, Real.rpow_add hh, Real.rpow_add hh, Real.rpow_add hh, Real.rpow_one, div_eq_mul_inv]
        ring
    _ ≤ (cntCoeff * Cmov * srcCoeff) *
          (h ^ ((1 / 80 : ℝ) + (1 - 1 / 40 : ℝ))) *
          (3 * δ ^ (-(3 : ℝ) / 2)) * δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hδ.le _)
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hu3_inv
          (inv_nonneg.mpr (pow_nonneg hu.le 3)) (by positivity)
    _ = ((3 * cntCoeff * Cmov * srcCoeff) * h ^ (1 / 80 : ℝ)) *
          (h ^ (1 - 1 / 40 : ℝ) * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2)) := by
        rw [Real.rpow_add hh, ← hδ_succ]; ring
    _ ≤ 1 * (h ^ (1 - 1 / 40 : ℝ) * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hgate (by positivity)
    _ = _ := one_mul _

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Enlarged error bill for Option B rooms (`h ^ (-Lcnt * τ - nβ)`): completely unconditional! -/
private theorem enlarged_single_letter_error_bill_of_margin
    {h cntCoeff C_tr C_err Lcnt τ nβ γ_err : ℝ}
    (hh : 0 < h) (_h1 : h ≤ 1)
    (_hcnt0 : 0 ≤ cntCoeff) (_hCtr0 : 0 ≤ C_tr) (_hCerr0 : 0 ≤ C_err)
    (hgate : (cntCoeff * C_tr * C_err) * h ^ (γ_err - 9 / 8 - Lcnt * τ - nβ) ≤ 1) :
    (Real.sqrt h) ^ 2 * ((cntCoeff * h ^ (-Lcnt * τ - nβ)) * (C_tr * (C_err * h ^ γ_err))) ≤
      h ^ (2 + 1 / 8 : ℝ) := by
  have hr : (Real.sqrt h) ^ 2 * ((cntCoeff * h ^ (-Lcnt * τ - nβ)) * (C_tr * (C_err * h ^ γ_err))) =
      ((cntCoeff * C_tr * C_err) * h ^ (γ_err - 9 / 8 - Lcnt * τ - nβ)) * h ^ (2 + 1 / 8 : ℝ) := by
    rw [Real.sq_sqrt hh.le]
    have hpow : h * h ^ (-Lcnt * τ - nβ) * h ^ γ_err =
        h ^ (γ_err - 9 / 8 - Lcnt * τ - nβ) * h ^ (2 + 1 / 8 : ℝ) := by
      rw [show h * h ^ (-Lcnt * τ - nβ) * h ^ γ_err = h ^ (1 : ℝ) * h ^ (-Lcnt * τ - nβ) * h ^ γ_err by
        rw [Real.rpow_one]]
      rw [← Real.rpow_add hh, ← Real.rpow_add hh, ← Real.rpow_add hh]
      congr 1; ring
    calc
      h * ((cntCoeff * h ^ (-Lcnt * τ - nβ)) * (C_tr * (C_err * h ^ γ_err)))
        = (cntCoeff * C_tr * C_err) * (h * h ^ (-Lcnt * τ - nβ) * h ^ γ_err) := by ring
      _ = (cntCoeff * C_tr * C_err) * (h ^ (γ_err - 9 / 8 - Lcnt * τ - nβ) * h ^ (2 + 1 / 8 : ℝ)) := by rw [hpow]
      _ = _ := by ring
  rw [hr]
  exact (mul_le_mul_of_nonneg_right hgate (Real.rpow_nonneg hh.le _)).trans_eq (one_mul _)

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

omit [DecidableEq idx] [Fintype Cut] [DecidableEq Cut] in
theorem prestateSlotMomentFactor_ge_one (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas) :
    1 ≤ prestateSlotMomentFactor atlas win := by
  have hA₀ : 1 ≤ (original_charged_chart_displacement_near atlas win).choose_spec.2.choose :=
    (original_charged_chart_displacement_near atlas win).choose_spec.2.choose_spec.1
  have hA₀0 : 0 ≤ (original_charged_chart_displacement_near atlas win).choose_spec.2.choose :=
    zero_le_one.trans hA₀
  unfold prestateSlotMomentFactor
  nlinarith [Real.sqrt_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]

omit [Fintype Cut] [DecidableEq Cut] in
/-- Pre-state Option B seed radius factor `R_seed ≥ 1` (for Band-0 cells: `4 * A₀ * (n + 1)`). -/
def prestateOptionBSeedFactor (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas) : ℝ :=
  let A₀ := (original_charged_chart_displacement_near atlas win).choose_spec.2.choose
  max 1 (4 * A₀ * ((n : ℝ) + 1))

omit [DecidableEq idx] [Fintype Cut] [DecidableEq Cut] in
theorem prestateOptionBSeedFactor_ge_one (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas) :
    1 ≤ prestateOptionBSeedFactor atlas win :=
  le_max_left _ _

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Single pre-state amplitude entry cap for Option B (`ρ = h ^ par.β`, `bχ = 8 √2 R_seed u h ^ (-par.β)`):
1. `u ≤ 1` (`2 * h ^ (blockExponent stage) ≤ 1`),
2. `8 * bχ ≤ w` (so `2 * bχ < w / 2`, `bχ ≤ w / 8`, and `closedBall c (2 * bχ) ⊆ ball c (w / 2)`!),
3. `C_proj * (2 * bχ / w) ≤ 1 / 2` (so `‖proj y - proj c‖ ≤ 1 / 2` on `ball c (2 * bχ)`!). -/
def prestateOptionBBallRoomEntry (n : ℕ) (R_seed : ℝ) (hR : 1 ≤ R_seed)
    (stage J : ℕ) (B_row I_row : ℝ) : Pos :=
  let C_proj := registeredActualProjectionPrice n (J + 1) B_row I_row
  let c1 := fixedSourceThreshold 2 (blockExponent stage) 1
  let c2 := fixedSourceThreshold ((128 * 128 / 33 : ℝ) * R_seed) (blockExponent stage / 5120) 1
  let c3 := fixedSourceThreshold (C_proj * ((32 * 128 / 33 : ℝ) * R_seed)) (blockExponent stage / 5120) (1 / 2)
  ⟨min c1 (min c2 c3), by
    have hR0 : 0 ≤ R_seed := zero_le_one.trans hR
    have hCp : 0 ≤ C_proj := registered_actual_projection_price_nonneg n (J + 1) B_row I_row
    have he : 0 < blockExponent stage := blockExponent_pos stage
    have he5 : 0 < blockExponent stage / 5120 := div_pos he (by norm_num)
    exact lt_min
      (fixedSourceThreshold_spec (by norm_num) he zero_lt_one).1
      (lt_min
        (fixedSourceThreshold_spec (by positivity) he5 zero_lt_one).1
        (fixedSourceThreshold_spec (by positivity) he5 (by norm_num)).1)⟩

omit [T2Space M] [CompactSpace M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- **Deliverable 2A (Option B — `slot_nested_gates_and_clock`)**:
Centers the nested smooth gate family `gate m := historyVisitMask c w_g (h ^ par.β) m` directly at
the local cell/sub-cell center `c` (`z_pt` for Band-0, `z_m` for Band-1), with:
- `ρ := h ^ par.β` (giving cell overlap `O(h ^ (-n * par.β))` — loss `+ n`!),
- `bχ = 8 * √2 * R_seed * u * h ^ (-par.β) ≤ 16 * R_seed * √(h ^ e) * h ^ (-par.β)`,
- `R_ann = bχ / 4 = 2 * √2 * R_seed * u * h ^ (-par.β)` on `tsupport (fderiv ℝ (gate m))`,
- `M_ann := max 1 (historyProfileMoments par)` annulus moments yielding
  `((u : ℝ) / (R_ann : ℝ)) ^ M_ann ≤ h ^ (7 * (e / 5120))` with ZERO seed moment blowup (`β_seed = 0`)! -/
theorem slot_nested_gates_and_clock
    {stage depth : ℕ}
    (site : MixedPhysicalSite Key idx n M)
    (par : PhysicalFeedbackParameters n stage)
    (R_seed : ℝ) (hRseed1 : 1 ≤ R_seed)
    (J : ℕ) (B_row I_row : ℝ)
    (hgrade : ℕ → ℕ)
    {Cχ : ℝ} (hCχ_gate : ∀ (c : X) (w_g : Pos) (ρ : ℝ) (hρ : 0 < ρ),
      let bχ : Pos := ⟨(registeredPrimaryWidth w_g : ℝ) / ρ, div_pos (registeredPrimaryWidth w_g).property hρ⟩
      ∀ m : Fin (depth + 1),
        ForcingJet (hgrade m.val + 1) bχ univ univ (historyVisitMask c w_g ρ m.val) Cχ)
    {x_exp : ℝ} (hband : x_exp = blockExponent stage ∨ x_exp = blockExponent stage + 2 * par.β)
    (c : X)
    (k : ℤ) (hk_pos : 0 < k) (hk_le : k ≤ 4)
    (w : Pos) (scaleW : (w : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (henter : site.amplitude ≤ (prestateOptionBBallRoomEntry n R_seed hRseed1 stage J B_row I_row : ℝ)) :
    let h := site.amplitude
    let e := blockExponent stage
    let d : Pos := ⟨Real.sqrt (h ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let M_ann : ℕ := max 1 (historyProfileMoments par)
    ∃ (u bχ R_ann : Pos) (gate : ℕ → X → ℝ),
      (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 ∧
      (d : ℝ) ^ 2 ≤ 2 * (u : ℝ) ^ 2 ∧
      (u : ℝ) ^ 2 ≤ 2 * (d : ℝ) ^ 2 ∧
      (d : ℝ) ≤ Real.sqrt 2 * (u : ℝ) ∧
      (u : ℝ) ≤ Real.sqrt 2 * (d : ℝ) ∧
      (d : ℝ) ≤ 1 ∧ (u : ℝ) ≤ 1 ∧ (w : ℝ) ≤ 1 ∧
      (d : ℝ) ^ 2 ≤ (w : ℝ) ∧
      (u : ℝ) ≤ (bχ : ℝ) ∧ (u : ℝ) ≤ (w : ℝ) ∧
      2 * (bχ : ℝ) < (w : ℝ) / 2 ∧
      (bχ : ℝ) ≤ 16 * R_seed * Real.sqrt (h ^ e) * h ^ (-par.β) ∧
      (u : ℝ) / (w : ℝ) ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) ∧
      ((u : ℝ) / (R_ann : ℝ)) ^ M_ann ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) ∧
      registeredActualProjectionPrice n (J + 1) B_row I_row * (2 * (bχ : ℝ) / (w : ℝ)) ≤ 1 / 2 ∧
      (∀ m, ContDiff ℝ ∞ (gate m)) ∧
      (∀ m, HasCompactSupport (gate m)) ∧
      (∀ m, tsupport (gate m) ⊆ closedBall c (bχ : ℝ)) ∧
      (∀ m, ∀ x ∈ tsupport (gate m), gate (m + 1) x = 1) ∧
      (∀ m, ∀ x ∈ tsupport (fderiv ℝ (gate m)), (R_ann : ℝ) ≤ dist x c) ∧
      (∀ x ∈ closedBall c (R_seed * (d : ℝ)),
        dist x c ≤ R_seed * Real.sqrt 2 * (u : ℝ) * h ^ (-(0 : ℝ)) ∧
        x ∈ closedBall c (bχ : ℝ) ∧
        ∀ m, gate m x = 1) ∧
      (∀ m : Fin (depth + 1), ForcingJet (hgrade m.val + 1) bχ univ univ (gate m.val) Cχ) := by
  intro h e d M_ann
  have hh : 0 < h := site.positive
  have hh1 : h ≤ 1 := site.small
  have he_pos : 0 < e := blockExponent_pos stage
  have hR0 : 0 ≤ R_seed := zero_le_one.trans hRseed1
  -- 1. Clock `u` from `owner_harmonic_clock`
  let meshPos : Pos := ⟨Real.sqrt (h ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh e)⟩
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
  -- Extract the 3 thresholds from `prestateOptionBBallRoomEntry`
  have hcap1 : h ≤ fixedSourceThreshold 2 e 1 := henter.trans (min_le_left _ _)
  have hcap2 : h ≤ fixedSourceThreshold ((128 * 128 / 33 : ℝ) * R_seed) (e / 5120) 1 :=
    (henter.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcap3 : h ≤ fixedSourceThreshold
      (registeredActualProjectionPrice n (J + 1) B_row I_row * ((32 * 128 / 33 : ℝ) * R_seed)) (e / 5120) (1 / 2) :=
    (henter.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hu1 : (u : ℝ) ≤ 1 := by
    have h2he : 2 * h ^ e ≤ 1 := by
      have hsp := (fixedSourceThreshold_spec (K := 2) (ε := e) (target := 1)
        (by norm_num) he_pos zero_lt_one).2.2 h 1 hh hcap1 zero_lt_one le_rfl 1 le_rfl 2 (by norm_num) le_rfl
      simpa [mul_comm] using hsp
    have hu2_1 : (u : ℝ) ^ 2 ≤ 1 := calc
      (u : ℝ) ^ 2 ≤ 2 * (d : ℝ) ^ 2 := hu2_le_2d2
      _ ≤ 2 * (meshPos : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.property.le hd_le_mesh 2) (by norm_num)
      _ = 2 * h ^ e := by simp only [meshPos, Real.sq_sqrt (Real.rpow_nonneg hh.le e)]
      _ ≤ 1 := h2he
    exact (sq_le_sq₀ u.property.le zero_le_one).mp (by simpa using hu2_1)
  have hw1 : (w : ℝ) ≤ 1 := by
    rw [scaleW]
    have hexp : 0 ≤ e / 2 - e / 640 := by linarith
    have hr1 : h ^ (e / 2 - e / 640) ≤ 1 := Real.rpow_le_one hh.le hh1 hexp
    nlinarith
  -- 2. Define Option B nested gates `gate m := historyVisitMask c w_g (h ^ par.β) m`
  have hu_pos : 0 < (u : ℝ) := u.property
  let w_g : Pos := ⟨8 * R_seed * (u : ℝ), mul_pos (mul_pos (by norm_num) (by linarith)) hu_pos⟩
  let ρ : ℝ := h ^ par.β
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hh _
  have hρ_le1 : ρ ≤ 1 := Real.rpow_le_one hh.le hh1 par.beta_pos.le
  let d₀ := registeredPrimaryWidth w_g
  have hd₀_eq : (d₀ : ℝ) = 8 * Real.sqrt 2 * R_seed * (u : ℝ) := by
    have hsq : (d₀ : ℝ) ^ 2 = (8 * Real.sqrt 2 * R_seed * (u : ℝ)) ^ 2 := by
      have h1 := registeredPrimaryWidth_sq w_g
      dsimp only [d₀, w_g] at h1 ⊢
      rw [h1]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [hs2]
    exact (sq_eq_sq₀ d₀.property.le (by positivity)).mp hsq
  let bχ : Pos := ⟨(d₀ : ℝ) / ρ, div_pos d₀.property hρ_pos⟩
  let R_ann : Pos := ⟨(bχ : ℝ) / 4, div_pos bχ.property (by norm_num)⟩
  let gate : ℕ → X → ℝ := fun m ↦ historyVisitMask c w_g ρ m
  have hbχ_eq : (bχ : ℝ) = 8 * Real.sqrt 2 * R_seed * (u : ℝ) * h ^ (-par.β) := by
    change (d₀ : ℝ) / ρ = _
    rw [hd₀_eq, Real.rpow_neg hh.le, div_eq_mul_inv]
  have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hubχ : (u : ℝ) ≤ (bχ : ℝ) := by
    change (u : ℝ) ≤ (d₀ : ℝ) / ρ
    rw [le_div_iff₀ hρ_pos, hd₀_eq]
    have h1 : (u : ℝ) * ρ ≤ (u : ℝ) * 1 := mul_le_mul_of_nonneg_left hρ_le1 hu_pos.le
    have h8 : 1 ≤ 8 * Real.sqrt 2 * R_seed := by nlinarith [hs2_ge1, hRseed1]
    nlinarith [h1, h8, hu_pos]
  have hmesh_rpow : (meshPos : ℝ) = h ^ (e / 2) := by
    change Real.sqrt (h ^ e) = h ^ (e / 2)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring
  have hu_le_rpow : (u : ℝ) ≤ Real.sqrt 2 * h ^ (e / 2) := by
    rw [← hmesh_rpow]; exact hu_le_s2d.trans (mul_le_mul_of_nonneg_left hd_le_mesh (Real.sqrt_nonneg _))
  have hbχ_le_mesh : (bχ : ℝ) ≤ 16 * R_seed * Real.sqrt (h ^ e) * h ^ (-par.β) := by
    rw [hbχ_eq]
    calc
      8 * Real.sqrt 2 * R_seed * (u : ℝ) * h ^ (-par.β)
        ≤ 8 * Real.sqrt 2 * R_seed * (Real.sqrt 2 * (meshPos : ℝ)) * h ^ (-par.β) := by
          have h1 : (u : ℝ) ≤ Real.sqrt 2 * (meshPos : ℝ) :=
            hu_le_s2d.trans (mul_le_mul_of_nonneg_left hd_le_mesh (Real.sqrt_nonneg _))
          gcongr
      _ = 8 * (Real.sqrt 2 ^ 2) * R_seed * (meshPos : ℝ) * h ^ (-par.β) := by ring
      _ = 16 * R_seed * Real.sqrt (h ^ e) * h ^ (-par.β) := by
          rw [Real.sq_sqrt (by norm_num)]; dsimp only [meshPos]; ring
  have hscaleW' : (w : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 := scaleW
  have hbχ_over_w : (bχ : ℝ) / (w : ℝ) ≤ (16 * 128 / 33 : ℝ) * R_seed * h ^ (e / 5120) := by
    have hβ_le : par.β ≤ e / 8192 := by linarith [par.fine_width]
    have hbχ_hi : (bχ : ℝ) ≤ 16 * R_seed * h ^ (e / 2 - e / 640 + e / 5120) := by
      have h1 : (bχ : ℝ) ≤ 16 * R_seed * h ^ (e / 2 - par.β) := by
        refine hbχ_le_mesh.trans_eq ?_
        change 16 * R_seed * (meshPos : ℝ) * h ^ (-par.β) = _
        rw [hmesh_rpow, mul_assoc, ← Real.rpow_add hh]; congr 2
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
    have hw_pos : 0 < (w : ℝ) := w.property
    have hrpow_split : h ^ (e / 2 - e / 640 + e / 5120) =
        h ^ (e / 2 - e / 640) * h ^ (e / 5120) := Real.rpow_add hh _ _
    calc
      (bχ : ℝ) / (w : ℝ) ≤ (16 * R_seed * h ^ (e / 2 - e / 640 + e / 5120)) / (w : ℝ) :=
        div_le_div_of_nonneg_right hbχ_hi hw_pos.le
      _ = (16 * 128 / 33 : ℝ) * R_seed * h ^ (e / 5120) := by
        rw [hrpow_split, hscaleW']
        have hpos' : h ^ (e / 2 - e / 640) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
        field_simp [hpos']
  have h2bχ_lt_w2 : 2 * (bχ : ℝ) < (w : ℝ) / 2 := by
    have h8 : 8 * ((bχ : ℝ) / (w : ℝ)) ≤ 1 := by
      have hsp := (fixedSourceThreshold_spec (K := (128 * 128 / 33 : ℝ) * R_seed) (ε := e / 5120)
        (target := 1) (by positivity) (div_pos he_pos (by norm_num)) zero_lt_one).2.2
        h 1 hh hcap2 zero_lt_one le_rfl 1 le_rfl ((128 * 128 / 33 : ℝ) * R_seed) (by positivity) le_rfl
      rw [one_mul, pow_one] at hsp
      calc
        8 * ((bχ : ℝ) / (w : ℝ)) ≤ 8 * ((16 * 128 / 33 : ℝ) * R_seed * h ^ (e / 5120)) :=
          mul_le_mul_of_nonneg_left hbχ_over_w (by norm_num)
        _ = h ^ (e / 5120) * ((128 * 128 / 33 : ℝ) * R_seed) := by ring
        _ ≤ 1 := hsp
    have h8' : 8 * (bχ : ℝ) ≤ (w : ℝ) := by
      have h1 : (8 * (bχ : ℝ)) / (w : ℝ) ≤ 1 := by rw [mul_div_assoc]; exact h8
      exact (div_le_one w.property).mp h1
    linarith [bχ.property]
  have huw : (u : ℝ) ≤ (w : ℝ) := by linarith [hubχ, bχ.property, h2bχ_lt_w2]
  have hd2_le_w : (d : ℝ) ^ 2 ≤ (w : ℝ) := by
    have hu2_le_u : (u : ℝ) ^ 2 ≤ (u : ℝ) := by nlinarith [u.property, hu1]
    linarith [hd2_le_2u2, hu2_le_u, hubχ, h2bχ_lt_w2, w.property]
  -- Contraction ratios `u / w` and `(u / R_ann) ^ M_ann`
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
  have hu_over_Rann_pow : ((u : ℝ) / (R_ann : ℝ)) ^ M_ann ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) := by
    have h1 : (u : ℝ) / (R_ann : ℝ) ≤ h ^ par.β := by
      have heq : (u : ℝ) / (R_ann : ℝ) = (1 / (2 * Real.sqrt 2 * R_seed)) * h ^ par.β := by
        change (u : ℝ) / (((d₀ : ℝ) / ρ) / 4) = _
        rw [hd₀_eq]; dsimp only [ρ]
        have hs2p : 0 < Real.sqrt 2 := by positivity
        have hRp : 0 < R_seed := by linarith
        field_simp [u.property.ne', hs2p.ne', hRp.ne', hρ_pos.ne']
        ring
      rw [heq]
      have hc1 : (1 : ℝ) / (2 * Real.sqrt 2 * R_seed) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [hs2_ge1, hRseed1]
      exact (mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg hh.le _)).trans_eq (one_mul _)
    have hpow : ((u : ℝ) / (R_ann : ℝ)) ^ M_ann ≤ h ^ ((M_ann : ℝ) * par.β) := by
      calc
        ((u : ℝ) / (R_ann : ℝ)) ^ M_ann ≤ (h ^ par.β) ^ M_ann :=
          pow_le_pow_left₀ (div_nonneg u.property.le R_ann.property.le) h1 M_ann
        _ = h ^ ((M_ann : ℝ) * par.β) := by rw [← Real.rpow_mul_natCast hh.le, mul_comm]
    have hmom := (history_profile_moments par).1
    have hMge : (historyProfileMoments par : ℝ) ≤ (M_ann : ℝ) := by
      exact_mod_cast le_max_right 1 (historyProfileMoments par)
    have hexp : 7 * (e / 5120) ≤ (M_ann : ℝ) * par.β :=
      hmom.le.trans (mul_le_mul_of_nonneg_right hMge par.beta_pos.le)
    have h2 : (1 : ℝ) ≤ 128 * Real.sqrt 2 / 33 := by nlinarith [hs2_ge1]
    calc
      ((u : ℝ) / (R_ann : ℝ)) ^ M_ann ≤ h ^ ((M_ann : ℝ) * par.β) := hpow
      _ ≤ h ^ (7 * (e / 5120)) := Real.rpow_le_rpow_of_exponent_ge hh hh1 hexp
      _ ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) :=
          (le_mul_of_one_le_left (Real.rpow_nonneg hh.le _) h2)
  -- Projection drift `C_proj * (2 * bχ / w) ≤ 1 / 2`
  have hproj_small : registeredActualProjectionPrice n (J + 1) B_row I_row * (2 * (bχ : ℝ) / (w : ℝ)) ≤ 1 / 2 := by
    let C_proj := registeredActualProjectionPrice n (J + 1) B_row I_row
    have hCp : 0 ≤ C_proj := registered_actual_projection_price_nonneg n (J + 1) B_row I_row
    have hsp := (fixedSourceThreshold_spec (K := C_proj * ((32 * 128 / 33 : ℝ) * R_seed)) (ε := e / 5120)
      (target := 1 / 2) (by positivity) (div_pos he_pos (by norm_num)) (by norm_num)).2.2
      h 1 hh hcap3 zero_lt_one le_rfl 1 le_rfl (C_proj * ((32 * 128 / 33 : ℝ) * R_seed)) (by positivity) le_rfl
    rw [one_mul, pow_one] at hsp
    calc
      C_proj * (2 * (bχ : ℝ) / (w : ℝ)) = C_proj * (2 * ((bχ : ℝ) / (w : ℝ))) := by ring
      _ ≤ C_proj * (2 * ((16 * 128 / 33 : ℝ) * R_seed * h ^ (e / 5120))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbχ_over_w (by norm_num)) hCp
      _ = h ^ (e / 5120) * (C_proj * ((32 * 128 / 33 : ℝ) * R_seed)) := by ring
      _ ≤ 1 / 2 := hsp
  -- 3. Gate properties: support, compactness, nestedness, annulus, plateau on `closedBall c (R_seed * d)`, jets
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
  have hgate_ann (m : ℕ) (x : X) (hx : x ∈ tsupport (fderiv ℝ (gate m))) : (R_ann : ℝ) ≤ dist x c := by
    by_contra hlt
    push Not at hlt
    have hnorm_lt : ‖ρ • siteOffset d₀ x c‖ < 1 / 4 := by
      rw [siteOffset, norm_smul, norm_smul, Real.norm_of_nonneg hρ_pos.le,
        Real.norm_of_nonneg (inv_nonneg.mpr d₀.property.le), ← mul_assoc, ← dist_eq_norm]
      have hinv : ρ * (d₀ : ℝ)⁻¹ = (bχ : ℝ)⁻¹ := by
        change ρ * (d₀ : ℝ)⁻¹ = ((d₀ : ℝ) / ρ)⁻¹
        field_simp [d₀.property.ne', hρ_pos.ne']
      rw [hinv]
      have h1 : (bχ : ℝ)⁻¹ * dist x c < (bχ : ℝ)⁻¹ * ((bχ : ℝ) / 4) :=
        mul_lt_mul_of_pos_left hlt (inv_pos.mpr bχ.property)
      have h2 : (bχ : ℝ)⁻¹ * ((bχ : ℝ) / 4) = 1 / 4 := by field_simp [bχ.property.ne']
      linarith
    have hplat : gate m =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      history_visit_plateau c w_g ρ m (hnorm_lt.trans_le (hrad_mono (2 * m)))
    have hfd0 : fderiv ℝ (gate m) =ᶠ[𝓝 x] 0 :=
      hplat.fderiv.trans (Eventually.of_forall fun _ ↦ fderiv_const_apply (1 : ℝ))
    exact (notMem_tsupport_iff_eventuallyEq.mpr hfd0) hx
  have hplateau : ∀ x ∈ closedBall c (R_seed * (d : ℝ)),
      dist x c ≤ R_seed * Real.sqrt 2 * (u : ℝ) * h ^ (-(0 : ℝ)) ∧
      x ∈ closedBall c (bχ : ℝ) ∧
      ∀ m, gate m x = 1 := by
    intro x hx
    have hdist_u : dist x c ≤ R_seed * Real.sqrt 2 * (u : ℝ) := by
      calc
        dist x c ≤ R_seed * (d : ℝ) := mem_closedBall.mp hx
        _ ≤ R_seed * (Real.sqrt 2 * (u : ℝ)) := mul_le_mul_of_nonneg_left hd_le_s2u hR0
        _ = R_seed * Real.sqrt 2 * (u : ℝ) := by ring
    have hdist_u0 : dist x c ≤ R_seed * Real.sqrt 2 * (u : ℝ) * h ^ (-(0 : ℝ)) := by
      simpa only [neg_zero, Real.rpow_zero, mul_one] using hdist_u
    have hnorm_lt : ‖ρ • siteOffset d₀ x c‖ < 1 / 4 := by
      rw [siteOffset, norm_smul, norm_smul, Real.norm_of_nonneg hρ_pos.le,
        Real.norm_of_nonneg (inv_nonneg.mpr d₀.property.le), ← mul_assoc, ← dist_eq_norm]
      have hinv : ρ * (d₀ : ℝ)⁻¹ = (bχ : ℝ)⁻¹ := by
        change ρ * (d₀ : ℝ)⁻¹ = ((d₀ : ℝ) / ρ)⁻¹
        field_simp [d₀.property.ne', hρ_pos.ne']
      rw [hinv]
      calc
        (bχ : ℝ)⁻¹ * dist x c ≤ (bχ : ℝ)⁻¹ * (R_seed * Real.sqrt 2 * (u : ℝ)) :=
          mul_le_mul_of_nonneg_left hdist_u (inv_nonneg.mpr bχ.property.le)
        _ = (1 / 8 : ℝ) * h ^ par.β := by
          rw [hbχ_eq, Real.rpow_neg hh.le]
          have hRp : 0 < R_seed := by linarith
          have hs2p : 0 < Real.sqrt 2 := by positivity
          field_simp [hRp.ne', hs2p.ne', u.property.ne', hρ_pos.ne']
        _ ≤ (1 / 8 : ℝ) * 1 := mul_le_mul_of_nonneg_left hρ_le1 (by norm_num)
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
    refine ⟨hdist_u0, hx_ball, fun m ↦ ?_⟩
    exact (history_visit_plateau c w_g ρ m (hnorm_lt.trans_le (hrad_mono (2 * m)))).eq_of_nhds
  exact ⟨u, bχ, R_ann, gate, hpulse, hd2_le_2u2, hu2_le_2d2, hd_le_s2u, hu_le_s2d,
    hd1, hu1, hw1, hd2_le_w, hubχ, huw, h2bχ_lt_w2, hbχ_le_mesh, hu_over_w, hu_over_Rann_pow,
    hproj_small, fun m ↦ history_visit_smooth c w_g ρ m, hgate_comp, hgate_supp, hgate_nested,
    hgate_ann, hplateau, hCχ_gate c w_g ρ hρ_pos⟩

/-! ### 4.3 Deliverable 2B — Alignment 3 Local `EqOn` Phase & Ball Retune (`owner_retuned_strain_on_ball`) -/

omit [BoundarylessManifold IM M] [DecidableEq idx] [Fintype Cut] [DecidableEq Cut] in
/-- **Alignment 3 Local Phase Lemma (`local_phase_eq_of_eqOn_collar`)**:
Relaxes global `phase key = (rim.affine ...).phase` to agreement on `e.symm '' closedBall c r_out`
(`Set.EqOn`), handling BOTH Band-0 (`rim.affine`) AND Band-1 (`wideGaussianLocalPhase`) single letters! -/
private theorem local_phase_eq_of_eqOn_collar
    (site : MixedPhysicalSite Key idx n M) (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (o : idx) (key : Key)
    (ξ : StrongDual ℝ X) (c c_ph : X) {r_in r_out : ℝ} (hlt : r_in < r_out)
    (hballTgt : closedBall c r_out ⊆ (site.chart o).target)
    (hballRim : (site.chart o).symm '' closedBall c r_out ⊆ rim.body o)
    (registered : Set.EqOn (phase key)
      (rim.affine site.center site.scale o ξ (-(ξ c_ph))).phase
      ((site.chart o).symm '' closedBall c r_out)) :
    let L := site.withMaterialPhases phase wave
    ∀ x ∈ closedBall c r_in, L.phase o key =ᶠ[𝓝 x] fun z ↦ ξ (z - c_ph) := by
  intro L x hx
  let e := site.chart o
  let ext := rim.affine site.center site.scale o ξ (-(ξ c_ph))
  have hx_ball : x ∈ ball c r_out := mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hlt)
  have hlocal_eq : L.phase o key =ᶠ[𝓝 x] ext.phase ∘ (e.symm : X → M) := by
    filter_upwards [isOpen_ball.mem_nhds hx_ball] with z hz
    exact registered ⟨z, ball_subset_closedBall hz, rfl⟩
  have hins : x ∈ (rim.localAffine site.center site.scale o ξ (-(ξ c_ph))).body :=
    ⟨e.symm x, hballRim ⟨x, ball_subset_closedBall hx_ball, rfl⟩,
      e.right_inv (hballTgt (ball_subset_closedBall hx_ball))⟩
  refine hlocal_eq.trans ((ext.body_germ hins).symm.trans ?_)
  filter_upwards with z
  change ξ z + -(ξ c_ph) = ξ (z - c_ph)
  rw [map_sub, sub_eq_add_neg]

omit [DecidableEq idx] [Fintype Cut] [DecidableEq Cut] in
/-- **Ball Retune (`owner_retuned_strain_on_ball`)**:
Proves `owner_retuned_strain` directly on `O_room := ball c (2 * bχ)` across ALL stages `i : Fin 3`
for ANY mask `ψ : X → ℝ`, using purely local phase agreement (Alignment 3!) and the rotated
`c`-centered carrier `carrier₀ := doubleVisitPhase u c ξ` (Option B!). -/
theorem owner_retuned_strain_on_ball
    {Host : Type*} {law : Host → ∀ k, MeasureTheory.Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : X}
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (site : MixedPhysicalSite Key idx n M) (o : idx)
    {N₁ : NormalMeanChart S₀ (criticalDim n - n) site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (stress : N₁.stress = j)
    {ord : ℕ} {t_row B_row I_row cap : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
    (J : ℕ) (order : J + 1 ≤ ord) (w : Pos) (fitW : (w : ℝ) ≤ 2 * t_row)
    (c : X) (bχ : Pos)
    (hballWin : closedBall c (2 * (bχ : ℝ)) ⊆ P.window)
    (_hballTgt : closedBall c (2 * (bχ : ℝ)) ⊆ (site.chart o).target)
    (hprojSmall : registeredActualProjectionPrice n (J + 1) B_row I_row * (2 * (bχ : ℝ) / (w : ℝ)) ≤ 1 / 2)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (key : Key)
    (ξ : StrongDual ℝ X) (bounded : ‖ξ‖ ≤ cap)
    (U V Z : MixedPhysicalWeight Key n M) (i : Fin 3)
    (ψ : X → ℝ) (k : ℤ) (hi : k ≤ 4) (d u : Pos)
    (hd1 : (d : ℝ) ≤ 1) (hδw : (d : ℝ) ^ 2 ≤ (w : ℝ))
    (hpulse : (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2)
    (gate : X → ℝ)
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
    let carrier₀ := doubleVisitPhase u c ξ
    let kU := U.carriers (L.phase o) (L.wavelength o)
    let kV := V.carriers (L.phase o) (L.wavelength o)
    let kZ := Z.carriers (L.phase o) (L.wavelength o)
    let rows := quarticFoldedSourceRows j kU kV kZ e e row i ψ
    let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
    let price := ownerResidualPrice n J B_row I_row cap
    let strain := fun a b f ↦ quarticPacketComponent e a b
      (linearStrain (I := IM) site.σ site.reference f)
    let total := registeredTerminalReaderPrice j price * E₀
    (∀ y ∈ O_room, ∀ a b : X,
      let v := N₁.stress.symm (symmetricSquareProduct X a b)
      ∀ q : (N₁.row c).ker, proj y q.val = proj y v →
        (strain a b V_mode.realField y : ℂ) + Complex.I * (strain a b V_mode.imagField y : ℂ) -
          carrier y * ((rows.1 y v : ℂ) + Complex.I * (rows.2 y v : ℂ)) =
          -(2 * (carrier₀ y * dst ((u : ℝ)⁻¹ • (y - c)) q))) →
    0 ≤ total ∧ ∃ err : X → ChartForm X,
      ContDiffOn ℝ ∞ err O_room ∧
      (∀ y ∈ O_room, ∀ a b, strain a b V_mode.realField y -
        (carrier y * integerReturnPrincipal j rows a b y).re = err y a b) ∧
      ForcingJet J δ O_room O_room err total := by
  intro e L O_room δ row carrier carrier₀ kU kV kZ rows proj price strain total hident
  have hO_cb : O_room ⊆ closedBall c (2 * (bχ : ℝ)) := ball_subset_closedBall
  have hO_win : O_room ⊆ P.window := hO_cb.trans hballWin
  have hc_cb : c ∈ closedBall c (2 * (bχ : ℝ)) := mem_closedBall_self (mul_nonneg (by norm_num) bχ.property.le)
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
    have hδw' : (δ : ℝ) / (w : ℝ) ≤ 1 := (div_le_one w.property).mpr hδw
    simpa only [max_eq_left hδw', one_pow, one_mul] using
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
  -- 2. Model jet directly on `carrier₀ = doubleVisitPhase u c ξ`
  let η_pos : Pos := ⟨(u : ℝ) ^ 2, sq_pos_of_pos u.property⟩
  have hprice_phase : (max 1 ‖(2 : ℝ) • ξ‖) ^ J ≤ (max 1 (2 * cap)) ^ J := by
    apply pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
    apply max_le_max le_rfl
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left bounded (by norm_num)
  have hhigh : ‖Complex.ofRealCLM‖ * (max 1 ‖(2 : ℝ) • ξ‖) ^ J +
      (2 : ℝ) ^ J * (max 1 ‖(2 : ℝ) • ξ‖) ^ J * ‖Complex.I‖ ≤ ownerPhaseBudget J cap := by
    unfold ownerPhaseBudget
    exact add_le_add (mul_le_mul_of_nonneg_left hprice_phase (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprice_phase (by positivity)) (norm_nonneg _))
  have hmodel : ForcingJet J η_pos O_room O_room carrier₀ (ownerPhaseBudget J cap) := by
    have hclock : ((2 : ℤ) : ℝ) * (η_pos : ℝ) = 2 * (u : ℝ) ^ 2 := by norm_num [η_pos]
    exact (ForcingJet.harmonic_affine_carrier () 2 (by norm_num)
      (fun _ : Unit ↦ fun y ↦ ξ (y - c)) (fun _ ↦ (u : ℝ) ^ 2)
      J η_pos hclock ξ c (Ω := O_room) (Z := O_room)
      (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
      (fun _ _ ↦ Filter.EventuallyEq.rfl)).increase hhigh
  have hprice0 : 0 ≤ price := by
    unfold price ownerResidualPrice registeredTerminalStrainPrice
    have hpb0 : 0 ≤ ownerPhaseBudget J cap := by
      have hm0 : 0 ≤ max 1 (2 * cap) := zero_le_one.trans (le_max_left _ _)
      unfold ownerPhaseBudget; positivity
    positivity
  -- 3. Real strain readout via `registered_terminal_real_strain`
  obtain ⟨htot0, err, herrSm, herrDef, _, herrJet⟩ :=
    registered_terminal_real_strain j e site.σ site.reference V_mode.realField V_mode.imagField
      (O := O_room) isOpen_ball rows carrier (J := J) d hprice0 hlastJet.budget.2.1 (by
        intro a b v
        refine registered_terminal_retuned_jet hJm isOpen_ball c d u hd1 hi hpulse proj v dst
          carrier₀ carrier₀ _ gate hkept (fun _ _ ↦ rfl) hlastJet ?_ hmodel (htest v)
        intro y hy q hq
        have hread := hident y hy a b
        rw [stress] at hread
        exact hread q hq)
  exact ⟨htot0, err, herrSm, herrDef, herrJet⟩

omit [DecidableEq idx] [Fintype Cut] [DecidableEq Cut] in
/-- **Delayed Placement + Ball Retune (`delayed_placement_to_ownerStrainError_on_ball`)**:
Combines `P.registered_actual_delayed_terminal_placement` + `delayed_terminal_last_remainder_jet` +
`owner_retuned_strain_on_ball` on `O_room := ball c (2 * bχ)` and `room := e.symm '' closedBall c bχ`
for ANY mask `ψ : X → ℝ`, using `carrier₀ := doubleVisitPhase u c ξ` and rotated rows `(R_rot, I_rot)`! -/
theorem delayed_placement_to_ownerStrainError_on_ball
    {stage depth : ℕ}
    {Host : Type*} {law : Host → ∀ k, MeasureTheory.Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : X}
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (site : MixedPhysicalSite Key idx n M) (par : PhysicalFeedbackParameters n stage)
    (hdepth : 1 ≤ depth) (o : idx)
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
    (U V Z : MixedPhysicalWeight Key n M) (i : Fin 3)
    (ψ : X → ℝ) (k : ℤ) (hi : k ≤ 4) (d u : Pos)
    (hd1 : (d : ℝ) ≤ 1) (hδw : (d : ℝ) ^ 2 ≤ (w : ℝ))
    (hpulse : (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2)
    (β : Fin 2 → StrongDual ℝ X)
    (gate : ℕ → X → ℝ)
    (hgateReg : ∀ m, ContDiff ℝ ∞ (gate m))
    (hgateComp : ∀ m, HasCompactSupport (gate m))
    (hgateHeld : ∀ m, tsupport (gate m) ⊆ P.window ∩ (site.chart o).target)
    (hψFlat : ∀ m, ∀ y ∈ tsupport ψ, gate m y = 1)
    (hgateNested : ∀ m, ∀ y ∈ tsupport (gate m), gate (m + 1) y = 1)
    (R_rot I_rot : X → StrongDual ℝ S₀)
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
    let carrier₀ := doubleVisitPhase u c ξ
    let kU := U.carriers (L.phase o) (L.wavelength o)
    let kV := V.carriers (L.phase o) (L.wavelength o)
    let kZ := Z.carriers (L.phase o) (L.wavelength o)
    let rows := quarticFoldedSourceRows j kU kV kZ e e row i ψ
    let rotRow := fun y v ↦ (R_rot y v : ℂ) + Complex.I * (I_rot y v : ℂ)
    let G_map := site.reference ∘ (e.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n))
    let cov := fun m ↦ ordinaryReturnCovectors c u β carrier₀ (A m) (B m) (a m) (b m)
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
    ContDiffOn ℝ ∞ R_rot (P.window ∩ e.target) →
    ContDiffOn ℝ ∞ I_rot (P.window ∩ e.target) →
    (∀ y, ψ y = 0 → R_rot y = 0 ∧ I_rot y = 0) →
    (∀ y ∈ O_room, ∀ v : S₀,
      carrier₀ y * rotRow y v = carrier y * ((rows.1 y v : ℂ) + Complex.I * (rows.2 y v : ℂ))) →
    seed = ∑ m ∈ Finset.range (depth + 1), inc m →
    balance 0 = 0 →
    (∀ y (q : (N₁.row c).ker), seed y q = rotRow (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) / 2) →
    (∀ y, ψ (c + (u : ℝ) • y) = 0 → ∀ m : Fin (depth + 1 + 1), pref m y = 0) →
    (∀ m : Fin (depth + 1),
      tsupport (balance m.succ : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆
        (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport (gate m.val)) →
    (∀ m : Fin (depth + 1), ∀ y (q : (N₁.row c).ker),
      hom m (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) =
        carrier₀ (c + (u : ℝ) • y) *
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
          (P.window ∩ e.target) (gate m.val) (cov m) carrier₀
          (first R_rot m) (first I_rot m) (U_edge m) (V_edge m)) ∧
      tsupport (∑ m, U_edge m) ⊆ e.symm '' tsupport (gate depth) ∧
      tsupport (∑ m, V_edge m) ⊆ e.symm '' tsupport (gate depth) ∧
      ContMDiff IM IY ∞ (∑ m, U_edge m) ∧
      ContMDiff IM IY ∞ (∑ m, V_edge m) ∧
      ∃ err : X → ChartForm X,
        (∀ y ∈ O_room, ∀ v₁ v₂ : X,
          quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference (∑ m, U_edge m)) y -
            (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = err y v₁ v₂) ∧
        ForcingJet J δ O_room (e '' room) err total := by
  intro e L O_room room δ row carrier carrier₀ kU kV kZ rows rotRow G_map str cov
    proj hom pref rect unit γ price total
    hgeoRef hRrotSm hIrotSm hrotZero hrotEq hseedSum hbal0 hseedEq hprefZero hbalOut hlink hinject hvisit htail₁ htail₂
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hσ_ne : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have hcenterWin : c ∈ P.window := hballWin (mem_closedBall_self (mul_nonneg (by norm_num) bχ.property.le))
  have hmetConst : ∀ y ∈ P.window ∩ e.target, N₁.metric y = N₁.metric c := fun y _ ↦ by rw [metricEq]
  have hcar₀Sm : ContDiffOn ℝ ∞ carrier₀ (P.window ∩ e.target) := by
    let η_pos : Pos := ⟨(u : ℝ) ^ 2, sq_pos_of_pos u.property⟩
    have hclock : ((2 : ℤ) : ℝ) * (η_pos : ℝ) = 2 * (u : ℝ) ^ 2 := by norm_num [η_pos]
    exact (ForcingJet.harmonic_affine_carrier () 2 (by norm_num)
      (fun _ : Unit ↦ fun y ↦ ξ (y - c)) (fun _ ↦ (u : ℝ) ^ 2)
      0 η_pos hclock ξ c (Ω := P.window ∩ e.target) (Z := P.window ∩ e.target)
      (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
      (fun _ _ ↦ Filter.EventuallyEq.rfl)).smooth
  have hoff0 : ∀ y ∈ P.window ∩ e.target, y ∉ tsupport (gate 0) → R_rot y = 0 ∧ I_rot y = 0 := by
    intro y _ hout
    have hmz : ψ y = 0 := by
      by_contra hne
      exact hout (subset_tsupport (gate 0) ((hψFlat 0 y (subset_tsupport _ hne)).trans_ne one_ne_zero))
    exact hrotZero y hmz
  have hstart : balance 0 = pref 0 := hbal0.trans (registered_delayed_prefix_zero inc).symm
  obtain ⟨U_edge, V_edge, hUsm, hVsm, hUsupp, hVsupp, hreps, hUsumSupp, hVsumSupp,
      hUsumSm, hVsumSm, hstrainId⟩ :=
    P.registered_actual_delayed_terminal_placement (depth := depth) c hcenterWin u β he
      site.smooth hσ_ne gate hgateReg hgateComp hgateHeld
      (fun m _ ↦ hgateNested m) seed balance pref hstart A B a b carrier₀ R_rot I_rot
      hmetConst hgeoRef hcar₀Sm hRrotSm hIrotSm hoff0 hseedEq hlink
  have hfoot : ∀ y, ψ (c + (u : ℝ) • y) = 0 →
      seed y = 0 ∧ ∀ m : Fin (depth + 1 + 1), pref m y = 0 := by
    intro y hy
    refine ⟨?_, hprefZero y hy⟩
    ext q
    rw [hseedEq y q]
    obtain ⟨h1, h2⟩ := hrotZero (c + (u : ℝ) • y) hy
    dsimp only [rotRow]; rw [h1, h2]; simp
  obtain ⟨_, hkept, hlastJet⟩ :=
    delayed_terminal_last_remainder_jet (V := (N₁.row c).ker) par hdepth cost feed nc nf
      grid N_ord G_ord m_ord hmG site.positive site.small c u ψ gate
      hψFlat (fun m _ ↦ hgateNested m) tests seed inc balance hseedSum hbal0 hfoot hbalOut
      hinject hvisit htail₁ htail₂
  let V_mode : QuarticModeField n M := ⟨∑ m, U_edge m, ∑ m, V_edge m, hUsumSm⟩
  have hO_P : O_room ⊆ P.window ∩ e.target :=
    ball_subset_closedBall.trans (subset_inter hballWin hballTgt)
  have hident : ∀ y ∈ O_room, ∀ a₁ b₁ : X,
      let v := N₁.stress.symm (symmetricSquareProduct X a₁ b₁)
      ∀ q : (N₁.row c).ker, proj y q.val = proj y v →
        (quarticPacketComponent e a₁ b₁ (linearStrain (I := IM) site.σ site.reference V_mode.realField) y : ℂ) +
          Complex.I * (quarticPacketComponent e a₁ b₁ (linearStrain (I := IM) site.σ site.reference V_mode.imagField) y : ℂ) -
          carrier y * ((rows.1 y v : ℂ) + Complex.I * (rows.2 y v : ℂ)) =
          -(2 * (carrier₀ y * registeredDelayedRemainder seed balance pref (Fin.last (depth + 1))
            ((u : ℝ)⁻¹ • (y - c)) q)) := by
    intro y hy a₁ b₁ v q hq
    have hread := hstrainId y (hO_P hy) a₁ b₁ q hq
    have hre := hrotEq y hy v
    rw [← hre]
    simpa only [V_mode, rotRow, registeredDelayedRemainder, add_apply, sub_apply] using hread
  obtain ⟨_, err, _, hdef, herrJet⟩ :=
    owner_retuned_strain_on_ball j site o P metricEq stress paid J order w fitW c bχ
      hballWin hballTgt hprojSmall phase wave key ξ bounded U V Z i ψ k hi d u
      hd1 hδw hpulse (gate (depth + 1)) m_ord hJm
      (registeredDelayedRemainder seed balance pref (Fin.last (depth + 1)))
      ((2 * unit (depth + 1) + B_tail₁ + B_tail₂) * site.amplitude ^ γ) hkept hlastJet V_mode hident
  have hroom_in_O : e '' room ⊆ O_room := by
    rintro _ ⟨pt, ⟨x, hx, rfl⟩, rfl⟩
    have hx_cb2 : x ∈ closedBall c (2 * (bχ : ℝ)) :=
      mem_closedBall.mpr ((mem_closedBall.mp hx).trans (by linarith [bχ.property]))
    rw [e.right_inv (hballTgt hx_cb2)]
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith [bχ.property]))
  have herrRoom : ForcingJet J δ O_room (e '' room) err total := by
    have hdd : (δ : ℝ) / (d : ℝ) ^ 2 = 1 := div_self (sq_pos_of_pos d.property).ne'
    simpa only [hdd, max_self, one_pow, one_mul] using
      herrJet.change_width (v := δ) le_rfl Subset.rfl hroom_in_O
  exact ⟨U_edge, V_edge, hUsm, hVsm, hUsupp, hVsupp, hreps, hUsumSupp, hVsumSupp,
    hUsumSm, hVsumSm, err, hdef, herrRoom⟩

omit [T2Space M] [CompactSpace M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- **Zero Extension of Ball Strain Error to `e.target`**:
Since BOTH `U` and `ψ` vanish outside `room = e.symm '' closedBall c bχ ⊂ O_room = ball c (2 * bχ)`,
extending `err` by `0` outside `O_room` yields a globally `ContDiffOn ℝ ∞` error on `e.target`
with the EXACT same `ForcingJet J δ` budget, allowing trivial `Finset` summation for Stage-2 Band-1
`d₁`-sub-partitions! -/
private theorem extend_ball_strain_error_to_target
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (o : idx) (key : Key) (k : ℤ)
    (U V Z : MixedPhysicalWeight Key n M) (i : Fin 3)
    (ψ : X → ℝ) (c : X) (bχ δ : Pos) (J : ℕ) (E_err : ℝ)
    (hballTgt : closedBall c (2 * (bχ : ℝ)) ⊆ (site.chart o).target)
    (hψSupp : tsupport ψ ⊆ closedBall c (bχ : ℝ))
    (U_fld : M → Y) (hUsm : ContMDiff IM IY ∞ U_fld)
    (hUsupp : tsupport U_fld ⊆ (site.chart o).symm '' closedBall c (bχ : ℝ))
    (err : X → ChartForm X)
    (hdef : ∀ y ∈ ball c (2 * (bχ : ℝ)), ∀ v₁ v₂ : X,
      let e := site.chart o
      let L := site.withMaterialPhases phase wave
      let row := Finsupp.single key k
      let carrier := materialIntegerPhase row (L.phase o) (L.wavelength o)
      let rows := quarticFoldedSourceRows j
        (U.carriers (L.phase o) (L.wavelength o))
        (V.carriers (L.phase o) (L.wavelength o))
        (Z.carriers (L.phase o) (L.wavelength o)) e e row i ψ
      quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference U_fld) y -
        (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = err y v₁ v₂)
    (hjet : ForcingJet J δ (ball c (2 * (bχ : ℝ)))
      ((site.chart o) '' ((site.chart o).symm '' closedBall c (bχ : ℝ))) err E_err) :
    let e := site.chart o
    let L := site.withMaterialPhases phase wave
    let row := Finsupp.single key k
    let carrier := materialIntegerPhase row (L.phase o) (L.wavelength o)
    let rows := quarticFoldedSourceRows j
      (U.carriers (L.phase o) (L.wavelength o))
      (V.carriers (L.phase o) (L.wavelength o))
      (Z.carriers (L.phase o) (L.wavelength o)) e e row i ψ
    ∃ err_ext : X → ChartForm X,
      (∀ y ∈ e.target, ∀ v₁ v₂ : X,
        quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference U_fld) y -
          (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = err_ext y v₁ v₂) ∧
      ForcingJet J δ e.target e.target err_ext E_err := by
  intro e L row carrier rows
  let O_room := ball c (2 * (bχ : ℝ))
  let K_ball := closedBall c (bχ : ℝ)
  let err_ext : X → ChartForm X := fun y ↦ if y ∈ O_room then err y else 0
  have hcb1_tgt : K_ball ⊆ e.target :=
    (closedBall_subset_closedBall (by linarith [bχ.property])).trans hballTgt
  have himg_eq : e '' (e.symm '' K_ball) = K_ball := by
    ext y; constructor
    · rintro ⟨pt, ⟨x, hx, rfl⟩, rfl⟩; rwa [e.right_inv (hcb1_tgt hx)]
    · intro hy; exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.right_inv (hcb1_tgt hy)⟩
  have hvan_off (y : X) (hyTgt : y ∈ e.target) (hout : y ∉ K_ball) (v₁ v₂ : X) :
      quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference U_fld) y -
        (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = 0 := by
    have houtU : e.symm y ∉ tsupport U_fld := by
      intro hmem
      obtain ⟨x, hx, heq⟩ := hUsupp hmem
      have hyx : y = x := by
        have := congrArg e heq
        rw [e.right_inv (hcb1_tgt hx), e.right_inv hyTgt] at this
        exact this.symm
      exact hout (hyx ▸ hx)
    have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hout (hψSupp hm)
    have hlin0 : quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference U_fld) y = 0 := by
      have hpath : deriv (fun t : ℝ ↦ quarticPacketComponent e v₁ v₂
          (inducedMetric (I := IM) (fun x ↦ site.reference x + t • U_fld x)) y) 0 = 0 :=
        quarticMetricPath_off_support site.reference U_fld (e.symm y) houtU
          (inverseChartTangent e y v₁) (inverseChartTangent e y v₂)
      have hdrv := deriv_actual_metric_path site.reference U_fld site.smooth hUsm
        (e.symm y) (inverseChartTangent e y v₁) (inverseChartTangent e y v₂)
      change site.σ⁻¹ * metricCrossTerm (I := IM) site.reference U_fld (e.symm y)
        (inverseChartTangent e y v₁) (inverseChartTangent e y v₂) = 0
      rw [← hdrv]; change site.σ⁻¹ * deriv (fun t : ℝ ↦ quarticPacketComponent e v₁ v₂
        (inducedMetric (I := IM) (fun x ↦ site.reference x + t • U_fld x)) y) 0 = 0
      rw [hpath, mul_zero]
    have hpr0 : integerReturnPrincipal j rows v₁ v₂ y = 0 := by
      simp [integerReturnPrincipal, rows, quarticFoldedSourceRows, hψ0]
    rw [hlin0, hpr0, mul_zero, Complex.zero_re, sub_zero]
  have herr_zero_off (y : X) (hyTgt : y ∈ e.target) (hout : y ∉ K_ball) : err_ext y = 0 := by
    dsimp only [err_ext]
    split_ifs with hmem
    · ext v₁ v₂
      rw [← hdef y hmem v₁ v₂]
      exact hvan_off y hyTgt hout v₁ v₂
    · rfl
  have hdef_ext (y : X) (hy : y ∈ e.target) (v₁ v₂ : X) :
      quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference U_fld) y -
        (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = err_ext y v₁ v₂ := by
    by_cases hmem : y ∈ O_room
    · simp only [err_ext, hmem, ↓reduceIte]; exact hdef y hmem v₁ v₂
    · have hout : y ∉ K_ball := fun hk ↦
        hmem (mem_ball.mpr ((mem_closedBall.mp hk).trans_lt (by linarith [bχ.property])))
      rw [herr_zero_off y hy hout, hvan_off y hy hout v₁ v₂]; rfl
  have hsm_ext : ContDiffOn ℝ ∞ err_ext e.target := by
    intro y hy
    by_cases hmem : y ∈ O_room
    · have hev : err_ext =ᶠ[𝓝 y] err := by
        filter_upwards [isOpen_ball.mem_nhds hmem] with z hz
        simp only [err_ext, O_room, hz, ↓reduceIte]
      exact ((hjet.smooth.contDiffAt (isOpen_ball.mem_nhds hmem)).congr_of_eventuallyEq hev).contDiffWithinAt
    · have hout : y ∉ K_ball := fun hk ↦
        hmem (mem_ball.mpr ((mem_closedBall.mp hk).trans_lt (by linarith [bχ.property])))
      have hev : err_ext =ᶠ[𝓝 y] (0 : X → ChartForm X) := by
        filter_upwards [(e.open_target.inter isClosed_closedBall.isOpen_compl).mem_nhds ⟨hy, hout⟩] with z hz
        exact herr_zero_off z hz.1 hz.2
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hjet_ext : ForcingJet J δ e.target e.target err_ext E_err := by
    refine ⟨hsm_ext, hsm_ext.of_le (by simp), hjet.budget.2.1, ?_⟩
    intro l hl y hy
    by_cases hk : y ∈ K_ball
    · have hmem : y ∈ O_room := mem_ball.mpr ((mem_closedBall.mp hk).trans_lt (by linarith [bχ.property]))
      have hev : err_ext =ᶠ[𝓝 y] err := by
        filter_upwards [isOpen_ball.mem_nhds hmem] with z hz
        simp only [err_ext, O_room, hz, ↓reduceIte]
      rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds]
      exact hjet.budget.2.2 l hl y (himg_eq.symm ▸ hk)
    · have hev : err_ext =ᶠ[𝓝 y] (0 : X → ChartForm X) := by
        filter_upwards [(e.open_target.inter isClosed_closedBall.isOpen_compl).mem_nhds ⟨hy, hk⟩] with z hz
        exact herr_zero_off z hz.1 hz.2
      rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds, norm_iteratedFDeriv_zero_fun, mul_zero]
      exact hjet.budget.2.1
  exact ⟨err_ext, hdef_ext, hjet_ext⟩

/-! ### 4.4 Regime C (`RawDrivenOwnerSolve`, `EnlargedDrivenSlotSolve`) & Option B Instantiation (`i : Fin 3`) -/

/-- **Regime C Structure (`RawDrivenOwnerSolve`)**:
Option B (`ρ = h ^ par.β`, enlarged cell ball radius `R_harm * mesh * h ^ (-par.β)`,
arbitrary `grade_hi` slow envelope order) with TRUE ZERO-`u` raw folded source scaling `/ (u : ℝ)^3`:
- Cancels identically in `EnlargedHistoryHarmonicReceipts` and `EnlargedBand0HighOrderHarmonicReceipts`!
- Matches `quarticModeBill` at all stages `i : Fin 3` via `enlarged_raw_movement_bill_of_margin`!
- Guarantees `tsupport posMode ⊆ room ⊆ win₀ (cell a)` with ZERO `localSourceSet` / `hloc`! -/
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
    (R_harm : ℝ≥0) (grade_hi : ℕ)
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
  roomInOrigin : ∀ y ∈ room, y ∈ (site.chart (G.origin (mixedGridCell G.labels a))).source
  roomInBall :
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
    ∀ y ∈ room,
      site.chart (G.origin (mixedGridCell G.labels a)) y ∈
        closedBall (nativeGridCenter (origin (G.origin (mixedGridCell G.labels a))) mesh
          (cellIdx (mixedGridCell G.labels a)))
          ((R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-par.β))
  affinePhase : ∀ x ∈ domain,
    (site.withMaterialPhases phase wave).phase owner key x = ξ (x - center)
  posMode : QuarticModeField n M
  imagSmooth : ContMDiff IM IY ∞ posMode.imagField
  modeSupp : tsupport posMode.realField ∪ tsupport posMode.imagField ⊆ room
  slowEnvelope :
    let depth := nativeGridFeedbackDepth n r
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
    SlowPair (grade_hi + 2) u center ξ domain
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
    {R_harm : ℝ≥0} {grade_hi : ℕ} {freq K_slow C_err : ℝ≥0} {γ_err : ℝ} {a : Fin G.count}
    (S₁ : RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx R_harm grade_hi freq K_slow C_err γ_err a) : QuarticModeField n M :=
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
    {R_harm : ℝ≥0} {grade_hi : ℕ} {freq K_slow C_err : ℝ≥0} {γ_err : ℝ} {a : Fin G.count}
    (S₁ : RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx R_harm grade_hi freq K_slow C_err γ_err a) :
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

omit [Fintype Cut] [DecidableEq Cut] in
/-- **Core Option B Single-Piece Solver (`raw_driven_subpiece_of_room_and_mask_source`)**:
Solves ANY single-letter mask piece `ψ : X → ℝ` with `tsupport ψ ⊆ closedBall c (R_seed * d)`
using:
- Option B `c`-centered nested gates (`ρ = h ^ par.β`, `M_ann = max 1 (historyProfileMoments par)`,
  `β_seed = 0` — ZERO `hres` and ZERO `toLattice`!),
- Alignment 3 local `Set.EqOn` phase agreement on `e.symm '' closedBall c (w / 2)` with arbitrary
  phase anchor `c_ph` (handles BOTH Band-0 `rim.affine` and Band-1 `wideGaussianLocalPhase`!),
- Arbitrary slow-envelope order `grade_hi ≥ grade₀` (ZERO `J₂`-growth in `h`-exponent!),
- Globally `e.target`-extended strain error `err_ext` (enabling trivial `Finset` summation for
  Stage-2 Band-1 `d₁`-sub-partitions!). -/
theorem raw_driven_subpiece_of_room_and_mask_source
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (s_scale : Pos) (r m₀ : ℕ) (i : Fin 3)
    (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (R_seed : ℝ) (hRseed1 : 1 ≤ R_seed)
    (grade_hi : ℕ) (hgrade_ge : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i ≤ grade_hi)
    (floor cap_ang B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ B_gram B_comp B_left C_row : ℝ)
    (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left)
    (hCrow0 : 0 ≤ C_row) :
    let depthG := nativeGridFeedbackDepth n r
    let depth := 2 * depthG + 1
    let grade₀ := quarticFeedbackBase m₀ depthG i
    let G_ord := grade_hi + 3
    let dbl := exists_slot_double_rows_rectangle.{uM, uHost} (n := n) (M := M)
      (qFrame := criticalDim n - n) (Vg := S₀) floor cap_ang hfloor hcap_ang
    let grid := dbl.choose
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis atlas win r m₀ rawRates costBook
    let M_ann := max 1 (historyProfileMoments par)
    let N_ord := max 7 M_ann
    let hgrade := fun m : ℕ ↦ registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord (depth + 1 - m)
    let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let prices := costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depthG rates prices (nativeGridCountRate idx n)
    let src := (book.1 i).positiveRate
    let γ_err := registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
      (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ)
    let L₂ := (rect ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.snd
    ∃ (K_slow C_err : ℝ≥0) (entryCap : Pos),
      ∀ (site : MixedPhysicalSite Key idx n M)
        (hatlas : site.atlas = atlas) (hwin : site.window = win.window)
        (hscale : site.scale = s_scale) (hexp16 : site.exponent ≤ 1 / 16)
        (henter : site.amplitude ≤ (entryCap : ℝ))
        (rim : MaterialPhaseCollar site.atlas site.window)
        (phase : Key → M → ℝ) (wave : Key → ℝ)
        (U V Z : MixedPhysicalWeight Key n M)
        (o : idx) (key : Key) (k : ℤ) (hk_pos : 0 < k) (hk_le : k ≤ 4)
        (x_exp : ℝ)
        (hband : x_exp = blockExponent r ∨ x_exp = blockExponent r + 2 * par.β)
        (hwave : wave key = (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
        (hdelta : site.δ ≤ (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
        {Host : Type uHost} {law : Host → ∀ l, MeasureTheory.Measure (NativeMarkSource 96 l)}
        {body : Host → ∀ l, Set (NativeMarkSource 96 l)} {yc : X}
        {N₁ : NormalMeanChart S₀ (criticalDim n - n) site.reference (site.chart o) site.σ}
        (P : MaterialHaarRoom law body N₁ yc)
        (metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (stress : N₁.stress = j)
        (j_slot : Fin P.count) (c c_ph : X) (hc : c ∈ P.window)
        (t : body (P.sheet j_slot) (P.arity j_slot))
        (cond : SlotInverseConditioning P j_slot c hc t (site.amplitude ^ par.η) floor cap_ang B_gram B_comp B_left)
        (hfreq : ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ (freq : ℝ))
        (hbeta : ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ)
        {ord : ℕ} {t_row R₀ R_B F₀ E₀ : ℝ}
        (hord : hgrade 0 + 1 ≤ ord)
        (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
        (w : Pos) (fitW : (w : ℝ) ≤ 2 * t_row)
        (scaleW : (w : ℝ) = 33 * site.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) / 128)
        (registered : Set.EqOn (phase key)
          (rim.affine site.center site.scale o
            ((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val))
            (-((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) c_ph))).phase
          ((site.chart o).symm '' closedBall c ((w : ℝ) / 2)))
        (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
          N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
          (P.window ∩ (site.chart o).target) (P.window ∩ (site.chart o).target) w 1 ord cG G₀ R₀ R_B F₀ E₀)
        (hballP : closedBall c ((w : ℝ) / 2) ⊆ P.window ∩ (site.chart o).target)
        (hballWin : (site.chart o).symm '' closedBall c ((w : ℝ) / 2) ⊆ site.window o)
        (hballRim : (site.chart o).symm '' closedBall c ((w : ℝ) / 2) ⊆ rim.body o)
        (ψ : X → ℝ)
        (hψBall : tsupport ψ ⊆ closedBall c (R_seed * Real.sqrt (site.amplitude ^ x_exp))),
        let e := site.chart o
        let L := site.withMaterialPhases phase wave
        let d : Pos := ⟨Real.sqrt (site.amplitude ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let row := Finsupp.single key k
        let carrier := materialIntegerPhase row (L.phase o) (L.wavelength o)
        let kU := U.carriers (L.phase o) (L.wavelength o)
        let kV := V.carriers (L.phase o) (L.wavelength o)
        let kZ := Z.carriers (L.phase o) (L.wavelength o)
        let rows := quarticFoldedSourceRows j kU kV kZ e e row i ψ
        let src_val := src.value site.amplitude site.δ (par.β + par.η) i.val
        let ξ := (P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)
        ForcingJet L₂ d (P.window ∩ e.target) (tsupport ψ) rows.1 (C_row * src_val) →
        ForcingJet L₂ d (P.window ∩ e.target) (tsupport ψ) rows.2 (C_row * src_val) →
        ∃ (u bχ : Pos) (posMode : QuarticModeField n M) (err_ext : X → ChartForm X),
          let O_room := ball c (2 * (bχ : ℝ))
          let sample := closedBall c (bχ : ℝ)
          let room := e.symm '' sample
          (d : ℝ) ≤ 1 ∧ (u : ℝ) ≤ 1 ∧
          (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 ∧
          site.δ ≤ 2 * (u : ℝ) ^ 2 ∧
          2 * (bχ : ℝ) < (w : ℝ) / 2 ∧
          (bχ : ℝ) ≤ 16 * R_seed * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β) ∧
          sample ⊆ O_room ∧
          O_room ⊆ e.target ∧
          e.symm '' O_room ⊆ site.window o ∧
          IsCompact room ∧
          e.symm '' tsupport ψ ⊆ room ∧
          (∀ x ∈ O_room, L.phase o key x = ξ (x - c_ph)) ∧
          ContMDiff IM IY ∞ posMode.imagField ∧
          tsupport posMode.realField ∪ tsupport posMode.imagField ⊆ room ∧
          SlowPair (grade_hi + 2) u c_ph ξ O_room
            (posMode.realField ∘ (e.symm : X → M))
            (posMode.imagField ∘ (e.symm : X → M))
            ((K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3) ∧
          (∀ y ∈ e.target, ∀ v₁ v₂ : X,
            quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference posMode.realField) y -
              (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = err_ext y v₁ v₂) ∧
          ForcingJet grade₀ ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.property⟩ e.target e.target err_ext
            ((C_err : ℝ) * site.amplitude ^ γ_err) := by
  intro depthG depth grade₀ G_ord dbl grid par M_ann N_ord hgrade rect rates prices book src γ_err L₂
  have hdepthG1 : 1 ≤ depthG := nativeGridFeedbackDepth_ge_one n r
  have hdepth2 : 2 ≤ depth := by dsimp only [depth]; omega
  have hG1 : 1 ≤ G_ord := by dsimp only [G_ord]; omega
  have hN7 : 7 ≤ N_ord := le_max_left 7 M_ann
  have hMN : M_ann ≤ N_ord := le_max_right 7 M_ann
  obtain ⟨Cχ, hCχ1, hCχ_gate⟩ := prestate_nested_gate_jet_price n depth hgrade
  have hCχ0 : 0 ≤ Cχ := zero_le_one.trans hCχ1
  let C_ratio : ℝ := 128 * Real.sqrt 2 / 33
  have hCrat0 : 0 ≤ C_ratio := by positivity
  have hcs_pos : 0 < (s_scale : ℝ) ^ 2 * cG := mul_pos (sq_pos_of_pos s_scale.property) hcG
  have hGs_nn : 0 ≤ (s_scale : ℝ) * G₀ := mul_nonneg s_scale.property.le hG₀
  obtain ⟨cost_d, feed_d, C_prof_max, hnc, hnf, hCpmax0, hiter⟩ :=
    exists_finite_delayed_hermite_iteration.{uM, uHost, 0} (M := M)
      j r depth N_ord M_ann G_ord hdepth2 hN7 hMN hG1 floor cap_ang B_row I_row (freq : ℝ) Bβ
      ((s_scale : ℝ) ^ 2 * cG) ((s_scale : ℝ) * G₀) Cχ B_gram B_comp B_left R_seed C_ratio
      hfloor hcap_ang hB0 hI0 (NNReal.coe_nonneg freq) hβ0 hcs_pos hGs_nn hCχ0 hBg0 hBc0 hBl0 hRseed1 hCrat0
  -- Factor `2` from `forcingJet_rotate_real_imag` (phase anchor `c_ph → c`) and `(√2)^L₂` from `u ≤ √2 * d`
  let C_row_u : ℝ := 2 * ((Real.sqrt 2) ^ L₂ * C_row)
  have hCrow_u0 : 0 ≤ C_row_u := by positivity
  let feed_eff : Fin (depth + 1) → ℝ := fun m ↦ feed_d m * (C_prof_max * C_row_u)
  have hnf_eff : ∀ m, 0 ≤ feed_eff m := fun m ↦ mul_nonneg (hnf m) (mul_nonneg hCpmax0 hCrow_u0)
  let unit_d := registeredTerminalDrive cost_d feed_d
  let K_slow_raw : ℝ :=
    registeredFineSlowLiftPrice j (criticalDim n - n) (grade_hi + 3) cG G₀ Cχ (freq : ℝ) Bβ B_row I_row *
        (∑ m : Fin (depth + 1), (registeredTerminalDrive cost_d feed_eff m.val + feed_eff m)) +
      forcedNormalLiftPrice (criticalDim n - n) (grade_hi + 3) B_row I_row * C_row_u
  -- Factor `2` from `slowPair_shift_center` (shifting SlowPair center `c → c_ph`)
  let K_slow : ℝ≥0 := (max 0 (2 * K_slow_raw)).toNNReal
  let C_err : ℝ≥0 :=
    (max 0 (registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
      (2 * unit_d (depth + 1) * C_row_u * (src.coefficient : ℝ)))).toNNReal
  let entryCap : Pos := prestateOptionBBallRoomEntry n R_seed hRseed1 r grade₀ B_row I_row
  refine ⟨K_slow, C_err, entryCap, ?_⟩
  intro site hatlas hwin hscale hexp16 henter rim phase wave U V Z
    o key k hk_pos hk_le x_exp hband hwave hdelta Host law body yc N₁ P metricEq stress
    j_slot c c_ph hc t cond hfreq hbeta ord t_row R₀ R_B F₀ E₀ hord paid w fitW scaleW registered
    geo hballP hballWin hballRim ψ hψBall
    e L d row carrier kU kV kZ rows src_val ξ hRjet_d hIjet_d
  -- 1. Option B clock `u`, gate scale `bχ`, annulus `R_ann`, and nested gates `gate`
  obtain ⟨u, bχ, R_ann, gate, hpulse, hd2_le_2u2, _, _, hu_le_s2d, hd1, hu1, hw1,
      hd2_le_w, hubχ, huw, h2bχ_lt_w2, hbχ_le_mesh, hu_over_w, hu_over_Rann_pow, hprojSmall,
      hgateReg, hgateComp, hgateSupp, hgateNested, hgateAnn, hplateau, hgateJet⟩ :=
    slot_nested_gates_and_clock (depth := depth) site par R_seed hRseed1 grade₀ B_row I_row hgrade hCχ_gate
      hband c k hk_pos hk_le w scaleW henter
  let O_room : Set X := ball c (2 * (bχ : ℝ))
  let sample : Set X := closedBall c (bχ : ℝ)
  let room : Set M := e.symm '' sample
  have hcb2_sub_w2 : closedBall c (2 * (bχ : ℝ)) ⊆ closedBall c ((w : ℝ) / 2) :=
    closedBall_subset_closedBall h2bχ_lt_w2.le
  have hcb1_sub_cb2 : sample ⊆ closedBall c (2 * (bχ : ℝ)) :=
    closedBall_subset_closedBall (by linarith [bχ.property])
  have hcb2_P : closedBall c (2 * (bχ : ℝ)) ⊆ P.window ∩ e.target := hcb2_sub_w2.trans hballP
  have hcb2_win : closedBall c (2 * (bχ : ℝ)) ⊆ P.window := hcb2_P.trans inter_subset_left
  have hcb2_tgt : closedBall c (2 * (bχ : ℝ)) ⊆ e.target := hcb2_P.trans inter_subset_right
  have hO_cb2 : O_room ⊆ closedBall c (2 * (bχ : ℝ)) := ball_subset_closedBall
  have hO_P : O_room ⊆ P.window ∩ e.target := hO_cb2.trans hcb2_P
  have hO_tgt : O_room ⊆ e.target := hO_cb2.trans hcb2_tgt
  have hO_winM : e.symm '' O_room ⊆ site.window o :=
    (Set.image_mono (hO_cb2.trans hcb2_sub_w2)).trans hballWin
  have hsample_O : sample ⊆ O_room :=
    fun x hx ↦ mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith [bχ.property]))
  have hcompRoom : IsCompact room :=
    (isCompact_closedBall c (bχ : ℝ)).image_of_continuousOn
      (e.continuousOn_symm.mono (hcb1_sub_cb2.trans hcb2_tgt))
  have hgate_cb2 (m : ℕ) : tsupport (gate m) ⊆ closedBall c (2 * (bχ : ℝ)) :=
    (hgateSupp m).trans hcb1_sub_cb2
  have hgate_held (m : ℕ) : tsupport (gate m) ⊆ P.window ∩ e.target :=
    (hgate_cb2 m).trans hcb2_P
  have hgate_room : e.symm '' tsupport (gate depth) ⊆ room := Set.image_mono (hgateSupp depth)
  have hψ_sample : tsupport ψ ⊆ sample := fun x hx ↦ (hplateau x (hψBall hx)).2.1
  have hψ_cb2 : tsupport ψ ⊆ closedBall c (2 * (bχ : ℝ)) := hψ_sample.trans hcb1_sub_cb2
  have hψ_O : tsupport ψ ⊆ O_room := hψ_sample.trans hsample_O
  have hψ_P : tsupport ψ ⊆ P.window ∩ e.target := hψ_cb2.trans hcb2_P
  have hψ_flat (m : ℕ) (x : X) (hx : x ∈ tsupport ψ) : gate m x = 1 :=
    (hplateau x (hψBall hx)).2.2 m
  have hmoment_ψ : ∀ x ∈ tsupport ψ, dist x c ≤ R_seed * Real.sqrt 2 * (u : ℝ) * site.amplitude ^ (-(0 : ℝ)) :=
    fun x hx ↦ (hplateau x (hψBall hx)).1
  -- 2. Local affine phase from Alignment 3 `Set.EqOn` + unit rotation `ζ` (`c_ph → c`)
  have haff_cb2 : ∀ x ∈ closedBall c (2 * (bχ : ℝ)), L.phase o key =ᶠ[𝓝 x] fun z ↦ ξ (z - c_ph) :=
    local_phase_eq_of_eqOn_collar site rim phase wave o key ξ c c_ph h2bχ_lt_w2
      (hballP.trans inter_subset_right) hballRim registered
  have haff_O : ∀ x ∈ O_room, L.phase o key x = ξ (x - c_ph) :=
    fun x hx ↦ (haff_cb2 x (hO_cb2 hx)).eq_of_nhds
  let carrier₀ : X → ℂ := doubleVisitPhase u c ξ
  let θ_rot : ℝ := (2 : ℝ) * (ξ (c - c_ph) / (u : ℝ) ^ 2)
  let ζ : ℂ := Complex.exp (Complex.I * (θ_rot : ℂ))
  have hζ1 : ‖ζ‖ = 1 := by
    dsimp only [ζ]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ_rot
  have hcar_eq_ζ : ∀ y ∈ O_room, carrier y = ζ * carrier₀ y := by
    intro y hy
    have h1 : carrier y = doubleVisitPhase u c_ph ξ y :=
      (materialIntegerPhase_single_orientations key k hk_pos (L.phase o) (L.wavelength o) u c_ph ξ
        (by rw [show L.wavelength o key = wave key from rfl, hwave]; exact hpulse) haff_O).1 hy
    rw [h1]
    exact doubleVisitPhase_shift_center u c_ph c ξ y
  let R_rot : X → StrongDual ℝ S₀ := fun x ↦ ζ.re • rows.1 x + (-ζ.im) • rows.2 x
  let I_rot : X → StrongDual ℝ S₀ := fun x ↦ ζ.im • rows.1 x + ζ.re • rows.2 x
  obtain ⟨hRrot_d, hIrot_d, hrotZero_of, hrotMul⟩ :=
    forcingJet_rotate_real_imag (P.openWindow.inter e.open_target) hψ_P hRjet_d hIjet_d ζ hζ1
  have hrotZero : ∀ y, ψ y = 0 → R_rot y = 0 ∧ I_rot y = 0 := fun y hy ↦
    hrotZero_of y (by simp [rows, quarticFoldedSourceRows, hy])
  have hrotEq : ∀ y ∈ O_room, ∀ v : S₀,
      carrier₀ y * ((R_rot y v : ℂ) + Complex.I * (I_rot y v : ℂ)) =
        carrier y * ((rows.1 y v : ℂ) + Complex.I * (rows.2 y v : ℂ)) := by
    intro y hy v
    rw [hrotMul y v, hcar_eq_ζ y hy]; ring
  -- 3. Reference Hermite geometry & rotated `u`-scale jets
  have hpaid_Ω : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord
      (P.window ∩ e.target) t_row B_row I_row :=
    purchasedNormalRowBounds_mono paid inter_subset_left
  have hgeoRef_full :=
    reference_hermite_geometry site o N₁ (registeredStressCoordinateMetric n)
      (P.window ∩ e.target) (P.window ∩ e.target) (P.openWindow.inter e.open_target)
      Subset.rfl (inter_subset_left.trans P.inDomain) hpaid_Ω w fitW geo
  have hgeoRef_cb2 := physicalSourceRowGeometry_mono_sample_order hgeoRef_full hcb2_P hord
  rw [stress, hscale] at hgeoRef_cb2
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hsrc0 : 0 ≤ src_val := src.value_nonneg site.positive.le hδpos.le _ i.val
  have hM_ext0 : 0 ≤ C_row_u * src_val := mul_nonneg hCrow_u0 hsrc0
  have hRrot_u : ForcingJet L₂ u O_room (tsupport ψ) R_rot (C_row_u * src_val) := by
    have h1 := hRrot_d.change_width_of_le_mul (B := Real.sqrt 2) (by norm_num) hu_le_s2d
    have h2 := h1.change_width (v := u) le_rfl hO_P Subset.rfl
    refine h2.increase (le_of_eq ?_)
    simp only [div_self u.property.ne', max_self, one_pow, one_mul, C_row_u]; ring
  have hIrot_u : ForcingJet L₂ u O_room (tsupport ψ) I_rot (C_row_u * src_val) := by
    have h1 := hIrot_d.change_width_of_le_mul (B := Real.sqrt 2) (by norm_num) hu_le_s2d
    have h2 := h1.change_width (v := u) le_rfl hO_P Subset.rfl
    refine h2.increase (le_of_eq ?_)
    simp only [div_self u.property.ne', max_self, one_pow, one_mul, C_row_u]; ring
  -- 4. Run Option B Deliverable 1 (`hiter`) with `β_seed = 0` and `c`-centered `carrier₀`!
  have hbeta_eta0 : (((rect ⟨2, by omega⟩).sup Prod.fst : ℕ) : ℝ) * (0 : ℝ) ≤ 2 * par.η := by
    rw [mul_zero]; linarith [par.eta_pos]
  obtain ⟨seed, inc, balance, A_all, B_all, a_cov, b_cov, hseedSum, hbal0, hinc_t1, hinc_t2,
      hseedEq, hprefZero, hbalSupp, hlink, hinject, hvisit, hprof⟩ :=
    hiter par P metricEq stress j_slot c hc t site.positive site.small cond hord paid w bχ u R_ann
      fitW hw1 huw hubχ hu1 hu_over_w hu_over_Rann_pow hcb2_P hgeoRef_cb2 hfreq hbeta
      gate hgateReg hgateComp hgate_cb2 hgateNested hgateJet (fun m ↦ hgateAnn m.val)
      (O_dom := O_room) isOpen_ball hO_P ψ hψ_cb2 hψ_O hψ_flat R_rot I_rot hRrot_d.smooth hIrot_d.smooth
      hrotZero hM_ext0 hRrot_u hIrot_u le_rfl hmoment_ψ hbeta_eta0
      () (2 : ℤ) (by norm_num) (fun _ : Unit ↦ fun y ↦ ξ (y - c)) (fun _ : Unit ↦ (u : ℝ) ^ 2) c
      (by norm_num) (fun _ _ ↦ Filter.EventuallyEq.rfl)
  -- 5. Run Deliverable 2B (`delayed_placement_to_ownerStrainError_on_ball`) + zero extension to `e.target`!
  let field := P.original j_slot
  let pt_ang := (c, field.offset c + P.samplingRadius • t.val)
  let β := field.angular.right pt_ang
  let phys := field.angular.physical pt_ang (field.inside c hc t)
  let tests : Fin 2 → (N₁.row c).ker := fun l ↦ ⟨field.angular.left pt_ang l, (phys.2.1 l).1⟩
  let feed_M : Fin (depth + 1) → ℝ := fun m ↦ feed_d m * (C_row_u * src_val)
  have hnf_M : ∀ m, 0 ≤ feed_M m := fun m ↦ mul_nonneg (hnf m) hM_ext0
  have htail1 : ForcingJet grade₀ u univ univ (fun y ↦ inc (depth - 1) ((u : ℝ)⁻¹ • (y - c)))
      (0 * site.amplitude ^ registeredTerminalLateExponent par depth) := by
    rw [hinc_t1, zero_mul]
    have h0 : (fun y ↦ (0 : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) ((u : ℝ)⁻¹ • (y - c))) =
        (0 : X → (N₁.row c).ker →L[ℝ] ℂ) := rfl
    rw [h0]
    exact ⟨contDiffOn_const, contDiffOn_const, le_rfl, fun l _ y _ ↦ by
      rw [norm_iteratedFDeriv_zero_fun, mul_zero]⟩
  have htail2 : ForcingJet grade₀ u univ univ (fun y ↦ inc depth ((u : ℝ)⁻¹ • (y - c)))
      (0 * site.amplitude ^ registeredTerminalLateExponent par depth) := by
    rw [hinc_t2, zero_mul]
    have h0 : (fun y ↦ (0 : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) ((u : ℝ)⁻¹ • (y - c))) =
        (0 : X → (N₁.row c).ker →L[ℝ] ℂ) := rfl
    rw [h0]
    exact ⟨contDiffOn_const, contDiffOn_const, le_rfl, fun l _ y _ ↦ by
      rw [norm_iteratedFDeriv_zero_fun, mul_zero]⟩
  have hgradeGe : ∀ m : Fin (depth + 1), grade_hi + 2 + 1 ≤ hgrade m.val := by
    intro m
    have hmono : Monotone (registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord) := by
      refine monotone_nat_of_le_succ fun l ↦ ?_
      have hst := (registered_primary_orders grid (registeredPrimarySectionSlots grid) N_ord G_ord (l + 1)).2.2 0 (Nat.succ_pos l)
      have h1 : registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord l + 1 ≤
          registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord (l + 1) := by simpa using hst.2.2.2
      omega
    have h0 : grade_hi + 3 ≤ hgrade m.val := hmono (Nat.zero_le (depth + 1 - m.val))
    omega
  have hg0_le_hi : grade₀ ≤ grade_hi := hgrade_ge
  have h0_le : grade_hi + 3 ≤ hgrade 0 := hgradeGe 0
  have hord_grade₀ : grade₀ + 1 ≤ ord := by omega
  obtain ⟨U_edge, V_edge, hUsm, hVsm, hUsupp, hVsupp, hreps, hUsumSupp, hVsumSupp,
      hUsumSm, hVsumSm, err, hdef, herrJet⟩ :=
    delayed_placement_to_ownerStrainError_on_ball (depth := depth) j site par (by omega) o P
      metricEq stress paid grade₀ hord_grade₀ w fitW c bχ hcb2_win hcb2_tgt hprojSmall
      phase wave key ξ hfreq U V Z i ψ k hk_le d u hd1 hd2_le_w hpulse β gate
      hgateReg hgateComp hgate_held hψ_flat hgateNested R_rot I_rot A_all B_all a_cov b_cov
      cost_d feed_M hnc hnf_M grid N_ord G_ord grade₀ le_rfl (by dsimp only [G_ord]; omega) tests
      seed inc balance hgeoRef_full hRrot_d.smooth hIrot_d.smooth hrotZero hrotEq
      hseedSum hbal0 hseedEq hprefZero hbalSupp hlink hinject hvisit htail1 htail2
  -- Upgrade error jet budget to `(C_err : ℝ) * h ^ γ_err` and extend by zero to `e.target`!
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
  obtain ⟨err_ext, hdef_ext, herrJet_ext⟩ :=
    extend_ball_strain_error_to_target j site phase wave o key k U V Z i ψ c bχ
      ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.property⟩ grade₀ ((C_err : ℝ) * site.amplitude ^ γ_err)
      hcb2_tgt hψ_sample (∑ m, U_edge m) hUsumSm (hUsumSupp.trans hgate_room) err hdef
      (herrJet.increase herr_le)
  -- 6. SlowPair at arbitrary order `grade_hi + 2`, then shift center `c → c_ph` (factor `2`)!
  have hL2_ge : grade_hi + 3 ≤ L₂ := grade_le_rect2_snd grid hdepth2
  have hpow3_ge1 : (1 : ℝ) ≤ site.amplitude ^ (-(3 : ℝ) * par.η) := by
    rw [neg_mul, Real.rpow_neg site.positive.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos site.positive _)).mpr
      (Real.rpow_le_one site.positive.le site.small (by linarith [par.eta_pos]))
  have hRrot_O : ForcingJet (grade_hi + 3) u O_room O_room R_rot
      (C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) := by
    have hfull := forcingJet_of_vanish_off_tsupport isOpen_ball
      (fun x _ hx ↦ (hrotZero x hx).1) hRrot_u
    have hdeg := hfull.change_width (v := u) hL2_ge Subset.rfl Subset.rfl
    refine hdeg.increase ?_
    simp only [div_self u.property.ne', max_self, one_pow, one_mul]
    calc
      C_row_u * src_val = C_row_u * (1 * src_val) := by ring
      _ ≤ C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow3_ge1 hsrc0) hCrow_u0
  have hIrot_O : ForcingJet (grade_hi + 3) u O_room O_room I_rot
      (C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) := by
    have hfull := forcingJet_of_vanish_off_tsupport isOpen_ball
      (fun x _ hx ↦ (hrotZero x hx).2) hIrot_u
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
    rw [h1, h2]; ring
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
  have hoff0 : ∀ y ∈ P.window ∩ e.target, y ∉ tsupport (gate 0) → R_rot y = 0 ∧ I_rot y = 0 := by
    intro y _ hout
    have hmz : ψ y = 0 := by
      by_contra hne
      exact hout (subset_tsupport (gate 0) ((hψ_flat 0 y (subset_tsupport _ hne)).trans_ne one_ne_zero))
    exact hrotZero y hmz
  have hmet_c : N₁.metric c = registeredStressCoordinateMetric n := congrFun metricEq c
  have hreps_j : ∀ m : Fin (depth + 1),
      let first := fun (T : X → StrongDual ℝ S₀) (l : Fin (depth + 1)) ↦ if l = 0 then T else 0
      RegisteredSlotRepresentatives j (registeredStressCoordinateMetric n) site.σ
        (site.reference ∘ (e.symm : X → M)) N₁.frame
        (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n))) e
        (P.window ∩ e.target) (gate m.val) (ordinaryReturnCovectors c u β carrier₀ (A_all m) (B_all m) (a_cov m) (b_cov m))
        carrier₀ (first R_rot m) (first I_rot m) (U_edge m) (V_edge m) := by
    intro m; rw [← stress, ← hmet_c]; exact hreps m
  have hgeo_j : PhysicalSourceRowGeometry j site.slope (site.G ∘ (e.symm : X → M)) N₁.frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
      (P.window ∩ e.target) (P.window ∩ e.target) w 1 ord cG G₀ R₀ R_B F₀ E₀ := by
    rw [← stress]; exact geo
  have hgeoRef_j := hgeoRef_full
  rw [stress] at hgeoRef_j
  have hord_slow : grade_hi + 2 + 2 ≤ ord := by omega
  have hslow_c := driven_terminal_sum_slowPair_raw (J := grade_hi + 2) (depth := depth)
    par N₁ j (registeredStressCoordinateMetric n) c (P.inDomain hc) stress hmet_c
    hgeo_j hgeoRef_j (P.openWindow.inter e.open_target) inter_subset_right isOpen_ball hO_P hO_P
    (hO_P.trans (inter_subset_left.trans P.inDomain)) hO_P hord_slow hubχ huw hu1 fitW hcG hG₀
    hpaid_Ω β ξ hbeta hfreq carrier₀ hcar₀Sm (fun _ _ ↦ rfl) R_rot I_rot hRrot_d.smooth hIrot_d.smooth
    gate (hgateComp 0) (hgate_held 0) (hgateReg 0).contDiffOn hoff0 hgrade hgradeGe hcut_O
    A_all B_all a_cov b_cov cost_d feed_eff hnc hnf_eff hsrc0 hCrow_u0 hRrot_O hIrot_O
    edgeBill (fun _ ↦ le_rfl) hprof_eff U_edge V_edge hUsm hVsm (hUsupp 0) (hVsupp 0) hreps_j
  have hslow_c' : SlowPair (grade_hi + 2) u c ξ O_room
      ((∑ m, U_edge m) ∘ (e.symm : X → M)) ((∑ m, V_edge m) ∘ (e.symm : X → M))
      (K_slow_raw * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3) :=
    hslow_c
  have hslow_cph_raw : SlowPair (grade_hi + 2) u c_ph ξ O_room
      ((∑ m, U_edge m) ∘ (e.symm : X → M)) ((∑ m, V_edge m) ∘ (e.symm : X → M))
      (2 * (K_slow_raw * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3)) :=
    slowPair_shift_center (c₂ := c_ph) isOpen_ball hslow_c'
  have h2K_le : 2 * K_slow_raw ≤ (K_slow : ℝ) := by
    dsimp only [K_slow]
    rw [Real.coe_toNNReal _ (le_max_left 0 _)]
    exact le_max_right _ _
  have hslow_cph : SlowPair (grade_hi + 2) u c_ph ξ O_room
      ((∑ m, U_edge m) ∘ (e.symm : X → M)) ((∑ m, V_edge m) ∘ (e.symm : X → M))
      ((K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3) := by
    refine hslow_cph_raw.increase ?_
    have hrew : 2 * (K_slow_raw * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3) =
        (2 * K_slow_raw) * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3 := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2K_le (mul_nonneg (Real.rpow_nonneg site.positive.le _) hsrc0))
      (pow_nonneg u.property.le 3)
  refine ⟨u, bχ, ⟨∑ m, U_edge m, ∑ m, V_edge m, hUsumSm⟩, err_ext,
    hd1, hu1, hpulse, hdelta.trans hd2_le_2u2, h2bχ_lt_w2, hbχ_le_mesh, hsample_O, hO_tgt,
    hO_winM, hcompRoom, Set.image_mono hψ_sample, haff_O, hVsumSm,
    union_subset (hUsumSupp.trans hgate_room) (hVsumSupp.trans hgate_room),
    hslow_cph, hdef_ext, herrJet_ext⟩

omit [DecidableEq Cut] in
/-- **MAIN DELIVERABLE 2 THEOREM (Option B — `raw_driven_ownerSolve_of_room_and_folded_source`)**:
Directly constructs `Nonempty (RawDrivenOwnerSolve ... R_harm grade_hi ...)` across ALL stages
`i : Fin 3` and arbitrary slow-envelope order `grade_hi ≥ grade₀`, with:
- Option B `c`-centered gates (`ρ = h ^ par.β`, ZERO `hres`, ZERO `toLattice`!),
- Alignment 2 enlarged cell ball `R_harm * meshGrid * h ^ (-par.β)` ONLY on `closedBall c (16 * R_seed * √(h^e) * h^(-par.β))`,
- Alignment 3 `Set.EqOn` phase agreement on `e.symm '' closedBall c (w / 2)` with anchor `c_ph`! -/
theorem raw_driven_ownerSolve_of_room_and_folded_source
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (s_scale : Pos) (r m₀ : ℕ) (i : Fin 3)
    (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (R_seed : ℝ) (hRseed1 : 1 ≤ R_seed) (R_harm : ℝ≥0)
    (grade_hi : ℕ) (hgrade_ge : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i ≤ grade_hi)
    (floor cap_ang B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ B_gram B_comp B_left C_row : ℝ)
    (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left)
    (hCrow0 : 0 ≤ C_row) :
    let depthG := nativeGridFeedbackDepth n r
    let depth := 2 * depthG + 1
    let G_ord := grade_hi + 3
    let dbl := exists_slot_double_rows_rectangle.{uM, uHost} (n := n) (M := M)
      (qFrame := criticalDim n - n) (Vg := S₀) floor cap_ang hfloor hcap_ang
    let grid := dbl.choose
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis atlas win r m₀ rawRates costBook
    let M_ann := max 1 (historyProfileMoments par)
    let N_ord := max 7 M_ann
    let hgrade := fun m : ℕ ↦ registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N_ord G_ord (depth + 1 - m)
    let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let prices := costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depthG rates prices (nativeGridCountRate idx n)
    let src := (book.1 i).positiveRate
    let γ_err := registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
      (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ)
    let L₂ := (rect ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.snd
    ∃ (K_slow C_err : ℝ≥0) (entryCap : Pos),
      ∀ (site : MixedPhysicalSite Key idx n M)
        (hatlas : site.atlas = atlas) (hwin : site.window = win.window)
        (hscale : site.scale = s_scale) (hexp16 : site.exponent ≤ 1 / 16)
        (henter : site.amplitude ≤ (entryCap : ℝ))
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
        (j_slot : Fin P.count) (c c_ph : X) (hc : c ∈ P.window)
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
            (-((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) c_ph))).phase
          ((site.chart o).symm '' closedBall c ((w : ℝ) / 2)))
        (_geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
          N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
          (P.window ∩ (site.chart o).target) (P.window ∩ (site.chart o).target) w 1 ord cG G₀ R₀ R_B F₀ E₀)
        (_hballP : closedBall c ((w : ℝ) / 2) ⊆ P.window ∩ (site.chart o).target)
        (_hballWin : (site.chart o).symm '' closedBall c ((w : ℝ) / 2) ⊆ site.window o)
        (_hballRim : (site.chart o).symm '' closedBall c ((w : ℝ) / 2) ⊆ rim.body o)
        (_hpartSrc : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ (site.chart o).source)
        (_hpartBall : (site.chart o) '' tsupport (G.partition (mixedGridCell G.labels a)) ⊆
          closedBall c (R_seed * Real.sqrt (site.amplitude ^ x_exp)))
        (_hballGrid : ∀ y ∈ (site.chart o).symm '' closedBall c
            (16 * R_seed * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)),
          y ∈ (site.chart (G.origin (mixedGridCell G.labels a))).source ∧
          site.chart (G.origin (mixedGridCell G.labels a)) y ∈
            closedBall (nativeGridCenter (origin (G.origin (mixedGridCell G.labels a))) meshGrid
              (cellIdx (mixedGridCell G.labels a)))
              ((R_harm : ℝ) * (meshGrid : ℝ) * site.amplitude ^ (-par.β))),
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
          origin meshGrid cellIdx R_harm grade_hi freq K_slow C_err γ_err a) := by
  intro depthG depth G_ord dbl grid par M_ann N_ord hgrade rect rates prices book src γ_err L₂
  obtain ⟨K_slow, C_err, entryCap, hsub⟩ :=
    raw_driven_subpiece_of_room_and_mask_source.{uM, uIdx, uHost} (q := q) j dual basis atlas win s_scale r m₀ i
      rawRates costBook R_seed hRseed1 grade_hi hgrade_ge floor cap_ang B_row I_row freq Bβ cG G₀
      B_gram B_comp B_left C_row hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0 hCrow0
  refine ⟨K_slow, C_err, entryCap, ?_⟩
  intro site hatlas hwin hscale hexp16 henter rim phase wave U V Z G origin meshGrid cellIdx a
    o key k hk_pos hk_le horient x_exp hband hwave hdelta Host law body yc N₁ P metricEq stress
    j_slot c c_ph hc t cond hfreq hbeta ord t_row R₀ R_B F₀ E₀ hord paid w fitW scaleW registered
    geo hballP hballWin hballRim hpartSrc hpartBall hballGrid
    e L d row kU kV kZ extended src_val hRjet_d hIjet_d
  have hpar_eq : pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates costBook = par := by
    cases hatlas
    cases win with
    | mk ww wc wi =>
      dsimp only at hwin; subst hwin; rfl
  have hbook_eq : prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depthG rates
      (costBook.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
      (nativeGridCountRate idx n) = book := by
    cases hatlas
    cases win with
    | mk ww wc wi =>
      dsimp only at hwin; subst hwin; rfl
  have hmask_eq_img : tsupport (G.ownerMask (mixedGridCell G.labels a) o) =
      e '' tsupport (G.partition (mixedGridCell G.labels a)) :=
    (G.ownerMask_geometry (mixedGridCell G.labels a) o hpartSrc).1
  have hψBall : tsupport (G.ownerMask (mixedGridCell G.labels a) o) ⊆
      closedBall c (R_seed * Real.sqrt (site.amplitude ^ x_exp)) := by
    rw [hmask_eq_img]; exact hpartBall
  obtain ⟨u, bχ, posMode, err_ext, hd1, hu1, hpulse, hclock, _, hbχ_le_mesh, hsample_O, hO_tgt,
      hO_winM, hcompRoom, hψInRoom, haff_O, hVsumSm, hmodeSupp, hslow, hdef_ext, herrJet_ext⟩ :=
    hsub site hatlas hwin hscale hexp16 henter rim phase wave U V Z o key k hk_pos hk_le x_exp hband
      hwave hdelta P metricEq stress j_slot c c_ph hc t cond hfreq hbeta hord paid w fitW scaleW
      registered geo hballP hballWin hballRim (G.ownerMask (mixedGridCell G.labels a) o) hψBall
      hRjet_d hIjet_d
  let O_room := ball c (2 * (bχ : ℝ))
  let sample := closedBall c (bχ : ℝ)
  let room := e.symm '' sample
  have hpartRoom : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ room := by
    intro pt hpt
    have h1 : e.symm (e pt) ∈ room := hψInRoom ⟨e pt, by rw [hmask_eq_img]; exact ⟨pt, hpt, rfl⟩, rfl⟩
    rwa [e.left_inv (hpartSrc hpt)] at h1
  have hroom_sub_16 : room ⊆ e.symm '' closedBall c
      (16 * R_seed * Real.sqrt (site.amplitude ^ blockExponent r) * site.amplitude ^ (-par.β)) :=
    Set.image_mono (closedBall_subset_closedBall hbχ_le_mesh)
  have hmask_agree := (G.ownerMask_geometry (mixedGridCell G.labels a) o hpartSrc).2.2.2
  have hdef_part : ∀ y ∈ O_room, ∀ v₁ v₂ : X,
      quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference posMode.realField) y -
        (materialIntegerPhase row (L.phase o) (L.wavelength o) y *
          integerReturnPrincipal j (quarticFoldedSourceRows j kU kV kZ e e row i
            (fun z ↦ G.partition (mixedGridCell G.labels a) (e.symm z))) v₁ v₂ y).re =
        err_ext y v₁ v₂ := by
    intro y hy v₁ v₂
    have hyTgt : y ∈ e.target := hO_tgt hy
    have hag : G.ownerMask (mixedGridCell G.labels a) o y = G.partition (mixedGridCell G.labels a) (e.symm y) :=
      (hmask_agree y hyTgt).eq_of_nhds
    have h1 := hdef_ext y hyTgt v₁ v₂
    simpa only [integerReturnPrincipal, quarticFoldedSourceRows, hag] using h1
  have herr_O : ForcingJet (quarticFeedbackBase m₀ depthG i) ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.property⟩
      O_room (e '' room) err_ext ((C_err : ℝ) * site.amplitude ^ γ_err) := by
    have hroom_tgt : e '' room ⊆ e.target := by
      rintro _ ⟨pt, ⟨x, hx, rfl⟩, rfl⟩
      have hx_tgt : x ∈ e.target := hO_tgt (hsample_O hx)
      rwa [e.right_inv hx_tgt]
    have hratio : (d : ℝ) ^ 2 / Real.sqrt (site.amplitude ^ x_exp) ^ 2 = 1 := by
      rw [Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)]
      exact div_self (Real.rpow_pos_of_pos site.positive _).ne'
    have h1 := herrJet_ext.change_width (v := ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.property⟩) le_rfl hO_tgt hroom_tgt
    rw [hratio, max_self, one_pow, one_mul] at h1
    simpa only [hpar_eq, hbook_eq, depthG, γ_err] using h1
  refine ⟨{
    owner := o, key := key, k := k, hk_pos := hk_pos, hk_le := hk_le, orient := horient
    d := d, u := u, hd1 := hd1, hu1 := hu1, hwave := hwave, hdelta := hdelta,
    hpulse := hpulse, hclock := hclock, center := c_ph,
    ξ := (P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val),
    hfreq := hfreq, domain := O_room, sample := sample, room := room,
    openDomain := isOpen_ball, sampleSub := hsample_O, targetSub := hO_tgt,
    compactRoom := hcompRoom, partInRoom := hpartRoom, roomInSample := Subset.rfl,
    domainInWindow := hO_winM,
    roomInOrigin := fun y hy ↦ (hballGrid y (hroom_sub_16 hy)).1,
    roomInBall := by
      dsimp only; rw [hpar_eq]
      exact fun y hy ↦ (hballGrid y (hroom_sub_16 hy)).2,
    affinePhase := haff_O, posMode := posMode, imagSmooth := hVsumSm, modeSupp := hmodeSupp,
    slowEnvelope := by dsimp only; rw [hpar_eq, hbook_eq]; exact hslow,
    ownerStrainError := ⟨err_ext, hdef_part, herr_O⟩
  }⟩

/-- **Unified Enlarged-Room Single-Letter Slot Solution (`EnlargedDrivenSlotSolve`)**:
Handles BOTH Band-0 single-piece slots (`C_sub = 1, sub_exp = 0`) AND Stage-2 Band-1
`d₁`-sub-partitioned slots (`sub_exp = n`), feeding directly into `enlarged_driven_stage_of_slot_solves`
(discharging Coordinator's `EnlargedDrivenStage` with ZERO `localSourceSet` / `hloc`!). -/
structure EnlargedDrivenSlotSolve
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (R_harm C_sub : ℝ≥0) (sub_exp : ℝ)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (a : Fin G.count) where
  owner : idx
  key : Key
  k : ℤ
  hk_pos : 0 < k
  orient : mixedGridLabel G.labels a = Finsupp.single key k ∨
    mixedGridLabel G.labels a = -Finsupp.single key k
  d : Pos
  u : Pos
  hd1 : (d : ℝ) ≤ 1
  hdelta : site.δ ≤ (d : ℝ) ^ 2
  hpulse : (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2
  hclock : site.δ ≤ 2 * (u : ℝ) ^ 2
  domain : Set X
  room : Set M
  openDomain : IsOpen domain
  targetSub : domain ⊆ (site.chart owner).target
  compactRoom : IsCompact room
  partInRoom : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ room
  roomInWin : room ⊆ site.window owner
  roomInDom : (site.chart owner) '' room ⊆ domain
  roomInOrigin : ∀ y ∈ room, y ∈ (site.chart (G.origin (mixedGridCell G.labels a))).source
  roomInBall :
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
    ∀ y ∈ room,
      site.chart (G.origin (mixedGridCell G.labels a)) y ∈
        closedBall (nativeGridCenter (origin (G.origin (mixedGridCell G.labels a))) mesh
          (cellIdx (mixedGridCell G.labels a)))
          ((R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-par.β))
  posMode : QuarticModeField n M
  imagSmooth : ContMDiff IM IY ∞ posMode.imagField
  modeSupp : tsupport posMode.realField ∪ tsupport posMode.imagField ⊆ room
  nativeBound :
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
    let u_eff := Real.sqrt (site.δ / 2)
    let priceMov := (C_sub : ℝ) * site.amplitude ^ (-sub_exp * par.β) *
      (harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq *
        ((K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
          src.value site.amplitude site.δ tau i.val) / u_eff ^ 3))
    ∀ b z, z ∈ site.obs b →
      NativePacketBound (site.chart b) z (grade₀ + 2) site.δ posMode.realField
        (if (site.chart b).symm z ∈ room then priceMov else 0) ∧
      NativePacketBound (site.chart b) z (grade₀ + 2) site.δ posMode.imagField
        (if (site.chart b).symm z ∈ room then priceMov else 0)
  ownerStrainError :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depth i
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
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
        ((C_sub : ℝ) * site.amplitude ^ (-sub_exp * par.β) * ((C_err : ℝ) * site.amplitude ^ γ_err))

def EnlargedDrivenSlotSolve.orientedMode
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)}
    {basis : Module.Basis (Fin n) ℝ X}
    {site : MixedPhysicalSite Key idx n M} {phase : Key → M → ℝ} {wave : Key → ℝ}
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {origin : idx → X} {mesh : Pos} {cellIdx : Cut → Fin n → ℤ}
    {R_harm C_sub : ℝ≥0} {sub_exp : ℝ} {freq K_slow C_err : ℝ≥0} {γ_err : ℝ} {a : Fin G.count}
    (S₁ : EnlargedDrivenSlotSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx R_harm C_sub sub_exp freq K_slow C_err γ_err a) : QuarticModeField n M :=
  if mixedGridLabel G.labels a = Finsupp.single S₁.key S₁.k then S₁.posMode
  else ⟨S₁.posMode.realField, -S₁.posMode.imagField, S₁.posMode.realSmooth⟩

omit [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq Cut] in
theorem EnlargedDrivenSlotSolve.orientedMode_fields
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)}
    {basis : Module.Basis (Fin n) ℝ X}
    {site : MixedPhysicalSite Key idx n M} {phase : Key → M → ℝ} {wave : Key → ℝ}
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {origin : idx → X} {mesh : Pos} {cellIdx : Cut → Fin n → ℤ}
    {R_harm C_sub : ℝ≥0} {sub_exp : ℝ} {freq K_slow C_err : ℝ≥0} {γ_err : ℝ} {a : Fin G.count}
    (S₁ : EnlargedDrivenSlotSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx R_harm C_sub sub_exp freq K_slow C_err γ_err a) :
    S₁.orientedMode.realField = S₁.posMode.realField ∧
    S₁.orientedMode.imagField =
      (if mixedGridLabel G.labels a = Finsupp.single S₁.key S₁.k
        then S₁.posMode.imagField else -S₁.posMode.imagField) ∧
    ContMDiff IM IY ∞ S₁.orientedMode.imagField ∧
    tsupport S₁.orientedMode.realField ∪ tsupport S₁.orientedMode.imagField ⊆ S₁.room := by
  unfold EnlargedDrivenSlotSolve.orientedMode
  split_ifs with h
  · exact ⟨rfl, rfl, S₁.imagSmooth, S₁.modeSupp⟩
  · refine ⟨rfl, rfl, S₁.imagSmooth.neg, ?_⟩
    simpa only [tsupport_neg] using S₁.modeSupp

omit [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq Cut] in
/-- **Constructor A**: Lift ANY Band-0 `RawDrivenOwnerSolve` into `EnlargedDrivenSlotSolve`
with `C_sub ≥ 1` and `sub_exp ≥ 0` (typically `C_sub = 1, sub_exp = 0`, or upgraded to match
Stage 2's Band-1 `(C_sub, n)`!). -/
def rawDrivenOwnerSolve_to_enlargedDrivenSlotSolve
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)}
    {basis : Module.Basis (Fin n) ℝ X}
    {site : MixedPhysicalSite Key idx n M} {phase : Key → M → ℝ} {wave : Key → ℝ}
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {origin : idx → X} {mesh : Pos} {cellIdx : Cut → Fin n → ℤ}
    {R_harm : ℝ≥0} {grade_hi : ℕ}
    (hgrade_ge : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i ≤ grade_hi)
    (C_sub : ℝ≥0) (hCsub : (1 : ℝ≥0) ≤ C_sub) {sub_exp : ℝ} (hsub0 : 0 ≤ sub_exp)
    {freq K_slow C_err : ℝ≥0} {γ_err : ℝ} {a : Fin G.count}
    (S₁ : RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx R_harm grade_hi freq K_slow C_err γ_err a) :
    EnlargedDrivenSlotSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx R_harm C_sub sub_exp freq K_slow C_err γ_err a := by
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
  let u_eff : ℝ := Real.sqrt (site.δ / 2)
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hu_eff_pos : 0 < u_eff := Real.sqrt_pos.mpr (by positivity)
  have hu_eff_sq : u_eff ^ 2 = site.δ / 2 := Real.sq_sqrt (by positivity)
  have hCsub_ge1 : (1 : ℝ) ≤ (C_sub : ℝ) * site.amplitude ^ (-sub_exp * par.β) := by
    have h1 : (1 : ℝ) ≤ (C_sub : ℝ) := by exact_mod_cast hCsub
    have h2 : (1 : ℝ) ≤ site.amplitude ^ (-sub_exp * par.β) := by
      rw [neg_mul, Real.rpow_neg site.positive.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos site.positive _)).mpr
        (Real.rpow_le_one site.positive.le site.small (mul_nonneg hsub0 par.beta_pos.le))
    nlinarith
  have hwin : S₁.room ⊆ site.window S₁.owner :=
    S₁.roomInSample.trans ((Set.image_mono S₁.sampleSub).trans S₁.domainInWindow)
  have hdom : (site.chart S₁.owner) '' S₁.room ⊆ S₁.domain := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := S₁.roomInSample hy
    have hxDom : x ∈ S₁.domain := S₁.sampleSub hx
    rwa [(site.chart S₁.owner).right_inv (S₁.targetSub hxDom)]
  exact {
    owner := S₁.owner, key := S₁.key, k := S₁.k, hk_pos := S₁.hk_pos, orient := S₁.orient,
    d := S₁.d, u := S₁.u, hd1 := S₁.hd1, hdelta := S₁.hdelta, hpulse := S₁.hpulse,
    hclock := S₁.hclock, domain := S₁.domain, room := S₁.room, openDomain := S₁.openDomain,
    targetSub := S₁.targetSub, compactRoom := S₁.compactRoom, partInRoom := S₁.partInRoom,
    roomInWin := hwin, roomInDom := hdom, roomInOrigin := S₁.roomInOrigin,
    roomInBall := S₁.roomInBall, posMode := S₁.posMode, imagSmooth := S₁.imagSmooth,
    modeSupp := S₁.modeSupp,
    nativeBound := by
      dsimp only
      let speedRaw := (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
        src.value site.amplitude site.δ tau i.val)
      have hspeedRaw0 : 0 ≤ speedRaw :=
        mul_nonneg (NNReal.coe_nonneg K_slow) (mul_nonneg (Real.rpow_nonneg site.positive.le _)
          (src.value_nonneg site.positive.le hδpos.le tau i.val))
      have hu_eff_le : u_eff ≤ (S₁.u : ℝ) := by
        have hsq : u_eff ^ 2 ≤ (S₁.u : ℝ) ^ 2 := by rw [hu_eff_sq]; linarith [S₁.hclock]
        exact (sq_le_sq₀ hu_eff_pos.le S₁.u.property.le).mp hsq
      have hspeed_le : speedRaw / (S₁.u : ℝ) ^ 3 ≤ speedRaw / u_eff ^ 3 :=
        div_le_div_of_nonneg_left hspeedRaw0 (pow_pos hu_eff_pos 3)
          (pow_le_pow_left₀ hu_eff_pos.le hu_eff_le 3)
      have hslow0 := (slowPair_lower_order (Nat.add_le_add_right hgrade_ge 2) S₁.slowEnvelope).increase hspeed_le
      have hnat := slowPair_to_observed_native site S₁.owner S₁.posMode S₁.imagSmooth
        S₁.hu1 S₁.hclock S₁.hfreq S₁.openDomain S₁.modeSupp hwin hdom
        (div_nonneg hspeedRaw0 (pow_nonneg hu_eff_pos.le 3)) hslow0
      intro b z hz
      obtain ⟨hR, hI⟩ := hnat b z hz
      have hT0 : 0 ≤ site.transition grade₀ :=
        zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside grade₀).1
      have hpm0 : 0 ≤ harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq *
          (speedRaw / u_eff ^ 3) :=
        mul_nonneg (harmonicObservedMovementFactor_nonneg grade₀ hT0 freq)
          (div_nonneg hspeedRaw0 (pow_nonneg hu_eff_pos.le 3))
      have hle : (if (site.chart b).symm z ∈ S₁.room then
            harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (speedRaw / u_eff ^ 3)
          else 0) ≤
          (if (site.chart b).symm z ∈ S₁.room then
            (C_sub : ℝ) * site.amplitude ^ (-sub_exp * par.β) *
              (harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (speedRaw / u_eff ^ 3))
          else 0) := by
        split_ifs
        · exact le_mul_of_one_le_left hpm0 hCsub_ge1
        · exact le_rfl
      exact ⟨⟨hR.1.trans hle, fun l hl ↦ (hR.2 l hl).trans hle⟩,
        ⟨hI.1.trans hle, fun l hl ↦ (hI.2 l hl).trans hle⟩⟩,
    ownerStrainError := by
      obtain ⟨err, hdef, hjet⟩ := S₁.ownerStrainError
      refine ⟨err, hdef, hjet.increase ?_⟩
      exact le_mul_of_one_le_left (mul_nonneg (NNReal.coe_nonneg C_err)
        (Real.rpow_nonneg site.positive.le _)) hCsub_ge1
  }

omit [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq Cut] in
/-- **Constructor B (Stage-2 Band-1 `d₁`-Sub-Partitioned Single-Letter Slot Solver)**:
Given a finite smooth `d₁`-sub-partition `{ψ_m}_{m ∈ S_sub}` of `G.partition cell ∘ e.symm` on
`e.target` (`S_sub.card ≤ C_sub * h ^ (-sub_exp * par.β)`, typically `sub_exp = n`) where each
sub-piece is solved via `raw_driven_subpiece_of_room_and_mask_source`, sums all sub-pieces directly
into ONE `EnlargedDrivenSlotSolve` staying inside `win₀ (cell a)`! -/
theorem raw_driven_subpartition_to_enlargedDrivenSlotSolve
    {SubIdx : Type*} [DecidableEq SubIdx]
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (R_harm C_sub : ℝ≥0) (sub_exp : ℝ)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (a : Fin G.count)
    (o : idx) (key : Key) (k : ℤ) (hk_pos : 0 < k)
    (horient : mixedGridLabel G.labels a = Finsupp.single key k ∨
      mixedGridLabel G.labels a = -Finsupp.single key k)
    (d u : Pos) (hd1 : (d : ℝ) ≤ 1) (hu1 : (u : ℝ) ≤ 1)
    (hdelta : site.δ ≤ (d : ℝ) ^ 2) (hpulse : (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2)
    (hclock : site.δ ≤ 2 * (u : ℝ) ^ 2)
    (room : Set M) (hcompRoom : IsCompact room)
    (hpartInRoom : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ room)
    (hroomWin : room ⊆ site.window o)
    (hroomOrig : ∀ y ∈ room, y ∈ (site.chart (G.origin (mixedGridCell G.labels a))).source)
    (hroomBall :
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      ∀ y ∈ room,
        site.chart (G.origin (mixedGridCell G.labels a)) y ∈
          closedBall (nativeGridCenter (origin (G.origin (mixedGridCell G.labels a))) mesh
            (cellIdx (mixedGridCell G.labels a)))
            ((R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-par.β)))
    (S_sub : Finset SubIdx)
    (hcardSub :
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      (S_sub.card : ℝ) ≤ (C_sub : ℝ) * site.amplitude ^ (-sub_exp * par.β))
    (ψ : SubIdx → X → ℝ)
    (hsumMask : ∀ y ∈ (site.chart o).target,
      (∑ m ∈ S_sub, ψ m y) = G.partition (mixedGridCell G.labels a) ((site.chart o).symm y))
    (hpieces : ∀ m ∈ S_sub,
      let e := site.chart o
      let L := site.withMaterialPhases phase wave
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
      let src_val := src.value site.amplitude site.δ tau i.val
      let row := Finsupp.single key k
      let carrier := materialIntegerPhase row (L.phase o) (L.wavelength o)
      let rows_m := quarticFoldedSourceRows j
        (U.carriers (L.phase o) (L.wavelength o))
        (V.carriers (L.phase o) (L.wavelength o))
        (Z.carriers (L.phase o) (L.wavelength o)) e e row i (ψ m)
      ∃ (c_ph : X) (ξ : StrongDual ℝ X) (O_m : Set X) (room_m : Set M)
        (mode_m : QuarticModeField n M) (err_m : X → ChartForm X),
        ‖ξ‖ ≤ (freq : ℝ) ∧ IsOpen O_m ∧ room_m ⊆ room ∧ room_m ⊆ site.window o ∧
        e '' room_m ⊆ O_m ∧ ContMDiff IM IY ∞ mode_m.imagField ∧
        tsupport mode_m.realField ∪ tsupport mode_m.imagField ⊆ room_m ∧
        SlowPair (grade₀ + 2) u c_ph ξ O_m
          (mode_m.realField ∘ (e.symm : X → M))
          (mode_m.imagField ∘ (e.symm : X → M))
          ((K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) * src_val) / (u : ℝ) ^ 3) ∧
        (∀ y ∈ e.target, ∀ v₁ v₂ : X,
          quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference mode_m.realField) y -
            (carrier y * integerReturnPrincipal j rows_m v₁ v₂ y).re = err_m y v₁ v₂) ∧
        ForcingJet grade₀ ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.property⟩ e.target e.target err_m
          ((C_err : ℝ) * site.amplitude ^ γ_err)) :
    Nonempty (EnlargedDrivenSlotSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx R_harm C_sub sub_exp freq K_slow C_err γ_err a) := by
  classical
  let e := site.chart o
  let L := site.withMaterialPhases phase wave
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
  let src_val := src.value site.amplitude site.δ tau i.val
  let u_eff : ℝ := Real.sqrt (site.δ / 2)
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hu_eff_pos : 0 < u_eff := Real.sqrt_pos.mpr (by positivity)
  have hu_eff_sq : u_eff ^ 2 = site.δ / 2 := Real.sq_sqrt (by positivity)
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  choose c_ph ξ O_m room_m mode_m err_m hpm using fun m : {m // m ∈ S_sub} ↦ hpieces m.val m.property
  let U_piece (m : SubIdx) : M → Y := if hm : m ∈ S_sub then (mode_m ⟨m, hm⟩).realField else 0
  let V_piece (m : SubIdx) : M → Y := if hm : m ∈ S_sub then (mode_m ⟨m, hm⟩).imagField else 0
  let E_piece (m : SubIdx) : X → ChartForm X := if hm : m ∈ S_sub then err_m ⟨m, hm⟩ else 0
  have hU_sm : ∀ m ∈ S_sub, ContMDiff IM IY ∞ (U_piece m) := fun m hm ↦ by
    simp only [U_piece, dite_eq_left hm]; exact (mode_m ⟨m, hm⟩).realSmooth
  have hV_sm : ∀ m ∈ S_sub, ContMDiff IM IY ∞ (V_piece m) := fun m hm ↦ by
    simp only [V_piece, dite_eq_left hm]; exact (hpm ⟨m, hm⟩).2.2.2.2.2.1
  let U_tot : M → Y := ∑ m ∈ S_sub, U_piece m
  let V_tot : M → Y := ∑ m ∈ S_sub, V_piece m
  have hU_tot_sm : ContMDiff IM IY ∞ U_tot := by
    have hEq : U_tot = fun x ↦ ∑ m ∈ S_sub, U_piece m x := funext fun x ↦ Finset.sum_apply x S_sub U_piece
    rw [hEq]; exact ContMDiff.sum hU_sm
  have hV_tot_sm : ContMDiff IM IY ∞ V_tot := by
    have hEq : V_tot = fun x ↦ ∑ m ∈ S_sub, V_piece m x := funext fun x ↦ Finset.sum_apply x S_sub V_piece
    rw [hEq]; exact ContMDiff.sum hV_sm
  have hsupp_U : tsupport U_tot ⊆ room := by
    refine closure_minimal (fun y hy ↦ ?_) hcompRoom.isClosed
    by_contra hout
    refine hy ?_
    change (∑ m ∈ S_sub, U_piece m) y = 0
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    simp only [U_piece, dite_eq_left hm]
    exact image_eq_zero_of_notMem_tsupport fun hm' ↦
      hout ((hpm ⟨m, hm⟩).2.2.1 ((hpm ⟨m, hm⟩).2.2.2.2.2.2.1 (Or.inl hm')))
  have hsupp_V : tsupport V_tot ⊆ room := by
    refine closure_minimal (fun y hy ↦ ?_) hcompRoom.isClosed
    by_contra hout
    refine hy ?_
    change (∑ m ∈ S_sub, V_piece m) y = 0
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    simp only [V_piece, dite_eq_left hm]
    exact image_eq_zero_of_notMem_tsupport fun hm' ↦
      hout ((hpm ⟨m, hm⟩).2.2.1 ((hpm ⟨m, hm⟩).2.2.2.2.2.2.1 (Or.inr hm')))
  have hroom_tgt : e '' room ⊆ e.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_source (site.inside o (hroomWin hy))
  -- Movement `NativePacketBound` summed across `m ∈ S_sub`
  let speedRaw := (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) * src_val)
  let baseMov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (speedRaw / u_eff ^ 3)
  have hspeedRaw0 : 0 ≤ speedRaw :=
    mul_nonneg (NNReal.coe_nonneg K_slow) (mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (src.value_nonneg site.positive.le hδpos.le tau i.val))
  have hT0 : 0 ≤ site.transition grade₀ :=
    zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside grade₀).1
  have hbaseMov0 : 0 ≤ baseMov :=
    mul_nonneg (harmonicObservedMovementFactor_nonneg grade₀ hT0 freq)
      (div_nonneg hspeedRaw0 (pow_nonneg hu_eff_pos.le 3))
  have hu_eff_le : u_eff ≤ (u : ℝ) := by
    have hsq : u_eff ^ 2 ≤ (u : ℝ) ^ 2 := by rw [hu_eff_sq]; linarith [hclock]
    exact (sq_le_sq₀ hu_eff_pos.le u.property.le).mp hsq
  have hspeed_le : speedRaw / (u : ℝ) ^ 3 ≤ speedRaw / u_eff ^ 3 :=
    div_le_div_of_nonneg_left hspeedRaw0 (pow_pos hu_eff_pos 3)
      (pow_le_pow_left₀ hu_eff_pos.le hu_eff_le 3)
  have hnat_tot : ∀ b z, z ∈ site.obs b →
      NativePacketBound (site.chart b) z (grade₀ + 2) site.δ U_tot
        (if (site.chart b).symm z ∈ room then (C_sub : ℝ) * site.amplitude ^ (-sub_exp * par.β) * baseMov else 0) ∧
      NativePacketBound (site.chart b) z (grade₀ + 2) site.δ V_tot
        (if (site.chart b).symm z ∈ room then (C_sub : ℝ) * site.amplitude ^ (-sub_exp * par.β) * baseMov else 0) := by
    intro b z hz
    have hb : site.chart b ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
    have hz_tgt : z ∈ (site.chart b).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
    have hper (m : SubIdx) (hm : m ∈ S_sub) :
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (U_piece m)
          (if (site.chart b).symm z ∈ room then baseMov else 0) ∧
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (V_piece m)
          (if (site.chart b).symm z ∈ room then baseMov else 0) := by
      have hp := hpm ⟨m, hm⟩
      have h1 := slowPair_to_observed_native site o (mode_m ⟨m, hm⟩) hp.2.2.2.2.2.1
        hu1 hclock hp.1 hp.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
        (div_nonneg hspeedRaw0 (pow_nonneg hu_eff_pos.le 3))
        (hp.2.2.2.2.2.2.2.1.increase hspeed_le) b z hz
      have hle_if : (if (site.chart b).symm z ∈ room_m ⟨m, hm⟩ then baseMov else 0) ≤
          (if (site.chart b).symm z ∈ room then baseMov else 0) := by
        split_ifs with h1' h2' h2'
        · exact le_rfl
        · exact absurd (hp.2.2.1 h1') h2'
        · exact hbaseMov0
        · exact le_rfl
      simp only [U_piece, V_piece, dite_eq_left hm]
      exact ⟨⟨h1.1.1.trans hle_if, fun l hl ↦ (h1.1.2 l hl).trans hle_if⟩,
        ⟨h1.2.1.trans hle_if, fun l hl ↦ (h1.2.2 l hl).trans hle_if⟩⟩
    have hsumU := nativePacketBound_finset_sum (site.chart b) hb z hz_tgt (grade₀ + 2) site.δ hδpos.le
      S_sub U_piece (fun _ ↦ if (site.chart b).symm z ∈ room then baseMov else 0) hU_sm
      (fun m hm ↦ (hper m hm).1)
    have hsumV := nativePacketBound_finset_sum (site.chart b) hb z hz_tgt (grade₀ + 2) site.δ hδpos.le
      S_sub V_piece (fun _ ↦ if (site.chart b).symm z ∈ room then baseMov else 0) hV_sm
      (fun m hm ↦ (hper m hm).2)
    have hsum_le : (∑ _m ∈ S_sub, if (site.chart b).symm z ∈ room then baseMov else 0) ≤
        if (site.chart b).symm z ∈ room then (C_sub : ℝ) * site.amplitude ^ (-sub_exp * par.β) * baseMov else 0 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      split_ifs
      · exact mul_le_mul_of_nonneg_right hcardSub hbaseMov0
      · simp
    exact ⟨⟨hsumU.1.trans hsum_le, fun l hl ↦ (hsumU.2 l hl).trans hsum_le⟩,
      ⟨hsumV.1.trans hsum_le, fun l hl ↦ (hsumV.2 l hl).trans hsum_le⟩⟩
  -- Strain error summed over `m ∈ S_sub` on `e.target`!
  let err_tot : X → ChartForm X := fun y ↦ ∑ m ∈ S_sub, E_piece m y
  have hdef_tot : ∀ y ∈ e.target, ∀ v₁ v₂ : X,
      let row := Finsupp.single key k
      let carrier := materialIntegerPhase row (L.phase o) (L.wavelength o)
      let rows := quarticFoldedSourceRows j
        (U.carriers (L.phase o) (L.wavelength o))
        (V.carriers (L.phase o) (L.wavelength o))
        (Z.carriers (L.phase o) (L.wavelength o)) e e row i
        (fun z ↦ G.partition (mixedGridCell G.labels a) (e.symm z))
      quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference U_tot) y -
        (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = err_tot y v₁ v₂ := by
    intro y hy v₁ v₂ row carrier rows
    have hlin := quarticPacketComponent_linearStrain_finset_sum e he site.σ site.reference site.smooth
      S_sub U_piece hU_sm hy v₁ v₂
    have hprin : integerReturnPrincipal j rows v₁ v₂ y =
        ∑ m ∈ S_sub, integerReturnPrincipal j
          (quarticFoldedSourceRows j
            (U.carriers (L.phase o) (L.wavelength o))
            (V.carriers (L.phase o) (L.wavelength o))
            (Z.carriers (L.phase o) (L.wavelength o)) e e row i (ψ m)) v₁ v₂ y := by
      rw [← integerReturnPrincipal_mask_finset_sum]
      simp only [rows, integerReturnPrincipal, quarticFoldedSourceRows, hsumMask y hy]
      rfl
    rw [hlin, hprin, Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    dsimp only [err_tot]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [U_piece, E_piece, dite_eq_left hm]
    exact (hpm ⟨m, hm⟩).2.2.2.2.2.2.2.2.1 y hy v₁ v₂
  have hjet_tot : ForcingJet grade₀ ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.property⟩ e.target (e '' room) err_tot
      ((C_sub : ℝ) * site.amplitude ^ (-sub_exp * par.β) * ((C_err : ℝ) * site.amplitude ^ γ_err)) := by
    have hsumJ := forcingJet_finset_sum e.open_target Subset.rfl S_sub E_piece
      (fun _ ↦ (C_err : ℝ) * site.amplitude ^ γ_err) (fun m hm ↦ by
        simp only [E_piece, dite_eq_left hm]; exact (hpm ⟨m, hm⟩).2.2.2.2.2.2.2.2.2)
    have hsubJ := hsumJ.change_width (v := ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.property⟩) le_rfl Subset.rfl hroom_tgt
    refine hsubJ.increase ?_
    simp only [div_self (sq_pos_of_pos d.property).ne', max_self, one_pow, one_mul,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcardSub (mul_nonneg (NNReal.coe_nonneg C_err)
      (Real.rpow_nonneg site.positive.le _))
  exact ⟨{
    owner := o, key := key, k := k, hk_pos := hk_pos, orient := horient,
    d := d, u := u, hd1 := hd1, hdelta := hdelta, hpulse := hpulse, hclock := hclock,
    domain := e.target, room := room, openDomain := e.open_target, targetSub := Subset.rfl,
    compactRoom := hcompRoom, partInRoom := hpartInRoom, roomInWin := hroomWin,
    roomInDom := hroom_tgt, roomInOrigin := hroomOrig, roomInBall := hroomBall,
    posMode := ⟨U_tot, V_tot, hU_tot_sm⟩, imagSmooth := hV_tot_sm,
    modeSupp := union_subset hsupp_U hsupp_V, nativeBound := hnat_tot,
    ownerStrainError := ⟨err_tot, hdef_tot, hjet_tot⟩
  }⟩

/-! ### 4.5 Enlarged-Room End-to-End Consumers (`EnlargedDrivenStage`, `EnlargedHistoryHarmonicReceipts`, & `EnlargedBand0HighOrderHarmonicReceipts`) -/

/-- Enlarged cell-count coefficient matching `enlarged_history_fine_return_cells_beta`. -/
def enlargedCellCountCoeff (idx : Type*) [Fintype idx] (n : ℕ) (R_harm : ℝ≥0)
    (primary : ForcingSeedRate) : ℝ :=
  8 * ((Fintype.card idx : ℝ) * (2 * (R_harm : ℝ) + 5) ^ n) * (primary.coefficient : ℝ)

/-- Pre-state arbitrary-order harmonic receipt constant `harmonicVelocityFactor J freq * K_slow`. -/
def prestateHarmonicFixedOfOrder (J : ℕ) (freq K_slow : ℝ≥0) : ℝ≥0 :=
  harmonicVelocityFactor J freq * K_slow

omit [BoundarylessManifold IM M] [DecidableEq Cut] in
/-- **ENLARGED-ROOM END-TO-END CONSUMER 1 (`enlarged_driven_stage_of_slot_solves`)**:
Discharges ALL obligations of Coordinator's `Neon2TwoBandDrivenClosure.EnlargedDrivenStage`
(`harm, p, hsingle, hbill, hwin` — ZERO `localSourceSet` / `hloc`!) for BOTH Band-0 stages
(`sub_exp = 0, C_sub = 1`) AND Stage-2 mixed Band-0/Band-1 (`sub_exp = n, C_sub`)! -/
theorem enlarged_driven_stage_of_slot_solves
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
    (R_harm C_sub : ℝ≥0) (sub_exp : ℝ) (hsub_le : sub_exp ≤ (n : ℝ))
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmovGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let rates := fun t : Fin 3 ↦ (rawRates t).buffered
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
        j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
      let src := (book.1 i).positiveRate
      let cntCoeff := enlargedCellCountCoeff idx n R_harm prices.primaryCount * (C_sub : ℝ)
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      (3 * cntCoeff * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herrGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      let cntCoeff := enlargedCellCountCoeff idx n R_harm prices.primaryCount * (C_sub : ℝ)
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      (cntCoeff * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (prices.primaryCount.loss : ℝ) * (par.β + par.η) -
          ((n : ℝ) + sub_exp) * par.β) ≤ 1)
    (solves : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      EnlargedDrivenSlotSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx R_harm C_sub sub_exp freq K_slow C_err γ_err a) :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depth i
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
    let single := fun a : Fin G.count ↦ (mixedGridLabel G.labels a).support.card ≤ 1
    let win₀ : Cut → Set M := fun c ↦
      { y : M | y ∈ (site.chart (G.origin c)).source ∧
        site.chart (G.origin c) y ∈ closedBall (nativeGridCenter (origin (G.origin c)) mesh (cellIdx c))
          ((R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-par.β)) }
    ∃ (harm : QuarticComponentData n idx G.count) (p : Fin G.count → QuarticModeField n M),
      (∀ a (ha : single a), p a = (solves a ha).orientedMode) ∧
      (∀ a, single a →
        G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a)) ∧
      quarticModeBill live i.succ grade₀ harm single ∧
      (∀ a, single a → tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ win₀ (mixedGridCell G.labels a)) ∧
      (∀ a, single a → ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a)) := by
  intro live depth grade₀ win par single win₀
  let rates := fun t : Fin 3 ↦ (rawRates t).buffered
  let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
  let tau := par.β + par.η
  let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
    j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
  let src := (book.1 i).positiveRate
  let speedRaw : ℝ := (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
    src.value site.amplitude site.δ tau i.val)
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  let u_eff : ℝ := Real.sqrt (site.δ / 2)
  have hu_eff_pos : 0 < u_eff := Real.sqrt_pos.mpr (by positivity)
  have hu_eff_sq : u_eff ^ 2 = site.δ / 2 := Real.sq_sqrt (by positivity)
  let priceMov : ℝ := (C_sub : ℝ) * site.amplitude ^ (-sub_exp * par.β) *
    (harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (speedRaw / u_eff ^ 3))
  let priceErr : ℝ := forcingTransitionPrice (site.transition grade₀) grade₀ *
    ((C_sub : ℝ) * site.amplitude ^ (-sub_exp * par.β) * ((C_err : ℝ) * site.amplitude ^ γ_err))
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
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg C_sub) (Real.rpow_nonneg site.positive.le _))
      (mul_nonneg (harmonicObservedMovementFactor_nonneg grade₀ hT0 freq)
        (div_nonneg hspeedRaw0 (pow_nonneg hu_eff_pos.le 3)))
  have hpe0 : 0 ≤ priceErr :=
    mul_nonneg hCtr0 (mul_nonneg (mul_nonneg (NNReal.coe_nonneg C_sub) (Real.rpow_nonneg site.positive.le _))
      (mul_nonneg (NNReal.coe_nonneg C_err) (Real.rpow_nonneg site.positive.le _)))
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
  have hsingle_and_imag : ∀ (a : Fin G.count) (ha : single a),
      G.reads harm a ∧
      harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a) ∧
      ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a) := by
    intro a ha
    let S₁ := solves a ha
    let row := Finsupp.single S₁.key S₁.k
    have hsrc : S₁.room ⊆ (site.chart S₁.owner).source := S₁.roomInWin.trans (site.inside S₁.owner)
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
    have hnat : ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).realField (harm.packetValue b z a) ∧
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a) := by
      intro b z hz
      obtain ⟨hR, hI⟩ := S₁.nativeBound b z hz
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
          S₁.posMode S₁.hd1 S₁.hdelta hw_ne S₁.openDomain S₁.targetSub S₁.roomInWin S₁.roomInDom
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
    let rad := (R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-par.β)
    let cells := Finset.univ.filter (fun c : Cut ↦
      (tsupport (G.partition c)).Nonempty ∧
      site.chart (G.origin c) x ∈ closedBall (nativeGridCenter (origin (G.origin c)) mesh (cellIdx c)) rad)
    let active := Finset.univ.filter (fun a : Fin G.count ↦
      ∃ ha : single a, x ∈ (solves a ha).room)
    let baseCntCoeff := enlargedCellCountCoeff idx n R_harm prices.primaryCount
    have hcard : (active.card : ℝ) ≤
        baseCntCoeff * site.amplitude ^ (-(prices.primaryCount.loss : ℝ) * tau - (n : ℝ) * par.β) := by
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
      have hcells := enlarged_history_fine_return_cells_beta site phase wave G cover rooms par.β tau
        par.beta_pos.le R_harm prices.primaryCount charged lossBound origin mesh cellIdx uniqueCell x
      exact (Nat.cast_le.mpr hsub).trans hcells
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
    have hLsum_le : ((prices.primaryCount.loss : ℝ) + (src.loss : ℝ)) ≤ Ktot := by
      apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ i))
      dsimp only [inv, nativeGridParameterLoss]
      have hsl : (src.loss : ℝ) = ((book.1 i).loss : ℝ) := rfl
      have h1le : (1 : ℝ) ≤ ((i.val + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.val + 2 by omega)
      rw [hsl]; nlinarith only [h1le, prices.primaryCount.loss.property]
    have hLfee : ((prices.primaryCount.loss : ℝ) + (src.loss : ℝ)) * tau ≤ blockExponent r / 160 :=
      (mul_le_mul_of_nonneg_right hLsum_le hτ0).trans
        (physicalSamplingParameters_stage_total_fee n r Ktot hK0)
    have hcnt0 : 0 ≤ baseCntCoeff * (C_sub : ℝ) := by
      unfold baseCntCoeff enlargedCellCountCoeff; positivity
    have hnmul : (n : ℝ) + sub_exp ≤ 2 * (n : ℝ) := by linarith
    have hpow_comb :
        site.amplitude ^ (-(prices.primaryCount.loss : ℝ) * tau - (n : ℝ) * par.β) *
          site.amplitude ^ (-sub_exp * par.β) =
        site.amplitude ^ (-(prices.primaryCount.loss : ℝ) * tau - ((n : ℝ) + sub_exp) * par.β) := by
      rw [← Real.rpow_add site.positive]; congr 1; ring
    have hsqrt_le : (Real.sqrt site.amplitude) ^ (i.succ.val + 1) ≤ (Real.sqrt site.amplitude) ^ 2 :=
      pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr site.small)
        (by simp only [Fin.val_succ]; omega)
    constructor
    · rw [hsum_mov]
      have hsq_exp : (Real.sqrt site.amplitude) ^ (i.succ.val + 1) =
          (Real.sqrt site.amplitude) ^ 2 * (Real.sqrt site.amplitude) ^ (i.succ.val - 1) := by
        rw [← pow_add]; congr 1; simp only [Fin.val_succ]; omega
      have hrhs_eq :
          site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) =
            (Real.sqrt site.amplitude) ^ (i.succ.val - 1) * site.amplitude ^ (1 - 1 / 40 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast site.positive.le, ← Real.rpow_add site.positive]
        congr 1
        have h1 : ((i.succ.val - 1 : ℕ) : ℝ) = (i.succ.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by simp only [Fin.val_succ]; omega), Nat.cast_one]
        rw [h1]; ring
      change (Real.sqrt site.amplitude) ^ (i.succ.val + 1) * ((active.card : ℝ) * priceMov) ≤
        site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) * site.δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2)
      have hL_rew : (Real.sqrt site.amplitude) ^ (i.succ.val + 1) * ((active.card : ℝ) * priceMov) =
          (Real.sqrt site.amplitude) ^ (i.succ.val - 1) *
            ((Real.sqrt site.amplitude) ^ 2 * ((active.card : ℝ) * priceMov)) := by
        rw [hsq_exp]; ring
      have hR_rew : site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) * site.δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2) =
          (Real.sqrt site.amplitude) ^ (i.succ.val - 1) *
            (site.amplitude ^ (1 - 1 / 40 : ℝ) * site.δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2)) := by
        rw [hrhs_eq]; ring
      rw [hL_rew, hR_rew]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.sqrt_nonneg _) _)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hpm0)
        (pow_nonneg (Real.sqrt_nonneg _) _)).trans ?_
      have hclock_eff : site.δ ≤ 2 * u_eff ^ 2 := by rw [hu_eff_sq]; linarith
      have hstep := enlarged_raw_movement_bill_of_margin (i := i) par
        site.positive site.small hδpos hu_eff_pos hclock_eff hcnt0 hCmov0
        (NNReal.coe_nonneg src.coefficient) hnmul hLfee hmovGate
      refine le_trans (le_of_eq ?_) hstep
      dsimp only [live, MixedPhysicalSite.withMaterialPhases, priceMov, speedRaw, ForcingSeedRate.value, tau]
      calc
        (Real.sqrt site.amplitude) ^ 2 *
            (baseCntCoeff * site.amplitude ^ (-(prices.primaryCount.loss : ℝ) * (par.β + par.η) - (n : ℝ) * par.β) *
              ((C_sub : ℝ) * site.amplitude ^ (-sub_exp * par.β) *
                (harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq *
                  ((K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) *
                    ((src.coefficient : ℝ) * site.amplitude ^ (-(src.loss : ℝ) * (par.β + par.η)) *
                      site.δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2))) / u_eff ^ 3))))
          = (Real.sqrt site.amplitude) ^ 2 *
              ((baseCntCoeff * (C_sub : ℝ) *
                (site.amplitude ^ (-(prices.primaryCount.loss : ℝ) * (par.β + par.η) - (n : ℝ) * par.β) *
                  site.amplitude ^ (-sub_exp * par.β))) *
                (harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ) *
                  (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) *
                    ((src.coefficient : ℝ) * site.amplitude ^ (-(src.loss : ℝ) * (par.β + par.η)) *
                      site.δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2))) / u_eff ^ 3)) := by ring
        _ = _ := by rw [hpow_comb]
    · intro deg _
      rw [hsum_err deg]
      refine (mul_le_mul hsqrt_le (mul_le_mul_of_nonneg_right hcard hpe0)
        (mul_nonneg (Nat.cast_nonneg _) hpe0) (pow_nonneg (Real.sqrt_nonneg _) _)).trans ?_
      have hstep := enlarged_single_letter_error_bill_of_margin
        site.positive site.small hcnt0 hCtr0 (NNReal.coe_nonneg C_err) herrGate
      refine le_trans (le_of_eq ?_) hstep
      dsimp only [priceErr, tau]
      calc
        (Real.sqrt site.amplitude) ^ 2 *
            (baseCntCoeff * site.amplitude ^ (-(prices.primaryCount.loss : ℝ) * (par.β + par.η) - (n : ℝ) * par.β) *
              (forcingTransitionPrice (site.transition grade₀) grade₀ *
                ((C_sub : ℝ) * site.amplitude ^ (-sub_exp * par.β) * ((C_err : ℝ) * site.amplitude ^ γ_err))))
          = (Real.sqrt site.amplitude) ^ 2 *
              ((baseCntCoeff * (C_sub : ℝ) *
                (site.amplitude ^ (-(prices.primaryCount.loss : ℝ) * (par.β + par.η) - (n : ℝ) * par.β) *
                  site.amplitude ^ (-sub_exp * par.β))) *
                (forcingTransitionPrice (site.transition grade₀) grade₀ * ((C_err : ℝ) * site.amplitude ^ γ_err))) := by ring
        _ = _ := by rw [hpow_comb]
  have hwinSupp : ∀ a, single a →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ win₀ (mixedGridCell G.labels a) := by
    intro a ha y hy
    rw [show p a = (solves a ha).orientedMode from dite_eq_left ha] at hy
    have hmem : y ∈ (solves a ha).room := (solves a ha).orientedMode_fields.2.2.2 hy
    exact ⟨(solves a ha).roomInOrigin y hmem, (solves a ha).roomInBall y hmem⟩
  exact ⟨harm, p, fun a ha ↦ dite_eq_left ha,
    fun a ha ↦ ⟨(hsingle_and_imag a ha).1, (hsingle_and_imag a ha).2.1⟩,
    hbill, hwinSupp, fun a ha ↦ (hsingle_and_imag a ha).2.2⟩

omit [BoundarylessManifold IM M] [DecidableEq Cut] in
/-- **ENLARGED-ROOM END-TO-END CONSUMER 2 (Band-0 `RawDrivenOwnerSolve` → `EnlargedDrivenStage`)**:
Specializes `enlarged_driven_stage_of_slot_solves` to Band-0 `RawDrivenOwnerSolve` (`C_sub = 1, sub_exp = 0`). -/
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
    (R_harm : ℝ≥0) (grade_hi : ℕ)
    (hgrade_ge : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i ≤ grade_hi)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmovGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let rates := fun t : Fin 3 ↦ (rawRates t).buffered
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
        j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
      let src := (book.1 i).positiveRate
      let cntCoeff := enlargedCellCountCoeff idx n R_harm prices.primaryCount * (1 : ℝ)
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      (3 * cntCoeff * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herrGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      let cntCoeff := enlargedCellCountCoeff idx n R_harm prices.primaryCount * (1 : ℝ)
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      (cntCoeff * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (prices.primaryCount.loss : ℝ) * (par.β + par.η) -
          ((n : ℝ) + 0) * par.β) ≤ 1)
    (solves : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx R_harm grade_hi freq K_slow C_err γ_err a) :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depth i
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
    let single := fun a : Fin G.count ↦ (mixedGridLabel G.labels a).support.card ≤ 1
    let win₀ : Cut → Set M := fun c ↦
      { y : M | y ∈ (site.chart (G.origin c)).source ∧
        site.chart (G.origin c) y ∈ closedBall (nativeGridCenter (origin (G.origin c)) mesh (cellIdx c))
          ((R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-par.β)) }
    ∃ (harm : QuarticComponentData n idx G.count) (p : Fin G.count → QuarticModeField n M),
      (∀ a (ha : single a), p a = (solves a ha).orientedMode) ∧
      (∀ a, single a →
        G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a)) ∧
      quarticModeBill live i.succ grade₀ harm single ∧
      (∀ a, single a → tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ win₀ (mixedGridCell G.labels a)) ∧
      (∀ a, single a → ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a)) :=
  enlarged_driven_stage_of_slot_solves (q := q) j dual basis site phase wave G r m₀ rawRates cost
    cover rooms origin mesh cellIdx uniqueCell sourceBody charged lossBound R_harm 1 0
    (Nat.cast_nonneg n) freq K_slow C_err γ_err hmovGate herrGate
    (fun a ha ↦ rawDrivenOwnerSolve_to_enlargedDrivenSlotSolve hgrade_ge 1 le_rfl le_rfl (solves a ha))

omit [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq Cut] in
/-- **ENLARGED-ROOM END-TO-END CONSUMER 3 (`raw_driven_enlarged_harmonic_receipts`)**:
Exact match to Coordinator's `Neon2Band0HighOrderReturn.EnlargedHistoryHarmonicReceipts`
at `grade₀ + 2` (with enlarged cell radius `R_harm * mesh * h ^ (-par.β)`,
`fixed := prestateHarmonicFixed n r m₀ t freq K_slow`, `growth := prestateDrivenGrowth = 3`)! -/
theorem raw_driven_enlarged_harmonic_receipts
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
    (R_harm : ℝ≥0) (grade_hi : ℕ)
    (hgrade_ge : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc ≤ grade_hi)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (solves : ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
      RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx R_harm grade_hi freq K_slow C_err γ_err b)
    (hp : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1), p b = (solves b hb).orientedMode) :
    let live := site.withMaterialPhases phase wave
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
    ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      let c := mixedGridCell A.spectrum.labels a
      let o := A.spectrum.origin c
      ∃ (owner : idx) (domain sample : Set X) (u : Pos) (f : ℝ),
        let e := site.chart owner
        let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase owner) (live.wavelength owner)
        IsOpen domain ∧ sample ⊆ domain ∧ domain ⊆ e.target ∧
        e.symm '' sample ⊆ site.window owner ∧
        (∀ y ∈ tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField,
          site.chart o y ∈ closedBall (nativeGridCenter (origin o) mesh (cellIdx c))
            ((R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-par.β))) ∧
        tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' sample ∧
        site.δ ≤ 2 * (u : ℝ) ^ 2 ∧
        ForcingJet (grade₀ + 2) u domain sample (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) f ∧
        ForcingJet (grade₀ + 2) u domain sample (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) f ∧
        (u : ℝ) ^ 3 * f ≤ src.value site.amplitude site.δ tau t.val *
          site.amplitude ^ (-(prestateDrivenGrowth : ℝ) * tau) *
          (prestateHarmonicFixed n r m₀ t freq K_slow : ℝ) := by
  intro live depth grade₀ rates win prices par tau book src a ha
  dsimp only
  obtain ⟨b, hcell, hlab, hmode, _⟩ := retained a ha
  have hb : (mixedGridLabel G.labels b).support.card ≤ 1 := hlab ▸ ha
  let S₁ := solves b hb
  have horig : A.spectrum.origin (mixedGridCell A.spectrum.labels a) = G.origin (mixedGridCell G.labels b) := by
    have hO := congrArg (fun H : RegisteredGridSpectrum live U V Z t.castSucc Cut ↦ H.origin) same
    exact (congrFun hO (mixedGridCell A.spectrum.labels a)).trans (congrArg G.origin hcell)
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
  have hslow0 := slowPair_lower_order (Nat.add_le_add_right hgrade_ge 2) S₁.slowEnvelope
  have hvel := slowPair_to_historyModeVelocity_jets site phase wave S₁.owner (grade := grade₀)
    S₁.key S₁.k S₁.hk_pos (mixedGridLabel G.labels b) S₁.orient S₁.u S₁.hu1 S₁.center S₁.ξ S₁.hfreq
    S₁.openDomain S₁.targetSub (by rw [S₁.hwave]; exact S₁.hpulse) S₁.affinePhase S₁.posMode
    hspeed0 hslow0 A.output.weight A.output.label a hlab hre_eq him_eq
  have hre_sub : ForcingJet (grade₀ + 2) S₁.u S₁.domain S₁.sample
      (fun x ↦ (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label (live.phase S₁.owner) (live.wavelength S₁.owner))
        (site.chart S₁.owner) x (some a)).1) fee := by
    simpa only [div_self S₁.u.property.ne', max_self, one_pow, one_mul] using
      hvel.1.change_width (v := S₁.u) le_rfl Subset.rfl S₁.sampleSub
  have him_sub : ForcingJet (grade₀ + 2) S₁.u S₁.domain S₁.sample
      (fun x ↦ (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label (live.phase S₁.owner) (live.wavelength S₁.owner))
        (site.chart S₁.owner) x (some a)).2) fee := by
    simpa only [div_self S₁.u.property.ne', max_self, one_pow, one_mul] using
      hvel.2.change_width (v := S₁.u) le_rfl Subset.rfl S₁.sampleSub
  have hsuppA : tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ S₁.room := by
    rw [hmode, hp b hb]; exact S₁.orientedMode_fields.2.2.2
  have hcube : (S₁.u : ℝ) ^ 3 * fee ≤
      src.value site.amplitude site.δ tau t.val *
        site.amplitude ^ (-(prestateDrivenGrowth : ℝ) * tau) *
        (prestateHarmonicFixed n r m₀ t freq K_slow : ℝ) := by
    refine le_of_eq ?_
    have hu0 : (S₁.u : ℝ) ≠ 0 := S₁.u.property.ne'
    have h3 : (prestateDrivenGrowth : ℝ) = 3 := rfl
    rw [h3]
    dsimp only [fee, speed, speedRaw, prestateHarmonicFixed, grade₀, depth]
    push_cast; field_simp [hu0]
  refine ⟨S₁.owner, S₁.domain, S₁.sample, S₁.u, fee,
    S₁.openDomain, S₁.sampleSub, S₁.targetSub,
    (Set.image_mono S₁.sampleSub).trans S₁.domainInWindow, ?_, hsuppA.trans S₁.roomInSample,
    S₁.hclock, hre_sub, him_sub, hcube⟩
  intro y hy
  rw [horig, hcell]
  exact S₁.roomInBall y (hsuppA hy)

omit [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq Cut] in
/-- **ENLARGED-ROOM END-TO-END CONSUMER 4 (`raw_driven_enlarged_band0_highOrder_receipts`)**:
Exact match to Coordinator's `Neon2Band0HighOrderReturn.EnlargedBand0HighOrderHarmonicReceipts`
at **ANY** post-`par` order `J_target ≤ grade_hi + 2` (with ZERO `J_target`-growth in `h`-exponent:
`growth = prestateDrivenGrowth = 3`, `site.amplitude ^ blockExponent r ≤ 2 * (u : ℝ) ^ 2`,
`fixed := prestateHarmonicFixedOfOrder grade_hi freq K_slow`, and enlarged cell ball
`R_harm * mesh * h ^ (-par.β)`)! -/
theorem raw_driven_enlarged_band0_highOrder_receipts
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
    (R_harm : ℝ≥0) (grade_hi J_target : ℕ) (hJle : J_target ≤ grade_hi + 2)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (solves : ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
      RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx R_harm grade_hi freq K_slow C_err γ_err b)
    (hband0 : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1),
      wave (solves b hb).key = site.amplitude ^ blockExponent r)
    (hp : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1), p b = (solves b hb).orientedMode) :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let rates := fun l : Fin 3 ↦ (rawRates l).buffered
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
    let tau := par.β + par.η
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
    let src := (book.1 t.castSucc).positiveRate
    ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      let c := mixedGridCell A.spectrum.labels a
      let o := A.spectrum.origin c
      ∃ (owner : idx) (domain sample : Set X) (u : Pos) (f : ℝ),
        let e := site.chart owner
        let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase owner) (live.wavelength owner)
        IsOpen domain ∧ sample ⊆ domain ∧ domain ⊆ e.target ∧
        e.symm '' sample ⊆ site.window owner ∧
        (∀ y ∈ tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField,
          site.chart o y ∈ closedBall (nativeGridCenter (origin o) mesh (cellIdx c))
            ((R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-par.β))) ∧
        tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' sample ∧
        site.amplitude ^ blockExponent r ≤ 2 * (u : ℝ) ^ 2 ∧
        ForcingJet J_target u domain sample (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) f ∧
        ForcingJet J_target u domain sample (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) f ∧
        (u : ℝ) ^ 3 * f ≤ src.value site.amplitude site.δ tau t.val *
          site.amplitude ^ (-(prestateDrivenGrowth : ℝ) * tau) *
          (prestateHarmonicFixedOfOrder grade_hi freq K_slow : ℝ) := by
  intro live depth rates win prices par tau book src a ha
  dsimp only
  obtain ⟨b, hcell, hlab, hmode, _⟩ := retained a ha
  have hb : (mixedGridLabel G.labels b).support.card ≤ 1 := hlab ▸ ha
  let S₁ := solves b hb
  have horig : A.spectrum.origin (mixedGridCell A.spectrum.labels a) = G.origin (mixedGridCell G.labels b) := by
    have hO := congrArg (fun H : RegisteredGridSpectrum live U V Z t.castSucc Cut ↦ H.origin) same
    exact (congrFun hO (mixedGridCell A.spectrum.labels a)).trans (congrArg G.origin hcell)
  let speedRaw : ℝ := (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
    src.value site.amplitude site.δ tau t.val)
  let speed : ℝ := speedRaw / (S₁.u : ℝ) ^ 3
  let fee : ℝ := (harmonicVelocityFactor grade_hi freq : ℝ) * speed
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
  have hvel := slowPair_to_historyModeVelocity_jets site phase wave S₁.owner (grade := grade_hi)
    S₁.key S₁.k S₁.hk_pos (mixedGridLabel G.labels b) S₁.orient S₁.u S₁.hu1 S₁.center S₁.ξ S₁.hfreq
    S₁.openDomain S₁.targetSub (by rw [S₁.hwave]; exact S₁.hpulse) S₁.affinePhase S₁.posMode
    hspeed0 S₁.slowEnvelope A.output.weight A.output.label a hlab hre_eq him_eq
  have hre_sub : ForcingJet J_target S₁.u S₁.domain S₁.sample
      (fun x ↦ (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label (live.phase S₁.owner) (live.wavelength S₁.owner))
        (site.chart S₁.owner) x (some a)).1) fee := by
    simpa only [div_self S₁.u.property.ne', max_self, one_pow, one_mul] using
      hvel.1.change_width (v := S₁.u) hJle Subset.rfl S₁.sampleSub
  have him_sub : ForcingJet J_target S₁.u S₁.domain S₁.sample
      (fun x ↦ (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label (live.phase S₁.owner) (live.wavelength S₁.owner))
        (site.chart S₁.owner) x (some a)).2) fee := by
    simpa only [div_self S₁.u.property.ne', max_self, one_pow, one_mul] using
      hvel.2.change_width (v := S₁.u) hJle Subset.rfl S₁.sampleSub
  have hsuppA : tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ S₁.room := by
    rw [hmode, hp b hb]; exact S₁.orientedMode_fields.2.2.2
  have hband0_u : site.amplitude ^ blockExponent r ≤ 2 * (S₁.u : ℝ) ^ 2 := by
    have hd2 : (S₁.d : ℝ) ^ 2 = site.amplitude ^ blockExponent r := by
      rw [← S₁.hwave]; exact hband0 b hb
    have hk4 : (S₁.k : ℝ) ≤ 4 := by exact_mod_cast S₁.hk_le
    have h2d : 2 * (S₁.d : ℝ) ^ 2 ≤ 4 * (S₁.u : ℝ) ^ 2 := by
      rw [← S₁.hpulse]; exact mul_le_mul_of_nonneg_right hk4 (sq_nonneg _)
    linarith
  have hcube : (S₁.u : ℝ) ^ 3 * fee ≤
      src.value site.amplitude site.δ tau t.val *
        site.amplitude ^ (-(prestateDrivenGrowth : ℝ) * tau) *
        (prestateHarmonicFixedOfOrder grade_hi freq K_slow : ℝ) := by
    refine le_of_eq ?_
    have hu0 : (S₁.u : ℝ) ≠ 0 := S₁.u.property.ne'
    have h3 : (prestateDrivenGrowth : ℝ) = 3 := rfl
    rw [h3]
    dsimp only [fee, speed, speedRaw, prestateHarmonicFixedOfOrder]
    push_cast; field_simp [hu0]
  refine ⟨S₁.owner, S₁.domain, S₁.sample, S₁.u, fee,
    S₁.openDomain, S₁.sampleSub, S₁.targetSub,
    (Set.image_mono S₁.sampleSub).trans S₁.domainInWindow, ?_, hsuppA.trans S₁.roomInSample,
    hband0_u, hre_sub, him_sub, hcube⟩
  intro y hy
  rw [horig, hcell]
  exact S₁.roomInBall y (hsuppA hy)

omit [CompactSpace M] [BoundarylessManifold IM M] in
/-- **ONE-CAP PRE-STATE MASTER CLOSURE (`exists_prestate_enlarged_harmonic_cap`)**:
Given pre-state `(R_harm, C_sub, sub_exp ≤ n, K_slow, C_err, entryCap)` from Option B,
constructs ONE SINGLE strictly pre-state `masterCap : Pos` such that for ANY `site` with
`site.amplitude ≤ masterCap`, ALL THREE gates (`entryCap`, `hmovGate`, `herrGate`) hold
simultaneously for BOTH Band-0 (`sub_exp = 0`) AND Stage-2 Band-1 (`sub_exp = n`)! -/
theorem exists_prestate_enlarged_harmonic_cap
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (i : Fin 3)
    (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (R_harm C_sub : ℝ≥0) (sub_exp : ℝ) (hsub_le : sub_exp ≤ (n : ℝ))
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
    let cntCoeff := enlargedCellCountCoeff idx n R_harm prices.primaryCount * (C_sub : ℝ)
    let γ_err := registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
      (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ)
    ∃ masterCap : Pos,
      (masterCap : ℝ) ≤ (entryCap : ℝ) ∧
      ∀ (site : MixedPhysicalSite Key idx n M),
        site.atlas = atlas → site.window = win.window →
        site.amplitude ≤ (masterCap : ℝ) →
        site.amplitude ≤ (entryCap : ℝ) ∧
        (3 * cntCoeff *
            (harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)) *
            (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1 ∧
        (cntCoeff * forcingTransitionPrice (site.transition grade₀) grade₀ * (C_err : ℝ)) *
            site.amplitude ^ (γ_err - 9 / 8 - (prices.primaryCount.loss : ℝ) * (par.β + par.η) -
              ((n : ℝ) + sub_exp) * par.β) ≤ 1 := by
  intro depthG depth grade₀ rates prices par book src cntCoeff γ_err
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
  have hcnt0 : 0 ≤ cntCoeff := by unfold cntCoeff enlargedCellCountCoeff; positivity
  let K_mov : ℝ := 3 * cntCoeff * C_mov * (src.coefficient : ℝ)
  let K_err : ℝ := cntCoeff * C_tr * (C_err : ℝ)
  have hKmov0 : 0 ≤ K_mov := by positivity
  have hKerr0 : 0 ≤ K_err := by positivity
  let inv := nativeGridParameterLoss (κ := Key) («ι» := idx) (q := q) (M := M)
    j dual basis r m₀ rates prices (nativeGridCountRate idx n)
  let Ktot := feedbackLossTotal Finset.univ inv
  have hK0 : 0 ≤ Ktot := feedbackLossTotal_nonneg _ _
  have hLsum_le : ((prices.primaryCount.loss : ℝ) + (src.loss : ℝ)) ≤ Ktot := by
    apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ i))
    dsimp only [inv, nativeGridParameterLoss]
    have hsl : (src.loss : ℝ) = ((book.1 i).loss : ℝ) := rfl
    have h1le : (1 : ℝ) ≤ ((i.val + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.val + 2 by omega)
    rw [hsl]; nlinarith only [h1le, prices.primaryCount.loss.property]
  have hLfee : ((prices.primaryCount.loss : ℝ) + (src.loss : ℝ)) * (par.β + par.η) ≤ 1 / 160 :=
    (mul_le_mul_of_nonneg_right hLsum_le (add_nonneg par.beta_pos.le par.eta_pos.le)).trans
      (physicalSamplingParameters_total_fee n r Ktot hK0)
  rw [add_mul] at hLfee
  have hγ := late_exponent_unconditional_lower par (rfl : depth = 2 * depthG + 1)
  have hi_le : (i.val : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
  have hdet := par.determinant_loss
  unfold physicalFeedbackMargin at hdet
  have hhe : blockExponent r ≤ 1 / 32768 := blockExponent_le r
  have h2nβ : ((n : ℝ) + sub_exp) * par.β ≤ 1 / 1250 := by
    have h1 : 2 * (n : ℝ) * par.β ≤ blockExponent r / 1250 := by linarith [par.eta_pos]
    have h2 : ((n : ℝ) + sub_exp) * par.β ≤ 2 * (n : ℝ) * par.β :=
      mul_le_mul_of_nonneg_right (by linarith) par.beta_pos.le
    linarith
  have hε_err : 0 < γ_err - 9 / 8 - (prices.primaryCount.loss : ℝ) * (par.β + par.η) -
      ((n : ℝ) + sub_exp) * par.β := by
    dsimp only [γ_err]
    linarith
  let movCap : Pos := ⟨fixedSourceThreshold K_mov (1 / 80 : ℝ) 1,
    (fixedSourceThreshold_spec hKmov0 (by norm_num) zero_lt_one).1⟩
  let errCap : Pos := ⟨fixedSourceThreshold K_err
      (γ_err - 9 / 8 - (prices.primaryCount.loss : ℝ) * (par.β + par.η) - ((n : ℝ) + sub_exp) * par.β) 1,
    (fixedSourceThreshold_spec hKerr0 hε_err zero_lt_one).1⟩
  let masterCap : Pos := ⟨min (entryCap : ℝ) (min (movCap : ℝ) (errCap : ℝ)),
    lt_min entryCap.property (lt_min movCap.property errCap.property)⟩
  refine ⟨masterCap, min_le_left _ _, ?_⟩
  intro site hatlas hwin hamp
  have hT_eq : site.transition grade₀ = T_tr := by
    cases hatlas
    cases win with
    | mk ww wc wi =>
      dsimp only at hwin; subst hwin; rfl
  have hentry : site.amplitude ≤ (entryCap : ℝ) := hamp.trans (min_le_left _ _)
  have hmov_cap : site.amplitude ≤ (movCap : ℝ) := (hamp.trans (min_le_right _ _)).trans (min_le_left _ _)
  have herr_cap : site.amplitude ≤ (errCap : ℝ) := (hamp.trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨hentry, ?_, ?_⟩
  · rw [hT_eq]
    have hsp := (fixedSourceThreshold_spec hKmov0 (by norm_num : (0 : ℝ) < 1 / 80) zero_lt_one).2.2
      site.amplitude 1 site.positive hmov_cap zero_lt_one le_rfl 1 le_rfl K_mov hKmov0 le_rfl
    rw [mul_comm]
    simpa only [one_mul, pow_one] using hsp
  · rw [hT_eq]
    have hsp := (fixedSourceThreshold_spec hKerr0 hε_err zero_lt_one).2.2
      site.amplitude 1 site.positive herr_cap zero_lt_one le_rfl 1 le_rfl K_err hKerr0 le_rfl
    rw [mul_comm]
    simpa only [one_mul, pow_one] using hsp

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
#print axioms prestateOptionBSeedFactor
#print axioms prestateOptionBBallRoomEntry
#print axioms slot_nested_gates_and_clock
#print axioms owner_retuned_strain_on_ball
#print axioms delayed_placement_to_ownerStrainError_on_ball
#print axioms raw_driven_subpiece_of_room_and_mask_source
#print axioms raw_driven_ownerSolve_of_room_and_folded_source
#print axioms rawDrivenOwnerSolve_to_enlargedDrivenSlotSolve
#print axioms raw_driven_subpartition_to_enlargedDrivenSlotSolve
#print axioms enlarged_driven_stage_of_slot_solves
#print axioms raw_driven_harmonic_complete_split_package
#print axioms raw_driven_enlarged_harmonic_receipts
#print axioms raw_driven_enlarged_band0_highOrder_receipts
#print axioms exists_prestate_enlarged_harmonic_cap

end CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
end
