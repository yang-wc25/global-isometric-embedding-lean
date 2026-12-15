import CriticalEmbedding.Feedback.NeonHarmonicModeSolver
import CriticalEmbedding.Feedback.ActualTerminalDelayed
import CriticalEmbedding.Feedback.ActualTerminalFirstSplit
import CriticalEmbedding.Feedback.ActualTerminalInjection
import CriticalEmbedding.Feedback.ActualTerminalTable
import CriticalEmbedding.Feedback.ActualTerminalExit
import CriticalEmbedding.Feedback.ActualTerminalFineEntry
import CriticalEmbedding.Feedback.SlowSynthesis
import CriticalEmbedding.Feedback.HistoryHermitePlacement
import CriticalEmbedding.Feedback.HistoryFineReturnCells

/-! # Delayed-terminal Hermite instantiation and pre-state budget discharge for single-letter harmonics

Closes the Round 5 gap identified in `NeonHarmonicModeSolver`: constructs concrete
`HarmonicSlotSolution` records for retained single-letter slots (at ANY stage `i : Fin 3`, both
`±row` orientations) directly from the repository's delayed-terminal Hermite iteration
(`MaterialHaarRoom.registered_actual_delayed_terminal_placement`, `registered_terminal_first_split`,
`registered_terminal_injection`, `registered_terminal_paid_table`, `SpatialProjectedRetune`),
discharges ALL THREE numerical fee/velocity budgets (`valFee` movement, `errFee` error, and
demodulated cubic velocity cap with explicit pre-state `(fixed, growth)` satisfying
`growth ≤ 2 * nativeGridFeedbackDepth n r + 3`) from ONE pre-chosen amplitude cap `h ≤ cap`, and
wires directly into both `harmonic_mode_solver_complete_split_and_propagate` and
`stage0_physicalBand_harmonic_solver`!

* **Section 1 (Parameter-stripped `SlowPair` lift for delayed-terminal placement)**:
  - `normalRowLiftPrice`: pre-state constant for lifting a normal forced row `(R, I)`.
  - `normal_forced_slowPair`: proves `SlowPair` for the pure-normal forced edge `(w₀, z₀)` of
    `registered_terminal_first_split` via `registered_fine_position_normal`.
  - `homogeneous_edge_slowPair`: proves `SlowPair` for each homogeneous edge `(U_hom r, V_hom r)`
    using ONLY `k = 0` in `RegisteredProfileCosts` (no dummy higher moment hypotheses).
  - `delayed_terminal_placement_slowPair`: combines both parts via `registered_terminal_first_split`
    to prove `SlowPair` for `(∑ r, U r, ∑ r, V r)` with exact constant
    `(P_lift * ∑ r, E_prof r + u * (P_norm * M_row)) / u^3` (exact `u^3` cancellation!).
* **Section 2 (General-stage `owner_retuned_strain_any_stage` & concrete `HarmonicSlotSolution`)**:
  - `owner_retuned_strain_any_stage`: generalizes `SpatialProjectedRetune.owner_retuned_strain`
    from `i = 0` to ALL stages `i : Fin 3` and arbitrary `U, V₀, Z`.
  - `terminal_remainder_jet_of_paid_table`: chains `registered_terminal_paid_table` +
    `registered_delayed_last_remainder` into the terminal remainder `ForcingJet`.
  - `TerminalHarmonicSlotInput` & `exists_harmonicSlotSolution_of_delayed_terminal`: builds an
    actual `HarmonicSlotSolution` for any single-letter slot `a` at any stage `i : Fin 3`.
* **Section 3 (Pre-chosen amplitude caps & all 3 numerical budgets)**:
  - `physicalFeedbackParameters_three_tau_le` & `pricedGridParameters_harmonic_movement_margin`:
    proves `3 * τ ≤ 1/160` and explicit positive movement margin `≥ 1/160` for `growth = 3 ≤ 2*depth + 3`.
  - `harmonicMovementCap` & `harmonic_movement_budget_of_cap`: pays `valFee` for all `i : Fin 3`.
  - `harmonic_error_budget_of_cap`: pays `errFee` for all `i : Fin 3` from `registeredTerminalEntry`.
  - `harmonic_cubic_velocity_budget`: pays `(u : ℝ)^3 * ((u + 2 * cap) * K)` with explicit `(fixed, growth)`.
* **Section 4 (End-to-end wiring)**:
  - `terminal_harmonic_complete_split_and_propagate`: eliminates abstract `HarmonicSlotSolution`,
    manual `active`/`cnt` counts (via `G.harmonic_count` + `history_fine_return_cells`), and all
    3 manual numerical fee/velocity inequalities from `harmonic_mode_solver_complete_split_and_propagate`!
  - `terminal_stage0_harmonic_solver_of_primary` & `terminal_stage0_physicalBand_harmonic_solver`:
    end-to-end stage-0 solver on `U = PhysicalBand.total family s`.
-/

noncomputable section

set_option autoImplicit false

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory
  GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal TensorProduct

namespace CriticalEmbedding.Feedback.NeonTerminalHarmonicInstantiation

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Installation
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.NeonHarmonicReceiptsBridge
open CriticalEmbedding.Feedback.NeonHarmonicModeSolver
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.NewBatch08
open CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils.P04
open GlobalEmbedding.Paper.SymmetricSquareNorms
open GlobalEmbedding.Continuation

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

/-! ## Section 1: Parameter-stripped `SlowPair` lift for delayed-terminal placement -/

section DelayedSlowPair

set_option backward.isDefEq.respectTransparency false

variable {n dim : ℕ} {M «ι» κ : Type*} {S : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]
  [Fintype «ι»] [DecidableEq «ι»] [DecidableEq κ]

/-- Pre-state normal lift price for the forced stress row `(R, I)` at derivative order `J`.
Absorbs the factor `1 / 2` from `registeredSlotVector` directly into the constant. -/
def normalRowLiftPrice (dim J : ℕ) (B₁ invoice : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((2 : ℝ) ^ J * 2 * (‖registeredRiesz dim‖ * ((2 : ℝ) ^ J * registeredCompFee J (max 1 B₁) invoice)))

private theorem normalRowLiftPrice_nonneg (dim J : ℕ) (B₁ invoice : ℝ) :
    0 ≤ normalRowLiftPrice dim J B₁ invoice := by
  unfold normalRowLiftPrice
  have hcomp : 0 ≤ registeredCompFee J (max 1 B₁) invoice := registered_comp_nn J (max 1 B₁) invoice
  positivity

private theorem slowPair_add {J : ℕ} {u : {s : ℝ // 0 < s}} {c : CriticalEmbedding.E n}
    {ξ : StrongDual ℝ (CriticalEmbedding.E n)} {O : Set (CriticalEmbedding.E n)}
    (hOopen : IsOpen O)
    {F₁ H₁ F₂ H₂ : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n)} {K₁ K₂ : ℝ}
    (h₁ : SlowPair J u c ξ O F₁ H₁ K₁) (h₂ : SlowPair J u c ξ O F₂ H₂ K₂) :
    SlowPair J u c ξ O (fun x ↦ F₁ x + F₂ x) (fun x ↦ H₁ x + H₂ x) (K₁ + K₂) := by
  obtain ⟨A₁, B₁, hA₁, hB₁, hEq₁⟩ := h₁
  obtain ⟨A₂, B₂, hA₂, hB₂, hEq₂⟩ := h₂
  have hsumA : ForcingJet (J + 1) u O O (fun x ↦ A₁ x + A₂ x) ((u : ℝ) ^ 2 * (K₁ + K₂)) := by
    rw [mul_add]
    exact ForcingJet.add hOopen Subset.rfl hA₁ hA₂
  have hsumB : ForcingJet (J + 1) u O O (fun x ↦ B₁ x + B₂ x) ((u : ℝ) ^ 2 * (K₁ + K₂)) := by
    rw [mul_add]
    exact ForcingJet.add hOopen Subset.rfl hB₁ hB₂
  refine ⟨fun x ↦ A₁ x + A₂ x, fun x ↦ B₁ x + B₂ x, hsumA, hsumB, ?_⟩
  intro x hx
  obtain ⟨hf₁, hh₁⟩ := hEq₁ x hx
  obtain ⟨hf₂, hh₂⟩ := hEq₂ x hx
  dsimp only
  rw [hf₁, hf₂, hh₁, hh₂]
  constructor <;> module

private theorem slowPair_sum_fin {depth J : ℕ} {u : {s : ℝ // 0 < s}}
    {c : CriticalEmbedding.E n} {ξ : StrongDual ℝ (CriticalEmbedding.E n)}
    {O : Set (CriticalEmbedding.E n)} (hOopen : IsOpen O)
    (F H : Fin (depth + 1) → CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n))
    (K : Fin (depth + 1) → ℝ)
    (hEach : ∀ r : Fin (depth + 1), SlowPair J u c ξ O (F r) (H r) (K r)) :
    SlowPair J u c ξ O (fun x ↦ ∑ r, F r x) (fun x ↦ ∑ r, H r x) (∑ r, K r) := by
  choose A B hA hB hEq using hEach
  have hjetA : ForcingJet (J + 1) u O O (fun x ↦ ∑ r, A r x) ((u : ℝ) ^ 2 * ∑ r, K r) := by
    rw [Finset.mul_sum]
    exact ForcingJet.sum hOopen Subset.rfl Finset.univ A (fun r ↦ (u : ℝ) ^ 2 * K r)
      (fun r _ ↦ hA r)
  have hjetB : ForcingJet (J + 1) u O O (fun x ↦ ∑ r, B r x) ((u : ℝ) ^ 2 * ∑ r, K r) := by
    rw [Finset.mul_sum]
    exact ForcingJet.sum hOopen Subset.rfl Finset.univ B (fun r ↦ (u : ℝ) ^ 2 * K r)
      (fun r _ ↦ hB r)
  refine ⟨fun x ↦ ∑ r, A r x, fun x ↦ ∑ r, B r x, hjetA, hjetB, ?_⟩
  intro x hx
  have hr : ∀ r, F r x = (doubleVisitPhase u c ξ x).re • A r x +
      (-(doubleVisitPhase u c ξ x).im) • B r x := fun r ↦ (hEq r x hx).1
  have hi : ∀ r, H r x = (doubleVisitPhase u c ξ x).im • A r x +
      (doubleVisitPhase u c ξ x).re • B r x := fun r ↦ (hEq r x hx).2
  constructor
  · simp_rw [hr]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  · simp_rw [hi]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]

private theorem packetLeviCivitaForm_congr_germ
    (G : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n))
    {C₁ C₂ : CriticalEmbedding.E n → CriticalEmbedding.E n} {y : CriticalEmbedding.E n}
    (hC : C₁ =ᶠ[𝓝 y] C₂) :
    packetLeviCivitaForm G C₁ y = packetLeviCivitaForm G C₂ y := by
  ext a b
  change inner ℝ (fderiv ℝ C₁ y a) b + inner ℝ (fderiv ℝ C₁ y b) a -
      2 * inner ℝ (((fderiv ℝ G y).adjoint.comp (fderiv ℝ G y)).inverse
        ((fderiv ℝ G y).adjoint (fderiv ℝ (fderiv ℝ G) y a b))) (C₁ y) =
    inner ℝ (fderiv ℝ C₂ y a) b + inner ℝ (fderiv ℝ C₂ y b) a -
      2 * inner ℝ (((fderiv ℝ G y).adjoint.comp (fderiv ℝ G y)).inverse
        ((fderiv ℝ G y).adjoint (fderiv ℝ (fderiv ℝ G) y a b))) (C₂ y)
  rw [hC.eq_of_nhds, hC.fderiv_eq]

private theorem homogeneousStress_congr_germ
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (G : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n))
    {C₁ C₂ : CriticalEmbedding.E n → CriticalEmbedding.E n} {y : CriticalEmbedding.E n}
    (hC : C₁ =ᶠ[𝓝 y] C₂) :
    homogeneousStress j G C₁ y = homogeneousStress j G C₂ y := by
  unfold homogeneousStress
  rw [packetLeviCivitaForm_congr_germ G hC]

omit [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  [Fintype «ι»] [DecidableEq «ι»] [DecidableEq κ] in
private theorem homogeneous_reps_congr_phase
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (met : S ≃L[ℝ] StrongDual ℝ S) (μ : ℝ)
    (G : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n))
    (frame : CriticalEmbedding.E n → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E (criticalDim n))
    (str : CriticalEmbedding.E n → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim)
    (e : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    {Ω O : Set (CriticalEmbedding.E n)} (hOopen : IsOpen O) (hOsub : O ⊆ Ω)
    (c : CriticalEmbedding.E n) (u : {s : ℝ // 0 < s})
    (β : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n))
    (χ : CriticalEmbedding.E n → ℝ)
    (A B : SchwartzMap (CriticalEmbedding.E n) ℂ)
    (a b : SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n)))
    {actual carrier : CriticalEmbedding.E n → ℂ} (hEq : EqOn actual carrier O)
    {U V : M → CriticalEmbedding.E (criticalDim n)}
    (hrep : RegisteredSlotRepresentatives j met μ G frame str e Ω χ
      (ordinaryReturnCovectors c (u : ℝ) β actual A B a b) actual 0 0 U V) :
    RegisteredSlotRepresentatives j met μ G frame str e O χ
      (ordinaryReturnCovectors c (u : ℝ) β carrier A B a b) carrier 0 0 U V := by
  have hcov : ∀ z ∈ O,
      ordinaryReturnCovectors c (u : ℝ) β actual A B a b z =
      ordinaryReturnCovectors c (u : ℝ) β carrier A B a b z := by
    intro z hz
    simp only [ordinaryReturnCovectors, hEq hz]
  have hcut1 (x : CriticalEmbedding.E n) (hx : x ∈ O) :
      (fun z ↦ χ z • (ordinaryReturnCovectors c (u : ℝ) β actual A B a b z).1) =ᶠ[𝓝 x]
      (fun z ↦ χ z • (ordinaryReturnCovectors c (u : ℝ) β carrier A B a b z).1) := by
    filter_upwards [hOopen.mem_nhds hx] with z hz
    rw [hcov z hz]
  have hcut2 (x : CriticalEmbedding.E n) (hx : x ∈ O) :
      (fun z ↦ χ z • (ordinaryReturnCovectors c (u : ℝ) β actual A B a b z).2) =ᶠ[𝓝 x]
      (fun z ↦ χ z • (ordinaryReturnCovectors c (u : ℝ) β carrier A B a b z).2) := by
    filter_upwards [hOopen.mem_nhds hx] with z hz
    rw [hcov z hz]
  constructor
  · intro x hx
    refine (hrep.1 (hOsub hx)).trans ?_
    unfold registeredSlotVector
    dsimp only
    rw [homogeneousStress_congr_germ j G (hcut1 x hx), (hcut1 x hx).eq_of_nhds]
    simp only [Pi.zero_apply, smul_zero, sub_self]
  · intro x hx
    refine (hrep.2 (hOsub hx)).trans ?_
    unfold registeredSlotVector
    dsimp only
    rw [homogeneousStress_congr_germ j G (hcut2 x hx), (hcut2 x hx).eq_of_nhds]
    simp only [Pi.zero_apply, smul_zero, add_zero]

private theorem pure_normal_slotVector_linear
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (met : S ≃L[ℝ] StrongDual ℝ S) (μ : ℝ)
    (G : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n))
    (frame : CriticalEmbedding.E n → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E (criticalDim n))
    (str : CriticalEmbedding.E n → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim)
    (hstr : str = fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
    (T₁ T₂ : CriticalEmbedding.E n → StrongDual ℝ S)
    (r s : ℝ) (x : CriticalEmbedding.E n) :
    let B := physicalMaterialShapeRow j μ G frame str x
    let lift := fun f : StrongDual ℝ S ↦
      frame x (registeredRiesz dim (metricRowCoefficient met B (-(1 / 2 : ℝ) • f)))
    registeredSlotVector j met μ G frame str (fun _ ↦ 0)
      (fun z ↦ r • T₁ z + s • T₂ z) x =
      r • lift (T₁ x) + s • lift (T₂ x) := by
  subst hstr
  intro B lift
  have harg : (0 : StrongDual ℝ S) - (1 / 2 : ℝ) • (r • T₁ x + s • T₂ x) =
      r • (-(1 / 2 : ℝ) • T₁ x) + s • (-(1 / 2 : ℝ) • T₂ x) := by
    ext v
    simp only [sub_apply, zero_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  have hcoeff : metricRowCoefficient met B ((0 : StrongDual ℝ S) - (1 / 2 : ℝ) • (r • T₁ x + s • T₂ x)) =
      r • metricRowCoefficient met B (-(1 / 2 : ℝ) • T₁ x) +
      s • metricRowCoefficient met B (-(1 / 2 : ℝ) • T₂ x) := by
    rw [harg]
    ext v
    rfl
  unfold registeredSlotVector
  change freeGramRightInverse (fderiv ℝ G x) (μ • (0 : CriticalEmbedding.E n)) +
    frame x (registeredRiesz dim (metricRowCoefficient met B
      (homogeneousStress j G (fun _ ↦ 0) x - (1 / 2 : ℝ) • (r • T₁ x + s • T₂ x)))) = _
  rw [smul_zero, map_zero, zero_add, homogeneousStress_zero, hcoeff, map_add, map_smul, map_smul,
    map_add, map_smul, map_smul]

omit [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  [Fintype «ι»] [DecidableEq «ι»] [DecidableEq κ] in
/-- Pure-normal forced-row `SlowPair` lift: turns `RegisteredSlotRepresentatives` with zero
covectors and forced rows `(R, I)` into `SlowPair J u c ξ O` with constant
`normalRowLiftPrice dim (J + 1) B₁ invoice * M_row / (u : ℝ)^2`. -/
theorem normal_forced_slowPair
    {J ord : ℕ} (site : MixedPhysicalSite κ «ι» n M) (owner : «ι»)
    (N₁ : NormalMeanChart S dim site.reference (site.chart owner) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S)
    {Ω O window : Set (CriticalEmbedding.E n)}
    (hOopen : IsOpen O) (hOsub : O ⊆ Ω) (hOdom : O ⊆ N₁.domain) (hOwin : O ⊆ window)
    (c : CriticalEmbedding.E n) (hc : c ∈ N₁.domain) (hmetric : N₁.metric c = met)
    (u : {s : ℝ // 0 < s}) (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    (β : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n))
    {τ B₁ invoice M_row : ℝ}
    (hu2t : (u : ℝ) ≤ 2 * τ) (hJord : J + 1 ≤ ord)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (hGref : ContDiffOn ℝ ∞ (site.reference ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M)) O)
    (gate : CriticalEmbedding.E n → ℝ) (actual : CriticalEmbedding.E n → ℂ)
    (hphase : EqOn actual (doubleVisitPhase u c ξ) O)
    (R I : CriticalEmbedding.E n → StrongDual ℝ S)
    (hR : ForcingJet (J + 1) u O O R M_row) (hI : ForcingJet (J + 1) u O O I M_row)
    (w z : M → CriticalEmbedding.E (criticalDim n))
    (hrep : RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
      (site.reference ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      (site.chart owner) Ω gate
      (ordinaryReturnCovectors c (u : ℝ) β actual 0 0 0 0) actual R I w z) :
    SlowPair J u c ξ O
      (w ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M))
      (z ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M))
      (normalRowLiftPrice dim (J + 1) B₁ invoice * M_row / (u : ℝ) ^ 2) := by
  let e := site.chart owner
  let G_ref := site.reference ∘ (e.symm : CriticalEmbedding.E n → M)
  let str : CriticalEmbedding.E n → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim :=
    fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
  have hpos : ∀ p : S, p ≠ 0 → 0 < met p p := by
    rw [← hmetric]
    exact N₁.positive c hc
  have hR_half : ForcingJet (J + 1) u O O (fun x ↦ -(1 / 2 : ℝ) • R x) ((1 / 2 : ℝ) * M_row) := by
    have hs := ForcingJet.scale hOopen Subset.rfl (-(1 / 2 : ℝ)) hR
    have habs : |-(1 / 2 : ℝ)| = (1 / 2 : ℝ) := by norm_num
    rw [habs] at hs
    exact hs
  have hI_half : ForcingJet (J + 1) u O O (fun x ↦ -(1 / 2 : ℝ) • I x) ((1 / 2 : ℝ) * M_row) := by
    have hs := ForcingJet.scale hOopen Subset.rfl (-(1 / 2 : ℝ)) hI
    have habs : |-(1 / 2 : ℝ)| = (1 / 2 : ℝ) := by norm_num
    rw [habs] at hs
    exact hs
  have hWR_raw := registered_fine_position_normal N₁ met hOopen hOdom hOwin hu2t hJord rows hpos
    (fun x ↦ -(1 / 2 : ℝ) • R x) hR_half
  have hWI_raw := registered_fine_position_normal N₁ met hOopen hOdom hOwin hu2t hJord rows hpos
    (fun x ↦ -(1 / 2 : ℝ) • I x) hI_half
  have hfee_eq :
      (2 : ℝ) ^ (J + 1) * 2 * (‖registeredRiesz dim‖ *
        ((2 : ℝ) ^ (J + 1) * ((1 / 2 : ℝ) * M_row) * registeredCompFee (J + 1) (max 1 B₁) invoice)) =
      (u : ℝ) ^ 2 * (normalRowLiftPrice dim (J + 1) B₁ invoice * M_row / (u : ℝ) ^ 2) := by
    unfold normalRowLiftPrice
    field_simp [u.2.ne']
  rw [hfee_eq] at hWR_raw hWI_raw
  refine ⟨fun x ↦ N₁.frame x (registeredRiesz dim (metricRowCoefficient met (N₁.row x) (-(1 / 2 : ℝ) • R x))),
    fun x ↦ N₁.frame x (registeredRiesz dim (metricRowCoefficient met (N₁.row x) (-(1 / 2 : ℝ) • I x))),
    hWR_raw, hWI_raw, ?_⟩
  intro x hx
  have hcov0 : ∀ y, ordinaryReturnCovectors c (u : ℝ) β actual 0 0 0 0 y = (0, 0) := by
    intro y
    have hs0 (t : CriticalEmbedding.E n) : (0 : SchwartzMap (CriticalEmbedding.E n) ℂ) t = 0 := rfl
    have hd0 (t : CriticalEmbedding.E n) :
        (0 : SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n))) t = 0 := rfl
    simp [ordinaryReturnCovectors, hs0, hd0]
  have hcut1 : (fun y ↦ gate y • (ordinaryReturnCovectors c (u : ℝ) β actual 0 0 0 0 y).1) = fun _ ↦ 0 := by
    funext y; simp [hcov0 y]
  have hcut2 : (fun y ↦ gate y • (ordinaryReturnCovectors c (u : ℝ) β actual 0 0 0 0 y).2) = fun _ ↦ 0 := by
    funext y; simp [hcov0 y]
  have hrow_eq : physicalMaterialShapeRow N₁.stress site.σ G_ref N₁.frame str x = N₁.row x :=
    (normalChart_physical_shape N₁ x (hOdom hx) (hGref.contDiffAt (hOopen.mem_nhds hx))).symm
  have hph : actual x = doubleVisitPhase u c ξ x := hphase hx
  constructor
  · have hw := hrep.1 (hOsub hx)
    change w (e.symm x) = registeredSlotVector N₁.stress (N₁.metric c) site.σ G_ref N₁.frame str
      (fun y ↦ gate y • (ordinaryReturnCovectors c (u : ℝ) β actual 0 0 0 0 y).1)
      (fun y ↦ (actual y).re • R y - (actual y).im • I y) x at hw
    change w (e.symm x) = _
    rw [hw, hmetric, hcut1]
    have hT : (fun y ↦ (actual y).re • R y - (actual y).im • I y) x =
        (fun y ↦ (actual x).re • R y + (-(actual x).im) • I y) x := by
      dsimp only
      module
    have hslot_eq : registeredSlotVector N₁.stress met site.σ G_ref N₁.frame str (fun _ ↦ 0)
        (fun y ↦ (actual y).re • R y - (actual y).im • I y) x =
        registeredSlotVector N₁.stress met site.σ G_ref N₁.frame str (fun _ ↦ 0)
        (fun y ↦ (actual x).re • R y + (-(actual x).im) • I y) x := by
      unfold registeredSlotVector
      rw [hT]
    rw [hslot_eq, pure_normal_slotVector_linear N₁.stress met site.σ G_ref N₁.frame str rfl
      R I (actual x).re (-(actual x).im) x, hrow_eq, hph]
  · have hz := hrep.2 (hOsub hx)
    change z (e.symm x) = registeredSlotVector N₁.stress (N₁.metric c) site.σ G_ref N₁.frame str
      (fun y ↦ gate y • (ordinaryReturnCovectors c (u : ℝ) β actual 0 0 0 0 y).2)
      (fun y ↦ (actual y).im • R y + (actual y).re • I y) x at hz
    change z (e.symm x) = _
    rw [hz, hmetric, hcut2]
    have hT : (fun y ↦ (actual y).im • R y + (actual y).re • I y) x =
        (fun y ↦ (actual x).im • R y + (actual x).re • I y) x := rfl
    have hslot_eq : registeredSlotVector N₁.stress met site.σ G_ref N₁.frame str (fun _ ↦ 0)
        (fun y ↦ (actual y).im • R y + (actual y).re • I y) x =
        registeredSlotVector N₁.stress met site.σ G_ref N₁.frame str (fun _ ↦ 0)
        (fun y ↦ (actual x).im • R y + (actual x).re • I y) x := by
      unfold registeredSlotVector
      rw [hT]
    rw [hslot_eq, pure_normal_slotVector_linear N₁.stress met site.σ G_ref N₁.frame str rfl
      R I (actual x).im (actual x).re x, hrow_eq, hph]

omit [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  [Fintype «ι»] [DecidableEq «ι»] [DecidableEq κ] in
private theorem slow_lift_of_jets
    {J ord : ℕ} (site : MixedPhysicalSite κ «ι» n M) (owner : «ι»)
    (N₁ : NormalMeanChart S dim site.reference (site.chart owner) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (c : CriticalEmbedding.E n) (hc : c ∈ N₁.domain)
    (hmetric : N₁.metric c = met)
    {Ω Z O window : Set (CriticalEmbedding.E n)} {u : {s : ℝ // 0 < s}}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ bill : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope
      (site.G ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (hOopen : IsOpen O) (hOsub : O ⊆ Ω) (hOsamp : O ⊆ Z)
    (hOdom : O ⊆ N₁.domain) (hOwin : O ⊆ window) (hord : J + 1 ≤ ord)
    (hnarrow : (u : ℝ) ≤ ℓ) (hsmall : (u : ℝ) ≤ 1) (hfit : ℓ ≤ 2 * τ)
    (hcG : 0 < cG) (hG0 : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (hbill : 0 ≤ bill) (v : CriticalEmbedding.E n → CriticalEmbedding.E n)
    (hfield : ForcingJet (J + 1) u O O v
      (registeredFineGatedPrice J Cχ ‖(1 : ℂ)‖ Bβ * (u : ℝ) ^ 4 * bill))
    (residual : CriticalEmbedding.E n → StrongDual ℝ S)
    (hstress : ForcingJet J u O O residual
      (registeredFineSlowStressPrice N₁.stress J cG G₀
        (registeredFineGatedPrice J Cχ ‖(1 : ℂ)‖ Bβ) freq * (u : ℝ) ^ 2 * bill)) :
    ForcingJet J u O O
      (registeredHarmonicSynthesis N₁.stress met site.σ
        (site.reference ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M)) N₁.frame
        (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) v residual)
      (registeredFineSlowLiftPrice N₁.stress dim J cG G₀ Cχ freq Bβ B₁ invoice *
        (u : ℝ) ^ 2 * bill) := by
  let F := site.reference ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M)
  let G := site.G ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M)
  let a := (site.scale : ℝ)
  let L₁ := registeredFineGatedPrice J Cχ ‖(1 : ℂ)‖ Bβ
  let H := registeredFineSlowStressPrice N₁.stress J cG G₀ L₁ freq
  let P := registeredFineTangentPrice J cG G₀
  let R := registeredCompFee J (max 1 B₁) invoice
  have hnz : a ≠ 0 := site.scale.property.ne'
  have hsame : F = a • G := by
    funext x
    exact (smul_inv_smul₀ hnz (F x)).symm
  have hwp : 0 < ℓ := u.2.trans_le hnarrow
  have hgeom := registered_slot_geometry geo hOsub hOsamp hord hwp u
  have hone : (max 1 ((u : ℝ) / ℓ)) ^ (J + 1) = 1 := by
    rw [max_eq_left ((div_le_one hwp).mpr hnarrow), one_pow]
  simp only [hone, one_mul, abs_of_nonneg hG0] at hgeom
  have hreg : ContDiffOn ℝ ∞ (fderiv ℝ G) O := hgeom.smooth.fderiv_of_isOpen hOopen (by simp)
  obtain ⟨hsr, hpaid⟩ := actual_freeGramRightInverse_slow_jets_on_samples
    (fderiv ℝ G) O O hOopen Subset.rfl hreg hgeom.immersion J u cG G₀ u.2 hcG hG0 hgeom.gram
    (fun k hk x hx ↦ by
      rw [norm_iteratedFDeriv_fderiv]
      exact hgeom.position k (hk.trans (Nat.le_succ _)) x hx)
  have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg (by positivity) hG0)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hcG.le) (by positivity) J)
  have hlift : ForcingJet J u O O (fun x ↦ freeGramRightInverse (fderiv ℝ G x)) P :=
    ⟨hsr, hsr.of_le (by simp), hP0, hpaid⟩
  have hvn : 0 ≤ L₁ * (u : ℝ) ^ 2 * bill := by
    apply le_of_mul_le_mul_left _ (pow_pos u.property 2)
    rw [mul_zero]
    exact hfield.budget.2.1.trans_eq (by unfold L₁; ring)
  have hlow : ForcingJet J u O O v (L₁ * (u : ℝ) ^ 2 * bill) := by
    apply (registered_lower_jet hfield).increase
    calc
      _ = (u : ℝ) ^ 2 * (L₁ * (u : ℝ) ^ 2 * bill) := by unfold L₁; ring
      _ ≤ _ := mul_le_of_le_one_left hvn (pow_le_one₀ u.2.le hsmall)
  have hscaled := (ForcingJet.scale hOopen Subset.rfl site.slope hlow).increase
    (mul_le_of_le_one_left hvn site.slope_le)
  have htangent := ForcingJet.bilinear hOopen Subset.rfl
    (ContinuousLinearMap.id ℝ (CriticalEmbedding.E n →L[ℝ] CriticalEmbedding.E (criticalDim n)))
    ContinuousLinearMap.norm_id_le hlift hscaled
  have hpos : ∀ p : S, p ≠ 0 → 0 < met p p := by
    rw [← hmetric]
    exact N₁.positive c hc
  have hnormal := registered_fine_position_normal N₁ met hOopen hOdom hOwin (hnarrow.trans hfit)
    ((Nat.le_succ J).trans hord) rows hpos _ hstress
  have htotal := ForcingJet.add hOopen Subset.rfl htangent hnormal
  let coeff := (2 : ℝ) ^ J * P * L₁ + (2 : ℝ) ^ J * 2 * (‖registeredRiesz dim‖ * ((2 : ℝ) ^ J * H * R))
  have hcost : (2 : ℝ) ^ J * P * (L₁ * (u : ℝ) ^ 2 * bill) +
      (2 : ℝ) ^ J * 2 * (‖registeredRiesz dim‖ * ((2 : ℝ) ^ J * (H * (u : ℝ) ^ 2 * bill) * R)) ≤
      |coeff| * (u : ℝ) ^ 2 * bill := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self coeff) (sq_nonneg _)) hbill)
    unfold coeff
    ring
  refine ForcingJet.congr hOopen Subset.rfl (htotal.increase hcost) ?_
  intro x hx
  have hsf : ContDiffOn ℝ ∞ F O := by
    rw [hsame]
    exact hgeom.smooth.const_smul a
  have hrow := normalChart_physical_shape N₁ x (hOdom hx) (hsf.contDiffAt (hOopen.mem_nhds hx))
  have hfirst : fderiv ℝ F x = a • fderiv ℝ G x := by
    rw [hsame, fderiv_const_smul_field]
    rfl
  have hscaledLift : freeGramRightInverse (fderiv ℝ F x) (site.σ • v x) =
      freeGramRightInverse (fderiv ℝ G x) (site.slope • v x) := by
    change freeGramRightInverse (fderiv ℝ F x) ((a * site.slope) • v x) = _
    rw [hfirst, ← smul_smul, map_smul, registered_offset_lift_scale _ (hgeom.immersion x hx) a hnz]
  change freeGramRightInverse (fderiv ℝ F x) (site.σ • v x) +
    N₁.frame x (registeredRiesz dim (metricRowCoefficient met
      (physicalMaterialShapeRow N₁.stress site.σ F N₁.frame
        (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) x)
      (residual x))) = _
  rw [← hrow, hscaledLift]
  rfl

omit [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  [Fintype «ι»] [DecidableEq «ι»] [DecidableEq κ] in
/-- Single homogeneous edge `SlowPair` lift using ONLY the `k = 0` profile cost
`RegisteredProfileCosts grade 0 A B a b E_prof` (no dummy higher moment bounds required!). -/
theorem homogeneous_edge_slowPair
    {J grade ord : ℕ} (site : MixedPhysicalSite κ «ι» n M) (owner : «ι»)
    (N₁ : NormalMeanChart S dim site.reference (site.chart owner) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : CriticalEmbedding.E n) (hc : c ∈ N₁.domain)
    (htensor : N₁.stress = j) (hmetric : N₁.metric c = met)
    {Ω Z O window : Set (CriticalEmbedding.E n)} {u mesh : {s : ℝ // 0 < s}}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ E_prof : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope
      (site.G ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (hOopen : IsOpen O) (hOsub : O ⊆ Ω) (hOsamp : O ⊆ Z)
    (hOdom : O ⊆ N₁.domain) (hOwin : O ⊆ window)
    (hgrade : J + 1 ≤ grade) (hord : J + 2 ≤ ord)
    (hfits : (u : ℝ) ≤ mesh) (hnarrow : (u : ℝ) ≤ ℓ) (hsmall : (u : ℝ) ≤ 1) (hfit : ℓ ≤ 2 * τ)
    (hcG : 0 < cG) (hG0 : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (β : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n)) (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    (hβ : ‖β‖ ≤ Bβ) (hξ : ‖ξ‖ ≤ freq)
    (gate : CriticalEmbedding.E n → ℝ)
    (hcut : ForcingJet (grade + 1) mesh O O gate Cχ)
    (A B : SchwartzMap (CriticalEmbedding.E n) ℂ)
    (a b : SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n)))
    (hprof : RegisteredProfileCosts grade 0 A B a b E_prof)
    (actual : CriticalEmbedding.E n → ℂ) (hphase : EqOn actual (doubleVisitPhase u c ξ) O)
    (u_f v_f : M → CriticalEmbedding.E (criticalDim n))
    (hrep : RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
      (site.reference ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      (site.chart owner) Ω gate
      (ordinaryReturnCovectors c (u : ℝ) β actual A B a b) actual 0 0 u_f v_f) :
    SlowPair J u c ξ O
      (u_f ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M))
      (v_f ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M))
      (registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice *
        (E_prof / (u : ℝ) ^ 3)) := by
  let e := site.chart owner
  let G_ref := site.reference ∘ (e.symm : CriticalEmbedding.E n → M)
  let G_div := site.G ∘ (e.symm : CriticalEmbedding.E n → M)
  let str : CriticalEmbedding.E n → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim :=
    fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
  let carrier := doubleVisitPhase u c ξ
  let bill := E_prof / (u : ℝ) ^ 3
  have hprof_eq : (u : ℝ) ^ 3 * bill = E_prof := by
    unfold bill
    exact mul_div_cancel₀ E_prof (pow_ne_zero 3 u.2.ne')
  have hcost : RegisteredProfileCosts grade 0 A B a b ((u : ℝ) ^ 3 * bill) := by
    rwa [hprof_eq]
  have hrep_O := homogeneous_reps_congr_phase N₁.stress (N₁.metric c) site.σ G_ref N₁.frame str
    e hOopen hOsub c u β gate A B a b hphase hrep
  let cov := ordinaryReturnCovectors c (u : ℝ) β (fun _ ↦ 1) A B a b
  let C := fun x ↦ gate x • (cov x).1
  let Dᵢ := fun x ↦ gate x • (cov x).2
  let α := fun _ : CriticalEmbedding.E n ↦ (2 / (u : ℝ) ^ 2) • ξ
  let R_hom := fun y ↦ homogeneousStress N₁.stress G_ref C y - registeredPhaseStress N₁.stress α Dᵢ y
  let I_hom := fun y ↦ homogeneousStress N₁.stress G_ref Dᵢ y + registeredPhaseStress N₁.stress α C y
  let lift := registeredHarmonicSynthesis N₁.stress met site.σ G_ref N₁.frame str
  obtain ⟨hbill0, hC_jet, hD_jet⟩ := registered_fine_slow_cov c u β gate A B a b
    hOopen hgrade hfits hsmall hβ hcut hcost
  have hsame : G_ref = (site.scale : ℝ) • G_div := by
    funext x
    exact (smul_inv_smul₀ site.scale.property.ne' (G_ref x)).symm
  obtain ⟨hR_jet, hI_jet⟩ := registered_fine_slow_residual N₁.stress G_ref G_div
    (site.scale : ℝ) site.scale.property.ne' hsame geo hOopen hOsub hOsamp hord hnarrow hsmall
    hcG hG0 ξ hξ C Dᵢ hC_jet hD_jet
  have hliftR := slow_lift_of_jets site owner N₁ met c hc hmetric geo hOopen hOsub hOsamp hOdom
    hOwin hord hnarrow hsmall hfit hcG hG0 rows hbill0 C hC_jet R_hom hR_jet
  have hliftI := slow_lift_of_jets site owner N₁ met c hc hmetric geo hOopen hOsub hOsamp hOdom
    hOwin hord hnarrow hsmall hfit hcG hG0 rows hbill0 Dᵢ hD_jet I_hom hI_jet
  have hprice_eq :
      registeredFineSlowLiftPrice N₁.stress dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice *
        (u : ℝ) ^ 2 * bill =
      (u : ℝ) ^ 2 * (registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice * bill) := by
    rw [htensor]
    ring
  rw [hprice_eq] at hliftR hliftI
  refine ⟨lift C R_hom, lift Dᵢ I_hom, hliftR, hliftI, ?_⟩
  intro x hx
  have hpair := registered_fine_slow_rotate N₁.stress (N₁.metric c) site.σ G_ref N₁.frame str
    e O c u ξ β gate A B a b u_f v_f hrep_O x hx
    ((hC_jet.smooth.contDiffAt (hOopen.mem_nhds hx)).differentiableAt (by simp))
    ((hD_jet.smooth.contDiffAt (hOopen.mem_nhds hx)).differentiableAt (by simp))
  rw [hmetric] at hpair
  exact hpair

omit [Fintype «ι»] [DecidableEq «ι»] [DecidableEq κ] in
/-- Complete `SlowPair` envelope for the summed delayed-terminal Hermite placement `(∑ r, U r, ∑ r, V r)`:
splits edge `0` via `registered_terminal_first_split` into its homogeneous part (lifted with all
later edges via `homogeneous_edge_slowPair`) and its pure-normal forced part (lifted via
`normal_forced_slowPair`). The resulting `SlowPair` constant has exact `u^3` denominator cancellation! -/
theorem delayed_terminal_placement_slowPair
    {depth J ord : ℕ} (site : MixedPhysicalSite κ «ι» n M) (owner : «ι»)
    (N₁ : NormalMeanChart S dim site.reference (site.chart owner) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : CriticalEmbedding.E n) (hc : c ∈ N₁.domain)
    (htensor : N₁.stress = j) (hmetric : N₁.metric c = met)
    {Ω O window : Set (CriticalEmbedding.E n)} {u mesh : {s : ℝ // 0 < s}}
    {cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ M_row : ℝ}
    (hΩopen : IsOpen Ω) (hΩtarget : Ω ⊆ (site.chart owner).target)
    (hΩwin : Ω ⊆ window) (hwinDom : window ⊆ N₁.domain)
    (hOopen : IsOpen O) (hOsub : O ⊆ Ω)
    (hord : J + 2 ≤ ord) (hfits : (u : ℝ) ≤ mesh) (hsmall : (u : ℝ) ≤ 1) (hu2t : (u : ℝ) ≤ 2 * τ)
    (hcG : 0 < cG) (hG0 : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (geoDiv : PhysicalSourceRowGeometry N₁.stress site.slope
      (site.G ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Ω u 1 ord cG G₀ R₀ R_B F₀ E₀)
    (β : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n)) (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    (hβ : ‖β‖ ≤ Bβ) (hξ : ‖ξ‖ ≤ freq)
    (gate : ℕ → CriticalEmbedding.E n → ℝ)
    (hgateSmooth : ContDiffOn ℝ ∞ (gate 0) Ω)
    (hgateCompact : HasCompactSupport (gate 0)) (hgateHeld : tsupport (gate 0) ⊆ Ω)
    (grade : ℕ → ℕ) (hgrade : ∀ r : Fin (depth + 1), J + 1 ≤ grade r.val)
    (hcut : ∀ r : Fin (depth + 1), ForcingJet (grade r.val + 1) mesh O O (gate r.val) Cχ)
    (A B : Fin (depth + 1) → SchwartzMap (CriticalEmbedding.E n) ℂ)
    (a b : Fin (depth + 1) → SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n)))
    (E_prof : Fin (depth + 1) → ℝ)
    (hprof : ∀ r : Fin (depth + 1), RegisteredProfileCosts (grade r.val) 0 (A r) (B r) (a r) (b r) (E_prof r))
    (actual : CriticalEmbedding.E n → ℂ)
    (hactualSmooth : ContDiffOn ℝ ∞ actual Ω) (hphase : EqOn actual (doubleVisitPhase u c ξ) O)
    (R I : CriticalEmbedding.E n → StrongDual ℝ S)
    (hRsmooth : ContDiffOn ℝ ∞ R Ω) (hIsmooth : ContDiffOn ℝ ∞ I Ω)
    (hoff : ∀ x ∈ Ω, x ∉ tsupport (gate 0) → R x = 0 ∧ I x = 0)
    (hRjet : ForcingJet (J + 1) u O O R M_row) (hIjet : ForcingJet (J + 1) u O O I M_row)
    (U V : Fin (depth + 1) → M → CriticalEmbedding.E (criticalDim n))
    (hsu : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ (U 0))
    (hsv : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ (V 0))
    (hku : tsupport (U 0) ⊆ (site.chart owner).symm '' tsupport (gate 0))
    (hkv : tsupport (V 0) ⊆ (site.chart owner).symm '' tsupport (gate 0))
    (hrep : ∀ r : Fin (depth + 1),
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
        (site.reference ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M))
        N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
        (site.chart owner) Ω (gate r.val)
        (ordinaryReturnCovectors c (u : ℝ) β actual (A r) (B r) (a r) (b r)) actual
        (if r = 0 then R else 0) (if r = 0 then I else 0) (U r) (V r)) :
    SlowPair J u c ξ O
      ((∑ r, U r) ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M))
      ((∑ r, V r) ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M))
      ((registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice * (∑ r, E_prof r) +
        (u : ℝ) * (normalRowLiftPrice dim (J + 1) B₁ invoice * M_row)) / (u : ℝ) ^ 3) := by
  let e := site.chart owner
  have heMax : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CriticalEmbedding.E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart owner) (site.center owner) site.scale
  have hσne : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have hpos : ∀ p : S, p ≠ 0 → 0 < N₁.metric c p p := N₁.positive c hc
  have hgeoRef := reference_hermite_geometry site owner N₁ met window Ω hΩopen hΩwin hwinDom
    rows u hu2t geoDiv
  have hrep0 : RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
      (site.reference ∘ (e.symm : CriticalEmbedding.E n → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      e Ω (gate 0) (ordinaryReturnCovectors c (u : ℝ) β actual (A 0) (B 0) (a 0) (b 0))
      actual R I (U 0) (V 0) := by
    simpa only [Fin.val_zero, ite_true] using hrep 0
  obtain ⟨u₀, v₀, w₀, z₀, hu0, hv0, _, _, _, _, _, _, _, _, hrepHom0, hrepNorm0⟩ :=
    registered_terminal_first_split site.reference site.smooth e heMax N₁.stress (N₁.metric c)
      hpos hσne c (u : ℝ) β actual N₁.frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      (gate 0) (ordinaryReturnCovectors c (u : ℝ) β actual (A 0) (B 0) (a 0) (b 0))
      R I 0 0 R I hΩopen hΩtarget hgateCompact hgateHeld
      (fun x _ ↦ ⟨(zero_add _).symm, (zero_add _).symm⟩) hoff hactualSmooth hgateSmooth
      hRsmooth hIsmooth (U 0) (V 0) hsu hsv hku hkv hgeoRef hrep0
  let U_hom : Fin (depth + 1) → M → CriticalEmbedding.E (criticalDim n) :=
    fun r ↦ if r = 0 then u₀ else U r
  let V_hom : Fin (depth + 1) → M → CriticalEmbedding.E (criticalDim n) :=
    fun r ↦ if r = 0 then v₀ else V r
  have hsumU : ∀ x, (∑ r, U r) (e.symm x) = (∑ r, U_hom r (e.symm x)) + w₀ (e.symm x) := by
    intro x
    rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (depth + 1))),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (depth + 1)))]
    have hrest : ∑ r ∈ Finset.univ.erase (0 : Fin (depth + 1)), U r (e.symm x) =
        ∑ r ∈ Finset.univ.erase (0 : Fin (depth + 1)), U_hom r (e.symm x) := by
      refine Finset.sum_congr rfl ?_
      intro r hr
      simp [U_hom, Finset.ne_of_mem_erase hr]
    rw [hrest, hu0, Pi.add_apply]
    simp only [U_hom, ite_true]
    abel
  have hsumV : ∀ x, (∑ r, V r) (e.symm x) = (∑ r, V_hom r (e.symm x)) + z₀ (e.symm x) := by
    intro x
    rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (depth + 1))),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (depth + 1)))]
    have hrest : ∑ r ∈ Finset.univ.erase (0 : Fin (depth + 1)), V r (e.symm x) =
        ∑ r ∈ Finset.univ.erase (0 : Fin (depth + 1)), V_hom r (e.symm x) := by
      refine Finset.sum_congr rfl ?_
      intro r hr
      simp [V_hom, Finset.ne_of_mem_erase hr]
    rw [hrest, hv0, Pi.add_apply]
    simp only [V_hom, ite_true]
    abel
  have hOwin : O ⊆ window := hOsub.trans hΩwin
  have hOdom : O ⊆ N₁.domain := hOwin.trans hwinDom
  have hhom_each (r : Fin (depth + 1)) :
      SlowPair J u c ξ O (U_hom r ∘ (e.symm : CriticalEmbedding.E n → M))
        (V_hom r ∘ (e.symm : CriticalEmbedding.E n → M))
        (registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice *
          (E_prof r / (u : ℝ) ^ 3)) := by
    have hrep_r : RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
        (site.reference ∘ (e.symm : CriticalEmbedding.E n → M))
        N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
        e Ω (gate r.val)
        (ordinaryReturnCovectors c (u : ℝ) β actual (A r) (B r) (a r) (b r)) actual 0 0
        (U_hom r) (V_hom r) := by
      by_cases hr0 : r = 0
      · subst hr0
        simpa only [U_hom, V_hom, ite_true, Fin.val_zero] using hrepHom0
      · simpa only [U_hom, V_hom, hr0, ite_false] using hrep r
    exact homogeneous_edge_slowPair site owner N₁ j met c hc htensor hmetric geoDiv hOopen hOsub
      hOsub hOdom hOwin (hgrade r) hord hfits le_rfl hsmall hu2t hcG hG0 rows β ξ hβ hξ
      (gate r.val) (hcut r) (A r) (B r) (a r) (b r) (hprof r) actual hphase
      (U_hom r) (V_hom r) hrep_r
  have hhom_sum := slowPair_sum_fin hOopen
    (fun r x ↦ U_hom r (e.symm x)) (fun r x ↦ V_hom r (e.symm x))
    (fun r ↦ registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice *
      (E_prof r / (u : ℝ) ^ 3)) hhom_each
  have hnorm_pair := normal_forced_slowPair site owner N₁ met hOopen hOsub hOdom hOwin c hc hmetric
    u ξ β hu2t (by omega : J + 1 ≤ ord) rows (hgeoRef.smooth.mono hOsub) (gate 0) actual hphase
    R I hRjet hIjet w₀ z₀ hrepNorm0
  have hcomb := slowPair_add hOopen hhom_sum hnorm_pair
  have hK_eq :
      (∑ r : Fin (depth + 1),
        registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice *
          (E_prof r / (u : ℝ) ^ 3)) +
        normalRowLiftPrice dim (J + 1) B₁ invoice * M_row / (u : ℝ) ^ 2 =
      (registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice * (∑ r, E_prof r) +
        (u : ℝ) * (normalRowLiftPrice dim (J + 1) B₁ invoice * M_row)) / (u : ℝ) ^ 3 := by
    rw [← Finset.mul_sum, ← Finset.sum_div]
    field_simp [u.2.ne']
  rw [hK_eq] at hcomb
  obtain ⟨A_tot, B_tot, hA_tot, hB_tot, hEq_tot⟩ := hcomb
  refine ⟨A_tot, B_tot, hA_tot, hB_tot, ?_⟩
  intro x hx
  change (∑ r, U r) (e.symm x) = _ ∧ (∑ r, V r) (e.symm x) = _
  rw [hsumU x, hsumV x]
  exact hEq_tot x hx

end DelayedSlowPair

/-! ## Section 2: General-stage `owner_retuned_strain` & concrete `HarmonicSlotSolution` -/

section ConcreteSlotSolution

set_option backward.isDefEq.respectTransparency false

variable {«ι» Cut M : Type*} {n stage : ℕ} [Fintype «ι»] [DecidableEq «ι»] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}

omit [DecidableEq «ι»] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] in
private theorem owner_actual_eqOn_doubleVisitPhase
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (owner : «ι») (key : ℕ ⊕ ℕ) (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    (c : CriticalEmbedding.E n) (d : {s : ℝ // 0 < s})
    (hreg : phase key = (rim.affine site.center site.scale owner ξ (-(ξ c))).phase)
    (hwave : wave key = (d : ℝ) ^ 2) (k : ℤ) (hp : 0 < k) (u : {s : ℝ // 0 < s})
    (hpulse : (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2)
    {O : Set (CriticalEmbedding.E n)} (hOtarget : O ⊆ (site.chart owner).target)
    (hOwin : (site.chart owner).symm '' O ⊆ site.window owner) :
    EqOn (materialIntegerPhase (Finsupp.single key k)
        ((site.withMaterialPhases phase wave).phase owner)
        ((site.withMaterialPhases phase wave).wavelength owner))
      (doubleVisitPhase u c ξ) O := by
  let L := site.withMaterialPhases phase wave
  let e := site.chart owner
  let ext := rim.affine site.center site.scale owner ξ (-(ξ c))
  have hpos : 0 < L.wavelength owner key := by
    change 0 < wave key
    rw [hwave]
    exact sq_pos_of_pos d.2
  have hkp : (0 : ℝ) < k := by exact_mod_cast hp
  have hsq : (registeredHarmonicScale (L.wavelength owner key) k) ^ 2 = (u : ℝ) ^ 2 := by
    rw [registeredHarmonicScale, Real.sq_sqrt (by positivity)]
    exact (div_eq_iff hkp.ne').mpr (by rw [mul_comm ((u : ℝ) ^ 2), hpulse, ← hwave]; rfl)
  rw [registered_harmonic_phase key k hp (L.phase owner) (L.wavelength owner) hpos]
  intro z hz
  have hmem : e.symm z ∈ rim.body owner :=
    interior_subset (rim.protects owner (hOwin ⟨z, hz, rfl⟩))
  have hinside : z ∈ (rim.localAffine site.center site.scale owner ξ (-(ξ c))).body :=
    ⟨e.symm z, hmem, e.right_inv (hOtarget hz)⟩
  have hph_z : L.phase owner key z = ξ (z - c) := by
    have hgerm : ext.phase (e.symm z) = ξ z + -(ξ c) := (ext.body_germ hinside).symm.eq_of_nhds
    change phase key (e.symm z) = _
    rw [hreg]
    change ext.phase (e.symm z) = _
    rw [hgerm, map_sub, sub_eq_add_neg]
  have htwo : (2 : ℤ) ≠ 0 := by norm_num
  simp only [doubleVisitPhase, materialIntegerPhase, Finsupp.prod,
    Finsupp.support_single key htwo, Finsupp.support_single () htwo,
    Finset.prod_singleton, Finsupp.single_eq_same, hph_z, hsq]

/-- Exact generalization of `SpatialProjectedRetune.owner_retuned_strain` from stage `0` (`U, U, U`)
to **any stage `i : Fin 3`** and arbitrary weights `U, V₀, Z`! -/
theorem owner_retuned_strain_any_stage
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (par : PhysicalFeedbackParameters n stage)
    (rim : MaterialPhaseCollar site.atlas site.window) (o : «ι»)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (stress : N₁.stress = j)
    {ord : ℕ} {t B I cap : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t B I)
    (J : ℕ) (order : J + 1 ≤ ord) (w : {s : ℝ // 0 < s}) (fit : (w : ℝ) ≤ 2 * t)
    (scale : (w : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    {x : ℝ} {c z : CriticalEmbedding.E n}
    (moment : RegisteredActualSlotMomentBound site par 1 x c z)
    (band : Real.sqrt (site.amplitude ^ x) ≤ Real.sqrt (site.amplitude ^ blockExponent stage))
    {owner : CriticalEmbedding.E n} {space : ℝ}
    (center : c ∈ closedBall owner space) (buffer : closedBall owner space ⊆ P.window)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (key : ℕ ⊕ ℕ)
    (ξ : StrongDual ℝ (CriticalEmbedding.E n)) (bounded : ‖ξ‖ ≤ cap)
    (registered : phase key = (rim.affine site.center site.scale o ξ (-(ξ c))).phase)
    {U V₀ Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V₀ Z i Cut)
    (cell : Cut) (k : ℤ) (hp : 0 < k) (hi : k ≤ 4) (u : {s : ℝ // 0 < s}) :
    let e := site.chart o
    let L := site.withMaterialPhases phase wave
    let geo : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let h := site.amplitude
    let mesh := Real.sqrt (h ^ blockExponent stage)
    let A₀ := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose
    let O := ball z (2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh)))
    let d : {s : ℝ // 0 < s} :=
      ⟨Real.sqrt (h ^ x), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let δ : {s : ℝ // 0 < s} := ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.2⟩
    let row := Finsupp.single key k
    let carrier := materialIntegerPhase row (L.phase o) (L.wavelength o)
    let sym := fun W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦ W.carriers (L.phase o) (L.wavelength o)
    let pair := fun f ↦ quarticFoldedSourceRows j (sym U) (sym V₀) (sym Z) e e row i f
    let rows := pair (fun y ↦ G.partition cell (e.symm y))
    let extended := pair (G.ownerMask cell o)
    let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
    let price := ownerResidualPrice n J B I cap
    h ≤ (ownerRetunedEntry site.atlas geo par J B I : ℝ) →
    O ⊆ closedBall owner space →
    wave key = (d : ℝ) ^ 2 → (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 →
    tsupport (G.partition cell) ⊆ e.source →
    ∀ gate : CriticalEmbedding.E n → ℝ, tsupport gate ⊆ e.target →
      e.symm '' tsupport gate ⊆ rim.body o →
    ∀ (m : ℕ), J ≤ m →
    ∀ (dst : CriticalEmbedding.E n → (N₁.row c).ker →L[ℝ] ℂ) (E₀ : ℝ),
    (∀ y, gate (c + (u : ℝ) • y) • dst y = dst y) →
    ForcingJet m u univ univ (fun y ↦ dst ((u : ℝ)⁻¹ • (y - c))) E₀ →
    ∀ V : QuarticModeField n M,
    let strain := fun a b f ↦ quarticPacketComponent e a b
      (linearStrain (I := 𝓘(ℝ, CriticalEmbedding.E n)) site.σ site.reference f)
    let total := registeredTerminalReaderPrice j price * E₀
    (∀ y ∈ P.window ∩ e.target, ∀ a b : CriticalEmbedding.E n,
      let v := N₁.stress.symm (symmetricSquareProduct (CriticalEmbedding.E n) a b)
      ∀ q : (N₁.row c).ker, proj y q.val = proj y v →
        (strain a b V.realField y : ℂ) + Complex.I * (strain a b V.imagField y : ℂ) -
          carrier y * ((extended.1 y v : ℂ) + Complex.I * (extended.2 y v : ℂ)) =
          -(2 * (carrier y * dst ((u : ℝ)⁻¹ • (y - c)) q))) →
    0 ≤ total ∧ ∃ err : CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n),
      ContDiffOn ℝ ∞ err O ∧
      (∀ y ∈ O, ∀ a b, strain a b V.realField y -
        (carrier y * integerReturnPrincipal j rows a b y).re = err y a b) ∧
      (∀ ℓ ≤ J, ∀ a b, ForcingJet ℓ δ O O (fun y ↦ err y a b) (total * ‖a‖ * ‖b‖)) ∧
      ForcingJet J δ O O err total := by
  intro e L geo h mesh A₀ O d δ row carrier sym pair rows extended proj price enter inside
    period pulse source gate target covered m grade dst E₀ kept jet V strain total identity
  have harmonic := owner_harmonic_on_gates site rim phase wave o key ξ c d registered period
    k hp u pulse J bounded
  have model := harmonic.2.1 O
  have same := (harmonic.2.2 gate target covered).1
  obtain ⟨nonneg, _, invoice⟩ := registered_actual_terminal_retuned_strain site par o P metricEq
    paid J order w fit scale moment band center buffer (ownerPhaseBudget J cap) model.budget.2.1
  have test := invoice inside enter k hi u pulse m grade dst E₀ carrier _ gate kept same jet model
  have mask := (G.ownerMask_geometry cell o source).2.2.2
  apply registered_terminal_real_strain j e site.σ site.reference V.realField V.imagField
    (O := O) isOpen_ball rows carrier (J := J) d nonneg jet.budget.2.1
  intro a b v
  apply test v
  intro y hy q eq
  have win := buffer (inside hy)
  have ok := N₁.inside (P.inDomain win)
  have agree : G.ownerMask cell o y = G.partition cell (e.symm y) := (mask y ok).eq_of_nhds
  have read := identity y ⟨win, ok⟩ a b
  rw [stress] at read
  have left : extended.1 y = rows.1 y := by
    simp only [extended, rows, pair, quarticFoldedSourceRows, agree]
  have right : extended.2 y = rows.2 y := by
    simp only [extended, rows, pair, quarticFoldedSourceRows, agree]
  rw [left, right] at read
  exact read q eq

omit [Fintype «ι»] [DecidableEq «ι»] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] in
/-- Chains `registered_terminal_paid_table` and `registered_delayed_last_remainder` into the
delayed-terminal remainder `ForcingJet` with bound `(2 * drive (depth + 1) + B₂) * h^γ`
(where `γ = registeredTerminalLateExponent par depth`), simultaneously yielding the
`h^(-3 * par.η)` bound on every edge's input source! -/
theorem terminal_remainder_jet_of_paid_table
    {depth : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (par : PhysicalFeedbackParameters n stage) (hdepth : 1 ≤ depth)
    (cost feed : Fin (depth + 1) → ℝ) (nc : ∀ r, 0 ≤ cost r) (nf : ∀ r, 0 ≤ feed r)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (N G J : ℕ) (hJG : J ≤ G)
    {h : ℝ} (hp : 0 < h) (hsmall : h ≤ 1)
    (tests : Fin 2 → V)
    (seed : SchwartzMap (CriticalEmbedding.E n) (V →L[ℝ] ℂ))
    (increments : ℕ → SchwartzMap (CriticalEmbedding.E n) (V →L[ℝ] ℂ))
    (balance : Fin (depth + 1 + 1) → SchwartzMap (CriticalEmbedding.E n) (V →L[ℝ] ℂ))
    (hseed : seed = ∑ k ∈ Finset.range (depth + 1), increments k)
    (hbal0 : balance 0 = 0)
    (c : CriticalEmbedding.E n) (u : {s : ℝ // 0 < s})
    {B₂ : ℝ} :
    let pref := fun r : Fin (depth + 1 + 1) ↦ registeredDelayedPrefix increments r.val
    let delta := fun r : Fin (depth + 1) ↦ pref r.succ - pref r.castSucc
    let src := fun r : Fin (depth + 1) ↦ balance r.castSucc + delta r
    let rect := registeredPrimaryRectangles grid N G (depth + 1)
    let gain := 7 * (blockExponent stage / 5120)
    let rate := registeredTerminalDriveExponent par
    let unit := registeredTerminalDrive cost feed
    let γ := registeredTerminalLateExponent par depth
    (∀ r, RegisteredFineReading (rect r.castSucc) tests (delta r) (feed r * h ^ (rate r.val))) →
    (∀ r : Fin (depth + 1), ∀ value : ℝ, RegisteredFineReading (rect r.castSucc) tests (src r) value →
      RegisteredFineReading (rect r.succ) tests (balance r.succ)
        (cost r * h ^ (-par.η) * h ^ gain * value)) →
    ForcingJet J u univ univ
      (fun z ↦ (increments (depth - 1) + increments depth) ((u : ℝ)⁻¹ • (z - c))) (B₂ * h ^ γ) →
    (∀ r : Fin (depth + 1), ∃ value : ℝ,
      RegisteredFineReading (rect r.castSucc) tests (src r) value ∧
      h ^ (-par.η) * value ≤ (unit r.val + feed r) * h ^ (-3 * par.η)) ∧
    ForcingJet J u univ univ
      (fun z ↦ registeredDelayedRemainder seed balance pref (Fin.last (depth + 1))
        ((u : ℝ)⁻¹ • (z - c)))
      (2 * unit (depth + 1) * h ^ γ + B₂ * h ^ γ) := by
  intro pref delta src rect gain rate unit γ hinj hvisit htail
  have htab := (registered_terminal_paid_table (V := V) par cost feed nc nf grid N G J hJG).2
    h hp hsmall tests balance delta hbal0 hinj hvisit
  refine ⟨htab.1, ?_⟩
  have hbalJet := htab.2 c u
  have hremEq : registeredDelayedRemainder seed balance pref (Fin.last (depth + 1)) =
      balance (Fin.last (depth + 1)) + (increments (depth - 1) + increments depth) := by
    rw [registered_delayed_last_remainder seed increments balance hdepth hseed, add_assoc]
  have hsum := ForcingJet.add isOpen_univ Subset.rfl hbalJet htail
  refine ForcingJet.congr isOpen_univ Subset.rfl hsum ?_
  intro z _
  rw [hremEq]
  rfl

/-- Concrete delayed-terminal Hermite iteration input for a single-letter slot `a` at ANY stage
`i : Fin 3`. Supplies ONLY the concrete room geometry, delayed-terminal Hermite placement data,
and source/profile/remainder jet bounds — NO abstract `mode`, `err`, `SlowPair`, or `ModeReady`! -/
structure TerminalHarmonicSlotInput
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    {U V₀ Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (par : PhysicalFeedbackParameters n stage)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V₀ Z i Cut)
    (m : ℕ) (a : Fin G.count)
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} where
  owner : «ι»
  key : ℕ ⊕ ℕ
  k : ℤ
  hk_pos : 0 < k
  hk_le : k ≤ 4
  orient : mixedGridLabel G.labels a = Finsupp.single key k ∨
    mixedGridLabel G.labels a = -Finsupp.single key k
  x : ℝ
  c : CriticalEmbedding.E n
  z : CriticalEmbedding.E n
  moment : RegisteredActualSlotMomentBound site par 1 x c z
  band : Real.sqrt (site.amplitude ^ x) ≤ Real.sqrt (site.amplitude ^ blockExponent stage)
  u : {s : ℝ // 0 < s}
  hu_eq : (u : ℝ) = registeredHarmonicScale (Real.sqrt (site.amplitude ^ x) ^ 2) k
  hwave : wave key = Real.sqrt (site.amplitude ^ x) ^ 2
  hdelta : site.δ ≤ Real.sqrt (site.amplitude ^ x) ^ 2
  hd1 : Real.sqrt (site.amplitude ^ x) ^ 2 ≤ 1
  hu1 : (u : ℝ) ≤ 1
  hclock : site.δ ≤ 2 * (u : ℝ) ^ 2
  N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n)
    site.reference (site.chart owner) site.σ
  yc : CriticalEmbedding.E n
  P : MaterialHaarRoom law body N₁ yc
  metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n
  stress : N₁.stress = j
  ord : ℕ
  hord : m + 4 ≤ ord
  t : ℝ
  B_row : ℝ
  I_row : ℝ
  paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t B_row I_row
  w_proj : {s : ℝ // 0 < s}
  hfit_w : (w_proj : ℝ) ≤ 2 * t
  hscale_w : (w_proj : ℝ) =
    33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128
  hu2t : (u : ℝ) ≤ 2 * t
  ownerCenter : CriticalEmbedding.E n
  space : ℝ
  center : c ∈ closedBall ownerCenter space
  buffer : closedBall ownerCenter space ⊆ P.window
  hOin :
    let geo : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let A₀ := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose
    let mesh := Real.sqrt (site.amplitude ^ blockExponent stage)
    ball z (2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh))) ⊆ closedBall ownerCenter space
  hOwin :
    let geo : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let A₀ := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose
    let mesh := Real.sqrt (site.amplitude ^ blockExponent stage)
    (site.chart owner).symm '' ball z (2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh))) ⊆ site.window owner
  henter :
    site.amplitude ≤ (ownerRetunedEntry site.atlas ⟨site.window, site.closed, site.inside⟩
      par m B_row I_row : ℝ)
  ξ : StrongDual ℝ (CriticalEmbedding.E n)
  cap : ℝ
  hξ : ‖ξ‖ ≤ cap
  hreg : phase key = (rim.affine site.center site.scale owner ξ (-(ξ c))).phase
  cG : ℝ
  G₀ : ℝ
  R₀ : ℝ
  R_B : ℝ
  F₀ : ℝ
  E_geo : ℝ
  hcG : 0 < cG
  hG0 : 0 ≤ G₀
  geoDiv : PhysicalSourceRowGeometry N₁.stress site.slope
    (site.G ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M))
    N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
    (P.window ∩ (site.chart owner).target) (P.window ∩ (site.chart owner).target)
    u 1 ord cG G₀ R₀ R_B F₀ E_geo
  domain : Set (CriticalEmbedding.E n)
  sample : Set (CriticalEmbedding.E n)
  hDopen : IsOpen domain
  hDsub : sample ⊆ domain
  hDO :
    let geo : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let A₀ := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose
    let mesh := Real.sqrt (site.amplitude ^ blockExponent stage)
    domain ⊆ ball z (2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh)))
  depth : ℕ
  gate : ℕ → CriticalEmbedding.E n → ℝ
  hgateReg : ∀ r, ContDiff ℝ ∞ (gate r)
  hgateCompact : ∀ r, HasCompactSupport (gate r)
  hgateHeld : ∀ r, tsupport (gate r) ⊆ P.window ∩ (site.chart owner).target
  hgateNested : ∀ r < depth + 1, ∀ y ∈ tsupport (gate r), gate (r + 1) y = 1
  hmaskSrc : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ (site.chart owner).source
  hgateMask : ∀ y ∈ (site.chart owner).target,
    (site.chart owner).symm y ∈ tsupport (G.partition (mixedGridCell G.labels a)) → gate 0 y = 1
  hgateSample : tsupport (gate depth) ⊆ sample
  hgateLastO :
    let geo : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let A₀ := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose
    let mesh := Real.sqrt (site.amplitude ^ blockExponent stage)
    tsupport (gate (depth + 1)) ⊆ ball z (2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh)))
  meshGate : {s : ℝ // 0 < s}
  huGate : (u : ℝ) ≤ meshGate
  Cχ : ℝ
  grade : ℕ → ℕ
  hgrade : ∀ r : Fin (depth + 1), m + 3 ≤ grade r.val
  hcut :
    let geo : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let A₀ := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose
    let mesh := Real.sqrt (site.amplitude ^ blockExponent stage)
    let O := ball z (2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh)))
    ∀ r : Fin (depth + 1), ForcingJet (grade r.val + 1) meshGate O O (gate r.val) Cχ
  β : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n)
  Bβ : ℝ
  hβ : ‖β‖ ≤ Bβ
  seed : SchwartzMap (CriticalEmbedding.E n) ((N₁.row c).ker →L[ℝ] ℂ)
  balance : Fin (depth + 1 + 1) → SchwartzMap (CriticalEmbedding.E n) ((N₁.row c).ker →L[ℝ] ℂ)
  pref : Fin (depth + 1 + 1) → SchwartzMap (CriticalEmbedding.E n) ((N₁.row c).ker →L[ℝ] ℂ)
  hstart : balance 0 = pref 0
  A : Fin (depth + 1) → SchwartzMap (CriticalEmbedding.E n) ℂ
  B : Fin (depth + 1) → SchwartzMap (CriticalEmbedding.E n) ℂ
  a_prof : Fin (depth + 1) → SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n))
  b_prof : Fin (depth + 1) → SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n))
  hRsmooth :
    let live := site.withMaterialPhases phase wave
    let e := site.chart owner
    let sym := fun W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦ W.carriers (live.phase owner) (live.wavelength owner)
    let ext := quarticFoldedSourceRows j (sym U) (sym V₀) (sym Z) e e (Finsupp.single key k) i
      (G.ownerMask (mixedGridCell G.labels a) owner)
    ContDiffOn ℝ ∞ ext.1 (P.window ∩ e.target) ∧ ContDiffOn ℝ ∞ ext.2 (P.window ∩ e.target)
  hinitial :
    let live := site.withMaterialPhases phase wave
    let e := site.chart owner
    let sym := fun W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦ W.carriers (live.phase owner) (live.wavelength owner)
    let ext := quarticFoldedSourceRows j (sym U) (sym V₀) (sym Z) e e (Finsupp.single key k) i
      (G.ownerMask (mixedGridCell G.labels a) owner)
    let rowVal := fun y v ↦ (ext.1 y v : ℂ) + Complex.I * (ext.2 y v : ℂ)
    let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
    ∀ y (q : (N₁.row c).ker), seed y q =
      rowVal (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) / 2
  hlink :
    let live := site.withMaterialPhases phase wave
    let e := site.chart owner
    let actual := materialIntegerPhase (Finsupp.single key k) (live.phase owner) (live.wavelength owner)
    let G_ref := site.reference ∘ (e.symm : CriticalEmbedding.E n → M)
    let cov := fun r : Fin (depth + 1) ↦
      ordinaryReturnCovectors c (u : ℝ) β actual (A r) (B r) (a_prof r) (b_prof r)
    let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
    let hom := fun (r : Fin (depth + 1)) y v ↦
      (homogeneousStress N₁.stress G_ref (fun y' ↦ gate r.val y' • (cov r y').1) y v : ℂ) +
        Complex.I * (homogeneousStress N₁.stress G_ref (fun y' ↦ gate r.val y' • (cov r y').2) y v : ℂ)
    ∀ (r : Fin (depth + 1)) y (q : (N₁.row c).ker),
      hom r (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) =
        actual (c + (u : ℝ) • y) *
          (balance r.castSucc y q + (pref r.succ y q - pref r.castSucc y q) - balance r.succ y q)
  hfoot : ∀ y, G.ownerMask (mixedGridCell G.labels a) owner (c + (u : ℝ) • y) = 0 →
    seed y = 0 ∧ ∀ r, pref r y = 0
  houtputs : ∀ r : Fin (depth + 1),
    tsupport (balance r.succ : CriticalEmbedding.E n → (N₁.row c).ker →L[ℝ] ℂ) ⊆
      (fun y : CriticalEmbedding.E n ↦ c + (u : ℝ) • y) ⁻¹' tsupport (gate r.val)
  M_row : ℝ
  hRowJet :
    let live := site.withMaterialPhases phase wave
    let e := site.chart owner
    let geo : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let A₀ := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose
    let mesh := Real.sqrt (site.amplitude ^ blockExponent stage)
    let O := ball z (2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh)))
    let sym := fun W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦ W.carriers (live.phase owner) (live.wavelength owner)
    let ext := quarticFoldedSourceRows j (sym U) (sym V₀) (sym Z) e e (Finsupp.single key k) i
      (G.ownerMask (mixedGridCell G.labels a) owner)
    ForcingJet (m + 3) u O O ext.1 M_row ∧ ForcingJet (m + 3) u O O ext.2 M_row
  E_prof : Fin (depth + 1) → ℝ
  hprof : ∀ r : Fin (depth + 1),
    RegisteredProfileCosts (grade r.val) 0 (A r) (B r) (a_prof r) (b_prof r) (E_prof r)
  m_rem : ℕ
  hm_rem : m ≤ m_rem
  E₀ : ℝ
  hremJet : ForcingJet m_rem u univ univ
    (fun y ↦ registeredDelayedRemainder seed balance pref (Fin.last (depth + 1))
      ((u : ℝ)⁻¹ • (y - c))) E₀

/-- Pre-state homogeneous slow-pair lift constant of a `TerminalHarmonicSlotInput`. -/
def TerminalHarmonicSlotInput.liftPrice
    {j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {U V₀ Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {par : PhysicalFeedbackParameters n stage}
    {rim : MaterialPhaseCollar site.atlas site.window}
    {phase : (ℕ ⊕ ℕ) → M → ℝ} {wave : (ℕ ⊕ ℕ) → ℝ}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V₀ Z i Cut}
    {m : ℕ} {a : Fin G.count}
    (inp : TerminalHarmonicSlotInput j site par rim phase wave G m a
      (law := law) (body := body)) : ℝ :=
  registeredFineSlowLiftPrice j (criticalDim n - n) (m + 3)
    inp.cG inp.G₀ inp.Cχ inp.cap inp.Bβ inp.B_row inp.I_row

/-- Pre-state normal forced-row lift constant of a `TerminalHarmonicSlotInput`. -/
def TerminalHarmonicSlotInput.normPrice
    {j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {U V₀ Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {par : PhysicalFeedbackParameters n stage}
    {rim : MaterialPhaseCollar site.atlas site.window}
    {phase : (ℕ ⊕ ℕ) → M → ℝ} {wave : (ℕ ⊕ ℕ) → ℝ}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V₀ Z i Cut}
    {m : ℕ} {a : Fin G.count}
    (inp : TerminalHarmonicSlotInput j site par rim phase wave G m a
      (law := law) (body := body)) : ℝ :=
  normalRowLiftPrice (criticalDim n - n) (m + 3) inp.B_row inp.I_row

/-- Exact `SlowPair` envelope constant of the delayed-terminal Hermite placement. -/
def TerminalHarmonicSlotInput.slowConst
    {j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {U V₀ Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {par : PhysicalFeedbackParameters n stage}
    {rim : MaterialPhaseCollar site.atlas site.window}
    {phase : (ℕ ⊕ ℕ) → M → ℝ} {wave : (ℕ ⊕ ℕ) → ℝ}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V₀ Z i Cut}
    {m : ℕ} {a : Fin G.count}
    (inp : TerminalHarmonicSlotInput j site par rim phase wave G m a
      (law := law) (body := body)) : ℝ :=
  (inp.liftPrice * (∑ r, inp.E_prof r) + (inp.u : ℝ) * (inp.normPrice * inp.M_row)) / (inp.u : ℝ) ^ 3

/-- Pre-state strain-residual reader constant of a `TerminalHarmonicSlotInput`. -/
def TerminalHarmonicSlotInput.readerPrice
    {j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {U V₀ Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {par : PhysicalFeedbackParameters n stage}
    {rim : MaterialPhaseCollar site.atlas site.window}
    {phase : (ℕ ⊕ ℕ) → M → ℝ} {wave : (ℕ ⊕ ℕ) → ℝ}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V₀ Z i Cut}
    {m : ℕ} {a : Fin G.count}
    (inp : TerminalHarmonicSlotInput j site par rim phase wave G m a
      (law := law) (body := body)) : ℝ :=
  registeredTerminalReaderPrice j (ownerResidualPrice n m inp.B_row inp.I_row inp.cap)

/-- **Concrete `HarmonicSlotSolution` constructor** from the delayed-terminal Hermite iteration
(for ANY stage `i : Fin 3` and BOTH `±row` orientations):
calls `MaterialHaarRoom.registered_actual_delayed_terminal_placement`, `registered_terminal_injection`,
`owner_retuned_strain_any_stage`, and `delayed_terminal_placement_slowPair` to build an actual
`HarmonicSlotSolution` with exact `K = inp.slowConst`, `total = inp.readerPrice * inp.E₀`, and
closed physical support `W = (site.chart inp.owner).symm '' tsupport (inp.gate inp.depth)`! -/
theorem exists_harmonicSlotSolution_of_delayed_terminal
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    {U V₀ Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (par : PhysicalFeedbackParameters n stage)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V₀ Z i Cut)
    (m : ℕ) (a : Fin G.count)
    (inp : TerminalHarmonicSlotInput j site par rim phase wave G m a
      (law := law) (body := body)) :
    ∃ sol : HarmonicSlotSolution j site phase wave G m a,
      sol.owner = inp.owner ∧
      sol.row = Finsupp.single inp.key inp.k ∧
      (sol.d : ℝ) = Real.sqrt (site.amplitude ^ inp.x) ∧
      sol.k = inp.k ∧
      sol.u = inp.u ∧
      sol.cap = inp.cap ∧
      sol.domain = inp.domain ∧
      sol.sample = inp.sample ∧
      sol.W = (site.chart inp.owner).symm '' tsupport (inp.gate inp.depth) ∧
      sol.K = inp.slowConst ∧
      sol.total = inp.readerPrice * inp.E₀ := by
  let live := site.withMaterialPhases phase wave
  let e := site.chart inp.owner
  let geo : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  let A₀ := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose
  let mesh := Real.sqrt (site.amplitude ^ blockExponent stage)
  let O := ball inp.z (2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh)))
  let d : {s : ℝ // 0 < s} :=
    ⟨Real.sqrt (site.amplitude ^ inp.x), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let row := Finsupp.single inp.key inp.k
  let actual := materialIntegerPhase row (live.phase inp.owner) (live.wavelength inp.owner)
  let sym := fun W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦ W.carriers (live.phase inp.owner) (live.wavelength inp.owner)
  let ext := quarticFoldedSourceRows j (sym U) (sym V₀) (sym Z) e e row i
    (G.ownerMask (mixedGridCell G.labels a) inp.owner)
  let Ω := inp.P.window ∩ e.target
  have hkp : (0 : ℝ) < inp.k := by exact_mod_cast inp.hk_pos
  have hpulse : (inp.k : ℝ) * (inp.u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 := by
    rw [inp.hu_eq, registeredHarmonicScale, Real.sq_sqrt (by positivity)]
    exact mul_div_cancel₀ _ hkp.ne'
  have hOtarget : O ⊆ e.target := fun y hy ↦ inp.N₁.inside (inp.P.inDomain (inp.buffer (inp.hOin hy)))
  have hOΩ : O ⊆ Ω := fun y hy ↦ ⟨inp.buffer (inp.hOin hy), hOtarget hy⟩
  have hΩopen : IsOpen Ω := inp.P.openWindow.inter e.open_target
  have heMax : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CriticalEmbedding.E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart inp.owner) (site.center inp.owner) site.scale
  have hσne : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have hgeoRef := reference_hermite_geometry site inp.owner inp.N₁
    (registeredStressCoordinateMetric n) inp.P.window Ω hΩopen inter_subset_left
    inp.P.inDomain inp.paid inp.u inp.hu2t inp.geoDiv
  have hharm := owner_harmonic_on_gates site rim phase wave inp.owner inp.key inp.ξ inp.c d
    inp.hreg inp.hwave inp.k inp.hk_pos inp.u hpulse m inp.hξ
  have hactualSmooth : ContDiffOn ℝ ∞ actual Ω := hharm.1.mono inter_subset_right
  have hphase_O : EqOn actual (doubleVisitPhase inp.u inp.c inp.ξ) O :=
    owner_actual_eqOn_doubleVisitPhase site rim phase wave inp.owner inp.key inp.ξ inp.c d
      inp.hreg inp.hwave inp.k inp.hk_pos inp.u hpulse hOtarget inp.hOwin
  have hmaskGeo := G.ownerMask_geometry (mixedGridCell G.labels a) inp.owner inp.hmaskSrc
  have hgateFlat (r : ℕ) (hr : r ≤ inp.depth + 1) (y : CriticalEmbedding.E n)
      (hy : y ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) inp.owner)) :
      inp.gate r y = 1 := by
    induction r with
    | zero =>
      rw [hmaskGeo.1] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      exact inp.hgateMask (e p) (e.map_source (inp.hmaskSrc hp))
        (by rw [e.left_inv (inp.hmaskSrc hp)]; exact hp)
    | succ r ih =>
      have h1 := ih (by omega)
      exact inp.hgateNested r (by omega) y (subset_tsupport _ (h1.trans_ne one_ne_zero))
  have hoff : ∀ y ∈ Ω, y ∉ tsupport (inp.gate 0) → ext.1 y = 0 ∧ ext.2 y = 0 := by
    intro y _ hnot
    have hnotMask : y ∉ tsupport (G.ownerMask (mixedGridCell G.labels a) inp.owner) := fun hm ↦
      hnot (subset_tsupport _ ((hgateFlat 0 (Nat.zero_le _) y hm).trans_ne one_ne_zero))
    have h0 : G.ownerMask (mixedGridCell G.labels a) inp.owner y = 0 :=
      image_eq_zero_of_notMem_tsupport hnotMask
    simp only [ext, quarticFoldedSourceRows, h0, zero_smul, and_self]
  have hmetric_eq : ∀ y ∈ Ω, inp.N₁.metric y = inp.N₁.metric inp.c := fun y _ ↦ by
    rw [inp.metricEq]
  have hcenterP : inp.c ∈ inp.P.window := inp.buffer inp.center
  obtain ⟨U_f, V_f, hsu, hsv, hku, hkv, hrep, hsuppU, hsuppV, hsmoothU, hsmoothV, hread⟩ :=
    inp.P.registered_actual_delayed_terminal_placement inp.c hcenterP inp.u inp.β heMax
      site.smooth hσne inp.gate inp.hgateReg inp.hgateCompact inp.hgateHeld inp.hgateNested
      inp.seed inp.balance inp.pref inp.hstart inp.A inp.B inp.a_prof inp.b_prof
      actual ext.1 ext.2 hmetric_eq hgeoRef hactualSmooth inp.hRsmooth.1 inp.hRsmooth.2
      hoff inp.hinitial inp.hlink
  let mode : QuarticModeField n M := ⟨∑ r, U_f r, ∑ r, V_f r, hsmoothU⟩
  let last := registeredDelayedRemainder inp.seed inp.balance inp.pref (Fin.last (inp.depth + 1))
  have hkeptLast : ∀ y, inp.gate (inp.depth + 1) (inp.c + (inp.u : ℝ) • y) • last y = last y := by
    let gateCut : ℕ → CriticalEmbedding.E n → ℝ := fun r ↦ inp.gate (min r (inp.depth + 1))
    have hflatCut (r : ℕ) (y : CriticalEmbedding.E n)
        (hy : y ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) inp.owner)) :
        gateCut r y = 1 :=
      hgateFlat (min r (inp.depth + 1)) (min_le_right _ _) y hy
    have hnextCut (r : ℕ) (hr : r < inp.depth + 1) (y : CriticalEmbedding.E n)
        (hy : y ∈ tsupport (gateCut r)) : gateCut (r + 1) y = 1 := by
      dsimp only [gateCut] at hy ⊢
      rw [min_eq_left hr.le] at hy
      rw [min_eq_left (Nat.succ_le_of_lt hr)]
      exact inp.hgateNested r hr y hy
    have houtCut (r : Fin (inp.depth + 1)) :
        tsupport (inp.balance r.succ : CriticalEmbedding.E n → (inp.N₁.row inp.c).ker →L[ℝ] ℂ) ⊆
          (fun y : CriticalEmbedding.E n ↦ inp.c + (inp.u : ℝ) • y) ⁻¹' tsupport (gateCut r.val) := by
      dsimp only [gateCut]
      rw [min_eq_left (Nat.le_of_lt r.isLt)]
      exact inp.houtputs r
    have hinj := (registered_terminal_injection (N := inp.depth + 1)
      (fun y : CriticalEmbedding.E n ↦ inp.c + (inp.u : ℝ) • y)
      (G.ownerMask (mixedGridCell G.labels a) inp.owner) gateCut hflatCut hnextCut
      inp.seed inp.balance inp.pref inp.hstart inp.hfoot houtCut).2
    intro y
    simpa only [gateCut, min_self] using hinj y
  have hgateLastTarget : tsupport (inp.gate (inp.depth + 1)) ⊆ e.target :=
    (inp.hgateHeld (inp.depth + 1)).trans inter_subset_right
  have hgateLastRim : e.symm '' tsupport (inp.gate (inp.depth + 1)) ⊆ rim.body inp.owner :=
    fun p hp ↦ interior_subset (rim.protects inp.owner (inp.hOwin (Set.image_mono inp.hgateLastO hp)))
  have hident : ∀ y ∈ Ω, ∀ v₁ v₂ : CriticalEmbedding.E n,
      let v := inp.N₁.stress.symm (symmetricSquareProduct (CriticalEmbedding.E n) v₁ v₂)
      let strain := fun f ↦ quarticPacketComponent e v₁ v₂
        (linearStrain (I := 𝓘(ℝ, CriticalEmbedding.E n)) site.σ site.reference f) y
      ∀ q : (inp.N₁.row inp.c).ker,
        metricKernelProjection (inp.N₁.metric y) (inp.N₁.row y) q.val =
          metricKernelProjection (inp.N₁.metric y) (inp.N₁.row y) v →
        (strain mode.realField : ℂ) + Complex.I * (strain mode.imagField : ℂ) -
          actual y * ((ext.1 y v : ℂ) + Complex.I * (ext.2 y v : ℂ)) =
          -(2 * (actual y * last ((inp.u : ℝ)⁻¹ • (y - inp.c)) q)) :=
    fun y hy v₁ v₂ q hq ↦ hread y hy v₁ v₂ q hq
  obtain ⟨_, err, _, herrEq, _, herrJet⟩ :=
    owner_retuned_strain_any_stage j site par rim inp.owner inp.P inp.metricEq inp.stress inp.paid
      m (Nat.le_trans (by omega : m + 1 ≤ m + 4) inp.hord) inp.w_proj inp.hfit_w inp.hscale_w inp.moment inp.band
      inp.center inp.buffer phase wave inp.key inp.ξ inp.hξ inp.hreg G
      (mixedGridCell G.labels a) inp.k inp.hk_pos inp.hk_le inp.u
      inp.henter inp.hOin inp.hwave hpulse inp.hmaskSrc (inp.gate (inp.depth + 1))
      hgateLastTarget hgateLastRim inp.m_rem inp.hm_rem last inp.E₀ hkeptLast inp.hremJet mode hident
  have hmet_c : inp.N₁.metric inp.c = registeredStressCoordinateMetric n := by
    rw [inp.metricEq]
  have hpair := delayed_terminal_placement_slowPair (J := m + 2) site inp.owner inp.N₁ j
    (registeredStressCoordinateMetric n) inp.c (inp.P.inDomain hcenterP) inp.stress hmet_c
    hΩopen inter_subset_right inter_subset_left inp.P.inDomain isOpen_ball hOΩ
    inp.hord inp.huGate inp.hu1 inp.hu2t inp.hcG inp.hG0 inp.paid inp.geoDiv
    inp.β inp.ξ inp.hβ inp.hξ inp.gate (inp.hgateReg 0).contDiffOn
    (inp.hgateCompact 0) (inp.hgateHeld 0) inp.grade inp.hgrade inp.hcut
    inp.A inp.B inp.a_prof inp.b_prof inp.E_prof inp.hprof actual hactualSmooth hphase_O
    ext.1 ext.2 inp.hRsmooth.1 inp.hRsmooth.2 hoff inp.hRowJet.1 inp.hRowJet.2
    U_f V_f (hsu 0) (hsv 0) (hku 0) (hkv 0) hrep
  have hgateMono (r s : ℕ) (hrs : r ≤ s) (hs : s ≤ inp.depth) :
      tsupport (inp.gate r) ⊆ tsupport (inp.gate s) := by
    induction s, hrs using Nat.le_induction with
    | base => exact Subset.rfl
    | succ s _ ih =>
      intro y hy
      exact subset_tsupport _ ((inp.hgateNested s (by omega) y (ih (by omega) hy)).trans_ne one_ne_zero)
  have hgateDepthTarget : tsupport (inp.gate inp.depth) ⊆ e.target :=
    (inp.hgateHeld inp.depth).trans inter_subset_right
  have hgateDepthO : tsupport (inp.gate inp.depth) ⊆ O :=
    inp.hgateSample.trans (inp.hDsub.trans inp.hDO)
  let W : Set M := e.symm '' tsupport (inp.gate inp.depth)
  have hWclosed : IsClosed W :=
    ((inp.hgateCompact inp.depth).image_of_continuousOn
      (e.symm.continuousOn.mono hgateDepthTarget)).isClosed
  have hWwin : W ⊆ site.window inp.owner :=
    (Set.image_mono hgateDepthO).trans inp.hOwin
  have hWmask : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ W := by
    intro p hp
    have he_p : e p ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) inp.owner) := by
      rw [hmaskGeo.1]
      exact ⟨p, hp, rfl⟩
    have h0_mem : e p ∈ tsupport (inp.gate 0) :=
      subset_tsupport _ ((hgateFlat 0 (Nat.zero_le _) (e p) he_p).trans_ne one_ne_zero)
    exact ⟨e p, hgateMono 0 inp.depth (Nat.zero_le _) le_rfl h0_mem, e.left_inv (inp.hmaskSrc hp)⟩
  have hOW : e '' W ⊆ O := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [e.right_inv (hgateDepthTarget hy)]
    exact hgateDepthO hy
  have hK0 : 0 ≤ inp.slowConst := by
    have hlift0 : 0 ≤ inp.liftPrice := abs_nonneg _
    have hnorm0 : 0 ≤ inp.normPrice := normalRowLiftPrice_nonneg _ _ _ _
    have hM0 : 0 ≤ inp.M_row := inp.hRowJet.1.budget.2.1
    have hEprof0 : ∀ r, 0 ≤ inp.E_prof r := fun r ↦
      (apply_nonneg _ _).trans ((inp.hprof r).2 0 (Nat.zero_le _)).2.1
    unfold TerminalHarmonicSlotInput.slowConst
    have hsum0 : 0 ≤ ∑ r, inp.E_prof r := Finset.sum_nonneg (fun r _ ↦ hEprof0 r)
    have hu0 : 0 < (inp.u : ℝ) := inp.u.2
    positivity
  refine ⟨{
    owner := inp.owner
    row := row
    orient := inp.orient
    d := d
    k := inp.k
    hk_pos := inp.hk_pos
    hk_le := inp.hk_le
    u := inp.u
    hu_eq := inp.hu_eq
    hdelta := inp.hdelta
    hd1 := inp.hd1
    hu1 := inp.hu1
    hclock := inp.hclock
    c := inp.c
    ξ := inp.ξ
    cap := inp.cap
    hξ := inp.hξ
    W := W
    hWclosed := hWclosed
    hWwin := hWwin
    hWmask := hWmask
    O := O
    hOopen := isOpen_ball
    hOtarget := hOtarget
    hOW := hOW
    domain := inp.domain
    sample := inp.sample
    hDopen := inp.hDopen
    hDsub := inp.hDsub
    hDO := inp.hDO
    hDwin := (Set.image_mono inp.hDO).trans inp.hOwin
    hphase := hphase_O.mono inp.hDO
    mode := mode
    hmodeIm := hsmoothV
    hmodeSupp := Set.union_subset hsuppU hsuppV
    hmodeSample := Set.union_subset (hsuppU.trans (Set.image_mono inp.hgateSample))
      (hsuppV.trans (Set.image_mono inp.hgateSample))
    K := inp.slowConst
    hK := hK0
    hpair := hpair
    total := inp.readerPrice * inp.E₀
    err := err
    herrEq := herrEq
    herrJet := herrJet
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ConcreteSlotSolution

/-! ## Section 3: Pre-chosen amplitude caps & all 3 numerical budgets (`valFee`, `errFee`, cubic velocity) -/

section NumericalBudgets

set_option backward.isDefEq.respectTransparency false

private theorem slowPairNativeFactor_nonneg (m : ℕ) (cap : ℝ) :
    0 ≤ slowPairNativeFactor m cap := by
  unfold slowPairNativeFactor ownerPhaseBudget
  have hmax : 0 ≤ max 1 (2 * cap) := zero_le_one.trans (le_max_left _ _)
  positivity

private theorem slowPairNativeFactor_mono (m : ℕ) {cap₁ cap₂ : ℝ} (hle : cap₁ ≤ cap₂) :
    slowPairNativeFactor m cap₁ ≤ slowPairNativeFactor m cap₂ := by
  unfold slowPairNativeFactor ownerPhaseBudget
  have hmax_le : max 1 (2 * cap₁) ≤ max 1 (2 * cap₂) := max_le_max le_rfl (by linarith)
  have hmax_nn : 0 ≤ max 1 (2 * cap₁) := zero_le_one.trans (le_max_left _ _)
  have hpow : max 1 (2 * cap₁) ^ (m + 3) ≤ max 1 (2 * cap₂) ^ (m + 3) :=
    pow_le_pow_left₀ hmax_nn hmax_le _
  have hbud : ‖Complex.ofRealCLM‖ * max 1 (2 * cap₁) ^ (m + 3) +
      (2 : ℝ) ^ (m + 3) * max 1 (2 * cap₁) ^ (m + 3) * ‖Complex.I‖ ≤
      ‖Complex.ofRealCLM‖ * max 1 (2 * cap₂) ^ (m + 3) +
      (2 : ℝ) ^ (m + 3) * max 1 (2 * cap₂) ^ (m + 3) * ‖Complex.I‖ :=
    add_le_add (mul_le_mul_of_nonneg_left hpow (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hbud (by positivity)) (by norm_num)) (by positivity)

private theorem inv_cube_le_four_rpow_neg_three_halves
    {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) (hclock : δ ≤ 2 * u ^ 2) :
    (u ^ 3)⁻¹ ≤ 4 * δ ^ (-(3 : ℝ) / 2) := by
  have hhalf : δ / 2 ≤ u ^ 2 := by linarith
  have hpow : (δ / 2) ^ ((3 : ℝ) / 2) ≤ (u ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hhalf (by norm_num)
  have hu3 : (u ^ 2) ^ ((3 : ℝ) / 2) = u ^ 3 := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le]
    norm_num
  rw [hu3] at hpow
  have hinv : (u ^ 3)⁻¹ ≤ ((δ / 2) ^ ((3 : ℝ) / 2))⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hpow
  have hsplit : ((δ / 2) ^ ((3 : ℝ) / 2))⁻¹ = (2 : ℝ) ^ ((3 : ℝ) / 2) * δ ^ (-(3 : ℝ) / 2) := by
    rw [Real.div_rpow hδ.le (by norm_num : (0 : ℝ) ≤ 2), inv_div, div_eq_mul_inv,
      ← Real.rpow_neg hδ.le]
    ring_nf
  have h2le4 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
    have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤ (4 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact (sq_le_sq₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)).mp hsq
  calc
    (u ^ 3)⁻¹ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * δ ^ (-(3 : ℝ) / 2) := hinv.trans_eq hsplit
    _ ≤ 4 * δ ^ (-(3 : ℝ) / 2) := mul_le_mul_of_nonneg_right h2le4 (Real.rpow_nonneg hδ.le _)

/-- Unconditional pre-state bound for ANY `PhysicalFeedbackParameters n r`:
`3 * (par.β + par.η) ≤ 1 / 160` and `((3 : ℝ≥0) : ℝ≥0) ≤ ((2 * nativeGridFeedbackDepth n r + 3 : ℕ) : ℝ≥0)`! -/
theorem physicalFeedbackParameters_three_tau_le {n r : ℕ}
    (par : PhysicalFeedbackParameters n r) :
    3 * (par.β + par.η) ≤ 1 / 160 ∧
    (3 : ℝ≥0) ≤ ((2 * nativeGridFeedbackDepth n r + 3 : ℕ) : ℝ≥0) := by
  have hbe : blockExponent r ≤ 1 / 32768 := blockExponent_le r
  have hbeta : par.β ≤ blockExponent r / 8192 := by linarith only [par.fine_width]
  have hnn : 0 ≤ 2 * (n : ℝ) * par.β := by
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have : 0 < par.β := par.beta_pos
    positivity
  have heta : par.η ≤ (32 / 10000) * blockExponent r / 4 := by
    have hdet := par.determinant_loss
    unfold physicalFeedbackMargin at hdet
    linarith only [hdet, hnn]
  constructor
  · linarith only [hbe, hbeta, heta]
  · exact_mod_cast Nat.le_add_left 3 (2 * nativeGridFeedbackDepth n r)

/-- For `pricedGridParameters`, ANY stage `i : Fin 3`, and ANY `growth : ℝ≥0` with
`(growth : ℝ) * (par.β + par.η) ≤ 1 / 80` (including `growth = 3` unconditionally!),
the combined single-letter movement loss `(primaryCount.loss + sourceₛ.loss + growth) * τ`
leaves an explicit positive reserve `≥ 1 / 160` below `1 / 40`! -/
theorem pricedGridParameters_harmonic_movement_margin
    {«ι» M : Type*} {S : Type} {n q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
    [Fintype «ι»] [DecidableEq «ι»]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (i : Fin 3) (growth : ℝ≥0) :
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun l : Fin 3 ↦ (rawRates l).buffered
    let pricesₛ := cost.physicalAtlasPrices atlas windows.window windows.closed windows.inside r m₀
    let countₛ := nativeGridCountRate «ι» n
    let par := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis atlas windows r m₀ rawRates cost
    let tauₛ := par.β + par.η
    let book := prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ pricesₛ countₛ
    (growth : ℝ) * tauₛ ≤ 1 / 80 →
    ((cost.primaryCount.loss : ℝ) + (((book.1 i).positiveRate).loss : ℝ) + (growth : ℝ)) * tauₛ +
      1 / 160 ≤ 1 / 40 := by
  intro depthₛ ratesₛ pricesₛ countₛ par tauₛ book hgrow
  let inv := nativeGridParameterLoss (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M)
    j β basis r m₀ ratesₛ pricesₛ countₛ
  have hfee := physicalSamplingParameters_fee n r Finset.univ inv (Finset.mem_univ i)
  change (((i.val + 2 : ℕ) : ℝ) * (pricesₛ.primaryCount.loss : ℝ) + ((book.1 i).loss : ℝ)) * tauₛ ≤
    1 / 160 at hfee
  have hpc_eq : pricesₛ.primaryCount.loss = cost.primaryCount.loss := rfl
  have hsrc_eq : ((book.1 i).positiveRate).loss = (book.1 i).loss := rfl
  rw [hpc_eq] at hfee
  rw [hsrc_eq]
  have htau0 : 0 ≤ tauₛ := add_nonneg par.beta_pos.le par.eta_pos.le
  have h1le : (1 : ℝ) ≤ ((i.val + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.val + 2 by omega)
  have hle_cnt : (cost.primaryCount.loss : ℝ) ≤ ((i.val + 2 : ℕ) : ℝ) * (cost.primaryCount.loss : ℝ) :=
    le_mul_of_one_le_left cost.primaryCount.loss.2 h1le
  have hbase : ((cost.primaryCount.loss : ℝ) + ((book.1 i).loss : ℝ)) * tauₛ ≤ 1 / 160 :=
    (mul_le_mul_of_nonneg_right (add_le_add hle_cnt le_rfl) htau0).trans hfee
  linarith only [hbase, hgrow]

/-- Explicit positive pre-state amplitude cap for the active-slot `valFee` movement budget. -/
def harmonicMovementCap (m : ℕ) (T_move cap N_cnt C_vel srcCoeff margin : ℝ) : {s : ℝ // 0 < s} :=
  let debit := |N_cnt| * (4 * (|packetTransitionPrice T_move (m + 2)| *
    (|slowPairNativeFactor m cap| * (|C_vel| * |srcCoeff|))))
  ⟨fixedSourceThreshold debit margin 1, by
    unfold fixedSourceThreshold debit
    exact lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)⟩

/-- **Budget 1 — Movement budget (`valFee`) for ALL stages `i : Fin 3`** from ONE pre-chosen
amplitude cap `h ≤ harmonicMovementCap`: discharges
`(cnt : ℝ) * ((√h)^(i.succ.val + 1) * valFee) ≤ h^((i.succ.val + 1)/2 - 1/40) * δ^(-3 * i.succ.val / 2)`! -/
theorem harmonic_movement_budget_of_cap
    (m : ℕ) (i : Fin 3) (T_move cap N_cnt C_vel margin : ℝ)
    (source : ForcingSeedRate) (loss_cnt : ℝ) (growth : ℝ≥0)
    (hT : 0 ≤ T_move) (hmargin : 0 < margin) :
    let capH := harmonicMovementCap m T_move cap N_cnt C_vel (source.coefficient : ℝ) margin
    ∀ {h δ τ : ℝ}, 0 < h → h ≤ 1 → h ≤ (capH : ℝ) → 0 < δ → 0 ≤ τ →
      loss_cnt + ((source.loss : ℝ) + (growth : ℝ)) * τ + margin ≤ 1 / 40 →
      ∀ (cnt : ℕ) (u : {s : ℝ // 0 < s}) (K : ℝ),
        (cnt : ℝ) ≤ N_cnt * h ^ (-loss_cnt) →
        δ ≤ 2 * (u : ℝ) ^ 2 → 0 ≤ K →
        (u : ℝ) ^ 3 * K ≤ C_vel * source.value h δ τ i.val * h ^ (-(growth : ℝ) * τ) →
        let valFee := packetTransitionPrice T_move (m + 2) * (slowPairNativeFactor m cap * K)
        0 ≤ (Real.sqrt h) ^ (i.succ.val + 1) * valFee ∧
        (cnt : ℝ) * ((Real.sqrt h) ^ (i.succ.val + 1) * valFee) ≤
          h ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * (i.succ.val : ℝ) / 2) := by
  intro capH h δ τ hp hsmall henter hδ hτ hloss cnt u K hcnt hclock hK0 huK valFee
  have hpt0 : 0 ≤ packetTransitionPrice T_move (m + 2) := by
    unfold packetTransitionPrice
    have : 0 ≤ ∑ k ∈ Finset.range (m + 2 + 1), ((k + 1).factorial : ℝ) * T_move ^ (k + 1) :=
      Finset.sum_nonneg (fun _ _ ↦ by positivity)
    linarith
  have hfac0 : 0 ≤ slowPairNativeFactor m cap := slowPairNativeFactor_nonneg m cap
  have hval0 : 0 ≤ valFee := mul_nonneg hpt0 (mul_nonneg hfac0 hK0)
  have hsqrt0 : 0 ≤ (Real.sqrt h) ^ (i.succ.val + 1) := pow_nonneg (Real.sqrt_nonneg h) _
  refine ⟨mul_nonneg hsqrt0 hval0, ?_⟩
  have hK_le : K ≤ (4 * (|C_vel| * (source.coefficient : ℝ))) *
      h ^ (-((source.loss : ℝ) + (growth : ℝ)) * τ) * δ ^ (-3 * (i.succ.val : ℝ) / 2) := by
    have hK_inv : K = ((u : ℝ) ^ 3)⁻¹ * ((u : ℝ) ^ 3 * K) := by
      rw [inv_mul_cancel_left₀ (pow_ne_zero 3 u.2.ne')]
    have hinv_le : ((u : ℝ) ^ 3)⁻¹ ≤ 4 * δ ^ (-(3 : ℝ) / 2) :=
      inv_cube_le_four_rpow_neg_three_halves hδ u.2 hclock
    have hsrc0 : 0 ≤ source.value h δ τ i.val := source.value_nonneg hp.le hδ.le τ i.val
    have hgrow0 : 0 ≤ h ^ (-(growth : ℝ) * τ) := Real.rpow_nonneg hp.le _
    have hC_le : C_vel * source.value h δ τ i.val * h ^ (-(growth : ℝ) * τ) ≤
        |C_vel| * (source.coefficient : ℝ) *
          h ^ (-((source.loss : ℝ) + (growth : ℝ)) * τ) * δ ^ (-3 * (i.val : ℝ) / 2) := by
      have h1 : C_vel * source.value h δ τ i.val * h ^ (-(growth : ℝ) * τ) ≤
          |C_vel| * source.value h δ τ i.val * h ^ (-(growth : ℝ) * τ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self C_vel) hsrc0) hgrow0
      refine h1.trans_eq ?_
      unfold ForcingSeedRate.value
      rw [show -((source.loss : ℝ) + (growth : ℝ)) * τ =
        -(source.loss : ℝ) * τ + -(growth : ℝ) * τ by ring, Real.rpow_add hp]
      ring
    have hrhs0 : 0 ≤ (u : ℝ) ^ 3 * K := mul_nonneg (pow_nonneg u.2.le 3) hK0
    calc
      K = ((u : ℝ) ^ 3)⁻¹ * ((u : ℝ) ^ 3 * K) := hK_inv
      _ ≤ (4 * δ ^ (-(3 : ℝ) / 2)) *
          (|C_vel| * (source.coefficient : ℝ) *
            h ^ (-((source.loss : ℝ) + (growth : ℝ)) * τ) * δ ^ (-3 * (i.val : ℝ) / 2)) :=
        mul_le_mul hinv_le (huK.trans hC_le) hrhs0 (by positivity)
      _ = (4 * (|C_vel| * (source.coefficient : ℝ))) *
          h ^ (-((source.loss : ℝ) + (growth : ℝ)) * τ) *
          (δ ^ (-(3 : ℝ) / 2) * δ ^ (-3 * (i.val : ℝ) / 2)) := by ring
      _ = (4 * (|C_vel| * (source.coefficient : ℝ))) *
          h ^ (-((source.loss : ℝ) + (growth : ℝ)) * τ) * δ ^ (-3 * (i.succ.val : ℝ) / 2) := by
        rw [← Real.rpow_add hδ]
        congr 2
        rw [Fin.val_succ]
        push_cast
        ring
  let debit := |N_cnt| * (4 * (|packetTransitionPrice T_move (m + 2)| *
    (|slowPairNativeFactor m cap| * (|C_vel| * |(source.coefficient : ℝ)|))))
  have hdebit0 : 0 ≤ debit := by unfold debit; positivity
  have hcnt_abs : (cnt : ℝ) ≤ |N_cnt| * h ^ (-loss_cnt) :=
    hcnt.trans (mul_le_mul_of_nonneg_right (le_abs_self N_cnt) (Real.rpow_nonneg hp.le _))
  have hval_le : valFee ≤ (4 * (|packetTransitionPrice T_move (m + 2)| *
      (|slowPairNativeFactor m cap| * (|C_vel| * |(source.coefficient : ℝ)|)))) *
      h ^ (-((source.loss : ℝ) + (growth : ℝ)) * τ) * δ ^ (-3 * (i.succ.val : ℝ) / 2) := by
    have hprod := mul_le_mul_of_nonneg_left hK_le (mul_nonneg hpt0 hfac0)
    refine (show valFee = packetTransitionPrice T_move (m + 2) * slowPairNativeFactor m cap * K by
      unfold valFee; ring).trans_le ?_
    refine hprod.trans_eq ?_
    rw [abs_of_nonneg hpt0, abs_of_nonneg hfac0, abs_of_nonneg (NNReal.coe_nonneg source.coefficient)]
    ring
  have hprod_le : (cnt : ℝ) * valFee ≤ debit *
      h ^ (-(loss_cnt + ((source.loss : ℝ) + (growth : ℝ)) * τ)) *
      δ ^ (-3 * (i.succ.val : ℝ) / 2) := by
    have hmul := mul_le_mul hcnt_abs hval_le hval0 (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hp.le _))
    refine hmul.trans_eq ?_
    unfold debit
    rw [show -(loss_cnt + ((source.loss : ℝ) + (growth : ℝ)) * τ) =
      -loss_cnt + -((source.loss : ℝ) + (growth : ℝ)) * τ by ring, Real.rpow_add hp]
    ring
  have hsqrt_eq : (Real.sqrt h) ^ (i.succ.val + 1) = h ^ (((i.succ.val : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (h ^ (1 / 2 : ℝ)) (i.succ.val + 1),
      ← Real.rpow_mul hp.le]
    congr 1
    push_cast
    ring
  have hfund := fixedSourceThreshold_spec hdebit0 hmargin one_pos
  have hpaid : debit * h ^ margin ≤ 1 := by
    simpa only [one_mul, mul_one, pow_one, mul_comm] using
      hfund.2.2 h 1 hp henter one_pos le_rfl 1 le_rfl debit hdebit0 le_rfl
  have hexp_ge : margin ≤ 1 / 40 - (loss_cnt + ((source.loss : ℝ) + (growth : ℝ)) * τ) := by
    linarith only [hloss]
  have hpow_le : h ^ (1 / 40 - (loss_cnt + ((source.loss : ℝ) + (growth : ℝ)) * τ)) ≤ h ^ margin :=
    Real.rpow_le_rpow_of_exponent_ge hp hsmall hexp_ge
  have hpaid_full : debit * h ^ (1 / 40 - (loss_cnt + ((source.loss : ℝ) + (growth : ℝ)) * τ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hpow_le hdebit0).trans hpaid
  calc
    (cnt : ℝ) * ((Real.sqrt h) ^ (i.succ.val + 1) * valFee)
        = (Real.sqrt h) ^ (i.succ.val + 1) * ((cnt : ℝ) * valFee) := by ring
    _ ≤ h ^ (((i.succ.val : ℝ) + 1) / 2) *
        (debit * h ^ (-(loss_cnt + ((source.loss : ℝ) + (growth : ℝ)) * τ)) *
          δ ^ (-3 * (i.succ.val : ℝ) / 2)) := by
      rw [hsqrt_eq]
      exact mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg hp.le _)
    _ = (debit * h ^ (1 / 40 - (loss_cnt + ((source.loss : ℝ) + (growth : ℝ)) * τ))) *
        (h ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * (i.succ.val : ℝ) / 2)) := by
      have hexp : (((i.succ.val : ℝ) + 1) / 2) +
          -(loss_cnt + ((source.loss : ℝ) + (growth : ℝ)) * τ) =
          (1 / 40 - (loss_cnt + ((source.loss : ℝ) + (growth : ℝ)) * τ)) +
          (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) := by ring
      calc
        h ^ (((i.succ.val : ℝ) + 1) / 2) *
            (debit * h ^ (-(loss_cnt + ((source.loss : ℝ) + (growth : ℝ)) * τ)) *
              δ ^ (-3 * (i.succ.val : ℝ) / 2))
            = debit * (h ^ (((i.succ.val : ℝ) + 1) / 2) *
                h ^ (-(loss_cnt + ((source.loss : ℝ) + (growth : ℝ)) * τ))) *
                δ ^ (-3 * (i.succ.val : ℝ) / 2) := by ring
        _ = debit * h ^ ((((i.succ.val : ℝ) + 1) / 2) +
              -(loss_cnt + ((source.loss : ℝ) + (growth : ℝ)) * τ)) *
              δ ^ (-3 * (i.succ.val : ℝ) / 2) := by rw [← Real.rpow_add hp]
        _ = debit * (h ^ (1 / 40 - (loss_cnt + ((source.loss : ℝ) + (growth : ℝ)) * τ)) *
              h ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40)) *
              δ ^ (-3 * (i.succ.val : ℝ) / 2) := by rw [hexp, Real.rpow_add hp]
        _ = _ := by ring
    _ ≤ 1 * (h ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * (i.succ.val : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_right hpaid_full
        (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hδ.le _))
    _ = h ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * (i.succ.val : ℝ) / 2) := one_mul _

/-- **Budget 2 — Error budget (`errFee`) for ALL stages `i : Fin 3`** directly from the
pre-state `ActualTerminalPayment.registeredTerminalEntry` cap! -/
theorem harmonic_error_budget_of_cap
    (m : ℕ) (i : Fin 3) (T_err reader N_cnt loss_cnt B₁ B₂ γ : ℝ)
    (hT : 0 ≤ T_err) (hreader : 0 ≤ reader) (hroom : 9 / 8 + loss_cnt < γ) :
    let capE := registeredTerminalEntry m T_err reader N_cnt loss_cnt B₁ B₂ γ γ (9 / 8)
    ∀ {h : ℝ}, 0 < h → h ≤ 1 → h ≤ (capE : ℝ) →
      ∀ (cnt : ℕ) (E₀ : ℝ),
        (cnt : ℝ) ≤ N_cnt * h ^ (-loss_cnt) →
        0 ≤ E₀ → E₀ ≤ B₁ * h ^ γ + B₂ * h ^ γ →
        let errFee := forcingTransitionPrice T_err m * (reader * E₀)
        0 ≤ (Real.sqrt h) ^ (i.succ.val + 1) * errFee ∧
        (cnt : ℝ) * ((Real.sqrt h) ^ (i.succ.val + 1) * errFee) ≤ h ^ (2 + 1 / 8 : ℝ) := by
  intro capE h hp hsmall henter cnt E₀ hcnt hE0 hEbound errFee
  have hft0 : 0 ≤ forcingTransitionPrice T_err m := by
    unfold forcingTransitionPrice
    refine Finset.sum_nonneg (fun k _ ↦ ?_)
    unfold packetTransportPrice
    positivity
  have herr0 : 0 ≤ errFee := mul_nonneg hft0 (mul_nonneg hreader hE0)
  have hsqrt0 : 0 ≤ (Real.sqrt h) ^ (i.succ.val + 1) := pow_nonneg (Real.sqrt_nonneg h) _
  refine ⟨mul_nonneg hsqrt0 herr0, ?_⟩
  let debit := |N_cnt| * (|forcingTransitionPrice T_err m| * (|reader| * (|B₁| + |B₂|)))
  have hdebit0 : 0 ≤ debit := by unfold debit; positivity
  have hgap : 0 < γ - loss_cnt - 9 / 8 := by linarith only [hroom]
  have hE_abs : E₀ ≤ (|B₁| + |B₂|) * h ^ γ := by
    rw [add_mul]
    exact hEbound.trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_abs_self B₁) (Real.rpow_nonneg hp.le _))
      (mul_le_mul_of_nonneg_right (le_abs_self B₂) (Real.rpow_nonneg hp.le _)))
  have herr_le : errFee ≤ |forcingTransitionPrice T_err m| * (|reader| * (|B₁| + |B₂|)) * h ^ γ := by
    unfold errFee
    rw [abs_of_nonneg hft0, abs_of_nonneg hreader, mul_assoc (forcingTransitionPrice T_err m),
      mul_assoc reader]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_abs hreader) hft0
  have hcnt_abs : (cnt : ℝ) ≤ |N_cnt| * h ^ (-loss_cnt) :=
    hcnt.trans (mul_le_mul_of_nonneg_right (le_abs_self N_cnt) (Real.rpow_nonneg hp.le _))
  have hprod : (cnt : ℝ) * errFee ≤ debit * h ^ (γ - loss_cnt) := by
    have hmul := mul_le_mul hcnt_abs herr_le herr0 (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hp.le _))
    refine hmul.trans_eq ?_
    unfold debit
    rw [sub_eq_add_neg, Real.rpow_add hp]
    ring
  have hfund := fixedSourceThreshold_spec hdebit0 hgap one_pos
  have henter' : h ≤ fixedSourceThreshold debit (γ - loss_cnt - 9 / 8) 1 := by
    simpa only [capE, registeredTerminalEntry, min_self] using henter
  have hpaid : debit * h ^ (γ - loss_cnt - 9 / 8) ≤ 1 := by
    simpa only [one_mul, mul_one, pow_one, mul_comm] using
      hfund.2.2 h 1 hp henter' one_pos le_rfl 1 le_rfl debit hdebit0 le_rfl
  have hnine : (cnt : ℝ) * errFee ≤ h ^ (9 / 8 : ℝ) := by
    calc
      (cnt : ℝ) * errFee ≤ debit * h ^ (γ - loss_cnt) := hprod
      _ = (debit * h ^ (γ - loss_cnt - 9 / 8)) * h ^ (9 / 8 : ℝ) := by
        rw [mul_assoc debit, ← Real.rpow_add hp, sub_add_cancel]
      _ ≤ 1 * h ^ (9 / 8 : ℝ) := mul_le_mul_of_nonneg_right hpaid (Real.rpow_nonneg hp.le _)
      _ = h ^ (9 / 8 : ℝ) := one_mul _
  have hsqrt_le : (Real.sqrt h) ^ (i.succ.val + 1) ≤ h := by
    have hsq : (Real.sqrt h) ^ 2 = h := Real.sq_sqrt hp.le
    have hle1 : Real.sqrt h ≤ 1 := Real.sqrt_le_one.mpr hsmall
    have h2le : 2 ≤ i.succ.val + 1 := by rw [Fin.val_succ]; omega
    calc
      (Real.sqrt h) ^ (i.succ.val + 1) ≤ (Real.sqrt h) ^ 2 :=
        pow_le_pow_of_le_one (Real.sqrt_nonneg h) hle1 h2le
      _ = h := hsq
  calc
    (cnt : ℝ) * ((Real.sqrt h) ^ (i.succ.val + 1) * errFee)
        = (Real.sqrt h) ^ (i.succ.val + 1) * ((cnt : ℝ) * errFee) := by ring
    _ ≤ h * h ^ (9 / 8 : ℝ) :=
      mul_le_mul hsqrt_le hnine (mul_nonneg (Nat.cast_nonneg cnt) herr0) hp.le
    _ = h ^ (2 + 1 / 8 : ℝ) := by
      rw [show (2 + 1 / 8 : ℝ) = 1 + 9 / 8 by norm_num, Real.rpow_add hp, Real.rpow_one]

/-- **Budget 3 — Demodulated cubic velocity cap** with explicit pre-state `(fixed, growth)`:
discharges `(u : ℝ)^3 * (((u : ℝ) + 2 * cap) * K) ≤ source.value h δ τ t * h^(-(growth : ℝ) * τ) * fixed`
with ZERO extra amplitude restriction (`u^3` cancels identically!). -/
theorem harmonic_cubic_velocity_budget
    {h δ τ : ℝ} (hp : 0 < h) (hsmall : h ≤ 1) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (source : ForcingSeedRate) (stageIdx : ℕ) (growth : ℝ≥0)
    (cap cap_max P_lift S_prof P_norm M_row C_prof C_src : ℝ)
    (hcap0 : 0 ≤ cap) (hcap_le : cap ≤ cap_max)
    (hPlift : 0 ≤ P_lift) (hSprof : 0 ≤ S_prof) (hPnorm : 0 ≤ P_norm) (hMrow : 0 ≤ M_row)
    (hCsrc : 0 ≤ C_src)
    (u : {s : ℝ // 0 < s}) (hu1 : (u : ℝ) ≤ 1)
    (hprof_le : P_lift * S_prof ≤ C_prof * source.value h δ τ stageIdx * h ^ (-(growth : ℝ) * τ))
    (hnorm_le : P_norm * M_row ≤ C_src * source.value h δ τ stageIdx) :
    let K := (P_lift * S_prof + (u : ℝ) * (P_norm * M_row)) / (u : ℝ) ^ 3
    let fixed : ℝ≥0 := ⟨max 0 ((1 + 2 * max 0 cap_max) * (max 0 C_prof + C_src)), le_max_left _ _⟩
    (u : ℝ) ^ 3 * K ≤ (max 0 C_prof + C_src) * source.value h δ τ stageIdx * h ^ (-(growth : ℝ) * τ) ∧
    (u : ℝ) ^ 3 * (((u : ℝ) + 2 * cap) * K) ≤
      source.value h δ τ stageIdx * h ^ (-(growth : ℝ) * τ) * (fixed : ℝ) := by
  intro K fixed
  have hsrc0 : 0 ≤ source.value h δ τ stageIdx := source.value_nonneg hp.le hδ τ stageIdx
  have h1le_pow : 1 ≤ h ^ (-(growth : ℝ) * τ) := by
    rw [show -(growth : ℝ) * τ = -((growth : ℝ) * τ) by ring, Real.rpow_neg hp.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hp _)).mpr
      (Real.rpow_le_one hp.le hsmall (mul_nonneg growth.2 hτ))
  have hcancel : (u : ℝ) ^ 3 * K = P_lift * S_prof + (u : ℝ) * (P_norm * M_row) := by
    unfold K
    exact mul_div_cancel₀ _ (pow_ne_zero 3 u.2.ne')
  have hu_norm : (u : ℝ) * (P_norm * M_row) ≤ C_src * source.value h δ τ stageIdx * h ^ (-(growth : ℝ) * τ) := by
    calc
      (u : ℝ) * (P_norm * M_row) ≤ 1 * (P_norm * M_row) :=
        mul_le_mul_of_nonneg_right hu1 (mul_nonneg hPnorm hMrow)
      _ = P_norm * M_row := one_mul _
      _ ≤ C_src * source.value h δ τ stageIdx := hnorm_le
      _ = (C_src * source.value h δ τ stageIdx) * 1 := (mul_one _).symm
      _ ≤ (C_src * source.value h δ τ stageIdx) * h ^ (-(growth : ℝ) * τ) :=
        mul_le_mul_of_nonneg_left h1le_pow (mul_nonneg hCsrc hsrc0)
  have hprof_le' : P_lift * S_prof ≤ max 0 C_prof * source.value h δ τ stageIdx * h ^ (-(growth : ℝ) * τ) :=
    hprof_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 0 C_prof) hsrc0) (Real.rpow_nonneg hp.le _))
  have huK : (u : ℝ) ^ 3 * K ≤
      (max 0 C_prof + C_src) * source.value h δ τ stageIdx * h ^ (-(growth : ℝ) * τ) := by
    rw [hcancel]
    calc
      P_lift * S_prof + (u : ℝ) * (P_norm * M_row)
          ≤ max 0 C_prof * source.value h δ τ stageIdx * h ^ (-(growth : ℝ) * τ) +
            C_src * source.value h δ τ stageIdx * h ^ (-(growth : ℝ) * τ) := add_le_add hprof_le' hu_norm
      _ = (max 0 C_prof + C_src) * source.value h δ τ stageIdx * h ^ (-(growth : ℝ) * τ) := by ring
  refine ⟨huK, ?_⟩
  have hfac_le : (u : ℝ) + 2 * cap ≤ 1 + 2 * max 0 cap_max := by
    have hcm : cap ≤ max 0 cap_max := hcap_le.trans (le_max_right 0 cap_max)
    linarith only [hu1, hcm]
  have hfac0 : 0 ≤ (u : ℝ) + 2 * cap := by linarith only [u.2, hcap0]
  have hK0 : 0 ≤ (u : ℝ) ^ 3 * K := by
    rw [hcancel]
    exact add_nonneg (mul_nonneg hPlift hSprof) (mul_nonneg u.2.le (mul_nonneg hPnorm hMrow))
  have hfixed_ge : (1 + 2 * max 0 cap_max) * (max 0 C_prof + C_src) ≤ (fixed : ℝ) :=
    le_max_right _ _
  calc
    (u : ℝ) ^ 3 * (((u : ℝ) + 2 * cap) * K)
        = ((u : ℝ) + 2 * cap) * ((u : ℝ) ^ 3 * K) := by ring
    _ ≤ (1 + 2 * max 0 cap_max) *
        ((max 0 C_prof + C_src) * source.value h δ τ stageIdx * h ^ (-(growth : ℝ) * τ)) :=
      mul_le_mul hfac_le huK hK0 (by positivity)
    _ = source.value h δ τ stageIdx * h ^ (-(growth : ℝ) * τ) *
        ((1 + 2 * max 0 cap_max) * (max 0 C_prof + C_src)) := by ring
    _ ≤ source.value h δ τ stageIdx * h ^ (-(growth : ℝ) * τ) * (fixed : ℝ) :=
      mul_le_mul_of_nonneg_left hfixed_ge (mul_nonneg hsrc0 (Real.rpow_nonneg hp.le _))

/-- Connects `registered_terminal_driven_balance` (`ActualTerminalDrive`) directly to the
`growth = 3` profile sum bound `∑ r, E_prof r ≤ (∑ r, sol r * (unit r + feed r)) * h^(-3 * (par.β + par.η))`! -/
theorem slot_driven_profile_sum_bound
    {n stage depth : ℕ} (par : PhysicalFeedbackParameters n stage)
    (cost feed solution : Fin (depth + 1) → ℝ)
    (nc : ∀ r, 0 ≤ cost r) (nf : ∀ r, 0 ≤ feed r) (ns : ∀ r, 0 ≤ solution r)
    {h : ℝ} (hp : 0 < h) (hsmall : h ≤ 1)
    (balance : Fin (depth + 1 + 1) → ℝ) (injected E_prof : Fin (depth + 1) → ℝ)
    (hbal0 : balance 0 = 0)
    (hinj : ∀ r, injected r ≤ feed r * h ^ (registeredTerminalDriveExponent par r.val))
    (hstep : ∀ r : Fin (depth + 1),
      balance r.succ ≤ cost r * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) *
        (balance r.castSucc + injected r))
    (hprof : ∀ r : Fin (depth + 1),
      E_prof r ≤ solution r * (h ^ (-par.η) * (balance r.castSucc + injected r))) :
    let unit := registeredTerminalDrive cost feed
    (∑ r, E_prof r) ≤
      (∑ r, solution r * (unit r.val + feed r)) * h ^ (-(3 : ℝ) * (par.β + par.η)) := by
  intro unit
  have hdriven := (registered_terminal_driven_balance par cost feed nc nf).2 h hp hsmall
    balance injected hbal0 hinj hstep
  have hpow : h ^ (-3 * par.η) ≤ h ^ (-(3 : ℝ) * (par.β + par.η)) :=
    Real.rpow_le_rpow_of_exponent_ge hp hsmall (by linarith only [par.beta_pos])
  have hunit0 := (registered_terminal_driven_balance par cost feed nc nf).1
  calc
    (∑ r, E_prof r)
        ≤ ∑ r, solution r * ((unit r.val + feed r) * h ^ (-3 * par.η)) :=
      Finset.sum_le_sum (fun r _ ↦ (hprof r).trans (mul_le_mul_of_nonneg_left (hdriven.2.1 r) (ns r)))
    _ = (∑ r, solution r * (unit r.val + feed r)) * h ^ (-3 * par.η) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r _ ↦ by ring)
    _ ≤ (∑ r, solution r * (unit r.val + feed r)) * h ^ (-(3 : ℝ) * (par.β + par.η)) :=
      mul_le_mul_of_nonneg_left hpow
        (Finset.sum_nonneg (fun r _ ↦ mul_nonneg (ns r) (add_nonneg (hunit0 r.val) (nf r))))

end NumericalBudgets

/-! ## Section 4: End-to-end wiring into `harmonic_mode_solver_complete_split_and_propagate` & stage-0 `PhysicalBand` -/

private theorem slot_partition_nonempty
    {κ «ι» Cut M : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    {L : MixedPhysicalSite κ «ι» n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (hbody : ∀ c, G.body c = L.chart (G.origin c) '' tsupport (G.partition c))
    (a : Fin G.count) :
    (tsupport (G.partition (mixedGridCell G.labels a))).Nonempty := by
  let c := mixedGridCell G.labels a
  let lbl := mixedGridLabel G.labels a
  have hsel : lbl ∈ selectedReturnWordSet (G.palette c) (i.val + 2) (G.body c)
      (L.forcing U V Z i (G.origin c)) := (mixedGridIndex G.labels a).2.property
  obtain ⟨_, _, _, w, hw, _⟩ := selectedReturnWordSet_spec hsel
  rw [hbody c] at hw
  obtain ⟨p, hp, _⟩ := hw
  exact ⟨p, hp⟩

section EndToEndTerminalWiring

set_option backward.isDefEq.respectTransparency false

variable {«ι» Cut M : Type*} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)}

/-- **Grand end-to-end Round 5 theorem**:
eliminates ALL abstract `HarmonicSlotSolution` records, ALL manual `active`/`cnt` slot-count
constructions (discharged automatically via `G.harmonic_count` + `history_fine_return_cells`),
and ALL THREE manual numerical fee/velocity budget inequalities (`valFee`, `errFee`, and
demodulated cubic velocity cap with explicit pre-state `(fixed, growth)`!), chaining concrete
delayed-terminal Hermite inputs `TerminalHarmonicSlotInput` directly into
`harmonic_mode_solver_complete_split_and_propagate` from ONE pre-chosen amplitude cap! -/
theorem terminal_harmonic_complete_split_and_propagate
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    {U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {t : Fin 2}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (mean : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc)
    (move : (cost.meanMovement t.castSucc : ℝ) ≤ 3) (last : (cost.meanError t.castSucc : ℝ) ≤ 3)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave G cover)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    {cap u : ℝ} (hu : u ≤ 1)
    (paid : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ u)
    (fraction : {s : ℝ // 0 < s})
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (o : «ι» → CriticalEmbedding.E n) (mesh : {s : ℝ // 0 < s}) (index : Cut → Fin n → ℤ)
    (unique : Injective (fun c ↦ (G.origin c, index c)))
    (hbody : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh
      (G.origin c) (index c))
    (hmask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh
      (G.origin c) (index c))
    (size : (mesh : ℝ) ≤ 1)
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss = cost.primaryCount.loss +
      ((quarticFeedbackOrder m₀ (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤
      (cost.mean 1).loss)
    (cap_max C_prof C_src reader_max B₁ B₂ γ : ℝ) (growth : ℝ≥0)
    (hCsrc0 : 0 ≤ C_src) (hreader0 : 0 ≤ reader_max)
    (growthBound : growth ≤ ((2 * nativeGridFeedbackDepth n r + 3 : ℕ) : ℝ≥0)) :
    let live := site.withMaterialPhases phase wave
    let depthₛ := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
    let orderₛ := quarticFeedbackSourceOrder m₀ depthₛ t.castSucc
    let ratesₛ := fun l : Fin 3 ↦ (rawRates l).buffered
    let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesOf := fun K : NativeGridSeedCosts ↦
      K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let countₛ := nativeGridCountRate «ι» n
    let parOf := fun K : NativeGridSeedCosts ↦
      pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates K
    let par := parOf cost
    let tauₛ := par.β + par.η
    let bookOf := fun K : NativeGridSeedCosts ↦
      prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) countₛ
    let ratesAtₛ := prepaidGridRates (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M)
      j β basis r m₀ depthₛ ratesₛ (pricesOf cost) countₛ par
    let earlyₛ := earlyMixedWeightPrices (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas windowsₛ
      m₀ depthₛ ratesₛ ratesAtₛ cost.primaryCount.coefficient
    let fineₛ := blockExponent r + 2 * par.β
    let v : {s : ℝ // 0 < s} :=
      ⟨Real.sqrt (site.amplitude ^ fineₛ), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let sourceₛ := ((bookOf cost).1 t.castSucc).positiveRate
    let singleCount := historyFineCellRate «ι» n (pricesOf cost).primaryCount
    let fixed : ℝ≥0 := ⟨max 0 ((1 + 2 * max 0 cap_max) * (max 0 C_prof + C_src)), le_max_left _ _⟩
    let rate := historyFineSingleRate sourceₛ grade₀ fixed growth
    let extra := (pricesOf cost).chart t * (singleCount.times rate).coefficient
    let raised := historyFineReturnBook cost t extra
    let N_cell : ℝ := 8 * ((Fintype.card «ι» : ℝ) * (2 * (Real.sqrt (n : ℝ) + 1) + 5) ^ n) *
      (cost.primaryCount.coefficient : ℝ)
    let loss_cnt : ℝ := (cost.primaryCount.loss : ℝ) * tauₛ
    let capMove := harmonicMovementCap grade₀ (site.transition (grade₀ + 2)) cap_max N_cell
      (max 0 C_prof + C_src) (sourceₛ.coefficient : ℝ) (1 / 160)
    let capErr := registeredTerminalEntry grade₀ (site.transition grade₀) reader_max N_cell
      loss_cnt B₁ B₂ γ γ (9 / 8)
    let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    let velocity := fun (Y : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (l : Fin 3) ↦ ∀ a z, z ∈ site.obs a →
      live.observedVelocityWindow Y a orderₛ v ((bookOf cost).2 l) tauₛ l.val z
    (growth : ℝ) * tauₛ ≤ 1 / 80 →
    9 / 8 + loss_cnt < γ →
    site.amplitude ≤ min (capMove : ℝ) (capErr : ℝ) →
    (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * tauₛ →
    (∑ a, ((earlyₛ a).1 ^ 2 + (earlyₛ a).2 ^ 2)) ≤ cap →
    site.exponent = fineₛ →
    site.amplitude ≤ pricedGridAmplitudeCap (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas windowsₛ
      r m₀ rawRates cost fraction →
    Real.sqrt (site.amplitude ^ fineₛ) ≤ mesh →
    ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → ((ℕ ⊕ ℕ) →₀ ℤ) → MixedIntegerWord (ℕ ⊕ ℕ) «ι» (StressCoordinateModel n)
        (CriticalEmbedding.E n) n q,
      ∀ a, keep a →
        let W := mixedGridWord live G.labels G.origin geometry a
        let maskAt := fun y : CriticalEmbedding.E n ↦
          G.partition (mixedGridCell G.labels a) ((live.chart (G.origin (mixedGridCell G.labels a))).symm y)
        (ratesₛ t.castSucc).words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude orderₛ ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧ G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = fineₛ ∧ site.amplitude ^ par.detLoss ≤ (cost.buffered.det t.castSucc : ℝ) * W.determinant ∧
        W.samples = G.body (mixedGridCell G.labels a)) →
    velocity U 0 → (1 ≤ t.castSucc.val → velocity V 1) → (2 ≤ t.castSucc.val → velocity Z 2) →
    ∀ (inps : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      TerminalHarmonicSlotInput j site par rim phase wave G grade₀ a
        (law := law) (body := body)),
    (∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
      let inp := inps a ha
      let c := mixedGridCell G.labels a
      let ob := G.origin c
      Real.sqrt (site.amplitude ^ inp.x) ≤ (mesh : ℝ) ∧
      (∀ y ∈ (site.chart inp.owner).symm '' inp.domain,
        site.chart ob y ∈ closedBall (nativeGridCenter (o ob) mesh (index c))
          (materialGridRadius n mesh)) ∧
      inp.cap ≤ cap_max ∧
      inp.liftPrice * (∑ r, inp.E_prof r) ≤
        C_prof * sourceₛ.value site.amplitude site.δ tauₛ t.val *
          site.amplitude ^ (-(growth : ℝ) * tauₛ) ∧
      inp.normPrice * inp.M_row ≤ C_src * sourceₛ.value site.amplitude site.δ tauₛ t.val ∧
      inp.readerPrice * inp.E₀ ≤ reader_max * (B₁ * site.amplitude ^ γ + B₂ * site.amplitude ^ γ)) →
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut,
      let B := historyFineReturnStage j β basis r m₀ rawRates cost site phase wave t extra A
      A.spectrum = G ∧ A.mean = mean ∧ A.output.hasLetterOrder (t.castSucc.val + 2) ∧
      parOf raised = par ∧
      (∀ a, a < t.succ → (bookOf raised).2 a = (bookOf cost).2 a) ∧
      (B.spectrum = G ∧ B.output = A.output ∧
        B.mean.value = A.mean.value ∧ B.mean.error = A.mean.error) ∧
      (∀ k : Fin 3, t.castSucc < k → ∀ b z, z ∈ site.obs b →
        live.observedVelocityWindow B.output b (quarticFeedbackSourceOrder m₀ depthₛ k)
          ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parOf raised).β)),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          ((bookOf raised).2 t.succ) ((parOf raised).β + (parOf raised).η) (t.val + 1) z) := by
  intro live depthₛ grade₀ orderₛ ratesₛ windowsₛ pricesOf countₛ parOf par tauₛ bookOf
    ratesAtₛ earlyₛ fineₛ v sourceₛ singleCount fixed rate extra raised N_cell loss_cnt
    capMove capErr keep velocity hgrow_small hroom_err hcapBoth hloss hfits hwidth hsmall
    hfitsFine hevidence pa pb pc inps hslotData
  have hexists : ∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
      ∃ sol : HarmonicSlotSolution j site phase wave G grade₀ a,
        sol.owner = (inps a ha).owner ∧
        sol.row = Finsupp.single (inps a ha).key (inps a ha).k ∧
        (sol.d : ℝ) = Real.sqrt (site.amplitude ^ (inps a ha).x) ∧
        sol.k = (inps a ha).k ∧
        sol.u = (inps a ha).u ∧
        sol.cap = (inps a ha).cap ∧
        sol.domain = (inps a ha).domain ∧
        sol.sample = (inps a ha).sample ∧
        sol.W = (site.chart (inps a ha).owner).symm '' tsupport ((inps a ha).gate (inps a ha).depth) ∧
        sol.K = (inps a ha).slowConst ∧
        sol.total = (inps a ha).readerPrice * (inps a ha).E₀ :=
    fun a ha ↦ exists_harmonicSlotSolution_of_delayed_terminal j site par rim phase wave G
      grade₀ a (inps a ha)
  choose sols hown hrow hd hk hu_sol hcap_sol hdom hsamp hW hK_sol htot_sol using hexists
  have htau0 : 0 ≤ tauₛ := add_nonneg par.beta_pos.le par.eta_pos.le
  have hδp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hTmove0 : 0 ≤ site.transition (grade₀ + 2) :=
    zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed
      site.inside (grade₀ + 2)).1
  have hTerr0 : 0 ≤ site.transition grade₀ :=
    zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed
      site.inside grade₀).1
  have hpt0 : 0 ≤ packetTransitionPrice (site.transition (grade₀ + 2)) (grade₀ + 2) := by
    unfold packetTransitionPrice
    have : 0 ≤ ∑ k ∈ Finset.range (grade₀ + 2 + 1),
        ((k + 1).factorial : ℝ) * site.transition (grade₀ + 2) ^ (k + 1) :=
      Finset.sum_nonneg (fun _ _ ↦ by positivity)
    linarith
  have hft0 : 0 ≤ forcingTransitionPrice (site.transition grade₀) grade₀ := by
    unfold forcingTransitionPrice
    refine Finset.sum_nonneg (fun k _ ↦ ?_)
    unfold packetTransportPrice
    positivity
  have hmargin : loss_cnt + ((sourceₛ.loss : ℝ) + (growth : ℝ)) * tauₛ + 1 / 160 ≤ 1 / 40 := by
    have hm := pricedGridParameters_harmonic_movement_margin (q := q) j β basis site.atlas windowsₛ
      r m₀ rawRates cost t.castSucc growth hgrow_small
    unfold loss_cnt
    linarith only [hm]
  have hbody_eq (c : Cut) : G.body c = site.chart (G.origin c) '' tsupport (G.partition c) := by
    rw [hbody c]
    unfold physicalGridSourceBody
    rw [hmask c]
  have hnonempty (a : Fin G.count) : (tsupport (G.partition (mixedGridCell G.labels a))).Nonempty :=
    slot_partition_nonempty G hbody_eq a
  refine harmonic_mode_solver_complete_split_and_propagate (q := q) j β basis site phase wave G
    r m₀ rawRates cost mean move last sols cover rooms many hu paid fraction overlap o mesh index
    unique hbody hmask size zero initial reserve fixed growth growthBound
    hloss hfits hwidth hsmall hfitsFine hevidence pa pb pc ?_ ?_
  · intro b z hz
    let pt := (site.chart b).symm z
    let cells := Finset.univ.filter (fun c : Cut ↦
      (tsupport (G.partition c)).Nonempty ∧
      site.chart (G.origin c) pt ∈ closedBall (nativeGridCenter (o (G.origin c)) mesh (index c))
        (materialGridRadius n mesh))
    let active := Finset.univ.filter (fun a : Fin G.count ↦
      (mixedGridLabel G.labels a).support.card ≤ 1 ∧ mixedGridCell G.labels a ∈ cells)
    let cnt := ∑ c ∈ cells, 8 * (G.palette c).card
    have hcnt_le : (cnt : ℝ) ≤ N_cell * site.amplitude ^ (-loss_cnt) := by
      have hpaidCells := (history_fine_return_cells site phase wave G cover rooms tauₛ
        (pricesOf cost).primaryCount many hloss o mesh index unique pt).bound
      refine hpaidCells.trans_eq ?_
      change ((8 * ((Fintype.card «ι» : ℝ) * (2 * (Real.sqrt (n : ℝ) + 1) + 5) ^ n) *
          (cost.primaryCount.coefficient : ℝ)) *
          site.amplitude ^ (-((0 : ℝ) + (cost.primaryCount.loss : ℝ)) * tauₛ) *
          site.δ ^ (-3 * ((0 : ℕ) : ℝ) / 2)) = N_cell * site.amplitude ^ (-loss_cnt)
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one, zero_add, N_cell, loss_cnt]
      congr 2
      ring
    have hactive_card : active.card ≤ cnt :=
      G.harmonic_count active cells (fun _ h ↦ (Finset.mem_filter.mp h).2.1)
        (fun _ h ↦ (Finset.mem_filter.mp h).2.2)
    have hoff_W : ∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
        a ∉ active → pt ∉ (sols a ha).W := by
      intro a ha hnot hmemW
      rw [hW a ha] at hmemW
      have hmemDom : pt ∈ (site.chart (inps a ha).owner).symm '' (inps a ha).domain :=
        (Set.image_mono ((inps a ha).hgateSample.trans (inps a ha).hDsub)) hmemW
      have hball := (hslotData a ha).2.1 pt hmemDom
      have hcell : mixedGridCell G.labels a ∈ cells :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonempty a, hball⟩
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hcell⟩)
    -- Uniform movement bound V₀ and error bound E₀_bar across all active single-letter slots
    let u₀ : {s : ℝ // 0 < s} := ⟨Real.sqrt (site.δ / 2), Real.sqrt_pos.mpr (by positivity)⟩
    have hu0_clock : site.δ ≤ 2 * (u₀ : ℝ) ^ 2 := by
      change site.δ ≤ 2 * Real.sqrt (site.δ / 2) ^ 2
      rw [Real.sq_sqrt (by positivity)]
      linarith
    let K_bar := (max 0 C_prof + C_src) * sourceₛ.value site.amplitude site.δ tauₛ t.val *
      site.amplitude ^ (-(growth : ℝ) * tauₛ) / (u₀ : ℝ) ^ 3
    have hK_bar0 : 0 ≤ K_bar := by
      unfold K_bar
      have hsrc0 := sourceₛ.value_nonneg site.positive.le hδp.le tauₛ t.val
      have hpow0 := Real.rpow_nonneg site.positive.le (-(growth : ℝ) * tauₛ)
      have hC0 : 0 ≤ max 0 C_prof + C_src := add_nonneg (le_max_left 0 C_prof) hCsrc0
      positivity
    have huK_bar : (u₀ : ℝ) ^ 3 * K_bar ≤
        (max 0 C_prof + C_src) * sourceₛ.value site.amplitude site.δ tauₛ t.val *
          site.amplitude ^ (-(growth : ℝ) * tauₛ) := by
      unfold K_bar
      rw [mul_div_cancel₀ _ (pow_ne_zero 3 u₀.2.ne')]
    have hmove := harmonic_movement_budget_of_cap grade₀ t.castSucc (site.transition (grade₀ + 2))
      cap_max N_cell (max 0 C_prof + C_src) (1 / 160) sourceₛ loss_cnt growth hTmove0 (by norm_num)
      site.positive site.small (hcapBoth.trans (min_le_left _ _)) hδp htau0 hmargin
      cnt u₀ K_bar hcnt_le hu0_clock hK_bar0 huK_bar
    let E_bar := max 0 (B₁ * site.amplitude ^ γ + B₂ * site.amplitude ^ γ)
    have hE_bar0 : 0 ≤ E_bar := le_max_left _ _
    have hE_bar_le : E_bar ≤ |B₁| * site.amplitude ^ γ + |B₂| * site.amplitude ^ γ := by
      apply max_le (add_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg site.positive.le _))
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg site.positive.le _)))
      exact add_le_add
        (mul_le_mul_of_nonneg_right (le_abs_self B₁) (Real.rpow_nonneg site.positive.le _))
        (mul_le_mul_of_nonneg_right (le_abs_self B₂) (Real.rpow_nonneg site.positive.le _))
    have hcapErr_abs : (capErr : ℝ) =
        (registeredTerminalEntry grade₀ (site.transition grade₀) reader_max N_cell loss_cnt
          |B₁| |B₂| γ γ (9 / 8) : ℝ) := by
      simp only [capErr, registeredTerminalEntry, abs_abs]
    have herr := harmonic_error_budget_of_cap grade₀ t.castSucc (site.transition grade₀) reader_max
      N_cell loss_cnt |B₁| |B₂| γ hTerr0 hreader0 hroom_err site.positive site.small
      ((hcapBoth.trans (min_le_right _ _)).trans_eq hcapErr_abs) cnt E_bar hcnt_le hE_bar0 hE_bar_le
    let V₀ := (Real.sqrt site.amplitude) ^ (t.castSucc.succ.val + 1) *
      (packetTransitionPrice (site.transition (grade₀ + 2)) (grade₀ + 2) *
        (slowPairNativeFactor grade₀ cap_max * K_bar))
    let E₀_val := (Real.sqrt site.amplitude) ^ (t.castSucc.succ.val + 1) *
      (forcingTransitionPrice (site.transition grade₀) grade₀ * (reader_max * E_bar))
    refine ⟨active, cnt, V₀, E₀_val, fun _ h ↦ (Finset.mem_filter.mp h).2.1, hactive_card,
      hoff_W, ?_, hmove.1, herr.1, hmove.2, herr.2⟩
    intro a ha _
    let inp := inps a ha
    have hdata := hslotData a ha
    have hcap0 : 0 ≤ inp.cap := (norm_nonneg inp.ξ).trans inp.hξ
    have hlift0 : 0 ≤ inp.liftPrice := abs_nonneg _
    have hSprof0 : 0 ≤ ∑ r, inp.E_prof r := Finset.sum_nonneg (fun r _ ↦
      (apply_nonneg _ _).trans ((inp.hprof r).2 0 (Nat.zero_le _)).2.1)
    have hnorm0 : 0 ≤ inp.normPrice := normalRowLiftPrice_nonneg _ _ _ _
    have hM0 : 0 ≤ inp.M_row := inp.hRowJet.1.budget.2.1
    have hcub := harmonic_cubic_velocity_budget site.positive site.small hδp.le htau0
      sourceₛ t.val growth inp.cap cap_max inp.liftPrice (∑ r, inp.E_prof r) inp.normPrice inp.M_row
      C_prof C_src hcap0 hdata.2.2.1 hlift0 hSprof0 hnorm0 hM0 hCsrc0 inp.u inp.hu1
      hdata.2.2.2.1 hdata.2.2.2.2.1
    have hu0_le_u : (u₀ : ℝ) ≤ (inp.u : ℝ) := by
      change Real.sqrt (site.δ / 2) ≤ (inp.u : ℝ)
      rw [Real.sqrt_le_iff]
      exact ⟨inp.u.2.le, by linarith only [inp.hclock]⟩
    have hu3_le : (u₀ : ℝ) ^ 3 ≤ (inp.u : ℝ) ^ 3 := pow_le_pow_left₀ u₀.2.le hu0_le_u 3
    have hK_le_bar : (sols a ha).K ≤ K_bar := by
      rw [hK_sol a ha]
      unfold TerminalHarmonicSlotInput.slowConst K_bar
      have hnum := hcub.1
      calc
        (inp.liftPrice * (∑ r, inp.E_prof r) + (inp.u : ℝ) * (inp.normPrice * inp.M_row)) / (inp.u : ℝ) ^ 3
            = ((inp.u : ℝ) ^ 3 * inp.slowConst) / (inp.u : ℝ) ^ 3 := by
              unfold TerminalHarmonicSlotInput.slowConst
              rw [mul_div_cancel₀ _ (pow_ne_zero 3 inp.u.2.ne')]
        _ ≤ ((max 0 C_prof + C_src) * sourceₛ.value site.amplitude site.δ tauₛ t.val *
              site.amplitude ^ (-(growth : ℝ) * tauₛ)) / (inp.u : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right hnum (pow_nonneg inp.u.2.le 3)
        _ ≤ ((max 0 C_prof + C_src) * sourceₛ.value site.amplitude site.δ tauₛ t.val *
              site.amplitude ^ (-(growth : ℝ) * tauₛ)) / (u₀ : ℝ) ^ 3 := by
          have hnum0 : 0 ≤ (max 0 C_prof + C_src) * sourceₛ.value site.amplitude site.δ tauₛ t.val *
              site.amplitude ^ (-(growth : ℝ) * tauₛ) :=
            mul_nonneg (mul_nonneg (add_nonneg (le_max_left 0 C_prof) hCsrc0)
              (sourceₛ.value_nonneg site.positive.le hδp.le tauₛ t.val))
              (Real.rpow_nonneg site.positive.le _)
          exact div_le_div_of_nonneg_left hnum0 (pow_pos u₀.2 3) hu3_le
    constructor
    · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.sqrt_nonneg _) _)
      unfold HarmonicSlotSolution.valFee
      rw [hcap_sol a ha]
      refine mul_le_mul_of_nonneg_left ?_ hpt0
      exact mul_le_mul (slowPairNativeFactor_mono grade₀ hdata.2.2.1) hK_le_bar
        (sols a ha).hK (slowPairNativeFactor_nonneg grade₀ cap_max)
    · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.sqrt_nonneg _) _)
      unfold HarmonicSlotSolution.errFee
      rw [htot_sol a ha]
      refine mul_le_mul_of_nonneg_left ?_ hft0
      exact hdata.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left (le_max_right 0 _) hreader0)
  · intro a ha
    let inp := inps a ha
    have hdata := hslotData a ha
    have hcap0 : 0 ≤ inp.cap := (norm_nonneg inp.ξ).trans inp.hξ
    have hlift0 : 0 ≤ inp.liftPrice := abs_nonneg _
    have hSprof0 : 0 ≤ ∑ r, inp.E_prof r := Finset.sum_nonneg (fun r _ ↦
      (apply_nonneg _ _).trans ((inp.hprof r).2 0 (Nat.zero_le _)).2.1)
    have hnorm0 : 0 ≤ inp.normPrice := normalRowLiftPrice_nonneg _ _ _ _
    have hM0 : 0 ≤ inp.M_row := inp.hRowJet.1.budget.2.1
    have hcub := harmonic_cubic_velocity_budget site.positive site.small hδp.le htau0
      sourceₛ t.val growth inp.cap cap_max inp.liftPrice (∑ r, inp.E_prof r) inp.normPrice inp.M_row
      C_prof C_src hcap0 hdata.2.2.1 hlift0 hSprof0 hnorm0 hM0 hCsrc0 inp.u inp.hu1
      hdata.2.2.2.1 hdata.2.2.2.2.1
    refine ⟨?_, ?_, ?_⟩
    · rw [hd a ha]
      exact hdata.1
    · rw [hown a ha, hdom a ha]
      exact hdata.2.1
    · rw [hu_sol a ha, hcap_sol a ha, hK_sol a ha]
      exact hcub.2

end EndToEndTerminalWiring

/-! ## Section 4b: Stage-0 `PhysicalBand.total` delayed-terminal solver -/

section Stage0TerminalPhysicalBand

variable {«ι» Cut M : Type*} {n stage : ℕ} [Fintype Cut] [DecidableEq Cut]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)}

/-- Abstract zero-mean stage-0 delayed-terminal solver: builds all `HarmonicSlotSolution`s from
concrete `TerminalHarmonicSlotInput`s, pays both `valFee` and `errFee` budgets from ONE pre-chosen
amplitude cap `h ≤ min capMove capErr` via `history_fine_return_cells`, and delivers the full
stage-0 unique-mode, diagonal-source, `G.reads`, `ModeReady`, velocity `ForcingJet`, and
`quarticModeBill` package! -/
theorem terminal_stage0_harmonic_solver_of_primary
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (par : PhysicalFeedbackParameters n stage)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (zero : U.weight.mean = 0)
    (hlab : ∀ l : Fin U.weight.count, U.label l = Finsupp.single (Sum.inl l.val) (1 : ℤ))
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (named : ∀ l, cover.primary l = Sum.inl l.val)
    (rooms : roomPaletteBound site phase wave G cover)
    (primaryRate sourceRate : ForcingSeedRate)
    (hcharged : cover.countRate ≤ primaryRate.coefficient)
    (o : «ι» → CriticalEmbedding.E n) (mesh : {s : ℝ // 0 < s}) (index : Cut → Fin n → ℤ)
    (unique : Injective (fun c ↦ (G.origin c, index c)))
    (hbody : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh
      (G.origin c) (index c))
    (hmask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh
      (G.origin c) (index c))
    (cellRoom : Cut → Set (CriticalEmbedding.E n))
    (m : ℕ)
    (cap_max C_prof C_src reader_max B₁ B₂ γ margin : ℝ) (growth : ℝ≥0)
    (hCsrc0 : 0 ≤ C_src) (hreader0 : 0 ≤ reader_max) (hmargin0 : 0 < margin)
    (inps : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      TerminalHarmonicSlotInput j site par rim phase wave G m a
        (law := law) (body := body)) :
    let live := site.withMaterialPhases phase wave
    let tauₛ := par.β + par.η
    let N_cell : ℝ := 8 * ((Fintype.card «ι» : ℝ) * (2 * (Real.sqrt (n : ℝ) + 1) + 5) ^ n) *
      (primaryRate.coefficient : ℝ)
    let loss_cnt : ℝ := (primaryRate.loss : ℝ) * tauₛ
    let capMove := harmonicMovementCap m (site.transition (m + 2)) cap_max N_cell
      (max 0 C_prof + C_src) (sourceRate.coefficient : ℝ) margin
    let capErr := registeredTerminalEntry m (site.transition m) reader_max N_cell
      loss_cnt B₁ B₂ γ γ (9 / 8)
    (∀ c, G.palette c = fourierCellPrimaryPalette live U cover (G.origin c) (cellRoom c)) →
    (cover.loss : ℝ) ≤ loss_cnt →
    loss_cnt + ((sourceRate.loss : ℝ) + (growth : ℝ)) * tauₛ + margin ≤ 1 / 40 →
    9 / 8 + loss_cnt < γ →
    site.amplitude ≤ min (capMove : ℝ) (capErr : ℝ) →
    (∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
      let inp := inps a ha
      let c := mixedGridCell G.labels a
      let ob := G.origin c
      (∀ y ∈ (site.chart inp.owner).symm '' inp.domain,
        site.chart ob y ∈ closedBall (nativeGridCenter (o ob) mesh (index c))
          (materialGridRadius n mesh)) ∧
      inp.cap ≤ cap_max ∧
      inp.liftPrice * (∑ r, inp.E_prof r) ≤
        C_prof * sourceRate.value site.amplitude site.δ tauₛ 0 *
          site.amplitude ^ (-(growth : ℝ) * tauₛ) ∧
      inp.normPrice * inp.M_row ≤ C_src * sourceRate.value site.amplitude site.δ tauₛ 0 ∧
      inp.readerPrice * inp.E₀ ≤ reader_max * (B₁ * site.amplitude ^ γ + B₂ * site.amplitude ^ γ)) →
    ∃ (sols : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
        HarmonicSlotSolution j site phase wave G m a),
      let harm := assembledHarmonicData j site phase wave G m sols
      let p := assembledHarmonicModes j site phase wave G m sols
      (∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
        let sol := sols a ha
        (∃! j₀ : Fin U.weight.count,
          mixedGridLabel G.labels a = Finsupp.single (Sum.inl j₀.val) (2 : ℤ) ∨
          mixedGridLabel G.labels a = -Finsupp.single (Sum.inl j₀.val) (2 : ℤ)) ∧
        (∃ j₀ : Fin U.weight.count,
          (mixedGridLabel G.labels a = Finsupp.single (Sum.inl j₀.val) (2 : ℤ) ∨
            mixedGridLabel G.labels a = -Finsupp.single (Sum.inl j₀.val) (2 : ℤ)) ∧
          ∀ u v z,
            foldedIntegerSource
              (live.forcing U U U 0 (G.origin (mixedGridCell G.labels a)) u v z)
              (Finsupp.single (Sum.inl j₀.val) (2 : ℤ)) =
              stage0DiagonalFoldedValue live U (G.origin (mixedGridCell G.labels a)) u v z j₀) ∧
        G.reads harm a ∧
        harm.ModeReady site.chart site.obs site.reference site.σ site.δ m a (p a) ∧
        (∀ b z, z ∈ site.obs b →
          NativePacketBound (site.chart b) z (m + 2) site.δ (p a).imagField (harm.packetValue b z a)) ∧
        tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ sol.W ∧
        ForcingJet (m + 2) sol.u sol.domain sol.sample
          (fun x ↦ (historyModeVelocity site phase wave sol.owner (mixedGridLabel G.labels a) (p a) x).1)
          (((sol.u : ℝ) + 2 * sol.cap) * sol.K) ∧
        ForcingJet (m + 2) sol.u sol.domain sol.sample
          (fun x ↦ (historyModeVelocity site phase wave sol.owner (mixedGridLabel G.labels a) (p a) x).2)
          (((sol.u : ℝ) + 2 * sol.cap) * sol.K)) ∧
      quarticModeBill live 1 m harm (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) := by
  intro live tauₛ N_cell loss_cnt capMove capErr hpal hloss hmargin hroom_err hcapBoth hslotData
  have hexists : ∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
      ∃ sol : HarmonicSlotSolution j site phase wave G m a,
        sol.owner = (inps a ha).owner ∧
        sol.row = Finsupp.single (inps a ha).key (inps a ha).k ∧
        (sol.d : ℝ) = Real.sqrt (site.amplitude ^ (inps a ha).x) ∧
        sol.k = (inps a ha).k ∧
        sol.u = (inps a ha).u ∧
        sol.cap = (inps a ha).cap ∧
        sol.domain = (inps a ha).domain ∧
        sol.sample = (inps a ha).sample ∧
        sol.W = (site.chart (inps a ha).owner).symm '' tsupport ((inps a ha).gate (inps a ha).depth) ∧
        sol.K = (inps a ha).slowConst ∧
        sol.total = (inps a ha).readerPrice * (inps a ha).E₀ :=
    fun a ha ↦ exists_harmonicSlotSolution_of_delayed_terminal j site par rim phase wave G
      m a (inps a ha)
  choose sols _ _ _ _ _ hcap_sol _ _ hW hK_sol htot_sol using hexists
  refine ⟨sols, ?_⟩
  apply stage0_harmonic_solver_of_primary j site phase wave U zero hlab G cover named cellRoom m
    sols hpal
  intro b z hz
  have htau0 : 0 ≤ tauₛ := add_nonneg par.beta_pos.le par.eta_pos.le
  have hδp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hTmove0 : 0 ≤ site.transition (m + 2) :=
    zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed
      site.inside (m + 2)).1
  have hTerr0 : 0 ≤ site.transition m :=
    zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed
      site.inside m).1
  have hpt0 : 0 ≤ packetTransitionPrice (site.transition (m + 2)) (m + 2) := by
    unfold packetTransitionPrice
    have : 0 ≤ ∑ k ∈ Finset.range (m + 2 + 1),
        ((k + 1).factorial : ℝ) * site.transition (m + 2) ^ (k + 1) :=
      Finset.sum_nonneg (fun _ _ ↦ by positivity)
    linarith
  have hft0 : 0 ≤ forcingTransitionPrice (site.transition m) m := by
    unfold forcingTransitionPrice
    refine Finset.sum_nonneg (fun k _ ↦ ?_)
    unfold packetTransportPrice
    positivity
  have hbody_eq (c : Cut) : G.body c = site.chart (G.origin c) '' tsupport (G.partition c) := by
    rw [hbody c]
    unfold physicalGridSourceBody
    rw [hmask c]
  have hnonempty (a : Fin G.count) : (tsupport (G.partition (mixedGridCell G.labels a))).Nonempty :=
    slot_partition_nonempty G hbody_eq a
  let pt := (site.chart b).symm z
  let cells := Finset.univ.filter (fun c : Cut ↦
    (tsupport (G.partition c)).Nonempty ∧
    site.chart (G.origin c) pt ∈ closedBall (nativeGridCenter (o (G.origin c)) mesh (index c))
      (materialGridRadius n mesh))
  let cnt2 := ∑ c ∈ cells, 2 * (G.palette c).card
  have hcnt2_le : (cnt2 : ℝ) ≤ N_cell * site.amplitude ^ (-loss_cnt) := by
    have hle8 : cnt2 ≤ ∑ c ∈ cells, 8 * (G.palette c).card :=
      Finset.sum_le_sum (fun c _ ↦ Nat.mul_le_mul_right _ (by omega))
    have hpaidCells := (history_fine_return_cells site phase wave G cover rooms tauₛ
      primaryRate hcharged hloss o mesh index unique pt).bound
    refine (by exact_mod_cast hle8 : (cnt2 : ℝ) ≤ ((∑ c ∈ cells, 8 * (G.palette c).card : ℕ) : ℝ)).trans
      (hpaidCells.trans_eq ?_)
    change ((8 * ((Fintype.card «ι» : ℝ) * (2 * (Real.sqrt (n : ℝ) + 1) + 5) ^ n) *
        (primaryRate.coefficient : ℝ)) *
        site.amplitude ^ (-((0 : ℝ) + (primaryRate.loss : ℝ)) * tauₛ) *
        site.δ ^ (-3 * ((0 : ℕ) : ℝ) / 2)) = N_cell * site.amplitude ^ (-loss_cnt)
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one, zero_add, N_cell, loss_cnt]
    congr 2
    ring
  let u₀ : {s : ℝ // 0 < s} := ⟨Real.sqrt (site.δ / 2), Real.sqrt_pos.mpr (by positivity)⟩
  have hu0_clock : site.δ ≤ 2 * (u₀ : ℝ) ^ 2 := by
    change site.δ ≤ 2 * Real.sqrt (site.δ / 2) ^ 2
    rw [Real.sq_sqrt (by positivity)]
    linarith
  let K_bar := (max 0 C_prof + C_src) * sourceRate.value site.amplitude site.δ tauₛ 0 *
    site.amplitude ^ (-(growth : ℝ) * tauₛ) / (u₀ : ℝ) ^ 3
  have hK_bar0 : 0 ≤ K_bar := by
    unfold K_bar
    have hsrc0 := sourceRate.value_nonneg site.positive.le hδp.le tauₛ 0
    have hpow0 := Real.rpow_nonneg site.positive.le (-(growth : ℝ) * tauₛ)
    have hC0 : 0 ≤ max 0 C_prof + C_src := add_nonneg (le_max_left 0 C_prof) hCsrc0
    positivity
  have huK_bar : (u₀ : ℝ) ^ 3 * K_bar ≤
      (max 0 C_prof + C_src) * sourceRate.value site.amplitude site.δ tauₛ 0 *
        site.amplitude ^ (-(growth : ℝ) * tauₛ) := by
    unfold K_bar
    rw [mul_div_cancel₀ _ (pow_ne_zero 3 u₀.2.ne')]
  have hmove := harmonic_movement_budget_of_cap m (0 : Fin 3) (site.transition (m + 2))
    cap_max N_cell (max 0 C_prof + C_src) margin sourceRate loss_cnt growth hTmove0 hmargin0
    site.positive site.small (hcapBoth.trans (min_le_left _ _)) hδp htau0 hmargin
    cnt2 u₀ K_bar hcnt2_le hu0_clock hK_bar0 huK_bar
  let E_bar := max 0 (B₁ * site.amplitude ^ γ + B₂ * site.amplitude ^ γ)
  have hE_bar0 : 0 ≤ E_bar := le_max_left _ _
  have hE_bar_le : E_bar ≤ |B₁| * site.amplitude ^ γ + |B₂| * site.amplitude ^ γ := by
    apply max_le (add_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg site.positive.le _))
      (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg site.positive.le _)))
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_abs_self B₁) (Real.rpow_nonneg site.positive.le _))
      (mul_le_mul_of_nonneg_right (le_abs_self B₂) (Real.rpow_nonneg site.positive.le _))
  have hcapErr_abs : (capErr : ℝ) =
      (registeredTerminalEntry m (site.transition m) reader_max N_cell loss_cnt
        |B₁| |B₂| γ γ (9 / 8) : ℝ) := by
    simp only [capErr, registeredTerminalEntry, abs_abs]
  have herr := harmonic_error_budget_of_cap m (0 : Fin 3) (site.transition m) reader_max
    N_cell loss_cnt |B₁| |B₂| γ hTerr0 hreader0 hroom_err site.positive site.small
    ((hcapBoth.trans (min_le_right _ _)).trans_eq hcapErr_abs) cnt2 E_bar hcnt2_le hE_bar0 hE_bar_le
  have hsq : (Real.sqrt site.amplitude) ^ ((0 : Fin 3).succ.val + 1) = site.amplitude := by
    rw [show (0 : Fin 3).succ.val + 1 = 2 by decide, Real.sq_sqrt site.positive.le]
  have hexp1 : ((((0 : Fin 3).succ.val : ℝ) + 1) / 2 - 1 / 40) = (1 : ℝ) - 1 / 40 := by
    rw [show (0 : Fin 3).succ.val = 1 by decide]
    norm_num
  have hexp2 : -3 * ((0 : Fin 3).succ.val : ℝ) / 2 = -(3 : ℝ) / 2 := by
    rw [show (0 : Fin 3).succ.val = 1 by decide]
    norm_num
  rw [hsq, hexp1, hexp2] at hmove
  rw [hsq] at herr
  let V₀ := site.amplitude * (packetTransitionPrice (site.transition (m + 2)) (m + 2) *
    (slowPairNativeFactor m cap_max * K_bar))
  let E₀_val := site.amplitude * (forcingTransitionPrice (site.transition m) m * (reader_max * E_bar))
  refine ⟨cells, V₀, E₀_val, ?_, ?_, hmove.1, herr.1, hmove.2, herr.2⟩
  · intro a ha hnotCell hmemW
    rw [hW a ha] at hmemW
    have hmemDom : pt ∈ (site.chart (inps a ha).owner).symm '' (inps a ha).domain :=
      (Set.image_mono ((inps a ha).hgateSample.trans (inps a ha).hDsub)) hmemW
    exact hnotCell (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonempty a, (hslotData a ha).1 pt hmemDom⟩)
  · intro a ha _
    let inp := inps a ha
    have hdata := hslotData a ha
    have hcap0 : 0 ≤ inp.cap := (norm_nonneg inp.ξ).trans inp.hξ
    have hlift0 : 0 ≤ inp.liftPrice := abs_nonneg _
    have hSprof0 : 0 ≤ ∑ r, inp.E_prof r := Finset.sum_nonneg (fun r _ ↦
      (apply_nonneg _ _).trans ((inp.hprof r).2 0 (Nat.zero_le _)).2.1)
    have hnorm0 : 0 ≤ inp.normPrice := normalRowLiftPrice_nonneg _ _ _ _
    have hM0 : 0 ≤ inp.M_row := inp.hRowJet.1.budget.2.1
    have hcub := harmonic_cubic_velocity_budget site.positive site.small hδp.le htau0
      sourceRate 0 growth inp.cap cap_max inp.liftPrice (∑ r, inp.E_prof r) inp.normPrice inp.M_row
      C_prof C_src hcap0 hdata.2.1 hlift0 hSprof0 hnorm0 hM0 hCsrc0 inp.u inp.hu1
      hdata.2.2.1 hdata.2.2.2.1
    have hu0_le_u : (u₀ : ℝ) ≤ (inp.u : ℝ) := by
      change Real.sqrt (site.δ / 2) ≤ (inp.u : ℝ)
      rw [Real.sqrt_le_iff]
      exact ⟨inp.u.2.le, by linarith only [inp.hclock]⟩
    have hu3_le : (u₀ : ℝ) ^ 3 ≤ (inp.u : ℝ) ^ 3 := pow_le_pow_left₀ u₀.2.le hu0_le_u 3
    have hK_le_bar : (sols a ha).K ≤ K_bar := by
      rw [hK_sol a ha]
      unfold TerminalHarmonicSlotInput.slowConst K_bar
      calc
        (inp.liftPrice * (∑ r, inp.E_prof r) + (inp.u : ℝ) * (inp.normPrice * inp.M_row)) / (inp.u : ℝ) ^ 3
            = ((inp.u : ℝ) ^ 3 * inp.slowConst) / (inp.u : ℝ) ^ 3 := by
              unfold TerminalHarmonicSlotInput.slowConst
              rw [mul_div_cancel₀ _ (pow_ne_zero 3 inp.u.2.ne')]
        _ ≤ ((max 0 C_prof + C_src) * sourceRate.value site.amplitude site.δ tauₛ 0 *
              site.amplitude ^ (-(growth : ℝ) * tauₛ)) / (inp.u : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right hcub.1 (pow_nonneg inp.u.2.le 3)
        _ ≤ ((max 0 C_prof + C_src) * sourceRate.value site.amplitude site.δ tauₛ 0 *
              site.amplitude ^ (-(growth : ℝ) * tauₛ)) / (u₀ : ℝ) ^ 3 := by
          have hnum0 : 0 ≤ (max 0 C_prof + C_src) * sourceRate.value site.amplitude site.δ tauₛ 0 *
              site.amplitude ^ (-(growth : ℝ) * tauₛ) :=
            mul_nonneg (mul_nonneg (add_nonneg (le_max_left 0 C_prof) hCsrc0)
              (sourceRate.value_nonneg site.positive.le hδp.le tauₛ 0))
              (Real.rpow_nonneg site.positive.le _)
          exact div_le_div_of_nonneg_left hnum0 (pow_pos u₀.2 3) hu3_le
    constructor
    · refine mul_le_mul_of_nonneg_left ?_ site.positive.le
      unfold HarmonicSlotSolution.valFee
      rw [hcap_sol a ha]
      refine mul_le_mul_of_nonneg_left ?_ hpt0
      exact mul_le_mul (slowPairNativeFactor_mono m hdata.2.1) hK_le_bar
        (sols a ha).hK (slowPairNativeFactor_nonneg m cap_max)
    · refine mul_le_mul_of_nonneg_left ?_ site.positive.le
      unfold HarmonicSlotSolution.errFee
      rw [htot_sol a ha]
      refine mul_le_mul_of_nonneg_left ?_ hft0
      exact hdata.2.2.2.2.trans (mul_le_mul_of_nonneg_left (le_max_right 0 _) hreader0)

/-- Direct stage-0 delayed-terminal solver specialized to `U = PhysicalBand.total family s`:
eliminates abstract `HarmonicSlotSolution`, manual active-cell counts, and both manual fee
inequalities in favor of concrete `TerminalHarmonicSlotInput`s + ONE pre-chosen amplitude cap! -/
theorem terminal_stage0_physicalBand_harmonic_solver {I : Type*} [Fintype I]
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (par : PhysicalFeedbackParameters n stage)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : (ℕ ⊕ ℕ) → M → ℝ)
    (family : I → PhysicalBand n M) (s : I → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase (historyPad (PhysicalBand.wave family) 1))
      (PhysicalBand.total family s) (PhysicalBand.total family s)
      (PhysicalBand.total family s) 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase (historyPad (PhysicalBand.wave family) 1))
      (PhysicalBand.total family s))
    (named : ∀ l, cover.primary l = Sum.inl l.val)
    (rooms : roomPaletteBound site phase (historyPad (PhysicalBand.wave family) 1) G cover)
    (primaryRate sourceRate : ForcingSeedRate)
    (hcharged : cover.countRate ≤ primaryRate.coefficient)
    (o : «ι» → CriticalEmbedding.E n) (mesh : {s : ℝ // 0 < s}) (index : Cut → Fin n → ℤ)
    (unique : Injective (fun c ↦ (G.origin c, index c)))
    (hbody : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh
      (G.origin c) (index c))
    (hmask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh
      (G.origin c) (index c))
    (cellRoom : Cut → Set (CriticalEmbedding.E n))
    (m : ℕ)
    (cap_max C_prof C_src reader_max B₁ B₂ γ margin : ℝ) (growth : ℝ≥0)
    (hCsrc0 : 0 ≤ C_src) (hreader0 : 0 ≤ reader_max) (hmargin0 : 0 < margin)
    (inps : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      TerminalHarmonicSlotInput j site par rim phase (historyPad (PhysicalBand.wave family) 1)
        G m a (law := law) (body := body)) :
    let tune := historyPad (PhysicalBand.wave family) 1
    let live := site.withMaterialPhases phase tune
    let tauₛ := par.β + par.η
    let N_cell : ℝ := 8 * ((Fintype.card «ι» : ℝ) * (2 * (Real.sqrt (n : ℝ) + 1) + 5) ^ n) *
      (primaryRate.coefficient : ℝ)
    let loss_cnt : ℝ := (primaryRate.loss : ℝ) * tauₛ
    let capMove := harmonicMovementCap m (site.transition (m + 2)) cap_max N_cell
      (max 0 C_prof + C_src) (sourceRate.coefficient : ℝ) margin
    let capErr := registeredTerminalEntry m (site.transition m) reader_max N_cell
      loss_cnt B₁ B₂ γ γ (9 / 8)
    (∀ c, G.palette c = fourierCellPrimaryPalette live (PhysicalBand.total family s) cover
      (G.origin c) (cellRoom c)) →
    (cover.loss : ℝ) ≤ loss_cnt →
    loss_cnt + ((sourceRate.loss : ℝ) + (growth : ℝ)) * tauₛ + margin ≤ 1 / 40 →
    9 / 8 + loss_cnt < γ →
    site.amplitude ≤ min (capMove : ℝ) (capErr : ℝ) →
    (∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
      let inp := inps a ha
      let c := mixedGridCell G.labels a
      let ob := G.origin c
      (∀ y ∈ (site.chart inp.owner).symm '' inp.domain,
        site.chart ob y ∈ closedBall (nativeGridCenter (o ob) mesh (index c))
          (materialGridRadius n mesh)) ∧
      inp.cap ≤ cap_max ∧
      inp.liftPrice * (∑ r, inp.E_prof r) ≤
        C_prof * sourceRate.value site.amplitude site.δ tauₛ 0 *
          site.amplitude ^ (-(growth : ℝ) * tauₛ) ∧
      inp.normPrice * inp.M_row ≤ C_src * sourceRate.value site.amplitude site.δ tauₛ 0 ∧
      inp.readerPrice * inp.E₀ ≤ reader_max * (B₁ * site.amplitude ^ γ + B₂ * site.amplitude ^ γ)) →
    ∃ (sols : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
        HarmonicSlotSolution j site phase tune G m a),
      let harm := assembledHarmonicData j site phase tune G m sols
      let p := assembledHarmonicModes j site phase tune G m sols
      (∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
        let sol := sols a ha
        (∃! j₀ : Fin (PhysicalBand.total family s).weight.count,
          mixedGridLabel G.labels a = Finsupp.single (Sum.inl j₀.val) (2 : ℤ) ∨
          mixedGridLabel G.labels a = -Finsupp.single (Sum.inl j₀.val) (2 : ℤ)) ∧
        (∃ j₀ : Fin (PhysicalBand.total family s).weight.count,
          (mixedGridLabel G.labels a = Finsupp.single (Sum.inl j₀.val) (2 : ℤ) ∨
            mixedGridLabel G.labels a = -Finsupp.single (Sum.inl j₀.val) (2 : ℤ)) ∧
          ∀ u v z,
            foldedIntegerSource
              (live.forcing (PhysicalBand.total family s) (PhysicalBand.total family s)
                (PhysicalBand.total family s) 0 (G.origin (mixedGridCell G.labels a)) u v z)
              (Finsupp.single (Sum.inl j₀.val) (2 : ℤ)) =
              stage0DiagonalFoldedValue live (PhysicalBand.total family s)
                (G.origin (mixedGridCell G.labels a)) u v z j₀) ∧
        G.reads harm a ∧
        harm.ModeReady site.chart site.obs site.reference site.σ site.δ m a (p a) ∧
        (∀ b z, z ∈ site.obs b →
          NativePacketBound (site.chart b) z (m + 2) site.δ (p a).imagField (harm.packetValue b z a)) ∧
        tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ sol.W ∧
        ForcingJet (m + 2) sol.u sol.domain sol.sample
          (fun x ↦ (historyModeVelocity site phase tune sol.owner (mixedGridLabel G.labels a) (p a) x).1)
          (((sol.u : ℝ) + 2 * sol.cap) * sol.K) ∧
        ForcingJet (m + 2) sol.u sol.domain sol.sample
          (fun x ↦ (historyModeVelocity site phase tune sol.owner (mixedGridLabel G.labels a) (p a) x).2)
          (((sol.u : ℝ) + 2 * sol.cap) * sol.K)) ∧
      quarticModeBill live 1 m harm (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) :=
  terminal_stage0_harmonic_solver_of_primary j site par rim phase
    (historyPad (PhysicalBand.wave family) 1) (PhysicalBand.total family s)
    (physicalBand_total_mean_zero family s) (fun _ ↦ rfl) G cover named rooms primaryRate sourceRate
    hcharged o mesh index unique hbody hmask cellRoom m cap_max C_prof C_src reader_max B₁ B₂ γ
    margin growth hCsrc0 hreader0 hmargin0 inps

end Stage0TerminalPhysicalBand

end CriticalEmbedding.Feedback.NeonTerminalHarmonicInstantiation

