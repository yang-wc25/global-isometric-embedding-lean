import CriticalEmbedding.Feedback.NeonHarmonicReceiptsBridge
import CriticalEmbedding.Feedback.SpatialRoomPrincipal
import CriticalEmbedding.Feedback.SpatialProjectedRetune
import CriticalEmbedding.Feedback.ActualTerminalWindowCharge
import CriticalEmbedding.Feedback.ActualTerminalPayment
import CriticalEmbedding.Feedback.SlowPair

/-! # Single-letter harmonic mode solver `(harm, p)` for `history_complete_split_and_propagate`

Closes the remaining single-letter harmonic obligation identified in
`NeonHarmonicReceiptsBridge`: constructs the global harmonic mode data
`(harm : QuarticComponentData, p : Fin G.count → QuarticModeField)` from per-slot
owner-chart `SlowPair` + real strain residual solutions (the exact outputs of
`SpatialProjectedRetune.owner_retuned_strain` / `ActualTerminalError.registered_terminal_real_strain`)
and simultaneously discharges all three obligations required by
`history_complete_split_and_propagate`:

* **Section 1 (Parameter-stripped `SlowPair` demodulation & native bounds)**:
  - `orientMode`: flips `V` to `V.registered_neg_imag` on negative representatives `-row`,
    preserving `realField`, support, `ModeReady`, and `NativePacketBound` while aligning the
    complex carrier conjugation.
  - `slowPair_demodulated_velocity_jet` & `historyModeVelocity_jet_of_slowPair`: proves exact
    cancellation of the fast phase `doubleVisitPhase u c ξ` in `historyModeVelocity` for **both**
    orientations `±row`, yielding `ForcingJet J u domain sample` with bound `((u : ℝ) + 2 * cap) * K`.
  - `slowPair_nativePacketBound`: converts `SlowPair (m + 2) u c ξ Ω` at scale `u ≤ 1` directly
    into `NativePacketBound` at any width `0 ≤ δ ≤ 2 * (u : ℝ)^2` with pure constant
    `slowPairNativeFactor m cap * K`.
* **Section 2 (Single-slot `G.reads`, `ModeReady`, `NativePacketBound`, and `owner_retuned_strain`)**:
  - `harmonic_slot_modeReady_of_owner_strain`: welds `signed_receiver_principal`,
    `nativePacketBound_chart_transition`, `ForcingJet.pullback`, and `modeReady_of_entry` to
    prove `G.reads`, `ModeReady`, `NativePacketBound` on `imagField`, and room support containment
    for any `i : Fin 3` and either orientation `±row`.
  - `harmonic_slot_of_owner_retuned_strain`: directly connects `SpatialProjectedRetune.owner_retuned_strain`
    and `SlowPair` into all three single-letter obligations simultaneously.
* **Section 3 (Global `(harm, p)` assembly, `quarticModeBill`, and stage-0 `PhysicalBand` solver)**:
  - `HarmonicSlotSolution`, `assembledHarmonicData`, `assembledHarmonicModes`,
    `assembled_harmonic_single_and_receipts`, and `assembled_harmonic_mode_bill`.
  - `stage0_physicalBand_harmonic_solver`: specializes stage `i = 0` to `U = PhysicalBand.total family s`
    via `physicalBand_stage0_single_letter_unique_mode` (proving `k = 2`, `u = d`, unique primary
    mode `j₀`, diagonal-only `stage0DiagonalFoldedValue` folded source, and discharging `quarticModeBill`
    via `physicalBand_stage0_harmonic_bill`).
* **Section 4 (End-to-end wiring into `history_complete_split_and_propagate`)**:
  - `harmonic_mode_solver_complete_split_and_propagate`: eliminates all external `(harm, p, single, one)`
    and `HistoryHarmonicReceipts` inputs of `history_complete_split_and_propagate`, directly
    producing both `A : RegisteredSplitStage ... cost` and upgraded book `raised` +
    `B : RegisteredSplitStage ... raised` with full `observedVelocityWindow` for all later stages.
-/

noncomputable section

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory
  GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal TensorProduct

namespace CriticalEmbedding.Feedback.NeonHarmonicModeSolver

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Installation
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.NeonHarmonicReceiptsBridge
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.SignedPencils.P04 GlobalEmbedding.Paper.SymmetricSquareNorms

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

/-- Pure constant relating a `SlowPair (m + 2)` envelope fee `K` to the owner-chart
`NativePacketBound` at any width `0 ≤ δ ≤ 2 * (u : ℝ)^2` (completely independent of `u ≤ 1`). -/
def slowPairNativeFactor (m : ℕ) (cap : ℝ) : ℝ :=
  (2 : ℝ) ^ (m + 2) * (2 * ((2 : ℝ) ^ (m + 3) * ownerPhaseBudget (m + 3) cap))

/-- At stage `i = 0`, every active single-letter harmonic has order `k = 2`, so the harmonic
scale `registeredHarmonicScale (d^2) 2` equals `d` identically. -/
theorem registeredHarmonicScale_two_eq_self (d : {s : ℝ // 0 < s}) :
    registeredHarmonicScale ((d : ℝ) ^ 2) (2 : ℤ) = (d : ℝ) := by
  unfold registeredHarmonicScale
  have h : (2 : ℝ) * (d : ℝ) ^ 2 / ((2 : ℤ) : ℝ) = (d : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq d.2.le]

/-! ## Section 1: Parameter-stripped `SlowPair` demodulation and native packet bounds -/

section SlowPairDemodulation

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]

/-- Orient a mode field constructed for the positive representative `row`:
keep `V` when `letter = row`, and negate its imaginary field (`V.registered_neg_imag`)
when `letter = -row`. The real field, physical support, `ModeReady`, and `NativePacketBound`
are preserved, while the complex carrier conjugates to match `materialIntegerPhase (-row)`. -/
def orientMode {κ : Type*} [DecidableEq κ] (letter row : κ →₀ ℤ)
    (V : QuarticModeField n M) : QuarticModeField n M :=
  if letter = row then V else V.registered_neg_imag

private theorem orientMode_realField {κ : Type*} [DecidableEq κ]
    (letter row : κ →₀ ℤ) (V : QuarticModeField n M) :
    (orientMode letter row V).realField = V.realField := by
  unfold orientMode
  split_ifs <;> rfl

private theorem orientMode_tsupport {κ : Type*} [DecidableEq κ]
    (letter row : κ →₀ ℤ) (V : QuarticModeField n M) :
    tsupport (orientMode letter row V).realField ∪ tsupport (orientMode letter row V).imagField =
      tsupport V.realField ∪ tsupport V.imagField := by
  unfold orientMode
  split_ifs
  · rfl
  · simp [QuarticModeField.registered_neg_imag, tsupport_neg]

private def smulRightCLM (ξ : StrongDual ℝ (CriticalEmbedding.E n)) :
    CriticalEmbedding.E (criticalDim n) →L[ℝ]
      (CriticalEmbedding.E n →L[ℝ] CriticalEmbedding.E (criticalDim n)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ξ.smulRight v
      map_add' := fun v w ↦ by
        apply ContinuousLinearMap.ext
        intro x
        simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_add]
      map_smul' := fun r v ↦ by
        apply ContinuousLinearMap.ext
        intro x
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply, RingHom.id_apply]
        exact smul_comm (ξ x) r v }
    ‖ξ‖
    (fun v ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, mul_comm] using
        (ContinuousLinearMap.norm_smulRight_apply ξ v).le)

private theorem norm_smulRightCLM_le (ξ : StrongDual ℝ (CriticalEmbedding.E n)) :
    ‖smulRightCLM ξ‖ ≤ ‖ξ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg ξ) _

private theorem forcingJet_smulRight {J : ℕ} {u : {s : ℝ // 0 < s}}
    {O Z : Set (CriticalEmbedding.E n)} (op : IsOpen O) (sub : Z ⊆ O)
    (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    {A : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n)} {C : ℝ}
    (hA : ForcingJet J u O Z A C) :
    ForcingJet J u O Z (fun x ↦ ξ.smulRight (A x)) (‖ξ‖ * C) :=
  (ForcingJet.linear op sub (smulRightCLM ξ) hA).increase
    (mul_le_mul_of_nonneg_right (norm_smulRightCLM_le ξ) hA.budget.2.1)

private theorem forcingJet_fderiv_of_succ {J : ℕ} {u : {s : ℝ // 0 < s}}
    {O Z : Set (CriticalEmbedding.E n)} (op : IsOpen O)
    {f : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n)} {C : ℝ}
    (hf : ForcingJet (J + 1) u O Z f ((u : ℝ) * C)) :
    ForcingJet J u O Z (fderiv ℝ f) C := by
  have hC : 0 ≤ C := by
    have hnn : 0 ≤ (u : ℝ) * C := hf.budget.2.1
    exact nonneg_of_mul_nonneg_right hnn u.2
  refine ForcingJet.derivative op hf.smooth hC fun k hk z hz ↦ ?_
  have hstep := hf.budget.2.2 (k + 1) (Nat.succ_le_succ hk) z hz
  have hmul : (u : ℝ) * ((u : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) f z‖) ≤ (u : ℝ) * C := by
    calc
      (u : ℝ) * ((u : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) f z‖)
          = (u : ℝ) ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) f z‖ := by rw [pow_succ']; ring
      _ ≤ (u : ℝ) * C := hstep
  exact le_of_mul_le_mul_left hmul u.2

private theorem norm_reCLM_le_one : ‖Complex.reCLM‖ ≤ 1 :=
  Complex.reCLM.opNorm_le_bound zero_le_one fun z ↦ by
    simpa only [one_mul, Real.norm_eq_abs, Complex.reCLM_apply] using Complex.abs_re_le_norm z

private theorem norm_imCLM_le_one : ‖Complex.imCLM‖ ≤ 1 :=
  Complex.imCLM.opNorm_le_bound zero_le_one fun z ↦ by
    simpa only [one_mul, Real.norm_eq_abs, Complex.imCLM_apply] using Complex.abs_im_le_norm z

private theorem one_le_ownerPhaseBudget (N : ℕ) (cap : ℝ) : 1 ≤ ownerPhaseBudget N cap := by
  unfold ownerPhaseBudget
  have hbase : 1 ≤ (max 1 (2 * cap)) ^ N := one_le_pow₀ (le_max_left 1 (2 * cap))
  have hofReal : (1 : ℝ) ≤ ‖Complex.ofRealCLM‖ := by
    have h := Complex.ofRealCLM.le_opNorm (1 : ℝ)
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, norm_one, mul_one] using h
  have h1 : 1 ≤ ‖Complex.ofRealCLM‖ * (max 1 (2 * cap)) ^ N := by
    calc
      (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ ‖Complex.ofRealCLM‖ * (max 1 (2 * cap)) ^ N :=
        mul_le_mul hofReal hbase zero_le_one (norm_nonneg _)
  have h2 : 0 ≤ (2 : ℝ) ^ N * (max 1 (2 * cap)) ^ N * ‖Complex.I‖ := by
    have hpow : 0 ≤ (max 1 (2 * cap)) ^ N := zero_le_one.trans hbase
    positivity
  linarith only [h1, h2]

private theorem doubleVisitPhase_forcingJet (N : ℕ) (u : {s : ℝ // 0 < s})
    (c : CriticalEmbedding.E n) (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    {cap : ℝ} (hξ : ‖ξ‖ ≤ cap) (O Z : Set (CriticalEmbedding.E n)) :
    ForcingJet N ⟨(u : ℝ) ^ 2, sq_pos_of_pos u.2⟩ O Z
      (doubleVisitPhase u c ξ) (ownerPhaseBudget N cap) := by
  let η : {s : ℝ // 0 < s} := ⟨(u : ℝ) ^ 2, sq_pos_of_pos u.2⟩
  have hclock : ((2 : ℤ) : ℝ) * (η : ℝ) = 2 * (u : ℝ) ^ 2 := by
    change ((2 : ℤ) : ℝ) * (u : ℝ) ^ 2 = 2 * (u : ℝ) ^ 2
    norm_num
  have hraw := ForcingJet.harmonic_affine_carrier () 2 (by norm_num)
    (fun _ : Unit ↦ fun y ↦ ξ (y - c)) (fun _ : Unit ↦ (u : ℝ) ^ 2) N η hclock ξ c
    (Ω := O) (Z := Z)
    (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
    (fun _ _ ↦ Filter.EventuallyEq.rfl)
  have hprice : (max 1 ‖(2 : ℝ) • ξ‖) ^ N ≤ (max 1 (2 * cap)) ^ N := by
    apply pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
    apply max_le_max le_rfl
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hξ (by norm_num)
  have hhigh :
      ‖Complex.ofRealCLM‖ * (max 1 ‖(2 : ℝ) • ξ‖) ^ N +
        (2 : ℝ) ^ N * (max 1 ‖(2 : ℝ) • ξ‖) ^ N * ‖Complex.I‖ ≤ ownerPhaseBudget N cap := by
    unfold ownerPhaseBudget
    exact add_le_add
      (mul_le_mul_of_nonneg_left hprice (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprice (by positivity)) (norm_nonneg _))
  exact hraw.increase hhigh

private theorem unit_complex_inv_parts (z : ℂ) (hz : ‖z‖ = 1) :
    z⁻¹.re = z.re ∧ z⁻¹.im = -z.im ∧ z.re * z.re + z.im * z.im = 1 := by
  have hnsq : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have hinv : z⁻¹ = starRingEnd ℂ z := by
    rw [Complex.inv_def, hnsq, inv_one, Complex.ofReal_one, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv, Complex.conj_re]
  · rw [hinv, Complex.conj_im]
  · simpa only [Complex.normSq_apply] using hnsq

omit [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] in
/-- Exact cancellation of `doubleVisitPhase u c ξ` in the demodulated derivatives of a
`SlowPair J u c ξ O F H K`: both demodulated velocity components have `ForcingJet J u O Z`
with fee `((u : ℝ) + 2 * cap) * K`. -/
theorem slowPair_demodulated_velocity_jet
    {J : ℕ} {u : {s : ℝ // 0 < s}} {c : CriticalEmbedding.E n}
    {ξ : StrongDual ℝ (CriticalEmbedding.E n)} {cap : ℝ} (hξ : ‖ξ‖ ≤ cap)
    {O Z : Set (CriticalEmbedding.E n)} (op : IsOpen O) (sub : Z ⊆ O)
    {F H : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n)}
    {K : ℝ} (hK : 0 ≤ K) (hpair : SlowPair J u c ξ O F H K) :
    let demod := fun x : CriticalEmbedding.E n ↦
      let a := (doubleVisitPhase u c ξ x)⁻¹
      let dF := fderiv ℝ F x
      let dH := fderiv ℝ H x
      (a.re • dF - a.im • dH, (-a.im) • dF - a.re • dH)
    ForcingJet J u O Z (fun x ↦ (demod x).1) (((u : ℝ) + 2 * cap) * K) ∧
    ForcingJet J u O Z (fun x ↦ (demod x).2) (((u : ℝ) + 2 * cap) * K) := by
  intro demod
  obtain ⟨A, B, hA, hB, heq⟩ := hpair
  let α : StrongDual ℝ (CriticalEmbedding.E n) := (2 / (u : ℝ) ^ 2) • ξ
  let φ := doubleVisitPhase u c ξ
  let r : CriticalEmbedding.E n → ℝ := fun x ↦ (φ x).re
  let s : CriticalEmbedding.E n → ℝ := fun x ↦ (φ x).im
  have hderivs (x : CriticalEmbedding.E n) (hx : x ∈ O) :
      fderiv ℝ F x =
        r x • fderiv ℝ A x + (-s x) • fderiv ℝ B x -
          s x • α.smulRight (A x) - r x • α.smulRight (B x) ∧
      fderiv ℝ H x =
        s x • fderiv ℝ A x + r x • fderiv ℝ B x +
          r x • α.smulRight (A x) - s x • α.smulRight (B x) := by
    have hclock := registered_fine_slow_clock c u ξ x
    have hdr : HasFDerivAt r ((-s x) • α) x := hclock.1
    have hds : HasFDerivAt s ((r x) • α) x := hclock.2
    have hda : DifferentiableAt ℝ A x :=
      (hA.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
    have hdb : DifferentiableAt ℝ B x :=
      (hB.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
    have hFeq : F =ᶠ[𝓝 x] (r • A + (-s) • B) :=
      Filter.eventuallyEq_of_mem (op.mem_nhds hx) fun z hz ↦ (heq z hz).1
    have hHeq : H =ᶠ[𝓝 x] (s • A + r • B) :=
      Filter.eventuallyEq_of_mem (op.mem_nhds hx) fun z hz ↦ (heq z hz).2
    constructor
    · rw [hFeq.fderiv_eq, ((hdr.smul hda.hasFDerivAt).add (hds.neg.smul hdb.hasFDerivAt)).fderiv]
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.smulRight_apply, add_apply, sub_apply, smul_apply,
        neg_apply, Pi.neg_apply, smul_eq_mul]
      module
    · rw [hHeq.fderiv_eq, ((hds.smul hda.hasFDerivAt).add (hdr.smul hdb.hasFDerivAt)).fderiv]
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.smulRight_apply, add_apply, sub_apply, smul_apply,
        smul_eq_mul]
      module
  have hP1_eq : EqOn (fun x ↦ (demod x).1) (fun x ↦ fderiv ℝ A x - α.smulRight (B x)) O := by
    intro x hx
    obtain ⟨hdF_clean, hdH_clean⟩ := hderivs x hx
    have hunit := unit_complex_inv_parts (φ x) (materialIntegerPhase_unit _ _ _ x)
    dsimp only [demod]
    rw [hunit.1, hunit.2.1, hdF_clean, hdH_clean]
    apply ContinuousLinearMap.ext
    intro v
    dsimp only [r, s]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      neg_smul, sub_neg_eq_add]
    have hsq : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := hunit.2.2
    have hkey : ((φ x).re * (φ x).re + (φ x).im * (φ x).im) • (fderiv ℝ A x v - α v • B x) =
        fderiv ℝ A x v - α v • B x := by rw [hsq, one_smul]
    rw [← hkey]
    module
  have hP2_eq : EqOn (fun x ↦ (demod x).2) (fun x ↦ -(fderiv ℝ B x) - α.smulRight (A x)) O := by
    intro x hx
    obtain ⟨hdF_clean, hdH_clean⟩ := hderivs x hx
    have hunit := unit_complex_inv_parts (φ x) (materialIntegerPhase_unit _ _ _ x)
    dsimp only [demod]
    rw [hunit.1, hunit.2.1, hdF_clean, hdH_clean]
    apply ContinuousLinearMap.ext
    intro v
    dsimp only [r, s]
    simp only [sub_apply, add_apply, smul_apply, neg_apply,
      ContinuousLinearMap.smulRight_apply, neg_neg]
    have hsq : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := hunit.2.2
    have hkey : ((φ x).re * (φ x).re + (φ x).im * (φ x).im) • (-(fderiv ℝ B x v) - α v • A x) =
        -(fderiv ℝ B x v) - α v • A x := by rw [hsq, one_smul]
    rw [← hkey]
    module
  have hA' : ForcingJet (J + 1) u O O A ((u : ℝ) * ((u : ℝ) * K)) := by
    have hsq : (u : ℝ) ^ 2 * K = (u : ℝ) * ((u : ℝ) * K) := by ring
    rwa [hsq] at hA
  have hB' : ForcingJet (J + 1) u O O B ((u : ℝ) * ((u : ℝ) * K)) := by
    have hsq : (u : ℝ) ^ 2 * K = (u : ℝ) * ((u : ℝ) * K) := by ring
    rwa [hsq] at hB
  have hdA : ForcingJet J u O O (fderiv ℝ A) ((u : ℝ) * K) :=
    forcingJet_fderiv_of_succ op hA'
  have hdB : ForcingJet J u O O (fderiv ℝ B) ((u : ℝ) * K) :=
    forcingJet_fderiv_of_succ op hB'
  have hα_norm : ‖α‖ * ((u : ℝ) ^ 2 * K) ≤ 2 * cap * K := by
    have hpos : (0 : ℝ) < (u : ℝ) ^ 2 := sq_pos_of_pos u.2
    have hna : ‖α‖ = 2 / (u : ℝ) ^ 2 * ‖ξ‖ := by
      dsimp only [α]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hpos)]
    rw [hna]
    have heq_mul : 2 / (u : ℝ) ^ 2 * ‖ξ‖ * ((u : ℝ) ^ 2 * K) = 2 * ‖ξ‖ * K := by
      field_simp [u.2.ne']
    rw [heq_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ (by norm_num)) hK
  have hA_low : ForcingJet J u O O A ((u : ℝ) ^ 2 * K) := by
    simpa only [div_self u.2.ne', max_self, one_pow, one_mul] using
      hA.change_width (v := u) (Nat.le_succ J) Subset.rfl Subset.rfl
  have hB_low : ForcingJet J u O O B ((u : ℝ) ^ 2 * K) := by
    simpa only [div_self u.2.ne', max_self, one_pow, one_mul] using
      hB.change_width (v := u) (Nat.le_succ J) Subset.rfl Subset.rfl
  have hαB : ForcingJet J u O O (fun x ↦ α.smulRight (B x)) (2 * cap * K) :=
    (forcingJet_smulRight op Subset.rfl α hB_low).increase hα_norm
  have hαA : ForcingJet J u O O (fun x ↦ α.smulRight (A x)) (2 * cap * K) :=
    (forcingJet_smulRight op Subset.rfl α hA_low).increase hα_norm
  have hsum_eq : (u : ℝ) * K + 2 * cap * K = ((u : ℝ) + 2 * cap) * K := by ring
  have hjet1 : ForcingJet J u O O (fun x ↦ (demod x).1) (((u : ℝ) + 2 * cap) * K) := by
    have hsub := ForcingJet.sub op Subset.rfl hdA hαB
    rw [hsum_eq] at hsub
    exact ForcingJet.congr op Subset.rfl hsub hP1_eq
  have hjet2 : ForcingJet J u O O (fun x ↦ (demod x).2) (((u : ℝ) + 2 * cap) * K) := by
    have hsub := ForcingJet.sub op Subset.rfl (ForcingJet.neg op Subset.rfl hdB) hαA
    rw [hsum_eq] at hsub
    exact ForcingJet.congr op Subset.rfl hsub hP2_eq
  refine ⟨?_, ?_⟩
  · simpa only [div_self u.2.ne', max_self, one_pow, one_mul] using
      hjet1.change_width (v := u) le_rfl Subset.rfl sub
  · simpa only [div_self u.2.ne', max_self, one_pow, one_mul] using
      hjet2.change_width (v := u) le_rfl Subset.rfl sub

omit [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] in
private theorem actualVelocity_comp_inverseChartTangent_eq_fderiv
    (e : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CriticalEmbedding.E n) ∞ M)
    (F : M → CriticalEmbedding.E (criticalDim n))
    (hF : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ F)
    {x : CriticalEmbedding.E n} (hx : x ∈ e.target) :
    (actualVelocity (I := 𝓘(ℝ, CriticalEmbedding.E n)) F (e.symm x)).comp
        (inverseChartTangent e x) =
      fderiv ℝ (F ∘ (e.symm : CriticalEmbedding.E n → M)) x := by
  apply ContinuousLinearMap.ext
  intro v
  exact (fderiv_chart_repr_apply F e he hx (hF.mdifferentiable (by simp) (e.symm x)) v).symm

/-- Demodulated velocity `ForcingJet` for `historyModeVelocity` on **both** orientations
`letter = row` and `letter = -row`, using `orientMode letter row V` and `SlowPair`. -/
theorem historyModeVelocity_jet_of_slowPair
    {«ι» : Type*} [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (owner : «ι») (letter row : (ℕ ⊕ ℕ) →₀ ℤ)
    (horient : letter = row ∨ letter = -row)
    (domain sample : Set (CriticalEmbedding.E n))
    (hopen : IsOpen domain) (hsub : sample ⊆ domain)
    (htarget : domain ⊆ (site.chart owner).target)
    (u : {s : ℝ // 0 < s}) (c : CriticalEmbedding.E n)
    (ξ : StrongDual ℝ (CriticalEmbedding.E n)) {cap : ℝ} (hξ : ‖ξ‖ ≤ cap)
    (hphase : EqOn (materialIntegerPhase row ((site.withMaterialPhases phase wave).phase owner)
      ((site.withMaterialPhases phase wave).wavelength owner)) (doubleVisitPhase u c ξ) domain)
    (V : QuarticModeField n M)
    (hVim : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ V.imagField)
    {J : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hpair : SlowPair J u c ξ domain (V.realField ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M))
      (V.imagField ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M)) K) :
    let mode := orientMode letter row V
    ForcingJet J u domain sample
      (fun x ↦ (historyModeVelocity site phase wave owner letter mode x).1)
      (((u : ℝ) + 2 * cap) * K) ∧
    ForcingJet J u domain sample
      (fun x ↦ (historyModeVelocity site phase wave owner letter mode x).2)
      (((u : ℝ) + 2 * cap) * K) := by
  intro mode
  let e := site.chart owner
  let live := site.withMaterialPhases phase wave
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CriticalEmbedding.E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart owner) (site.center owner) site.scale
  obtain ⟨hd1, hd2⟩ := slowPair_demodulated_velocity_jet hξ hopen hsub hK hpair
  by_cases hEq : letter = row
  · have hmode : mode = V := by simp [mode, orientMode, hEq]
    have heq1 : EqOn (fun x ↦ (historyModeVelocity site phase wave owner letter mode x).1)
        (fun x ↦ let a := (doubleVisitPhase u c ξ x)⁻¹
          a.re • fderiv ℝ (V.realField ∘ (e.symm : CriticalEmbedding.E n → M)) x -
          a.im • fderiv ℝ (V.imagField ∘ (e.symm : CriticalEmbedding.E n → M)) x) domain := by
      intro x hx
      dsimp only [historyModeVelocity]
      rw [hmode, hEq, hphase hx,
        actualVelocity_comp_inverseChartTangent_eq_fderiv e he V.realField V.realSmooth (htarget hx),
        actualVelocity_comp_inverseChartTangent_eq_fderiv e he V.imagField hVim (htarget hx)]
    have heq2 : EqOn (fun x ↦ (historyModeVelocity site phase wave owner letter mode x).2)
        (fun x ↦ let a := (doubleVisitPhase u c ξ x)⁻¹
          (-a.im) • fderiv ℝ (V.realField ∘ (e.symm : CriticalEmbedding.E n → M)) x -
          a.re • fderiv ℝ (V.imagField ∘ (e.symm : CriticalEmbedding.E n → M)) x) domain := by
      intro x hx
      dsimp only [historyModeVelocity]
      rw [hmode, hEq, hphase hx,
        actualVelocity_comp_inverseChartTangent_eq_fderiv e he V.realField V.realSmooth (htarget hx),
        actualVelocity_comp_inverseChartTangent_eq_fderiv e he V.imagField hVim (htarget hx)]
    exact ⟨ForcingJet.congr hopen hsub hd1 heq1, ForcingJet.congr hopen hsub hd2 heq2⟩
  · have hneg : letter = -row := horient.resolve_left hEq
    have hmode : mode = V.registered_neg_imag := by simp [mode, orientMode, hEq]
    have hVneg_im : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n)
        𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ (-V.imagField) := by
      simpa only [neg_one_smul] using contMDiff_const_rescale V.imagField hVim (-1 : ℝ)
    have hinv_neg (x : CriticalEmbedding.E n) (hx : x ∈ domain) :
        (materialIntegerPhase (-row) (live.phase owner) (live.wavelength owner) x)⁻¹ =
          doubleVisitPhase u c ξ x := by
      have hconj : materialIntegerPhase (-row) (live.phase owner) (live.wavelength owner) x =
          (materialIntegerPhase row (live.phase owner) (live.wavelength owner) x)⁻¹ := by
        have hsub0 := materialIntegerPhase_sub row 0 (live.phase owner) (live.wavelength owner) x
        rw [zero_sub, materialIntegerPhase_zero, mul_one] at hsub0
        have hunit := materialIntegerPhase_unit row (live.phase owner) (live.wavelength owner) x
        have hnsq : Complex.normSq (materialIntegerPhase row (live.phase owner) (live.wavelength owner) x) = 1 := by
          rw [Complex.normSq_eq_norm_sq, hunit, one_pow]
        rw [hsub0, Complex.inv_def, hnsq, inv_one, Complex.ofReal_one, mul_one]
      rw [hconj, inv_inv, hphase hx]
    have hfderiv_neg (x : CriticalEmbedding.E n) :
        fderiv ℝ ((-V.imagField) ∘ (e.symm : CriticalEmbedding.E n → M)) x =
          -fderiv ℝ (V.imagField ∘ (e.symm : CriticalEmbedding.E n → M)) x := by
      change fderiv ℝ (-(V.imagField ∘ (e.symm : CriticalEmbedding.E n → M))) x = _
      exact fderiv_neg
    have heq1 : EqOn (fun x ↦ (historyModeVelocity site phase wave owner letter mode x).1)
        (fun x ↦ let a := (doubleVisitPhase u c ξ x)⁻¹
          a.re • fderiv ℝ (V.realField ∘ (e.symm : CriticalEmbedding.E n → M)) x -
          a.im • fderiv ℝ (V.imagField ∘ (e.symm : CriticalEmbedding.E n → M)) x) domain := by
      intro x hx
      dsimp only [historyModeVelocity]
      rw [hmode, hneg]
      change ((materialIntegerPhase (-row) (live.phase owner) (live.wavelength owner) x)⁻¹).re •
          ((actualVelocity (I := 𝓘(ℝ, CriticalEmbedding.E n)) V.realField (e.symm x)).comp
            (inverseChartTangent e x)) -
        ((materialIntegerPhase (-row) (live.phase owner) (live.wavelength owner) x)⁻¹).im •
          ((actualVelocity (I := 𝓘(ℝ, CriticalEmbedding.E n)) (-V.imagField) (e.symm x)).comp
            (inverseChartTangent e x)) = _
      rw [hinv_neg x hx,
        actualVelocity_comp_inverseChartTangent_eq_fderiv e he V.realField V.realSmooth (htarget hx),
        actualVelocity_comp_inverseChartTangent_eq_fderiv e he (-V.imagField) hVneg_im (htarget hx),
        hfderiv_neg x]
      have hunit := unit_complex_inv_parts (doubleVisitPhase u c ξ x) (materialIntegerPhase_unit _ _ _ x)
      rw [hunit.1, hunit.2.1]
      apply ContinuousLinearMap.ext
      intro v
      simp only [sub_apply, smul_apply, neg_apply]
      module
    have heq2 : EqOn (fun x ↦ (historyModeVelocity site phase wave owner letter mode x).2)
        (fun x ↦ -(let a := (doubleVisitPhase u c ξ x)⁻¹
          (-a.im) • fderiv ℝ (V.realField ∘ (e.symm : CriticalEmbedding.E n → M)) x -
          a.re • fderiv ℝ (V.imagField ∘ (e.symm : CriticalEmbedding.E n → M)) x)) domain := by
      intro x hx
      dsimp only [historyModeVelocity]
      rw [hmode, hneg]
      change (-((materialIntegerPhase (-row) (live.phase owner) (live.wavelength owner) x)⁻¹).im) •
          ((actualVelocity (I := 𝓘(ℝ, CriticalEmbedding.E n)) V.realField (e.symm x)).comp
            (inverseChartTangent e x)) -
        ((materialIntegerPhase (-row) (live.phase owner) (live.wavelength owner) x)⁻¹).re •
          ((actualVelocity (I := 𝓘(ℝ, CriticalEmbedding.E n)) (-V.imagField) (e.symm x)).comp
            (inverseChartTangent e x)) = _
      rw [hinv_neg x hx,
        actualVelocity_comp_inverseChartTangent_eq_fderiv e he V.realField V.realSmooth (htarget hx),
        actualVelocity_comp_inverseChartTangent_eq_fderiv e he (-V.imagField) hVneg_im (htarget hx),
        hfderiv_neg x]
      have hunit := unit_complex_inv_parts (doubleVisitPhase u c ξ x) (materialIntegerPhase_unit _ _ _ x)
      rw [hunit.1, hunit.2.1]
      apply ContinuousLinearMap.ext
      intro v
      simp only [sub_apply, neg_apply, smul_apply, neg_neg]
      module
    exact ⟨ForcingJet.congr hopen hsub hd1 heq1,
      ForcingJet.congr hopen hsub (ForcingJet.neg hopen hsub hd2) heq2⟩

/-- Convert a `SlowPair (m + 2)` envelope at scale `u ≤ 1` directly into `NativePacketBound`
for **both** `V.realField` and `V.imagField` at any width `0 ≤ δ ≤ 2 * (u : ℝ)^2`, with
pure constant factor `slowPairNativeFactor m cap` (independent of `u` and `δ`). -/
theorem slowPair_nativePacketBound
    (e : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (Ω : Set (CriticalEmbedding.E n)) (hopen : IsOpen Ω) (htarget : Ω ⊆ e.target)
    (u : {s : ℝ // 0 < s}) (hu1 : (u : ℝ) ≤ 1)
    (c : CriticalEmbedding.E n) (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    {cap : ℝ} (hξ : ‖ξ‖ ≤ cap)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hclock : δ ≤ 2 * (u : ℝ) ^ 2)
    (m : ℕ) (V : QuarticModeField n M) {K : ℝ} (hK : 0 ≤ K)
    (hpair : SlowPair (m + 2) u c ξ Ω
      (V.realField ∘ (e.symm : CriticalEmbedding.E n → M))
      (V.imagField ∘ (e.symm : CriticalEmbedding.E n → M)) K) :
    ∀ y ∈ Ω,
      NativePacketBound e y (m + 2) δ V.realField (slowPairNativeFactor m cap * K) ∧
      NativePacketBound e y (m + 2) δ V.imagField (slowPairNativeFactor m cap * K) := by
  let η : {s : ℝ // 0 < s} := ⟨(u : ℝ) ^ 2, sq_pos_of_pos u.2⟩
  have hη_le : (η : ℝ) ≤ (u : ℝ) := by
    change (u : ℝ) ^ 2 ≤ (u : ℝ)
    nlinarith only [u.2, hu1]
  have hratio : max 1 ((η : ℝ) / (u : ℝ)) = 1 :=
    max_eq_left ((div_le_one u.2).mpr hη_le)
  have hφ := doubleVisitPhase_forcingJet (m + 3) u c ξ hξ Ω Ω
  have hr : ForcingJet (m + 3) η Ω Ω (fun x ↦ (doubleVisitPhase u c ξ x).re)
      (ownerPhaseBudget (m + 3) cap) :=
    (ForcingJet.linear hopen Subset.rfl Complex.reCLM hφ).increase
      (mul_le_of_le_one_left hφ.budget.2.1 norm_reCLM_le_one)
  have hs : ForcingJet (m + 3) η Ω Ω (fun x ↦ (doubleVisitPhase u c ξ x).im)
      (ownerPhaseBudget (m + 3) cap) :=
    (ForcingJet.linear hopen Subset.rfl Complex.imCLM hφ).increase
      (mul_le_of_le_one_left hφ.budget.2.1 norm_imCLM_le_one)
  obtain ⟨A, B, hA, hB, heq⟩ := hpair
  have hAη : ForcingJet (m + 3) η Ω Ω A ((u : ℝ) ^ 2 * K) := by
    simpa only [hratio, one_pow, one_mul] using hA.change_width (v := η) le_rfl Subset.rfl Subset.rfl
  have hBη : ForcingJet (m + 3) η Ω Ω B ((u : ℝ) ^ 2 * K) := by
    simpa only [hratio, one_pow, one_mul] using hB.change_width (v := η) le_rfl Subset.rfl Subset.rfl
  let C₀ := (2 : ℝ) ^ (m + 3) * ownerPhaseBudget (m + 3) cap
  have hF_jet : ForcingJet (m + 3) η Ω Ω
      (V.realField ∘ (e.symm : CriticalEmbedding.E n → M)) (2 * C₀ * ((u : ℝ) ^ 2 * K)) := by
    have h1 := ForcingJet.product hopen Subset.rfl hr hAη
    have h2 := ForcingJet.product hopen Subset.rfl (ForcingJet.neg hopen Subset.rfl hs) hBη
    have hadd := ForcingJet.add hopen Subset.rfl h1 h2
    have hconst : C₀ * ((u : ℝ) ^ 2 * K) + C₀ * ((u : ℝ) ^ 2 * K) = 2 * C₀ * ((u : ℝ) ^ 2 * K) := by ring
    rw [hconst] at hadd
    exact ForcingJet.congr hopen Subset.rfl hadd (fun x hx ↦ (heq x hx).1)
  have hH_jet : ForcingJet (m + 3) η Ω Ω
      (V.imagField ∘ (e.symm : CriticalEmbedding.E n → M)) (2 * C₀ * ((u : ℝ) ^ 2 * K)) := by
    have h1 := ForcingJet.product hopen Subset.rfl hs hAη
    have h2 := ForcingJet.product hopen Subset.rfl hr hBη
    have hadd := ForcingJet.add hopen Subset.rfl h1 h2
    have hconst : C₀ * ((u : ℝ) ^ 2 * K) + C₀ * ((u : ℝ) ^ 2 * K) = 2 * C₀ * ((u : ℝ) ^ 2 * K) := by ring
    rw [hconst] at hadd
    exact ForcingJet.congr hopen Subset.rfl hadd (fun x hx ↦ (heq x hx).2)
  have makeBound (f : M → CriticalEmbedding.E (criticalDim n))
      (hjet : ForcingJet (m + 3) η Ω Ω (f ∘ (e.symm : CriticalEmbedding.E n → M))
        (2 * C₀ * ((u : ℝ) ^ 2 * K)))
      (y : CriticalEmbedding.E n) (hy : y ∈ Ω) :
      NativePacketBound e y (m + 2) δ f (slowPairNativeFactor m cap * K) := by
    have hpos_raw := hjet.budget.2.2 0 (Nat.zero_le _) y hy
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hpos_raw
    have hu2_le_one : (u : ℝ) ^ 2 ≤ 1 := by nlinarith only [u.2, hu1]
    have hC0_nn : 0 ≤ 2 * C₀ := by
      have := one_le_ownerPhaseBudget (m + 3) cap
      dsimp only [C₀]
      positivity
    have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := one_le_pow₀ (by norm_num)
    have hval : ‖f (e.symm y)‖ ≤ slowPairNativeFactor m cap * K := by
      calc
        ‖f (e.symm y)‖ ≤ 2 * C₀ * ((u : ℝ) ^ 2 * K) := hpos_raw
        _ ≤ 2 * C₀ * (1 * K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu2_le_one hK) hC0_nn
        _ = 1 * (2 * C₀ * K) := by ring
        _ ≤ (2 : ℝ) ^ (m + 2) * (2 * C₀ * K) :=
          mul_le_mul_of_nonneg_right hpow_ge_one (mul_nonneg hC0_nn hK)
        _ = slowPairNativeFactor m cap * K := by unfold slowPairNativeFactor C₀; ring
    refine ⟨hval, ?_⟩
    intro j hj
    rw [iteratedFDerivWithin_of_isOpen (j + 1) e.open_target (htarget hy)]
    have hderiv := hjet.budget.2.2 (j + 1) (Nat.succ_le_succ hj) y hy
    have hcancel : (u : ℝ) ^ 2 * (((u : ℝ) ^ 2) ^ j *
        ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : CriticalEmbedding.E n → M)) y‖) ≤
        (u : ℝ) ^ 2 * (2 * C₀ * K) := by
      calc
        (u : ℝ) ^ 2 * (((u : ℝ) ^ 2) ^ j *
            ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : CriticalEmbedding.E n → M)) y‖)
            = ((u : ℝ) ^ 2) ^ (j + 1) *
              ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : CriticalEmbedding.E n → M)) y‖ := by
                rw [pow_succ']; ring
        _ ≤ 2 * C₀ * ((u : ℝ) ^ 2 * K) := hderiv
        _ = (u : ℝ) ^ 2 * (2 * C₀ * K) := by ring
    have hstep : ((u : ℝ) ^ 2) ^ j *
        ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : CriticalEmbedding.E n → M)) y‖ ≤ 2 * C₀ * K :=
      le_of_mul_le_mul_left hcancel (sq_pos_of_pos u.2)
    have hδ_pow : δ ^ j ≤ (2 : ℝ) ^ (m + 2) * ((u : ℝ) ^ 2) ^ j := by
      calc
        δ ^ j ≤ (2 * (u : ℝ) ^ 2) ^ j := pow_le_pow_left₀ hδ0 hclock j
        _ = (2 : ℝ) ^ j * ((u : ℝ) ^ 2) ^ j := mul_pow 2 ((u : ℝ) ^ 2) j
        _ ≤ (2 : ℝ) ^ (m + 2) * ((u : ℝ) ^ 2) ^ j :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    calc
      δ ^ j * ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : CriticalEmbedding.E n → M)) y‖
          ≤ (2 : ℝ) ^ (m + 2) * (((u : ℝ) ^ 2) ^ j *
            ‖iteratedFDeriv ℝ (j + 1) (f ∘ (e.symm : CriticalEmbedding.E n → M)) y‖) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hδ_pow (norm_nonneg _)
      _ ≤ (2 : ℝ) ^ (m + 2) * (2 * C₀ * K) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = slowPairNativeFactor m cap * K := by unfold slowPairNativeFactor C₀; ring
  exact fun y hy ↦ ⟨makeBound V.realField hF_jet y hy, makeBound V.imagField hH_jet y hy⟩

end SlowPairDemodulation

/-! ## Section 2: Single-slot `G.reads`, `ModeReady`, `NativePacketBound`, and `owner_retuned_strain` -/

section SingleSlotSolver

set_option backward.isDefEq.respectTransparency false

private theorem observedIntegerCarrier_ne_zero {n : ℕ} {M : Type*} [TopologicalSpace M]
    (e d : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (Ω : Set (CriticalEmbedding.E n)) (carrier : CriticalEmbedding.E n → ℂ)
    (hc : ∀ y ∈ Ω, carrier y ≠ 0) (y : CriticalEmbedding.E n) :
    observedIntegerCarrier e d Ω carrier y ≠ 0 := by
  classical
  unfold observedIntegerCarrier
  split_ifs with h
  · exact hc _ h.2
  · exact one_ne_zero

private theorem linearStrain_eq_metricPath_div {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    (F f : M → CriticalEmbedding.E (criticalDim n))
    (hF : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ F)
    (hf : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ f)
    (e : OpenPartialHomeomorph M (CriticalEmbedding.E n)) (σ : ℝ) (v₁ v₂ y : CriticalEmbedding.E n) :
    deriv (fun t : ℝ ↦ quarticPacketComponent e v₁ v₂
        (inducedMetric (I := 𝓘(ℝ, CriticalEmbedding.E n)) (fun x ↦ F x + t • f x)) y) 0 / σ =
      quarticPacketComponent e v₁ v₂
        (linearStrain (I := 𝓘(ℝ, CriticalEmbedding.E n)) σ F f) y := by
  change deriv (fun t : ℝ ↦ inducedMetric (I := 𝓘(ℝ, CriticalEmbedding.E n))
      (fun x ↦ F x + t • f x) (e.symm y) (inverseChartTangent e y v₁) (inverseChartTangent e y v₂)) 0 / σ = _
  rw [deriv_actual_metric_path F f hF hf (e.symm y)
    (inverseChartTangent e y v₁) (inverseChartTangent e y v₂)]
  change metricCrossTerm (I := 𝓘(ℝ, CriticalEmbedding.E n)) F f (e.symm y)
      (inverseChartTangent e y v₁) (inverseChartTangent e y v₂) / σ =
    σ⁻¹ * metricCrossTerm (I := 𝓘(ℝ, CriticalEmbedding.E n)) F f (e.symm y)
      (inverseChartTangent e y v₁) (inverseChartTangent e y v₂)
  ring

variable {«ι» Cut M : Type*} {S : Type} {n : ℕ} [Fintype Cut] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

omit [DecidableEq Cut] in
/-- Single-slot solver bridge: given an owner-chart real strain error jet `err` (e.g., from
`owner_retuned_strain` or `registered_terminal_real_strain`) and owner-chart `NativePacketBound`
for a mode `V` on a closed room `W ⊆ site.window owner`, constructs the window-clipped component
fields and oriented mode `p := orientMode (mixedGridLabel G.labels a) row V`, discharging:
1. `G.reads data a` (via `signed_receiver_principal`),
2. `data.ModeReady site.chart site.obs site.reference site.σ site.δ m a p` (via `modeReady_of_entry`
   + `ForcingJet.pullback`),
3. `∀ b z ∈ site.obs b, NativePacketBound (site.chart b) z (m + 2) site.δ p.imagField (data.packetValue b z a)`,
4. `tsupport p.realField ∪ tsupport p.imagField ⊆ W`. -/
theorem harmonic_slot_modeReady_of_owner_strain
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    {U V₀ Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V₀ Z i Cut)
    (a : Fin G.count) (owner : «ι») (row : (ℕ ⊕ ℕ) →₀ ℤ)
    (horient : mixedGridLabel G.labels a = row ∨ mixedGridLabel G.labels a = -row)
    (m : ℕ) (d : {s : ℝ // 0 < s})
    (hdelta : site.δ ≤ (d : ℝ) ^ 2) (hd1 : (d : ℝ) ^ 2 ≤ 1)
    (W : Set M) (hWclosed : IsClosed W) (hWwin : W ⊆ site.window owner)
    (hWmask : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ W)
    (O : Set (CriticalEmbedding.E n)) (hOopen : IsOpen O)
    (hOW : (site.chart owner) '' W ⊆ O)
    (mode : QuarticModeField n M)
    (hmodeIm : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ mode.imagField)
    (hmodeSupp : tsupport mode.realField ∪ tsupport mode.imagField ⊆ W)
    {P_own total : ℝ}
    (hnative : ∀ x ∈ W,
      NativePacketBound (site.chart owner) (site.chart owner x) (m + 2) site.δ mode.realField P_own ∧
      NativePacketBound (site.chart owner) (site.chart owner x) (m + 2) site.δ mode.imagField P_own)
    (err : CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n))
    (herrEq :
      let live := site.withMaterialPhases phase wave
      let e := site.chart owner
      let k := fun w : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦ w.carriers (live.phase owner) (live.wavelength owner)
      let rows := quarticFoldedSourceRows j (k U) (k V₀) (k Z) e e row i
        (fun y ↦ G.partition (mixedGridCell G.labels a) (e.symm y))
      let carrier := materialIntegerPhase row (live.phase owner) (live.wavelength owner)
      ∀ y ∈ O, ∀ v₁ v₂ : CriticalEmbedding.E n,
        quarticPacketComponent e v₁ v₂
            (linearStrain (I := 𝓘(ℝ, CriticalEmbedding.E n)) site.σ site.reference mode.realField) y -
          (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = err y v₁ v₂)
    (herrJet : ForcingJet m ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.2⟩ O O err total)
    (data : QuarticComponentData n «ι» G.count)
    (hwave : data.wavelength a = (d : ℝ) ^ 2)
    (hcarrier : ∀ b, data.carrier b a =
      observedIntegerCarrier (site.chart owner) (site.chart b) (site.chart owner).target
        (materialIntegerPhase row ((site.withMaterialPhases phase wave).phase owner)
          ((site.withMaterialPhases phase wave).wavelength owner)))
    (hprinc : ∀ b v₁ v₂, data.principal b a v₁ v₂ =
      observedIntegerPrincipal (site.chart owner) (site.chart b) (site.chart owner).target
        (integerReturnPrincipal j (quarticFoldedSourceRows j
          (U.carriers ((site.withMaterialPhases phase wave).phase owner)
            ((site.withMaterialPhases phase wave).wavelength owner))
          (V₀.carriers ((site.withMaterialPhases phase wave).phase owner)
            ((site.withMaterialPhases phase wave).wavelength owner))
          (Z.carriers ((site.withMaterialPhases phase wave).phase owner)
            ((site.withMaterialPhases phase wave).wavelength owner))
          (site.chart owner) (site.chart owner) row i
          (fun y ↦ G.partition (mixedGridCell G.labels a) ((site.chart owner).symm y)))) v₁ v₂)
    (hval : ∀ b z, data.packetValue b z a =
      if (site.chart b).symm z ∈ W then
        packetTransitionPrice (site.transition (m + 2)) (m + 2) * P_own
      else 0)
    (herrFee : ∀ b z k, data.packetError b z k a =
      if (site.chart b).symm z ∈ W then
        forcingTransitionPrice (site.transition m) m * total
      else 0) :
    let p := orientMode (mixedGridLabel G.labels a) row mode
    G.reads data a ∧
    data.ModeReady site.chart site.obs site.reference site.σ site.δ m a p ∧
    (∀ b z, z ∈ site.obs b →
      NativePacketBound (site.chart b) z (m + 2) site.δ p.imagField (data.packetValue b z a)) ∧
    tsupport p.realField ∪ tsupport p.imagField ⊆ W := by
  intro p
  let live := site.withMaterialPhases phase wave
  let e := site.chart owner
  let k := fun w : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦ w.carriers (live.phase owner) (live.wavelength owner)
  let rows := quarticFoldedSourceRows j (k U) (k V₀) (k Z) e e row i
    (fun y ↦ G.partition (mixedGridCell G.labels a) (e.symm y))
  let carrier := materialIntegerPhase row (live.phase owner) (live.wavelength owner)
  let principal := integerReturnPrincipal j rows
  have hmax (b : «ι») : site.chart b ∈ IsManifold.maximalAtlas 𝓘(ℝ, CriticalEmbedding.E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have hWsrc : W ⊆ e.source := hWwin.trans (site.inside owner)
  have hread : G.reads data a := by
    intro b z hz v₁ v₂
    rw [hcarrier b, hprinc b v₁ v₂]
    exact (G.signed_receiver_principal j site phase wave a owner row horient W hWmask hWsrc).2
      b z hz v₁ v₂
  have hδ0 : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
  have hδ1 : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have hbound_field (f : M → CriticalEmbedding.E (criticalDim n))
      (hf : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ f)
      (hsupp : tsupport f ⊆ W)
      (hnat : ∀ x ∈ W, NativePacketBound e (e x) (m + 2) site.δ f P_own)
      (b : «ι») (z : CriticalEmbedding.E n) (hz : z ∈ site.obs b) :
      NativePacketBound (site.chart b) z (m + 2) site.δ f (data.packetValue b z a) := by
    have htarget : z ∈ (site.chart b).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
    rw [hval b z]
    by_cases hmem : (site.chart b).symm z ∈ W
    · simp only [hmem, ite_true]
      obtain ⟨hT1, hTspec⟩ := site.atlas.integerPacketTransitionCost_spec site.window site.closed
        site.inside (m + 2)
      exact nativePacketBound_chart_transition e (site.chart b) (hmax owner) (hmax b)
        f hf z htarget (hWsrc hmem) (m + 2) site.δ hδ0 hδ1 (site.transition (m + 2)) P_own hT1
        (fun q hq1 hq2 ↦ hTspec site.center site.scale site.smallScale owner b z hz (hWwin hmem) q hq1 (by omega))
        (hnat _ hmem)
    · simp only [hmem, ite_false]
      exact nativePacketBound_off_support f (site.chart b) z htarget
        (fun h ↦ hmem (hsupp h)) (m + 2) site.δ
  have hreal_bound : ∀ b z, z ∈ site.obs b →
      NativePacketBound (site.chart b) z (m + 2) site.δ p.realField (data.packetValue b z a) := by
    rw [orientMode_realField]
    exact hbound_field mode.realField mode.realSmooth
      (Set.subset_union_left.trans hmodeSupp) (fun x hx ↦ (hnative x hx).1)
  have himag_bound : ∀ b z, z ∈ site.obs b →
      NativePacketBound (site.chart b) z (m + 2) site.δ p.imagField (data.packetValue b z a) := by
    intro b z hz
    have htarget : z ∈ (site.chart b).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
    have hbase := hbound_field mode.imagField hmodeIm
      (Set.subset_union_right.trans hmodeSupp) (fun x hx ↦ (hnative x hx).2) b z hz
    dsimp only [p, orientMode]
    split_ifs
    · exact hbase
    · exact hbase.registered_neg htarget
  have hmodeReady : data.ModeReady site.chart site.obs site.reference site.σ site.δ m a p := by
    have hdw_ne : data.wavelength a ≠ 0 := by rw [hwave]; exact (sq_pos_of_pos d.2).ne'
    have hcar_ne : ∀ b y, y ∈ (site.chart b).target → data.carrier b a y ≠ 0 := by
      intro b y _
      rw [hcarrier b]
      exact observedIntegerCarrier_ne_zero e (site.chart b) e.target carrier
        (fun w _ ↦ by
          intro h0
          dsimp only [carrier] at h0
          have hu := materialIntegerPhase_unit row (live.phase owner) (live.wavelength owner) w
          rw [h0, norm_zero] at hu
          exact zero_ne_one hu) y
    apply G.modeReady_of_entry data a p m hdw_ne hcar_ne hread hreal_bound
    intro b z hz k hk v₁ v₂
    change Nonempty (QuarticComponentJet (fun y ↦
      deriv (fun t : ℝ ↦ quarticPacketComponent (site.chart b) v₁ v₂
        (inducedMetric (I := 𝓘(ℝ, CriticalEmbedding.E n))
          (fun x ↦ site.reference x + t • p.realField x)) y) 0 / site.σ -
      (G.entry a b y v₁ v₂ + G.entry a b y v₂ v₁) / 2) z k site.δ (data.packetError b z k a * (‖v₁‖ * ‖v₂‖)))
    have htarget : z ∈ (site.chart b).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
    rw [herrFee b z k]
    by_cases hmem : (site.chart b).symm z ∈ W
    · simp only [hmem, ite_true]
      let ob := site.chart b
      let R := (e : M → CriticalEmbedding.E n) ∘ (ob.symm : CriticalEmbedding.E n → M)
      let U₀ := ob.target ∩ (ob.symm : CriticalEmbedding.E n → M) ⁻¹' e.source
      let U₁ := U₀ ∩ R ⁻¹' O
      have hU0_open : IsOpen U₀ := ob.isOpen_inter_preimage_symm e.open_source
      have hR_smooth : ContDiffOn ℝ ∞ R U₀ := maximalTransition_contDiffOn (hmax owner) (hmax b)
      have hU1_open : IsOpen U₁ := hR_smooth.continuousOn.isOpen_inter_preimage hU0_open hOopen
      have hz_U0 : z ∈ U₀ := ⟨htarget, hWsrc hmem⟩
      have hz_O : R z ∈ O := hOW ⟨ob.symm z, hmem, rfl⟩
      have hz_U1 : z ∈ U₁ := ⟨hz_U0, hz_O⟩
      have hmaps : MapsTo R U₁ O := fun _ hy ↦ hy.2
      obtain ⟨hT1, hTspec⟩ := site.atlas.integerPacketTransitionCost_spec site.window site.closed
        site.inside m
      have htrans : ∀ y ∈ ({z} : Set (CriticalEmbedding.E n)), ∀ q, 1 ≤ q → q ≤ m + 1 →
          ‖iteratedFDeriv ℝ q R y‖ ≤ (site.transition m) ^ q := by
        intro y hy q hq1 hq2
        rw [Set.mem_singleton_iff.mp hy]
        exact hTspec site.center site.scale site.smallScale owner b z hz (hWwin hmem) q hq1 (by omega)
      have herrAt : ForcingJet m ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.2⟩ O (R '' {z}) err total := by
        refine ⟨herrJet.smooth, herrJet.budget.1, herrJet.budget.2.1, fun q hq y hy ↦ ?_⟩
        rw [Set.image_singleton, Set.mem_singleton_iff] at hy
        subst hy
        exact herrJet.budget.2.2 q hq (R z) hz_O
      have hpull := ForcingJet.pullback hOopen hU1_open (Set.singleton_subset_iff.mpr hz_U1)
        R (hR_smooth.mono Set.inter_subset_left) hmaps hd1 (site.transition m)
        (zero_le_one.trans hT1) htrans herrAt
      have hslot := ForcingJet.bilinear_component hU1_open (Set.singleton_subset_iff.mpr hz_U1)
        hpull v₁ v₂
      have heqOn : EqOn
          (fun y ↦ deriv (fun t : ℝ ↦ quarticPacketComponent ob v₁ v₂
              (inducedMetric (I := 𝓘(ℝ, CriticalEmbedding.E n))
                (fun x ↦ site.reference x + t • p.realField x)) y) 0 / site.σ -
            (G.entry a b y v₁ v₂ + G.entry a b y v₂ v₁) / 2)
          (fun y ↦ ((err (R y)).bilinearComp (fderiv ℝ R y) (fderiv ℝ R y)) v₁ v₂) U₁ := by
        intro y hy
        dsimp only
        rw [linearStrain_eq_metricPath_div site.reference p.realField site.smooth p.realSmooth ob site.σ v₁ v₂ y]
        rw [orientMode_realField]
        have htrans_strain := quarticPacketComponent_chart_transition e ob (hmax owner) (hmax b)
          (linearStrain (I := 𝓘(ℝ, CriticalEmbedding.E n)) site.σ site.reference mode.realField)
          y v₁ v₂ hy.1.1 hy.1.2
        have hov : y ∈ integerModeSolveOverlap e ob e.target := ⟨hy.1, e.map_source hy.1.2⟩
        have hsym : (G.entry a b y v₁ v₂ + G.entry a b y v₂ v₁) / 2 =
            (carrier (R y) * principal (fderiv ℝ R y v₁) (fderiv ℝ R y v₂) (R y)).re := by
          have hsr := (G.signed_receiver_principal j site phase wave a owner row horient W
            hWmask hWsrc).2 b y hy.1.1 v₁ v₂
          rw [← hsr]
          change (observedIntegerCarrier e ob e.target carrier y *
            observedIntegerPrincipal e ob e.target principal v₁ v₂ y).re = _
          simp only [observedIntegerCarrier, observedIntegerPrincipal, hov, ite_true]
          rfl
        rw [htrans_strain, hsym]
        exact herrEq (R y) hy.2 (fderiv ℝ R y v₁) (fderiv ℝ R y v₂)
      have hcongr := ForcingJet.congr hU1_open (Set.singleton_subset_iff.mpr hz_U1) hslot heqOn
      have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
      have hratio : max 1 (site.δ / (d : ℝ) ^ 2) = 1 :=
        max_eq_left ((div_le_one (sq_pos_of_pos d.2)).mpr hdelta)
      have hscaled := hcongr.change_width (v := ⟨site.δ, hδpos⟩) hk Subset.rfl Subset.rfl
      refine ⟨⟨U₁, hU1_open, hz_U1, hscaled.budget.1 z hz_U1, ?_⟩⟩
      rw [iteratedFDerivWithin_of_isOpen k hU1_open hz_U1]
      have hbnd := hscaled.budget.2.2 k le_rfl z (Set.mem_singleton z)
      simpa only [hratio, one_pow, one_mul] using hbnd
    · simp only [hmem, ite_false, zero_mul]
      let ob := site.chart b
      let Uoff := ob.target ∩ (ob.symm : CriticalEmbedding.E n → M) ⁻¹' Wᶜ
      have hUoff_open : IsOpen Uoff := ob.isOpen_inter_preimage_symm hWclosed.isOpen_compl
      have hz_off : z ∈ Uoff := ⟨htarget, hmem⟩
      have hzero : EqOn
          (fun y ↦ deriv (fun t : ℝ ↦ quarticPacketComponent ob v₁ v₂
              (inducedMetric (I := 𝓘(ℝ, CriticalEmbedding.E n))
                (fun x ↦ site.reference x + t • p.realField x)) y) 0 / site.σ -
            (G.entry a b y v₁ v₂ + G.entry a b y v₂ v₁) / 2)
          (0 : CriticalEmbedding.E n → ℝ) Uoff := by
        intro y hy
        have hnotP : ob.symm y ∉ tsupport p.realField := by
          rw [orientMode_realField]
          exact fun h ↦ hy.2 (hmodeSupp (Or.inl h))
        have hnotM : ob.symm y ∉ tsupport (G.partition (mixedGridCell G.labels a)) :=
          fun h ↦ hy.2 (hWmask h)
        have hpart0 : G.partition (mixedGridCell G.labels a) (ob.symm y) = 0 :=
          image_eq_zero_of_notMem_tsupport hnotM
        have hderiv0 : deriv (fun t : ℝ ↦ quarticPacketComponent ob v₁ v₂
            (inducedMetric (I := 𝓘(ℝ, CriticalEmbedding.E n))
              (fun x ↦ site.reference x + t • p.realField x)) y) 0 = 0 :=
          quarticMetricPath_off_support site.reference p.realField (ob.symm y) hnotP
            (inverseChartTangent ob y v₁) (inverseChartTangent ob y v₂)
        have hentry0 (u₁ u₂ : CriticalEmbedding.E n) : G.entry a b y u₁ u₂ = 0 := by
          change G.partition (mixedGridCell G.labels a) (ob.symm y) * _ = 0
          rw [hpart0, zero_mul]
        simp only [hderiv0, zero_div, hentry0, add_zero, sub_self, Pi.zero_apply]
      refine ⟨⟨Uoff, hUoff_open, hz_off,
        (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_mem (fun y hy ↦ hzero hy) hz_off, ?_⟩⟩
      change site.δ ^ k * ‖iteratedFDerivWithin ℝ k
        (fun y ↦ deriv (fun t : ℝ ↦ quarticPacketComponent ob v₁ v₂
            (inducedMetric (I := 𝓘(ℝ, CriticalEmbedding.E n))
              (fun x ↦ site.reference x + t • p.realField x)) y) 0 / site.σ -
          (G.entry a b y v₁ v₂ + G.entry a b y v₂ v₁) / 2) Uoff z‖ ≤ 0
      rw [hzero.iteratedFDerivWithin (𝕜 := ℝ) k hz_off, iteratedFDerivWithin_zero]
      simp
  refine ⟨hread, hmodeReady, himag_bound, ?_⟩
  rw [orientMode_tsupport]
  exact hmodeSupp

omit [DecidableEq Cut] in
/-- Direct stage-0 connection to `SpatialProjectedRetune.owner_retuned_strain` and `SlowPair`:
for a single-letter slot `a` at stage `0`, turns an `owner_retuned_strain` projected balance
identity + `SlowPair` envelope into `G.reads`, `ModeReady`, `NativePacketBound` on `imagField`,
room support containment, AND both demodulated velocity `ForcingJet`s on `historyModeVelocity`. -/
theorem harmonic_slot_of_owner_retuned_strain
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
    {stage : ℕ} {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (par : PhysicalFeedbackParameters n stage)
    (rim : MaterialPhaseCollar site.atlas site.window) (owner : «ι»)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n)
      site.reference (site.chart owner) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (stress : N₁.stress = j)
    {ord : ℕ} {t B I cap : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t B I)
    (J : ℕ) (order : J + 1 ≤ ord) (w : {s : ℝ // 0 < s}) (fit : (w : ℝ) ≤ 2 * t)
    (scale : (w : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    {x : ℝ} {c z : CriticalEmbedding.E n}
    (moment : RegisteredActualSlotMomentBound site par 1 x c z)
    (band : Real.sqrt (site.amplitude ^ x) ≤ Real.sqrt (site.amplitude ^ blockExponent stage))
    {ownerCenter : CriticalEmbedding.E n} {space : ℝ}
    (center : c ∈ closedBall ownerCenter space) (buffer : closedBall ownerCenter space ⊆ P.window)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (key : ℕ ⊕ ℕ)
    (ξ : StrongDual ℝ (CriticalEmbedding.E n)) (bounded : ‖ξ‖ ≤ cap)
    (registered : phase key = (rim.affine site.center site.scale owner ξ (-(ξ c))).phase)
    {U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
    (a : Fin G.count) (k : ℤ) (hp : 0 < k) (hi : k ≤ 4) (u : {s : ℝ // 0 < s}) :
    let e := site.chart owner
    let live := site.withMaterialPhases phase wave
    let geo : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let h := site.amplitude
    let mesh := Real.sqrt (h ^ blockExponent stage)
    let A₀ := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose
    let O := ball z (2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh)))
    let d : {s : ℝ // 0 < s} :=
      ⟨Real.sqrt (h ^ x), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let row : (ℕ ⊕ ℕ) →₀ ℤ := Finsupp.single key k
    let carrier := materialIntegerPhase row (live.phase owner) (live.wavelength owner)
    let symbols := U.carriers (live.phase owner) (live.wavelength owner)
    let cell := mixedGridCell G.labels a
    let extended := quarticFoldedSourceRows j symbols symbols symbols e e row 0 (G.ownerMask cell owner)
    let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
    let price := ownerResidualPrice n J B I cap
    mixedGridLabel G.labels a = row ∨ mixedGridLabel G.labels a = -row →
    h ≤ (ownerRetunedEntry site.atlas geo par J B I : ℝ) →
    O ⊆ closedBall ownerCenter space →
    wave key = (d : ℝ) ^ 2 → (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 →
    site.δ ≤ (d : ℝ) ^ 2 → (d : ℝ) ^ 2 ≤ 1 → (u : ℝ) ≤ 1 → site.δ ≤ 2 * (u : ℝ) ^ 2 →
    ∀ (W : Set M), IsClosed W → W ⊆ site.window owner →
      tsupport (G.partition cell) ⊆ W → e '' W ⊆ O →
    ∀ (gate : CriticalEmbedding.E n → ℝ), tsupport gate ⊆ e.target →
      e.symm '' tsupport gate ⊆ rim.body owner →
    ∀ (m : ℕ), J ≤ m →
    ∀ (dst : CriticalEmbedding.E n → (N₁.row c).ker →L[ℝ] ℂ) (E₀ : ℝ),
      (∀ y, gate (c + (u : ℝ) • y) • dst y = dst y) →
      ForcingJet m u univ univ (fun y ↦ dst ((u : ℝ)⁻¹ • (y - c))) E₀ →
    ∀ (mode : QuarticModeField n M),
      ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ mode.imagField →
      ∀ (K : ℝ), 0 ≤ K →
      tsupport mode.realField ∪ tsupport mode.imagField ⊆ W →
      SlowPair (J + 2) u c ξ O (mode.realField ∘ (e.symm : CriticalEmbedding.E n → M))
        (mode.imagField ∘ (e.symm : CriticalEmbedding.E n → M)) K →
      (∀ y ∈ P.window ∩ e.target, ∀ v₁ v₂ : CriticalEmbedding.E n,
        let v := N₁.stress.symm (symmetricSquareProduct (CriticalEmbedding.E n) v₁ v₂)
        let strain := fun f ↦ quarticPacketComponent e v₁ v₂
          (linearStrain (I := 𝓘(ℝ, CriticalEmbedding.E n)) site.σ site.reference f) y
        ∀ q : (N₁.row c).ker, proj y q.val = proj y v →
          (strain mode.realField : ℂ) + Complex.I * (strain mode.imagField : ℂ) -
            carrier y * ((extended.1 y v : ℂ) + Complex.I * (extended.2 y v : ℂ)) =
            -(2 * (carrier y * dst ((u : ℝ)⁻¹ • (y - c)) q))) →
      ∀ (domain sample : Set (CriticalEmbedding.E n)),
        IsOpen domain → sample ⊆ domain → domain ⊆ O →
        EqOn carrier (doubleVisitPhase u c ξ) domain →
      ∀ (data : QuarticComponentData n «ι» G.count),
        data.wavelength a = (d : ℝ) ^ 2 →
        (∀ b, data.carrier b a = observedIntegerCarrier e (site.chart b) e.target carrier) →
        (∀ b v₁ v₂, data.principal b a v₁ v₂ = observedIntegerPrincipal e (site.chart b) e.target
          (integerReturnPrincipal j (quarticFoldedSourceRows j symbols symbols symbols e e row 0
            (fun y ↦ G.partition cell (e.symm y)))) v₁ v₂) →
        (∀ b z, data.packetValue b z a =
          if (site.chart b).symm z ∈ W then
            packetTransitionPrice (site.transition (J + 2)) (J + 2) *
              (slowPairNativeFactor J cap * K)
          else 0) →
        (∀ b z q, data.packetError b z q a =
          if (site.chart b).symm z ∈ W then
            forcingTransitionPrice (site.transition J) J *
              (registeredTerminalReaderPrice j price * E₀)
          else 0) →
        let p := orientMode (mixedGridLabel G.labels a) row mode
        G.reads data a ∧
        data.ModeReady site.chart site.obs site.reference site.σ site.δ J a p ∧
        (∀ b z, z ∈ site.obs b →
          NativePacketBound (site.chart b) z (J + 2) site.δ p.imagField (data.packetValue b z a)) ∧
        tsupport p.realField ∪ tsupport p.imagField ⊆ W ∧
        ForcingJet (J + 2) u domain sample
          (fun y ↦ (historyModeVelocity site phase wave owner (mixedGridLabel G.labels a) p y).1)
          (((u : ℝ) + 2 * cap) * K) ∧
        ForcingJet (J + 2) u domain sample
          (fun y ↦ (historyModeVelocity site phase wave owner (mixedGridLabel G.labels a) p y).2)
          (((u : ℝ) + 2 * cap) * K) := by
  intro e live geo h mesh A₀ O d row carrier symbols cell extended proj price
    horient henter hOin hwave hpulse hdelta hd1 hu1 hclock
    W hWclosed hWwin hWmask hOW gate hgt hgb m hJm dst E₀ hkept hdst mode hmodeIm K hK
    hmodeSupp hpair hident domain sample hDopen hDsub hDO hDphase
    data hdw hcar hprinc hval herrFee p
  have hOtarget : O ⊆ e.target := fun y hy ↦ N₁.inside (P.inDomain (buffer (hOin hy)))
  have hmaskSrc : tsupport (G.partition cell) ⊆ e.source :=
    hWmask.trans (hWwin.trans (site.inside owner))
  obtain ⟨_, err, _, herrEq, _, herrJet⟩ :=
    owner_retuned_strain j site par rim owner P metricEq stress paid J order w fit scale
      moment band center buffer phase wave key ξ bounded registered G cell k hp hi u
      henter hOin hwave hpulse hmaskSrc gate hgt hgb m hJm dst E₀ hkept hdst mode hident
  have hnat_O := slowPair_nativePacketBound e O isOpen_ball hOtarget u hu1 c ξ bounded
    (Real.rpow_nonneg site.positive.le _) hclock J mode hK hpair
  have hnat_W : ∀ x ∈ W,
      NativePacketBound e (e x) (J + 2) site.δ mode.realField (slowPairNativeFactor J cap * K) ∧
      NativePacketBound e (e x) (J + 2) site.δ mode.imagField (slowPairNativeFactor J cap * K) :=
    fun x hx ↦ hnat_O (e x) (hOW ⟨x, hx, rfl⟩)
  obtain ⟨hread, hready, himag, hsupp⟩ :=
    harmonic_slot_modeReady_of_owner_strain j site phase wave G a owner row horient J d
      hdelta hd1 W hWclosed hWwin hWmask O isOpen_ball hOW mode hmodeIm hmodeSupp
      hnat_W err herrEq herrJet data hdw hcar hprinc hval herrFee
  have hpair_dom : SlowPair (J + 2) u c ξ domain
      (mode.realField ∘ (e.symm : CriticalEmbedding.E n → M))
      (mode.imagField ∘ (e.symm : CriticalEmbedding.E n → M)) K := by
    obtain ⟨A, B, hA, hB, hAB⟩ := hpair
    exact ⟨A, B,
      by simpa only [div_self u.2.ne', max_self, one_pow, one_mul] using
        hA.change_width (v := u) le_rfl hDO hDO,
      by simpa only [div_self u.2.ne', max_self, one_pow, one_mul] using
        hB.change_width (v := u) le_rfl hDO hDO,
      fun y hy ↦ hAB y (hDO hy)⟩
  obtain ⟨hv1, hv2⟩ :=
    historyModeVelocity_jet_of_slowPair site phase wave owner (mixedGridLabel G.labels a) row
      horient domain sample hDopen hDsub (hDO.trans hOtarget) u c ξ bounded hDphase mode hmodeIm
      hK hpair_dom
  exact ⟨hread, hready, himag, hsupp, hv1, hv2⟩

end SingleSlotSolver

/-! ## Section 3: Global `(harm, p)` assembly, `quarticModeBill`, and stage-0 `PhysicalBand` solver -/

section GlobalAssembly

set_option backward.isDefEq.respectTransparency false

variable {«ι» Cut M : Type*} {S : Type} {n : ℕ} [Fintype Cut] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

/-- Bundled owner-chart solution for one retained single-letter slot `a` of `G`:
combines the owner chart, positive representative `row`, clock widths `(d, u)`, `SlowPair`
envelope, closed physical room `W`, owner-chart real strain error `err`, and solving domain
`(domain, sample)` for `historyModeVelocity`. -/
structure HarmonicSlotSolution
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    {U V₀ Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V₀ Z i Cut)
    (m : ℕ) (a : Fin G.count) where
  owner : «ι»
  row : (ℕ ⊕ ℕ) →₀ ℤ
  orient : mixedGridLabel G.labels a = row ∨ mixedGridLabel G.labels a = -row
  d : {s : ℝ // 0 < s}
  k : ℤ
  hk_pos : 0 < k
  hk_le : k ≤ 4
  u : {s : ℝ // 0 < s}
  hu_eq : (u : ℝ) = registeredHarmonicScale ((d : ℝ) ^ 2) k
  hdelta : site.δ ≤ (d : ℝ) ^ 2
  hd1 : (d : ℝ) ^ 2 ≤ 1
  hu1 : (u : ℝ) ≤ 1
  hclock : site.δ ≤ 2 * (u : ℝ) ^ 2
  c : CriticalEmbedding.E n
  ξ : StrongDual ℝ (CriticalEmbedding.E n)
  cap : ℝ
  hξ : ‖ξ‖ ≤ cap
  W : Set M
  hWclosed : IsClosed W
  hWwin : W ⊆ site.window owner
  hWmask : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ W
  O : Set (CriticalEmbedding.E n)
  hOopen : IsOpen O
  hOtarget : O ⊆ (site.chart owner).target
  hOW : (site.chart owner) '' W ⊆ O
  domain : Set (CriticalEmbedding.E n)
  sample : Set (CriticalEmbedding.E n)
  hDopen : IsOpen domain
  hDsub : sample ⊆ domain
  hDO : domain ⊆ O
  hDwin : (site.chart owner).symm '' domain ⊆ site.window owner
  hphase : EqOn (materialIntegerPhase row ((site.withMaterialPhases phase wave).phase owner)
    ((site.withMaterialPhases phase wave).wavelength owner)) (doubleVisitPhase u c ξ) domain
  mode : QuarticModeField n M
  hmodeIm : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ mode.imagField
  hmodeSupp : tsupport mode.realField ∪ tsupport mode.imagField ⊆ W
  hmodeSample : tsupport mode.realField ∪ tsupport mode.imagField ⊆ (site.chart owner).symm '' sample
  K : ℝ
  hK : 0 ≤ K
  hpair : SlowPair (m + 2) u c ξ O
    (mode.realField ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M))
    (mode.imagField ∘ ((site.chart owner).symm : CriticalEmbedding.E n → M)) K
  total : ℝ
  err : CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n)
  herrEq :
    let live := site.withMaterialPhases phase wave
    let e := site.chart owner
    let sym := fun w : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦ w.carriers (live.phase owner) (live.wavelength owner)
    let rows := quarticFoldedSourceRows j (sym U) (sym V₀) (sym Z) e e row i
      (fun y ↦ G.partition (mixedGridCell G.labels a) (e.symm y))
    let carrier := materialIntegerPhase row (live.phase owner) (live.wavelength owner)
    ∀ y ∈ O, ∀ v₁ v₂ : CriticalEmbedding.E n,
      quarticPacketComponent e v₁ v₂
          (linearStrain (I := 𝓘(ℝ, CriticalEmbedding.E n)) site.σ site.reference mode.realField) y -
        (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = err y v₁ v₂
  herrJet : ForcingJet m ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.2⟩ O O err total

/-- Per-slot movement fee on active room `W`. -/
def HarmonicSlotSolution.valFee
    {j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {U V₀ Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {phase : (ℕ ⊕ ℕ) → M → ℝ} {wave : (ℕ ⊕ ℕ) → ℝ}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V₀ Z i Cut}
    {m : ℕ} {a : Fin G.count}
    (sol : HarmonicSlotSolution j site phase wave G m a) : ℝ :=
  packetTransitionPrice (site.transition (m + 2)) (m + 2) *
    (slowPairNativeFactor m sol.cap * sol.K)

/-- Per-slot strain residual fee on active room `W`. -/
def HarmonicSlotSolution.errFee
    {j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {U V₀ Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {phase : (ℕ ⊕ ℕ) → M → ℝ} {wave : (ℕ ⊕ ℕ) → ℝ}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V₀ Z i Cut}
    {m : ℕ} {a : Fin G.count}
    (sol : HarmonicSlotSolution j site phase wave G m a) : ℝ :=
  forcingTransitionPrice (site.transition m) m * sol.total

/-- Global `QuarticComponentData` assembled from `HarmonicSlotSolution` on every single-letter
slot of `G` (mixed slots receive harmless zero placeholders, which `history_complete_split`
ignores and replaces with the mixed solver). -/
def assembledHarmonicData
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    {U V₀ Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V₀ Z i Cut)
    (m : ℕ)
    (sols : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      HarmonicSlotSolution j site phase wave G m a) :
    QuarticComponentData n «ι» G.count where
  wavelength a :=
    if h : (mixedGridLabel G.labels a).support.card ≤ 1 then ((sols a h).d : ℝ) ^ 2 else 1
  carrier b a :=
    if h : (mixedGridLabel G.labels a).support.card ≤ 1 then
      let sol := sols a h
      observedIntegerCarrier (site.chart sol.owner) (site.chart b) (site.chart sol.owner).target
        (materialIntegerPhase sol.row
          ((site.withMaterialPhases phase wave).phase sol.owner)
          ((site.withMaterialPhases phase wave).wavelength sol.owner))
    else fun _ ↦ 1
  principal b a v₁ v₂ :=
    if h : (mixedGridLabel G.labels a).support.card ≤ 1 then
      let sol := sols a h
      let live := site.withMaterialPhases phase wave
      let e := site.chart sol.owner
      let sym := fun w : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦
        w.carriers (live.phase sol.owner) (live.wavelength sol.owner)
      observedIntegerPrincipal e (site.chart b) e.target
        (integerReturnPrincipal j (quarticFoldedSourceRows j (sym U) (sym V₀) (sym Z) e e
          sol.row i (fun y ↦ G.partition (mixedGridCell G.labels a) (e.symm y)))) v₁ v₂
    else fun _ ↦ 0
  meanValue _ _ := 0
  packetValue b z a :=
    if h : (mixedGridLabel G.labels a).support.card ≤ 1 then
      let sol := sols a h
      if (site.chart b).symm z ∈ sol.W then sol.valFee else 0
    else 0
  meanError _ _ _ := 0
  packetError b z _ a :=
    if h : (mixedGridLabel G.labels a).support.card ≤ 1 then
      let sol := sols a h
      if (site.chart b).symm z ∈ sol.W then sol.errFee else 0
    else 0

/-- Global mode family `p : Fin G.count → QuarticModeField n M` assembled from
`HarmonicSlotSolution` on single-letter slots (oriented via `orientMode` for both `±row`). -/
def assembledHarmonicModes
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    {U V₀ Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V₀ Z i Cut)
    (m : ℕ)
    (sols : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      HarmonicSlotSolution j site phase wave G m a) :
    Fin G.count → QuarticModeField n M :=
  fun a ↦
    if h : (mixedGridLabel G.labels a).support.card ≤ 1 then
      let sol := sols a h
      orientMode (mixedGridLabel G.labels a) sol.row sol.mode
    else ⟨0, 0, contMDiff_const⟩

omit [DecidableEq Cut] in
/-- Simultaneously discharges `(a) single` (`G.reads`, `ModeReady`), `NativePacketBound` on
`imagField`, room/sample support inclusions, and `(c)` demodulated velocity `ForcingJet`
on `historyModeVelocity` for every single-letter slot of `G` (for ANY `i : Fin 3`). -/
theorem assembled_harmonic_single_and_receipts
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    {U V₀ Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V₀ Z i Cut)
    (m : ℕ)
    (sols : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      HarmonicSlotSolution j site phase wave G m a) :
    let harm := assembledHarmonicData j site phase wave G m sols
    let p := assembledHarmonicModes j site phase wave G m sols
    ∀ a : Fin G.count, ∀ ha : (mixedGridLabel G.labels a).support.card ≤ 1,
      let sol := sols a ha
      G.reads harm a ∧
      harm.ModeReady site.chart site.obs site.reference site.σ site.δ m a (p a) ∧
      (∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (m + 2) site.δ (p a).imagField (harm.packetValue b z a)) ∧
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ sol.W ∧
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ (site.chart sol.owner).symm '' sol.sample ∧
      ForcingJet (m + 2) sol.u sol.domain sol.sample
        (fun x ↦ (historyModeVelocity site phase wave sol.owner (mixedGridLabel G.labels a) (p a) x).1)
        (((sol.u : ℝ) + 2 * sol.cap) * sol.K) ∧
      ForcingJet (m + 2) sol.u sol.domain sol.sample
        (fun x ↦ (historyModeVelocity site phase wave sol.owner (mixedGridLabel G.labels a) (p a) x).2)
        (((sol.u : ℝ) + 2 * sol.cap) * sol.K) := by
  intro harm p a ha sol
  have hnat_O := slowPair_nativePacketBound (site.chart sol.owner) sol.O sol.hOopen sol.hOtarget
    sol.u sol.hu1 sol.c sol.ξ sol.hξ (Real.rpow_nonneg site.positive.le _) sol.hclock
    m sol.mode sol.hK sol.hpair
  have hnat_W : ∀ x ∈ sol.W,
      NativePacketBound (site.chart sol.owner) (site.chart sol.owner x) (m + 2) site.δ
        sol.mode.realField (slowPairNativeFactor m sol.cap * sol.K) ∧
      NativePacketBound (site.chart sol.owner) (site.chart sol.owner x) (m + 2) site.δ
        sol.mode.imagField (slowPairNativeFactor m sol.cap * sol.K) :=
    fun x hx ↦ hnat_O (site.chart sol.owner x) (sol.hOW ⟨x, hx, rfl⟩)
  obtain ⟨hread, hready, himag, hsupp⟩ :=
    harmonic_slot_modeReady_of_owner_strain j site phase wave G a sol.owner sol.row sol.orient
      m sol.d sol.hdelta sol.hd1 sol.W sol.hWclosed sol.hWwin sol.hWmask sol.O sol.hOopen
      sol.hOW sol.mode sol.hmodeIm sol.hmodeSupp hnat_W sol.err sol.herrEq sol.herrJet
      harm (by simp [harm, assembledHarmonicData, ha, sol])
      (fun b ↦ by simp [harm, assembledHarmonicData, ha, sol])
      (fun b v₁ v₂ ↦ by simp [harm, assembledHarmonicData, ha, sol])
      (fun b z ↦ by simp [harm, assembledHarmonicData, HarmonicSlotSolution.valFee, ha, sol])
      (fun b z k ↦ by simp [harm, assembledHarmonicData, HarmonicSlotSolution.errFee, ha, sol])
  have hp_eq : p a = orientMode (mixedGridLabel G.labels a) sol.row sol.mode := by
    simp [p, assembledHarmonicModes, ha, sol]
  have hpair_dom : SlowPair (m + 2) sol.u sol.c sol.ξ sol.domain
      (sol.mode.realField ∘ ((site.chart sol.owner).symm : CriticalEmbedding.E n → M))
      (sol.mode.imagField ∘ ((site.chart sol.owner).symm : CriticalEmbedding.E n → M)) sol.K := by
    obtain ⟨A, B, hA, hB, hAB⟩ := sol.hpair
    exact ⟨A, B,
      by simpa only [div_self sol.u.2.ne', max_self, one_pow, one_mul] using
        hA.change_width (v := sol.u) le_rfl sol.hDO sol.hDO,
      by simpa only [div_self sol.u.2.ne', max_self, one_pow, one_mul] using
        hB.change_width (v := sol.u) le_rfl sol.hDO sol.hDO,
      fun y hy ↦ hAB y (sol.hDO hy)⟩
  obtain ⟨hv1, hv2⟩ :=
    historyModeVelocity_jet_of_slowPair site phase wave sol.owner (mixedGridLabel G.labels a)
      sol.row sol.orient sol.domain sol.sample sol.hDopen sol.hDsub (sol.hDO.trans sol.hOtarget)
      sol.u sol.c sol.ξ sol.hξ sol.hphase sol.mode sol.hmodeIm sol.hK hpair_dom
  have hsuppSample : tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
      (site.chart sol.owner).symm '' sol.sample := by
    rw [hp_eq, orientMode_tsupport]
    exact sol.hmodeSample
  rw [← hp_eq] at hready himag hsupp hv1 hv2
  exact ⟨hread, hready, himag, hsupp, hsuppSample, hv1, hv2⟩

omit [DecidableEq Cut] [T2Space M] [CompactSpace M] [DecidableEq «ι»] in
/-- General `i : Fin 3` `(b) one` bill payment for `assembledHarmonicData`:
discharges `quarticModeBill live i.succ m harm (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1)`
from per-observation active-slot counts and per-slot movement/error caps. -/
theorem assembled_harmonic_mode_bill
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    {U V₀ Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V₀ Z i Cut)
    (m : ℕ)
    (sols : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      HarmonicSlotSolution j site phase wave G m a)
    (budgets : ∀ b z, z ∈ site.obs b →
      ∃ (active : Finset (Fin G.count)) (cnt : ℕ) (V E₀ : ℝ),
        (∀ a ∈ active, (mixedGridLabel G.labels a).support.card ≤ 1) ∧
        active.card ≤ cnt ∧
        (∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
          a ∉ active → (site.chart b).symm z ∉ (sols a ha).W) ∧
        (∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1), a ∈ active →
          (Real.sqrt site.amplitude) ^ (i.succ.val + 1) * (sols a ha).valFee ≤ V ∧
          (Real.sqrt site.amplitude) ^ (i.succ.val + 1) * (sols a ha).errFee ≤ E₀) ∧
        0 ≤ V ∧ 0 ≤ E₀ ∧
        (cnt : ℝ) * V ≤
          site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) *
            site.δ ^ (-3 * (i.succ.val : ℝ) / 2) ∧
        (cnt : ℝ) * E₀ ≤ site.amplitude ^ (2 + 1 / 8 : ℝ)) :
    quarticModeBill (site.withMaterialPhases phase wave) i.succ m
      (assembledHarmonicData j site phase wave G m sols)
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) := by
  apply quarticModeBill_of_active_prices (site.withMaterialPhases phase wave) i.succ m
    (assembledHarmonicData j site phase wave G m sols)
    (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1)
  intro b z hz
  obtain ⟨active, cnt, V, E₀, hsub, hcard, hoff, hcap, hV, hE, hmove, herr⟩ := budgets b z hz
  refine ⟨active, cnt, V, E₀, hsub, hcard, ?_, ?_, hV, hE, hmove, herr⟩
  · intro a ha hnot
    have hnotW := hoff a ha hnot
    simp [assembledHarmonicData, ha, hnotW]
  · intro a ha
    have ha1 := hsub a ha
    obtain ⟨hcv, hce⟩ := hcap a ha1 ha
    refine ⟨?_, fun k _ ↦ ?_⟩
    · simp only [assembledHarmonicData, ha1, dite_true]
      split_ifs
      · exact hcv
      · simpa only [mul_zero] using hV
    · simp only [assembledHarmonicData, ha1, dite_true]
      split_ifs
      · exact hce
      · simpa only [mul_zero] using hE

end GlobalAssembly

/-! ## Section 3b: Specialized Stage-0 `PhysicalBand.total` harmonic mode solver -/

section Stage0PhysicalBand

variable {«ι» Cut M : Type*} {S : Type} {n : ℕ} [Fintype Cut] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

/-- General stage-0 harmonic mode solver for any zero-mean primary weight `U` with canonical
labels `U.label j = Finsupp.single (.inl j.val) 1` and matching cover. -/
theorem stage0_harmonic_solver_of_primary
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (zero : U.weight.mean = 0)
    (hlab : ∀ l : Fin U.weight.count, U.label l = Finsupp.single (Sum.inl l.val) (1 : ℤ))
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (named : ∀ l, cover.primary l = Sum.inl l.val)
    (cellRoom : Cut → Set (CriticalEmbedding.E n))
    (m : ℕ)
    (sols : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      HarmonicSlotSolution j site phase wave G m a) :
    let live := site.withMaterialPhases phase wave
    let harm := assembledHarmonicData j site phase wave G m sols
    let p := assembledHarmonicModes j site phase wave G m sols
    (∀ c, G.palette c = fourierCellPrimaryPalette live U cover (G.origin c) (cellRoom c)) →
    (∀ b z, z ∈ site.obs b →
      ∃ (cells : Finset Cut) (V E₀ : ℝ),
        (∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
          mixedGridCell G.labels a ∉ cells → (site.chart b).symm z ∉ (sols a ha).W) ∧
        (∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
          mixedGridCell G.labels a ∈ cells →
          site.amplitude * (sols a ha).valFee ≤ V ∧ site.amplitude * (sols a ha).errFee ≤ E₀) ∧
        0 ≤ V ∧ 0 ≤ E₀ ∧
        ((∑ c ∈ cells, 2 * (G.palette c).card : ℕ) : ℝ) * V ≤
          site.amplitude ^ ((1 : ℝ) - 1 / 40) * site.δ ^ (-(3 : ℝ) / 2) ∧
        ((∑ c ∈ cells, 2 * (G.palette c).card : ℕ) : ℝ) * E₀ ≤ site.amplitude ^ (2 + 1 / 8 : ℝ)) →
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
  intro live harm p hpal cellBudget
  have hsingle := assembled_harmonic_single_and_receipts j site phase wave G m sols
  have hbill : quarticModeBill live 1 m harm (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) := by
    apply stage0_harmonic_mode_bill_of_active_cells live U G cover zero m harm
    intro b z hz
    obtain ⟨cells, V, E₀, hoff, hcap, hV, hE, hmove, herr⟩ := cellBudget b z hz
    refine ⟨cells, V, E₀, ?_, ?_, hV, hE, hmove, herr⟩
    · intro a ha hnot
      have hnotW := hoff a ha hnot
      simp [harm, assembledHarmonicData, ha, hnotW]
    · intro a ha hin
      obtain ⟨hcv, hce⟩ := hcap a ha hin
      refine ⟨?_, fun k _ ↦ ?_⟩
      · simp only [harm, assembledHarmonicData, ha, dite_true]
        split_ifs
        · exact hcv
        · simpa only [mul_zero] using hV
      · simp only [harm, assembledHarmonicData, ha, dite_true]
        split_ifs
        · exact hce
        · simpa only [mul_zero] using hE
  refine ⟨?_, hbill⟩
  intro a ha sol
  let c := mixedGridCell G.labels a
  have hsel : mixedGridLabel G.labels a ∈ selectedReturnWordSet
      (fourierCellPrimaryPalette live U cover (G.origin c) (cellRoom c))
      2 (G.body c) (live.forcing U U U 0 (G.origin c)) := by
    have hmem : mixedGridLabel G.labels a ∈ G.labels c := (mixedGridIndex G.labels a).2.property
    unfold RegisteredGridSpectrum.labels at hmem
    rwa [hpal c] at hmem
  have huniq := stage0_single_letter_unique_mode_of_primary live U zero hlab cover named
    (G.origin c) (cellRoom c) (G.body c) (mixedGridLabel G.labels a) hsel ha
  obtain ⟨hread, hready, himag, hsupp, _, hv1, hv2⟩ := hsingle a ha
  obtain ⟨j₀, hor, _, hdiag⟩ := huniq.2
  exact ⟨huniq.1, ⟨j₀, hor, hdiag⟩, hread, hready, himag, hsupp, hv1, hv2⟩

/-- Stage-0 `PhysicalBand.total family s` harmonic mode solver:
specializes `stage0_harmonic_solver_of_primary` to `U = PhysicalBand.total family s`,
automatically discharging `U.weight.mean = 0` and canonical primary labels `sampledPrimaryLabel`,
and proving unique primary mode `j₀`, pure second harmonic `± Finsupp.single (.inl j₀.val) 2`,
diagonal-only folded source `stage0DiagonalFoldedValue`, `G.reads`, `ModeReady`,
`NativePacketBound` on `imagField`, demodulated velocity `ForcingJet`s, and `quarticModeBill`. -/
theorem stage0_physicalBand_harmonic_solver {I : Type*} [Fintype I]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ)
    (family : I → PhysicalBand n M) (s : I → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase (historyPad (PhysicalBand.wave family) 1))
      (PhysicalBand.total family s) (PhysicalBand.total family s)
      (PhysicalBand.total family s) 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase (historyPad (PhysicalBand.wave family) 1))
      (PhysicalBand.total family s))
    (named : ∀ l, cover.primary l = Sum.inl l.val)
    (cellRoom : Cut → Set (CriticalEmbedding.E n))
    (m : ℕ)
    (sols : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      HarmonicSlotSolution j site phase (historyPad (PhysicalBand.wave family) 1) G m a) :
    let tune := historyPad (PhysicalBand.wave family) 1
    let live := site.withMaterialPhases phase tune
    let harm := assembledHarmonicData j site phase tune G m sols
    let p := assembledHarmonicModes j site phase tune G m sols
    (∀ c, G.palette c = fourierCellPrimaryPalette live (PhysicalBand.total family s) cover
      (G.origin c) (cellRoom c)) →
    (∀ b z, z ∈ site.obs b →
      ∃ (cells : Finset Cut) (V E₀ : ℝ),
        (∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
          mixedGridCell G.labels a ∉ cells → (site.chart b).symm z ∉ (sols a ha).W) ∧
        (∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
          mixedGridCell G.labels a ∈ cells →
          site.amplitude * (sols a ha).valFee ≤ V ∧ site.amplitude * (sols a ha).errFee ≤ E₀) ∧
        0 ≤ V ∧ 0 ≤ E₀ ∧
        ((∑ c ∈ cells, 2 * (G.palette c).card : ℕ) : ℝ) * V ≤
          site.amplitude ^ ((1 : ℝ) - 1 / 40) * site.δ ^ (-(3 : ℝ) / 2) ∧
        ((∑ c ∈ cells, 2 * (G.palette c).card : ℕ) : ℝ) * E₀ ≤ site.amplitude ^ (2 + 1 / 8 : ℝ)) →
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
  stage0_harmonic_solver_of_primary j site phase (historyPad (PhysicalBand.wave family) 1)
    (PhysicalBand.total family s) (physicalBand_total_mean_zero family s) (fun _ ↦ rfl)
    G cover named cellRoom m sols

end Stage0PhysicalBand

/-! ## Section 4: Grand end-to-end wiring into `history_complete_split_and_propagate` -/

section EndToEndSplitPropagate

set_option backward.isDefEq.respectTransparency false

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

/-- Grand end-to-end single-letter solver + split + book-propagation theorem:
constructs `(harm, p)` from `HarmonicSlotSolution` on every single-letter slot of `G` and
chains directly into `history_complete_split_and_propagate`, eliminating all external
`(harm, p, single, one)` and `HistoryHarmonicReceipts` inputs and delivering both
`A : RegisteredSplitStage ... cost` and upgraded book `raised` + `B : RegisteredSplitStage ... raised`
with full `observedVelocityWindow` for every later stage `k > t.castSucc`. -/
theorem harmonic_mode_solver_complete_split_and_propagate
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    {U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {t : Fin 2}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (mean : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc)
    (move : (cost.meanMovement t.castSucc : ℝ) ≤ 3) (last : (cost.meanError t.castSucc : ℝ) ≤ 3)
    (sols : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      HarmonicSlotSolution j site phase wave G
        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc) a)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave G cover)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    {cap u : ℝ} (hu : u ≤ 1)
    (paid : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ u)
    (fraction : {s : ℝ // 0 < s})
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (o : «ι» → CriticalEmbedding.E n) (mesh : {s : ℝ // 0 < s}) (index : Cut → Fin n → ℤ)
    (unique : Injective (fun c ↦ (G.origin c, index c)))
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh
      (G.origin c) (index c))
    (mask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh
      (G.origin c) (index c))
    (size : (mesh : ℝ) ≤ 1)
    (zero : (cost.mean 0).loss = 0)
    (initial : cost.primary.loss = cost.primaryCount.loss +
      ((quarticFeedbackOrder m₀ (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0))
    (reserve : ((8 * (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤
      (cost.mean 1).loss)
    (fixed growth : ℝ≥0)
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
    let tauₛ := (parOf cost).β + (parOf cost).η
    let bookOf := fun K : NativeGridSeedCosts ↦
      prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) countₛ
    let ratesAtₛ := prepaidGridRates (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := q) (M := M)
      j β basis r m₀ depthₛ ratesₛ (pricesOf cost) countₛ (parOf cost)
    let earlyₛ := earlyMixedWeightPrices (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas windowsₛ
      m₀ depthₛ ratesₛ ratesAtₛ cost.primaryCount.coefficient
    let fineₛ := blockExponent r + 2 * (parOf cost).β
    let v : {s : ℝ // 0 < s} :=
      ⟨Real.sqrt (site.amplitude ^ fineₛ), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let sourceₛ := ((bookOf cost).1 t.castSucc).positiveRate
    let singleCount := historyFineCellRate «ι» n (pricesOf cost).primaryCount
    let rate := historyFineSingleRate sourceₛ grade₀ fixed growth
    let extra := (pricesOf cost).chart t * (singleCount.times rate).coefficient
    let raised := historyFineReturnBook cost t extra
    let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    let velocity := fun (Y : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (l : Fin 3) ↦ ∀ a z, z ∈ site.obs a →
      live.observedVelocityWindow Y a orderₛ v ((bookOf cost).2 l) tauₛ l.val z
    (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) * tauₛ →
    (∑ a, ((earlyₛ a).1 ^ 2 + (earlyₛ a).2 ^ 2)) ≤ cap →
    site.exponent = fineₛ →
    site.amplitude ≤ pricedGridAmplitudeCap (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas windowsₛ
      r m₀ rawRates cost fraction →
    Real.sqrt (site.amplitude ^ fineₛ) ≤ mesh →
    ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → ((ℕ ⊕ ℕ) →₀ ℤ) → MixedIntegerWord (ℕ ⊕ ℕ) «ι» S (CriticalEmbedding.E n) n q,
      ∀ a, keep a →
        let W := mixedGridWord live G.labels G.origin geometry a
        let maskAt := fun y : CriticalEmbedding.E n ↦
          G.partition (mixedGridCell G.labels a) ((live.chart (G.origin (mixedGridCell G.labels a))).symm y)
        (ratesₛ t.castSucc).words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude orderₛ ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧ G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = fineₛ ∧ site.amplitude ^ (parOf cost).detLoss ≤ (cost.buffered.det t.castSucc : ℝ) * W.determinant ∧
        W.samples = G.body (mixedGridCell G.labels a)) →
    velocity U 0 → (1 ≤ t.castSucc.val → velocity V 1) → (2 ≤ t.castSucc.val → velocity Z 2) →
    (∀ b z, z ∈ site.obs b →
      ∃ (active : Finset (Fin G.count)) (cnt : ℕ) (V₀ E₀ : ℝ),
        (∀ a ∈ active, (mixedGridLabel G.labels a).support.card ≤ 1) ∧
        active.card ≤ cnt ∧
        (∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
          a ∉ active → (site.chart b).symm z ∉ (sols a ha).W) ∧
        (∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1), a ∈ active →
          (Real.sqrt site.amplitude) ^ (t.castSucc.succ.val + 1) * (sols a ha).valFee ≤ V₀ ∧
          (Real.sqrt site.amplitude) ^ (t.castSucc.succ.val + 1) * (sols a ha).errFee ≤ E₀) ∧
        0 ≤ V₀ ∧ 0 ≤ E₀ ∧
        (cnt : ℝ) * V₀ ≤
          site.amplitude ^ (((t.castSucc.succ.val : ℝ) + 1) / 2 - 1 / 40) *
            site.δ ^ (-3 * (t.castSucc.succ.val : ℝ) / 2) ∧
        (cnt : ℝ) * E₀ ≤ site.amplitude ^ (2 + 1 / 8 : ℝ)) →
    (∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
      let sol := sols a ha
      let c := mixedGridCell G.labels a
      let ob := G.origin c
      (sol.d : ℝ) ≤ (mesh : ℝ) ∧
      (∀ y ∈ (site.chart sol.owner).symm '' sol.domain,
        site.chart ob y ∈ closedBall (nativeGridCenter (o ob) mesh (index c))
          (materialGridRadius n mesh)) ∧
      (sol.u : ℝ) ^ 3 * (((sol.u : ℝ) + 2 * sol.cap) * sol.K) ≤
        sourceₛ.value site.amplitude site.δ tauₛ t.val *
          site.amplitude ^ (-(growth : ℝ) * tauₛ) * (fixed : ℝ)) →
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut,
      let B := historyFineReturnStage j β basis r m₀ rawRates cost site phase wave t extra A
      A.spectrum = G ∧ A.mean = mean ∧ A.output.hasLetterOrder (t.castSucc.val + 2) ∧
      parOf raised = parOf cost ∧
      (∀ a, a < t.succ → (bookOf raised).2 a = (bookOf cost).2 a) ∧
      (B.spectrum = G ∧ B.output = A.output ∧
        B.mean.value = A.mean.value ∧ B.mean.error = A.mean.error) ∧
      (∀ k : Fin 3, t.castSucc < k → ∀ b z, z ∈ site.obs b →
        live.observedVelocityWindow B.output b (quarticFeedbackSourceOrder m₀ depthₛ k)
          ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * (parOf raised).β)),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          ((bookOf raised).2 t.succ) ((parOf raised).β + (parOf raised).η) (t.val + 1) z) := by
  intro live depthₛ grade₀ orderₛ ratesₛ windowsₛ pricesOf countₛ parOf tauₛ bookOf
    ratesAtₛ earlyₛ fineₛ v sourceₛ singleCount rate extra raised keep velocity
    loss fits width small fitsFine evidence pa pb pc hbudgets hreceipts
  let harm := assembledHarmonicData j site phase wave G grade₀ sols
  let p := assembledHarmonicModes j site phase wave G grade₀ sols
  have hpack := assembled_harmonic_single_and_receipts j site phase wave G grade₀ sols
  have hsingle : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a) :=
    fun a ha ↦ ⟨(hpack a ha).1, (hpack a ha).2.1⟩
  have hone : quarticModeBill live t.castSucc.succ grade₀ harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) :=
    assembled_harmonic_mode_bill j site phase wave G grade₀ sols hbudgets
  refine history_complete_split_and_propagate (q := q) j β basis site phase wave G r m₀ rawRates cost
    mean move last harm p hsingle hone cover rooms many hu paid fraction overlap o mesh index unique
    body mask size zero initial reserve fixed growth growthBound
    loss fits width small fitsFine evidence pa pb pc ?_
  intro a ha
  let sol := sols a ha
  obtain ⟨hd_mesh, hball, hprice⟩ := hreceipts a ha
  obtain ⟨_, _, _, _, hsuppSample, hv1, hv2⟩ := hpack a ha
  refine ⟨sol.owner, sol.domain, sol.sample, sol.d, sol.k,
    (((sol.u : ℝ) + 2 * sol.cap) * sol.K),
    sol.hk_pos, sol.hk_le, hd_mesh, sol.hdelta, sol.hDopen, sol.hDsub,
    sol.hDO.trans sol.hOtarget, sol.hDwin, hball, hsuppSample, ?_⟩
  intro u' hu'
  have huEq : u' = sol.u := Subtype.ext (hu'.trans sol.hu_eq.symm)
  subst huEq
  exact ⟨hv1, hv2, hprice⟩

end EndToEndSplitPropagate

end CriticalEmbedding.Feedback.NeonHarmonicModeSolver
