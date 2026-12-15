import CriticalEmbedding.Feedback.Neon2PhaseDecoupledClosure
import CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve
import CriticalEmbedding.Feedback.Neon2TwoScaleCarrierBridge
import CriticalEmbedding.Feedback.Neon2RootAnalyticEntrance

/-!
# Driven Regime-B Phase-Decoupled Two-Tier Closure, W1↔W2 Alignment & Box-Free Root Wiring

Upgrades `Neon2PhaseDecoupledClosure` on four concrete fronts without duplicating or weakening
any existing interface:

1. **Factor-3 Pre-State Entry Limit (`exists_driven_twoTier_entry_limit`)**:
   Scales `exists_twoTier_atomic_entry_limit` by `(1 / 3 : ℝ) ^ (80 : ℝ)` so that ALL three stages
   (`0, 1, 2`) satisfy `3 * M_i * h ^ (1 / 80) ≤ 1` (and hence `2 * M_i * h ^ (1 / 80) ≤ 1`) with
   **ZERO change** to `twoTierSampling`, `K₁p`, `mid₁p`, or `K₂f`. This single pre-state limit
   simultaneously funds W3 Round 3 (`UnscaledDrivenOwnerSolve`, factor `2`) AND W3 Round 4
   (`RawDrivenOwnerSolve`, factor `3`).
2. **Exact W1↔W2 Alignment & Zero-Circularity Empty-Right-Band Helper**:
   - Proves on the SAME commit that W1's `mergeLeftRightPhases (historyPad fL 0) (historyPad fR 0)`
     and `mergeLeftRightWaves (historyPad wL 1) (historyPad wR 1)` are **definitionally equal** to
     W2's `twoScalePad fL fR 0` and `twoScalePad wL wR 1` (`mergeLeftRightPhases_historyPad_eq_twoScalePad`,
     `mergeLeftRightWaves_historyPad_eq_twoScalePad`), and that `relabelToRight (PhysicalBand.total family s)`
     equals `Neon2RoomToPrimary.totalRight family s`.
   - Defines `emptyPhysicalBand` and `emptyRightBandCover` (`count = 0`) so W2's
     `twoScale_visible_carrier_all_four_stages` immediately supplies Stage-0 and Stage-1
     `MaterialGridCarrierSource` BEFORE Stage 2 builds the real right-register `(familyR, sR, coverP₀)`!
3. **Unified `DrivenSingleLetterStage` & Regime-B `UnscaledDrivenOwnerSolve` Closure**:
   - Replaces Regime A `SingleLetterOwnerSolve` throughout the two-tier assembly with
     `DrivenSingleLetterStage` / `DrivenSingleLetterReceiptStage`, instantiated directly from W3's
     verified PASS Regime B `UnscaledDrivenOwnerSolve` (`unscaled_driven_harmonic_complete_split_package`
     & `unscaled_driven_harmonic_receipts`).
   - Eliminates `(box, enough)` unconditionally via `Neon2RootAnalyticEntrance.exists_physicalGrid_box`.
   - Wires W2's `twoScale_visible_carrier_all_four_stages` directly into
     `physicalQuarticPacketSolve_of_twoScale_carrier_and_unscaled_driven_twoTier`.
4. **Direct Analytic Root Reduction (`prescribedMetricTarget_of_unscaled_driven_twoTier`)**:
   Wires straight into `Neon2RootAnalyticEntrance.prescribedMetricTarget_of_measured_radial_analytic_packet_solve`,
   retaining full `PhysicalCorrectionOrderAt`, short-immersion, reachability, and divided-Hessian
   invariants with ZERO `(box, enough)` and ZERO Regime-A `SingleLetterOwnerSolve`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2DrivenPhaseClosure

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2SplitFourthTensor
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2UnifiedBudget
open CriticalEmbedding.Feedback.Neon2TwoScaleCrossResponse
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2UnifiedFourthClosure
open CriticalEmbedding.Feedback.Neon2MeasuredRootEntrance
open CriticalEmbedding.Feedback.Neon2RootAnalyticEntrance
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic
open CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve
open CriticalEmbedding.Feedback.Neon2TwoTierAtomicClosure
open CriticalEmbedding.Feedback.Neon2PhaseDecoupledClosure
open CriticalEmbedding.Feedback.Neon2PrimarySplitGlue

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev dpcMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev dpcMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev dpcMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] dpcMapNorm dpcMapSeminorm dpcMapSpace

private abbrev dpcMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev dpcMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := dpcMapNorm A B
  infer_instance

attribute [local instance 2300] dpcMapOpNorm dpcMapTopology

private abbrev dpcLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E q)

attribute [local instance 2450] dpcLinearSeminorm

private abbrev dpcSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] dpcSecondSeminorm

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Factor-3 Pre-State Entry Limit & Exact W1↔W2 Alignment -/

section AlignmentAndEntryLimit

/-- **Exact W1↔W2 Phase Alignment**: W1's `mergeLeftRightPhases (historyPad fL 0) (historyPad fR 0)`
is definitionally equal to W2's `twoScalePad fL fR 0`. -/
theorem mergeLeftRightPhases_historyPad_eq_twoScalePad {M : Type*} {N₁ N₂ : ℕ}
    (fL : Fin N₁ → M → ℝ) (fR : Fin N₂ → M → ℝ) :
    Neon2RoomToPrimary.mergeLeftRightPhases (historyPad fL (0 : M → ℝ)) (historyPad fR (0 : M → ℝ)) =
      Neon2TwoScaleCarrier.twoScalePad fL fR (0 : M → ℝ) := by
  funext a
  cases a <;> rfl

/-- **Exact W1↔W2 Wavelength Alignment**: W1's `mergeLeftRightWaves (historyPad wL 1) (historyPad wR 1)`
is definitionally equal to W2's `twoScalePad wL wR 1`. -/
theorem mergeLeftRightWaves_historyPad_eq_twoScalePad {N₁ N₂ : ℕ}
    (wL : Fin N₁ → ℝ) (wR : Fin N₂ → ℝ) :
    Neon2RoomToPrimary.mergeLeftRightWaves (historyPad wL (1 : ℝ)) (historyPad wR (1 : ℝ)) =
      Neon2TwoScaleCarrier.twoScalePad wL wR (1 : ℝ) := by
  funext a
  cases a <;> rfl

/-- **Exact W1↔W2 Right-Weight Alignment**: W2's `relabelToRight (PhysicalBand.total family s)`
equals W1's `Neon2RoomToPrimary.totalRight family s`. -/
theorem relabelToRight_total_eq_totalRight {n : ℕ} {M I : Type*} [Fintype I]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    (family : I → PhysicalBand n M) (s : I → ℝ) :
    relabelToRight (PhysicalBand.total family s) = Neon2RoomToPrimary.totalRight family s := by
  rfl

/-- Empty `PhysicalBand` (`count = 0`, `normals = 0`) used to instantiate the Stage-0/1 left-only
part of `twoScale_visible_carrier_all_four_stages` before Stage 2 constructs the real right band. -/
def emptyPhysicalBand (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] : PhysicalBand n M where
  count := 0
  primary := ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩
  wavelength := Fin.elim0
  normals := 0
  field := Fin.elim0

theorem emptyRightBand_card_zero {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    (levelsR : ℕ) :
    Fintype.card (PhysicalBand.Label (fun _ : Fin levelsR => emptyPhysicalBand n M)) = 0 := by
  haveI : IsEmpty (PhysicalBand.Label (fun _ : Fin levelsR => emptyPhysicalBand n M)) :=
    ⟨fun ⟨_, j⟩ => j.elim0⟩
  exact Fintype.card_eq_zero

/-- Trivial `MixedPrimaryCover` of the empty right-register band (`count = 0`). -/
def emptyRightBandCover {n levelsR : ℕ} {«ι» M : Type*} [Fintype «ι»]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    (live : MixedPhysicalSite Reg «ι» n M) :
    MixedPrimaryCover live
      (relabelToRight (PhysicalBand.total (fun _ : Fin levelsR => emptyPhysicalBand n M) (fun _ => 0))) := by
  have h0 :
      (relabelToRight (PhysicalBand.total (fun _ : Fin levelsR => emptyPhysicalBand n M) (fun _ => 0))).weight.count = 0 :=
    emptyRightBand_card_zero (n := n) (M := M) levelsR
  let elim : ∀ {α : Sort*},
      Fin (relabelToRight (PhysicalBand.total (fun _ : Fin levelsR => emptyPhysicalBand n M) (fun _ => 0))).weight.count → α :=
    fun a => absurd (h0 ▸ a.isLt) (Nat.not_lt_zero _)
  refine
    { source := fun a => elim a
      body := fun a => elim a
      primary := fun a => elim a
      closed := fun a => elim a
      realBody := fun a => elim a
      imagBody := fun a => elim a
      label := fun a => elim a
      countRate := 0
      loss := 0
      count := fun b z _ => ?_ }
  have hempty :
      activeIntegerPacketModes live.chart (fun a => elim a) (fun a => elim a) b z = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a _
    exact elim a
  simp [hempty]

/-- **Factor-3 Pre-State Driven Entry Limit**:
Multiplies `exists_twoTier_atomic_entry_limit` by `(1 / 3 : ℝ) ^ (80 : ℝ)` with ZERO change to
`twoTierSampling`, `K₁p`, `mid₁p`, or `K₂f`. Funds BOTH:
- W3 Round 3 Regime B (`2 * M_i * h ^ (1 / 80) ≤ 1`), AND
- W3 Round 4 Raw Regime (`3 * M_i * h ^ (1 / 80) ≤ 1`),
alongside `exists_twoTier_full_entry_limit` and all three error gates! -/
theorem exists_driven_twoTier_entry_limit
    {«ι» M : Type*} {S : Type} {n q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (cost₁ : NativeGridSeedCosts) (C_P C_M E₀ freq K_slow C_err : ℝ≥0)
    (γ_err : ℝ) (hγ : 2 ≤ γ_err) (fraction : Pos) :
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let fixed₀ := prestateHarmonicFixed n r m₀ 0 freq K_slow
    let fixed₁ := prestateHarmonicFixed n r m₀ 1 freq K_slow
    let singleCount₀ := historyFineCellRate «ι» n (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ prestateDrivenGrowth
    let extra₀ := (pricesOf cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let singleCount₁ := historyFineCellRate «ι» n (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ prestateDrivenGrowth
    let extra₁ := (pricesOf middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
    let K₁p := twoTierCost₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂f := twoTierCost₂Final (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let fullLim : Pos := (exists_twoTier_full_entry_limit (q := q) j β basis atlas win r m₀ rawRates
      kernels cost₁ extra₀ extra₁ C_P fraction C_M E₀).choose
    let transAt := fun i : Fin 3 =>
      atlas.integerPacketTransitionCost win.window win.closed win.inside (quarticFeedbackBase m₀ depthₛ i)
    let cntRate := historyFineCellRate «ι» n (pricesOf cost₁).primaryCount
    ∃ limit : Pos,
      (limit : ℝ) ≤ (fullLim : ℝ) ∧
      (limit : ℝ) ≤ 1 ∧
      (∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
        -- Stage 0 (`K₁p`) factor-3 movement & error gates
        (3 * (cntRate.coefficient : ℝ) *
          (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthₛ 0) (transAt 0) freq * (K_slow : ℝ)) *
          (((bookOf K₁p).1 0).positiveRate.coefficient : ℝ)) * h ^ (1 / 80 : ℝ) ≤ 1 ∧
        ((cntRate.coefficient : ℝ) *
          forcingTransitionPrice (transAt 0) (quarticFeedbackBase m₀ depthₛ 0) * (C_err : ℝ)) *
          h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1 ∧
        -- Stage 1 (`mid₁p`) factor-3 movement & error gates
        (3 * (cntRate.coefficient : ℝ) *
          (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthₛ 1) (transAt 1) freq * (K_slow : ℝ)) *
          (((bookOf mid₁p).1 1).positiveRate.coefficient : ℝ)) * h ^ (1 / 80 : ℝ) ≤ 1 ∧
        ((cntRate.coefficient : ℝ) *
          forcingTransitionPrice (transAt 1) (quarticFeedbackBase m₀ depthₛ 1) * (C_err : ℝ)) *
          h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1 ∧
        -- Stage 2 (`K₂f`) factor-3 movement & error gates
        (3 * (cntRate.coefficient : ℝ) *
          (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthₛ 2) (transAt 2) freq * (K_slow : ℝ)) *
          (((bookOf K₂f).1 2).positiveRate.coefficient : ℝ)) * h ^ (1 / 80 : ℝ) ≤ 1 ∧
        ((cntRate.coefficient : ℝ) *
          forcingTransitionPrice (transAt 2) (quarticFeedbackBase m₀ depthₛ 2) * (C_err : ℝ)) *
          h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1) := by
  intro depthₛ ratesₛ cutsₛ pricesOf bookOf fixed₀ fixed₁ singleCount₀ src₀ rate₀ extra₀
    middle₁ singleCount₁ src₁ rate₁ extra₁ K₁p mid₁p K₂f samp fullLim transAt cntRate
  obtain ⟨lim0, hleFull0, hle10, hGates0⟩ :=
    exists_twoTier_atomic_entry_limit (q := q) j β basis atlas win r m₀ rawRates
      kernels cost₁ C_P C_M E₀ freq K_slow C_err γ_err hγ fraction
  let scale3 : ℝ := (1 / 3 : ℝ) ^ (80 : ℝ)
  have hscale3Pos : 0 < scale3 := by positivity
  have hscale3Le1 : scale3 ≤ 1 :=
    Real.rpow_le_one (by positivity) (by norm_num) (by norm_num)
  let lim : Pos := ⟨scale3 * (lim0 : ℝ), mul_pos hscale3Pos lim0.property⟩
  have hlimLe0 : (lim : ℝ) ≤ (lim0 : ℝ) :=
    mul_le_of_le_one_left lim0.property.le hscale3Le1
  refine ⟨lim, hlimLe0.trans hleFull0, hlimLe0.trans hle10, ?_⟩
  intro h hp hle
  have hle0 : h ≤ (lim0 : ℝ) := hle.trans hlimLe0
  let h' : ℝ := (3 : ℝ) ^ (80 : ℝ) * h
  have hh'pos : 0 < h' := mul_pos (by positivity) hp
  have h3mul : (3 : ℝ) ^ (80 : ℝ) * scale3 = 1 := by
    dsimp only [scale3]
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    norm_num
  have hh'le : h' ≤ (lim0 : ℝ) := by
    calc
      h' = (3 : ℝ) ^ (80 : ℝ) * h := rfl
      _ ≤ (3 : ℝ) ^ (80 : ℝ) * (scale3 * (lim0 : ℝ)) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((3 : ℝ) ^ (80 : ℝ) * scale3) * (lim0 : ℝ) := by ring
      _ = (lim0 : ℝ) := by rw [h3mul, one_mul]
  have hrpow : h' ^ (1 / 80 : ℝ) = 3 * h ^ (1 / 80 : ℝ) := by
    dsimp only [h']
    rw [Real.mul_rpow (by positivity) hp.le, ← Real.rpow_mul (by positivity)]
    norm_num
  obtain ⟨hmov0', _, hmov1', _, hmov2', _⟩ := hGates0 h' hh'pos hh'le
  obtain ⟨_, herr0, _, herr1, _, herr2⟩ := hGates0 h hp hle0
  refine ⟨?_, herr0, ?_, herr1, ?_, herr2⟩
  · rw [hrpow] at hmov0'; linarith only [hmov0']
  · rw [hrpow] at hmov1'; linarith only [hmov1']
  · rw [hrpow] at hmov2'; linarith only [hmov2']

end AlignmentAndEntryLimit

/-! ## Section 2: Unified Single-Letter Stage Interface & Regime-B Instantiation -/

section DrivenSingleLetterInterface

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => CriticalEmbedding.E n
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- Output of any single-letter harmonic solver (Regime A `SingleLetterOwnerSolve`,
Regime B `UnscaledDrivenOwnerSolve`, or Round 4 `RawDrivenOwnerSolve`) at stage `i : Fin 3`. -/
structure DrivenSingleLetterStage {Cut : Type*} [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut) where
  harm : QuarticComponentData n «ι» G.count
  p : Fin G.count → QuarticModeField n M
  hsingle : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
    G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i) a (p a)
  hbill : quarticModeBill (site.withMaterialPhases phase wave) i.succ
    (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i) harm
    (fun a => (mixedGridLabel G.labels a).support.card ≤ 1)
  hloc : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
    tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ closure (localSourceSet site phase wave G a)

/-- Output of any single-letter harmonic solver at early stages `t : Fin 2` (`i = 0, 1`),
additionally supplying `HistoryHarmonicReceipts` with `(prestateHarmonicFixed ..., prestateDrivenGrowth)`. -/
structure DrivenSingleLetterReceiptStage {Cut : Type*} [Fintype Cut]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (K_actual : NativeGridSeedCosts)
    (origin : «ι» → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (freq K_slow : ℝ≥0) {U V Z : Weight} {t : Fin 2}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    extends DrivenSingleLetterStage site phase wave r m₀ G where
  hreceipt : ∀ (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U V Z t.castSucc Cut),
    A.spectrum = G →
    (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      ∃ b : Fin G.count, mixedGridCell A.spectrum.labels a = mixedGridCell G.labels b ∧
        mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels b ∧
        A.modes a = p b ∧ A.data.wavelength a = harm.wavelength b) →
    HistoryHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates K_actual A
      origin mesh cellIdx (prestateHarmonicFixed n r m₀ t freq K_slow) prestateDrivenGrowth

set_option linter.constructorNameAsVariable false in
/-- Direct Regime-B instantiation of `DrivenSingleLetterStage` (`i : Fin 3`) from W3's
`UnscaledDrivenOwnerSolve` and the factor-3 movement gate! -/
theorem drivenStage_of_unscaled_owner_solves
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K_actual : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual = samp)
    {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hrooms : roomPaletteBound site phase wave G cover)
    (origin : «ι» → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (hinj : Injective (fun c => (G.origin c, cellIdx c)))
    (hbody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
    (hmany : cover.countRate ≤ K_actual.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmovGate3 :
      let depthₛ := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depthₛ i
      let prices := K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let src := ((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
        (fun t => (rawRates t).buffered) prices (nativeGridCountRate «ι» n)).1 i).positiveRate
      let cntRate := historyFineCellRate «ι» n prices.primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      (3 * (cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herrGate :
      let depthₛ := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depthₛ i
      let prices := K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let cntRate := historyFineCellRate «ι» n prices.primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1)
    (solves : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      UnscaledDrivenOwnerSolve (q := q) j β basis site phase wave G r m₀ rawRates K_actual
        origin mesh cellIdx freq K_slow C_err γ_err a)
    (hroomLoc : ∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
      (solves a ha).room ⊆ closure (localSourceSet site phase wave G a)) :
    Nonempty (DrivenSingleLetterStage site phase wave r m₀ G) := by
  subst hparEq
  have hT0 : 0 ≤ site.transition (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i) :=
    zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside _).1
  have hCmov0 : 0 ≤ harmonicObservedMovementFactor
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i)
      (site.transition (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i)) freq * (K_slow : ℝ) :=
    mul_nonneg (harmonicObservedMovementFactor_nonneg _ hT0 freq) (NNReal.coe_nonneg K_slow)
  have hmovGate2 :
      let depthₛ := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depthₛ i
      let prices := K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let src := ((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
        (fun t => (rawRates t).buffered) prices (nativeGridCountRate «ι» n)).1 i).positiveRate
      let cntRate := historyFineCellRate «ι» n prices.primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      (2 * (cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1 := by
    refine le_trans ?_ hmovGate3
    have hpow0 : 0 ≤ site.amplitude ^ (1 / 80 : ℝ) := Real.rpow_nonneg site.positive.le _
    dsimp only at hmovGate3 ⊢
    nlinarith only [hCmov0, hpow0,
      NNReal.coe_nonneg (historyFineCellRate «ι» n (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount).coefficient,
      NNReal.coe_nonneg ((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ (nativeGridFeedbackDepth n r)
        (fun t => (rawRates t).buffered) (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
        (nativeGridCountRate «ι» n)).1 i).positiveRate.coefficient]
  obtain ⟨harm, p, _, hsingle, hbill, _, _, hloc⟩ :=
    unscaled_driven_harmonic_complete_split_package (q := q) j β basis site phase wave G r m₀
      rawRates K_actual cover hrooms origin mesh cellIdx hinj hbody hmany hloss
      freq K_slow C_err γ_err hmovGate2 herrGate solves
  exact ⟨⟨harm, p, hsingle, hbill, hloc hroomLoc⟩⟩

set_option linter.constructorNameAsVariable false in
/-- Direct Regime-B instantiation of `DrivenSingleLetterReceiptStage` (`t : Fin 2`) from W3's
`UnscaledDrivenOwnerSolve` and the factor-3 movement gate! -/
theorem drivenReceiptStage_of_unscaled_owner_solves
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K_actual : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual = samp)
    {U V Z : Weight} {t : Fin 2}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hrooms : roomPaletteBound site phase wave G cover)
    (origin : «ι» → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (hinj : Injective (fun c => (G.origin c, cellIdx c)))
    (hbody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
    (hmany : cover.countRate ≤ K_actual.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmovGate3 :
      let depthₛ := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
      let prices := K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let src := ((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
        (fun k => (rawRates k).buffered) prices (nativeGridCountRate «ι» n)).1 t.castSucc).positiveRate
      let cntRate := historyFineCellRate «ι» n prices.primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      (3 * (cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herrGate :
      let depthₛ := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
      let prices := K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let cntRate := historyFineCellRate «ι» n prices.primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1)
    (solves : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      UnscaledDrivenOwnerSolve (q := q) j β basis site phase wave G r m₀ rawRates K_actual
        origin mesh cellIdx freq K_slow C_err γ_err a)
    (hroomLoc : ∀ a (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
      (solves a ha).room ⊆ closure (localSourceSet site phase wave G a)) :
    Nonempty (DrivenSingleLetterReceiptStage (q := q) j β basis site phase wave r m₀ rawRates K_actual
      origin mesh cellIdx freq K_slow G) := by
  subst hparEq
  have hT0 : 0 ≤ site.transition (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc) :=
    zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside _).1
  have hCmov0 : 0 ≤ harmonicObservedMovementFactor
      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc)
      (site.transition (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc)) freq * (K_slow : ℝ) :=
    mul_nonneg (harmonicObservedMovementFactor_nonneg _ hT0 freq) (NNReal.coe_nonneg K_slow)
  have hmovGate2 :
      let depthₛ := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
      let prices := K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let src := ((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
        (fun k => (rawRates k).buffered) prices (nativeGridCountRate «ι» n)).1 t.castSucc).positiveRate
      let cntRate := historyFineCellRate «ι» n prices.primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      (2 * (cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1 := by
    refine le_trans ?_ hmovGate3
    have hpow0 : 0 ≤ site.amplitude ^ (1 / 80 : ℝ) := Real.rpow_nonneg site.positive.le _
    dsimp only at hmovGate3 ⊢
    nlinarith only [hCmov0, hpow0,
      NNReal.coe_nonneg (historyFineCellRate «ι» n (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount).coefficient,
      NNReal.coe_nonneg ((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ (nativeGridFeedbackDepth n r)
        (fun k => (rawRates k).buffered) (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
        (nativeGridCountRate «ι» n)).1 t.castSucc).positiveRate.coefficient]
  obtain ⟨harm, p, hp, hsingle, hbill, _, _, hloc⟩ :=
    unscaled_driven_harmonic_complete_split_package (q := q) j β basis site phase wave G r m₀
      rawRates K_actual cover hrooms origin mesh cellIdx hinj hbody hmany hloss
      freq K_slow C_err γ_err hmovGate2 herrGate solves
  refine ⟨⟨⟨harm, p, hsingle, hbill, hloc hroomLoc⟩, fun A hsame hret => ?_⟩⟩
  exact unscaled_driven_harmonic_receipts (q := q) j β basis site phase wave r m₀ rawRates K_actual
    A G harm p hsame hret origin mesh cellIdx freq K_slow C_err γ_err solves hp

end DrivenSingleLetterInterface

/-! ## Section 3: Box-Free Driven Two-Tier Assembly & W2-Carrier Integration -/

section DrivenTwoTierAssembly

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

local notation "X" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Weight" => MixedPhysicalWeight Reg n M

private theorem dp_quarticWeightPrices_of_stage
    {Cut : Type*} [Fintype Cut]
    {site : MixedPhysicalSite Reg «ι» n M} {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {r m₀ m_exit : ℕ} (hm : m_exit ≤ m₀)
    {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {U V Z : Weight} {i : Fin 3}
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut) :
    ∀ a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices i.succ
        (mixedLowerForcing site.demand U.weight V.weight Z.weight i)
        A.output.weight site.reference (site.chart a) z m_exit
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5) := by
  obtain ⟨W, hW, hprice⟩ := QuarticComponentSolve.exists_weight A.solve
  have hWeq : W = A.output.weight := hW
  subst hWeq
  intro a z hz
  exact ⟨(hprice a z hz).some.lower_order hm⟩

set_option linter.constructorNameAsVariable false in
private lemma dp_blanks_of_carrier
    {Cut : Type*} [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r : ℕ) (rawRates : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    {i : Fin 3} (hstable : MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i)
    (cost : NativeGridSeedCosts) (par : PhysicalFeedbackParameters n r) (N : ℕ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    {U V Z : Weight}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (hcells : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hmasks : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hcollar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (hdetRadius : ∀ Δ : ℝ,
      site.amplitude ^ par.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant : ℝ) * Δ →
      materialGridRadius n mesh ≤
        (commonMaterialSpectralFraction
          (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdetCharge : 2 * fee ≤ (cost.det i : ℝ))
    {high : ℕ} (hOrder : N ≤ high)
    (hcarrier : ∀ c : Cut,
      let z := nativeGridCenter (origin (G.origin c)) mesh (idx c)
      closedBall z (materialGridRadius n mesh) ⊆ site.obs (G.origin c) →
      ∀ l ∈ G.labels c, 2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases phase wave)
        j β basis (rawRates i) (kernels i) high (G.origin c) l z (materialGridRadius n mesh)
        (blockExponent r + 2 * par.β) (materialCenterReserve site.amplitude par.detLoss fee))) :
    let live := site.withMaterialPhases phase wave
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
    ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
      let W := mixedGridWord live G.labels G.origin geometry a
      let maskAt := fun y : X => G.partition (mixedGridCell G.labels a)
        ((live.chart (G.origin (mixedGridCell G.labels a))).symm y)
      (rawRates i).buffered.words j β basis ({W.blank with seed := 1})
        (site.chart W.source) site.G site.slope site.amplitude N ∧
      W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
      G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
      (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
      W.exponent = blockExponent r + 2 * par.β ∧
      site.amplitude ^ par.detLoss ≤ (cost.buffered.det i : ℝ) * W.determinant ∧
      W.samples = G.body (mixedGridCell G.labels a) := by
  intro live keep
  have hwords := history_fine_words (q := q) G j β basis rawRates kernels cost par
    origin mesh idx hcells hmasks hcarry hcollar hdetRadius hOrder
  have hres := materialCenterReserve_spec site.positive site.small
    (show 0 ≤ par.detLoss from add_nonneg par.eta_pos.le
      (mul_nonneg (by positivity) par.beta_pos.le)) hfee
  have hfloor : site.amplitude ^ par.detLoss ≤
      (cost.det i : ℝ) * materialCenterReserve site.amplitude par.detLoss fee :=
    hres.2.2.1.le.trans (mul_le_mul_of_nonneg_right hdetCharge hres.1.le)
  have hraw := hwords (by
    intro a ha hseen
    have hsel : mixedGridLabel G.labels a ∈ G.labels (mixedGridCell G.labels a) :=
      (mixedGridIndex G.labels a).2.property
    refine ⟨materialCenterReserve site.amplitude par.detLoss fee, hres.2.1, hfloor, ?_⟩
    exact hcarrier (mixedGridCell G.labels a) hseen (mixedGridLabel G.labels a) hsel ha)
  rcases hraw with hpure | ⟨shape, hshape⟩
  · exact Or.inl hpure
  · refine Or.inr ⟨shape, fun a ha => ?_⟩
    have hrow := hshape a ha
    refine ⟨?_, hrow.2⟩
    have h1 := hrow.1
    rw [hstable] at h1
    exact h1

set_option linter.constructorNameAsVariable false in
private theorem dp_stage0_split
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K_actual : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual = samp)
    {U : Weight}
    (G₀ : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
    (mean₀ : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K_actual U U U 0)
    (hmove : (K_actual.meanMovement 0 : ℝ) ≤ 3) (herr : (K_actual.meanError 0 : ℝ) ≤ 3)
    (pkg₀ : DrivenSingleLetterStage site phase wave r m₀ G₀)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hrooms : roomPaletteBound site phase wave G₀ cover)
    (hmany : cover.countRate ≤ K_actual.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * (samp.β + samp.η))
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hQuote : historyFineWeightQuote (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual fraction)
    (hoverlap : ∀ x, (G₀.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (hcells : ∀ c, G₀.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G₀.origin c) (idx c))
    (hmasks : ∀ c, (G₀.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G₀.origin c) (idx c))
    (hmeshSize : (mesh : ℝ) ≤ 1)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (mesh : ℝ))
    (hblanks :
      let live := site.withMaterialPhases phase wave
      let keep := fun a : Fin G₀.count => 2 ≤ (mixedGridLabel G₀.labels a).support.card
      (∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
        let W := mixedGridWord live G₀.labels G₀.origin geometry a
        let maskAt := fun y : X => G₀.partition (mixedGridCell G₀.labels a)
          ((live.chart (G₀.origin (mixedGridCell G₀.labels a))).symm y)
        (rawRates 0).buffered.words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude
          (quarticFeedbackSourceOrder m₀ (nativeGridFeedbackDepth n r) 0) ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
        G₀.body (mixedGridCell G₀.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = blockExponent r + 2 * samp.β ∧
        site.amplitude ^ samp.detLoss ≤ (K_actual.buffered.det 0 : ℝ) * W.determinant ∧
        W.samples = G₀.body (mixedGridCell G₀.labels a)) :
    let depthₛ := nativeGridFeedbackDepth n r
    let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
      (fun t => (rawRates t).buffered)
      (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
      (nativeGridCountRate «ι» n)
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let live := site.withMaterialPhases phase wave
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₀ meshFine (book.2 0) (samp.β + samp.η) 0 z) →
    ∃ A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U U U 0 Cut,
      A₀.spectrum = G₀ ∧
      live.uses A₀.output (live.forcing U U U 0) ∧
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K_actual A₀ ∧
      (∀ a : Fin A₀.spectrum.count, (mixedGridLabel A₀.spectrum.labels a).support.card ≤ 1 →
        ∃ b : Fin G₀.count, mixedGridCell A₀.spectrum.labels a = mixedGridCell G₀.labels b ∧
          mixedGridLabel A₀.spectrum.labels a = mixedGridLabel G₀.labels b ∧
          A₀.modes a = pkg₀.p b ∧ A₀.data.wavelength a = pkg₀.harm.wavelength b) := by
  subst hparEq
  intro depthₛ order₀ book meshFine live hvelU₀
  obtain ⟨A₀, hspec, _, _, _, huses, _, hret, hfine⟩ :=
    history_complete_split (q := q) j β basis site phase wave G₀ r m₀ rawRates K_actual
      mean₀ hmove herr pkg₀.harm pkg₀.p pkg₀.hsingle pkg₀.hbill cover (Or.inr hrooms) hmany hloss
      (cap := cap) (u := 1) le_rfl hGate hQuote hwidth fraction hsmall hoverlap
      origin mesh idx hcells hmasks hmeshSize hfitsFine hblanks
      hvelU₀ (fun h => by omega) (fun h => by omega)
  exact ⟨A₀, hspec, huses pkg₀.hloc, hfine, hret⟩

set_option linter.constructorNameAsVariable false in
private theorem dp_stage0_vel_at
    {Cut₀ : Type*} [DecidableEq Cut₀] [Fintype Cut₀]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K_actual K_unpad : NativeGridSeedCosts)
    (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual = samp)
    (hsrc0Eq :
      (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ (nativeGridFeedbackDepth n r)
        (fun t => (rawRates t).buffered)
        (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
        (nativeGridCountRate «ι» n)).1 0 =
      (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ (nativeGridFeedbackDepth n r)
        (fun t => (rawRates t).buffered)
        (K_unpad.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
        (nativeGridCountRate «ι» n)).1 0)
    (hpcEq : K_actual.primaryCount = K_unpad.primaryCount)
    (hchP : (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).chart 0 =
      (K_unpad.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).chart 0)
    (hzeroA : (K_actual.mean 0).loss = 0)
    (hinitA : K_actual.primary.loss = K_actual.primaryCount.loss +
      ((quarticFeedbackOrder m₀ (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0))
    (hresA : ((8 * (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤ (K_actual.mean 1).loss)
    (fixed₀ growth₀ : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ≥0))
    (hbook1Eq :
      let depthₛ := nativeGridFeedbackDepth n r
      let pricesOf := fun K : NativeGridSeedCosts =>
        K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let bookOf := fun K : NativeGridSeedCosts =>
        prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
          (fun t => (rawRates t).buffered) (pricesOf K) (nativeGridCountRate «ι» n)
      let singleCount₀ := historyFineCellRate «ι» n (pricesOf K_unpad).primaryCount
      let src₀ := ((bookOf K_unpad).1 0).positiveRate
      let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀
      let extra₀ := (pricesOf K_unpad).chart 0 * (singleCount₀.times rate₀).coefficient
      (bookOf (historyFineReturnBook K_actual 0 extra₀)).2 1 =
        (bookOf (historyFineReturnBook K_unpad 0 extra₀)).2 1)
    {U : Weight}
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U U U 0 Cut₀)
    (hfine₀ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K_actual A₀)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hrooms₀ : roomPaletteBound site phase wave A₀.spectrum cover)
    (hov₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (hmany : cover.countRate ≤ K_unpad.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (K_unpad.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (origin : «ι» → X) (mesh : Pos) (idx₀ : Cut₀ → Fin n → ℤ)
    (hinj₀ : Injective (fun c => (A₀.spectrum.origin c, idx₀ c)))
    (hbody₀ : ∀ c, A₀.spectrum.body c = site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c))
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (hharm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave r m₀ rawRates
      K_actual A₀ origin mesh idx₀ fixed₀ growth₀)
    (k : Fin 3) (hk : 0 < k.val) :
    let depthₛ := nativeGridFeedbackDepth n r
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
        (fun t => (rawRates t).buffered) (pricesOf K) (nativeGridCountRate «ι» n)
    let singleCount₀ := historyFineCellRate «ι» n (pricesOf K_unpad).primaryCount
    let src₀ := ((bookOf K_unpad).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀
    let extra₀ := (pricesOf K_unpad).chart 0 * (singleCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook K_unpad 0 extra₀
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ a z, z ∈ site.obs a →
      (site.withMaterialPhases phase wave).observedVelocityWindow A₀.output a
        (quarticFeedbackSourceOrder m₀ depthₛ k) meshFine ((bookOf middle₁).2 1) (samp.β + samp.η) 1 z := by
  subst hparEq
  intro depthₛ pricesOf bookOf singleCount₀ src₀ rate₀ extra₀ middle₁ meshFine a z hz
  have hpcP : (pricesOf K_actual).primaryCount = (pricesOf K_unpad).primaryCount := by
    change K_actual.primaryCount = K_unpad.primaryCount; exact hpcEq
  have hread₀ := history_fine_return_read (q := q) (t := (0 : Fin 2)) j β basis site phase wave
    r m₀ rawRates K_actual A₀ hfine₀ cover hrooms₀ hov₀
    (by change cover.countRate ≤ K_actual.primaryCount.coefficient; rw [hpcEq]; exact hmany)
    (by change (cover.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * _; rw [hpcEq]; exact hloss)
    origin mesh idx₀ hinj₀ hbody₀ hwidth fixed₀ growth₀ hharm₀
  have hscA : historyFineCellRate «ι» n (pricesOf K_actual).primaryCount = singleCount₀ := by
    dsimp only [singleCount₀]; rw [hpcP]
  have hsrcPos : ((bookOf K_actual).1 0).positiveRate = src₀ := by
    dsimp only [src₀]; rw [hsrc0Eq]
  have hrtA : historyFineSingleRate ((bookOf K_actual).1 0).positiveRate
      (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀ = rate₀ := by
    dsimp only [rate₀]; rw [hsrcPos]
  have hbookUp₀ := history_fine_return_book (q := q) j β basis site.atlas
    ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual 0 singleCount₀ rate₀
  have hloss₀ : (singleCount₀.times rate₀).loss ≤
      max (K_actual.mean 0).loss
        (mixedActiveSeedRate 2 (pricesOf K_actual).primaryCount (ForcingSeedRate.fixed (nativeGridCountRate «ι» n))
          (((bookOf K_actual).1 0).positiveRate.times
            (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (rawRates 0).buffered
              (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesOf K_actual).det 0)).2)).loss := by
    have hraw₀ := history_fine_return_loss (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual
      hzeroA hinitA hresA 0 (s := 2 * depthₛ + 2) le_rfl
    have hcnt : singleCount₀.loss = (pricesOf K_actual).primaryCount.loss := by
      rw [← hscA]; change 0 + (pricesOf K_actual).primaryCount.loss = _; exact zero_add _
    have hrt : rate₀.loss = ((bookOf K_actual).1 0).positiveRate.loss + growth₀ := by
      rw [← hrtA]; rfl
    have hprod : (singleCount₀.times rate₀).loss =
        (pricesOf K_actual).primaryCount.loss + (((bookOf K_actual).1 0).positiveRate.loss + growth₀) := by
      change singleCount₀.loss + rate₀.loss = _; rw [hcnt, hrt]
    rw [hprod]
    exact (add_le_add le_rfl (add_le_add le_rfl hgrowth₀)).trans hraw₀
  have hfeeActual :
      (bookOf (historyFineReturnBook K_actual 0 extra₀)).2 1 =
      (K_actual.mean 0).plus ((ForcingSeedRate.fixed ((pricesOf K_actual).chart 0)).times
        ((singleCount₀.times rate₀).plus
          (mixedActiveSeedRate 2 (pricesOf K_actual).primaryCount (ForcingSeedRate.fixed (nativeGridCountRate «ι» n))
            (((bookOf K_actual).1 0).positiveRate.times
              (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (rawRates 0).buffered
                (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesOf K_actual).det 0)).2)))) := by
    have h := hbookUp₀.2.2.2 hloss₀
    rwa [hchP] at h
  have hfeeSame : (bookOf middle₁).2 1 =
      (K_actual.mean 0).plus ((ForcingSeedRate.fixed ((pricesOf K_actual).chart 0)).times
        (((historyFineCellRate «ι» n (pricesOf K_actual).primaryCount).times
          (historyFineSingleRate ((bookOf K_actual).1 0).positiveRate
            (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀)).plus
          (mixedActiveSeedRate 2 (pricesOf K_actual).primaryCount (ForcingSeedRate.fixed (nativeGridCountRate «ι» n))
            (((bookOf K_actual).1 0).positiveRate.times
              (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (rawRates 0).buffered
                (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesOf K_actual).det 0)).2)))) := by
    rw [hscA, hrtA, ← hfeeActual]
    exact hbook1Eq.symm
  have hw := hread₀ k hk a z hz
  rw [hfeeSame]
  exact hw

set_option linter.constructorNameAsVariable false in
private theorem dp_stage1_split_zeroMean
    {Cut₀ Cut₁ : Type*} [DecidableEq Cut₀] [Fintype Cut₀] [DecidableEq Cut₁] [Fintype Cut₁]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K₀_actual K_actual : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual = samp)
    {U : Weight} (hzeroU : U.weight.mean = 0)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₀_actual U U U 0 Cut₀)
    (G₁ : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U A₀.output U 1 Cut₁)
    (hmove : (K_actual.meanMovement 1 : ℝ) ≤ 3) (herr : (K_actual.meanError 1 : ℝ) ≤ 3)
    (pkg₁ : DrivenSingleLetterStage site phase wave r m₀ G₁)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hrooms : roomPaletteBound site phase wave G₁ cover)
    (hmany : cover.countRate ≤ K_actual.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * (samp.β + samp.η))
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hQuote : historyFineWeightQuote (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual fraction)
    (hoverlap : ∀ x, (G₁.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut₁ → Fin n → ℤ)
    (hcells : ∀ c, G₁.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G₁.origin c) (idx c))
    (hmasks : ∀ c, (G₁.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G₁.origin c) (idx c))
    (hmeshSize : (mesh : ℝ) ≤ 1)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (mesh : ℝ))
    (hblanks :
      let live := site.withMaterialPhases phase wave
      let keep := fun a : Fin G₁.count => 2 ≤ (mixedGridLabel G₁.labels a).support.card
      (∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut₁ → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
        let W := mixedGridWord live G₁.labels G₁.origin geometry a
        let maskAt := fun y : X => G₁.partition (mixedGridCell G₁.labels a)
          ((live.chart (G₁.origin (mixedGridCell G₁.labels a))).symm y)
        (rawRates 1).buffered.words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude
          (quarticFeedbackSourceOrder m₀ (nativeGridFeedbackDepth n r) 1) ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
        G₁.body (mixedGridCell G₁.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = blockExponent r + 2 * samp.β ∧
        site.amplitude ^ samp.detLoss ≤ (K_actual.buffered.det 1 : ℝ) * W.determinant ∧
        W.samples = G₁.body (mixedGridCell G₁.labels a)) :
    let depthₛ := nativeGridFeedbackDepth n r
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
      (fun t => (rawRates t).buffered)
      (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
      (nativeGridCountRate «ι» n)
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let live := site.withMaterialPhases phase wave
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₁ meshFine (book.2 0) (samp.β + samp.η) 0 z) →
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow A₀.output a order₁ meshFine (book.2 1) (samp.β + samp.η) 1 z) →
    ∃ A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U A₀.output U 1 Cut₁,
      A₁.spectrum = G₁ ∧
      A₁.mean.count = 0 ∧
      live.uses A₁.output (live.forcing U A₀.output U 1) ∧
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K_actual A₁ ∧
      (∀ a : Fin A₁.spectrum.count, (mixedGridLabel A₁.spectrum.labels a).support.card ≤ 1 →
        ∃ b : Fin G₁.count, mixedGridCell A₁.spectrum.labels a = mixedGridCell G₁.labels b ∧
          mixedGridLabel A₁.spectrum.labels a = mixedGridLabel G₁.labels b ∧
          A₁.modes a = pkg₁.p b ∧ A₁.data.wavelength a = pkg₁.harm.wavelength b) := by
  subst hparEq
  intro depthₛ order₁ book meshFine live hvelU₁ hvelY₁
  have hselA₀ : ∀ a, ∃ (b : «ι») (alphabet : Finset Reg) (O : Set X),
      A₀.output.label a ∈ selectedReturnWordSet alphabet 2 O (live.forcing U U U 0 b) := by
    intro a
    have hsel : mixedGridLabel A₀.spectrum.labels a ∈
        A₀.spectrum.labels (mixedGridCell A₀.spectrum.labels a) :=
      (mixedGridIndex A₀.spectrum.labels a).2.property
    exact ⟨A₀.spectrum.origin (mixedGridCell A₀.spectrum.labels a),
      A₀.spectrum.palette (mixedGridCell A₀.spectrum.labels a),
      A₀.spectrum.body (mixedGridCell A₀.spectrum.labels a), hsel⟩
  let mean₁ : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K_actual U A₀.output U 1 :=
    selectedQuadratic_cubicMeanData (q := q) j β basis site phase wave r m₀ rawRates K_actual
      U A₀.output U cover hzeroU hselA₀
  obtain ⟨A₁, hspec, hmeanEq, _, _, huses, _, hret, hfine⟩ :=
    history_complete_split (q := q) j β basis site phase wave G₁ r m₀ rawRates K_actual
      mean₁ hmove herr pkg₁.harm pkg₁.p pkg₁.hsingle pkg₁.hbill cover (Or.inr hrooms) hmany hloss
      (cap := cap) (u := 1) le_rfl hGate hQuote hwidth fraction hsmall hoverlap
      origin mesh idx hcells hmasks hmeshSize hfitsFine hblanks
      hvelU₁ (fun _ => hvelY₁) (fun h => by omega)
  have hcnt : A₁.mean.count = 0 := by rw [hmeanEq]; rfl
  exact ⟨A₁, hspec, hcnt, huses pkg₁.hloc, hfine, hret⟩

set_option linter.constructorNameAsVariable false in
private theorem dp_stage2_split
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K_actual : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual = samp)
    {U V Z : Weight}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z 2 Cut)
    (mean₂ : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K_actual U V Z 2)
    (hmove : (K_actual.meanMovement 2 : ℝ) ≤ 3) (herr : (K_actual.meanError 2 : ℝ) ≤ 3)
    (pkg₂ : DrivenSingleLetterStage site phase wave r m₀ G)
    (coverXP : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hrooms : roomPaletteBound site phase wave G coverXP)
    (hmany : coverXP.countRate ≤ K_actual.primaryCount.coefficient)
    (hloss : (coverXP.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * (samp.β + samp.η))
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hQuote : historyFineWeightQuote (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K_actual fraction)
    (hoverlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (hcells : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hmasks : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hmeshSize : (mesh : ℝ) ≤ 1)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (mesh : ℝ))
    (hblanks :
      let live := site.withMaterialPhases phase wave
      let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
      (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
        let W := mixedGridWord live G.labels G.origin geometry a
        let maskAt := fun y : X => G.partition (mixedGridCell G.labels a)
          ((live.chart (G.origin (mixedGridCell G.labels a))).symm y)
        (rawRates 2).buffered.words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude
          (quarticFeedbackSourceOrder m₀ (nativeGridFeedbackDepth n r) 2) ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
        G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = blockExponent r + 2 * samp.β ∧
        site.amplitude ^ samp.detLoss ≤ (K_actual.buffered.det 2 : ℝ) * W.determinant ∧
        W.samples = G.body (mixedGridCell G.labels a)) :
    let depthₛ := nativeGridFeedbackDepth n r
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
      (fun t => (rawRates t).buffered)
      (K_actual.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
      (nativeGridCountRate «ι» n)
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := samp.β + samp.η
    let live := site.withMaterialPhases phase wave
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₂ meshFine (book.2 0) τ 0 z) →
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow V a order₂ meshFine (book.2 1) τ 1 z) →
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow Z a order₂ meshFine (book.2 2) τ 2 z) →
    Nonempty (RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U V Z 2 Cut) := by
  subst hparEq
  intro depthₛ order₂ book meshFine τ live hvelU hvelV hvelZ
  obtain ⟨A_U4, _⟩ :=
    history_complete_split (q := q) j β basis site phase wave G r m₀ rawRates K_actual
      mean₂ hmove herr pkg₂.harm pkg₂.p pkg₂.hsingle pkg₂.hbill coverXP (Or.inr hrooms)
      hmany hloss (cap := cap) (u := 1) le_rfl hGate hQuote hwidth fraction hsmall
      hoverlap origin mesh idx hcells hmasks hmeshSize hfitsFine hblanks
      hvelU (fun _ => hvelV) (fun _ => hvelZ)
  exact ⟨A_U4⟩

set_option linter.constructorNameAsVariable false in
/-- **Generic Solver-Agnostic Phase-Decoupled Two-Tier Closure (Box-Free!)**:
Works with ANY single-letter harmonic solver (`DrivenSingleLetterReceiptStage` at stages `0, 1`
and `DrivenSingleLetterStage` at stage `2`), eliminating `(box, enough)` unconditionally via
`exists_physicalGrid_box`! -/
theorem physicalQuarticPacketSolve_of_driven_twoTier
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (centers : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Target) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r m₀ : ℕ)
    (hm : (B.block (r + 1)).grade ≤ m₀)
    (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A Reg)
    (hcarry : ∀ a, tsupport (A.part a) ⊆ windows.geometry.window a)
    (hbook16 : 4 * (16 : ℝ) ≤ (B.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ (B.block r).comparisonPrice)
    (rawRates : Fin 3 → MixedInverseRates)
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable : ∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i)
    (C_prim C_cnt L_cnt C_mean0 C_P C_M freq K_slow C_err : ℝ≥0)
    (rawCost₀ : NativeGridSeedCosts)
    (γ_err : ℝ) (hγ : 2 ≤ γ_err)
    (fraction : Pos) {fee : ℝ} (hfee : 1 ≤ fee)
    (φ_L : Reg → M → ℝ) (tune_L : Reg → ℝ) :
    let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
    let depthₛ := nativeGridFeedbackDepth n r
    let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let win := windows.geometry
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices A win.window win.closed win.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let fixed₀ := prestateHarmonicFixed n r m₀ 0 freq K_slow
    let fixed₁ := prestateHarmonicFixed n r m₀ 1 freq K_slow
    let singleCount₀ := historyFineCellRate «ι» n (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ prestateDrivenGrowth
    let extra₀ := (pricesOf cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let singleCount₁ := historyFineCellRate «ι» n (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ prestateDrivenGrowth
    let extra₁ := (pricesOf middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
    let K₁p := twoTierCost₁Padded (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂f := twoTierCost₂Final (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let e := blockExponent r
    let fine := e + 2 * samp.β
    let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r samp p windows
    let live_L := site.withMaterialPhases φ_L tune_L
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let L_A := twoTierTightLoss (q := q) j β basis A win r m₀ rawRates cost₁
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let limit : Pos := (exists_driven_twoTier_entry_limit (q := q) j β basis A win r m₀ rawRates
      kernels cost₁ C_P C_M (rawCost₀.meanError 0) freq K_slow C_err γ_err hγ fraction).choose
    p.amplitude ≤ (limit : ℝ) →
    ∀ (origin : «ι» → X)
      (U : Weight) (coverU : MixedPrimaryCover live_L U),
      U.weight.mean = 0 →
      Neon2TwoScale.HasOnlyLeftLabels U →
      (∀ a, ∃ k, coverU.primary a = Sum.inl k) →
      (∀ a z, z ∈ site.obs a →
        Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z (B.block (r + 1)).grade
          (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) →
      (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₀ meshFine ((bookOf cost₁).2 0) τ 0 z) →
      ∀ (CU CP LU LP C L' : ℝ≥0),
        coverU.countRate ≤ C → coverU.loss ≤ L' →
        CU + CP ≤ C → LU ≤ L' → LP ≤ L' →
        C ≤ C_cnt →
        (L' : ℝ) ≤ (L_cnt : ℝ) * τ →
        -- Box-independent visible-room bound for Stage 0 (`U`):
        (∀ x : M, ∃ PU : Finset Reg,
          (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
          ∀ (o : «ι») (idx : Fin n → ℤ),
            x ∈ tsupport (physicalGridMask A site.center site.scale origin coarse o idx) →
            fourierCellPrimaryPalette live_L U coverU o
              (nativeGridPaletteWindow live_L origin coarse o idx) ⊆ PU) →
        MaterialGridMeanData (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p U U U 0 →
        (∀ (o : «ι») (idx : Fin n → ℤ),
          let z := nativeGridCenter (origin o) coarse idx
          let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
          let sec := nativeGridPaletteWindow live_L origin coarse o idx
          let pal := fourierCellPrimaryPalette live_L U coverU o sec
          closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
          ∀ l ∈ selectedReturnWordSet pal 2 mask (live_L.forcing U U U 0 o),
          2 ≤ l.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) live_L j β basis (rawRates 0) (kernels 0)
            order₀ o l z (materialGridRadius n coarse) fine
            (materialCenterReserve site.amplitude samp.detLoss fee))) →
        (∀ (box : Finset (Fin n → ℤ))
            (enough : ∀ a x, x ∈ tsupport (A.part a) →
              gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box),
          let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
          let G₀ := historyMixedSpectrum live_L origin coarse box enough U U U 0 coverU
            (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          let coverXP_L := enlargePrimaryCover live_L coverU C L' ‹coverU.countRate ≤ C› ‹coverU.loss ≤ L'›
          roomPaletteBound site φ_L tune_L G₀ coverXP_L →
          Nonempty (DrivenSingleLetterReceiptStage (q := q) (t := 0) j β basis site φ_L tune_L r m₀
            rawRates K₁p origin coarse (fun c : Cuts => c.val.2) freq K_slow G₀)) →
        (∀ (Y_w : Weight), Neon2TwoScale.HasOnlyLeftLabels Y_w →
          ∀ (husesY : live_L.uses Y_w (live_L.forcing U U U 0)),
          (∀ (o : «ι») (idx : Fin n → ℤ),
            let z := nativeGridCenter (origin o) coarse idx
            let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
            let sec := nativeGridPaletteWindow live_L origin coarse o idx
            let pal := fourierCellPrimaryPalette live_L U coverU o sec
            closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
            ∀ l ∈ selectedReturnWordSet pal 3 mask (live_L.forcing U Y_w U 1 o),
            2 ≤ l.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) live_L j β basis (rawRates 1) (kernels 1)
              order₁ o l z (materialGridRadius n coarse) fine
              (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
          (∀ (box : Finset (Fin n → ℤ))
              (enough : ∀ a x, x ∈ tsupport (A.part a) →
                gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box),
            let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
            let G₁ := historyMixedSpectrum live_L origin coarse box enough U Y_w U 1 coverU
              (fun _ => husesY) (fun h => absurd h (by decide))
            let coverXP_L := enlargePrimaryCover live_L coverU C L' ‹coverU.countRate ≤ C› ‹coverU.loss ≤ L'›
            roomPaletteBound site φ_L tune_L G₁ coverXP_L →
            Nonempty (DrivenSingleLetterReceiptStage (q := q) (t := 1) j β basis site φ_L tune_L r m₀
              rawRates mid₁p origin coarse (fun c : Cuts => c.val.2) freq K_slow G₁))) →
        (∀ (Y_w Z_w : Weight),
          Neon2TwoScale.HasOnlyLeftLabels Y_w → Neon2TwoScale.HasOnlyLeftLabels Z_w →
          ∀ (husesY : live_L.uses Y_w (live_L.forcing U U U 0))
            (husesZ : live_L.uses Z_w (live_L.forcing U Y_w U 1)),
          let T := mixedFourthZeroTensor live_L U Y_w Z_w
          PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ coarse 1 →
          PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ coarse 1 →
          PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ meshFine 1 →
          PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ meshFine 1 →
          ∃ (φ_R : Reg → M → ℝ) (tune_R : Reg → ℝ),
            let φ_both := Neon2RoomToPrimary.mergeLeftRightPhases φ_L φ_R
            let tune_both := Neon2RoomToPrimary.mergeLeftRightWaves tune_L tune_R
            let live_both := site.withMaterialPhases φ_both tune_both
            let coverU_both := cover_withMaterialPhases_transport site φ_L φ_both tune_L tune_both coverU
            ∃ (P₀ V₀ Z₀ : Weight) (coverP₀ : MixedPrimaryCover live_both P₀) (K_P0 L_P0 ε₀ : ℝ),
              0 ≤ K_P0 ∧ K_P0 ≤ 11 ∧ 0 ≤ L_P0 ∧ L_P0 ≤ 11 ∧ ε₀ ≤ 1 / 80 ∧
              P₀.weight.mean = 0 ∧
              (∀ l, ContMDiff IM IY ∞ (P₀.weight.imagField l)) ∧
              Neon2TwoScale.HasSomeRightLabel P₀ ∧
              (∀ b, ∃ j', coverP₀.primary b = Sum.inr j') ∧
              (∀ x : M, ∃ PP : Finset Reg,
                (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
                ∀ (o : «ι») (idx : Fin n → ℤ),
                  x ∈ tsupport (physicalGridMask A site.center site.scale origin coarse o idx) →
                  fourierCellPrimaryPalette live_both P₀ coverP₀ o
                    (nativeGridPaletteWindow live_both origin coarse o idx) ⊆ PP) ∧
              (∀ a z, z ∈ site.obs a →
                Nonempty (Stage0MarginPrices P₀.weight site.reference (site.chart a) z (B.block (r + 1)).grade
                  site.σ site.amplitude site.δ K_P0 L_P0 ε₀)) ∧
              (∀ a z, z ∈ site.obs a →
                live_both.observedVelocityWindow P₀ a order₁ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) ∧
              ∃ (mean₀ : MaterialGridMeanData (q := q) j β basis
                  ({ site with demand := (smulSymTensor A_tight⁻¹ T) })
                  φ_both tune_both r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0),
                (∀ a z, z ∈ live_both.obs a →
                  site.amplitude * mean₀.value a z ≤
                    (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) ∧
                let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
                let coverP := scalePrimaryCover live_both coverP₀ (Real.sqrt A_tight)
                (∀ (o : «ι») (idx : Fin n → ℤ),
                  let z := nativeGridCenter (origin o) coarse idx
                  let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
                  let sec := nativeGridPaletteWindow live_both origin coarse o idx
                  let pal := fourierCellPrimaryPalette live_both U coverU_both o sec ∪
                    fourierCellPrimaryPalette live_both P coverP o sec
                  closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                  ∀ l ∈ selectedReturnWordSet pal 3 mask (live_both.forcing U P U 1 o),
                  2 ≤ l.support.card →
                  Nonempty (MaterialGridCarrierSource (q := q) live_both j β basis (rawRates 1) (kernels 1)
                    order₁ o l z (materialGridRadius n coarse) fine
                    (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                ∀ (R : Weight) (husesR : live_both.uses R (live_both.forcing U P U 1)),
                  (∀ (o : «ι») (idx : Fin n → ℤ),
                    let z := nativeGridCenter (origin o) coarse idx
                    let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
                    let sec := nativeGridPaletteWindow live_both origin coarse o idx
                    let pal := fourierCellPrimaryPalette live_both U coverU_both o sec ∪
                      fourierCellPrimaryPalette live_both P coverP o sec
                    closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                    ∀ l ∈ selectedReturnWordSet pal 4 mask
                      (live_both.forcing U (appendMixedWeight Y_w P) (appendMixedWeight Z_w R) 2 o),
                    2 ≤ l.support.card →
                    Nonempty (MaterialGridCarrierSource (q := q) live_both j β basis (rawRates 2) (kernels 2)
                      order₂ o l z (materialGridRadius n coarse) fine
                      (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                  (∀ (box : Finset (Fin n → ℤ))
                      (enough : ∀ a x, x ∈ tsupport (A.part a) →
                        gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box),
                    let husesY_both := uses_mergeLeftRight_left site φ_L φ_R tune_L tune_R Y_w U U U
                      hleftLabelsU hleftLabelsU hleftLabelsU 0 husesY
                    let husesZ_both := uses_mergeLeftRight_left site φ_L φ_R tune_L tune_R Z_w U Y_w U
                      hleftLabelsU ‹Neon2TwoScale.HasOnlyLeftLabels Y_w› hleftLabelsU 1 husesZ
                    let G₂ := twoScaleStage2Spectrum live_both origin coarse box enough U Y_w P Z_w R
                      coverU_both coverP husesY_both husesZ_both husesR
                    let coverXP_both := enlargePrimaryCover live_both coverU_both C L' ‹coverU.countRate ≤ C› ‹coverU.loss ≤ L'›
                    roomPaletteBound site φ_both tune_both G₂ coverXP_both →
                    Nonempty (DrivenSingleLetterStage site φ_both tune_both r m₀ G₂))) →
        PhysicalQuarticPacketSolve A centers s hs B.block g Fstar ((s : ℝ) * μ) r samp.β p := by
  intro cost₁ depthₛ order₀ order₁ order₂ ratesₛ cutsₛ win pricesOf bookOf
    fixed₀ fixed₁ singleCount₀ src₀ rate₀ extra₀ middle₁ singleCount₁ src₁ rate₁ extra₁
    K₁p mid₁p K₂f samp τ e fine site live_L coarse meshFine L_A A_tight limit hamp
    origin U coverU hzeroU hleftLabelsU hleftU hpriceU hvelU₀
    CU CP LU LP C L' hCU hLU hCsum hLU' hLP' hmany hloss hroomU_mask
    mean₀_stage0 hcarrier0 hpkg0 hstage1Oracles hstage2Producer
  -- 0. Construct `(box, enough)` unconditionally via `exists_physicalGrid_box`!
  obtain ⟨box, enough⟩ := exists_physicalGrid_box A site.center site.scale origin coarse
  let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
  have hroomU : ∀ x : M, ∃ PU : Finset Reg,
      (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
      ∀ t : Cuts,
        x ∈ tsupport (physicalGridPartition A site.center site.scale origin coarse box enough t) →
        fourierCellPrimaryPalette live_L U coverU t.val.1
          (nativeGridPaletteWindow live_L origin coarse t.val.1 t.val.2) ⊆ PU := by
    intro x
    obtain ⟨PU, hcard, hsub⟩ := hroomU_mask x
    exact ⟨PU, hcard, fun t ht => hsub t.val.1 t.val.2 ht⟩
  -- 1. Unpack base invariants & unified entry limit
  let K₂ := twoTierCost₂ (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hinv := twoTierBaseCost_invariants n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
  have hzero : (cost₁.mean 0).loss = 0 := hinv.1
  have hinit : cost₁.primary.loss = cost₁.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0) := hinv.2.1
  have hreserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost₁.mean 1).loss := hinv.2.2.1
  have hgrowth : prestateDrivenGrowth ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0) :=
    prestateDrivenGrowth_le_budget n r
  have hdrivSpec := (exists_driven_twoTier_entry_limit (q := q) j β basis A win r m₀ rawRates
    kernels cost₁ C_P C_M (rawCost₀.meanError 0) freq K_slow C_err γ_err hγ fraction).choose_spec
  obtain ⟨hleFull, _, _⟩ := hdrivSpec
  have hsiteFull : site.amplitude ≤
      ((exists_twoTier_full_entry_limit (q := q) j β basis A win r m₀ rawRates
        kernels cost₁ extra₀ extra₁ C_P fraction C_M (rawCost₀.meanError 0)).choose : ℝ) :=
    hamp.trans hleFull
  have hfullSpec := (exists_twoTier_full_entry_limit (q := q) j β basis A win r m₀ rawRates
    kernels cost₁ extra₀ extra₁ C_P fraction C_M (rawCost₀.meanError 0)).choose_spec
  obtain ⟨hEK1p, hEmid1p, _, hEK2, hEK2f, hAK1p, hAmid1p, _, hAK2, hAK2f,
    hGate, hFourthUnit, hCMcap, hE0cap, hMeshAll⟩ := hfullSpec
  have hparEq := twoTier_same_sampling_eq (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hearly := twoTier_padded_preserves_early_stages (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hdom := twoTier_slot1_and_slot2_dominance (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hmeshPack := hMeshAll site.amplitude site.positive hsiteFull coarse rfl
  have hmeshSize : (coarse : ℝ) ≤ 1 := hmeshPack.1
  have hcollar : 2 * materialGridRadius n coarse ≤ site.atlas.radius := hmeshPack.2.1
  have hfitsFine : Real.sqrt (site.amplitude ^ fine) ≤ (coarse : ℝ) := hmeshPack.2.2.1 fine (Or.inr rfl)
  have hdetAll := hmeshPack.2.2.2.1
  have hdetCross := hmeshPack.2.2.2.2
  have hord10 : order₁ ≤ order₀ := by
    dsimp only [order₀, order₁, quarticFeedbackSourceOrder, quarticFeedbackBase]; omega
  have hord21 : order₂ ≤ order₁ := by
    dsimp only [order₁, order₂, quarticFeedbackSourceOrder, quarticFeedbackBase]; omega
  have hvelU₁ : ∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₁ meshFine ((bookOf cost₁).2 0) τ 0 z :=
    fun a z hz => observedVelocityWindow_lower_order hord10 (hvelU₀ a z hz)
  have hvelU₂ : ∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₂ meshFine ((bookOf cost₁).2 0) τ 0 z :=
    fun a z hz => observedVelocityWindow_lower_order hord21 (hvelU₁ a z hz)
  let coverXP_L := enlargePrimaryCover live_L coverU C L' hCU hLU
  have hCUleC : CU ≤ C := (le_add_of_nonneg_right CP.property).trans hCsum
  -- 2. Stage-0 `A₀` (`Y`) on `live_L`
  let G₀ := historyMixedSpectrum live_L origin coarse box enough U U U 0 coverU
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have hG₀spec := history_mixed_spectrum live_L origin coarse box enough U U U 0 coverU
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have hrooms₀ : roomPaletteBound site φ_L tune_L G₀ coverXP_L :=
    historyMixedSpectrum_roomPaletteBound site φ_L tune_L origin coarse box enough U U U 0 coverU
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) CU LU C L'
      hroomU hCU hLU hCUleC hLU'
  obtain ⟨pkg₀⟩ := hpkg0 box enough hrooms₀
  have hblanks₀ := dp_blanks_of_carrier (q := q) j β basis site φ_L tune_L r rawRates
    kernels (hstable 0) K₁p samp order₀ origin coarse (fun c : Cuts => c.val.2) G₀
    (fun c => (hG₀spec.2.2 c).2.1) (fun c => (hG₀spec.2.2 c).2.2.1)
    hcarry hcollar hdetAll hfee (hinv.2.2.2.2.2 0) le_rfl
    (fun c hseen l hl ha => hcarrier0 c.val.1 c.val.2 hseen l ((hG₀spec.2.2 c).2.2.2 ▸ hl) ha)
  have hvelU₀_K1p : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow U a order₀ meshFine ((bookOf K₁p).2 0) τ 0 z := by
    rw [hearly.1]; exact hvelU₀
  obtain ⟨A₀, hA₀spec, husesY_L, hfine₀, hret₀⟩ :=
    dp_stage0_split (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p samp hparEq.1
      G₀ mean₀_stage0 (le_of_eq (hinv.2.2.2.1 0)) (le_of_eq (hinv.2.2.2.2.1 0))
      pkg₀.toDrivenSingleLetterStage coverXP_L hrooms₀ hmany hloss
      (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hAK1p rfl fraction (hsiteFull.trans hEK1p) hG₀spec.2.1 origin coarse (fun c : Cuts => c.val.2)
      (fun c => (hG₀spec.2.2 c).2.1) (fun c => (hG₀spec.2.2 c).2.2.1)
      hmeshSize hfitsFine hblanks₀ hvelU₀_K1p
  have hleftY : Neon2TwoScale.HasOnlyLeftLabels A₀.output :=
    hasOnlyLeftLabels_of_stage0_history_spectrum (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p
      origin coarse box enough U coverU hleftU A₀ hA₀spec
  have hharm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site φ_L tune_L r m₀ rawRates
      K₁p A₀ origin coarse (fun c : Cuts => c.val.2) fixed₀ prestateDrivenGrowth :=
    pkg₀.hreceipt A₀ hA₀spec hret₀
  have hroomsA₀ : roomPaletteBound site φ_L tune_L A₀.spectrum coverXP_L := by rw [hA₀spec]; exact hrooms₀
  have hovA₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n := by rw [hA₀spec]; exact hG₀spec.2.1
  have hinjA₀ : Injective (fun c : Cuts => (A₀.spectrum.origin c, c.val.2)) := by rw [hA₀spec]; exact hG₀spec.1
  have hbodyA₀ : ∀ c : Cuts, A₀.spectrum.body c = site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c) := by
    rw [hA₀spec]; exact fun c => (hG₀spec.2.2 c).1
  have hvelY₁_mid : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow A₀.output a order₁ meshFine ((bookOf middle₁).2 1) τ 1 z :=
    dp_stage0_vel_at (q := q) j β basis site φ_L tune_L r m₀ rawRates
      K₁p cost₁ samp hparEq.1 hearly.2.1 rfl rfl
      (hearly.2.2.2.2.2.2.2.2.1 hzero) (hearly.2.2.2.2.2.2.2.2.2.1 hinit)
      (hearly.2.2.2.2.2.2.2.2.2.2 hreserve) fixed₀ prestateDrivenGrowth hgrowth hearly.2.2.2.2.2.1
      A₀ hfine₀ coverXP_L hroomsA₀ hovA₀ hmany hloss origin coarse (fun c : Cuts => c.val.2)
      hinjA₀ hbodyA₀ rfl hharm₀ 1 (by decide)
  have hvelY₁_mid1p : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow A₀.output a order₁ meshFine ((bookOf mid₁p).2 1) τ 1 z := by
    rw [hearly.2.2.2.2.2.1]; exact hvelY₁_mid
  have hvelU₁_mid1p : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow U a order₁ meshFine ((bookOf mid₁p).2 0) τ 0 z := by
    rw [hearly.2.2.2.2.1]
    have hprior0 := history_fine_return_prior (q := q) j β basis A win r m₀ rawRates cost₁ 0 extra₀
    rw [hprior0.1 0 (by decide)]
    exact hvelU₁
  -- 3. Stage-1 `A₁` (`Z`) on `live_L` (automatic `A₁.mean.count = 0`)
  obtain ⟨hcarrier1, hpkg1⟩ := hstage1Oracles A₀.output hleftY husesY_L
  let G₁ := historyMixedSpectrum live_L origin coarse box enough U A₀.output U 1 coverU
    (fun _ => husesY_L) (fun h => absurd h (by decide))
  have hG₁spec := history_mixed_spectrum live_L origin coarse box enough U A₀.output U 1 coverU
    (fun _ => husesY_L) (fun h => absurd h (by decide))
  have hrooms₁ : roomPaletteBound site φ_L tune_L G₁ coverXP_L :=
    historyMixedSpectrum_roomPaletteBound site φ_L tune_L origin coarse box enough U A₀.output U 1 coverU
      (fun _ => husesY_L) (fun h => absurd h (by decide)) CU LU C L'
      hroomU hCU hLU hCUleC hLU'
  obtain ⟨pkg₁⟩ := hpkg1 box enough hrooms₁
  have hblanks₁ := dp_blanks_of_carrier (q := q) j β basis site φ_L tune_L r rawRates
    kernels (hstable 1) mid₁p samp order₁ origin coarse (fun c : Cuts => c.val.2) G₁
    (fun c => (hG₁spec.2.2 c).2.1) (fun c => (hG₁spec.2.2 c).2.2.1)
    hcarry hcollar hdetAll hfee (hinv.2.2.2.2.2 1) le_rfl
    (fun c hseen l hl ha => hcarrier1 c.val.1 c.val.2 hseen l ((hG₁spec.2.2 c).2.2.2 ▸ hl) ha)
  obtain ⟨A₁, hA₁spec, hA₁cnt, husesZ_L, hfine₁, hret₁⟩ :=
    dp_stage1_split_zeroMean (q := q) j β basis site φ_L tune_L r m₀ rawRates
      K₁p mid₁p samp hparEq.2.1 hzeroU A₀ G₁
      (le_of_eq (hinv.2.2.2.1 1)) (le_of_eq (hinv.2.2.2.2.1 1))
      pkg₁.toDrivenSingleLetterStage coverXP_L hrooms₁ hmany hloss
      (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hAmid1p rfl fraction (hsiteFull.trans hEmid1p) hG₁spec.2.1 origin coarse (fun c : Cuts => c.val.2)
      (fun c => (hG₁spec.2.2 c).2.1) (fun c => (hG₁spec.2.2 c).2.2.1)
      hmeshSize hfitsFine hblanks₁ hvelU₁_mid1p hvelY₁_mid1p
  have hleftZ : Neon2TwoScale.HasOnlyLeftLabels A₁.output :=
    hasOnlyLeftLabels_of_stage1_history_spectrum (q := q) j β basis site φ_L tune_L r m₀ rawRates mid₁p
      origin coarse box enough U A₀.output coverU hleftU husesY_L A₁ hA₁spec
  have hharm₁ : HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site φ_L tune_L r m₀ rawRates
      mid₁p A₁ origin coarse (fun c : Cuts => c.val.2) fixed₁ prestateDrivenGrowth :=
    pkg₁.hreceipt A₁ hA₁spec hret₁
  have hroomsA₁ : roomPaletteBound site φ_L tune_L A₁.spectrum coverXP_L := by rw [hA₁spec]; exact hrooms₁
  have hovA₁ : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n := by rw [hA₁spec]; exact hG₁spec.2.1
  have hinjA₁ : Injective (fun c : Cuts => (A₁.spectrum.origin c, c.val.2)) := by rw [hA₁spec]; exact hG₁spec.1
  have hbodyA₁ : ∀ c : Cuts, A₁.spectrum.body c = site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c) := by
    rw [hA₁spec]; exact fun c => (hG₁spec.2.2 c).1
  -- 4. Unit-priced tight fourth-order tensor `± A_tight⁻¹ • E_40` on `live_L` + `hvelY₂_L`, `hvelZ₂_L`
  obtain ⟨hvelY₂_L, hvelZ₂_L, hPricedCP, hPricedCN, hPricedFP, hPricedFN⟩ :=
    twoTier_fourth_zero_tensor_tight_unit_priced_of_stages (q := q)
      j β basis site φ_L tune_L r m₀ rawRates cost₁ hzero hinit hreserve
      fixed₀ prestateDrivenGrowth fixed₁ prestateDrivenGrowth C_P hgrowth hgrowth U A₀ A₁ hA₁cnt
      hfine₀ hfine₁ coverXP_L hroomsA₀ hroomsA₁ hovA₀ hovA₁ hmany hloss
      origin coarse (fun c : Cuts => c.val.2) (fun c : Cuts => c.val.2)
      hinjA₀ hinjA₁ hbodyA₀ hbodyA₁ rfl hharm₀ hharm₁
      (hFourthUnit site.amplitude site.positive hsiteFull) hvelU₂
  -- 5. Stage-2 right-register producer returning `(φ_R, tune_R, P₀, coverP₀, mean₀_R)`
  obtain ⟨φ_R, tune_R, P₀, V₀, Z₀, coverP₀, K_P0, L_P0, ε₀,
    hKP0, hKP0_11, hLP0, hLP0_11, hε₀, hP₀mean, hP₀imag, hP₀right, hrightP₀, hroomP₀_mask,
    hMarginP₀, hvelP₀_1, mean₀_R, hval₀, hcarrierR, hstage2Oracles⟩ :=
    hstage2Producer A₀.output A₁.output hleftY hleftZ husesY_L husesZ_L hPricedCP hPricedCN hPricedFP hPricedFN
  let φ_both := Neon2RoomToPrimary.mergeLeftRightPhases φ_L φ_R
  let tune_both := Neon2RoomToPrimary.mergeLeftRightWaves tune_L tune_R
  let live_both := site.withMaterialPhases φ_both tune_both
  let coverU_both := cover_withMaterialPhases_transport site φ_L φ_both tune_L tune_both coverU
  let coverXP_both := enlargePrimaryCover live_both coverU_both C L' hCU hLU
  let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
  let coverP := scalePrimaryCover live_both coverP₀ (Real.sqrt A_tight)
  have hPmean : P.weight.mean = 0 := scaleMixedWeight_mean_zero P₀ (Real.sqrt A_tight) hP₀mean
  have hroomP₀ : ∀ x : M, ∃ PP : Finset Reg,
      (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
      ∀ t : Cuts,
        x ∈ tsupport (physicalGridPartition A site.center site.scale origin coarse box enough t) →
        fourierCellPrimaryPalette live_both P₀ coverP₀ t.val.1
          (nativeGridPaletteWindow live_both origin coarse t.val.1 t.val.2) ⊆ PP := by
    intro x
    obtain ⟨PP, hcard, hsub⟩ := hroomP₀_mask x
    exact ⟨PP, hcard, fun t ht => hsub t.val.1 t.val.2 ht⟩
  -- 6. Transport all left-register facts from `live_L` to `live_both` identically
  have husesY_both : live_both.uses A₀.output (live_both.forcing U U U 0) :=
    uses_mergeLeftRight_left site φ_L φ_R tune_L tune_R A₀.output U U U
      hleftLabelsU hleftLabelsU hleftLabelsU 0 husesY_L
  have husesZ_both : live_both.uses A₁.output (live_both.forcing U A₀.output U 1) :=
    uses_mergeLeftRight_left site φ_L φ_R tune_L tune_R A₁.output U A₀.output U
      hleftLabelsU hleftY hleftLabelsU 1 husesZ_L
  have hvelU₁_both : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow U a order₁ meshFine ((bookOf K₂).2 0) τ 0 z := by
    intro a z hz
    rw [hdom.1]
    exact (Neon2RoomToPrimary.observedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R
      U hleftLabelsU a order₁ meshFine ((bookOf cost₁).2 0) τ 0 z).2 (hvelU₁ a z hz)
  have hvelU₂_both : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow U a order₂ meshFine ((bookOf K₂f).2 0) τ 0 z := by
    intro a z hz
    rw [hdom.2.1]
    exact (Neon2RoomToPrimary.observedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R
      U hleftLabelsU a order₂ meshFine ((bookOf cost₁).2 0) τ 0 z).2 (hvelU₂ a z hz)
  have hvelY₂_both : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow A₀.output a order₂ meshFine ((bookOf middle₁).2 1) τ 1 z := by
    intro a z hz
    exact (Neon2RoomToPrimary.observedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R
      A₀.output hleftY a order₂ meshFine ((bookOf middle₁).2 1) τ 1 z).2 (hvelY₂_L a z hz)
  have hvelZ₂_both : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow A₁.output a order₂ meshFine
        ((bookOf (historyFineReturnBook middle₁ 1 extra₁)).2 2) τ 2 z := by
    intro a z hz
    exact (Neon2RoomToPrimary.observedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R
      A₁.output hleftZ a order₂ meshFine
        ((bookOf (historyFineReturnBook middle₁ 1 extra₁)).2 2) τ 2 z).2 (hvelZ₂_L a z hz)
  have hvelP₀_2 : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow P₀ a order₂ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z :=
    fun a z hz => observedVelocityWindow_lower_order hord21 (hvelP₀_1 a z hz)
  have hvelP_1 : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow P a order₁ meshFine ((bookOf K₂).2 1) τ 1 z :=
    twoTier_rescaled_P_velocity (q := q) j β basis site φ_both tune_both r m₀ rawRates
      cost₁ extra₀ extra₁ C_P rfl P₀ hP₀imag order₁ hvelP₀_1
  have hvelYP_2 : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow (appendMixedWeight A₀.output P) a order₂
        meshFine ((bookOf K₂f).2 1) τ 1 z :=
    (twoTier_rescaled_P_and_YP_velocity (q := q) j β basis site φ_both tune_both r m₀ rawRates
      cost₁ extra₀ extra₁ C_P rfl A₀.output P₀ hP₀mean hP₀imag order₂ hvelY₂_both hvelP₀_2).2
  -- 7. Cross-response `A_R` on `live_both` (`K₂`) + `Z + R` velocity window on `K₂f`
  obtain ⟨A_R, _, hRmean, hRrightCross, _, _, hRuses, _, hvelR_2⟩ :=
    exists_twoScale_cross_response_stage (q := q) j β basis site φ_both tune_both r m₀ rawRates K₂
      (kernels 1) (hstable 1) (le_of_eq (hinv.2.2.2.1 1)) (le_of_eq (hinv.2.2.2.2.1 1))
      origin coarse box enough U P coverU_both coverP
      hzeroU hPmean hleftU hrightP₀ CU CP LU LP C L' hroomU hroomP₀ hCU hLU hCsum hLU' hLP'
      hmany fraction (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hcarry hmeshSize hcollar hfee (hinv.2.2.2.2.2 1) le_rfl
      hloss hAK2 (hsiteFull.trans hEK2) rfl hfitsFine hdetCross hcarrierR hvelU₁_both hvelP_1
  have hRright : Neon2TwoScale.HasSomeRightLabel A_R.output := hRrightCross
  have hτnn : 0 ≤ τ := add_nonneg samp.beta_pos.le samp.eta_pos.le
  have hvelZR_2 : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow (appendMixedWeight A₁.output A_R.output) a order₂
        meshFine ((bookOf K₂f).2 2) τ 2 z := by
    intro a z hz
    have happ := observedVelocityWindow_append live_both A₁.output A_R.output hRmean a order₂ meshFine
      ((bookOf (historyFineReturnBook middle₁ 1 extra₁)).2 2) ((bookOf K₂).2 2) hτnn 2 z
      (hvelZ₂_both a z hz) (hvelR_2 a z hz)
    exact observedVelocityWindow_mono_rate hdom.2.2.2.2.2.2.2.2.2.2.2.1 hdom.2.2.2.2.2.2.2.2.2.2.2.2 hτnn happ
  -- 8. Stage-2 `mean₂` and `A_{U_4}` on `live_both` (`K₂f`)
  have hT_eq : mixedFourthZeroTensor live_both U A₀.output A₁.output =
      mixedFourthZeroTensor live_L U A₀.output A₁.output :=
    mixedFourthZeroTensor_mergeLeftRight site φ_L φ_R tune_L tune_R U A₀.output A₁.output
      hleftLabelsU hleftY hleftZ
  have mean₀_both : MaterialGridMeanData (q := q) j β basis
      ({ site with demand := (smulSymTensor A_tight⁻¹ (mixedFourthZeroTensor live_both U A₀.output A₁.output)) })
      φ_both tune_both r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0 := by
    rw [hT_eq]; exact mean₀_R
  have hval₀_both : ∀ a z, z ∈ live_both.obs a →
      site.amplitude * mean₀_both.value a z ≤
        (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ)) := by
    intro a z hz
    have hveq : mean₀_both.value a z = mean₀_R.value a z := by
      dsimp only [mean₀_both]; cases hT_eq; rfl
    rw [hveq]
    exact hval₀ a z hz
  let mean₂ : MaterialGridMeanData (q := q) j β basis site φ_both tune_both r m₀ rawRates K₂f
      U (appendMixedWeight A₀.output P) (appendMixedWeight A₁.output A_R.output) 2 :=
    twoTier_stage2_meanData_of_aux (q := q) j β basis site φ_both tune_both r m₀ rawRates
      cost₁ rawCost₀ extra₀ extra₁ C_P C_M
      (le_of_eq (hinv.2.2.2.1 2).symm) (le_of_eq (hinv.2.2.2.2.1 2).symm) rfl
      U A₀.output P₀ A₁.output A_R.output V₀ Z₀
      hleftLabelsU hleftY hP₀right hP₀mean hP₀imag hRright hRmean
      (hCMcap site.amplitude site.positive hsiteFull)
      (hE0cap site.amplitude site.positive hsiteFull)
      mean₀_both hval₀_both
  obtain ⟨hcarrierU4, hpkg2⟩ := hstage2Oracles A_R.output hRuses
  let G₂ := twoScaleStage2Spectrum live_both origin coarse box enough U A₀.output P A₁.output A_R.output
    coverU_both coverP husesY_both husesZ_both hRuses
  have hG₂spec := twoScaleStage2Spectrum_spec live_both origin coarse box enough U A₀.output P A₁.output A_R.output
    coverU_both coverP husesY_both husesZ_both hRuses
  have hrooms₂ : roomPaletteBound site φ_both tune_both G₂ coverXP_both :=
    twoScaleStage2_roomPaletteBound site φ_both tune_both origin coarse box enough U A₀.output P A₁.output A_R.output
      coverU_both coverP husesY_both husesZ_both hRuses CU CP LU LP hroomU hroomP₀ hCU hLU hCsum hLU' hLP'
  obtain ⟨pkg₂⟩ := hpkg2 box enough hrooms₂
  have hblanks₂ := dp_blanks_of_carrier (q := q) j β basis site φ_both tune_both r rawRates
    kernels (hstable 2) K₂f samp order₂ origin coarse (fun c : Cuts => c.val.2) G₂
    (fun c => (hG₂spec.2.2 c).2.1) (fun c => (hG₂spec.2.2 c).2.2.1)
    hcarry hcollar hdetAll hfee (hinv.2.2.2.2.2 2) le_rfl
    (fun c hseen l hl ha => hcarrierU4 c.val.1 c.val.2 hseen l ((hG₂spec.2.2 c).2.2.2 ▸ hl) ha)
  obtain ⟨A_U4⟩ :=
    dp_stage2_split (q := q) j β basis site φ_both tune_both r m₀ rawRates K₂f samp hparEq.2.2.2.2
      G₂ mean₂ (le_of_eq (hinv.2.2.2.1 2)) (le_of_eq (hinv.2.2.2.2.1 2))
      pkg₂ coverXP_both hrooms₂ hmany hloss
      (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hAK2f rfl fraction (hsiteFull.trans hEK2f) hG₂spec.2.1 origin coarse (fun c : Cuts => c.val.2)
      (fun c => (hG₂spec.2.2 c).2.1) (fun c => (hG₂spec.2.2 c).2.2.1)
      hmeshSize hfitsFine hblanks₂ hvelU₂_both hvelYP_2 hvelZR_2
  -- 9. Assemble `![U, Y + P, Z + R, U_4]` into `PhysicalQuarticPacketSolve` inside the `16`-book!
  have hsc := twoTier_tightScale_bounds (q := q) j β basis site r m₀ rawRates cost₁ extra₀ extra₁ C_P rfl
  have hpriceY := dp_quarticWeightPrices_of_stage (q := q) j β basis hm A₀
  have hpriceZ := dp_quarticWeightPrices_of_stage (q := q) j β basis hm A₁
  have hpriceR := dp_quarticWeightPrices_of_stage (q := q) j β basis hm A_R
  have hpriceU4 := dp_quarticWeightPrices_of_stage (q := q) j β basis hm A_U4
  exact physicalQuarticPacketSolve_of_twoScaleWeights A B centers s hs g Fstar smooth μ hμ hμ₁ r
    samp p windows U.weight A₀.output.weight P₀.weight A₁.output.weight A_R.output.weight A_U4.output.weight
    hP₀imag
    (c_scale := Real.sqrt A_tight)
    (K_X := 1) (L_X := 1) (K_Y := 5) (L_Y := 5)
    (K_P0 := K_P0) (L_P0 := L_P0) (ε₀ := ε₀)
    (B_vel := 1) (loss_c := (L_A : ℝ) * τ) (B_err := 1)
    (K_Z := 5) (L_Z := 5) (K_R := 5) (L_R := 5) (K_U := 5) (L_U := 5)
    (K_tot := 16) (E_tot := 16)
    hKP0 hLP0 zero_le_one
    hsc.2.2.2.1
    (hsc.2.2.2.2.1 ε₀ hε₀)
    hsc.2.2.2.2.2.1
    (by norm_num)
    ⟨by norm_num, by linarith, by norm_num, by norm_num⟩
    ⟨by norm_num, by linarith, by norm_num, by norm_num⟩
    hbook16
    hpriceU hpriceY hMarginP₀ hpriceZ hpriceR hpriceU4

set_option linter.constructorNameAsVariable false in
/-- **Regime-B (`UnscaledDrivenOwnerSolve`) Box-Free Two-Tier Closure**:
Directly plugs W3's verified PASS `UnscaledDrivenOwnerSolve` into
`physicalQuarticPacketSolve_of_driven_twoTier`, completely eliminating Regime A
`SingleLetterOwnerSolve` and `(box, enough)`! -/
theorem physicalQuarticPacketSolve_of_unscaled_driven_twoTier
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (centers : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Target) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r m₀ : ℕ)
    (hm : (B.block (r + 1)).grade ≤ m₀)
    (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A Reg)
    (hcarry : ∀ a, tsupport (A.part a) ⊆ windows.geometry.window a)
    (hbook16 : 4 * (16 : ℝ) ≤ (B.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ (B.block r).comparisonPrice)
    (rawRates : Fin 3 → MixedInverseRates)
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable : ∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i)
    (C_prim C_cnt L_cnt C_mean0 C_P C_M freq K_slow C_err : ℝ≥0)
    (rawCost₀ : NativeGridSeedCosts)
    (γ_err : ℝ) (hγ : 2 ≤ γ_err)
    (fraction : Pos) {fee : ℝ} (hfee : 1 ≤ fee)
    (φ_L : Reg → M → ℝ) (tune_L : Reg → ℝ) :
    let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
    let depthₛ := nativeGridFeedbackDepth n r
    let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let win := windows.geometry
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices A win.window win.closed win.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let fixed₀ := prestateHarmonicFixed n r m₀ 0 freq K_slow
    let fixed₁ := prestateHarmonicFixed n r m₀ 1 freq K_slow
    let singleCount₀ := historyFineCellRate «ι» n (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ prestateDrivenGrowth
    let extra₀ := (pricesOf cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let singleCount₁ := historyFineCellRate «ι» n (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ prestateDrivenGrowth
    let extra₁ := (pricesOf middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
    let K₁p := twoTierCost₁Padded (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂f := twoTierCost₂Final (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let e := blockExponent r
    let fine := e + 2 * samp.β
    let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r samp p windows
    let live_L := site.withMaterialPhases φ_L tune_L
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let L_A := twoTierTightLoss (q := q) j β basis A win r m₀ rawRates cost₁
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let limit : Pos := (exists_driven_twoTier_entry_limit (q := q) j β basis A win r m₀ rawRates
      kernels cost₁ C_P C_M (rawCost₀.meanError 0) freq K_slow C_err γ_err hγ fraction).choose
    p.amplitude ≤ (limit : ℝ) →
    ∀ (origin : «ι» → X)
      (U : Weight) (coverU : MixedPrimaryCover live_L U),
      U.weight.mean = 0 →
      Neon2TwoScale.HasOnlyLeftLabels U →
      (∀ a, ∃ k, coverU.primary a = Sum.inl k) →
      (∀ a z, z ∈ site.obs a →
        Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z (B.block (r + 1)).grade
          (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) →
      (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₀ meshFine ((bookOf cost₁).2 0) τ 0 z) →
      ∀ (CU CP LU LP C L' : ℝ≥0),
        coverU.countRate ≤ C → coverU.loss ≤ L' →
        CU + CP ≤ C → LU ≤ L' → LP ≤ L' →
        C ≤ C_cnt →
        (L' : ℝ) ≤ (L_cnt : ℝ) * τ →
        (∀ x : M, ∃ PU : Finset Reg,
          (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
          ∀ (o : «ι») (idx : Fin n → ℤ),
            x ∈ tsupport (physicalGridMask A site.center site.scale origin coarse o idx) →
            fourierCellPrimaryPalette live_L U coverU o
              (nativeGridPaletteWindow live_L origin coarse o idx) ⊆ PU) →
        MaterialGridMeanData (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p U U U 0 →
        (∀ (o : «ι») (idx : Fin n → ℤ),
          let z := nativeGridCenter (origin o) coarse idx
          let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
          let sec := nativeGridPaletteWindow live_L origin coarse o idx
          let pal := fourierCellPrimaryPalette live_L U coverU o sec
          closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
          ∀ l ∈ selectedReturnWordSet pal 2 mask (live_L.forcing U U U 0 o),
          2 ≤ l.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) live_L j β basis (rawRates 0) (kernels 0)
            order₀ o l z (materialGridRadius n coarse) fine
            (materialCenterReserve site.amplitude samp.detLoss fee))) →
        (∀ (box : Finset (Fin n → ℤ))
            (enough : ∀ a x, x ∈ tsupport (A.part a) →
              gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box),
          let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
          let G₀ := historyMixedSpectrum live_L origin coarse box enough U U U 0 coverU
            (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          ∃ solves₀ : ∀ a : Fin G₀.count, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
            UnscaledDrivenOwnerSolve (q := q) j β basis site φ_L tune_L G₀ r m₀ rawRates K₁p
              origin coarse (fun c : Cuts => c.val.2) freq K_slow C_err γ_err a,
            ∀ a ha, (solves₀ a ha).room ⊆ closure (localSourceSet site φ_L tune_L G₀ a)) →
        (∀ (Y_w : Weight), Neon2TwoScale.HasOnlyLeftLabels Y_w →
          ∀ (husesY : live_L.uses Y_w (live_L.forcing U U U 0)),
          (∀ (o : «ι») (idx : Fin n → ℤ),
            let z := nativeGridCenter (origin o) coarse idx
            let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
            let sec := nativeGridPaletteWindow live_L origin coarse o idx
            let pal := fourierCellPrimaryPalette live_L U coverU o sec
            closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
            ∀ l ∈ selectedReturnWordSet pal 3 mask (live_L.forcing U Y_w U 1 o),
            2 ≤ l.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) live_L j β basis (rawRates 1) (kernels 1)
              order₁ o l z (materialGridRadius n coarse) fine
              (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
          (∀ (box : Finset (Fin n → ℤ))
              (enough : ∀ a x, x ∈ tsupport (A.part a) →
                gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box),
            let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
            let G₁ := historyMixedSpectrum live_L origin coarse box enough U Y_w U 1 coverU
              (fun _ => husesY) (fun h => absurd h (by decide))
            ∃ solves₁ : ∀ a : Fin G₁.count, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
              UnscaledDrivenOwnerSolve (q := q) j β basis site φ_L tune_L G₁ r m₀ rawRates mid₁p
                origin coarse (fun c : Cuts => c.val.2) freq K_slow C_err γ_err a,
              ∀ a ha, (solves₁ a ha).room ⊆ closure (localSourceSet site φ_L tune_L G₁ a))) →
        (∀ (Y_w Z_w : Weight),
          Neon2TwoScale.HasOnlyLeftLabels Y_w → Neon2TwoScale.HasOnlyLeftLabels Z_w →
          ∀ (husesY : live_L.uses Y_w (live_L.forcing U U U 0))
            (husesZ : live_L.uses Z_w (live_L.forcing U Y_w U 1)),
          let T := mixedFourthZeroTensor live_L U Y_w Z_w
          PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ coarse 1 →
          PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ coarse 1 →
          PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ meshFine 1 →
          PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ meshFine 1 →
          ∃ (φ_R : Reg → M → ℝ) (tune_R : Reg → ℝ),
            let φ_both := Neon2RoomToPrimary.mergeLeftRightPhases φ_L φ_R
            let tune_both := Neon2RoomToPrimary.mergeLeftRightWaves tune_L tune_R
            let live_both := site.withMaterialPhases φ_both tune_both
            let coverU_both := cover_withMaterialPhases_transport site φ_L φ_both tune_L tune_both coverU
            ∃ (P₀ V₀ Z₀ : Weight) (coverP₀ : MixedPrimaryCover live_both P₀) (K_P0 L_P0 ε₀ : ℝ),
              0 ≤ K_P0 ∧ K_P0 ≤ 11 ∧ 0 ≤ L_P0 ∧ L_P0 ≤ 11 ∧ ε₀ ≤ 1 / 80 ∧
              P₀.weight.mean = 0 ∧
              (∀ l, ContMDiff IM IY ∞ (P₀.weight.imagField l)) ∧
              Neon2TwoScale.HasSomeRightLabel P₀ ∧
              (∀ b, ∃ j', coverP₀.primary b = Sum.inr j') ∧
              (∀ x : M, ∃ PP : Finset Reg,
                (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
                ∀ (o : «ι») (idx : Fin n → ℤ),
                  x ∈ tsupport (physicalGridMask A site.center site.scale origin coarse o idx) →
                  fourierCellPrimaryPalette live_both P₀ coverP₀ o
                    (nativeGridPaletteWindow live_both origin coarse o idx) ⊆ PP) ∧
              (∀ a z, z ∈ site.obs a →
                Nonempty (Stage0MarginPrices P₀.weight site.reference (site.chart a) z (B.block (r + 1)).grade
                  site.σ site.amplitude site.δ K_P0 L_P0 ε₀)) ∧
              (∀ a z, z ∈ site.obs a →
                live_both.observedVelocityWindow P₀ a order₁ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) ∧
              ∃ (mean₀ : MaterialGridMeanData (q := q) j β basis
                  ({ site with demand := (smulSymTensor A_tight⁻¹ T) })
                  φ_both tune_both r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0),
                (∀ a z, z ∈ live_both.obs a →
                  site.amplitude * mean₀.value a z ≤
                    (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) ∧
                let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
                let coverP := scalePrimaryCover live_both coverP₀ (Real.sqrt A_tight)
                (∀ (o : «ι») (idx : Fin n → ℤ),
                  let z := nativeGridCenter (origin o) coarse idx
                  let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
                  let sec := nativeGridPaletteWindow live_both origin coarse o idx
                  let pal := fourierCellPrimaryPalette live_both U coverU_both o sec ∪
                    fourierCellPrimaryPalette live_both P coverP o sec
                  closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                  ∀ l ∈ selectedReturnWordSet pal 3 mask (live_both.forcing U P U 1 o),
                  2 ≤ l.support.card →
                  Nonempty (MaterialGridCarrierSource (q := q) live_both j β basis (rawRates 1) (kernels 1)
                    order₁ o l z (materialGridRadius n coarse) fine
                    (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                ∀ (R : Weight) (husesR : live_both.uses R (live_both.forcing U P U 1)),
                  (∀ (o : «ι») (idx : Fin n → ℤ),
                    let z := nativeGridCenter (origin o) coarse idx
                    let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
                    let sec := nativeGridPaletteWindow live_both origin coarse o idx
                    let pal := fourierCellPrimaryPalette live_both U coverU_both o sec ∪
                      fourierCellPrimaryPalette live_both P coverP o sec
                    closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                    ∀ l ∈ selectedReturnWordSet pal 4 mask
                      (live_both.forcing U (appendMixedWeight Y_w P) (appendMixedWeight Z_w R) 2 o),
                    2 ≤ l.support.card →
                    Nonempty (MaterialGridCarrierSource (q := q) live_both j β basis (rawRates 2) (kernels 2)
                      order₂ o l z (materialGridRadius n coarse) fine
                      (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                  (∀ (box : Finset (Fin n → ℤ))
                      (enough : ∀ a x, x ∈ tsupport (A.part a) →
                        gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box),
                    let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
                    let husesY_both := uses_mergeLeftRight_left site φ_L φ_R tune_L tune_R Y_w U U U
                      hleftLabelsU hleftLabelsU hleftLabelsU 0 husesY
                    let husesZ_both := uses_mergeLeftRight_left site φ_L φ_R tune_L tune_R Z_w U Y_w U
                      hleftLabelsU ‹Neon2TwoScale.HasOnlyLeftLabels Y_w› hleftLabelsU 1 husesZ
                    let G₂ := twoScaleStage2Spectrum live_both origin coarse box enough U Y_w P Z_w R
                      coverU_both coverP husesY_both husesZ_both husesR
                    ∃ solves₂ : ∀ a : Fin G₂.count, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
                      UnscaledDrivenOwnerSolve (q := q) j β basis site φ_both tune_both G₂ r m₀ rawRates K₂f
                        origin coarse (fun c : Cuts => c.val.2) freq K_slow C_err γ_err a,
                      ∀ a ha, (solves₂ a ha).room ⊆ closure (localSourceSet site φ_both tune_both G₂ a))) →
        PhysicalQuarticPacketSolve A centers s hs B.block g Fstar ((s : ℝ) * μ) r samp.β p := by
  intro cost₁ depthₛ order₀ order₁ order₂ ratesₛ cutsₛ win pricesOf bookOf
    fixed₀ fixed₁ singleCount₀ src₀ rate₀ extra₀ middle₁ singleCount₁ src₁ rate₁ extra₁
    K₁p mid₁p K₂f samp τ e fine site live_L coarse meshFine L_A A_tight limit hamp
    origin U coverU hzeroU hleftLabelsU hleftU hpriceU hvelU₀
    CU CP LU LP C L' hCU hLU hCsum hLU' hLP' hmany hloss hroomU_mask
    mean₀_stage0 hcarrier0 hsolves0 hstage1Oracles hstage2Producer
  have hdrivSpec := (exists_driven_twoTier_entry_limit (q := q) j β basis A win r m₀ rawRates
    kernels cost₁ C_P C_M (rawCost₀.meanError 0) freq K_slow C_err γ_err hγ fraction).choose_spec
  obtain ⟨_, _, hHarmGates3⟩ := hdrivSpec
  obtain ⟨hmov0, herr0, hmov1, herr1, hmov2, herr2⟩ := hHarmGates3 site.amplitude site.positive hamp
  have hparEq := twoTier_same_sampling_eq (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  refine physicalQuarticPacketSolve_of_driven_twoTier (q := q) j β basis A B centers s hs g Fstar smooth
    μ hμ hμ₁ r m₀ hm p windows hcarry hbook16 rawRates kernels hstable
    C_prim C_cnt L_cnt C_mean0 C_P C_M freq K_slow C_err rawCost₀ γ_err hγ fraction hfee
    φ_L tune_L hamp origin U coverU hzeroU hleftLabelsU hleftU hpriceU hvelU₀
    CU CP LU LP C L' hCU hLU hCsum hLU' hLP' hmany hloss hroomU_mask
    mean₀_stage0 hcarrier0 ?_ ?_ ?_
  · intro box enough Cuts G₀ coverXP_L hrooms₀
    obtain ⟨solves₀, hloc₀⟩ := hsolves0 box enough
    have hG₀spec := history_mixed_spectrum live_L origin coarse box enough U U U 0 coverU
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    exact drivenReceiptStage_of_unscaled_owner_solves (q := q) (t := 0) j β basis site φ_L tune_L
      r m₀ rawRates K₁p samp hparEq.1 G₀ coverXP_L hrooms₀ origin coarse (fun c : Cuts => c.val.2)
      hG₀spec.1 (fun c => (hG₀spec.2.2 c).1) hmany hloss freq K_slow C_err γ_err
      hmov0 herr0 solves₀ hloc₀
  · intro Y_w hleftY husesY
    obtain ⟨hcarrier1, hsolves1⟩ := hstage1Oracles Y_w hleftY husesY
    refine ⟨hcarrier1, fun box enough Cuts G₁ coverXP_L hrooms₁ => ?_⟩
    obtain ⟨solves₁, hloc₁⟩ := hsolves1 box enough
    have hG₁spec := history_mixed_spectrum live_L origin coarse box enough U Y_w U 1 coverU
      (fun _ => husesY) (fun h => absurd h (by decide))
    exact drivenReceiptStage_of_unscaled_owner_solves (q := q) (t := 1) j β basis site φ_L tune_L
      r m₀ rawRates mid₁p samp hparEq.2.1 G₁ coverXP_L hrooms₁ origin coarse (fun c : Cuts => c.val.2)
      hG₁spec.1 (fun c => (hG₁spec.2.2 c).1) hmany hloss freq K_slow C_err γ_err
      hmov1 herr1 solves₁ hloc₁
  · intro Y_w Z_w hleftY hleftZ husesY husesZ T hPCP hPCN hPFP hPFN
    obtain ⟨φ_R, tune_R, P₀, V₀, Z₀, coverP₀, K_P0, L_P0, ε₀,
      hKP0, hKP0_11, hLP0, hLP0_11, hε₀, hP₀mean, hP₀imag, hP₀right, hrightP₀, hroomP₀_mask,
      hMarginP₀, hvelP₀_1, mean₀_R, hval₀, hcarrierR, hstage2Oracles⟩ :=
      hstage2Producer Y_w Z_w hleftY hleftZ husesY husesZ hPCP hPCN hPFP hPFN
    refine ⟨φ_R, tune_R, P₀, V₀, Z₀, coverP₀, K_P0, L_P0, ε₀,
      hKP0, hKP0_11, hLP0, hLP0_11, hε₀, hP₀mean, hP₀imag, hP₀right, hrightP₀, hroomP₀_mask,
      hMarginP₀, hvelP₀_1, mean₀_R, hval₀, hcarrierR, ?_⟩
    intro R husesR
    obtain ⟨hcarrierU4, hsolves2⟩ := hstage2Oracles R husesR
    refine ⟨hcarrierU4, fun box enough husesY_both husesZ_both G₂ coverXP_both hrooms₂ => ?_⟩
    obtain ⟨solves₂, hloc₂⟩ := hsolves2 box enough
    let φ_both := Neon2RoomToPrimary.mergeLeftRightPhases φ_L φ_R
    let tune_both := Neon2RoomToPrimary.mergeLeftRightWaves tune_L tune_R
    let live_both := site.withMaterialPhases φ_both tune_both
    let coverU_both := cover_withMaterialPhases_transport site φ_L φ_both tune_L tune_both coverU
    let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
    let coverP := scalePrimaryCover live_both coverP₀ (Real.sqrt A_tight)
    have hG₂spec := twoScaleStage2Spectrum_spec live_both origin coarse box enough U Y_w P Z_w R
      coverU_both coverP husesY_both husesZ_both husesR
    exact drivenStage_of_unscaled_owner_solves (q := q) (i := 2) j β basis site φ_both tune_both
      r m₀ rawRates K₂f samp hparEq.2.2.2.2 G₂ coverXP_both hrooms₂ origin coarse
      (fun c : (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))) => c.val.2)
      hG₂spec.1 (fun c => (hG₂spec.2.2 c).1) hmany hloss freq K_slow C_err γ_err
      hmov2 herr2 solves₂ hloc₂

end DrivenTwoTierAssembly

/-! ## Section 4: Direct Box-Free Analytic Root Reduction (Regime B `UnscaledDrivenOwnerSolve`) -/

section DrivenRootWiring

universe u

set_option linter.constructorNameAsVariable false in
/-- **BOX-FREE REGIME-B ANALYTIC ROOT REDUCTION TO `CriticalEmbedding.PrescribedMetricTarget.{u}`**:
Combines:
- `Neon2RootAnalyticEntrance.prescribedMetricTarget_of_measured_radial_analytic_packet_solve`
  (retaining FULL `PhysicalCorrectionOrderAt`, `IsClosedEmbedding`, `Injective (mfderiv)`,
  `κ * g ≤ inducedMetric`, `hposRows`, `PhysicalIterationStandard`, `‖p.low‖ < guard`,
  `sys.Reached`, divided-Hessian `hoffer`),
- `Neon2RootAnalyticEntrance.exists_physicalGrid_box` (ZERO `(box, enough)` hypothesis!),
- `Neon2DrivenPhaseClosure.exists_driven_twoTier_entry_limit` (factor-3 pre-state limit!), and
- W3's verified PASS Regime B `UnscaledDrivenOwnerSolve` (ZERO Regime-A `SingleLetterOwnerSolve`!)! -/
theorem prescribedMetricTarget_of_unscaled_driven_twoTier (n₀ : ℕ)
    (q_of_n : ℕ → ℕ)
    (hleaf :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [ConnectedSpace M],
      ∀ (g : Reference.Draft.Metric n M) (I : Finset M) (atlas : BufferedScalarAtlas I n M)
        (guard : ℝ) (hg : 0 < guard) (κ L α : ℝ)
        (_hκ : 0 < κ) (_hL : 0 < L) (_hα : 0 < α),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        ∃ (orders : ℕ → ℕ),
        ∀ (blocks : PhysicalTransferBlocks atlas),
          (∀ r, (blocks.block r).grade = Checks.outputGrade (blockExponent r) ∧
            (blocks.block r).ε = blockExponent r / 2048) →
          (∀ r, 4 * (16 : ℝ) ≤ ((blocks.block r).velocityPrice : ℝ) ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              ((blocks.block r).comparisonPrice : ℝ)) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (orders r) (blocks.block (r + 1)).grade)) →
          ∃ (c : I → CriticalEmbedding.E n) (windows : FeedbackMaterialWindows atlas Reg),
            (∀ a, tsupport (atlas.part a) ⊆ windows.geometry.window a) ∧
            ∀ (r : ℕ),
              let m₀ := max (blocks.block (r + 1)).grade (orders r)
              let j := canonicalStressEquiv n
              let dual := canonicalDualBasis n
              let basis := canonicalAxisBasis n
              ∃ (rawRates : Fin 3 → MixedInverseRates)
                (kernels : Fin 3 → MaterialGridKernelCosts)
                (_hstable : ∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i)
                (C_prim C_cnt L_cnt C_mean0 C_P C_M freq K_slow C_err : ℝ≥0)
                (rawCost₀ : NativeGridSeedCosts)
                (γ_err : ℝ) (hγ : 2 ≤ γ_err)
                (fraction : Pos) (fee : ℝ) (hfee : 1 ≤ fee),
                let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
                let depthₛ := nativeGridFeedbackDepth n r
                let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
                let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
                let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
                let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
                let cutsₛ := nativeGridCountRate I n
                let win := windows.geometry
                let pricesOf := fun K : NativeGridSeedCosts =>
                  K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
                let bookOf := fun K : NativeGridSeedCosts =>
                  prepaidGridBook (κ := Reg) («ι» := I) (q := q_of_n n) (M := M) j dual basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
                let fixed₀ := prestateHarmonicFixed n r m₀ 0 freq K_slow
                let fixed₁ := prestateHarmonicFixed n r m₀ 1 freq K_slow
                let singleCount₀ := historyFineCellRate I n (pricesOf cost₁).primaryCount
                let src₀ := ((bookOf cost₁).1 0).positiveRate
                let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ prestateDrivenGrowth
                let extra₀ := (pricesOf cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
                let middle₁ := historyFineReturnBook cost₁ 0 extra₀
                let singleCount₁ := historyFineCellRate I n (pricesOf middle₁).primaryCount
                let src₁ := ((bookOf middle₁).1 1).positiveRate
                let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ prestateDrivenGrowth
                let extra₁ := (pricesOf middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
                let K₁p := twoTierCost₁Padded (q := q_of_n n) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
                let mid₁p := twoTierMiddle₁Padded (q := q_of_n n) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
                let K₂f := twoTierCost₂Final (q := q_of_n n) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
                let samp := twoTierSampling (q := q_of_n n) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
                let τ := samp.β + samp.η
                let e := blockExponent r
                let fine := e + 2 * samp.β
                let L_A := twoTierTightLoss (q := q_of_n n) j dual basis atlas win r m₀ rawRates cost₁
                let limit : Pos := (exists_driven_twoTier_entry_limit (q := q_of_n n) j dual basis atlas win r m₀ rawRates
                  kernels cost₁ C_P C_M (rawCost₀.meanError 0) freq K_slow C_err γ_err hγ fraction).choose
                ∀ (Fstar : M → CriticalEmbedding.E (criticalDim n))
                  (smooth : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ Fstar)
                  (s : Pos) (hs : (s : ℝ) ≤ 1)
                  (p : PhysicalIterationState (n := n) (M := M)),
                  Topology.IsClosedEmbedding Fstar →
                  (∀ x, Function.Injective (mfderiv 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) Fstar x)) →
                  (∀ x v, κ * g.inner x v v ≤ Reference.inducedMetric (I := 𝓘(ℝ, CriticalEmbedding.E n)) Fstar x v v) →
                  (∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ j,
                    1 ≤ j → j ≤ max (blocks.block 1).grade (max 1 (max (orders 1) (blocks.block 2).grade) + 1) →
                    ‖iteratedFDeriv ℝ (j + 1)
                      (nativePosition (Fstar ∘ ((atlas.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) z‖ ≤ 1 / 2) →
                  0 < r →
                  PhysicalIterationStandard atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) r p →
                  ‖p.low atlas c s‖ < guard →
                  p.amplitude ≤ (limit : ℝ) →
                  PhysicalCorrectionOrderAt atlas c s blocks.block g Fstar 1 L α guard r
                    (max (orders r) (blocks.block (r + 1)).grade) p →
                  (∃ (analytic β_seq : ℕ → ℝ),
                    (∀ k, 0 < analytic k) ∧ analytic r ≤ (limit : ℝ) ∧
                    (∀ k, 0 ≤ β_seq k ∧ 2 * β_seq k ≤ blockExponent k / 4096) ∧
                    β_seq r = samp.β ∧
                    p.amplitude ≤ finiteExitCap atlas blocks analytic guard hg r ∧
                    ∃ (h0 : ℝ) (hh0 : 0 < h0) (hh01 : h0 < 1),
                      (finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β_seq
                        (finiteExitCap atlas blocks analytic guard hg) guard).Reached
                        (ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β_seq)
                        (PhysicalIterationState.first h0 hh0 hh01) r p) →
                  let site := reachedMixedPhysicalSite atlas blocks c s hs g Fstar smooth 1 zero_lt_one le_rfl r samp p windows
                  let d := 33 * p.amplitude ^ (e / 2 - e / 640)
                  let b := p.width * p.amplitude ^ (blocks.block r).ε
                  (Real.sqrt (p.amplitude ^ e) ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧
                    ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b →
                      let current := (site.scale : ℝ)⁻¹ •
                        (site.reference ∘ ((site.chart i).symm : CriticalEmbedding.E n → M))
                      let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
                      ForcingJet (orders r) ell (site.chart i).target (site.obs i) Hessian
                        (1 / 2 + 2 + 1 + max 0 1) ∧
                      ∀ k, k + 1 ≤ orders r →
                        ForcingJet k ell (site.chart i).target (site.obs i)
                          (fderiv ℝ Hessian) (1 / 2 + 2 + 1) ∧
                        ∀ (center : CriticalEmbedding.E n) (body : Set (CriticalEmbedding.E n)) (radius : ℝ),
                          (ell : ℝ) ≤ radius →
                          (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
                          (∀ y ∈ body, ‖y - center‖ ≤ radius) →
                          ForcingJet (k + 1) ell (site.chart i).target body
                            (Hessian - fun _ => Hessian center) ((1 / 2 + 2 + 1) * radius)) →
                  let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
                    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                  let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
                    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                  let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
                  ∃ (φ_L : Reg → M → ℝ) (tune_L : Reg → ℝ)
                    (origin : I → CriticalEmbedding.E n)
                    (U : MixedPhysicalWeight Reg n M)
                    (coverU : MixedPrimaryCover (site.withMaterialPhases φ_L tune_L) U),
                    let live_L := site.withMaterialPhases φ_L tune_L
                    U.weight.mean = 0 ∧
                    Neon2TwoScale.HasOnlyLeftLabels U ∧
                    (∀ a, ∃ k, coverU.primary a = Sum.inl k) ∧
                    (∀ a z, z ∈ site.obs a →
                      Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z (blocks.block (r + 1)).grade
                        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) ∧
                    (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₀ meshFine ((bookOf cost₁).2 0) τ 0 z) ∧
                    ∃ (CU CP LU LP C L' : ℝ≥0),
                      coverU.countRate ≤ C ∧ coverU.loss ≤ L' ∧
                      CU + CP ≤ C ∧ LU ≤ L' ∧ LP ≤ L' ∧
                      C ≤ C_cnt ∧ (L' : ℝ) ≤ (L_cnt : ℝ) * τ ∧
                      (∀ x : M, ∃ PU : Finset Reg,
                        (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
                        ∀ (o : I) (idx : Fin n → ℤ),
                          x ∈ tsupport (physicalGridMask atlas site.center site.scale origin coarse o idx) →
                          fourierCellPrimaryPalette live_L U coverU o
                            (nativeGridPaletteWindow live_L origin coarse o idx) ⊆ PU) ∧
                      Nonempty (MaterialGridMeanData (q := q_of_n n) j dual basis site φ_L tune_L r m₀ rawRates K₁p U U U 0) ∧
                      (∀ (o : I) (idx : Fin n → ℤ),
                        let z := nativeGridCenter (origin o) coarse idx
                        let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
                        let sec := nativeGridPaletteWindow live_L origin coarse o idx
                        let pal := fourierCellPrimaryPalette live_L U coverU o sec
                        closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                        ∀ l ∈ selectedReturnWordSet pal 2 mask (live_L.forcing U U U 0 o),
                        2 ≤ l.support.card →
                        Nonempty (MaterialGridCarrierSource (q := q_of_n n) live_L j dual basis (rawRates 0) (kernels 0)
                          order₀ o l z (materialGridRadius n coarse) fine
                          (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                      (∀ (box : Finset (Fin n → ℤ))
                          (enough : ∀ a x, x ∈ tsupport (atlas.part a) →
                            gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box),
                        let Cuts := (Finset.univ ×ˢ box : Finset (I × (Fin n → ℤ)))
                        let G₀ := historyMixedSpectrum live_L origin coarse box enough U U U 0 coverU
                          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                        ∃ solves₀ : ∀ a : Fin G₀.count, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
                          UnscaledDrivenOwnerSolve (q := q_of_n n) j dual basis site φ_L tune_L G₀ r m₀ rawRates K₁p
                            origin coarse (fun t : Cuts => t.val.2) freq K_slow C_err γ_err a,
                          ∀ a ha, (solves₀ a ha).room ⊆ closure (localSourceSet site φ_L tune_L G₀ a)) ∧
                      (∀ (Y_w : MixedPhysicalWeight Reg n M), Neon2TwoScale.HasOnlyLeftLabels Y_w →
                        ∀ (husesY : live_L.uses Y_w (live_L.forcing U U U 0)),
                        (∀ (o : I) (idx : Fin n → ℤ),
                          let z := nativeGridCenter (origin o) coarse idx
                          let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
                          let sec := nativeGridPaletteWindow live_L origin coarse o idx
                          let pal := fourierCellPrimaryPalette live_L U coverU o sec
                          closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                          ∀ l ∈ selectedReturnWordSet pal 3 mask (live_L.forcing U Y_w U 1 o),
                          2 ≤ l.support.card →
                          Nonempty (MaterialGridCarrierSource (q := q_of_n n) live_L j dual basis (rawRates 1) (kernels 1)
                            order₁ o l z (materialGridRadius n coarse) fine
                            (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                        (∀ (box : Finset (Fin n → ℤ))
                            (enough : ∀ a x, x ∈ tsupport (atlas.part a) →
                              gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box),
                          let Cuts := (Finset.univ ×ˢ box : Finset (I × (Fin n → ℤ)))
                          let G₁ := historyMixedSpectrum live_L origin coarse box enough U Y_w U 1 coverU
                            (fun _ => husesY) (fun h => absurd h (by decide))
                          ∃ solves₁ : ∀ a : Fin G₁.count, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
                            UnscaledDrivenOwnerSolve (q := q_of_n n) j dual basis site φ_L tune_L G₁ r m₀ rawRates mid₁p
                              origin coarse (fun t : Cuts => t.val.2) freq K_slow C_err γ_err a,
                            ∀ a ha, (solves₁ a ha).room ⊆ closure (localSourceSet site φ_L tune_L G₁ a))) ∧
                      (∀ (Y_w Z_w : MixedPhysicalWeight Reg n M),
                        Neon2TwoScale.HasOnlyLeftLabels Y_w → Neon2TwoScale.HasOnlyLeftLabels Z_w →
                        ∀ (husesY : live_L.uses Y_w (live_L.forcing U U U 0))
                          (husesZ : live_L.uses Z_w (live_L.forcing U Y_w U 1)),
                        let T := mixedFourthZeroTensor live_L U Y_w Z_w
                        PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ coarse 1 →
                        PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ coarse 1 →
                        PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ meshFine 1 →
                        PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ meshFine 1 →
                        ∃ (φ_R : Reg → M → ℝ) (tune_R : Reg → ℝ),
                          let φ_both := Neon2RoomToPrimary.mergeLeftRightPhases φ_L φ_R
                          let tune_both := Neon2RoomToPrimary.mergeLeftRightWaves tune_L tune_R
                          let live_both := site.withMaterialPhases φ_both tune_both
                          let coverU_both := cover_withMaterialPhases_transport site φ_L φ_both tune_L tune_both coverU
                          ∃ (P₀ V₀ Z₀ : MixedPhysicalWeight Reg n M)
                            (coverP₀ : MixedPrimaryCover live_both P₀) (K_P0 L_P0 ε₀ : ℝ),
                            0 ≤ K_P0 ∧ K_P0 ≤ 11 ∧ 0 ≤ L_P0 ∧ L_P0 ≤ 11 ∧ ε₀ ≤ 1 / 80 ∧
                            P₀.weight.mean = 0 ∧
                            (∀ l, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ (P₀.weight.imagField l)) ∧
                            Neon2TwoScale.HasSomeRightLabel P₀ ∧
                            (∀ b, ∃ j', coverP₀.primary b = Sum.inr j') ∧
                            (∀ x : M, ∃ PP : Finset Reg,
                              (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
                              ∀ (o : I) (idx : Fin n → ℤ),
                                x ∈ tsupport (physicalGridMask atlas site.center site.scale origin coarse o idx) →
                                fourierCellPrimaryPalette live_both P₀ coverP₀ o
                                  (nativeGridPaletteWindow live_both origin coarse o idx) ⊆ PP) ∧
                            (∀ a z, z ∈ site.obs a →
                              Nonempty (Stage0MarginPrices P₀.weight site.reference (site.chart a) z (blocks.block (r + 1)).grade
                                site.σ site.amplitude site.δ K_P0 L_P0 ε₀)) ∧
                            (∀ a z, z ∈ site.obs a →
                              live_both.observedVelocityWindow P₀ a order₁ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) ∧
                            ∃ (mean₀ : MaterialGridMeanData (q := q_of_n n) j dual basis
                                ({ site with demand := (smulSymTensor A_tight⁻¹ T) })
                                φ_both tune_both r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0),
                              (∀ a z, z ∈ live_both.obs a →
                                site.amplitude * mean₀.value a z ≤
                                  (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) ∧
                              let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
                              let coverP := scalePrimaryCover live_both coverP₀ (Real.sqrt A_tight)
                              (∀ (o : I) (idx : Fin n → ℤ),
                                let z := nativeGridCenter (origin o) coarse idx
                                let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
                                let sec := nativeGridPaletteWindow live_both origin coarse o idx
                                let pal := fourierCellPrimaryPalette live_both U coverU_both o sec ∪
                                  fourierCellPrimaryPalette live_both P coverP o sec
                                closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                                ∀ l ∈ selectedReturnWordSet pal 3 mask (live_both.forcing U P U 1 o),
                                2 ≤ l.support.card →
                                Nonempty (MaterialGridCarrierSource (q := q_of_n n) live_both j dual basis (rawRates 1) (kernels 1)
                                  order₁ o l z (materialGridRadius n coarse) fine
                                  (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                              ∀ (R : MixedPhysicalWeight Reg n M) (husesR : live_both.uses R (live_both.forcing U P U 1)),
                                (∀ (o : I) (idx : Fin n → ℤ),
                                  let z := nativeGridCenter (origin o) coarse idx
                                  let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
                                  let sec := nativeGridPaletteWindow live_both origin coarse o idx
                                  let pal := fourierCellPrimaryPalette live_both U coverU_both o sec ∪
                                    fourierCellPrimaryPalette live_both P coverP o sec
                                  closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                                  ∀ l ∈ selectedReturnWordSet pal 4 mask
                                    (live_both.forcing U (appendMixedWeight Y_w P) (appendMixedWeight Z_w R) 2 o),
                                  2 ≤ l.support.card →
                                  Nonempty (MaterialGridCarrierSource (q := q_of_n n) live_both j dual basis (rawRates 2) (kernels 2)
                                    order₂ o l z (materialGridRadius n coarse) fine
                                    (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                                (∀ (box : Finset (Fin n → ℤ))
                                    (enough : ∀ a x, x ∈ tsupport (atlas.part a) →
                                      gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box),
                                  let Cuts := (Finset.univ ×ˢ box : Finset (I × (Fin n → ℤ)))
                                  let husesY_both := uses_mergeLeftRight_left site φ_L φ_R tune_L tune_R Y_w U U U
                                    ‹Neon2TwoScale.HasOnlyLeftLabels U› ‹Neon2TwoScale.HasOnlyLeftLabels U›
                                    ‹Neon2TwoScale.HasOnlyLeftLabels U› 0 husesY
                                  let husesZ_both := uses_mergeLeftRight_left site φ_L φ_R tune_L tune_R Z_w U Y_w U
                                    ‹Neon2TwoScale.HasOnlyLeftLabels U› ‹Neon2TwoScale.HasOnlyLeftLabels Y_w›
                                    ‹Neon2TwoScale.HasOnlyLeftLabels U› 1 husesZ
                                  let G₂ := twoScaleStage2Spectrum live_both origin coarse box enough U Y_w P Z_w R
                                    coverU_both coverP husesY_both husesZ_both husesR
                                  ∃ solves₂ : ∀ a : Fin G₂.count, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
                                    UnscaledDrivenOwnerSolve (q := q_of_n n) j dual basis site φ_both tune_both G₂ r m₀ rawRates K₂f
                                      origin coarse (fun t : Cuts => t.val.2) freq K_slow C_err γ_err a,
                                    ∀ a ha, (solves₂ a ha).room ⊆ closure (localSourceSet site φ_both tune_both G₂ a))))) :
    PrescribedMetricTarget.{u} := by
  refine prescribedMetricTarget_of_measured_radial_analytic_packet_solve.{u} n₀ ?_
  intro n hn M _ _ _ _ _ _ _ g I atlas guard hg κ L α hκ hL hα hcut
  obtain ⟨orders, hAfterBlocks⟩ := hleaf n hn M g I atlas guard hg κ L α hκ hL hα hcut
  refine ⟨orders, ?_⟩
  intro blocks hblockShape hbook16 hobs
  obtain ⟨c, windows, hcarry, hstage⟩ := hAfterBlocks blocks hblockShape hbook16 hobs
  let j := canonicalStressEquiv n
  let dual := canonicalDualBasis n
  let basis := canonicalAxisBasis n
  let mOf : ℕ → ℕ := fun r => max (blocks.block (r + 1)).grade (orders r)
  choose rawRates kernels hstable C_prim C_cnt L_cnt C_mean0 C_P C_M freq K_slow C_err rawCost₀
    γ_err hγ fraction fee hfee hbuild using hstage
  let cost₁Of : ℕ → NativeGridSeedCosts := fun r =>
    twoTierBaseCost n r (mOf r) (C_prim r) (C_cnt r) (L_cnt r) (C_mean0 r) (fee r) (hfee r)
  let extra₀Of : ℕ → ℝ≥0 := fun r =>
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun t : Fin 3 => (rawRates r t).buffered
    let cutsₛ := nativeGridCountRate I n
    let win := windows.geometry
    let prices := (cost₁Of r).physicalAtlasPrices atlas win.window win.closed win.inside r (mOf r)
    let book := prepaidGridBook (κ := Reg) («ι» := I) (q := q_of_n n) (M := M) j dual basis (mOf r) depthₛ ratesₛ prices cutsₛ
    let fixed₀ := prestateHarmonicFixed n r (mOf r) 0 (freq r) (K_slow r)
    let singleCount₀ := historyFineCellRate I n prices.primaryCount
    let src₀ := (book.1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase (mOf r) depthₛ 0) fixed₀ prestateDrivenGrowth
    prices.chart 0 * (singleCount₀.times rate₀).coefficient
  let extra₁Of : ℕ → ℝ≥0 := fun r =>
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun t : Fin 3 => (rawRates r t).buffered
    let cutsₛ := nativeGridCountRate I n
    let win := windows.geometry
    let middle₁ := historyFineReturnBook (cost₁Of r) 0 (extra₀Of r)
    let prices := middle₁.physicalAtlasPrices atlas win.window win.closed win.inside r (mOf r)
    let book := prepaidGridBook (κ := Reg) («ι» := I) (q := q_of_n n) (M := M) j dual basis (mOf r) depthₛ ratesₛ prices cutsₛ
    let fixed₁ := prestateHarmonicFixed n r (mOf r) 1 (freq r) (K_slow r)
    let singleCount₁ := historyFineCellRate I n prices.primaryCount
    let src₁ := (book.1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase (mOf r) depthₛ 1) fixed₁ prestateDrivenGrowth
    prices.chart 1 * (singleCount₁.times rate₁).coefficient
  let sampOf : ∀ r : ℕ, PhysicalFeedbackParameters n r := fun r =>
    twoTierSampling (q := q_of_n n) j dual basis atlas windows.geometry r (mOf r) (rawRates r)
      (cost₁Of r) (extra₀Of r) (extra₁Of r) (C_P r)
  let limOf : ℕ → Pos := fun r =>
    (exists_driven_twoTier_entry_limit (q := q_of_n n) j dual basis atlas windows.geometry r (mOf r) (rawRates r)
      (kernels r) (cost₁Of r) (C_P r) (C_M r) ((rawCost₀ r).meanError 0)
      (freq r) (K_slow r) (C_err r) (γ_err r) (hγ r) (fraction r)).choose
  refine ⟨fun r => (limOf r : ℝ), fun r => (sampOf r).β,
    fun r => (limOf r).property,
    fun r => (sampOf r).beta_pos.le,
    fun r => (sampOf r).fine_width,
    c, windows, ?_⟩
  intro Fstar smooth s hs r p hEmb hImm hGram hposRows hrpos hstd hlow hamp hOrderAt hreachPack hoffer
  obtain ⟨analytic, hanaBounds, hampCap, h0, hh0, hh01, hreached⟩ := hreachPack
  have hreachWithBeta :
      ∃ (analytic' β_seq : ℕ → ℝ),
        (∀ k, 0 < analytic' k) ∧ analytic' r ≤ (limOf r : ℝ) ∧
        (∀ k, 0 ≤ β_seq k ∧ 2 * β_seq k ≤ blockExponent k / 4096) ∧
        β_seq r = (sampOf r).β ∧
        p.amplitude ≤ finiteExitCap atlas blocks analytic' guard hg r ∧
        ∃ (h0' : ℝ) (hh0' : 0 < h0') (hh01' : h0' < 1),
          (finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β_seq
            (finiteExitCap atlas blocks analytic' guard hg) guard).Reached
            (ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β_seq)
            (PhysicalIterationState.first h0' hh0' hh01') r p :=
    ⟨analytic, fun k => (sampOf k).β,
      fun k => (hanaBounds k).1, (hanaBounds r).2,
      fun k => ⟨(sampOf k).beta_pos.le, (sampOf k).fine_width⟩, rfl,
      hampCap, h0, hh0, hh01, hreached⟩
  obtain ⟨φ_L, tune_L, origin, U, coverU, hzeroU, hleftLabelsU, hleftU, hpriceU, hvelU₀,
    CU, CP, LU, LP, C, L', hCU, hLU, hCsum, hLU', hLP', hmany, hloss, hroomU_mask,
    ⟨mean₀_stage0⟩, hcarrier0, hsolves0, hstage1Oracles, hstage2Producer⟩ :=
    hbuild r Fstar smooth s hs p hEmb hImm hGram hposRows hrpos hstd hlow hamp hOrderAt
      hreachWithBeta hoffer
  exact physicalQuarticPacketSolve_of_unscaled_driven_twoTier (q := q_of_n n) j dual basis
    atlas blocks c s hs g Fstar smooth 1 zero_lt_one le_rfl r (mOf r) (le_max_left _ _)
    p windows hcarry (hbook16 r) (rawRates r) (kernels r) (hstable r)
    (C_prim r) (C_cnt r) (L_cnt r) (C_mean0 r) (C_P r) (C_M r)
    (freq r) (K_slow r) (C_err r) (rawCost₀ r) (γ_err r) (hγ r) (fraction r) (hfee r)
    φ_L tune_L hamp origin U coverU hzeroU hleftLabelsU hleftU hpriceU hvelU₀
    CU CP LU LP C L' hCU hLU hCsum hLU' hLP' hmany hloss hroomU_mask
    mean₀_stage0 hcarrier0 hsolves0 hstage1Oracles hstage2Producer

end DrivenRootWiring

#print axioms mergeLeftRightPhases_historyPad_eq_twoScalePad
#print axioms mergeLeftRightWaves_historyPad_eq_twoScalePad
#print axioms relabelToRight_total_eq_totalRight
#print axioms emptyPhysicalBand
#print axioms emptyRightBand_card_zero
#print axioms emptyRightBandCover
#print axioms exists_driven_twoTier_entry_limit
#print axioms drivenStage_of_unscaled_owner_solves
#print axioms drivenReceiptStage_of_unscaled_owner_solves
#print axioms physicalQuarticPacketSolve_of_driven_twoTier
#print axioms physicalQuarticPacketSolve_of_unscaled_driven_twoTier
#print axioms prescribedMetricTarget_of_unscaled_driven_twoTier

end CriticalEmbedding.Feedback.Neon2DrivenPhaseClosure
