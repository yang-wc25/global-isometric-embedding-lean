import CriticalEmbedding.Feedback.Neon2Band0Stage0Closure

/-!
# Single-Step Two-Band Stage-2 Bridge (`Neon2TwoBandStage2Bridge`)

Resolves the Stage-2 `1 / par.β` vs `order₂` deadlock with **zero changes to `par`**:
1. **Section 1 — Register Relabeling (`Sum.inl ↔ Sum.inr`) & One-Side Phase/Wave Invariance**:
   - `originalSiteLatticeWeight_imagSmooth`: proves every imaginary mode of `originalSiteLatticeWeight`
     is `ContMDiff ∞` (required by `Neon2TwoScaleFourthAssembly.materialGridMeanData_stage2_of_aux_stage0_data`).
   - `materialGridMeanData_relabel_to_right`, `observedVelocityWindow_relabel_to_right`,
     `mixedPrimaryCover_relabel_to_right`: transports a Band-1 Stage-2 primary built on `Sum.inl`
     via `Sum.swap` directly onto `Sum.inr` (`relabelPrimaryToRight`, matching `relabelToRight`)
     over the **shared combined `(phase, wave)`**.
   - `materialGridMeanData_phase_wave_congr_left`, `observedVelocityWindow_phase_wave_congr_left`,
     `mixedPrimaryCover_phase_wave_congr_left`: allows Band-0 `U₀` (strictly `Sum.inl`) to move
     seamlessly from `(phase_L, wave_L)` to the combined `(phase_both, wave_both)` once Band-1 `P₀`
     supplies the `Sum.inr` phases/waves (zero circularity!).

2. **Section 2 — Coarse Room Shrinking (`shrinkToRadius`) & Zero-Cost Demand Transport (`withDemand`)**:
   - `originalSpatialSiteRoom_shrinkRadius` & `originalRadialRoomTrace_shrinkRadius`: shrinks room
     radius from `32 * w` to `32 * d₀` (before `T_unit` and before Joint LLL!) while keeping
     `center, normal, packet, forcing, ground.cut` and `OriginalRadialRoomTrace` intact.
   - `originalSpatialSiteRoom_withDemand` & `reachedGaussianPartition_withDemand`: transports
     `(R_coarse, E₀_coarse)` from `site` to `site₂ := { site with demand := T_unit }` using
     `NormalMeanChart.forcingPlateau` and `MaterialHaarRoom.quarterGround`, preserving
     `center, radius, packet.count/sheet/arity/mark/samplingRadius/density, ground.cut, E₀.labels,
     E₀.width, E₀.part, PhysicalBumps R₂ d₀, chargedGridIndex`, AND exact `chargedGridPhaseData`
     equality on the **already-selected Joint-LLL Band-1 packets `packets₁`**.

3. **Section 3 — Sign-Free Stage-2 Intensity Floor (`scalar₂`), Coarse `sharedTargets` Jets & Band-1 Closure**:
   - `stage2UniformReserve` & `stage2_zero_intensity_floor`: using
     `SpatialGaussianFamily.exists_uniform_zeroMean_control_of_native_data`, elects ONE pure
     pre-state `scalar₂ := reserve₂ * (1 + ‖integerFeedbackStressRead j₀‖)` giving
     `1 ≤ (target₂ 0).intensities` for **ANY** smooth unit-normalized symmetric tensor `T_unit`
     with `‖T_unit‖ ≤ 1` (**no positivity assumption on `T_unit`**!).
   - `stage2_band1_density_floor_and_jets`: invokes `E₀₂.paid_shared_source_jets` at `(w := d₀, v := d₀)`
     up to ANY post-`par`, pre-state `J₂` (`p₂ := ⌈9 / (8 * par.β)⌉₊ + 2`), yielding the Band-1
     intensity floor `1/2 ≤ ∑ k : Fin (p₂ + 1), d₁^k * intensities₂ k` via `d₁ / d₀ = h ^ par.β`.
   - `stage2_band1_primary_and_mean_of_radial_rooms`: complete single-step Band-1 Stage-2 closure
     on `site₂ := { site with demand := T_unit }`, producing `raw₂`, `P₀` (strictly `Sum.inr`,
     `mean = 0`, smooth imaginary modes), `src₂`, `cover₂`, concrete `mean₀_R` with explicit `.value`
     (plugging directly into `Neon2TwoScaleFourthAssembly.materialGridMeanData_stage2_of_aux_stage0_data`),
     and `observedVelocityWindow P₀` on both bands!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2UnconditionalGaussianEntrance
open CriticalEmbedding.Feedback.Neon2Stage0GaussianBridge
open CriticalEmbedding.Feedback.Neon2Band0Stage0Closure

universe u v

/-! ## Section 1: Register Relabeling (`Sum.inl ↔ Sum.inr`) & One-Side Phase/Wave Invariance -/

section RegisterTransport

/-- Every imaginary mode of `originalSiteLatticeWeight` is smooth (`ContMDiff ∞`). -/
theorem originalSiteLatticeWeight_imagSmooth {n : ℕ} {M I₁ : Type*} [Fintype I₁]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {angle : I₁ → Type*} [∀ i, MeasurableSpace (angle i)]
    {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (l : Fin (originalSiteLatticeWeight atoms prim waves).count) :
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞
      ((originalSiteLatticeWeight atoms prim waves).imagField l) := by
  classical
  dsimp only [originalSiteLatticeWeight, originalLatticeWeight]
  exact ((atoms _ _).positions (prim _ _)).imagSmooth _

/-- Right-register singleton primary label `j ↦ Finsupp.single (.inr j.val) 1`. -/
def sampledPrimaryRightLabel {N : ℕ} (j : Fin N) : (ℕ ⊕ ℕ) →₀ ℤ :=
  Finsupp.single (.inr j.val) 1

/-- Relabel a primary `MixedPhysicalWeight` onto the right register `Sum.inr` without changing its
underlying `QuarticWeight`. Definitionally matches `Neon2PrimaryMarginAndSplitGlue.relabelToRight`. -/
def relabelPrimaryToRight {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    (W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
  ⟨W.weight, sampledPrimaryRightLabel⟩

theorem materialIntegerPhase_congr_left {n : ℕ} {m : (ℕ ⊕ ℕ) →₀ ℤ}
    (hL : ∀ k, m (.inr k) = 0)
    {φ₁ φ₂ : (ℕ ⊕ ℕ) → E n → ℝ} {λ₁ λ₂ : (ℕ ⊕ ℕ) → ℝ}
    (hφ : ∀ k, φ₁ (.inl k) = φ₂ (.inl k)) (hλ : ∀ k, λ₁ (.inl k) = λ₂ (.inl k)) (z : E n) :
    materialIntegerPhase m φ₁ λ₁ z = materialIntegerPhase m φ₂ λ₂ z := by
  unfold materialIntegerPhase
  change (∏ l ∈ m.support, _) = ∏ l ∈ m.support, _
  refine Finset.prod_congr rfl fun l hl => ?_
  cases l with
  | inl k => rw [hφ k, hλ k]
  | inr k => exact False.elim ((Finsupp.mem_support_iff.mp hl) (hL k))

theorem materialIntegerPhase_single_inr_eq_swap {n : ℕ} (a : ℕ)
    (φ : (ℕ ⊕ ℕ) → E n → ℝ) (λ₀ : (ℕ ⊕ ℕ) → ℝ) (z : E n) :
    materialIntegerPhase (Finsupp.single (.inr a) 1) φ λ₀ z =
      materialIntegerPhase (Finsupp.single (.inl a) 1) (fun k => φ (Sum.swap k))
        (fun k => λ₀ (Sum.swap k)) z := by
  unfold materialIntegerPhase
  rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
  rfl

private theorem weightCarrierTable_congr_left {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M]
    (W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (hL : ∀ a k, W.label a (.inr k) = 0)
    {φ₁ φ₂ : (ℕ ⊕ ℕ) → E n → ℝ} {λ₁ λ₂ : (ℕ ⊕ ℕ) → ℝ}
    (hφ : ∀ k, φ₁ (.inl k) = φ₂ (.inl k)) (hλ : ∀ k, λ₁ (.inl k) = λ₂ (.inl k)) :
    WeightCarrierTable.integer W.weight W.label φ₁ λ₁ =
      WeightCarrierTable.integer W.weight W.label φ₂ λ₂ := by
  cases W with
  | mk w lbl =>
    dsimp only [WeightCarrierTable.integer]
    congr 1
    funext j z
    exact materialIntegerPhase_congr_left (hL j) hφ hλ z

private theorem weightCarrierTable_relabel_to_right {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M]
    (W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (hLbl : W.label = sampledPrimaryLabel)
    (φ : (ℕ ⊕ ℕ) → E n → ℝ) (λ₀ : (ℕ ⊕ ℕ) → ℝ) :
    WeightCarrierTable.integer (relabelPrimaryToRight W).weight (relabelPrimaryToRight W).label φ λ₀ =
      WeightCarrierTable.integer W.weight W.label (fun k => φ (Sum.swap k))
        (fun k => λ₀ (Sum.swap k)) := by
  cases W with
  | mk w lbl =>
    dsimp only at hLbl
    subst hLbl
    dsimp only [relabelPrimaryToRight, WeightCarrierTable.integer]
    congr 1
    funext j z
    exact materialIntegerPhase_single_inr_eq_swap j.val φ λ₀ z

private theorem formalMean_stage0_eq_of_carrier_eq {n : ℕ} {«ι» M : Type*}
    [Fintype «ι»] [DecidableEq «ι»]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase₁ phase₂ : (ℕ ⊕ ℕ) → M → ℝ) (wave₁ wave₂ : (ℕ ⊕ ℕ) → ℝ)
    (U₁ U₂ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (hW : U₁.weight = U₂.weight)
    (hTab : ∀ a,
      WeightCarrierTable.integer U₁.weight U₁.label
        (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁ =
      hW ▸ WeightCarrierTable.integer U₂.weight U₂.label
        (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂)
    (V₁ Z₁ V₂ Z₂ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (a : «ι») (u v z : E n) :
    (mixedChartLift (site.withMaterialPhases phase₁ wave₁) U₁ V₁ Z₁ (0 : Fin 2).castSucc).formalMean
        a (site.chart a) u v z =
      (mixedChartLift (site.withMaterialPhases phase₂ wave₂) U₂ V₂ Z₂ (0 : Fin 2).castSucc).formalMean
        a (site.chart a) u v z := by
  cases U₁ with
  | mk w₁ l₁ =>
    cases U₂ with
    | mk w₂ l₂ =>
      dsimp only at hW
      subst hW
      have ht := hTab a
      dsimp only [mixedChartLift, MixedPhysicalSite.withMaterialPhases,
        MixedPhysicalSite.phase, MixedPhysicalSite.wavelength] at ht ⊢
      change quarticPacketComponent (site.chart a) u v site.demand.val z -
          formalTrigMean (physicalGramCoefficients
            (LiftedWeightCarriers.integer w₁ l₁ (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁)
            (LiftedWeightCarriers.integer w₁ l₁ (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁)
            (site.chart a) z u v) =
        quarticPacketComponent (site.chart a) u v site.demand.val z -
          formalTrigMean (physicalGramCoefficients
            (LiftedWeightCarriers.integer w₁ l₂ (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂)
            (LiftedWeightCarriers.integer w₁ l₂ (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂)
            (site.chart a) z u v)
      congr 1
      rw [selfFourierGram_metric
            (WeightCarrierTable.integer w₁ l₁ (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁)
            l₁ (site.chart a) z u v,
          selfFourierGram_metric
            (WeightCarrierTable.integer w₁ l₂ (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂)
            l₂ (site.chart a) z u v, ht]

/-- Transport a Stage-0 `MaterialGridMeanData` from a left-register primary `W` (on swapped
`(phase', wave')`) to `relabelPrimaryToRight W` (on the shared combined `(phase, wave)`),
preserving `count, summands, value, error` identically. -/
def materialGridMeanData_relabel_to_right {n q : ℕ} {«ι» M BIdx F : Type*} {S : Type}
    [Fintype «ι»] [DecidableEq «ι»] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (stage m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (hLbl : W.label = sampledPrimaryLabel)
    (old : MaterialGridMeanData (q := q) tensor dual basis site
      (fun k => phase (Sum.swap k)) (fun k => wave (Sum.swap k))
      stage m rates raw W W W (0 : Fin 2).castSucc) :
    MaterialGridMeanData (q := q) tensor dual basis site phase wave
      stage m rates raw (relabelPrimaryToRight W) (relabelPrimaryToRight W) (relabelPrimaryToRight W)
      (0 : Fin 2).castSucc where
  count := old.count
  summands := old.summands
  value := old.value
  error := old.error
  movement := old.movement
  remaining := by
    intro a z hz k hk u v
    obtain ⟨O, read, cont, left, right, hO, hzO, hread, hle, ⟨hL⟩, hR⟩ := old.remaining a z hz k hk u v
    refine ⟨O, read, cont, left, right, hO, hzO, hread, hle, ⟨?_⟩, hR⟩
    have hEq : (fun x => (mixedChartLift (site.withMaterialPhases phase wave)
        (relabelPrimaryToRight W) (relabelPrimaryToRight W) (relabelPrimaryToRight W)
        (0 : Fin 2).castSucc).formalMean a (site.chart a) u v x - cont x) =
      (fun x => (mixedChartLift (site.withMaterialPhases (fun k => phase (Sum.swap k))
          (fun k => wave (Sum.swap k))) W W W (0 : Fin 2).castSucc).formalMean
        a (site.chart a) u v x - cont x) := by
      funext x
      congr 1
      exact formalMean_stage0_eq_of_carrier_eq site phase (fun k => phase (Sum.swap k))
        wave (fun k => wave (Sum.swap k)) (relabelPrimaryToRight W) W rfl
        (fun b => weightCarrierTable_relabel_to_right W hLbl
          (fun k => phase k ∘ ((site.chart b).symm : E n → M)) wave)
        (relabelPrimaryToRight W) (relabelPrimaryToRight W) W W a u v x
    rw [hEq]
    exact hL
  paidPosition := old.paidPosition
  paidError := old.paidError
  jets := old.jets

/-- Transport `observedVelocityWindow` from a left-register primary `W` on `{ site with demand := T }`
with swapped `(phase', wave')` to `relabelPrimaryToRight W` on `site` with `(phase, wave)`. -/
theorem observedVelocityWindow_relabel_to_right {n : ℕ} {«ι» M : Type*}
    [Fintype «ι»] [DecidableEq «ι»]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (hLbl : W.label = sampledPrimaryLabel)
    (i : «ι») (N : ℕ) (ell : {t : ℝ // 0 < t}) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ) (z : E n)
    (hobs : ({ site with demand := T }.withMaterialPhases
      (fun k => phase (Sum.swap k)) (fun k => wave (Sum.swap k))).observedVelocityWindow
      W i N ell rate τ prior z) :
    (site.withMaterialPhases phase wave).observedVelocityWindow
      (relabelPrimaryToRight W) i N ell rate τ prior z := by
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays⟩ := hobs
  refine ⟨O, fees, hO, hz, hsub, ?_, hpays⟩
  have hCar := weightCarrierTable_relabel_to_right W hLbl
    (fun k => phase k ∘ ((site.chart i).symm : E n → M)) wave
  simpa only [MixedPhysicalSite.withMaterialPhases, MixedPhysicalSite.phase,
    MixedPhysicalSite.wavelength, hCar] using htab

/-- Transport `MixedPrimaryCover` from a left-register primary `W` on `{ site with demand := T }`
to `relabelPrimaryToRight W` on `site` with `(phase, wave)`, preserving `source, body, countRate, loss`. -/
def mixedPrimaryCover_relabel_to_right {n : ℕ} {«ι» M : Type*}
    [Fintype «ι»] [DecidableEq «ι»]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (phase phase' : (ℕ ⊕ ℕ) → M → ℝ) (wave wave' : (ℕ ⊕ ℕ) → ℝ)
    (W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (cov : MixedPrimaryCover ({ site with demand := T }.withMaterialPhases phase' wave') W) :
    MixedPrimaryCover (site.withMaterialPhases phase wave) (relabelPrimaryToRight W) where
  source := cov.source
  body := cov.body
  primary := fun a => Sum.inr a.val
  closed := cov.closed
  realBody := cov.realBody
  imagBody := cov.imagBody
  label := fun _ => Or.inl rfl
  countRate := cov.countRate
  loss := cov.loss
  count := cov.count

/-- Transport a left-register Stage-0 `MaterialGridMeanData` when `Sum.inr` phases/waves are filled
in by Stage 2, preserving `count, summands, value, error` identically. -/
def materialGridMeanData_phase_wave_congr_left {n q : ℕ} {«ι» M BIdx F : Type*} {S : Type}
    [Fintype «ι»] [DecidableEq «ι»] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase₁ phase₂ : (ℕ ⊕ ℕ) → M → ℝ) (wave₁ wave₂ : (ℕ ⊕ ℕ) → ℝ)
    (hφ : ∀ k, phase₁ (.inl k) = phase₂ (.inl k)) (hλ : ∀ k, wave₁ (.inl k) = wave₂ (.inl k))
    (stage m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (hL : ∀ a k, U.label a (.inr k) = 0)
    (old : MaterialGridMeanData (q := q) tensor dual basis site phase₁ wave₁
      stage m rates raw U U U (0 : Fin 2).castSucc) :
    MaterialGridMeanData (q := q) tensor dual basis site phase₂ wave₂
      stage m rates raw U U U (0 : Fin 2).castSucc where
  count := old.count
  summands := old.summands
  value := old.value
  error := old.error
  movement := old.movement
  remaining := by
    intro a z hz k hk u v
    obtain ⟨O, read, cont, left, right, hO, hzO, hread, hle, ⟨hJetL⟩, hR⟩ := old.remaining a z hz k hk u v
    refine ⟨O, read, cont, left, right, hO, hzO, hread, hle, ⟨?_⟩, hR⟩
    have hEq : (fun x => (mixedChartLift (site.withMaterialPhases phase₂ wave₂)
        U U U (0 : Fin 2).castSucc).formalMean a (site.chart a) u v x - cont x) =
      (fun x => (mixedChartLift (site.withMaterialPhases phase₁ wave₁)
        U U U (0 : Fin 2).castSucc).formalMean a (site.chart a) u v x - cont x) := by
      funext x
      congr 1
      exact formalMean_stage0_eq_of_carrier_eq site phase₂ phase₁ wave₂ wave₁ U U rfl
        (fun b => weightCarrierTable_congr_left U hL
          (fun k => congrArg (fun f : M → ℝ => f ∘ ((site.chart b).symm : E n → M)) (hφ k).symm)
          (fun k => (hλ k).symm))
        U U U U a u v x
    rw [hEq]
    exact hJetL
  paidPosition := old.paidPosition
  paidError := old.paidError
  jets := old.jets

/-- Transport `observedVelocityWindow` for a left-register weight `U` when `Sum.inr` phases/waves
are updated. -/
theorem observedVelocityWindow_phase_wave_congr_left {n : ℕ} {«ι» M : Type*}
    [Fintype «ι»] [DecidableEq «ι»]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase₁ phase₂ : (ℕ ⊕ ℕ) → M → ℝ) (wave₁ wave₂ : (ℕ ⊕ ℕ) → ℝ)
    (hφ : ∀ k, phase₁ (.inl k) = phase₂ (.inl k)) (hλ : ∀ k, wave₁ (.inl k) = wave₂ (.inl k))
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (hL : ∀ a k, U.label a (.inr k) = 0)
    (i : «ι») (N : ℕ) (ell : {t : ℝ // 0 < t}) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ) (z : E n)
    (hobs : (site.withMaterialPhases phase₁ wave₁).observedVelocityWindow U i N ell rate τ prior z) :
    (site.withMaterialPhases phase₂ wave₂).observedVelocityWindow U i N ell rate τ prior z := by
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays⟩ := hobs
  refine ⟨O, fees, hO, hz, hsub, ?_, hpays⟩
  have hCar := weightCarrierTable_congr_left U hL
    (fun k => congrArg (fun f : M → ℝ => f ∘ ((site.chart i).symm : E n → M)) (hφ k)) hλ
  simpa only [MixedPhysicalSite.withMaterialPhases, MixedPhysicalSite.phase,
    MixedPhysicalSite.wavelength, ← hCar] using htab

/-- Transport `MixedPrimaryCover` across any phase/wave replacement (cover fields do not depend on
phases or wavelengths). -/
def mixedPrimaryCover_phase_wave_congr {n : ℕ} {«ι» M : Type*}
    [Fintype «ι»] [DecidableEq «ι»]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase₁ phase₂ : (ℕ ⊕ ℕ) → M → ℝ) (wave₁ wave₂ : (ℕ ⊕ ℕ) → ℝ)
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (cov : MixedPrimaryCover (site.withMaterialPhases phase₁ wave₁) U) :
    MixedPrimaryCover (site.withMaterialPhases phase₂ wave₂) U where
  source := cov.source
  body := cov.body
  primary := cov.primary
  closed := cov.closed
  realBody := cov.realBody
  imagBody := cov.imagBody
  label := cov.label
  countRate := cov.countRate
  loss := cov.loss
  count := cov.count

end RegisterTransport

/-! ## Section 2: Coarse Room Shrinking (`shrinkToRadius`) & Zero-Cost Demand Transport (`withDemand`) -/

section RoomTransport

/-- Shrink the radius of an `OriginalSpatialSiteRoom` from `R.radius` to any `0 < r₂ ≤ R.radius`,
keeping `center, normal, packet, forcing, ground.gate, ground.signedDomain, ground.cut` identical. -/
def originalSpatialSiteRoom_shrinkRadius {n h : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := h) site i tensor met laws bodies a xm)
    (r₂ : ℝ) (hr₂pos : 0 < r₂) (hr₂le : r₂ ≤ R.radius) :
    OriginalSpatialSiteRoom (h := h) site i tensor met laws bodies a xm where
  center := R.center
  normal := R.normal
  material := R.material
  inside := R.inside
  tensor_eq := R.tensor_eq
  metric_eq := R.metric_eq
  packet := R.packet
  sample_eq := R.sample_eq
  forcing := R.forcing
  radius := r₂
  positive := hr₂pos
  subset := (Metric.ball_subset_ball hr₂le).trans R.subset
  signed := fun z hz => R.signed z (Metric.ball_subset_ball hr₂le hz)
  source := (closure_mono (Metric.ball_subset_ball hr₂le)).trans R.source
  haar := R.haar
  compact := R.compact
  ground := {
    gate := R.ground.gate
    smoothGate := R.ground.smoothGate
    gateSupport := R.ground.gateSupport
    signedDomain := R.ground.signedDomain
    openSignedDomain := R.ground.openSignedDomain
    gateInside := R.ground.gateInside
    domainInside := R.ground.domainInside
    signed := R.ground.signed
    plateau := fun z hz => R.ground.plateau z (closure_mono (Metric.ball_subset_ball hr₂le) hz)
    cut := R.ground.cut
    smoothCut := R.ground.smoothCut
    compactCut := R.ground.compactCut
    cutSupport := R.ground.cutSupport
    unitCut := R.ground.unitCut
    compactCenter := R.ground.compactCenter.of_isClosed_subset isClosed_closure
      (closure_mono (Metric.ball_subset_ball hr₂le)) }

/-- Shrinking the radius of an `OriginalSpatialSiteRoom` preserves `OriginalRadialRoomTrace`
(both registered and unregistered), because `center, normal, packet, window` are untouched and
`active₂ ⊆ active`. -/
theorem originalRadialRoomTrace_shrinkRadius {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M]
    {«ι» : Type v} [Fintype «ι»] [DecidableEq «ι»]
    {atlas : BufferedScalarAtlas «ι» n M} {g : Reference.Draft.Metric n M}
    {refF : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n}
    {fields : ReferencePulseFields (f := refF) weight weak}
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, E n) M n hpos}
    {C : Matrix (Fin (Incidence.FundedInventory.count n))
      (Fin (Incidence.FundedInventory.colors n)) ℝ}
    {ρ sf : Incidence.OldRows.OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {code : Fin ((«D».beforePulse + 1) * Incidence.FundedInventory.colors n) → ℝ}
    {z : NativeInteger n hpos (fun _ => 0)} {mM : Incidence.MasterGroup.MasterChoices n}
    {ε : ℝ} {rawF : «D».Inputs → M → ℝ}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» rawF z mM ρ sf θ d ds ε (1 : ℝ) C code (f := refF)
      (materialPulseInterval 4).2.1.le (fun (_ : Incidence.OldRows.OldLine n) (_ : M × ℝ) => (1 : ℝ)) B'}
    {q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {basis₀ eb : Module.Basis (Fin n) ℝ (E n)}
    {chart : «ι» → M} {met : S ≃L[ℝ] StrongDual ℝ S} {radius : ℝ}
    {book : OriginalTerminalTemplates (names := inventoryMeasuredRowNames «D»)
      (atlas := atlas) (g := g) (spray := live) (q := q) (fields := fields)
      j₀ basis₀ chart met eb
      (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
      (fun _ _ k => SignedPencils.P04.nativeSamplingUnitBall k) radius}
    {δ₁ : ℝ} {hδ : 0 < δ₁} {hsmall : δ₁ ≤ radius}
    {bank : book.Anchors δ₁ hδ hsmall}
    {i : «ι»} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {xm : M} {a : ℝ}
    {R : OriginalSpatialSiteRoom (h := criticalDim n - n)
      (Hh := nominalUnitChartCore basis₀ «D» rawF z mM ρ sf θ d ds ε (1 : ℝ) C code weight
        (fun _ _ => 1) B' q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i))
      site i j₀ met
      (nativeRadialLaws (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => SignedPencils.P04.nativeSamplingUnitBall k)) a xm}
    {keepReg : Bool}
    (trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R keepReg)
    (r₂ : ℝ) (hr₂pos : 0 < r₂) (hr₂le : r₂ ≤ R.radius) :
    OriginalRadialRoomTrace (δ₁ := δ₁) bank
      (originalSpatialSiteRoom_shrinkRadius R r₂ hr₂pos hr₂le) keepReg := by
  obtain ⟨y, N, P, hx, stamp, kernel, frame, menu, hrec, labels,
    hcenter, hnormal, hread, hwin, harity, hfrozen, hsheets⟩ := trace
  refine ⟨y, N, P, hx, stamp, kernel, frame, menu, hrec, labels,
    hcenter, hnormal, hread, hwin, harity, hfrozen, ?_⟩
  intro j
  obtain ⟨read, hmp1, hmp2, hratio, hmarks⟩ := hsheets j
  refine ⟨read, hmp1, hmp2, hratio, ?_⟩
  intro part reg cc inside order z₂ θ d₀
  have hSub : Metric.ball R.center r₂ ⊆ Metric.ball R.center R.radius := Metric.ball_subset_ball hr₂le
  have hMarkEq :
      (((originalSpatialSiteRoom_shrinkRadius R r₂ hr₂pos hr₂le).dividedGaussian part reg cc
        inside order).menu (labels j)).mark θ (d₀, z₂.val) =
      ((R.dividedGaussian part reg cc (inside.trans hSub) order).menu (labels j)).mark θ (d₀, z₂.val) :=
    rfl
  rw [hMarkEq]
  exact hmarks part reg cc (inside.trans hSub) order ⟨z₂.val, hSub z₂.property⟩ θ d₀

private def nativeAngularField_withForcing {n k : ℕ} {M Mark : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Mark] [NormedSpace ℝ Mark]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N N₂ : NormalMeanChart S k F e σ}
    (hdom : N₂.domain = N.domain) (hstr : N₂.stress = N.stress)
    (hmet : N₂.metric = N.metric) (hrow : N₂.row = N.row)
    {basis : Module.Basis (Fin n) ℝ (E n)} {ξ : E n × Mark → StrongDual ℝ (E n)}
    {o : E n × Mark}
    (A : NativeAngularField N basis (fderiv ℝ N.row) ξ o) :
    NativeAngularField N₂ basis (fderiv ℝ N₂.row) ξ o where
  guard := A.guard
  isOpen_guard := A.isOpen_guard
  anchor := A.anchor
  inDomain := fun p hp => hdom.symm ▸ A.inDomain p hp
  right := A.right
  left := A.left
  hessian := A.hessian
  face := A.face
  smoothRight := A.smoothRight
  smoothLeft := A.smoothLeft
  smoothHessian := A.smoothHessian
  physical := fun p hp => by
    rw [hstr, hmet, hrow]
    exact A.physical p hp

private def materialHaarField_withForcing {n k : ℕ} {M : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N N₂ : NormalMeanChart S k F e σ}
    (hdom : N₂.domain = N.domain) (hstr : N₂.stress = N.stress)
    (hmet : N₂.metric = N.metric) (hrow : N₂.row = N.row) (hfrm : N₂.frame = N.frame)
    {eb : Module.Basis (Fin n) ℝ (E n)} {j : ℕ} {body : Set (SignedPencils.P04.NativeMarkSource 96 j)}
    {O O₂ : Set (E n)} (hsub : O₂ ⊆ O) {r : ℝ} {mark : E n → body → MeanAngularMark n}
    (H : MaterialHaarField N eb j body O r mark) :
    MaterialHaarField N₂ eb j body O₂ r mark where
  anchor := H.anchor
  frequency := H.frequency
  angular := nativeAngularField_withForcing hdom hstr hmet hrow H.angular
  offset := H.offset
  offsetSmooth := H.offsetSmooth.mono hsub
  inside := fun z hz t => H.inside z (hsub hz) t
  realizes := fun z hz t => by
    have h1 := H.realizes z (hsub hz) t
    cases N with
    | mk dom od ins supp comp buf str met row frm forc mS rS fS foS pos onto van norm sh =>
      cases N₂ with
      | mk dom2 od2 ins2 supp2 comp2 buf2 str2 met2 row2 frm2 forc2 mS2 rS2 fS2 foS2 pos2 onto2 van2 norm2 sh2 =>
        dsimp only at hdom hstr hmet hrow hfrm
        subst hdom; subst hstr; subst hmet; subst hrow; subst hfrm
        exact h1

/-- Transport a `MaterialHaarRoom` across a `NormalMeanChart.forcingPlateau` replacement onto a
smaller open ball `window₂ = Metric.ball y t₂ ⊆ P.window`. -/
def materialHaarRoom_withForcing {n : ℕ} {M Hh : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {μ : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {body : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    {N : NormalMeanChart S (criticalDim n - n) F e σ} {y : E n}
    (P : MaterialHaarRoom μ body N y)
    (forcing₂ : E n → StrongDual ℝ S) (hreg₂ : ContDiffOn ℝ ∞ forcing₂ N.domain)
    (t₂ : ℝ) (ht₂ : 0 < t₂) (hclosed : Metric.closedBall y (2 * t₂) ⊆ N.domain)
    (hwinSub : Metric.ball y t₂ ⊆ P.window) :
    MaterialHaarRoom μ body (N.forcingPlateau forcing₂ hreg₂ y t₂ ht₂ hclosed) y where
  count := P.count
  positiveCount := P.positiveCount
  sheet := P.sheet
  arity := P.arity
  mark := P.mark
  graph := P.graph
  coordinates := P.coordinates
  window := Metric.ball y t₂
  openWindow := Metric.isOpen_ball
  atCenter := Metric.mem_ball_self ht₂
  basis := P.basis
  samplingRadius := P.samplingRadius
  radius_pos := P.radius_pos
  original := fun j =>
    materialHaarField_withForcing rfl rfl rfl rfl rfl hwinSub (P.original j)
  inGraph := hwinSub.trans P.inGraph
  inDomain := hwinSub.trans P.inDomain
  mass := P.mass
  integrable := fun z hz j => P.integrable z (hwinSub hz) j
  regular := fun j => (P.regular j).mono hwinSub

/-- **Zero-Cost Demand Transport for `OriginalSpatialSiteRoom`**:
Given `R` on `site` with `256 * d₀ < R.radius` and ANY smooth symmetric tensor `T_unit`, builds an
`OriginalSpatialSiteRoom` on `site₂ := { site with demand := T_unit }` with radius `32 * d₀`,
window `Metric.ball R.center (128 * d₀) ⊆ R.packet.window`, and `ground.cut = physicalGroundCutoff n`,
preserving `center, count, sheet, arity, mark, samplingRadius, density, templateRaw, sheetPolynomial`
identically! -/
def originalSpatialSiteRoom_withDemand {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T_unit.val) (site.chart i).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius) :
    OriginalSpatialSiteRoom (h := criticalDim n - n) { site with demand := T_unit } i tensor met
      laws bodies a xm := by
  let t₂ : ℝ := 128 * (d₀ : ℝ)
  have ht₂ : 0 < t₂ := by dsimp only [t₂]; positivity
  have h2t₂Sub : Metric.closedBall R.center (2 * t₂) ⊆ Metric.ball R.center R.radius :=
    Metric.closedBall_subset_ball (by dsimp only [t₂]; linarith only [hwide])
  have hclosedDom : Metric.closedBall R.center (2 * t₂) ⊆ R.normal.domain :=
    h2t₂Sub.trans (R.subset.trans R.packet.inDomain)
  have hwinSub : Metric.ball R.center t₂ ⊆ R.packet.window :=
    (Metric.ball_subset_ball (by dsimp only [t₂]; linarith only [hwide, d₀.property])).trans R.subset
  let f₂ : E n → StrongDual ℝ S :=
    (integerFeedbackStressRead tensor) ∘ chartTensorField (site.chart i) T_unit.val
  have hf₂Reg : ContDiffOn ℝ ∞ f₂ R.normal.domain :=
    (integerFeedbackStressRead tensor).contDiff.comp_contDiffOn (hTsmooth.mono R.normal.inside)
  let N₂ := R.normal.forcingPlateau f₂ hf₂Reg R.center t₂ ht₂ hclosedDom
  let P₂ := materialHaarRoom_withForcing R.packet f₂ hf₂Reg t₂ ht₂ hclosedDom hwinSub
  have hAgree : EqOn N₂.forcing f₂ P₂.window := by
    intro z hz
    have hmem : z ∈ Metric.closedBall R.center t₂ := Metric.ball_subset_closedBall hz
    exact (R.normal.forcingPlateau_germ f₂ hf₂Reg R.center t₂ ht₂ hclosedDom z hmem).eq_of_nhds
  have hSrc : Metric.closedBall R.center (t₂ / 2) ⊆
      CenteredGaussianMenu.sourceInterior { site with demand := T_unit } i := by
    have hsubBall : Metric.closedBall R.center (t₂ / 2) ⊆ closure (Metric.ball R.center R.radius) :=
      (Metric.closedBall_subset_ball (by dsimp only [t₂]; linarith only [hwide, d₀.property])).trans
        subset_closure
    exact hsubBall.trans R.source
  have hSigned : ∀ z, ∀ hz : z ∈ P₂.window, (P₂.menu z hz).Signed := by
    intro z hz
    have hzBall : z ∈ Metric.ball R.center R.radius :=
      Metric.ball_subset_ball (by dsimp only [t₂]; linarith only [hwide, d₀.property]) hz
    exact R.signed z hzBall
  exact OriginalSpatialSiteRoom.ofFirstBall (site := { site with demand := T_unit })
    N₂ P₂ R.material R.tensor_eq R.metric_eq R.sample_eq hAgree R.haar R.compact
    t₂ ht₂ rfl hSrc hSigned

/-- Radius of `originalSpatialSiteRoom_withDemand` is literally `32 * d₀`. -/
theorem originalSpatialSiteRoom_withDemand_radius {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T_unit.val) (site.chart i).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius) :
    (originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide).radius = 32 * (d₀ : ℝ) := by
  change (128 * (d₀ : ℝ)) / 4 = 32 * (d₀ : ℝ)
  ring

/-- Ground cutoff of `originalSpatialSiteRoom_withDemand` is literally `physicalGroundCutoff n`. -/
theorem originalSpatialSiteRoom_withDemand_cut {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T_unit.val) (site.chart i).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius) :
    (originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide).ground.cut =
      physicalGroundCutoff n :=
  rfl

/-- Window inclusion: `(R.withDemand T_unit).packet.window ⊆ R.packet.window`. -/
theorem originalSpatialSiteRoom_withDemand_window_subset {n : ℕ} {L Hh M : Type*} {S : Type}
    [Fintype L] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T_unit.val) (site.chart i).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : 256 * (d₀ : ℝ) < R.radius) :
    (originalSpatialSiteRoom_withDemand R T_unit hTsmooth d₀ hwide).packet.window ⊆
      R.packet.window :=
  (Metric.ball_subset_ball (by linarith only [hwide, d₀.property])).trans R.subset

/-- Transport `ReachedGaussianPartition` from `R_coarse` (radius `32 * d₀`) to
`R₂ := R.withDemand T_unit` (identical radius `32 * d₀`), preserving `labels, width, gap, part,
amplitudeBase, PhysicalBumps R₂ d₀, chargedGridIndex`! -/
def reachedGaussianPartition_withDemand {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ∀ o : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart o) T_unit.val) (site.chart o).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (E₀c : ReachedGaussianPartition (fun xm =>
      originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ)) (by positivity)
        (by linarith only [hwide xm, d₀.property]))) :
    ReachedGaussianPartition (fun xm =>
      originalSpatialSiteRoom_withDemand (R xm) T_unit (hTsmooth (own xm)) d₀ (hwide xm)) where
  labels := E₀c.labels
  width := E₀c.width
  gap := E₀c.gap
  positiveGap := E₀c.positiveGap
  buffer := fun x => by
    have hrad := originalSpatialSiteRoom_withDemand_radius (R x) T_unit (hTsmooth (own x)) d₀ (hwide x)
    simpa only [hrad] using E₀c.buffer x
  gap_le := E₀c.gap_le
  covers := E₀c.covers
  part := E₀c.part
  subordinate := E₀c.subordinate
  sum := E₀c.sum
  charts := fun i => by
    have hrad := originalSpatialSiteRoom_withDemand_radius (R i.val) T_unit (hTsmooth (own i.val)) d₀ (hwide i.val)
    simpa only [hrad] using E₀c.charts i
  prices := E₀c.prices
  amplitudeBase := E₀c.amplitudeBase
  squares := E₀c.squares

/-- `PhysicalBumps` is preserved verbatim by `reachedGaussianPartition_withDemand`. -/
theorem reachedGaussianPartition_withDemand_bumps {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ∀ o : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart o) T_unit.val) (site.chart o).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (E₀c : ReachedGaussianPartition (fun xm =>
      originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ)) (by positivity)
        (by linarith only [hwide xm, d₀.property])))
    (w : ℝ) (hB : E₀c.PhysicalBumps _ w) :
    (reachedGaussianPartition_withDemand R T_unit hTsmooth d₀ hwide E₀c).PhysicalBumps _ w := by
  obtain ⟨hw, hw1, hbuf, hcov, hov, hsupp, hsq⟩ := hB
  refine ⟨hw, hw1, fun i => ?_, hcov, hov, hsupp, hsq⟩
  have hrad := originalSpatialSiteRoom_withDemand_radius (R i.val) T_unit (hTsmooth (own i.val)) d₀ (hwide i.val)
  simpa only [hrad] using hbuf i

/-- Exact `chargedGridPhaseData` agreement between `E₀_coarse` (used in Joint LLL before `T_unit`)
and `E₀₂ := E₀_coarse.withDemand T_unit` (used in Stage 2) on the EXACT SAME Band-1 `packets₁`! -/
theorem chargedGridPhaseData_withDemand_eq {n : ℕ} {L M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {a : ℝ} {Hh₀ : Type*}
    {laws₀ : Hh₀ → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies₀ : Hh₀ → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) tensor met
      (nativeRadialLaws laws₀) (nativeRadialBodies bodies₀) a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hTsmooth : ∀ o : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart o) T_unit.val) (site.chart o).target)
    (d₀ : {t : ℝ // 0 < t}) (hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (E₀c : ReachedGaussianPartition (fun xm =>
      originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ)) (by positivity)
        (by linarith only [hwide xm, d₀.property])))
    (order degree slots : ℕ) (step₁ : {t : ℝ // 0 < t}) (d₁ : ℝ)
    (arity : ∀ i : ↥E₀c.labels, Fin (R i.val).packet.count → ℕ)
    (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (packets₁ : ∀ i : ↥E₀c.labels, Fin (Fintype.card (E₀c.chargedGridIndex _ i step₁)) →
      RadialFixedMomentPacket (arity i) degree slots) :
    let R_c := fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ)) (by positivity)
      (by linarith only [hwide xm, d₀.property])
    let R₂ := fun xm => originalSpatialSiteRoom_withDemand (R xm) T_unit (hTsmooth (own xm)) d₀ (hwide xm)
    let E₀₂ := reachedGaussianPartition_withDemand R T_unit hTsmooth d₀ hwide E₀c
    let atoms₁ := fun i l => E₀c.radialSiteMomentAtoms R_c order i (arity i) (layout i) (packets₁ i l)
    let atoms₂ := fun i l => E₀₂.radialSiteMomentAtoms R₂ order i (arity i) (layout i) (packets₁ i l)
    ∀ k, E₀₂.chargedGridPhaseData R₂ order step₁ d₁ atoms₂ k =
      E₀c.chargedGridPhaseData R_c order step₁ d₁ atoms₁ k := by
  classical
  intro R_c R₂ E₀₂ atoms₁ atoms₂ k
  dsimp only [ReachedGaussianPartition.chargedGridPhaseData]
  let layoutAll := Σ q : (Σ i : ↥E₀c.labels, Fin (Fintype.card (E₀c.chargedGridIndex R_c i step₁))),
    Fin 1 × Fin slots
  let node := (Fintype.equivFin layoutAll).symm k
  let i := node.1.1
  let l := node.1.2
  let pick := (Fintype.equivFin (E₀c.chargedGridIndex R_c i step₁)).symm l
  let center := physicalLatticeSite (step₁ : ℝ) pick.2.val
  have hInBall : center ∈ Metric.closedBall (R_c i.val).center (E₀c.width i.val) :=
    (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₁ _).mp pick.2.property
  have hInActiveC : center ∈ (R_c i.val).active := ((E₀c.buffer i.val).2 hInBall).1
  have hInActive2 : center ∈ (R₂ i.val).active := by
    have hrad := originalSpatialSiteRoom_withDemand_radius (R i.val) T_unit (hTsmooth (own i.val)) d₀ (hwide i.val)
    change center ∈ Metric.ball (R₂ i.val).center (R₂ i.val).radius
    rw [hrad]
    exact hInActiveC
  have hGateC : (R_c i.val).ground.gate center = 1 :=
    ((R_c i.val).ground.plateau center (subset_closure hInActiveC)).eq_of_nhds
  have hGate2 : (R₂ i.val).ground.gate center = 1 :=
    ((R₂ i.val).ground.plateau center (subset_closure hInActive2)).eq_of_nhds
  -- Both `E₀₂.gaussian` and `E₀c.gaussian` evaluate `sheetPolynomial pick.1 (gate center) ...`!
  change (own i.val, center,
      ((R₂ i.val).packet.sheetPolynomial pick.1 ((R₂ i.val).ground.gate center)
        (center, ((R₂ i.val).packet.original pick.1).offset center +
          (R₂ i.val).packet.samplingRadius • ((atoms₂ i l).point node.2.2).val pick.1) d₁).frequency) =
    (own i.val, center,
      ((R_c i.val).packet.sheetPolynomial pick.1 ((R_c i.val).ground.gate center)
        (center, ((R_c i.val).packet.original pick.1).offset center +
          (R_c i.val).packet.samplingRadius • ((atoms₁ i l).point node.2.2).val pick.1) d₁).frequency)
  rw [hGate2, hGateC]
  rfl

end RoomTransport

/-! ## Section 3: Sign-Free Stage-2 Intensity Floor (`scalar₂`) & Band-1 Closure -/

section Stage2Band1

private theorem stage2_signed_of_margin {n c : ℕ} (v : Fin c → E n) {r : ℝ} (hr : 0 < r)
    (hmargin : ∀ u : E n, ‖u‖ = 1 → ∃ j, r ≤ inner ℝ (v j) u) :
    ∀ u : E n, u ≠ 0 → ∃ j, 0 < inner ℝ (v j) u := by
  intro u hu
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hunit : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  obtain ⟨j, hj⟩ := hmargin _ hunit
  refine ⟨j, ?_⟩
  have hpos : 0 < ‖u‖⁻¹ * inner ℝ (v j) u := by
    simpa only [real_inner_smul_right] using hr.trans_le hj
  by_contra! hle
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hn).le hle) hpos

private theorem exists_stage2_single_count_reserve (n c : ℕ) (hc : 0 < c)
    (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) :
    ∃ R_res : ℝ, 0 < R_res ∧
      ∀ (p : Fin c → E n), (∀ j, ‖p j‖ ≤ M₀ ^ 2) →
        (∀ u : E n, ‖u‖ = 1 → ∃ j, γ ≤ inner ℝ (p j) u) →
        ∀ (a : Fin c) (bound C : ℝ), 0 ≤ bound → R_res * (1 + bound) ≤ C →
          ∀ (vH : E n), ‖vH‖ ≤ M₀ * bound →
            (1 : ℝ) ≤ C * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) +
              inner ℝ (p a) ((matrixExponentialHessian p 0).inverse vH) := by
  classical
  letI : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  let W : Set (Fin c → E n) := {p | ∀ u : E n, u ≠ 0 → ∃ j, 0 < inner ℝ (p j) u}
  let K : Set (Fin c → E n) :=
    {p | (∀ j, ‖p j‖ ≤ M₀ ^ 2) ∧ ∀ u : E n, ‖u‖ = 1 → ∃ j, γ ≤ inner ℝ (p j) u}
  have hWopen : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hsign : ∀ u : E n, u ≠ 0 → ∃ j, 0 < inner ℝ u (p j) := fun u hu => by
      obtain ⟨j, hj⟩ := hp u hu
      exact ⟨j, by rwa [real_inner_comm]⟩
    obtain ⟨ε, r, hε, hr, hstab⟩ := finite_positive_span_stable p hsign
    filter_upwards [Metric.ball_mem_nhds p hε] with q hq
    have hdist : ‖q - p‖ < ε := by simpa only [dist_eq_norm] using hq
    have hclose (j : Fin c) : ‖q j - p j‖ ≤ ε := (norm_le_pi_norm (q - p) j).trans hdist.le
    exact stage2_signed_of_margin q hr fun u hu => by
      obtain ⟨j, hj⟩ := (hstab q hclose).1 u hu
      exact ⟨j, by rwa [real_inner_comm]⟩
  have hKcompact : IsCompact K := by
    let margins : Set (Fin c → E n) :=
      ⋂ u : {w : E n // ‖w‖ = 1}, ⋃ j : Fin c, {p : Fin c → E n | γ ≤ inner ℝ (p j) u.1}
    have hclosed : IsClosed margins :=
      isClosed_iInter fun u => isClosed_iUnion_of_finite fun j =>
        isClosed_le continuous_const ((continuous_apply j).inner continuous_const)
    have hEq : K = Metric.closedBall (0 : Fin c → E n) (M₀ ^ 2) ∩ margins := by
      ext p
      simp only [K, margins, Set.mem_setOf_eq, Set.mem_inter_iff, Metric.mem_closedBall,
        dist_zero_right, pi_norm_le_iff_of_nonneg (sq_nonneg M₀), Set.mem_iInter, Set.mem_iUnion,
        Subtype.forall]
    rw [hEq]
    exact (isCompact_closedBall _ _).inter_right hclosed
  have hKsub : K ⊆ W := fun p hp => stage2_signed_of_margin p hγ hp.2
  have hInvMomCont : ContinuousOn (fun p : Fin c → E n => matrixExponentialMomentInverse p 0) W :=
    (matrixExponentialMomentInverse_contDiffOn W hWopen id (fun _ => (0 : E n))
      (fun j => (ContinuousLinearMap.proj (R := ℝ) j).contDiff.contDiffOn) contDiffOn_const
      (fun p hp => hp)).continuousOn
  have hGramSmooth : ContDiffOn ℝ ∞ (fun p : Fin c → E n => matrixExponentialHessian p 0) W := by
    have hterm (j : Fin c) : ContDiffOn ℝ ∞
        (fun p : Fin c → E n => InnerProductSpace.rankOne ℝ (p j) (p j)) W := by
      have hpj : ContDiffOn ℝ ∞ (fun p : Fin c → E n => p j) W :=
        (ContinuousLinearMap.proj (R := ℝ) j).contDiff.contDiffOn
      have hdual := (innerSL ℝ).contDiff.comp_contDiffOn hpj
      have hrow := ((ContinuousLinearMap.smulRightL ℝ (E n) (E n)).contDiff.comp_contDiffOn hdual).clm_apply hpj
      exact hrow.congr fun p _ => ContinuousLinearMap.ext fun _ => rfl
    exact (ContDiffOn.sum (s := Finset.univ) (fun j _ => hterm j)).congr fun p _ => by
      simp only [matrixExponentialHessian, inner_zero_right, Real.exp_zero, one_smul]
  have hInvHessCont : ContinuousOn (fun p : Fin c → E n => (matrixExponentialHessian p 0).inverse) W := by
    intro p hp
    have hreg := hGramSmooth.contDiffAt (hWopen.mem_nhds hp)
    have hinv := (matrixExponentialHessian_isInvertible p hp 0).contDiffAt_map_inverse (n := ∞)
    exact (hinv.comp p hreg).continuousAt.continuousWithinAt
  have hQ_ex (a : Fin c) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ p ∈ K,
      (Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)))⁻¹ ≤ Q := by
    have hcont : ContinuousOn (fun p : Fin c → E n =>
        (Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)))⁻¹) K :=
      ((((continuous_apply a).continuousOn.inner hInvMomCont).exp).inv₀
        (fun p _ => (Real.exp_pos _).ne')).mono hKsub
    obtain ⟨B, hB⟩ := hKcompact.exists_bound_of_continuousOn hcont
    refine ⟨max 0 B, le_max_left _ _, fun p hp => ?_⟩
    have hb := hB p hp
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.exp_pos _))] at hb
    exact hb.trans (le_max_right _ _)
  choose Q hQnn hQbound using hQ_ex
  have hH_ex : ∃ Hmax : ℝ, 0 ≤ Hmax ∧ ∀ p ∈ K, ‖(matrixExponentialHessian p 0).inverse‖ ≤ Hmax := by
    obtain ⟨B, hB⟩ := hKcompact.exists_bound_of_continuousOn (hInvHessCont.mono hKsub)
    exact ⟨max 0 B, le_max_left _ _, fun p hp => (hB p hp).trans (le_max_right _ _)⟩
  obtain ⟨Hmax, hHnn, hHbound⟩ := hH_ex
  let Qmax : ℝ := ∑ a : Fin c, Q a
  have hQmaxNN : 0 ≤ Qmax := Finset.sum_nonneg fun a _ => hQnn a
  let R_res : ℝ := (1 + Qmax) * (1 + M₀ ^ 2 * Hmax * M₀)
  have hRpos : 0 < R_res := by dsimp only [R_res]; positivity
  refine ⟨R_res, hRpos, fun p hpN hpM a bound C hbound hC vH hvH => ?_⟩
  have hpK : p ∈ K := ⟨hpN, hpM⟩
  have hwPos : 0 < Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := Real.exp_pos _
  have hQa : Q a ≤ Qmax := Finset.single_le_sum (fun b _ => hQnn b) (Finset.mem_univ a)
  have hInvLe : (Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)))⁻¹ ≤ Qmax :=
    (hQbound a p hpK).trans hQa
  have hOneLe : 1 ≤ (1 + Qmax) * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := by
    have h1 : 1 ≤ Qmax * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := by
      calc (1 : ℝ) = (Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)))⁻¹ *
            Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := (inv_mul_cancel₀ hwPos.ne').symm
        _ ≤ Qmax * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) :=
            mul_le_mul_of_nonneg_right hInvLe hwPos.le
    nlinarith only [h1, hwPos]
  have hPaid : (1 + M₀ ^ 2 * Hmax * M₀) * (1 + bound) ≤
      C * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := by
    calc (1 + M₀ ^ 2 * Hmax * M₀) * (1 + bound)
        = (1 + M₀ ^ 2 * Hmax * M₀) * (1 + bound) * 1 := (mul_one _).symm
      _ ≤ (1 + M₀ ^ 2 * Hmax * M₀) * (1 + bound) *
            ((1 + Qmax) * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0))) :=
          mul_le_mul_of_nonneg_left hOneLe (by positivity)
      _ = R_res * (1 + bound) * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := by
          dsimp only [R_res]; ring
      _ ≤ C * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) :=
          mul_le_mul_of_nonneg_right hC hwPos.le
  have hResp : |inner ℝ (p a) ((matrixExponentialHessian p 0).inverse vH)| ≤
      M₀ ^ 2 * Hmax * M₀ * bound := by
    calc |inner ℝ (p a) ((matrixExponentialHessian p 0).inverse vH)|
        ≤ ‖p a‖ * ‖(matrixExponentialHessian p 0).inverse vH‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖p a‖ * (‖(matrixExponentialHessian p 0).inverse‖ * ‖vH‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ M₀ ^ 2 * (Hmax * (M₀ * bound)) :=
          mul_le_mul (hpN a) (mul_le_mul (hHbound p hpK) hvH (norm_nonneg _) hHnn)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg M₀)
      _ = M₀ ^ 2 * Hmax * M₀ * bound := by ring
  have hMargin : 1 + M₀ ^ 2 * Hmax * M₀ * bound ≤ (1 + M₀ ^ 2 * Hmax * M₀) * (1 + bound) := by
    nlinarith only [hbound, show 0 ≤ M₀ ^ 2 * Hmax * M₀ by positivity]
  linarith only [hPaid, hMargin, hResp,
    neg_abs_le (inner ℝ (p a) ((matrixExponentialHessian p 0).inverse vH))]

/-- Pure pre-state positive reserve constant covering every room sheet count `1 ≤ c ≤ sheets`,
depending strictly on `(n, sheets, M₀, γ)`. -/
def stage2UniformReserve (n sheets : ℕ) (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) : ℝ :=
  1 + ∑ c : Fin sheets,
    (exists_stage2_single_count_reserve n (c.val + 1) (Nat.succ_pos c.val) M₀ γ hM₀ hγ).choose

theorem stage2UniformReserve_pos (n sheets : ℕ) (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) :
    0 < stage2UniformReserve n sheets M₀ γ hM₀ hγ := by
  unfold stage2UniformReserve
  have hsum : 0 ≤ ∑ c : Fin sheets,
      (exists_stage2_single_count_reserve n (c.val + 1) (Nat.succ_pos c.val) M₀ γ hM₀ hγ).choose :=
    Finset.sum_nonneg fun c _ =>
      (exists_stage2_single_count_reserve n (c.val + 1) (Nat.succ_pos c.val) M₀ γ hM₀ hγ).choose_spec.1.le
  linarith

/-- **Sign-Free Stage-2 Zeroth Intensity Floor**:
For **ANY** smooth symmetric tensor `T_unit` with `‖chartTensorField (site.chart o) T_unit.val z‖ ≤ 1`
on `site.obs o` (**no positivity assumption on `T_unit`!**), choosing
`scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ * (1 + ‖integerFeedbackStressRead tensor‖)`
guarantees `1 ≤ (E₀₂.sharedTargets R₂ order scalar₂ 0).intensities ...` everywhere! -/
theorem stage2_zero_intensity_floor {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site₂ : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R₂ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site₂ (own xm) tensor met
      laws bodies r xm}
    (E₀₂ : ReachedGaussianPartition R₂)
    (order sheets : ℕ) (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ)
    (m₀ : ↥E₀₂.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R₂ i.val).packet.count)
    (hsize : ∀ i, m₀ i ≤ sheets)
    (hobs : ∀ i : ↥E₀₂.labels, (E₀₂.equation R₂ i).domain ⊆ site₂.obs (own i.val))
    (hnorm : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain,
      ‖(R₂ i.val).packet.templateRaw (slots i) z‖ ≤ M₀)
    (hmargin : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain, ∀ a : Fin (m₀ i),
      ∀ u : E n, ‖u‖ = 1 →
        let p := (R₂ i.val).packet.templateRaw (slots i) z a
        ∃ q, γ ≤ inner ℝ (p.2.1 (p.1 q)) u)
    (hUnit : ∀ o : L, ∀ z ∈ site₂.obs o, ‖chartTensorField (site₂.chart o) site₂.demand.val z‖ ≤ 1) :
    let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
      (1 + ‖integerFeedbackStressRead tensor‖)
    let G₂ := E₀₂.gaussian R₂ order
    ∀ (i : ↥E₀₂.labels) (a : Fin (R₂ i.val).packet.count) (z : (E₀₂.equation R₂ i).domain),
      (1 : ℝ) ≤ (E₀₂.sharedTargets R₂ order scalar₂ 0).intensities R₂ E₀₂ 0 scalar₂ i z
        ((G₂ i).labels z a).1 ((G₂ i).labels z a).2 := by
  classical
  intro scalar₂ G₂ i a z
  have hcntPos : 0 < m₀ i := by
    have hcard := Fintype.card_congr (slots i)
    rw [Fintype.card_fin, Fintype.card_fin] at hcard
    rw [hcard]
    exact (R₂ i.val).packet.positiveCount
  have hcsLt : m₀ i - 1 < sheets := by have := hsize i; omega
  let cIdx : Fin sheets := ⟨m₀ i - 1, hcsLt⟩
  have hcEq : cIdx.val + 1 = m₀ i := by dsimp only [cIdx]; omega
  let part := materialChartPart (site₂.chart (own i.val)) (E₀₂.part i)
  let Nd := (R₂ i.val).dividedEquation part (E₀₂.charts i).1 (E₀₂.charts i).2.1 (E₀₂.charts i).2.2.1
  let Ad := (R₂ i.val).dividedCover part (E₀₂.charts i).1 (E₀₂.charts i).2.1 (E₀₂.charts i).2.2.1
  let Gd := (R₂ i.val).dividedGaussian part (E₀₂.charts i).1 (E₀₂.charts i).2.1 (E₀₂.charts i).2.2.1 order
  let readings := (R₂ i.val).divided_template_readings part (E₀₂.charts i).1 (E₀₂.charts i).2.1
    (E₀₂.charts i).2.2.1 (slots i) order
  let a₀ : Fin (m₀ i) := (slots i).symm a
  have ha₀ : slots i a₀ = a := (slots i).apply_symm_apply a
  let H : StrongDual ℝ S := (E₀₂.equation R₂ i).readGlobalMeanTensor site₂.demand z.val
  have hReadEq : (E₀₂.sharedTargets R₂ order scalar₂ 0).intensities R₂ E₀₂ 0 scalar₂ i z
      ((G₂ i).labels z a).1 ((G₂ i).labels z a).2 =
      (Ad z).selected 0 scalar₂ H (Gd.labels z (slots i a₀)).1 (Gd.labels z (slots i a₀)).2 := by
    have hzero := E₀₂.sharedTargets_zero R₂ order scalar₂
    have htab := ((R₂ i.val).divided_table_reads part (E₀₂.charts i).1 (E₀₂.charts i).2.1
      (E₀₂.charts i).2.2.1 order scalar₂).1 z 0 H
    change (E₀₂.cover R₂ i z).selected 0 scalar₂
      ((E₀₂.equation R₂ i).readGlobalMeanTensor (E₀₂.sharedTargets R₂ order scalar₂ 0).tensorField z.val)
      ((G₂ i).labels z a).1 ((G₂ i).labels z a).2 = _
    rw [hzero, ha₀]
    exact htab.symm
  rw [hReadEq]
  let Q := (Ad z).menu (Gd.labels z (slots i a₀)).1
  let raw := (R₂ i.val).packet.templateRaw (slots i) z.val a₀
  let p : Fin (m₀ i) → E n := fun j => raw.2.1 (raw.1 j)
  have hQeq : (Ad z).selected 0 scalar₂ H (Gd.labels z (slots i a₀)).1 (Gd.labels z (slots i a₀)).2 =
      scalar₂ * Real.exp (inner ℝ (p a₀) (matrixExponentialMomentInverse p 0)) +
        inner ℝ (p a₀) ((matrixExponentialHessian p 0).inverse (raw.2.1 H)) := by
    have hcol : ∀ j : Fin (m₀ i),
        readings.coordinate z (Nd.projectMean z.val z.property (Q.column (readings.enumeration z a₀ j))) = p j := by
      intro j
      rw [← readings.column z a₀ j, ← readings.read z a₀]
    have hformula := Q.intensity_eq_in_coordinates ((Ad z).signed (Gd.labels z (slots i a₀)).1)
      (readings.enumeration z a₀) (readings.coordinate z)
      (scalar₂ * ((Ad z).guard (Gd.labels z (slots i a₀)).1) ^ 2)
      ((Ad z).mask (Gd.labels z (slots i a₀)).1) H a₀
    have hguard : (Ad z).guard (Gd.labels z (slots i a₀)).1 = 1 := (readings.guard z a₀).symm
    have hmask : (Ad z).mask (Gd.labels z (slots i a₀)).1 = 1 := (readings.mask z a₀).symm
    have hlbl : readings.enumeration z a₀ a₀ = (Gd.labels z (slots i a₀)).2 := readings.label z a₀
    have hreadH : readings.coordinate z (Nd.projectMean z.val z.property H) = raw.2.1 H :=
      (readings.read z a₀ H).symm
    have hfun : (fun j => readings.coordinate z
        (Nd.projectMean z.val z.property (Q.column (readings.enumeration z a₀ j)))) = p :=
      funext hcol
    change Q.intensity (if (0 : ℕ) = 0 then scalar₂ * ((Ad z).guard (Gd.labels z (slots i a₀)).1) ^ 2 else 0)
      ((Ad z).mask (Gd.labels z (slots i a₀)).1) H (Gd.labels z (slots i a₀)).2 = _
    rw [if_pos rfl, ← hlbl, hformula, hfun, hguard, hmask, hreadH]
    ring
  rw [hQeq]
  have hRawN : ‖raw‖ ≤ M₀ := (norm_le_pi_norm ((R₂ i.val).packet.templateRaw (slots i) z.val) a₀).trans
    (hnorm i z.val z.property)
  have hOpN : ‖raw.2.1‖ ≤ M₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hRawN)
  have hColN (j : Fin (m₀ i)) : ‖raw.1 j‖ ≤ M₀ :=
    (norm_le_pi_norm raw.1 j).trans ((le_max_left _ _).trans hRawN)
  have hpNorm (j : Fin (m₀ i)) : ‖p j‖ ≤ M₀ ^ 2 := by
    calc ‖raw.2.1 (raw.1 j)‖ ≤ ‖raw.2.1‖ * ‖raw.1 j‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₀ * M₀ := mul_le_mul hOpN (hColN j) (norm_nonneg _) hM₀
      _ = M₀ ^ 2 := (sq M₀).symm
  have hHNorm : ‖H‖ ≤ ‖integerFeedbackStressRead tensor‖ := by
    have hread := (E₀₂.equation R₂ i).readGlobalMeanTensor_eq_fixedStressRead site₂.demand z.val
    have hstr : (E₀₂.equation R₂ i).stress = tensor := (R₂ i.val).tensor_eq
    change ‖(E₀₂.equation R₂ i).readGlobalMeanTensor site₂.demand z.val‖ ≤ _
    rw [hread, hstr]
    calc ‖integerFeedbackStressRead tensor (chartTensorField (site₂.chart (own i.val)) site₂.demand.val z.val)‖
        ≤ ‖integerFeedbackStressRead tensor‖ *
            ‖chartTensorField (site₂.chart (own i.val)) site₂.demand.val z.val‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖integerFeedbackStressRead tensor‖ * 1 :=
          mul_le_mul_of_nonneg_left (hUnit (own i.val) z.val (hobs i z.property)) (norm_nonneg _)
      _ = ‖integerFeedbackStressRead tensor‖ := mul_one _
  have hvHNorm : ‖raw.2.1 H‖ ≤ M₀ * ‖integerFeedbackStressRead tensor‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hOpN hHNorm (norm_nonneg _) hM₀)
  have hResLe : (exists_stage2_single_count_reserve n (cIdx.val + 1) (Nat.succ_pos cIdx.val)
      M₀ γ hM₀ hγ).choose ≤ stage2UniformReserve n sheets M₀ γ hM₀ hγ := by
    have hle := Finset.single_le_sum
      (f := fun c : Fin sheets =>
        (exists_stage2_single_count_reserve n (c.val + 1) (Nat.succ_pos c.val) M₀ γ hM₀ hγ).choose)
      (fun c _ => (exists_stage2_single_count_reserve n (c.val + 1) (Nat.succ_pos c.val) M₀ γ hM₀ hγ).choose_spec.1.le)
      (Finset.mem_univ cIdx)
    unfold stage2UniformReserve
    linarith
  have hSpec := (exists_stage2_single_count_reserve n (cIdx.val + 1) (Nat.succ_pos cIdx.val)
    M₀ γ hM₀ hγ).choose_spec.2
  have hCge : (exists_stage2_single_count_reserve n (cIdx.val + 1) (Nat.succ_pos cIdx.val)
      M₀ γ hM₀ hγ).choose * (1 + ‖integerFeedbackStressRead tensor‖) ≤ scalar₂ :=
    mul_le_mul_of_nonneg_right hResLe (by positivity)
  -- Reindex `p : Fin (m₀ i) → E n` along `hcEq : cIdx.val + 1 = m₀ i`.
  let eFin : Fin (cIdx.val + 1) ≃ Fin (m₀ i) := finCongr hcEq
  let p' : Fin (cIdx.val + 1) → E n := p ∘ eFin
  have hp'N : ∀ j, ‖p' j‖ ≤ M₀ ^ 2 := fun j => hpNorm (eFin j)
  have hp'M : ∀ u : E n, ‖u‖ = 1 → ∃ j, γ ≤ inner ℝ (p' j) u := fun u hu => by
    obtain ⟨j, hj⟩ := hmargin i z.val z.property a₀ u hu
    exact ⟨eFin.symm j, by simpa only [p', Function.comp_apply, Equiv.apply_symm_apply] using hj⟩
  have hApply := hSpec p' hp'N hp'M (eFin.symm a₀) ‖integerFeedbackStressRead tensor‖ scalar₂
    (norm_nonneg _) hCge (raw.2.1 H) hvHNorm
  have hSame :
      scalar₂ * Real.exp (inner ℝ (p' (eFin.symm a₀)) (matrixExponentialMomentInverse p' 0)) +
        inner ℝ (p' (eFin.symm a₀)) ((matrixExponentialHessian p' 0).inverse (raw.2.1 H)) =
      scalar₂ * Real.exp (inner ℝ (p a₀) (matrixExponentialMomentInverse p 0)) +
        inner ℝ (p a₀) ((matrixExponentialHessian p 0).inverse (raw.2.1 H)) := by
    have hAux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (f : Fin k₂ → E n) (b : Fin k₂),
        let ef := finCongr hk
        scalar₂ * Real.exp (inner ℝ ((f ∘ ef) (ef.symm b)) (matrixExponentialMomentInverse (f ∘ ef) 0)) +
          inner ℝ ((f ∘ ef) (ef.symm b)) ((matrixExponentialHessian (f ∘ ef) 0).inverse (raw.2.1 H)) =
        scalar₂ * Real.exp (inner ℝ (f b) (matrixExponentialMomentInverse f 0)) +
          inner ℝ (f b) ((matrixExponentialHessian f 0).inverse (raw.2.1 H)) := by
      rintro k₁ k₂ rfl f b
      rfl
    exact hAux _ _ hcEq p a₀
  rwa [← hSame]

/-- **Stage-2 Coarse `sharedTargets` Jets & Band-1 Intensity Floor**:
Given `ForcingJet J₂ d₀ (site₂.chart o).target (site₂.obs o) (chartTensorField ... T_unit) 1`,
calls `E₀₂.paid_shared_source_jets` at `(w := d₀, v := d₀)` and proves the Band-1 (`d₁ = √(site.δ)`)
intensity floor `1/2 ≤ ∑ k : Fin (p₂ + 1), d₁^k * intensities₂ k` whenever
`site.amplitude ^ par.β * (1 + ∑ s : Fin p₂, |(fees₂ (s.val + 1)).2|) ≤ 1 / 2`! -/
theorem stage2_band1_density_floor_and_jets {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site₂ : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R₂ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site₂ (own xm) tensor met
      laws bodies r xm}
    (E₀₂ : ReachedGaussianPartition R₂)
    (stage order p₂ J₂ sheets : ℕ) (hp₂ : p₂ ≤ J₂)
    (par : PhysicalFeedbackParameters n stage)
    (hsiteExp : site₂.exponent = blockExponent stage + 2 * par.β)
    (d₀ : {t : ℝ // 0 < t}) (hd₀Eq : (d₀ : ℝ) = Real.sqrt (site₂.amplitude ^ blockExponent stage))
    (hd₀One : (d₀ : ℝ) ≤ 1)
    (bumps : E₀₂.PhysicalBumps R₂ d₀) (siteSmall : (site₂.scale : ℝ) ≤ 1)
    (rate value mass joint M₀ γ slow : ℝ)
    (positive : 0 < rate) (mpos : 1 ≤ mass) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) (oneSlow : 1 ≤ slow)
    (m₀ : ↥E₀₂.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R₂ i.val).packet.count)
    (hsize : ∀ i, m₀ i ≤ sheets)
    (hcut : ∀ i : ↥E₀₂.labels, (R₂ i.val).ground.cut = physicalGroundCutoff n)
    (hdamping : ∀ i : ↥E₀₂.labels, (R₂ i.val).packet.PolynomialGaussianBounds r rate value)
    (hangular : ∀ i : ↥E₀₂.labels, (E₀₂.gaussian R₂ order i).law₀.real Set.univ ≤ mass)
    (hdensity : ∀ (i : ↥E₀₂.labels) a, ((R₂ i.val).packet.density a : ℝ) ≤ mass)
    (hobs : ∀ i : ↥E₀₂.labels, (E₀₂.equation R₂ i).domain ⊆ site₂.obs (own i.val))
    (hnorm : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain,
      ‖(R₂ i.val).packet.templateRaw (slots i) z‖ ≤ M₀)
    (hmargin : ∀ i : ↥E₀₂.labels, ∀ z ∈ (E₀₂.equation R₂ i).domain, ∀ a : Fin (m₀ i),
      ∀ u : E n, ‖u‖ = 1 →
        let p := (R₂ i.val).packet.templateRaw (slots i) z a
        ∃ q, γ ≤ inner ℝ (p.2.1 (p.1 q)) u)
    (hraw : ∀ i : ↥E₀₂.labels,
      WeightedJetBound J₂ d₀ (E₀₂.equation R₂ i).domain ((R₂ i.val).packet.templateRaw (slots i)) slow)
    (hgauss : ∀ (i : ↥E₀₂.labels) K, K ⊆ (R₂ i.val).packet.window →
      (R₂ i.val).packet.JointCoefficientPrice J₂ d₀ K joint)
    (hDemandJet : ∀ o : L, ForcingJet J₂ d₀ (site₂.chart o).target (site₂.obs o)
      (chartTensorField (site₂.chart o) site₂.demand.val) 1) :
    let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
      (1 + ‖integerFeedbackStressRead tensor‖)
    let fees₂ := physicalSolvedSourcePrices site₂.atlas ⟨site₂.window, site₂.closed, site₂.inside⟩
      tensor J₂ sheets (‖integerFeedbackStressRead tensor‖ * 1) mass joint rate value M₀ γ slow
      scalar₂ positive hγ
    let tail₂ : ℝ := 1 + ∑ s : Fin p₂, |(fees₂ (s.val + 1)).2|
    let target₂ := E₀₂.sharedTargets R₂ order scalar₂
    let G₂ := E₀₂.gaussian R₂ order
    (∀ k ≤ J₂, ∀ i : ↥E₀₂.labels,
      WeightedJetBound (J₂ - k) d₀ (E₀₂.equation R₂ i).domain
        (fun z => (d₀ : ℝ) ^ k • (target₂ k).chartRead i z) (fees₂ k).1 ∧
      ∀ a, WeightedJetBound (J₂ - k) d₀ (E₀₂.equation R₂ i).domain
        (fun z => (d₀ : ℝ) ^ k • (target₂ k).densityRead R₂ E₀₂ order k scalar₂ i a z)
        (fees₂ k).2) ∧
    (site₂.amplitude ^ par.β * tail₂ ≤ 1 / 2 →
      ∀ (i : ↥E₀₂.labels) a (z : (E₀₂.equation R₂ i).domain),
        (1 / 2 : ℝ) ≤ ∑ k : Fin (p₂ + 1), (Real.sqrt site₂.δ) ^ k.val *
          (target₂ k.val).intensities R₂ E₀₂ k.val scalar₂ i z
            ((G₂ i).labels z a).1 ((G₂ i).labels z a).2) := by
  classical
  intro scalar₂ fees₂ tail₂ target₂ G₂
  have hfirst := E₀₂.initial_from_physical_demand R₂ order J₂ scalar₂ d₀ 1 hobs hDemandJet
  have hpaid := E₀₂.paid_shared_source_jets R₂ order J₂ scalar₂
    (‖integerFeedbackStressRead tensor‖ * 1) d₀ d₀ le_rfl hd₀One bumps siteSmall sheets
    rate value mass joint M₀ γ slow positive mpos hγ oneSlow m₀ slots hsize hcut hdamping
    hangular hdensity hnorm hmargin hraw hgauss hfirst
  refine ⟨hpaid, ?_⟩
  intro hTail i a z
  have hUnit : ∀ o : L, ∀ y ∈ site₂.obs o,
      ‖chartTensorField (site₂.chart o) site₂.demand.val y‖ ≤ 1 := fun o y hy => by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
      (hDemandJet o).2.2.2 0 (Nat.zero_le _) y hy
  have hFloor0 : (1 : ℝ) ≤ (target₂ 0).intensities R₂ E₀₂ 0 scalar₂ i z
      ((G₂ i).labels z a).1 ((G₂ i).labels z a).2 :=
    stage2_zero_intensity_floor E₀₂ order sheets M₀ γ hM₀ hγ m₀ slots hsize hobs hnorm hmargin hUnit i a z
  let d₁ : ℝ := Real.sqrt site₂.δ
  have hd₁NN : 0 ≤ d₁ := Real.sqrt_nonneg _
  have hRatioEq : d₁ / (d₀ : ℝ) = site₂.amplitude ^ par.β := by
    dsimp only [d₁]
    rw [hd₀Eq]
    have hδeq : site₂.δ = site₂.amplitude ^ blockExponent stage * (site₂.amplitude ^ par.β) ^ 2 := by
      change site₂.amplitude ^ site₂.exponent = _
      rw [hsiteExp, Real.rpow_add site₂.positive, Real.rpow_mul site₂.positive.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring_nf
    rw [hδeq, Real.sqrt_mul (Real.rpow_nonneg site₂.positive.le _),
      Real.sqrt_sq (Real.rpow_nonneg site₂.positive.le _)]
    have hd₀Pos : 0 < Real.sqrt (site₂.amplitude ^ blockExponent stage) :=
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site₂.positive _)
    field_simp [hd₀Pos.ne']
  have hRatioNN : 0 ≤ d₁ / (d₀ : ℝ) := by
    rw [hRatioEq]; exact Real.rpow_nonneg site₂.positive.le _
  have hRatioLe1 : d₁ / (d₀ : ℝ) ≤ 1 := by
    rw [hRatioEq]; exact Real.rpow_le_one site₂.positive.le site₂.small par.beta_pos.le
  let q := fun k : ℕ => (target₂ k).intensities R₂ E₀₂ k scalar₂ i z
    ((G₂ i).labels z a).1 ((G₂ i).labels z a).2
  have hTerm (s : Fin p₂) : |d₁ ^ (s.val + 1) * q (s.val + 1)| ≤
      site₂.amplitude ^ par.β * |(fees₂ (s.val + 1)).2| := by
    have hle : s.val + 1 ≤ J₂ := (Nat.succ_le_of_lt s.isLt).trans hp₂
    have hval := ((target₂ (s.val + 1)).densityRead_spec R₂ E₀₂ order (s.val + 1) scalar₂ i a).2 z
    have hnormK : (d₀ : ℝ) ^ (s.val + 1) * |q (s.val + 1)| ≤ (fees₂ (s.val + 1)).2 := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (pow_nonneg d₀.property.le _), hval, q] using
        ((hpaid (s.val + 1) hle i).2 a).2 0 (Nat.zero_le _) z.val z.property
    have hpow : (d₁ / (d₀ : ℝ)) ^ (s.val + 1) ≤ site₂.amplitude ^ par.β := by
      rw [pow_succ, ← hRatioEq]
      exact mul_le_of_le_one_left hRatioNN (pow_le_one₀ hRatioNN hRatioLe1)
    calc |d₁ ^ (s.val + 1) * q (s.val + 1)|
        = (d₁ / (d₀ : ℝ)) ^ (s.val + 1) * ((d₀ : ℝ) ^ (s.val + 1) * |q (s.val + 1)|) := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hd₁NN _), div_pow]
          field_simp [pow_ne_zero _ d₀.property.ne']
      _ ≤ site₂.amplitude ^ par.β * |(fees₂ (s.val + 1)).2| :=
          mul_le_mul hpow (hnormK.trans (le_abs_self _)) (by positivity)
            (Real.rpow_nonneg site₂.positive.le _)
  have hSumLe : |∑ s : Fin p₂, d₁ ^ (s.val + 1) * q (s.val + 1)| ≤ 1 / 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖∑ s : Fin p₂, d₁ ^ (s.val + 1) * q (s.val + 1)‖
        ≤ ∑ s : Fin p₂, ‖d₁ ^ (s.val + 1) * q (s.val + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ s : Fin p₂, site₂.amplitude ^ par.β * |(fees₂ (s.val + 1)).2| :=
          Finset.sum_le_sum fun s _ => by simpa only [Real.norm_eq_abs] using hTerm s
      _ = site₂.amplitude ^ par.β * ∑ s : Fin p₂, |(fees₂ (s.val + 1)).2| := (Finset.mul_sum ..).symm
      _ ≤ site₂.amplitude ^ par.β * tail₂ :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
            (Real.rpow_nonneg site₂.positive.le _)
      _ ≤ 1 / 2 := hTail
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  change (1 / 2 : ℝ) ≤ q 0 + ∑ s : Fin p₂, d₁ ^ (s.val + 1) * q (s.val + 1)
  linarith only [(abs_le.mp hSumLe).1, hFloor0]

/-- Explicit pre-state Stage-2 mean source coefficient, depending ONLY on the pre-state
parameters `(site.atlas, geometry, j₀, stage, m, p₂, J₂, sheets, rate, value, mass, joint, M₀, γ, slow, rowCost, inverseCost)`
(ZERO dependence on `T_unit` or `p`!). -/
def stage2MeanSourceCoeff {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {«ι» : Type v} [Fintype «ι»] [DecidableEq «ι»]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (stage m p₂ J₂ sheets : ℕ)
    (rate value mass joint M₀ γ slow rowCost inverseCost : ℝ)
    (hλPos : 0 < rate) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) : ℝ≥0 :=
  let depth := nativeGridFeedbackDepth n stage
  let grade := quarticFeedbackBase m depth (0 : Fin 2).castSucc
  let Jₘ := grade + 2
  let geometry : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
    (1 + ‖integerFeedbackStressRead j₀‖)
  let fees₂ := physicalSolvedSourcePrices site.atlas geometry j₀ J₂ sheets
    (‖integerFeedbackStressRead j₀‖ * 1) mass joint rate value M₀ γ slow scalar₂ hλPos hγ
  let invFee : ℝ := max 0 inverseCost
  let A_amp : ℝ := materialNativeAmplitudePrice site.atlas geometry (Jₘ + 2)
  let targetFee : Fin (p₂ + 1) → ℝ := fun j => (fees₂ j.val).1
  let densityFee : Fin (p₂ + 1) → ℝ := fun j => |(fees₂ j.val).2|
  let primaryFee : Fin (p₂ + 1) → ℝ := fun j =>
    (1 + mass * densityFee j) *
      band0MaterialCoeffPrice n sheets (Jₘ + 1) 0 A_amp mass joint rate value hλPos
  let meanFee : Fin (p₂ + 1) → ℝ := fun j =>
    max 0 (originalMeanGeometryFee (h := criticalDim n - n) j₀ Jₘ rowCost 2 invFee *
      ((2 : ℝ) ^ (Jₘ + 1) * (2 ^ (Jₘ + 1) * A_amp * A_amp) * targetFee j +
        ‖integerFeedbackStressRead j₀‖ * primaryFee j))
  ((physicalMaterialOverlap (n := n) M «ι» : ℝ) *
    (normalMeanChartPrice site Jₘ : ℝ) * (∑ j : Fin (p₂ + 1), meanFee j)).toNNReal

/-- **Single-Step Band-1 Stage-2 Closure (`stage2_band1_primary_and_mean_of_radial_rooms`)**:
Given ANY smooth unit-normalized fourth-order tensor `T_unit` satisfying `ForcingJet J₂ d₀ ... 1`
(at a post-`par`, pre-state `p₂, J₂` with `observer + p₂ + 5 ≤ J₂`), together with the
**already-selected Band-1 Joint-LLL packets `packets₁`** on `E₀_coarse` (built BEFORE `T_unit`),
unconditionally delivers on the **shared combined `(phase, wave)`**:
- `raw₂ : NativeGridSeedCosts` with `pricedGridParameters ... raw₂ = par` and exact loss identities,
- `P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M` strictly on `Sum.inr` (`P₀.weight.mean = 0`,
  `∀ a, P₀.label a = Finsupp.single (.inr a.val) 1`, smooth imaginary modes!),
- `src₂ : Fin P₀.weight.count → FixedGaussianMaterial site`,
- `cover₂ : MixedPrimaryCover (site.withMaterialPhases phase wave) P₀`,
- **CONCRETE `mean₀_R : MaterialGridMeanData ... { site with demand := T_unit } phase wave ... raw₂ P₀ P₀ P₀ 0`**
  with explicit `mean₀_R.value a z = (((grade + 3 : ℕ) : ℝ≥0) * (raw₂.mean 0).coefficient : ℝ) * site.δ ^ (-3/2)`
  (plugs directly into `Neon2TwoScaleFourthAssembly.materialGridMeanData_stage2_of_aux_stage0_data`!), AND
- `(site.withMaterialPhases phase wave).observedVelocityWindow P₀` for all `j : Fin 3` on both bands! -/
theorem stage2_band1_primary_and_mean_of_radial_rooms {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {«ι» : Type v} [Fintype «ι»] [DecidableEq «ι»]
    {Test : Type*} [Fintype Test]
    {codim₁ : ℕ} {BIdx F₁ : Type*} [Fintype BIdx] [DecidableEq BIdx]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (normal : Module.Basis BIdx ℝ F₁)
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {Hh₀ : Type*}
    {laws₀ : Hh₀ → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies₀ : Hh₀ → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    {own : M → «ι»} {chart : «ι» → M}
    (stage m order p₂ J₂ degree slots sheets ν : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (meanPosition meanVelocity : ℝ≥0)
    (radius rate value mass joint M₀ γ slow rowCost inverseCost angleCost coord epsAt : ℝ)
    (hradiusNN : 0 ≤ radius) (hλPos : 0 < rate) (hMassOne : 1 ≤ mass)
    (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) (hOneSlow : 1 ≤ slow) (hOneCoord : 1 ≤ coord)
    (hmean0Loss : (costs.mean 0).loss = 0) (hmeanErr : 3 * epsAt ≤ (costs.meanError 0 : ℝ))
    (hcharts : ∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (chart i))
    (hcover : ∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i))
    (par : PhysicalFeedbackParameters n stage)
    (hparEq : par = pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas
      ⟨site.window, site.closed, site.inside⟩ stage m rates
      (calibratedSpatialMomentGaussianSeedCosts costs site.atlas
        ⟨site.window, site.closed, site.inside⟩ stage m 1 1 dimension exponent 1 1 1 1))
    (hsiteExp : site.exponent = blockExponent stage + 2 * par.β)
    (hShape : quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + p₂ + 5 ≤ J₂)
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀ met
      (nativeRadialLaws laws₀) (nativeRadialBodies bodies₀) (radius * site.amplitude ^ par.β) xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (d₀ : {t : ℝ // 0 < t}) (hd₀Eq : (d₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hd₀One : (d₀ : ℝ) ≤ 1)
    (hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (E₀c : ReachedGaussianPartition (fun xm =>
      originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ)) (by positivity)
        (by linarith only [hwide xm, d₀.property])))
    (hBumpsC : E₀c.PhysicalBumps _ d₀)
    (hDemandJet : ∀ o : «ι», ForcingJet J₂ d₀ (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) T_unit.val) 1)
    (m₀ : ↥E₀c.labels → ℕ) (slotsEq : ∀ i, Fin (m₀ i) ≃ Fin (R i.val).packet.count)
    (hSize : ∀ i, m₀ i ≤ sheets)
    (hCount : ∀ i : ↥E₀c.labels, (R i.val).packet.count ≤ sheets)
    (hObsDom : ∀ i : ↥E₀c.labels,
      (E₀c.equation (fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
        (by positivity) (by linarith only [hwide xm, d₀.property])) i).domain ⊆ site.obs (own i.val))
    (hDamping : ∀ i : ↥E₀c.labels,
      (R i.val).packet.PolynomialGaussianBounds (radius * site.amplitude ^ par.β) rate value)
    (hLawMass : ∀ i : ↥E₀c.labels,
      (compactMaterialHaar (R i.val).packet.commonBody (R i.val).packet.commonHaar).real Set.univ ≤ mass)
    (hSheetMass : ∀ (i : ↥E₀c.labels) a, ((R i.val).packet.density a : ℝ) ≤ mass)
    (hRawNorm : ∀ i : ↥E₀c.labels, ∀ z ∈ (R i.val).packet.window,
      ‖(R i.val).packet.templateRaw (slotsEq i) z‖ ≤ M₀)
    (hRawMargin : ∀ i : ↥E₀c.labels, ∀ z ∈ (R i.val).packet.window, ∀ a : Fin (m₀ i),
      ∀ u : E n, ‖u‖ = 1 →
        let p := (R i.val).packet.templateRaw (slotsEq i) z a
        ∃ q, γ ≤ inner ℝ (p.2.1 (p.1 q)) u)
    (hRawJet : ∀ i : ↥E₀c.labels,
      WeightedJetBound J₂ d₀ (R i.val).packet.window ((R i.val).packet.templateRaw (slotsEq i)) slow)
    (hGaussJet : ∀ (i : ↥E₀c.labels) K, K ⊆ (R i.val).packet.window →
      (R i.val).packet.JointCoefficientPrice J₂ d₀ K joint)
    (hRowJets : ∀ i : ↥E₀c.labels,
      let Jₘ := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 2
      WeightedJetBound (Jₘ + 1) d₀ (R i.val).packet.window (R i.val).normal.row rowCost ∧
      WeightedJetBound (Jₘ + 1) d₀ (R i.val).packet.window (R i.val).normal.frame 2 ∧
      ∀ z ∈ (R i.val).packet.window, FullMetricRowJetPrice met ν inverseCost ((R i.val).normal.row z))
    (hFrozen : ∀ i : ↥E₀c.labels, ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc,
      (R i.val).packet.FrozenAngularJets (degree + 1 + k) angleCost)
    (arity : ∀ i : ↥E₀c.labels, Fin (R i.val).packet.count → ℕ)
    (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (hForward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j + 1)).toContinuousLinearMap‖ ≤ coord)
    (hBackward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j + 1)).symm.toContinuousLinearMap‖ ≤ coord)
    (hAdmits₂ : ∀ i a,
      (reachedGaussianPartition_withDemand R T_unit (fun o => (hDemandJet o).1) d₀ hwide E₀c).admitsBand
        _ order par site.exponent site.amplitude i a)
    (step₁ : {t : ℝ // 0 < t}) (hstep₁ : (step₁ : ℝ) = Real.sqrt site.δ * site.amplitude ^ par.β)
    (packets₁ : ∀ i : ↥E₀c.labels, Fin (Fintype.card (E₀c.chargedGridIndex _ i step₁)) →
      RadialFixedMomentPacket (arity i) degree slots)
    (hBudget₂ :
      let depth := nativeGridFeedbackDepth n stage
      let grade := quarticFeedbackBase m depth (0 : Fin 2).castSucc
      let geometry : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
        (1 + ‖integerFeedbackStressRead j₀‖)
      let fees₂ := physicalSolvedSourcePrices site.atlas geometry j₀ J₂ sheets
        (‖integerFeedbackStressRead j₀‖ * 1) mass joint rate value M₀ γ slow scalar₂ hλPos hγ
      let tail₂ : ℝ := 1 + ∑ s : Fin p₂, |(fees₂ (s.val + 1)).2|
      let Ngrid := fixedPrimaryMeshOrder par p₂
      let gridFee := physicalFrozenGridPairFee site.atlas geometry p₂ grade Ngrid sheets par mass
        joint rate value hλPos (fun j => (fees₂ j).2)
      let contFee := physicalPositivePrimaryPairFee site.atlas geometry p₂ grade sheets par mass
        joint rate value hλPos (fun j => (fees₂ j).2)
      let angFee := physicalMomentPairFee site.atlas geometry p₂ grade degree sheets par rate value
        mass angleCost coord hλPos fees₂
      site.amplitude ^ par.β * tail₂ ≤ 1 / 2 ∧
      (radius * site.amplitude ^ par.β) ^ (degree + 1) * angFee ≤ epsAt * site.amplitude ^ (9 / 8 : ℝ) ∧
      ((site.amplitude ^ par.β) ^ (p₂ + 1) + (site.amplitude ^ par.β) ^ Ngrid) * gridFee +
        epsAt * site.amplitude ^ (9 / 8 : ℝ) ≤ 2 * epsAt * site.amplitude ^ (9 / 8 : ℝ) ∧
      contFee * (site.amplitude ^ par.β) ^ (p₂ + 1) ≤ epsAt * site.amplitude ^ (9 / 8 : ℝ))
    (phaseL : (ℕ ⊕ ℕ) → M → ℝ) (waveL : (ℕ ⊕ ℕ) → ℝ) :
    let depth := nativeGridFeedbackDepth n stage
    let grade := quarticFeedbackBase m depth (0 : Fin 2).castSucc
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let site₂ : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M := { site with demand := T_unit }
    let R₂ := fun xm => originalSpatialSiteRoom_withDemand (R xm) T_unit (fun o => (hDemandJet o).1) d₀ (hwide xm)
    let E₀₂ := reachedGaussianPartition_withDemand R T_unit (fun o => (hDemandJet o).1) d₀ hwide E₀c
    let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
      (1 + ‖integerFeedbackStressRead j₀‖)
    let d₁ : {t : ℝ // 0 < t} := ⟨Real.sqrt site.δ, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let band₁ : site.exponent = blockExponent stage ∨ site.exponent = blockExponent stage + 2 * par.β :=
      Or.inr hsiteExp
    let atoms₂ := fun i l => E₀₂.radialSiteMomentAtoms R₂ order i (arity i) (layout i) (packets₁ i l)
    let prim₂ := fun i => E₀₂.chargedGridPrimary R₂ order p₂ scalar₂ par band₁ i d₁ step₁
    let P₀_left : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms₂ prim₂ (fun _ => (d₁ : ℝ) ^ 2), sampledPrimaryLabel⟩
    let P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := relabelPrimaryToRight P₀_left
    ∃ (raw₂ : NativeGridSeedCosts),
      pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas geometry stage m rates raw₂ = par ∧
      raw₂.primaryCount.loss = (n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent ∧
      raw₂.primary.loss = ((n : ℝ≥0) * 2 + finiteSpectralCalibration n dimension exponent) +
        quarticFeedbackOrder m depth ∧
      (∀ i, (raw₂.mean i).loss = (costs.mean i).loss) ∧
      raw₂.meanError = costs.meanError ∧
      (raw₂.mean 0).coefficient = max (costs.mean 0).coefficient
        (max (stage2MeanSourceCoeff j₀ site stage m p₂ J₂ sheets rate value mass joint M₀ γ slow
          rowCost inverseCost hλPos hM₀ hγ) (max meanPosition meanVelocity)) ∧
      let bookOut₂ := prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := codim₁) (M := M) j₀ dual normal m depth
        (fun j => (rates j).buffered) (raw₂.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
        (nativeGridCountRate «ι» n)
      ∃ (src₂ : Fin P₀.weight.count → FixedGaussianMaterial site),
        let phase : (ℕ ⊕ ℕ) → M → ℝ := fun k => match k with
          | Sum.inl a => phaseL (Sum.inl a)
          | Sum.inr b => if hb : b < P₀.weight.count then (src₂ ⟨b, hb⟩).extension.phase else phaseL (Sum.inr b)
        let wave : (ℕ ⊕ ℕ) → ℝ := fun k => match k with
          | Sum.inl a => waveL (Sum.inl a)
          | Sum.inr b => if b < P₀.weight.count then (d₁ : ℝ) ^ 2 else waveL (Sum.inr b)
        let installed := site.withMaterialPhases phase wave
        ∃ (cover₂ : MixedPrimaryCover installed P₀),
          cover₂.countRate = raw₂.primaryCount.coefficient ∧
          cover₂.loss = ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ ∧
          (cover₂.loss : ℝ) ≤ (raw₂.primaryCount.loss : ℝ) * (par.β + par.η) ∧
          P₀.weight.mean = 0 ∧
          (∀ a : Fin P₀.weight.count, P₀.label a = Finsupp.single (.inr a.val) 1) ∧
          (∀ l : Fin P₀.weight.count, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (P₀.weight.imagField l)) ∧
          (∃ mean₀_R : MaterialGridMeanData (q := codim₁) j₀ dual normal site₂ phase wave
              stage m rates raw₂ P₀ P₀ P₀ (0 : Fin 2).castSucc,
            ∀ a z, mean₀_R.value a z =
              ((((grade + 3 : ℕ) : ℝ≥0) * (raw₂.mean 0).coefficient : ℝ≥0) : ℝ) *
                site.δ ^ (-3 / 2 : ℝ)) ∧
          (∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage + 2 * par.β) →
            ∀ o : «ι», ∀ z ∈ site.obs o,
              let v : {t : ℝ // 0 < t} :=
                ⟨Real.sqrt (site.amplitude ^ y), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow P₀ o (quarticFeedbackSourceOrder m depth j) v
                (bookOut₂.2 0) (par.β + par.η) 0 z) ∧
          (∀ a, cover₂.primary a = .inr a.val) ∧
          ChargedPhaseLayout cover₂ src₂ (E₀₂.chargedGridPhaseData R₂ order step₁ (d₁ : ℝ) atoms₂) ∧
          (∀ a, (src₂ a).source = own (E₀₂.chargedGridRoom R₂ order step₁ atoms₂ a).val ∧
            (src₂ a).body = Metric.closedBall (R₂ (E₀₂.chargedGridRoom R₂ order step₁ atoms₂ a).val).center
              (E₀₂.width (E₀₂.chargedGridRoom R₂ order step₁ atoms₂ a).val) ∧
            (src₂ a).chart.symm '' cover₂.body a ⊆
              tsupport (E₀₂.amplitude R₂ (E₀₂.chargedGridRoom R₂ order step₁ atoms₂ a))) := by
  classical
  subst par
  intro depth grade geometry site₂ R₂ E₀₂ scalar₂ d₁ band₁ atoms₂ prim₂ P₀_left P₀
  let fixed := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas geometry stage m rates
    (calibratedSpatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 dimension exponent 1 1 1 1)
  let Jₘ := grade + 2
  have hp₂LeJ₂ : p₂ ≤ J₂ := by omega
  have hJmLeJ₂ : Jₘ + 1 ≤ J₂ := by omega
  have hJmSub : ∀ j ≤ p₂, Jₘ + 1 ≤ J₂ - j := fun j hj => by omega
  have hBumps₂ : E₀₂.PhysicalBumps R₂ d₀ :=
    reachedGaussianPartition_withDemand_bumps R T_unit (fun o => (hDemandJet o).1) d₀ hwide E₀c d₀ hBumpsC
  have hWinSub (i : ↥E₀₂.labels) : (R₂ i.val).packet.window ⊆ (R i.val).packet.window :=
    originalSpatialSiteRoom_withDemand_window_subset (R i.val) T_unit (hDemandJet (own i.val)).1 d₀ (hwide i.val)
  have hDomSub (i : ↥E₀₂.labels) : (E₀₂.equation R₂ i).domain ⊆ (R₂ i.val).packet.window := (R₂ i.val).subset
  have hObsDom₂ (i : ↥E₀₂.labels) : (E₀₂.equation R₂ i).domain ⊆ site₂.obs (own i.val) := by
    have hrad := originalSpatialSiteRoom_withDemand_radius (R i.val) T_unit (hDemandJet (own i.val)).1 d₀ (hwide i.val)
    simpa only [hrad] using hObsDom i
  -- 1. Build Stage-2 coarse `sharedTargets` jets and Band-1 intensity floor `≥ 1/2`.
  have hDamp₂ (i : ↥E₀₂.labels) :
      (R₂ i.val).packet.PolynomialGaussianBounds (radius * site.amplitude ^ fixed.β) rate value :=
    fun z hz => hDamping i z (hWinSub i hz)
  have hNorm₂ (i : ↥E₀₂.labels) : ∀ z ∈ (E₀₂.equation R₂ i).domain,
      ‖(R₂ i.val).packet.templateRaw (slotsEq i) z‖ ≤ M₀ := fun z hz =>
    hRawNorm i z (hWinSub i (hDomSub i hz))
  have hMargin₂ (i : ↥E₀₂.labels) : ∀ z ∈ (E₀₂.equation R₂ i).domain, ∀ a : Fin (m₀ i),
      ∀ u : E n, ‖u‖ = 1 →
        let p := (R₂ i.val).packet.templateRaw (slotsEq i) z a
        ∃ q, γ ≤ inner ℝ (p.2.1 (p.1 q)) u := fun z hz =>
    hRawMargin i z (hWinSub i (hDomSub i hz))
  have hRawJet₂ (i : ↥E₀₂.labels) :
      WeightedJetBound J₂ d₀ (E₀₂.equation R₂ i).domain ((R₂ i.val).packet.templateRaw (slotsEq i)) slow :=
    ⟨(hRawJet i).1, fun k hk z hz => (hRawJet i).2 k hk z (hWinSub i (hDomSub i hz))⟩
  have hGaussJet₂ (i : ↥E₀₂.labels) (K : Set (E n)) (hK : K ⊆ (R₂ i.val).packet.window) :
      (R₂ i.val).packet.JointCoefficientPrice J₂ d₀ K joint :=
    hGaussJet i K (hK.trans (hWinSub i))
  have hCut₂ (i : ↥E₀₂.labels) : (R₂ i.val).ground.cut = physicalGroundCutoff n := rfl
  obtain ⟨hJets₂, hFloor₂_imp⟩ :=
    stage2_band1_density_floor_and_jets E₀₂ stage order p₂ J₂ sheets hp₂LeJ₂ fixed hsiteExp
      d₀ hd₀Eq hd₀One hBumps₂ site.smallScale rate value mass joint M₀ γ slow hλPos hMassOne hM₀
      hγ hOneSlow m₀ slotsEq hSize hCut₂ hDamp₂ hLawMass hSheetMass hObsDom₂ hNorm₂ hMargin₂
      hRawJet₂ hGaussJet₂ hDemandJet
  have hFloor₂ := hFloor₂_imp hBudget₂.1
  let fees₂ := physicalSolvedSourcePrices site.atlas geometry j₀ J₂ sheets
    (‖integerFeedbackStressRead j₀‖ * 1) mass joint rate value M₀ γ slow scalar₂ hλPos hγ
  -- 2. Verify `d₁ / d₀ = site.amplitude ^ fixed.β ≤ 1` and `step₁ ≤ d₁`.
  have hRatioEq : (d₁ : ℝ) / (d₀ : ℝ) = site.amplitude ^ fixed.β := by
    change Real.sqrt site.δ / (d₀ : ℝ) = _
    rw [hd₀Eq]
    have hδeq : site.δ = site.amplitude ^ blockExponent stage * (site.amplitude ^ fixed.β) ^ 2 := by
      change site.amplitude ^ site.exponent = _
      rw [hsiteExp, Real.rpow_add site.positive, Real.rpow_mul site.positive.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring_nf
    rw [hδeq, Real.sqrt_mul (Real.rpow_nonneg site.positive.le _),
      Real.sqrt_sq (Real.rpow_nonneg site.positive.le _)]
    have hd₀Pos : 0 < Real.sqrt (site.amplitude ^ blockExponent stage) :=
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)
    field_simp [hd₀Pos.ne']
  have hd₁LeD₀ : (d₁ : ℝ) ≤ (d₀ : ℝ) := by
    have h1 : (d₁ : ℝ) / (d₀ : ℝ) ≤ 1 := by
      rw [hRatioEq]; exact Real.rpow_le_one site.positive.le site.small fixed.beta_pos.le
    exact (div_le_one d₀.property).mp h1
  have hStepRatioEq : (step₁ : ℝ) / (d₁ : ℝ) = site.amplitude ^ fixed.β := by
    rw [hstep₁]
    field_simp [d₁.property.ne']
  have hStepLeD₁ : (step₁ : ℝ) ≤ (d₁ : ℝ) := by
    rw [hstep₁]
    exact mul_le_of_le_one_right d₁.property.le
      (Real.rpow_le_one site.positive.le site.small fixed.beta_pos.le)
  -- 3. Angular + Spatial + Grid `QuarticComponentJet` bounds on Band 1 via
  --    `radial_site_moment_observer_error` and `charged_grid_component_jets_of_site_atoms`.
  have hFrozen₂ (i : ↥E₀₂.labels) (k : ℕ) (hk : k ≤ grade) :
      (R₂ i.val).packet.FrozenAngularJets (degree + 1 + k) angleCost :=
    fun j c hc => hFrozen i k hk j c (hWinSub i hc)
  have hRadNN : 0 ≤ radius * site.amplitude ^ fixed.β :=
    mul_nonneg hradiusNN (Real.rpow_nonneg site.positive.le _)
  have hAngRaw := E₀₂.radial_site_moment_observer_error R₂ order p₂ grade J₂ degree slots sheets
    hp₂LeJ₂ scalar₂ fixed band₁ site.positive rate value mass angleCost coord hλPos hRadNN
    hCount hCut₂ hDamp₂ hLawMass hSheetMass arity layout hFrozen₂ hOneCoord hForward hBackward
    d₀ hBumps₂ site.smallScale step₁ hd₁LeD₀ hd₀One hStepLeD₁ hAdmits₂ fees₂
    (fun i a k hk => (hJets₂ k (hk.trans hp₂LeJ₂) i).2 a)
    (fun i a z => by rw [E₀₂.actualStrength_eq R₂ order p₂ scalar₂ i a _ z]; exact hFloor₂ i a z)
    packets₁
  have hAngObs : ∀ o : «ι», let ob := site₂.chart o
      let sampled := fun z => ∑ i : ↥E₀₂.labels, ∑ l, (atoms₂ i l).diagonal (prim₂ i l) ob z
      let grid := fun z => ∑ i : ↥E₀₂.labels, E₀₂.chargedGridObserverMean R₂ order p₂ scalar₂ fixed band₁ i d₁ step₁ ob z
      ∀ z ∈ site₂.obs o, ∀ k ≤ grade,
        (site.amplitude ^ site.exponent) ^ k * ‖iteratedFDeriv ℝ k (sampled - grid) z‖ ≤
          epsAt * site.amplitude ^ (9 / 8 : ℝ) := by
    have hObsIn : ∀ o : «ι», site₂.obs o ⊆ CenteredGaussianMenu.sourceInterior site₂ o :=
      observed_inside_physical_source site₂ chart hcharts hcover
    intro o ob sampled grid z hz k hk
    have hpt := (hAngRaw o).2 k hk z (hObsIn o hz)
    refine hpt.trans (le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hRadNN _)) hBudget₂.2.1)
    exact (le_max_right _ _).trans (le_max_right _ _)
  let Ngrid := fixedPrimaryMeshOrder fixed p₂
  have hLeftCap :
      (((d₁ : ℝ) / (d₀ : ℝ)) ^ (p₂ + 1) + ((step₁ : ℝ) / (d₁ : ℝ)) ^ Ngrid) *
        physicalFrozenGridPairFee site₂.atlas ⟨site₂.window, site₂.closed, site₂.inside⟩ p₂ grade
          Ngrid sheets fixed mass joint rate value hλPos (fun j => (fees₂ j).2) +
        epsAt * site.amplitude ^ (9 / 8 : ℝ) ≤ (2 * epsAt) * site.amplitude ^ (9 / 8 : ℝ) := by
    rw [hRatioEq, hStepRatioEq]
    exact hBudget₂.2.2.1
  have hRightCap :
      physicalPositivePrimaryPairFee site₂.atlas ⟨site₂.window, site₂.closed, site₂.inside⟩ p₂ grade
        sheets fixed mass joint rate value hλPos (fun j => (fees₂ j).2) *
        ((d₁ : ℝ) / (d₀ : ℝ)) ^ (p₂ + 1) ≤ epsAt * site.amplitude ^ (9 / 8 : ℝ) := by
    rw [hRatioEq]
    exact hBudget₂.2.2.2
  have hComponents :=
    E₀₂.charged_grid_component_jets_of_site_atoms R₂ order p₂ grade J₂ Ngrid hShape scalar₂
      sheets hCount hCut₂ fixed band₁ site.positive rate value hλPos hDamp₂ d₀ hd₀One hBumps₂
      site.smallScale mass joint hMassOne (fun j => (fees₂ j).2) step₁ (2 * epsAt) epsAt
      (epsAt * site.amplitude ^ (9 / 8 : ℝ)) hLeftCap hRightCap hLawMass hSheetMass hGaussJet₂
      (fun i j hj => (hJets₂ j (hj.trans hp₂LeJ₂) i).2) hAdmits₂ hd₁LeD₀ hStepLeD₁ hFloor₂
      atoms₂ hAngObs
  -- 4. Prepare Stage-2 Band-1 calibrated `raw₂` and invoke receivers on `site₂` with swapped `(phase, wave)`.
  have hMassNN : 0 ≤ mass := zero_le_one.trans hMassOne
  let massNN : ℝ≥0 := ⟨mass, hMassNN⟩
  let invFee : ℝ := max 0 inverseCost
  have hInvNN : 0 ≤ invFee := le_max_left 0 inverseCost
  let A_amp : ℝ := materialNativeAmplitudePrice site.atlas geometry (Jₘ + 2)
  let targetFee : Fin (p₂ + 1) → ℝ := fun j => (fees₂ j.val).1
  let densityFee : Fin (p₂ + 1) → ℝ := fun j => |(fees₂ j.val).2|
  let primaryFee : Fin (p₂ + 1) → ℝ := fun j =>
    (1 + mass * densityFee j) *
      band0MaterialCoeffPrice n sheets (Jₘ + 1) 0 A_amp mass joint rate value hλPos
  let meanFee : Fin (p₂ + 1) → ℝ := fun j =>
    max 0 (originalMeanGeometryFee (h := criticalDim n - n) j₀ Jₘ rowCost 2 invFee *
      ((2 : ℝ) ^ (Jₘ + 1) * (2 ^ (Jₘ + 1) * A_amp * A_amp) * targetFee j +
        ‖integerFeedbackStressRead j₀‖ * primaryFee j))
  have hMeanFeeNN : ∀ j, 0 ≤ meanFee j := fun j => le_max_left _ _
  let meanSourceR : ℝ≥0 := ((physicalMaterialOverlap (n := n) M «ι» : ℝ) *
    (normalMeanChartPrice site₂ Jₘ : ℝ) * (∑ j : Fin (p₂ + 1), meanFee j)).toNNReal
  obtain ⟨hActEq, hReceivers⟩ :=
    E₀₂.charged_grid_priced_primary_receivers_calibrated (codim₁ := codim₁) R₂ dual normal
      stage m order p₂ J₂ sheets slots scalar₂ rates costs dimension exponent
      meanSourceR meanPosition meanVelocity rate value hλPos massNN massNN fees₂
      d₀ hBumps₂ site.smallScale hCount hCut₂ hDamp₂ hLawMass hSheetMass
      (fun i a j hj => (hJets₂ j (hj.trans hp₂LeJ₂) i).2 a)
  have hAtomCount : ∀ i l, (atoms₂ i l).count ≤ slots := fun _ _ => le_rfl
  let otherSwap : (ℕ ⊕ ℕ) → M → ℝ := fun k => phaseL (Sum.swap k)
  let laterSwap : (ℕ ⊕ ℕ) → ℝ := fun k => waveL (Sum.swap k)
  obtain ⟨src₂_raw, cover₂_raw, hCntEq, hLossEq, hLossLe, hLayout₂_raw, hVel_raw⟩ :=
    hReceivers site.exponent band₁ hd₁LeD₀ hAdmits₂ step₁ hstep₁ atoms₂ hAtomCount otherSwap laterSwap
  -- Cast `src₂_raw : Fin P₀_left.weight.count → FixedGaussianMaterial site₂` to `FixedGaussianMaterial site`!
  let src₂ : Fin P₀.weight.count → FixedGaussianMaterial site := fun a =>
    { source := (src₂_raw a).source, center := (src₂_raw a).center, width := (src₂_raw a).width,
      frequency := (src₂_raw a).frequency, cutoff := (src₂_raw a).cutoff,
      regular := (src₂_raw a).regular, compact := (src₂_raw a).compact,
      cosine := (src₂_raw a).cosine, sine := (src₂_raw a).sine,
      cosine_regular := (src₂_raw a).cosine_regular, sine_regular := (src₂_raw a).sine_regular,
      target := (src₂_raw a).target, window := (src₂_raw a).window }
  let phase : (ℕ ⊕ ℕ) → M → ℝ := fun k => match k with
    | Sum.inl a => phaseL (Sum.inl a)
    | Sum.inr b => if hb : b < P₀.weight.count then (src₂ ⟨b, hb⟩).extension.phase else phaseL (Sum.inr b)
  let wave : (ℕ ⊕ ℕ) → ℝ := fun k => match k with
    | Sum.inl a => waveL (Sum.inl a)
    | Sum.inr b => if b < P₀.weight.count then (d₁ : ℝ) ^ 2 else waveL (Sum.inr b)
  have hPhaseSwap : (fun k => phase (Sum.swap k)) = chargedPhaseRegister src₂_raw otherSwap := by
    funext k
    cases k with
    | inl b =>
      dsimp only [phase, Sum.swap, chargedPhaseRegister]
      split_ifs with hb
      · rfl
      · rfl
    | inr a => rfl
  have hWaveSwap : (fun k => wave (Sum.swap k)) = chargedWaveRegister P₀_left.weight.count d₁ laterSwap := by
    funext k
    cases k with
    | inl b =>
      dsimp only [wave, Sum.swap, chargedWaveRegister]
      split_ifs <;> rfl
    | inr a => rfl
  -- 5. Package calibrated `raw₂` and construct Band-1 normal sources & concrete `mean₀_left`.
  let H₀ := quarticFeedbackOrder m depth
  let massR : ℝ≥0 := ⟨Real.sqrt massNN, Real.sqrt_nonneg _⟩
  let intensityR : ℝ≥0 :=
    ⟨Real.sqrt ((massNN : ℝ) * physicalDensityPolynomialFee p₂ 0 fees₂), Real.sqrt_nonneg _⟩
  let tariffR : ℝ := (2 : ℝ) ^ (H₀ + 1) * materialNativeAmplitudePrice site.atlas geometry (H₀ + 1) *
    ((groundParameterMenu n rate value hλPos).positionPrice (H₀ + 1) : ℝ)
  let purchased := originalFirstMeanSeedCosts costs grade meanSourceR meanPosition meanVelocity
  let raw₂ := calibratedSpatialMomentGaussianSeedCosts purchased site.atlas geometry stage m
    (physicalMaterialOverlap (n := n) M «ι» * sheets) slots dimension exponent
    massR intensityR tariffR.toNNReal value.toNNReal
  have hLosses := calibrated_twoTier_seedCosts_losses site.atlas geometry stage m
    (physicalMaterialOverlap (n := n) M «ι» * sheets) slots grade dimension exponent
    meanSourceR meanPosition meanVelocity massR intensityR tariffR.toNNReal value.toNNReal costs
  have hMeanReceipt := originalFirstMeanSeedCosts_paid costs grade meanSourceR meanPosition meanVelocity
  have hRawMean0Loss : (raw₂.mean 0).loss = 0 := (hLosses.2.2.1 0).trans hmean0Loss
  have hRawMean0Bought :
      (physicalMaterialOverlap (n := n) M «ι» : ℝ) * (normalMeanChartPrice site₂ Jₘ : ℝ) *
        (∑ j : Fin (p₂ + 1), meanFee j) ≤ ((raw₂.mean 0).coefficient : ℝ) :=
    (Real.le_coe_toNNReal _).trans (show (meanSourceR : ℝ) ≤ ((raw₂.mean 0).coefficient : ℝ) from hMeanReceipt.1)
  have hRawMovement : ((grade + 3 : ℕ) : ℝ≥0) * (raw₂.mean 0).coefficient ≤ raw₂.meanMovement 0 :=
    hMeanReceipt.2.2.2.1
  have hδLeOne : site₂.δ ≤ 1 := by
    change site.amplitude ^ site.exponent ≤ 1
    rw [hsiteExp]
    exact Real.rpow_le_one site.positive.le site.small
      (by linarith only [blockExponent_pos stage, fixed.beta_pos])
  let phaseSwap := chargedPhaseRegister src₂_raw otherSwap
  let waveSwap := chargedWaveRegister P₀_left.weight.count d₁ laterSwap
  let I₁ := Fin (p₂ + 1) × ↥E₀₂.labels
  let enum : Fin (Fintype.card I₁) ≃ I₁ := (Fintype.equivFin I₁).symm
  let means₁ := fun a : Fin (Fintype.card I₁) =>
    materialScaledMean ((d₁ : ℝ) ^ (enum a).1.val) (E₀₂.triangleFields R₂ order p₂ scalar₂ (enum a).1 (enum a).2)
  let v₀ : {s : ℝ // 0 < s} := ⟨Real.sqrt (site₂.amplitude ^ blockExponent stage),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site₂.positive _)⟩
  have hv₀Eq : v₀ = d₀ := Subtype.ext hd₀Eq.symm
  have hRows₂ (i : ↥E₀₂.labels) :
      WeightedJetBound (Jₘ + 1) v₀ (E₀₂.equation R₂ i).domain (E₀₂.equation R₂ i).row rowCost := by
    rw [hv₀Eq]
    exact ⟨(hRowJets i).1.1, fun k hk z hz => (hRowJets i).1.2 k hk z (hWinSub i (hDomSub i hz))⟩
  have hFrames₂ (i : ↥E₀₂.labels) :
      WeightedJetBound (Jₘ + 1) v₀ (E₀₂.equation R₂ i).domain (E₀₂.equation R₂ i).frame 2 := by
    rw [hv₀Eq]
    exact ⟨(hRowJets i).2.1.1, fun k hk z hz => (hRowJets i).2.1.2 k hk z (hWinSub i (hDomSub i hz))⟩
  have hInverses₂ (i : ↥E₀₂.labels) : ∀ z ∈ (E₀₂.equation R₂ i).domain,
      FullMetricRowJetPrice ((E₀₂.equation R₂ i).metric z) ν invFee ((E₀₂.equation R₂ i).row z) := by
    intro z hz
    change FullMetricRowJetPrice ((R₂ i.val).normal.metric z) ν invFee ((R₂ i.val).normal.row z)
    rw [(R₂ i.val).metric_eq]
    exact fullMetricRowJetPrice_mono (le_max_right 0 inverseCost)
      ((hRowJets i).2.2 z (hWinSub i (hDomSub i hz)))
  have hTargets₂ (j : Fin (p₂ + 1)) (i : ↥E₀₂.labels) :
      WeightedJetBound (Jₘ + 1) v₀ (E₀₂.equation R₂ i).domain
        (fun z => (v₀ : ℝ) ^ j.val • (E₀₂.sharedTargets R₂ order scalar₂ j.val).chartRead i z)
        (targetFee j) := by
    rw [hv₀Eq]
    have hjLe : j.val ≤ p₂ := Nat.lt_succ_iff.mp j.isLt
    exact weightedJetBound_le_order (hJmSub j.val hjLe) (hJets₂ j.val (hjLe.trans hp₂LeJ₂) i).1
  have hDensities₂ (j : Fin (p₂ + 1)) (i : ↥E₀₂.labels) (a : Fin (R₂ i.val).packet.count) :
      WeightedJetBound (Jₘ + 1) v₀ (E₀₂.equation R₂ i).domain
        ((E₀₂.sharedTargets R₂ order scalar₂ j.val).densityRead R₂ E₀₂ order j.val scalar₂ i a)
        (densityFee j / (v₀ : ℝ) ^ j.val) := by
    rw [hv₀Eq]
    have hjLe : j.val ≤ p₂ := Nat.lt_succ_iff.mp j.isLt
    exact weightedJetBound_unscale_to_smaller (E₀₂.equation R₂ i).openDomain
      (((E₀₂.sharedTargets R₂ order scalar₂ j.val).densityRead_spec R₂ E₀₂ order j.val scalar₂ i a).1).contDiffOn
      le_rfl (weightedJetBound_le_order (hJmSub j.val hjLe) (hJets₂ j.val (hjLe.trans hp₂LeJ₂) i).2 a)
  have hGaussV₂ (i : ↥E₀₂.labels) (K : Set (E n)) (hK : K ⊆ (R₂ i.val).packet.window) :
      (R₂ i.val).packet.JointCoefficientPrice (Jₘ + 1) v₀ K joint := by
    rw [hv₀Eq]
    exact jointCoefficientPrice_mono_order_scale (R₂ i.val).packet hJmLeJ₂ le_rfl (hGaussJet₂ i K hK)
  have hCharge₂ (j : Fin (p₂ + 1)) (i : ↥E₀₂.labels) :
      originalMeanGeometryFee (h := criticalDim n - n) (E₀₂.equation R₂ i).stress Jₘ rowCost 2 invFee *
        ((2 : ℝ) ^ (Jₘ + 1) * (2 ^ (Jₘ + 1) * A_amp * A_amp) * targetFee j +
          ‖integerFeedbackStressRead (E₀₂.equation R₂ i).stress‖ * primaryFee j) ≤ meanFee j := by
    rw [(R₂ i.val).tensor_eq]
    exact le_max_right 0 _
  obtain ⟨hSources₂⟩ :=
    triangle_normal_sources_of_material_prices_at_scale (q := codim₁) E₀₂ dual normal phaseSwap waveSwap
      stage m order p₂ ν sheets scalar₂ rates raw₂ d₀ hBumps₂ site.smallScale
      hCount hCut₂ rate value mass joint hλPos hMassOne hDamp₂ hLawMass hSheetMass
      rowCost 2 invFee hInvNN targetFee densityFee meanFee (fun j => abs_nonneg _) hMeanFeeNN
      (d₁ : ℝ) d₁.property.le (hv₀Eq ▸ le_rfl) (hv₀Eq ▸ hd₀One) (hv₀Eq ▸ hd₁LeD₀) hδLeOne
      hRawMean0Loss hRows₂ hFrames₂ hInverses₂ hTargets₂ hDensities₂ hGaussV₂ hCharge₂ hRawMean0Bought
  have hAssembled : (finiteNormalMean Finset.univ means₁).field =
      (E₀₂.triangleMean R₂ order p₂ scalar₂ d₁).field := by
    funext x
    let f := fun a : I₁ => (d₁ : ℝ) ^ a.1.val • (E₀₂.triangleFields R₂ order p₂ scalar₂ a.1 a.2).field x
    change (∑ a, f (enum a)) = _
    rw [enum.sum_comp]
    change (∑ a : Fin (p₂ + 1) × ↥E₀₂.labels, f a) = _
    rw [Fintype.sum_prod_type]
    simp only [f, ReachedGaussianPartition.triangleMean, finiteNormalMean, materialScaledMean,
      Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
  let continuum : «ι» → E n → ChartForm (E n) := fun o z =>
    ∑ i : ↥E₀₂.labels, chartTensorField (site₂.chart o)
      (E₀₂.integratedRoomTensor R₂ order p₂ scalar₂ fixed band₁ i d₁).val z
  have hRealFine : site₂.exponent = blockExponent stage +
      2 * (pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site₂.atlas geometry
        stage m rates raw₂).β := by
    rw [hActEq]; exact hsiteExp
  have hObs₂ : ∀ o : «ι», site₂.obs o ⊆ CenteredGaussianMenu.sourceInterior site₂ o :=
    observed_inside_physical_source site₂ chart hcharts hcover
  have hMeanErrRaw : 2 * epsAt + epsAt ≤ (raw₂.meanError 0 : ℝ) := by
    rw [hLosses.2.2.2]; linarith only [hmeanErr]
  let mean₀_left : MaterialGridMeanData (q := codim₁) j₀ dual normal site₂ phaseSwap waveSwap
      stage m rates raw₂ P₀_left P₀_left P₀_left (0 : Fin 2).castSucc :=
    originalSiteLatticeWeight_grid_mean (q := codim₁) j₀ dual normal site₂ phaseSwap waveSwap
      stage m rates raw₂ means₁ hSources₂ atoms₂ prim₂ (fun _ => (d₁ : ℝ) ^ 2) continuum
      hRealFine hRawMean0Loss hRawMovement (by
        intro o z hz k hk u vVec
        obtain ⟨hfirst, ⟨hsecond⟩⟩ := hComponents o z hz (hObs₂ o hz) k hk u vVec
        let e := site₂.chart o
        let size := ‖u‖ * ‖vVec‖
        let hpow := site₂.amplitude ^ (9 / 8 : ℝ)
        refine ⟨(2 * epsAt) * hpow * size, epsAt * hpow * size, ?_, ?_, ?_⟩
        · change (2 * epsAt) * hpow * size + epsAt * hpow * size ≤
            ((raw₂.meanError 0 : ℝ) * site₂.amplitude ^ (1 + 1 / 8 : ℝ)) * size
          rw [show (1 + 1 / 8 : ℝ) = 9 / 8 by norm_num, ← add_mul, ← add_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hMeanErrRaw (Real.rpow_nonneg site₂.positive.le _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        · simpa only [Pi.sub_apply, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.sum_apply] using hfirst
        · let supplied := fun y => quarticPacketComponent e u vVec site₂.demand.val y -
            quarticPacketComponent e u vVec (linearStrain (I := 𝓘(ℝ, E n)) site₂.slope site₂.G
              (finiteNormalMean Finset.univ means₁).field) y - continuum o y u vVec
          let expected := fun y => (chartTensorField e site₂.demand.val y - chartTensorField e
            (linearStrain (I := 𝓘(ℝ, E n)) site₂.σ site₂.reference
              (E₀₂.triangleMean R₂ order p₂ scalar₂ d₁).field) y - continuum o y) u vVec
          have htarget : z ∈ e.target := (interior_subset (hObs₂ o hz)).1
          let V := hsecond.window ∩ e.target
          have hvo : IsOpen V := hsecond.isOpen.inter e.open_target
          have hhere : z ∈ V := ⟨hsecond.mem, htarget⟩
          have hsame : EqOn supplied expected V := by
            intro y hy
            have hmax : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
              nativeChart_mem_maximalAtlas (site₂.atlas.smoothChart o) (site₂.center o) site₂.scale
            have hstrain := mixed_divided_strain_observer site₂ (E₀₂.triangleMean R₂ order p₂ scalar₂ d₁) e hmax hy.2
            have hval : quarticPacketComponent e u vVec (linearStrain (I := 𝓘(ℝ, E n)) site₂.slope site₂.G
                (finiteNormalMean Finset.univ means₁).field) y =
                (chartTensorField e (linearStrain (I := 𝓘(ℝ, E n)) site₂.σ site₂.reference
                  (E₀₂.triangleMean R₂ order p₂ scalar₂ d₁).field) y) u vVec := by
              rw [hAssembled]
              exact congrArg (fun A : ChartForm (E n) => A u vVec) hstrain
            dsimp only [expected, supplied, ContinuousLinearMap.sub_apply]
            exact congrArg (fun b : ℝ => quarticPacketComponent e u vVec site₂.demand.val y - b - continuum o y u vVec) hval
          refine ⟨⟨V, hvo, hhere, ?_, ?_⟩⟩
          · exact (hsecond.reg.mono inter_subset_left).congr_of_mem (fun _ hy => hsame hy) hhere
          · rw [hsame.iteratedFDerivWithin (𝕜 := ℝ) k hhere]
            exact hsecond.restrict_bound hvo hhere)
  -- 6. Relabel `P₀_left → P₀` onto `Sum.inr` on the shared combined `(phase, wave)`!
  let mean₀_R := materialGridMeanData_relabel_to_right (q := codim₁) j₀ dual normal site₂ phase wave
    stage m rates raw₂ P₀_left rfl (hPhaseSwap ▸ hWaveSwap ▸ mean₀_left)
  let cover₂ := mixedPrimaryCover_relabel_to_right site T_unit phase phaseSwap wave waveSwap
    P₀_left cover₂_raw
  have hVel₂ : ∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage + 2 * fixed.β) →
      ∀ o : «ι», ∀ z ∈ site.obs o,
        let v : {t : ℝ // 0 < t} :=
          ⟨Real.sqrt (site.amplitude ^ y), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        (site.withMaterialPhases phase wave).observedVelocityWindow P₀ o
          (quarticFeedbackSourceOrder m depth j) v
          ((prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := codim₁) (M := M) j₀ dual normal m depth
            (fun j => (rates j).buffered)
            (raw₂.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
            (nativeGridCountRate «ι» n)).2 0) (fixed.β + fixed.η) 0 z := by
    intro j y hy o z hz v
    have hraw := hVel_raw j y hy o z hz
    rw [← hPhaseSwap, ← hWaveSwap] at hraw
    exact observedVelocityWindow_relabel_to_right site T_unit phase wave P₀_left rfl o
      (quarticFeedbackSourceOrder m depth j) v _ (fixed.β + fixed.η) 0 z hraw
  have hMeanVal : ∀ a z, mean₀_R.value a z =
      ((((grade + 3 : ℕ) : ℝ≥0) * (raw₂.mean 0).coefficient : ℝ≥0) : ℝ) * site.δ ^ (-3 / 2 : ℝ) := by
    intro a z
    dsimp only [mean₀_R, materialGridMeanData_relabel_to_right]
    -- `hPhaseSwap ▸ hWaveSwap ▸ mean₀_left` preserves `.value` identically (`fun _ _ => ...`).
    have hcast : ∀ (ph : (ℕ ⊕ ℕ) → M → ℝ) (wv : (ℕ ⊕ ℕ) → ℝ)
        (hph : ph = phaseSwap) (hwv : wv = waveSwap),
        (hph ▸ hwv ▸ mean₀_left).value a z = mean₀_left.value a z := by
      rintro _ _ rfl rfl; rfl
    exact (hcast _ _ hPhaseSwap hWaveSwap).trans rfl
  exact ⟨raw₂, hActEq, hLosses.1, hLosses.2.1, hLosses.2.2.1, hLosses.2.2.2, rfl,
    src₂, cover₂, hCntEq, hLossEq, hLossLe, rfl, fun _ => rfl,
    originalSiteLatticeWeight_imagSmooth atoms₂ prim₂ (fun _ => (d₁ : ℝ) ^ 2),
    ⟨mean₀_R, hMeanVal⟩, hVel₂, fun _ => rfl, hLayout₂_raw.1, hLayout₂_raw.2⟩

end Stage2Band1

#print axioms originalSiteLatticeWeight_imagSmooth
#print axioms materialGridMeanData_relabel_to_right
#print axioms observedVelocityWindow_relabel_to_right
#print axioms materialGridMeanData_phase_wave_congr_left
#print axioms originalSpatialSiteRoom_shrinkRadius
#print axioms originalRadialRoomTrace_shrinkRadius
#print axioms originalSpatialSiteRoom_withDemand
#print axioms reachedGaussianPartition_withDemand
#print axioms chargedGridPhaseData_withDemand_eq
#print axioms stage2_zero_intensity_floor
#print axioms stage2_band1_density_floor_and_jets
#print axioms stage2_band1_primary_and_mean_of_radial_rooms

end CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
