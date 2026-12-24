import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain
import CriticalEmbedding.Convergence.PhysicalCarrierObservationWindows

/-!
# Two-Band Stage-2 Register Relabeling & Left-Register Phase/Wave Invariance

Modular zero-blocker Section 1 extracted from `Neon2TwoBandStage2Bridge.lean`:
- Register relabeling (`Sum.inl ↔ Sum.inr`) for `MaterialGridMeanData`, `observedVelocityWindow`, `MixedPrimaryCover`
- Left-register phase/wave congruence for `MaterialGridMeanData`, `observedVelocityWindow`, `MixedPrimaryCover`
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 400000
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

universe u v

section RegisterTransport

/-- Right-register singleton primary label `j ↦ Finsupp.single (.inr j.val) 1`. -/
def sampledPrimaryRightLabel {N : ℕ} (j : Fin N) : (ℕ ⊕ ℕ) →₀ ℤ :=
  Finsupp.single (.inr j.val) 1

/-- Relabel a primary `MixedPhysicalWeight` onto the right register `Sum.inr` without changing its
underlying `QuarticWeight`. Definitionally matches `Neon2PrimaryMarginAndSplitGlue.relabelToRight`. -/
def relabelPrimaryToRight {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]
    (W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
  ⟨W.weight, sampledPrimaryRightLabel⟩

theorem materialIntegerPhase_congr_left {n : ℕ} {m : (ℕ ⊕ ℕ) →₀ ℤ}
    (hL : ∀ k, m (.inr k) = 0)
    {φ₁ φ₂ : (ℕ ⊕ ℕ) → E n → ℝ} {w₁ w₂ : (ℕ ⊕ ℕ) → ℝ}
    (hφ : ∀ k, φ₁ (.inl k) = φ₂ (.inl k)) (hw : ∀ k, w₁ (.inl k) = w₂ (.inl k)) (z : E n) :
    materialIntegerPhase m φ₁ w₁ z = materialIntegerPhase m φ₂ w₂ z := by
  unfold materialIntegerPhase
  change (∏ l ∈ m.support, _) = ∏ l ∈ m.support, _
  refine Finset.prod_congr rfl fun l hl => ?_
  cases l with
  | inl k => dsimp only; rw [hφ k, hw k]
  | inr k => exact False.elim ((Finsupp.mem_support_iff.mp hl) (hL k))

theorem materialIntegerPhase_single_inr_eq_swap {n : ℕ} (a : ℕ)
    (φ : (ℕ ⊕ ℕ) → E n → ℝ) (w₀ : (ℕ ⊕ ℕ) → ℝ) (z : E n) :
    materialIntegerPhase (Finsupp.single (.inr a) 1) φ w₀ z =
      materialIntegerPhase (Finsupp.single (.inl a) 1) (fun k => φ (Sum.swap k))
        (fun k => w₀ (Sum.swap k)) z := by
  unfold materialIntegerPhase
  rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
  rfl

private theorem weightCarrierTable_congr_left {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (hL : ∀ a k, W.label a (.inr k) = 0)
    {φ₁ φ₂ : (ℕ ⊕ ℕ) → E n → ℝ} {w₁ w₂ : (ℕ ⊕ ℕ) → ℝ}
    (hφ : ∀ k, φ₁ (.inl k) = φ₂ (.inl k)) (hw : ∀ k, w₁ (.inl k) = w₂ (.inl k)) :
    WeightCarrierTable.integer W.weight W.label φ₁ w₁ =
      WeightCarrierTable.integer W.weight W.label φ₂ w₂ := by
  cases W with
  | mk w lbl =>
    dsimp only [WeightCarrierTable.integer]
    congr 1
    funext j z
    exact materialIntegerPhase_congr_left (hL j) hφ hw z

private theorem weightCarrierTable_relabel_to_right {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (hLbl : W.label = sampledPrimaryLabel)
    (φ : (ℕ ⊕ ℕ) → E n → ℝ) (w₀ : (ℕ ⊕ ℕ) → ℝ) :
    WeightCarrierTable.integer (relabelPrimaryToRight W).weight (relabelPrimaryToRight W).label φ w₀ =
      WeightCarrierTable.integer W.weight W.label (fun k => φ (Sum.swap k))
        (fun k => w₀ (Sum.swap k)) := by
  cases W with
  | mk w lbl =>
    dsimp only at hLbl
    subst hLbl
    dsimp only [relabelPrimaryToRight, WeightCarrierTable.integer]
    congr 1
    funext j z
    exact materialIntegerPhase_single_inr_eq_swap j.val φ w₀ z

private theorem formalMean_stage0_eq_of_carrier_eq {n : ℕ} {«ι» M : Type*}
    [Fintype «ι»] [DecidableEq «ι»]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase₁ phase₂ : (ℕ ⊕ ℕ) → M → ℝ) (wave₁ wave₂ : (ℕ ⊕ ℕ) → ℝ)
    (w : QuarticWeight n M) (l₁ l₂ : Fin w.count → (ℕ ⊕ ℕ) →₀ ℤ)
    (hZero : ∀ i, l₁ i = 0 ↔ l₂ i = 0)
    (hEqLbl : ∀ i j, l₁ i = l₁ j ↔ l₂ i = l₂ j)
    (hAddLbl : ∀ i j, l₁ i + l₁ j = 0 ↔ l₂ i + l₂ j = 0)
    (hTab : ∀ a,
      WeightCarrierTable.integer w l₁
        (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁ =
      WeightCarrierTable.integer w l₂
        (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂)
    (V₁ Z₁ V₂ Z₂ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (a : «ι») (u v z : E n) :
    (mixedChartLift (site.withMaterialPhases phase₁ wave₁) ⟨w, l₁⟩ V₁ Z₁ (0 : Fin 2).castSucc).formalMean
        a ((site.withMaterialPhases phase₁ wave₁).chart a) u v z =
      (mixedChartLift (site.withMaterialPhases phase₂ wave₂) ⟨w, l₂⟩ V₂ Z₂ (0 : Fin 2).castSucc).formalMean
        a ((site.withMaterialPhases phase₂ wave₂).chart a) u v z := by
  have ht := hTab a
  dsimp only [mixedChartLift, MixedPhysicalSite.withMaterialPhases,
    MixedPhysicalSite.phase, MixedPhysicalSite.wavelength] at ht ⊢
  change quarticPacketComponent (site.chart a) u v site.demand.val z -
      formalTrigMean (physicalGramCoefficients
        (LiftedWeightCarriers.integer w l₁ (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁)
        (LiftedWeightCarriers.integer w l₁ (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁)
        (site.chart a) z u v) =
    quarticPacketComponent (site.chart a) u v site.demand.val z -
      formalTrigMean (physicalGramCoefficients
        (LiftedWeightCarriers.integer w l₂ (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂)
        (LiftedWeightCarriers.integer w l₂ (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂)
        (site.chart a) z u v)
  congr 1
  rw [physicalGramCoefficients_mean, physicalGramCoefficients_mean]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hSame :
      jointVelocityLabels
          (LiftedWeightCarriers.integer w l₁ (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁)
          (LiftedWeightCarriers.integer w l₁ (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁) i =
        jointVelocityLabels
          (LiftedWeightCarriers.integer w l₁ (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁)
          (LiftedWeightCarriers.integer w l₁ (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁) j ↔
      jointVelocityLabels
          (LiftedWeightCarriers.integer w l₂ (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂)
          (LiftedWeightCarriers.integer w l₂ (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂) i =
        jointVelocityLabels
          (LiftedWeightCarriers.integer w l₂ (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂)
          (LiftedWeightCarriers.integer w l₂ (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂) j := by
    rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
      simp [jointVelocityLabels, LiftedWeightCarriers.slotLabel, LiftedWeightCarriers.integer,
        hZero, hEqLbl, eq_comm]
  have hOpp :
      jointVelocityLabels
          (LiftedWeightCarriers.integer w l₁ (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁)
          (LiftedWeightCarriers.integer w l₁ (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁) i +
        jointVelocityLabels
          (LiftedWeightCarriers.integer w l₁ (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁)
          (LiftedWeightCarriers.integer w l₁ (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁) j = 0 ↔
      jointVelocityLabels
          (LiftedWeightCarriers.integer w l₂ (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂)
          (LiftedWeightCarriers.integer w l₂ (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂) i +
        jointVelocityLabels
          (LiftedWeightCarriers.integer w l₂ (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂)
          (LiftedWeightCarriers.integer w l₂ (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂) j = 0 := by
    rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
      simp [jointVelocityLabels, LiftedWeightCarriers.slotLabel, LiftedWeightCarriers.integer,
        hZero, hAddLbl]
  have hL :
      jointLeftVelocity (B := w)
          (WeightCarrierTable.integer w l₁ (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁)
          (site.chart a) z u i =
        jointLeftVelocity (B := w)
          (WeightCarrierTable.integer w l₂ (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂)
          (site.chart a) z u i :=
    congrArg (fun T => jointLeftVelocity (B := w) T (site.chart a) z u i) ht
  have hR :
      jointRightVelocity (A := w)
          (WeightCarrierTable.integer w l₁ (fun k => phase₁ k ∘ ((site.chart a).symm : E n → M)) wave₁)
          (site.chart a) z v j =
        jointRightVelocity (A := w)
          (WeightCarrierTable.integer w l₂ (fun k => phase₂ k ∘ ((site.chart a).symm : E n → M)) wave₂)
          (site.chart a) z v j :=
    congrArg (fun T => jointRightVelocity (A := w) T (site.chart a) z v j) ht
  simp only [hSame, hOpp, hL, hR]

private theorem fullVelocityJetTable_congr_carrier {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {W : QuarticWeight n M} {T₁ T₂ : WeightCarrierTable W} (hT : T₁ = T₂)
    {ob : OpenPartialHomeomorph M (E n)} {N : ℕ} {ell : {t : ℝ // 0 < t}} {U Z : Set (E n)}
    {cost : Option (Fin W.count) → ℝ}
    (h : FullVelocityJetTable T₁ ob N ell U Z cost) :
    FullVelocityJetTable T₂ ob N ell U Z cost :=
  hT ▸ h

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
        (0 : Fin 2).castSucc).formalMean a ((site.withMaterialPhases phase wave).chart a) u v x - cont x) =
      (fun x => (mixedChartLift (site.withMaterialPhases (fun k => phase (Sum.swap k))
          (fun k => wave (Sum.swap k))) W W W (0 : Fin 2).castSucc).formalMean
        a ((site.withMaterialPhases (fun k => phase (Sum.swap k))
          (fun k => wave (Sum.swap k))).chart a) u v x - cont x) := by
      funext x
      congr 1
      exact formalMean_stage0_eq_of_carrier_eq site phase (fun k => phase (Sum.swap k))
        wave (fun k => wave (Sum.swap k)) W.weight sampledPrimaryRightLabel W.label
        (fun i => by
          rw [hLbl]
          simp [sampledPrimaryRightLabel, sampledPrimaryLabel])
        (fun i j => by
          rw [hLbl]
          simp [sampledPrimaryRightLabel, sampledPrimaryLabel, Finsupp.single_left_inj (by norm_num : (1 : ℤ) ≠ 0)])
        (fun i j => by
          rw [hLbl]
          constructor
          · intro h
            have h1 := congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (.inr i.val)) h
            simp only [sampledPrimaryRightLabel, Finsupp.add_apply, Finsupp.single_apply,
              Finsupp.zero_apply, ↓reduceIte] at h1
            split_ifs at h1 <;> omega
          · intro h
            have h1 := congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (.inl i.val)) h
            simp only [sampledPrimaryLabel, Finsupp.add_apply, Finsupp.single_apply,
              Finsupp.zero_apply, ↓reduceIte] at h1
            split_ifs at h1 <;> omega)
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
  exact fullVelocityJetTable_congr_carrier hCar.symm htab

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
    (hφ : ∀ k, phase₁ (.inl k) = phase₂ (.inl k)) (hw : ∀ k, wave₁ (.inl k) = wave₂ (.inl k))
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
        U U U (0 : Fin 2).castSucc).formalMean a ((site.withMaterialPhases phase₂ wave₂).chart a) u v x - cont x) =
      (fun x => (mixedChartLift (site.withMaterialPhases phase₁ wave₁)
        U U U (0 : Fin 2).castSucc).formalMean a ((site.withMaterialPhases phase₁ wave₁).chart a) u v x - cont x) := by
      funext x
      congr 1
      exact formalMean_stage0_eq_of_carrier_eq site phase₂ phase₁ wave₂ wave₁ U.weight U.label U.label
        (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
        (fun b => weightCarrierTable_congr_left U hL
          (fun k => congrArg (fun f : M → ℝ => f ∘ ((site.chart b).symm : E n → M)) (hφ k).symm)
          (fun k => (hw k).symm))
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
    (hφ : ∀ k, phase₁ (.inl k) = phase₂ (.inl k)) (hw : ∀ k, wave₁ (.inl k) = wave₂ (.inl k))
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (hL : ∀ a k, U.label a (.inr k) = 0)
    (i : «ι») (N : ℕ) (ell : {t : ℝ // 0 < t}) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ) (z : E n)
    (hobs : (site.withMaterialPhases phase₁ wave₁).observedVelocityWindow U i N ell rate τ prior z) :
    (site.withMaterialPhases phase₂ wave₂).observedVelocityWindow U i N ell rate τ prior z := by
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays⟩ := hobs
  refine ⟨O, fees, hO, hz, hsub, ?_, hpays⟩
  have hCar := weightCarrierTable_congr_left U hL
    (fun k => congrArg (fun f : M → ℝ => f ∘ ((site.chart i).symm : E n → M)) (hφ k)) hw
  exact fullVelocityJetTable_congr_carrier hCar htab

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

end CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
