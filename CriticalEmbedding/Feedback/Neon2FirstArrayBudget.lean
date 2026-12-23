import GlobalEmbedding.Offline.LocalKernelGain
import CriticalEmbedding.Convergence.PhysicalComparisonFirstArray
import CriticalEmbedding.Convergence.BufferedPairMoments
import CriticalEmbedding.Convergence.PhysicalAnalyticClass
import CriticalEmbedding.Installation.Bridges
import CriticalEmbedding.Installation.FirstJetClass

/-! First-array estimates and power bounds independent of the order ladder. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2HighOrderRoomJets

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.FirstJetClass
open CriticalEmbedding.Correction.Phase1

/-- High-order first-array table without requiring `chartComparisonDemand` at order `N`. -/
def FirstArrayOrderAt {n : ℕ} {M «ι» : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → E n) (s : {r : ℝ // 0 < r})
    (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F : M → E (criticalDim n)) (μ L α ρ : ℝ) (r N : ℕ)
    (p : PhysicalIterationState (n := n) (M := M)) : Prop :=
  let w := p.width * p.amplitude ^ (B r).ε
  let σ := (s : ℝ) * μ
  let demand := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  PhysicalAnalyticState A c s B g F μ L α ρ r p ∧
  ∀ i z, z ∈ A.observationSet c s i →
    ∀ j : ℕ, 2 ≤ j → j ≤ N →
      w ^ (j - 1) * ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s (B r).grade w μ F p.position demand i) z‖ ≤ 1

/-- Drop-in replacement for `normalized_native_shape_budget_at_source_order` requiring ONLY
`FirstArrayOrderAt` (zero `chartComparisonDemand` hypothesis!). -/
theorem FirstArrayOrderAt.shape_budget {n : ℕ} {M «ι» : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    {atlas : BufferedScalarAtlas «ι» n M} {c : «ι» → E n} {s : {r : ℝ // 0 < r}}
    (small : (s : ℝ) ≤ 1) {blocks : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {F : M → E (criticalDim n)} {μ L α low : ℝ} {stage order : ℕ}
    {state : PhysicalIterationState (n := n) (M := M)}
    (paid : FirstArrayOrderAt atlas c s blocks g F μ L α low stage order state)
    (m : ℕ) (grade : m + 1 ≤ order) (v : {r : ℝ // 0 < r})
    (unit : (v : ℝ) ≤ 1) (fit : m ≤ 1 ∨ (v : ℝ) ≤ state.width * state.amplitude ^ (blocks stage).ε)
    (i : «ι») (B : Set (E n)) (observed : B ⊆ atlas.observationSet c s i) :
    let w := state.width * state.amplitude ^ (blocks stage).ε
    let σ := (s : ℝ) * μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let pair := smoothedCorrectionPair (blocks stage).grade w native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : E n → M)) (c i) s
    let T := fderiv ℝ fn
    let P := max L 1
    (∀ x ∈ B, T x ∈ firstJets L α) ∧ WeightedJetBound m v B T P ∧
    (∀ k ≤ m, ∀ x ∈ B, (v : ℝ) ^ k * (|μ⁻¹| * ‖iteratedFDeriv ℝ (k + 2) fn x‖) ≤ |μ⁻¹| * P) := by
  intro w σ current demand native pair Fbar fn T P
  have hw : 0 < w := mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)
  have tables := paid.1.native_tables small
  have pairEq : pair = smoothedCorrectionPair (blocks stage).grade ((s : ℝ) * w)
      atlas.part atlas.chart atlas.cutoff state.position demand :=
    smoothedCorrectionPair_eq_physical atlas c s (blocks stage).grade hw state.position demand
  have hP : 0 ≤ P := zero_le_one.trans (le_max_right _ _)
  have source {t : ℕ} (ord : t ≤ m + 1) (ht : t ≤ order) (x : E n) (hx : x ∈ B) :
      (v : ℝ) ^ (t - 1) * ‖iteratedFDeriv ℝ t T x‖ ≤ P := by
    by_cases smallOrder : t ≤ 2
    · have bound : ‖iteratedFDeriv ℝ t T x‖ ≤ L := (tables.2.2 i x (observed hx)).2.1 t smallOrder
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le unit)).trans
        (bound.trans (le_max_left _ _))
    · have within : (v : ℝ) ≤ w := fit.resolve_left (by omega)
      have bound0 := paid.2 i x (observed hx) t (by omega) ht
      have hArr : physicalComparisonFirstArray atlas c s (blocks stage).grade w μ F state.position demand i = T := by
        dsimp only [physicalComparisonFirstArray, T, fn, Fbar]
        rw [pairEq]
      rw [hArr] at bound0
      exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le within (t - 1))
        (norm_nonneg _)).trans bound0).trans (le_max_right _ _)
  refine ⟨fun x hx => (tables.2.2 i x (observed hx)).1, ⟨hP, ?_⟩, ?_⟩
  · intro k hk x hx
    have exponent : (v : ℝ) ^ k ≤ (v : ℝ) ^ (k - 1) :=
      pow_le_pow_of_le_one v.property.le unit (Nat.sub_le _ _)
    exact (mul_le_mul_of_nonneg_right exponent (norm_nonneg _)).trans
      (source (by omega) (by omega : k ≤ order) x hx)
  · intro k hk x hx
    have fromTable := source (by omega) (by omega : k + 1 ≤ order) x hx
    have h : (v : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 2) fn x‖ ≤ P := by
      simpa only [T, norm_iteratedFDeriv_fderiv, Nat.add_sub_cancel] using fromTable
    calc
      _ = |μ⁻¹| * ((v : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 2) fn x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

end CriticalEmbedding.Feedback.Neon2HighOrderRoomJets

namespace CriticalEmbedding.Feedback.Neon2MainStageOrders

local notation "Pos" => {s : ℝ // 0 < s}

section RpowHelpers

/-- Elementary pre-state `rpow` absorption cap: for any `C : ℝ`, `α > 0`, `δ > 0`,
produces `cap : Pos` with `(cap : ℝ) < 1` such that `∀ 0 < h ≤ cap, C * h ^ α ≤ δ`. -/
theorem rpow_absorb_cap_le (C α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ cap : Pos, (cap : ℝ) < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) → C * h ^ α ≤ δ := by
  let B : ℝ := max 2 (max 0 C / δ + 1)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hBpos : 0 < B := by linarith only [hB2]
  have hBgt1 : 1 < B := by linarith only [hB2]
  let cVal : ℝ := B⁻¹ ^ (α⁻¹)
  have hcPos : 0 < cVal := Real.rpow_pos_of_pos (inv_pos.mpr hBpos) _
  have hcLt1 : cVal < 1 :=
    Real.rpow_lt_one (inv_nonneg.mpr hBpos.le) ((inv_lt_one₀ hBpos).mpr hBgt1) (inv_pos.mpr hα)
  refine ⟨⟨cVal, hcPos⟩, hcLt1, fun h hh hle => ?_⟩
  have hPow : h ^ α ≤ B⁻¹ := by
    calc
      h ^ α ≤ cVal ^ α := Real.rpow_le_rpow hh.le hle hα.le
      _ = (B⁻¹) ^ (α⁻¹ * α) := by dsimp only [cVal]; rw [← Real.rpow_mul (inv_nonneg.mpr hBpos.le)]
      _ = B⁻¹ := by rw [inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have hCB : max 0 C ≤ B * δ := by
    have h1 : max 0 C / δ + 1 ≤ B := le_max_right _ _
    have h2 : max 0 C + δ ≤ B * δ := by
      have hm := mul_le_mul_of_nonneg_right h1 hδ.le
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hδ.ne'] at hm
    linarith only [h2, hδ]
  calc
    C * h ^ α ≤ max 0 C * h ^ α :=
      mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.rpow_nonneg hh.le _)
    _ ≤ max 0 C * B⁻¹ := mul_le_mul_of_nonneg_left hPow (le_max_left 0 C)
    _ ≤ (B * δ) * B⁻¹ := mul_le_mul_of_nonneg_right hCB (inv_nonneg.mpr hBpos.le)
    _ = δ := by rw [mul_right_comm, mul_inv_cancel₀ hBpos.ne', one_mul]

end RpowHelpers

end CriticalEmbedding.Feedback.Neon2MainStageOrders
