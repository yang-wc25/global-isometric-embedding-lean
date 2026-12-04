import CriticalEmbedding.Correction.Phase1.NativeMetricBridge
import Mathlib.Tactic.FieldSimp

/-!
# Actual smoothing-history term in a material chart

The last term in TeX 3278–3288 evaluates the true symmetric cross tensor
on the difference of the displacement and its smoothed displacement. Both
arguments carry the physical scale. Pulling back the two tangent slots and
dividing by the square of that scale gives the native cross component.
-/

noncomputable section
set_option autoImplicit false

open Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped RealInnerProductSpace ContDiff

namespace CriticalEmbedding.Correction.Phase1

variable {E B H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace H]
  {I : ModelWithCorners ℝ B H} [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}
local notation "Ambient" => EuclideanSpace ℝ (Fin N)

/-- The physical cross tensor, including both actual source-chart derivatives
and the inverse squared tensor scale. -/
def physicalHistoryCrossComponent (s : ℝ) (c : E → M) (Werr V : M → Ambient)
    (u v y : E) : ℝ :=
  let ξ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
  let Dc := mfderiv 𝓘(ℝ, E) I c y
  (s^2)⁻¹ * metricCrossTerm (I := I) (s • Werr) (s • V) (c y) (Dc (ξ u)) (Dc (ξ v))

private theorem scaled_history_velocity (A : M → Ambient) (s : ℝ) (z : M)
    (hA : MDifferentiableAt I 𝓘(ℝ, Ambient) A z) (u : TangentSpace I z) :
    mvfderiv I (s • A) z u = s • mvfderiv I A z u :=
  DFunLike.congr_fun (const_smul_mfderiv hA s) u

theorem physical_history_cross_eq_native {O : Set E} (hO : IsOpen O) {y : E} (hy : y ∈ O)
    (s : ℝ) (hs : s ≠ 0) (c : E → M) (Werr V : M → Ambient)
    (hc : MDifferentiableAt 𝓘(ℝ, E) I c y)
    (hW : MDifferentiableAt I 𝓘(ℝ, Ambient) Werr (c y))
    (hV : MDifferentiableAt I 𝓘(ℝ, Ambient) V (c y)) (u v : E) :
    physicalHistoryCrossComponent (I := I) s c Werr V u v y =
      nativeCrossComponent (Werr ∘ c) (V ∘ c) u v y := by
  rw [native_cross_component_eq_pairs hO hy]
  let ξ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
  let T := mfderiv 𝓘(ℝ, E) I c y
  change (s^2)⁻¹ * (⟪mvfderiv I (s • Werr) (c y) (T (ξ u)), mvfderiv I (s • V) (c y) (T (ξ v))⟫ +
      ⟪mvfderiv I (s • V) (c y) (T (ξ u)), mvfderiv I (s • Werr) (c y) (T (ξ v))⟫) =
    ⟪nativeVelocityOn O (Werr ∘ c) u y, nativeVelocityOn O (V ∘ c) v y⟫ +
      ⟪nativeVelocityOn O (V ∘ c) u y, nativeVelocityOn O (Werr ∘ c) v y⟫
  simp only [scaled_history_velocity Werr s (c y) hW, scaled_history_velocity V s (c y) hV,
    nativeVelocityOn_comp_chart hO hy Werr c hW hc, nativeVelocityOn_comp_chart hO hy V c hV hc,
    real_inner_smul_left, real_inner_smul_right]
  dsimp only [T, ξ]
  field_simp [hs]

/-- Equality of each actual derivative grade over the open material buffer. -/
theorem physical_history_cross_jet_eq {O : Set E} (hO : IsOpen O) {y : E} (hy : y ∈ O)
    (s : ℝ) (hs : s ≠ 0) (c : E → M) (Werr V : M → Ambient)
    (hc : ∀ z ∈ O, MDifferentiableAt 𝓘(ℝ, E) I c z)
    (hW : ∀ z ∈ O, MDifferentiableAt I 𝓘(ℝ, Ambient) Werr (c z))
    (hV : ∀ z ∈ O, MDifferentiableAt I 𝓘(ℝ, Ambient) V (c z)) (u v : E) (k : ℕ) :
    iteratedFDerivWithin ℝ k (physicalHistoryCrossComponent (I := I) s c Werr V u v) O y =
      iteratedFDerivWithin ℝ k (nativeCrossComponent (Werr ∘ c) (V ∘ c) u v) O y :=
  iteratedFDerivWithin_congr (fun z hz ↦
    physical_history_cross_eq_native hO hz s hs c Werr V (hc z hz) (hW z hz) (hV z hz) u v) hy k

/-- The two input velocity budgets bound the complete history cross grade.
The constants depend on the grade and the two coordinate directions. -/
theorem weighted_physical_history_cross_jet_le {O : Set E} (hO : IsOpen O) {y : E} (hy : y ∈ O)
    (s : ℝ) (hs : s ≠ 0) (c : E → M) (Werr V : M → Ambient)
    (hc : ∀ z ∈ O, MDifferentiableAt 𝓘(ℝ, E) I c z)
    (hW : ∀ z ∈ O, MDifferentiableAt I 𝓘(ℝ, Ambient) Werr (c z))
    (hV : ∀ z ∈ O, MDifferentiableAt I 𝓘(ℝ, Ambient) V (c z)) {k : ℕ}
    (hWc : ContDiffOn ℝ ((k : ℕ∞ω) + 1) (Werr ∘ c) O)
    (hVc : ContDiffOn ℝ ((k : ℕ∞ω) + 1) (V ∘ c) O)
    (u v : E) {δ a b : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ (Werr ∘ c) O) O y‖ ≤ a)
    (hb : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ (V ∘ c) O) O y‖ ≤ b) :
    δ^k * ‖iteratedFDerivWithin ℝ k
      (physicalHistoryCrossComponent (I := I) s c Werr V u v) O y‖ ≤
      2 * (2:ℝ)^k * (a*b) * (‖u‖*‖v‖) := by
  rw [physical_history_cross_jet_eq hO hy s hs c Werr V hc hW hV u v k]
  exact weighted_native_cross_component_jet_le hO hy hWc hVc u v hδ ha hb

/-- On the actual iterate the two maps are the original displacement and its
smoothed value. The first budget applies to their concrete difference. -/
theorem weighted_smoothed_history_cross_jet_le {O : Set E} (hO : IsOpen O) {y : E} (hy : y ∈ O)
    (s : ℝ) (hs : s ≠ 0) (c : E → M) (W SbW V : M → Ambient)
    (hc : ∀ z ∈ O, MDifferentiableAt 𝓘(ℝ, E) I c z)
    (hW : ∀ z ∈ O, MDifferentiableAt I 𝓘(ℝ, Ambient) W (c z))
    (hSb : ∀ z ∈ O, MDifferentiableAt I 𝓘(ℝ, Ambient) SbW (c z))
    (hV : ∀ z ∈ O, MDifferentiableAt I 𝓘(ℝ, Ambient) V (c z)) {k : ℕ}
    (hWc : ContDiffOn ℝ ((k : ℕ∞ω) + 1) ((W - SbW) ∘ c) O)
    (hVc : ContDiffOn ℝ ((k : ℕ∞ω) + 1) (V ∘ c) O)
    (u v : E) {δ a b : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ ((W - SbW) ∘ c) O) O y‖ ≤ a)
    (hb : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ (V ∘ c) O) O y‖ ≤ b) :
    δ^k * ‖iteratedFDerivWithin ℝ k
      (physicalHistoryCrossComponent (I := I) s c (W - SbW) V u v) O y‖ ≤
      2 * (2:ℝ)^k * (a*b) * (‖u‖*‖v‖) :=
  weighted_physical_history_cross_jet_le hO hy s hs c (W - SbW) V hc
    (fun z hz ↦ (hW z hz).sub (hSb z hz)) hV hWc hVc u v hδ ha hb

#print axioms physical_history_cross_eq_native
#print axioms physical_history_cross_jet_eq
#print axioms weighted_physical_history_cross_jet_le
#print axioms weighted_smoothed_history_cross_jet_le

end CriticalEmbedding.Correction.Phase1
