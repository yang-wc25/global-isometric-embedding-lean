import CriticalEmbedding.Correction.Phase1.NativeDerivativeBounds
import GlobalEmbedding.Offline.RepairMetricIdentity

/-!
# Actual Gram and cross components on a material buffer

The fixed directions belong to the normed coordinate model. At each point
the canonical tangent identification of that vector space supplies the two
directions for the manifold derivative. An open neighborhood supplies the
derivatives used on any closed sub-buffer.
-/

noncomputable section
set_option autoImplicit false

open Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped RealInnerProductSpace ContDiff

namespace CriticalEmbedding.Correction.Phase1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
local notation "Ambient" => EuclideanSpace ℝ (Fin N)

/-- A fixed coordinate component of the literal induced metric. -/
def nativeGramComponent (A : E → Ambient) (u v x : E) : ℝ :=
  let ξ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
  inducedMetric (I := 𝓘(ℝ, E)) A x (ξ u) (ξ v)

/-- A fixed coordinate component of the literal symmetric cross term. -/
def nativeCrossComponent (A B : E → Ambient) (u v x : E) : ℝ :=
  let ξ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
  metricCrossTerm (I := 𝓘(ℝ, E)) A B x (ξ u) (ξ v)

theorem native_velocity_eq_within {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    (A : E → Ambient) (u : E) :
    mvfderiv 𝓘(ℝ, E) A x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u) =
      nativeVelocityOn s A u x := by
  rw [mvfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, nativeVelocityOn, fderivWithin_of_isOpen hs hx]

/-- For a physical position composed with a material chart, a fixed native
velocity is its actual derivative evaluated on the chart derivative. -/
theorem nativeVelocityOn_comp_chart {H M E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M]
    {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s) (A : M → Ambient) (c : E → M)
    (hA : MDifferentiableAt I 𝓘(ℝ, Ambient) A (c x))
    (hc : MDifferentiableAt 𝓘(ℝ, E) I c x) (u : E) :
    nativeVelocityOn s (A ∘ c) u x =
      mvfderiv I A (c x) (mfderiv 𝓘(ℝ, E) I c x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) := by
  rw [← native_velocity_eq_within hs hx, mvfderiv_comp x hA hc, ContinuousLinearMap.comp_apply]

theorem native_gram_component_eq_pair {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    (A : E → Ambient) (u v : E) :
    nativeGramComponent A u v x = nativeMetricPairOn s A A u v x := by
  let ξ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
  change ⟪mvfderiv 𝓘(ℝ, E) A x (ξ u), mvfderiv 𝓘(ℝ, E) A x (ξ v)⟫ =
    ⟪nativeVelocityOn s A u x, nativeVelocityOn s A v x⟫
  rw [native_velocity_eq_within hs hx A u, native_velocity_eq_within hs hx A v]

theorem native_cross_component_eq_pairs {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    (A B : E → Ambient) (u v : E) :
    nativeCrossComponent A B u v x = (nativeMetricPairOn s A B u v + nativeMetricPairOn s B A u v) x := by
  let ξ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
  change ⟪mvfderiv 𝓘(ℝ, E) A x (ξ u), mvfderiv 𝓘(ℝ, E) B x (ξ v)⟫ +
    ⟪mvfderiv 𝓘(ℝ, E) B x (ξ u), mvfderiv 𝓘(ℝ, E) A x (ξ v)⟫ =
    ⟪nativeVelocityOn s A u x, nativeVelocityOn s B v x⟫ +
    ⟪nativeVelocityOn s B u x, nativeVelocityOn s A v x⟫
  rw [native_velocity_eq_within hs hx A u, native_velocity_eq_within hs hx B v,
    native_velocity_eq_within hs hx B u, native_velocity_eq_within hs hx A v]

theorem native_gram_component_jet_eq {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    (A : E → Ambient) (u v : E) (k : ℕ) :
    iteratedFDerivWithin ℝ k (nativeGramComponent A u v) s x =
      iteratedFDerivWithin ℝ k (nativeMetricPairOn s A A u v) s x :=
  iteratedFDerivWithin_congr (fun _ hy ↦ native_gram_component_eq_pair hs hy A u v) hx k

theorem native_cross_component_jet_eq {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    (A B : E → Ambient) (u v : E) (k : ℕ) :
    iteratedFDerivWithin ℝ k (nativeCrossComponent A B u v) s x =
      iteratedFDerivWithin ℝ k (nativeMetricPairOn s A B u v + nativeMetricPairOn s B A u v) s x :=
  iteratedFDerivWithin_congr (fun _ hy ↦ native_cross_component_eq_pairs hs hy A B u v) hx k

theorem weighted_native_gram_component_jet_le {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    {A : E → Ambient} {k : ℕ} (hA : ContDiffOn ℝ ((k : ℕ∞ω) + 1) A s)
    (u v : E) {δ a : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ A s) s x‖ ≤ a) :
    δ^k * ‖iteratedFDerivWithin ℝ k (nativeGramComponent A u v) s x‖ ≤
      (2:ℝ)^k * (a*a) * (‖u‖*‖v‖) := by
  rw [native_gram_component_jet_eq hs hx]
  exact weighted_nativeMetricPairOn_jet_le hs hx hA hA u v hδ ha ha

theorem weighted_native_cross_component_jet_le {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    {A B : E → Ambient} {k : ℕ}
    (hA : ContDiffOn ℝ ((k : ℕ∞ω) + 1) A s) (hB : ContDiffOn ℝ ((k : ℕ∞ω) + 1) B s)
    (u v : E) {δ a b : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ A s) s x‖ ≤ a)
    (hb : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ B s) s x‖ ≤ b) :
    δ^k * ‖iteratedFDerivWithin ℝ k (nativeCrossComponent A B u v) s x‖ ≤
      2 * (2:ℝ)^k * (a*b) * (‖u‖*‖v‖) := by
  rw [native_cross_component_jet_eq hs hx]
  exact weighted_nativeMetricCrossOn_jet_le hs hx hA hB u v hδ ha hb

#print axioms native_velocity_eq_within
#print axioms nativeVelocityOn_comp_chart
#print axioms native_gram_component_eq_pair
#print axioms native_cross_component_eq_pairs
#print axioms native_gram_component_jet_eq
#print axioms native_cross_component_jet_eq
#print axioms weighted_native_gram_component_jet_le
#print axioms weighted_native_cross_component_jet_le

end CriticalEmbedding.Correction.Phase1
