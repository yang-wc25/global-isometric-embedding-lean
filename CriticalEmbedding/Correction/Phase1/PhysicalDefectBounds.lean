import CriticalEmbedding.Correction.Phase1.PhysicalHistoryCross
import CriticalEmbedding.Correction.Phase1.PhysicalTransfer

/-!
# Weighted grades of the actual updated metric deficit

TeX 3278–3288 splits the same post-update metric deficit into a smoothing
defect, the comparison residual and the symmetric cross of the actual
history. The source chart and its two fixed coordinate slots are the same
for the three terms throughout the buffer.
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

/-- Pull back both slots of an actual physical tensor, then divide by the
squared ambient scale used for material tensors. -/
def scaledSourceTensorComponent (s : ℝ) (c : E → M)
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (u v y : E) : ℝ :=
  let ξ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
  let Dc := mfderiv 𝓘(ℝ, E) I c y
  (s^2)⁻¹ * T (c y) (Dc (ξ u)) (Dc (ξ v))

/-- The target form is supplied independently at every point. Its physical
scale is `s²`, and the actual physical increment has scale `s μ`. -/
def updatedPhysicalDefectComponent (s μ : ℝ) (c : E → M) (center : Ambient)
    (g : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (F V : M → Ambient) (u v y : E) : ℝ :=
  let ξ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
  let P := s • F + (s * μ) • V
  (μ^2)⁻¹ * (scaledSourceTensorComponent (I := I) s c (fun x ↦ s^2 • g x) u v y -
    inducedMetric (I := 𝓘(ℝ, E)) (fun z ↦ s⁻¹ • (P (c z) - center)) y (ξ u) (ξ v))

/-- The original and smoothed iterates share one reference. Their global
displacement identity supplies the transfer premise on every material chart. -/
theorem smoothed_iterate_displacement_difference {X : Type*} (Fstar W SbW : X → Ambient) (μ : ℝ) :
    (Fstar + μ • W) - (Fstar + μ • SbW) = μ • (W - SbW) := by
  rw [add_sub_add_left_eq_sub, smul_sub]

/-- Pointwise throughout the open chart buffer, every term uses the original
global fields and the same updated physical position. -/
theorem updated_physical_defect_eqOn {O : Set E}
    (s h μ : ℝ) (hμ : μ ≠ 0) (c : E → M) (center : Ambient)
    (g : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (F Fbar Werr V : M → Ambient)
    (hF : ContMDiff I 𝓘(ℝ, Ambient) ∞ F) (hFbar : ContMDiff I 𝓘(ℝ, Ambient) ∞ Fbar)
    (hW : ContMDiff I 𝓘(ℝ, Ambient) ∞ Werr) (hV : ContMDiff I 𝓘(ℝ, Ambient) ∞ V)
    (hdiff : F - Fbar = μ • Werr) (hc : ∀ y ∈ O, MDifferentiableAt 𝓘(ℝ, E) I c y)
    (Dph Dbarph : SymmetricTensorSection (I := I) (M := M))
    (hdef : ∀ y ∈ O, (μ^2)⁻¹ • (s^2 • g (c y) - inducedMetric (I := I) (s • F) (c y)) =
      h • Dph.val (c y)) (u v : E) :
    Set.EqOn (updatedPhysicalDefectComponent (I := I) s μ c center g F V u v)
      (scaledSourceTensorComponent (I := I) s c (fun x ↦ h • (Dph.val x - Dbarph.val x)) u v +
        scaledSourceTensorComponent (I := I) s c
          (comparisonResidual (I := I) h μ Dbarph (s • Fbar) (s • V)) u v -
        physicalHistoryCrossComponent (I := I) s c Werr V u v) O := by
  intro y hy
  let ξ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
  have htransfer := physical_metric_transfer_in_material_chart F Fbar Werr V hF hFbar hW hV
    s h μ hμ hdiff c center y (hc y hy) (g (c y)) Dph Dbarph (hdef y hy) (ξ u) (ξ v)
  apply htransfer.trans
  simp only [ξ, scaledSourceTensorComponent, physicalHistoryCrossComponent, Pi.add_apply, Pi.sub_apply,
    LinearMap.add_apply, LinearMap.sub_apply, mul_add, mul_sub]

private theorem physical_history_cross_contDiffOn {O : Set E} (hO : IsOpen O)
    (s : ℝ) (hs : s ≠ 0) (c : E → M) (Werr V : M → Ambient)
    (hc : ∀ y ∈ O, MDifferentiableAt 𝓘(ℝ, E) I c y)
    (hW : ∀ y ∈ O, MDifferentiableAt I 𝓘(ℝ, Ambient) Werr (c y))
    (hV : ∀ y ∈ O, MDifferentiableAt I 𝓘(ℝ, Ambient) V (c y)) {k : ℕ}
    (hWc : ContDiffOn ℝ ((k : ℕ∞ω) + 1) (Werr ∘ c) O)
    (hVc : ContDiffOn ℝ ((k : ℕ∞ω) + 1) (V ∘ c) O) (u v : E) :
    ContDiffOn ℝ k (physicalHistoryCrossComponent (I := I) s c Werr V u v) O := by
  have hdW : ContDiffOn ℝ k (fderivWithin ℝ (Werr ∘ c) O) O :=
    hWc.fderivWithin hO.uniqueDiffOn le_rfl
  have hdV : ContDiffOn ℝ k (fderivWithin ℝ (V ∘ c) O) O :=
    hVc.fderivWithin hO.uniqueDiffOn le_rfl
  have hWV : ContDiffOn ℝ k (nativeMetricPairOn O (Werr ∘ c) (V ∘ c) u v) O :=
    (hdW.clm_apply contDiffOn_const).inner ℝ (hdV.clm_apply contDiffOn_const)
  have hVW : ContDiffOn ℝ k (nativeMetricPairOn O (V ∘ c) (Werr ∘ c) u v) O :=
    (hdV.clm_apply contDiffOn_const).inner ℝ (hdW.clm_apply contDiffOn_const)
  apply (hWV.add hVW).congr
  intro y hy
  exact (physical_history_cross_eq_native hO hy s hs c Werr V (hc y hy) (hW y hy) (hV y hy) u v).trans
    (native_cross_component_eq_pairs hO hy (Werr ∘ c) (V ∘ c) u v)

/-- A joint input grade for the smoothing defect, comparison residual and
two history velocities bounds the true post-update deficit. -/
theorem weighted_updated_physical_defect_jet_le {O : Set E} (hO : IsOpen O) {y : E} (hy : y ∈ O)
    (s h μ : ℝ) (hs : s ≠ 0) (hμ : μ ≠ 0) (c : E → M) (center : Ambient)
    (g : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (F Fbar Werr V : M → Ambient)
    (hF : ContMDiff I 𝓘(ℝ, Ambient) ∞ F) (hFbar : ContMDiff I 𝓘(ℝ, Ambient) ∞ Fbar)
    (hW : ContMDiff I 𝓘(ℝ, Ambient) ∞ Werr) (hV : ContMDiff I 𝓘(ℝ, Ambient) ∞ V)
    (hdiff : F - Fbar = μ • Werr) (hc : ∀ z ∈ O, MDifferentiableAt 𝓘(ℝ, E) I c z)
    (Dph Dbarph : SymmetricTensorSection (I := I) (M := M))
    (hdef : ∀ z ∈ O, (μ^2)⁻¹ • (s^2 • g (c z) - inducedMetric (I := I) (s • F) (c z)) =
      h • Dph.val (c z)) {k : ℕ}
    (hWc : ContDiffOn ℝ ((k : ℕ∞ω) + 1) (Werr ∘ c) O)
    (hVc : ContDiffOn ℝ ((k : ℕ∞ω) + 1) (V ∘ c) O) (u v : E)
    {δ a b d r : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ (Werr ∘ c) O) O y‖ ≤ a)
    (hb : ∀ i ≤ k, δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ (V ∘ c) O) O y‖ ≤ b) :
    let data := scaledSourceTensorComponent (I := I) s c (fun z ↦ h • (Dph.val z - Dbarph.val z)) u v
    let cmp := scaledSourceTensorComponent (I := I) s c
      (comparisonResidual (I := I) h μ Dbarph (s • Fbar) (s • V)) u v
    ContDiffWithinAt ℝ k data O y → ContDiffWithinAt ℝ k cmp O y →
    δ^k * ‖iteratedFDerivWithin ℝ k data O y‖ ≤ d →
    δ^k * ‖iteratedFDerivWithin ℝ k cmp O y‖ ≤ r →
    δ^k * ‖iteratedFDerivWithin ℝ k
      (updatedPhysicalDefectComponent (I := I) s μ c center g F V u v) O y‖ ≤
      d + r + 2 * (2:ℝ)^k * (a*b) * (‖u‖*‖v‖) := by
  dsimp only
  intro hdata hcmp hd hr
  have hWAt : ∀ z ∈ O, MDifferentiableAt I 𝓘(ℝ, Ambient) Werr (c z) :=
    fun z _ ↦ (hW (c z)).mdifferentiableAt (by simp)
  have hVAt : ∀ z ∈ O, MDifferentiableAt I 𝓘(ℝ, Ambient) V (c z) :=
    fun z _ ↦ (hV (c z)).mdifferentiableAt (by simp)
  have hcross := physical_history_cross_contDiffOn hO s hs c Werr V hc hWAt hVAt hWc hVc u v y hy
  have hcrossBound := weighted_physical_history_cross_jet_le hO hy s hs c Werr V hc hWAt hVAt
    hWc hVc u v hδ ha hb
  have heq := updated_physical_defect_eqOn s h μ hμ c center g F Fbar Werr V hF hFbar hW hV
    hdiff hc Dph Dbarph hdef u v
  have hsum : ContDiffWithinAt ℝ k
      (scaledSourceTensorComponent (I := I) s c (fun z ↦ h • (Dph.val z - Dbarph.val z)) u v +
        scaledSourceTensorComponent (I := I) s c (comparisonResidual h μ Dbarph (s • Fbar) (s • V)) u v)
      O y := hdata.add hcmp
  rw [iteratedFDerivWithin_congr heq hy k, iteratedFDerivWithin_sub_apply hsum hcross
    hO.uniqueDiffOn hy, iteratedFDerivWithin_add_apply hdata hcmp hO.uniqueDiffOn hy]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hδ k)).trans
  rw [mul_add]
  apply add_le_add _ hcrossBound
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ k)).trans
  rw [mul_add]
  exact add_le_add hd hr

#print axioms smoothed_iterate_displacement_difference
#print axioms updated_physical_defect_eqOn
#print axioms weighted_updated_physical_defect_jet_le

end CriticalEmbedding.Correction.Phase1
