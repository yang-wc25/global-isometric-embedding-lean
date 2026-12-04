import CriticalEmbedding.Reference.GraphSeed
import CriticalEmbedding.Reference.GraphEstimates
import CriticalEmbedding.Reference.HeightCharts
import CriticalEmbedding.Reference.HeightStability
import CriticalEmbedding.Reference.MetricReserve

/-!
# One actual short reference graph and its reserves

This combines the independently proved leaves at TeX 217–239 and 316–336.
The initial horizontal immersion and height embedding are explicit geometric
inputs until their constructions are proved; no existence axiom is introduced.
-/

noncomputable section
open Manifold Topology Bundle Set
open scoped ContDiff

namespace CriticalEmbedding.Reference

open CriticalEmbedding.Phase1

/-- The horizontal differential is recovered by the actual coordinate
readout, so an immersion stays an immersion after adjoining the height. -/
theorem injective_mfderiv_referenceGraph {n m q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M]
    {u : M → E m} {b : M → E q} {x : M}
    (hu : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) u x)
    (hb : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E q) b x)
    (hi : Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) u x)) (δ : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (m+q)) (referenceGraph u b δ) x) := by
  intro v w hvw
  change mvfderiv 𝓘(ℝ, E n) (referenceGraph u b δ) x v =
    mvfderiv 𝓘(ℝ, E n) (referenceGraph u b δ) x w at hvw
  rw [mvfderiv_referenceGraph hu hb, mvfderiv_referenceGraph hu hb] at hvw
  have h := congrArg (graphHorizontal m q) hvw
  have hi' : Function.Injective (mvfderiv 𝓘(ℝ, E n) u x) := hi
  exact hi' (by simpa only [graphHorizontal_concat] using h)

/-- The same graph retains the actual scaled height, and therefore its
ambient chords also obey the same margins. -/
theorem heightMargins_referenceGraph {m q : ℕ} {M : Type*} [TopologicalSpace M]
    (u : M → E m) {b : M → E q} {d : M → M → ℝ} {cb db δ : ℝ}
    (hb : Draft.heightMargins b d cb db) (hδ : 0 < δ) :
    Draft.heightMargins (graphHeight m q ∘ referenceGraph u b δ) d (δ*cb) (δ*db) ∧
    Draft.heightMargins (referenceGraph u b δ) d (δ*cb) (δ*db) := by
  have hs := heightMargins_scaled_isometry hb hδ (LinearIsometry.id : E q →ₗᵢ[ℝ] E q)
  have hheight : Draft.heightMargins (graphHeight m q ∘ referenceGraph u b δ)
      d (δ*cb) (δ*db) := by
    simpa only [Function.comp_def, graphHeight_referenceGraph, LinearIsometry.id_apply] using hs
  exact ⟨hheight, heightMargins_of_linear_projection (graphHeight m q)
    (graphHeight_norm_le m q) hheight⟩

/-- Construct one actual smooth closed embedding from the initial maps, with
one positive scale for each block and a quarter of the original metric still
unpaid. The positive reserved metric is returned on every tangent pair. -/
theorem exists_strictly_short_reference_graph {n m q : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (g : Draft.Metric n M)
    (u : M → E m) (b : M → E q)
    (hu : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ u)
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b)
    (huinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) u x))
    (hbinj : Function.Injective b) :
    ∃ δ t : ℝ, 0 < δ ∧ 0 < t ∧ ∃ g' : Draft.Metric n M,
      (∀ x v w, g'.inner x v w = g.inner x v w -
        δ^2 * GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) b x v w) ∧
      (∀ x v, (1/2 : ℝ) * g.inner x v v ≤ g'.inner x v v) ∧
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (m+q)) ∞ (referenceGraph (t • u) b δ) ∧
      IsClosedEmbedding (referenceGraph (t • u) b δ) ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (m+q))
        (referenceGraph (t • u) b δ) x)) ∧
      ∀ x v, (1/4 : ℝ) * g.inner x v v ≤ g.inner x v v -
        GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n))
          (referenceGraph (t • u) b δ) x v v := by
  obtain ⟨δ, hδ, g', hg', hreserve⟩ := exists_reserved_height_metric g b hb
  obtain ⟨t, ht, htu, htinj, hshort⟩ := exists_scaled_short_immersion g' u hu huinj
  have htu' : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ (t • u) := htu
  refine ⟨δ, t, hδ, ht, g', hg', hreserve, contMDiff_referenceGraph htu' hb δ,
    isClosedEmbedding_referenceGraph htu' hb hbinj hδ.ne', ?_, ?_⟩
  · intro x
    exact injective_mfderiv_referenceGraph (htu'.mdifferentiableAt (by simp))
      (hb.mdifferentiableAt (by simp)) (htinj x) δ
  · intro x v
    rw [inducedMetric_referenceGraph (htu'.mdifferentiableAt (by simp))
      (hb.mdifferentiableAt (by simp))]
    have hs := hshort x v
    have hr := hreserve x v
    change (1/2 : ℝ) * g'.inner x v v ≤ g'.inner x v v -
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) (t • u) x v v at hs
    rw [hg' x v v] at hs hr
    linarith

/-- One actual reference has smoothness, full tangent rank, a strict metric
reserve, and the two component-height margins simultaneously. -/
theorem exists_strictly_short_reference_with_height {n m q : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (g : Draft.Metric n M)
    (u : M → E m) (b : M → E q)
    (hu : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ u)
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b)
    (huinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) u x))
    (hbinj : Function.Injective b)
    (hdb : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E q) b x)) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ δ t cb db : ℝ, 0 < δ ∧ 0 < t ∧
      let F := referenceGraph (t • u) b δ
      let d := fun x y ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (m+q)) ∞ F ∧ IsClosedEmbedding F ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (m+q)) F x)) ∧
      (∀ x v, (1/4 : ℝ) * g.inner x v v ≤ g.inner x v v -
        GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F x v v) ∧
      Draft.heightMargins (graphHeight m q ∘ F) d cb db ∧
      Draft.heightMargins F d cb db := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨δ, t, hδ, ht, g', _, _, hF, hclosed, himm, hshort⟩ :=
    exists_strictly_short_reference_graph g u b hu hb huinj hbinj
  obtain ⟨cb, db, hm⟩ := exists_heightMargins_of_injective_immersion g b
    (hb.of_le (by simp)) hbinj hdb
  exact ⟨δ, t, δ*cb, δ*db, hδ, ht, hF, hclosed, himm, hshort,
    heightMargins_referenceGraph (t • u) hm hδ⟩

/-- Decreasing the actual height scale preserves the same metric reserve.
The new smooth positive metric is constructed, including its topology field. -/
theorem reserved_height_metric_at_smaller_scale {n q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g g₀ : Draft.Metric n M) (b : M → E q)
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b) {δ₀ δ : ℝ}
    (hδ₀ : 0 < δ₀) (hδ : 0 < δ) (hle : δ ≤ δ₀)
    (hfield : ∀ x v w, g₀.inner x v w = g.inner x v w -
      δ₀^2 * GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) b x v w)
    (hreserve : ∀ x v, (1/2 : ℝ) * g.inner x v v ≤ g₀.inner x v v) :
    ∃ g' : Draft.Metric n M,
      (∀ x v w, g'.inner x v w = g.inner x v w -
        δ^2 * GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) b x v w) ∧
      ∀ x v, (1/2 : ℝ) * g.inner x v v ≤ g'.inner x v v := by
  obtain ⟨B, hB, heq⟩ := exists_smooth_height_gram b hb
  have hscaled : IsSmoothSymmetricTensor (δ^2 • B) :=
    ⟨fun x => ⟨fun v w => by
      change δ^2 * B x v w = δ^2 * B x w v
      exact congrArg (δ^2 * ·) ((hB.1 x).eq v w)⟩, hB.2.const_smul_section⟩
  have hsq : δ^2 ≤ δ₀^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hδ₀.le hδ.le)]
  have hupper (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :
      (δ^2 • B) x v v ≤ (1/2 : ℝ) * g.inner x v v := by
    change δ^2 * B x v v ≤ _
    have hnonneg : 0 ≤ B x v v := by
      rw [heq]
      change 0 ≤ inner ℝ (mvfderiv 𝓘(ℝ, E n) b x v) (mvfderiv 𝓘(ℝ, E n) b x v)
      exact real_inner_self_nonneg
    have hmon := mul_le_mul_of_nonneg_right hsq hnonneg
    have hr := hreserve x v
    rw [hfield x v v, ← heq] at hr
    linarith
  let g' := subtractMetricDebit g (δ^2 • B) hscaled (by norm_num : (1/2 : ℝ) < 1) hupper
  refine ⟨g', ?_, ?_⟩
  · intro x v w
    change g.inner x v w - δ^2 * B x v w = _
    rw [heq]
  · intro x v
    change (1/2 : ℝ) * g.inner x v v ≤ g.inner x v v - (δ^2 • B) x v v
    linarith [hupper x v]

/-- A positive metric scale is a genuine upper cap: every smaller positive
scale keeps a smooth metric with half of the prescribed metric in reserve. -/
theorem exists_height_metric_scale_cap {n q : ℕ} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (g : Draft.Metric n M) (b : M → E q)
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ g' : Draft.Metric n M,
      (∀ x v w, g'.inner x v w = g.inner x v w -
        δ^2 * GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) b x v w) ∧
      ∀ x v, (1/2 : ℝ) * g.inner x v v ≤ g'.inner x v v := by
  obtain ⟨δ₀, hδ₀, g₀, hfield, hreserve⟩ := exists_reserved_height_metric g b hb
  exact ⟨δ₀, hδ₀, fun δ hδ hle =>
    reserved_height_metric_at_smaller_scale g g₀ b hb hδ₀ hδ hle hfield hreserve⟩

end CriticalEmbedding.Reference
