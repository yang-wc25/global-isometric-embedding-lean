import CriticalEmbedding.Reference.HeightStability
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# From differential control of a height to its intrinsic chord bound

The reference and convergence arguments at lines 327–336 and 3688–3715
measure a perturbation in the given tangent metric. We bound its variation
on each smooth path by the integral of its actual manifold derivative, then
take the infimum of lengths in the same metric.
-/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory Topology
open scoped Bundle Manifold ContDiff ENNReal NNReal

namespace CriticalEmbedding.Reference

section Intrinsic

variable {n a : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _)]

attribute [local instance] Measure.Subtype.measureSpace

set_option backward.isDefEq.respectTransparency false in
/-- The Euclidean distance between the images of the endpoints is bounded by
the integral of the source speed times the uniform derivative bound. -/
theorem height_edist_le_path_integral {f : M → E a} (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) 1 f) {C : ℝ≥0}
    (hD : ∀ x, ‖mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) f x‖ₑ ≤ C) {x y : M} (γ : Path x y)
    (hγ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, E n) 1 γ) :
    edist (f x) (f y) ≤ C * ∫⁻ t, ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, E n) γ t 1‖ₑ := by
  let δ : Path (f x) (f y) := γ.map hf.continuous
  have hδ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, E a) 1 δ := hf.comp hγ
  calc
    edist (f x) (f y) = riemannianEDist 𝓘(ℝ, E a) (f x) (f y) :=
      IsRiemannianManifold.out _ _
    _ ≤ ∫⁻ t, ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, E a) δ t 1‖ₑ := by
      rw [riemannianEDist]
      exact biInf_le _ hδ
    _ ≤ _ := by
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      apply lintegral_mono
      intro t
      change ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, E a) (f ∘ γ) t 1‖ₑ ≤ _
      rw [mfderiv_comp t (hf.mdifferentiable one_ne_zero _) (hγ.mdifferentiable one_ne_zero _)]
      exact ((mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) f (γ t)).le_opENorm _).trans
        (mul_le_mul' (hD (γ t)) (le_refl ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, E n) γ t 1‖ₑ))

/-- A strictly positive derivative budget gives a global extended-distance
bound, also across components at infinite intrinsic distance. -/
theorem height_edist_le_intrinsic_of_pos {f : M → E a} (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) 1 f) {C : ℝ≥0}
    (hC : 0 < C) (hD : ∀ x, ‖mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) f x‖ₑ ≤ C) (x y : M) :
    edist (f x) (f y) ≤ C * riemannianEDist 𝓘(ℝ, E n) x y := by
  have hc : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  simp only [riemannianEDist, ENNReal.mul_iInf_of_ne hc ENNReal.coe_ne_top, le_iInf_iff]
  exact fun γ hγ => height_edist_le_path_integral hf hD γ hγ

/-- At finite intrinsic distance the same estimate includes a zero derivative
budget. In that case an existing smooth path identifies the endpoint values. -/
theorem height_edist_le_intrinsic_of_finite {f : M → E a} (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) 1 f) {C : ℝ≥0}
    (hD : ∀ x, ‖mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) f x‖ₑ ≤ C) {x y : M}
    (hfinite : riemannianEDist 𝓘(ℝ, E n) x y ≠ ⊤) :
    edist (f x) (f y) ≤ C * riemannianEDist 𝓘(ℝ, E n) x y := by
  rcases eq_or_lt_of_le (show 0 ≤ C from zero_le) with hC | hC
  · subst C
    have hex := lt_top_iff_ne_top.mpr hfinite
    simp only [riemannianEDist, iInf_lt_iff] at hex
    obtain ⟨γ, hγ, _⟩ := hex
    simpa using height_edist_le_path_integral hf hD γ hγ
  · exact height_edist_le_intrinsic_of_pos hf hC hD x y

end Intrinsic

section Prescribed

variable {n a : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) (∞ : ℕ∞ω) M]

/-- On a connected component use the real intrinsic distance of the specified
metric `g`. The hypothesis is on the true Riemannian operator norm of `df`. -/
theorem height_norm_sub_le_intrinsic (g : Draft.Metric n M) {f : M → E a}
    (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) 1 f) (C : ℝ≥0) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ x, ‖mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) f x‖ ≤ (C : ℝ)) →
      ∀ x y, y ∈ connectedComponent x →
        ‖f x - f y‖ ≤ (C : ℝ) * (riemannianEDist 𝓘(ℝ, E n) x y).toReal := by
  let I := 𝓘(ℝ, E n)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (E n) (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := .ofRiemannianMetric I M
  intro hD x y hxy
  have hfinite : riemannianEDist I x y ≠ ⊤ := by
    change edist x y ≠ ⊤
    have hc : IsClopen (Metric.eball x ⊤) := ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
    have hy := hc.connectedComponent_subset (Metric.mem_eball_self (by simp)) hxy
    simpa only [edist_comm y x] using (show edist y x < ⊤ from hy).ne
  have he (z : M) : ‖mfderiv I 𝓘(ℝ, E a) f z‖ₑ ≤ (C : ℝ≥0∞) := by
    exact ENNReal.coe_le_coe.mpr (show ‖mfderiv I 𝓘(ℝ, E a) f z‖₊ ≤ C from hD z)
  have h := height_edist_le_intrinsic_of_finite hf he hfinite
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ← dist_edist, dist_eq_norm] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfinite) h

/-- Spend a derivative budget on the actual perturbation of a certified height
in exactly the distance of the given metric. -/
theorem heightMargins_add_of_mfderiv_bound (g : Draft.Metric n M) {b e : M → E a}
    (he : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) 1 e) (C : ℝ≥0) {cb db η : ℝ}
    (hL : (C : ℝ) < cb) (hη : 2 * η < db) (hval : ∀ x, ‖e x‖ ≤ η) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
    (∀ x, ‖mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) e x‖ ≤ (C : ℝ)) →
      Draft.heightMargins b d cb db →
        Draft.heightMargins (fun x => b x + e x) d (cb - C) (db - 2 * η) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d hD hb
  exact heightMargins_add hb hL hη (height_norm_sub_le_intrinsic g he C hD) hval

/-- Use the derivative bounds of successive physical height increments.
The application only needs pointwise convergence of the full maps and the
summable value and derivative budgets. -/
theorem retained_height_of_converging_maps_of_mfderiv_bound
    (g : Draft.Metric n M) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {P : ℕ → M → Y} {F : M → Y} (hF : Continuous F) (readout : Y → E a) (hreadout : Continuous readout)
    (hu : ∀ x, Tendsto (fun j => P j x) atTop (𝓝 (F x)))
    (lip : ℕ → ℝ≥0) {val : ℕ → ℝ} {cb db L η : ℝ}
    (hlipSum : HasSum (fun j => (lip j : ℝ)) L) (hvalSum : HasSum val η)
    (hL : L < cb) (hη : 2 * η < db)
    (hreg : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E a) 1 (fun x => readout (P (j+1) x) - readout (P j x)))
    (hval : ∀ j x, ‖readout (P (j+1) x) - readout (P j x)‖ ≤ val j) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
    (∀ j x, ‖mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) (fun y => readout (P (j+1) y) - readout (P j y)) x‖ ≤
      (lip j : ℝ)) →
    Draft.heightMargins (fun x => readout (P 0 x)) d cb db →
      Draft.heightMargins (fun x => readout (F x)) d (cb-L) (db-2*η) ∧ IsClosedEmbedding F := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d hD hb
  apply retained_height_of_converging_maps hF readout hreadout hu hb hlipSum hvalSum hL hη _ hval
  exact fun j => height_norm_sub_le_intrinsic g (hreg j) (lip j) (hD j)

end Prescribed

end CriticalEmbedding.Reference
