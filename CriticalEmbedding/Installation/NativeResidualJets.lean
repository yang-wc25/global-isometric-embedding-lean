import CriticalEmbedding.Installation.NativeMetricBounds
import CriticalEmbedding.Installation.SlowRadius
import CriticalEmbedding.Reference.MetricReserve
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Positive native derivatives of the actual initial slow discrepancy

TeX 2278–2291 first fixes the signed debit and the smooth slow map. In the
incoming metric their discrepancy is the tensor `g - H - γ(F)`. The same
map supplies the slow Hessian. One radius controls all prescribed positive
derivatives on every block of a fixed finite menu.
-/

noncomputable section

open Bundle Manifold Set
open scoped ContDiff

namespace CriticalEmbedding.Installation

open Convergence.Smoothing Phase1

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- The physical bilinear discrepancy in the two actual inverse-chart slots.
The target dimension includes that of the horizontal H2 map. -/
def initialSlowDefectCoordinates (g : Reference.Draft.Metric n M)
    (H : CovariantTwoTensorField n M) (F : M → E N) (e : OpenPartialHomeomorph M (E n))
    (z : E n) : ChartForm (E n) :=
  let x := e.symm z
  let D := (inverseChartDifferential e z).toLinearMap
  let R := (g.inner x).toLinearMap₁₂ - (H x).toLinearMap₁₂ -
    GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F x
  (R.compl₁₂ D D).toContinuousBilinearMap

theorem initialSlowDefectCoordinates_apply (g : Reference.Draft.Metric n M)
    (H : CovariantTwoTensorField n M) (F : M → E N) (e : OpenPartialHomeomorph M (E n))
    (z v w : E n) :
    let x := e.symm z
    let D := inverseChartDifferential e z
    initialSlowDefectCoordinates g H F e z v w =
      g.inner x (D v) (D w) - H x (D v) (D w) -
        GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F x (D v) (D w) := rfl

/-- At an actual observation point the last term is precisely the Gram of
the centered position built from this same global map. -/
theorem initialSlowDefectCoordinates_eq_native_gram (g : Reference.Draft.Metric n M)
    (H : CovariantTwoTensorField n M) (F : M → E N)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F) (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M) (c : E n) (s : {r : ℝ // 0 < r})
    (y : E n) (hy : c + (s : ℝ) • y ∈ e.target) (v w : E n) :
    let z := c + (s : ℝ) • y
    let dF := fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s) y
    initialSlowDefectCoordinates g H F e z v w =
      maximalTensorCoordinates e g.inner z v w - maximalTensorCoordinates e H z v w -
        inner ℝ (dF v) (dF w) := by
  intro z dF
  exact congrArg (fun t => maximalTensorCoordinates e g.inner z v w -
    maximalTensorCoordinates e H z v w - t) (native_inducedMetric_apply F hF e he c s y hy v w).symm

/-- Smooth coefficients follow from the actual global fields on both slots. -/
theorem contDiffOn_initialSlowDefectCoordinates (g : Reference.Draft.Metric n M)
    (H : CovariantTwoTensorField n M) (hH : IsSmoothSymmetricTensor H) (F : M → E N)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F) (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M) :
    ContDiffOn ℝ ∞ (initialSlowDefectCoordinates g H F e) e.target := by
  obtain ⟨B, hB, hgram⟩ := Reference.exists_smooth_height_gram F hF
  have hfield := (g.contMDiff.sub_section hH.2).sub_section hB.2
  have hs := maximalTensorCoordinates_contDiffOn (D := g.inner - H - B) he hfield
  apply hs.congr
  intro z _
  ext v w
  change g.inner _ _ _ - H _ _ _ - GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F _ _ _ =
    g.inner _ _ _ - H _ _ _ - B _ _ _
  rw [hgram]

set_option synthInstance.maxHeartbeats 120000 in
/-- After the metric, signed debit and map are fixed, a single radius serves
every lower positive scale, compact block and derivative order in the fixed
range. The metric estimate starts at order one, the map estimate at two. -/
theorem exists_finite_initialSlowDefect_radius {ι : Type*} [Finite ι]
    (g : Reference.Draft.Metric n M) (H : CovariantTwoTensorField n M) (hH : IsSmoothSymmetricTensor H)
    (F : M → E N) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (e : ι → OpenPartialHomeomorph M (E n)) (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i)) (hKe : ∀ i, K i ⊆ (e i).target)
    (μ ε : ℝ) (hμ : 0 < μ) (hε : 0 < ε) (J : ℕ) :
    ∃ s₀ > (0 : ℝ), ∀ i, ∀ (s : {a : ℝ // 0 < a}), (s : ℝ) ≤ s₀ →
      ∀ (c y : E n), c + (s : ℝ) • y ∈ K i →
        (∀ k, 2 ≤ k → k ≤ J →
          ‖iteratedFDeriv ℝ k (nativePosition (F ∘ ((e i).symm : E n → M)) c s) y‖ / μ ≤ ε) ∧
        (∀ j, 1 ≤ j → j ≤ J →
          ‖iteratedFDeriv ℝ j (fun z => (μ ^ 2)⁻¹ •
            initialSlowDefectCoordinates g H F (e i) (c + (s : ℝ) • z)) y‖ ≤ ε) :=
  exists_finite_native_slow_radius F hF e he (fun i => initialSlowDefectCoordinates g H F (e i))
    (fun i => contDiffOn_initialSlowDefectCoordinates g H hH F hF (e i) (he i)) K hK hKe μ ε hμ hε J

/- The H5 construction must supply the actual signed debit. H2 must supply
the fixed smooth slow map with its zero-order discrepancy estimate. -/

#print axioms initialSlowDefectCoordinates_apply
#print axioms initialSlowDefectCoordinates_eq_native_gram
#print axioms contDiffOn_initialSlowDefectCoordinates
#print axioms exists_finite_initialSlowDefect_radius

end CriticalEmbedding.Installation
