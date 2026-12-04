import CriticalEmbedding.Correction.Phase1.TransferChecks

/-!
Quantitative transfer to the actual unsmoothed metric.

The correction and the comparison use the same increment. The error term
below uses the actual manifold differentials and retains the full history
inside W - Wbar. TeX 3520–3558. This proves a value estimate; higher observed
derivatives still require the chartwise Leibniz estimates.
-/

noncomputable section
open Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Correction.Phase1
open scoped ContDiff

namespace CriticalEmbedding.Convergence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}

/-- The original ambient differential, using the same target tangent-space
cast as the original induced metric and the already checked transfer identity. -/
def actualAmbientDerivative (F : M → EuclideanSpace ℝ (Fin N)) (x : M) :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (F x)).toContinuousLinearMap.comp
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) F x)

/-- Cauchy–Schwarz controls the true symmetric cross tensor by the product
of the two actual differential norms, with the exact factor two. -/
theorem metricCrossTerm_apply_abs_le
    (P V : M → EuclideanSpace ℝ (Fin N)) (x : M)
    (J : E →L[ℝ] TangentSpace I x) (v w : E) :
    |metricCrossTerm (I := I) P V x (J v) (J w)| ≤
      2 * ‖(actualAmbientDerivative (I := I) P x).comp J‖ *
        ‖(actualAmbientDerivative (I := I) V x).comp J‖ * ‖v‖ * ‖w‖ := by
  let A := (actualAmbientDerivative (I := I) P x).comp J
  let B := (actualAmbientDerivative (I := I) V x).comp J
  change |inner ℝ (A v) (B w) + inner ℝ (B v) (A w)| ≤ _
  have hvA := A.le_opNorm v
  have hwA := A.le_opNorm w
  have hvB := B.le_opNorm v
  have hwB := B.le_opNorm w
  calc
    _ ≤ |inner ℝ (A v) (B w)| + |inner ℝ (B v) (A w)| := abs_add_le _ _
    _ ≤ ‖A v‖ * ‖B w‖ + ‖B v‖ * ‖A w‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (‖A‖ * ‖v‖) * (‖B‖ * ‖w‖) + (‖B‖ * ‖v‖) * (‖A‖ * ‖w‖) :=
      add_le_add (mul_le_mul hvA hwB (norm_nonneg _) (by positivity))
        (mul_le_mul hvB hwA (norm_nonneg _) (by positivity))
    _ = _ := by dsimp [A, B]; ring

/-- In the actual divided defect, the metric smoothing error, comparison
residual and first-derivative smoothing error have their separate costs.
The original prescribed metric g is unchanged throughout this identity. -/
theorem actual_metric_transfer_apply_abs_le
    (F Fbar Werr V : M → EuclideanSpace ℝ (Fin N))
    (hF : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ F)
    (hFbar : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ Fbar)
    (hWerr : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ Werr)
    (hV : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ V)
    (h μ : ℝ) (hμ : μ ≠ 0) (hdiff : F - Fbar = μ • Werr)
    (x : M) (g : LinearMap.BilinForm ℝ (TangentSpace I x))
    (D Dbar : SymmetricTensorSection (I := I) (M := M))
    (hdef : (μ^2)⁻¹ • (g - inducedMetric (I := I) F x) = h • D.val x)
    (J : E →L[ℝ] TangentSpace I x) (v w : E) :
    |((μ^2)⁻¹ • (g - inducedMetric (I := I) (F + μ • V) x)) (J v) (J w)| ≤
      |h| * |(D.val x - Dbar.val x) (J v) (J w)| +
      |comparisonResidual (I := I) h μ Dbar Fbar V x (J v) (J w)| +
      2 * ‖(actualAmbientDerivative (I := I) Werr x).comp J‖ *
        ‖(actualAmbientDerivative (I := I) V x).comp J‖ * ‖v‖ * ‖w‖ := by
  rw [actual_metric_transfer_comparisonResidual F Fbar Werr V hF hFbar hWerr hV
    h μ hμ hdiff x g D Dbar hdef]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  calc
    _ ≤ |h * ((D.val x - Dbar.val x) (J v) (J w)) +
        comparisonResidual (I := I) h μ Dbar Fbar V x (J v) (J w)| +
        |metricCrossTerm (I := I) Werr V x (J v) (J w)| := by
      simpa only [Real.norm_eq_abs, LinearMap.sub_apply] using norm_sub_le
        (h * ((D.val x - Dbar.val x) (J v) (J w)) +
          comparisonResidual (I := I) h μ Dbar Fbar V x (J v) (J w))
        (metricCrossTerm (I := I) Werr V x (J v) (J w))
    _ ≤ (|h * ((D.val x - Dbar.val x) (J v) (J w))| +
        |comparisonResidual (I := I) h μ Dbar Fbar V x (J v) (J w)|) +
        |metricCrossTerm (I := I) Werr V x (J v) (J w)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add le_rfl (metricCrossTerm_apply_abs_le Werr V x J v w)

omit [TopologicalSpace M] in
/-- For maps actually installed as Fstar + μW and Fstar + μWbar, the
difference needed by transfer follows from the map definitions. The entire
W is retained; its construction as a sum of previous increments is unrestricted. -/
theorem installed_map_difference (Fstar W Wbar : M → EuclideanSpace ℝ (Fin N)) (μ : ℝ) :
    (Fstar + μ • W) - (Fstar + μ • Wbar) = μ • (W - Wbar) := by
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_sub]
  abel

#print axioms metricCrossTerm_apply_abs_le
#print axioms actual_metric_transfer_apply_abs_le
#print axioms installed_map_difference

end CriticalEmbedding.Convergence
