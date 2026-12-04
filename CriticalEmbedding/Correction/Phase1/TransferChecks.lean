import CriticalEmbedding.Correction.Phase1.InterfaceChecks

/-!
# Phase-one check of the actual metric transfer

The identities below use the actual Euclidean pullback bilinear form and the
same increment in both positions, as in TeX lines 3278–3288. They do not
require an estimate for the finite correction or assert existence of an
installed reference.
-/

noncomputable section
set_option autoImplicit false

open Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff

namespace CriticalEmbedding.Correction.Phase1

universe uE uH uM

variable {E : Type uE} {H : Type uH} {M : Type uM}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {N : ℕ}

/-- The two scalar factors multiply on the true cross tensor. -/
private theorem metricCrossTerm_const_rescale
    (P V : M → EuclideanSpace ℝ (Fin N))
    (hP : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ P)
    (hV : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ V)
    (a b : ℝ) (x : M) :
    metricCrossTerm (I := I) (a • P) (b • V) x =
      (a*b) • metricCrossTerm (I := I) P V x := by
  unfold metricCrossTerm
  rw [ambientDerivative_const_rescale P hP, ambientDerivative_const_rescale V hV]
  ext v w
  simp only [LinearMap.BilinForm.comp_apply, ContinuousLinearMap.coe_coe,
    smul_apply, LinearMap.add_apply, LinearMap.smul_apply, innerₗ_apply_apply,
    real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  ring

/-- Exact divided defect after adding the same μV to the actual and comparison
maps. The displacement difference before this update is μ times the map Werr. -/
theorem normalized_actual_metric_transfer
    (F Fbar Werr V : M → EuclideanSpace ℝ (Fin N))
    (hF : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ F)
    (hFbar : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ Fbar)
    (hWerr : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ Werr)
    (hV : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ V)
    (μ : ℝ) (hμ : μ ≠ 0) (hdiff : F - Fbar = μ • Werr)
    (x : M) (g : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    (μ^2)⁻¹ • (g - inducedMetric (I := I) (F + μ • V) x) =
      (μ^2)⁻¹ • (g - inducedMetric (I := I) F x) -
      μ⁻¹ • metricCrossTerm (I := I) Fbar V x - inducedMetric (I := I) V x -
      metricCrossTerm (I := I) Werr V x := by
  have hU := contMDiff_const_rescale V hV μ
  have update := inducedMetric_actual_update F Fbar (μ • V) hF hFbar hU x
  have hcross :
      metricCrossTerm (I := I) Fbar (μ • V) x =
        μ • metricCrossTerm (I := I) Fbar V x := by
    simpa only [one_smul, one_mul] using
      metricCrossTerm_const_rescale Fbar V hFbar hV 1 μ x
  have hcrossErr :
      metricCrossTerm (I := I) (μ • Werr) (μ • V) x =
        μ^2 • metricCrossTerm (I := I) Werr V x := by
    simpa only [pow_two] using
      metricCrossTerm_const_rescale Werr V hWerr hV μ μ x
  rw [hdiff, hcrossErr, inducedMetric_add Fbar (μ • V) hFbar hU x,
    hcross, inducedMetric_const_rescale V hV μ x] at update
  ext v w
  have hpair := DFunLike.congr_fun (DFunLike.congr_fun update v) w
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul] at hpair ⊢
  have hactual : inducedMetric (I := I) (F + μ • V) x v w =
      inducedMetric (I := I) F x v w + μ * metricCrossTerm (I := I) Fbar V x v w +
      μ^2 * inducedMetric (I := I) V x v w +
      μ^2 * metricCrossTerm (I := I) Werr V x v w := by
    linarith only [hpair]
  rw [hactual]
  field_simp [hμ]
  ring

/-- The paper's transfer identity expressed through the comparison residual.
The incoming normalized defect is identified at the actual map F. -/
theorem actual_metric_transfer_comparisonResidual
    (F Fbar Werr V : M → EuclideanSpace ℝ (Fin N))
    (hF : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ F)
    (hFbar : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ Fbar)
    (hWerr : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ Werr)
    (hV : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ V)
    (h μ : ℝ) (hμ : μ ≠ 0) (hdiff : F - Fbar = μ • Werr)
    (x : M) (g : LinearMap.BilinForm ℝ (TangentSpace I x))
    (D Dbar : SymmetricTensorSection (I := I) (M := M))
    (hdef : (μ^2)⁻¹ • (g - inducedMetric (I := I) F x) = h • D.val x) :
    (μ^2)⁻¹ • (g - inducedMetric (I := I) (F + μ • V) x) =
      h • (D.val x - Dbar.val x) +
      comparisonResidual (I := I) h μ Dbar Fbar V x -
      metricCrossTerm (I := I) Werr V x := by
  rw [normalized_actual_metric_transfer F Fbar Werr V hF hFbar hWerr hV μ hμ hdiff x g, hdef]
  change _ = h • (D.val x - Dbar.val x) +
    (h • Dbar.val x - μ⁻¹ • metricCrossTerm (I := I) Fbar V x - inducedMetric (I := I) V x) -
    metricCrossTerm (I := I) Werr V x
  ext v w
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

#print axioms normalized_actual_metric_transfer
#print axioms actual_metric_transfer_comparisonResidual

end CriticalEmbedding.Correction.Phase1
