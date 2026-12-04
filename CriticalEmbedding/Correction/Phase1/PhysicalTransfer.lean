import CriticalEmbedding.Correction.Phase1.TransferChecks

/-!
# Physical scaling of an actual metric correction

The ambient dilation and the reparametrization of the source are separate.
The transfer uses one physical increment at the two maps. The material-chart
identity evaluates a genuine covariant pullback at two tangent vectors.
-/

noncomputable section
set_option autoImplicit false

open Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff

namespace CriticalEmbedding.Correction.Phase1

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}

/-- Dilating both the map and its increment scales the entire actual deficit. -/
theorem physical_updated_metric_defect
    (F V : M → EuclideanSpace ℝ (Fin N))
    (hF : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ F)
    (hV : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ V)
    (s μ : ℝ) (x : M) (g : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    s^2 • g - inducedMetric (I := I) (s • F + (s * μ) • V) x =
      s^2 • (g - inducedMetric (I := I) (F + μ • V) x) := by
  have hmap : s • F + (s * μ) • V = s • (F + μ • V) := by
    rw [smul_add, smul_smul]
  rw [hmap, inducedMetric_const_rescale _ (hF.add (contMDiff_const_rescale V hV μ)) s x]
  ext v w
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, mul_sub]

/-- At fixed μ, the μ-normalized physical defect is s² times the native
transfer, including its full comparison error and its actual cross term. -/
theorem physical_metric_transfer_comparisonResidual
    (F Fbar Werr V : M → EuclideanSpace ℝ (Fin N))
    (hF : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ F)
    (hFbar : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ Fbar)
    (hWerr : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ Werr)
    (hV : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ V)
    (s h μ : ℝ) (hμ : μ ≠ 0) (hdiff : F - Fbar = μ • Werr)
    (x : M) (g : LinearMap.BilinForm ℝ (TangentSpace I x))
    (D Dbar : SymmetricTensorSection (I := I) (M := M))
    (hdef : (μ^2)⁻¹ • (g - inducedMetric (I := I) F x) = h • D.val x) :
    (μ^2)⁻¹ • (s^2 • g - inducedMetric (I := I) (s • F + (s * μ) • V) x) =
      s^2 • (h • (D.val x - Dbar.val x) +
        comparisonResidual (I := I) h μ Dbar Fbar V x - metricCrossTerm (I := I) Werr V x) := by
  rw [physical_updated_metric_defect F V hF hV s μ x g, smul_comm ((μ^2)⁻¹) (s^2),
    actual_metric_transfer_comparisonResidual F Fbar Werr V hF hFbar hWerr hV h μ hμ hdiff
      x g D Dbar hdef]

/-- For the physical comparison residual, both displacement arguments carry
the physical scale. The forcing is supplied in the same physical fiber. -/
theorem physical_metric_transfer_scaled_arguments
    (F Fbar Werr V : M → EuclideanSpace ℝ (Fin N))
    (hF : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ F)
    (hFbar : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ Fbar)
    (hWerr : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ Werr)
    (hV : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ V)
    (s h μ : ℝ) (hμ : μ ≠ 0) (hdiff : F - Fbar = μ • Werr)
    (x : M) (g : LinearMap.BilinForm ℝ (TangentSpace I x))
    (Dph Dbarph : SymmetricTensorSection (I := I) (M := M))
    (hdef : (μ^2)⁻¹ • (s^2 • g - inducedMetric (I := I) (s • F) x) = h • Dph.val x) :
    (μ^2)⁻¹ • (s^2 • g - inducedMetric (I := I) (s • F + (s * μ) • V) x) =
      h • (Dph.val x - Dbarph.val x) +
        comparisonResidual (I := I) h μ Dbarph (s • Fbar) (s • V) x -
        metricCrossTerm (I := I) (s • Werr) (s • V) x := by
  have hdiffPh : s • F - s • Fbar = μ • (s • Werr) := by
    rw [← smul_sub, hdiff, smul_comm s μ]
  have hU : μ • (s • V) = (s * μ) • V := by
    rw [smul_comm μ s, smul_smul]
  simpa only [hU] using actual_metric_transfer_comparisonResidual
    (s • F) (s • Fbar) (s • Werr) (s • V) (contMDiff_const_rescale F hF s)
    (contMDiff_const_rescale Fbar hFbar s) (contMDiff_const_rescale Werr hWerr s)
    (contMDiff_const_rescale V hV s) h μ hμ hdiffPh x (s^2 • g) Dph Dbarph hdef

section SourceChart

variable {E' H' U : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace U] [ChartedSpace H' U]

/-- Evaluating the centered native Gram inserts the actual derivative of
the material chart into both slots. The center is a fixed ambient vector. -/
theorem centered_source_pullback_metric_apply
    (F : M → EuclideanSpace ℝ (Fin N)) (c : U → M)
    (center : EuclideanSpace ℝ (Fin N)) (s : ℝ) (y : U)
    (hF : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) F (c y))
    (hc : MDifferentiableAt J I c y) (v w : TangentSpace J y) :
    inducedMetric (I := J) (fun z ↦ s⁻¹ • (F (c z) - center)) y v w =
      (s^2)⁻¹ * inducedMetric (I := I) F (c y) (mfderiv J I c y v) (mfderiv J I c y w) := by
  let K := F ∘ c - (fun _ : U ↦ center)
  have hconst : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (fun _ : U ↦ center) y := mdifferentiableAt_const
  have hcomp := hF.comp y hc
  have hK : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) K y := hcomp.sub hconst
  have hcenter : mvfderiv J K y = (mvfderiv I F (c y)).comp (mfderiv J I c y) := by
    change mvfderiv J ((F ∘ c) - fun _ : U ↦ center) y = _
    rw [mvfderiv_sub hcomp hconst, mvfderiv_const, sub_zero, mvfderiv_comp y hF hc]
  have hscale : mvfderiv J (s⁻¹ • K) y = s⁻¹ • mvfderiv J K y := by
    apply ContinuousLinearMap.ext
    intro u
    exact DFunLike.congr_fun (const_smul_mfderiv hK s⁻¹) u
  change inner ℝ (mvfderiv J (s⁻¹ • K) y v) (mvfderiv J (s⁻¹ • K) y w) =
    (s^2)⁻¹ * inner ℝ (mvfderiv I F (c y) (mfderiv J I c y v))
      (mvfderiv I F (c y) (mfderiv J I c y w))
  rw [hscale, hcenter]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    real_inner_smul_left, real_inner_smul_right, ← inv_pow]
  ring

/-- Pull back the independently supplied form in both slots before applying
the same squared scale to its difference from the actual Gram. -/
theorem centered_source_pullback_defect_apply
    (F : M → EuclideanSpace ℝ (Fin N)) (c : U → M)
    (center : EuclideanSpace ℝ (Fin N)) (s : ℝ) (y : U)
    (hF : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) F (c y))
    (hc : MDifferentiableAt J I c y) (g : LinearMap.BilinForm ℝ (TangentSpace I (c y)))
    (v w : TangentSpace J y) :
    (s^2)⁻¹ * g (mfderiv J I c y v) (mfderiv J I c y w) -
        inducedMetric (I := J) (fun z ↦ s⁻¹ • (F (c z) - center)) y v w =
      (s^2)⁻¹ * ((g - inducedMetric (I := I) F (c y))
        (mfderiv J I c y v) (mfderiv J I c y w)) := by
  rw [centered_source_pullback_metric_apply F c center s y hF hc v w]
  simp only [LinearMap.sub_apply, mul_sub]

/-- At a material point, the entire physical update pulls back through the
same chart derivative in both slots, with the physical comparison arguments.
The physical and material normalization uses the same positive scale in the
geometric application. The algebraic equality also holds for a zero dilation. -/
theorem physical_metric_transfer_in_material_chart
    (F Fbar Werr V : M → EuclideanSpace ℝ (Fin N))
    (hF : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ F)
    (hFbar : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ Fbar)
    (hWerr : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ Werr)
    (hV : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ V)
    (s h μ : ℝ) (hμ : μ ≠ 0) (hdiff : F - Fbar = μ • Werr)
    (c : U → M) (center : EuclideanSpace ℝ (Fin N)) (y : U)
    (hc : MDifferentiableAt J I c y) (g : LinearMap.BilinForm ℝ (TangentSpace I (c y)))
    (Dph Dbarph : SymmetricTensorSection (I := I) (M := M))
    (hdef : (μ^2)⁻¹ • (s^2 • g - inducedMetric (I := I) (s • F) (c y)) = h • Dph.val (c y))
    (v w : TangentSpace J y) :
    let Dc := mfderiv J I c y
    let P := s • F + (s * μ) • V
    let residual := h • (Dph.val (c y) - Dbarph.val (c y)) +
      comparisonResidual (I := I) h μ Dbarph (s • Fbar) (s • V) (c y) -
      metricCrossTerm (I := I) (s • Werr) (s • V) (c y)
    (μ^2)⁻¹ * ((s^2)⁻¹ * (s^2 • g) (Dc v) (Dc w) -
      inducedMetric (I := J) (fun z ↦ s⁻¹ • (P (c z) - center)) y v w) =
      (s^2)⁻¹ * residual (Dc v) (Dc w) := by
  let P := s • F + (s * μ) • V
  have hP : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ P :=
    (contMDiff_const_rescale F hF s).add (contMDiff_const_rescale V hV (s * μ))
  have chartEq := centered_source_pullback_defect_apply P c center s y
    ((hP (c y)).mdifferentiableAt (by simp)) hc (s^2 • g) v w
  have physicalEq := physical_metric_transfer_scaled_arguments F Fbar Werr V
    hF hFbar hWerr hV s h μ hμ hdiff (c y) g Dph Dbarph hdef
  have paired := DFunLike.congr_fun (DFunLike.congr_fun physicalEq
    (mfderiv J I c y v)) (mfderiv J I c y w)
  dsimp only
  rw [chartEq, mul_left_comm ((μ^2)⁻¹) ((s^2)⁻¹)]
  exact congrArg (fun t : ℝ ↦ (s^2)⁻¹ * t) paired

end SourceChart

#print axioms physical_updated_metric_defect
#print axioms physical_metric_transfer_comparisonResidual
#print axioms physical_metric_transfer_scaled_arguments
#print axioms centered_source_pullback_metric_apply
#print axioms centered_source_pullback_defect_apply
#print axioms physical_metric_transfer_in_material_chart

end CriticalEmbedding.Correction.Phase1

