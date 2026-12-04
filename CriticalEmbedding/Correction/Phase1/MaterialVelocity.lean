import CriticalEmbedding.Correction.Phase1.PhysicalTransfer
import CriticalEmbedding.Correction.Phase1.QuarticCorrection

/-!
# Velocity and metric transfer of the same material correction

The source derivative is retained in the directional velocity bound. The last
identity evaluates the complete residual on that derivative in both slots.
For a closed buffer, take the source map on a differentiable open neighborhood
of the buffer and evaluate these pointwise identities on the buffer.
-/

noncomputable section
set_option autoImplicit false

open Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff

namespace CriticalEmbedding.Correction.Phase1

variable {E H M E' H' U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace U] [ChartedSpace H' U]
  {N : ℕ}

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

local notation "Ambient" => EuclideanSpace ℝ (Fin N)

/-- The actual differential of a scaled increment composed with a source map. -/
theorem material_increment_velocity (V : M → Ambient) (c : U → M) (a : ℝ) (y : U)
    (hV : MDifferentiableAt I 𝓘(ℝ, Ambient) V (c y)) (hc : MDifferentiableAt J I c y) :
    mvfderiv J (fun z ↦ a • V (c z)) y =
      a • (mvfderiv I V (c y)).comp (mfderiv J I c y) := by
  have hcomp := hV.comp y hc
  change mvfderiv J (a • (V ∘ c)) y = _
  calc
    _ = a • mvfderiv J (V ∘ c) y := by
      apply ContinuousLinearMap.ext
      intro u
      exact DFunLike.congr_fun (const_smul_mfderiv hcomp a) u
    _ = _ := by rw [mvfderiv_comp y hV hc]

/-- The operator norm is measured in a supplied normed coordinate space. Both
coordinate maps remain in the composed derivative. -/
theorem material_increment_directional_norm_le (V : M → Ambient) (c : U → M) (a : ℝ) (y : U)
    (hV : MDifferentiableAt I 𝓘(ℝ, Ambient) V (c y)) (hc : MDifferentiableAt J I c y)
    (ξ : G →L[ℝ] TangentSpace J y) (u : G) :
    ‖mvfderiv J (fun z ↦ a • V (c z)) y (ξ u)‖ ≤
      |a| * ‖(mvfderiv I V (c y)).comp ((mfderiv J I c y).comp ξ)‖ * ‖u‖ := by
  rw [material_increment_velocity V c a y hV hc]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (((mvfderiv I V (c y)).comp ((mfderiv J I c y).comp ξ)).le_opNorm u) (abs_nonneg a)

/-- The difference of the actual velocities of the two centered maps cancels
the common position and material center. The native velocities are normalized
by the reciprocal of the nonzero dilation. -/
theorem material_centered_velocity_change (F V : M → Ambient) (c : U → M)
    (center : Ambient) (s μ : ℝ) (hs : s ≠ 0) (y : U)
    (hF : MDifferentiableAt I 𝓘(ℝ, Ambient) F (c y))
    (hV : MDifferentiableAt I 𝓘(ℝ, Ambient) V (c y)) (hc : MDifferentiableAt J I c y) :
    mvfderiv J (fun z ↦ s⁻¹ • ((s • F + (s * μ) • V) (c z) - center)) y -
      mvfderiv J (fun z ↦ s⁻¹ • ((s • F) (c z) - center)) y =
      μ • (mvfderiv I V (c y)).comp (mfderiv J I c y) := by
  have hconst : MDifferentiableAt J 𝓘(ℝ, Ambient) (fun _ : U ↦ center) y :=
    mdifferentiableAt_const
  have hupdate := (hF.const_smul s).add (hV.const_smul (s * μ))
  have hnew : MDifferentiableAt J 𝓘(ℝ, Ambient)
      (fun z ↦ s⁻¹ • ((s • F + (s * μ) • V) (c z) - center)) y :=
    (((hupdate.comp y hc).sub hconst).const_smul s⁻¹)
  have hold : MDifferentiableAt J 𝓘(ℝ, Ambient)
      (fun z ↦ s⁻¹ • ((s • F) (c z) - center)) y :=
    ((((hF.const_smul s).comp y hc).sub hconst).const_smul s⁻¹)
  have positions : (fun z ↦ s⁻¹ • ((s • F + (s * μ) • V) (c z) - center) -
      s⁻¹ • ((s • F) (c z) - center)) = fun z ↦ μ • V (c z) := by
    funext z
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [← smul_sub, sub_sub_sub_cancel_right, add_sub_cancel_left, smul_smul,
      ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  rw [← mvfderiv_sub hnew hold]
  change mvfderiv J (fun z ↦ s⁻¹ • ((s • F + (s * μ) • V) (c z) - center) -
    s⁻¹ • ((s • F) (c z) - center)) y = _
  rw [positions]
  exact material_increment_velocity V c μ y hV hc

/-- The physical velocity bound and the material-chart transfer refer to the
same four coefficient fields and the same physical position update. -/
theorem quartic_material_velocity_and_transfer
    (F Fbar Werr A B C D : M → Ambient)
    (hF : ContMDiff I 𝓘(ℝ, Ambient) ∞ F) (hFbar : ContMDiff I 𝓘(ℝ, Ambient) ∞ Fbar)
    (hWerr : ContMDiff I 𝓘(ℝ, Ambient) ∞ Werr)
    (hA : ContMDiff I 𝓘(ℝ, Ambient) ∞ A) (hB : ContMDiff I 𝓘(ℝ, Ambient) ∞ B)
    (hC : ContMDiff I 𝓘(ℝ, Ambient) ∞ C) (hD : ContMDiff I 𝓘(ℝ, Ambient) ∞ D)
    (s h μ t : ℝ) (hμ : μ ≠ 0) (hdiff : F - Fbar = μ • Werr)
    (c : U → M) (center : Ambient) (y : U) (hc : MDifferentiableAt J I c y)
    (ξ : G →L[ℝ] TangentSpace J y)
    (g : LinearMap.BilinForm ℝ (TangentSpace I (c y)))
    (Dph Dbarph : SymmetricTensorSection (I := I) (M := M))
    (hdef : (μ^2)⁻¹ • (s^2 • g - inducedMetric (I := I) (s • F) (c y)) = h • Dph.val (c y)) :
    let V := quarticPosition t A B C D
    let P := s • F + (s * μ) • V
    let Dc := mfderiv J I c y
    let χ := Dc.comp ξ
    let cost := |t| * ‖(mvfderiv I A (c y)).comp χ‖ + |t|^2 * ‖(mvfderiv I B (c y)).comp χ‖ +
      |t|^3 * ‖(mvfderiv I C (c y)).comp χ‖ + |t|^4 * ‖(mvfderiv I D (c y)).comp χ‖
    let residual := h • (Dph.val (c y) - Dbarph.val (c y)) +
      comparisonResidual (I := I) h μ Dbarph (s • Fbar) (s • V) (c y) -
      metricCrossTerm (I := I) (s • Werr) (s • V) (c y)
    (∀ u, ‖mvfderiv J (fun z ↦ P (c z) - (s • F) (c z)) y (ξ u)‖ ≤
      |s * μ| * cost * ‖u‖) ∧
    ∀ v w, (μ^2)⁻¹ * ((s^2)⁻¹ * (s^2 • g) (Dc v) (Dc w) -
      inducedMetric (I := J) (fun z ↦ s⁻¹ • (P (c z) - center)) y v w) =
      (s^2)⁻¹ * residual (Dc v) (Dc w) := by
  let V := quarticPosition t A B C D
  have hV : ContMDiff I 𝓘(ℝ, Ambient) ∞ V :=
    (((contMDiff_const_rescale A hA t).add (contMDiff_const_rescale B hB (t^2))).add
      (contMDiff_const_rescale C hC (t^3))).add (contMDiff_const_rescale D hD (t^4))
  constructor
  · intro u
    have hinc : (fun z ↦ (s • F + (s * μ) • V) (c z) - (s • F) (c z)) =
        fun z ↦ (s * μ) • V (c z) := by
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, add_sub_cancel_left]
    rw [hinc]
    exact (material_increment_directional_norm_le V c (s * μ) y
      ((hV (c y)).mdifferentiableAt (by simp)) hc ξ u).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (norm_quarticPosition_velocity_le t A B C D hA hB hC hD (c y)
            ((mfderiv J I c y).comp ξ)) (abs_nonneg _))
          (norm_nonneg _))
  · intro v w
    exact physical_metric_transfer_in_material_chart F Fbar Werr V hF hFbar hWerr hV
      s h μ hμ hdiff c center y hc g Dph Dbarph hdef v w

#print axioms material_increment_velocity
#print axioms material_increment_directional_norm_le
#print axioms material_centered_velocity_change
#print axioms quartic_material_velocity_and_transfer

end CriticalEmbedding.Correction.Phase1
