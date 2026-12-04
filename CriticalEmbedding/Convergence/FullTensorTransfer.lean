import CriticalEmbedding.Convergence.Smoothing.TensorFieldPairings

/-! Full tensor norm form of L03, for the original metric and the same
installed correction. Scalar slot estimates are not substituted for the
norm of the actual tensor; their equivalence is used explicitly. -/

noncomputable section
open Manifold Bundle Set Function GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Correction.Phase1 Smoothing Installation

local instance (priority := 2100) fullTensorTransferSeminormedGroup
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The incoming tensor regularity follows from its actual original-g
residual identity. It is not an independent regularity assumption. -/
theorem incoming_tensor_contDiffOn
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    (F : M → E (criticalDim n)) (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    {h μ : ℝ} (hh : h ≠ 0)
    (D : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (hdef : ∀ z ∈ e.target, (μ^2)⁻¹ • originalResidual g F (e.symm z) = h • D.val (e.symm z)) :
    ContDiffOn ℝ ∞ (chartTensorField e D.val) e.target := by
  have hs := (chartTensorField_originalResidual_contDiffOn e he g F hF).const_smul (h⁻¹ * (μ^2)⁻¹)
  apply hs.congr
  intro z hz
  ext v w
  change chartBilinCoefficient e D.val v w z =
    (h⁻¹ * (μ^2)⁻¹) * chartBilinCoefficient e (originalResidual g F) v w z
  have hcoef := congrArg (fun T : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ,E n) (e.symm z)) =>
    T (inverseChartTangent e z v) (inverseChartTangent e z w)) (hdef z hz)
  change (μ^2)⁻¹ * chartBilinCoefficient e (originalResidual g F) v w z =
    h * chartBilinCoefficient e D.val v w z at hcoef
  calc
    _ = h⁻¹ * (h * chartBilinCoefficient e D.val v w z) := by
      rw [← mul_assoc, inv_mul_cancel₀ hh, one_mul]
    _ = h⁻¹ * ((μ^2)⁻¹ * chartBilinCoefficient e (originalResidual g F) v w z) :=
      congrArg (fun t : ℝ => h⁻¹*t) hcoef.symm
    _ = _ := by ring

/-- The same actual outgoing full tensor has the paper's contraction at each
order i≤m. The moment and comparison hypotheses are norms of the actual
full tensors, while both velocity bounds concern the same Werr and V.
The only tensor smoothness supplied by the caller is that of the actual
smoothed Dbar; all original-residual and comparison regularity is derived. -/
theorem actual_transfer_full_tensor_contraction
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    (F Fbar Werr V : M → E (criticalDim n))
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    (hFbar : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fbar)
    (hWerr : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Werr)
    (hV : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ V)
    (h μ : ℝ) (hμ : μ ≠ 0) (hdiff : F - Fbar = μ • Werr)
    (D Dbar : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (hDbar : ContMDiff 𝓘(ℝ,E n) (𝓘(ℝ,E n).prod 𝓘(ℝ,ChartForm (E n))) ∞
      (fun x => TotalSpace.mk' (ChartForm (E n)) x (continuousTensorSection Dbar.val x)))
    (hdef : ∀ z ∈ e.target, (μ^2)⁻¹ • originalResidual g F (e.symm z) = h • D.val (e.symm z))
    (x : E n) (hx : x ∈ e.target) (m i : ℕ) (him : i ≤ m)
    {a u ε C R A B : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (ha : 0 < a)
    (hu : 0 < u) (hu1 : u ≤ 1) (hwidth : a/u ≤ h^ε)
    (hε : 0 ≤ ε) (hgrade : 4.88 ≤ ε * (m : ℝ))
    (hC0 : 0 ≤ C) (hR0 : 0 ≤ R) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hC : a^i * ‖iteratedFDeriv ℝ i (chartTensorField e (D.val - Dbar.val)) x‖ ≤
      C * (a/u)^i * h^(ε*((m-i : ℕ) : ℝ)))
    (hR : a^i * ‖iteratedFDeriv ℝ i
      (chartTensorField e (comparisonResidual (I := 𝓘(ℝ,E n)) h μ Dbar Fbar V)) x‖ ≤
        R * h^(2+1/8 : ℝ))
    (hA : ∀ j ≤ i, a^j * ‖iteratedFDeriv ℝ (j+1) (Werr ∘ (e.symm : E n → M)) x‖ ≤
      A * u^2 * (a/u)^j * h^(ε*((m+2-j : ℕ) : ℝ)))
    (hB : ∀ j ≤ i, a^j * ‖iteratedFDeriv ℝ (j+1) (V ∘ (e.symm : E n → M)) x‖ ≤
      B * h^(2/5 : ℝ)) :
    a^i * ‖iteratedFDeriv ℝ i
      (chartTensorField e (fun p => (μ^2)⁻¹ • originalResidual g (F + μ • V) p)) x‖ ≤
      (C + R + 2*(2:ℝ)^m*A*B) * h^(65/32+1/64 : ℝ) := by
  have hnh := e.open_target.mem_nhds hx
  have hDin := incoming_tensor_contDiffOn e he g F hF hh.ne' D hdef
  have hDsm := chartTensorField_contDiffOn e he Dbar.val hDbar
  have hcmp := chartTensorField_comparisonResidual_contDiffOn e he h μ Dbar hDsm Fbar V hFbar hV
  have hDpoint : ContDiffAt ℝ i (chartTensorField e D.val) x :=
    (hDin.contDiffAt hnh).of_le (by simp)
  have hDbarpoint : ContDiffAt ℝ i (chartTensorField e Dbar.val) x :=
    (hDsm.contDiffAt hnh).of_le (by simp)
  have hdiscrepancy : ContDiffAt ℝ i (chartTensorField e (D.val-Dbar.val)) x := by
    rw [chartTensorField_sub]
    exact hDpoint.sub hDbarpoint
  have hcomparison : ContDiffAt ℝ i
      (chartTensorField e (comparisonResidual (I := 𝓘(ℝ,E n)) h μ Dbar Fbar V)) x :=
    (hcmp.contDiffAt hnh).of_le (by simp)
  have hscaled : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (μ • V) :=
    (show ContDiff ℝ ∞ (fun v : E (criticalDim n) => μ • v) from
      contDiff_id.const_smul μ).contMDiff.comp hV
  have hnew := chartTensorField_originalResidual_contDiffOn e he g (F+μ•V)
    (hF.add hscaled)
  have hout : ContDiffAt ℝ i
      (chartTensorField e (fun p => (μ^2)⁻¹ • originalResidual g (F+μ•V) p)) x := by
    change ContDiffAt ℝ i (chartTensorField e ((μ^2)⁻¹ • originalResidual g (F+μ•V))) x
    rw [chartTensorField_smul]
    exact ((hnew.const_smul (μ^2)⁻¹).contDiffAt hnh).of_le (by simp)
  apply weighted_bilinear_jet_norm_le hout ha (by positivity)
  intro v w
  have hDv : ContDiffAt ℝ i (chartBilinCoefficient e D.val v w) x :=
    (hDpoint.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hDbarv : ContDiffAt ℝ i (chartBilinCoefficient e Dbar.val v w) x :=
    (hDbarpoint.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hc : a^i * ‖iteratedFDeriv ℝ i (chartBilinCoefficient e (D.val-Dbar.val) v w) x‖ ≤
      (C*‖v‖*‖w‖) * (a/u)^i * h^(ε*((m-i : ℕ) : ℝ)) := by
    have hb := bilinear_coefficient_jet_norm_le hdiscrepancy v w
    calc
      _ ≤ a^i * (‖iteratedFDeriv ℝ i (chartTensorField e (D.val-Dbar.val)) x‖ * ‖v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg ha.le i)
      _ = (a^i * ‖iteratedFDeriv ℝ i (chartTensorField e (D.val-Dbar.val)) x‖) * (‖v‖*‖w‖) := by ring
      _ ≤ (C*(a/u)^i*h^(ε*((m-i : ℕ) : ℝ))) * (‖v‖*‖w‖) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
      _ = _ := by ring
  have hr : a^i * ‖iteratedFDeriv ℝ i
      (chartBilinCoefficient e (comparisonResidual (I := 𝓘(ℝ,E n)) h μ Dbar Fbar V) v w) x‖ ≤
        (R*‖v‖*‖w‖) * h^(2+1/8 : ℝ) := by
    have hb := bilinear_coefficient_jet_norm_le hcomparison v w
    calc
      _ ≤ a^i * (‖iteratedFDeriv ℝ i
          (chartTensorField e (comparisonResidual (I := 𝓘(ℝ,E n)) h μ Dbar Fbar V)) x‖ * ‖v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg ha.le i)
      _ = (a^i * ‖iteratedFDeriv ℝ i
          (chartTensorField e (comparisonResidual (I := 𝓘(ℝ,E n)) h μ Dbar Fbar V)) x‖) * (‖v‖*‖w‖) := by ring
      _ ≤ (R*h^(2+1/8 : ℝ)) * (‖v‖*‖w‖) :=
        mul_le_mul_of_nonneg_right hR (by positivity)
      _ = _ := by ring
  have ht := actual_transfer_chart_contraction e he g F Fbar Werr V hF hFbar hWerr hV
    h μ hμ hdiff D Dbar hdef x v w hx i hDv hDbarv m him hh hh1 ha.le hu hu1 hwidth hε hgrade
    (by positivity) (by positivity) hA0 hB0 hc hr hA hB
  exact ht.trans_eq (by ring)

#print axioms incoming_tensor_contDiffOn
#print axioms actual_transfer_full_tensor_contraction

end CriticalEmbedding.Convergence
