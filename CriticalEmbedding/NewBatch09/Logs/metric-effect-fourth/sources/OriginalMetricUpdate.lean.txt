import CriticalEmbedding.Convergence.MetricHistory
import CriticalEmbedding.Convergence.Smoothing.TensorFieldPairings
import CriticalEmbedding.NewBatch09.Normal.SupportedNormalRegularity
import CriticalEmbedding.NewBatch09.Normal.SupportedNormalStrain

/-! The actual prescribed-metric defect after adding the supported normal displacement. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff

namespace CriticalEmbedding.NewBatch09

open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Installation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {n q : ℕ}
local notation "D" => E n
local notation "V" => E (criticalDim n)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
local notation "IM" => 𝓘(ℝ,D)

/-- After compensating the prescribed forcing and the true history cross term,
the change in the divided original defect is the negative self-Gram of the
very same normal displacement, as a full function of both tensor slots. -/
theorem inImage_originalResidual_update_eq
    (g : ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : D → Type _))
    (μ : ℝ) (hμ : μ ≠ 0) (F Fbar Werr : D → V)
    (hF : ContDiff ℝ ∞ F) (hFbar : ContDiff ℝ ∞ Fbar)
    (hWerr : ContDiff ℝ ∞ Werr) (hdiff : F - Fbar = μ • Werr)
    (U : Fin q → D → V) (W : D → Form) {O : Set D}
    (hO : IsOpen O) (hbuf : tsupport W ⊆ O)
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) O) (hW : ContDiffOn ℝ ∞ W O)
    (hrow : ∀ i, ContDiffOn ℝ ∞ (normalizedNormalShapeRow μ Fbar (U i)) O)
    (hn : ∀ i, ∀ x ∈ O,
      U i x ∈ (LinearMap.range (fderiv ℝ Fbar x).toLinearMap)ᗮ)
    (hinj : ∀ x ∈ O, Function.Injective (normalRowEntryMap μ Fbar U x))
    (himage : ∀ x ∈ O, bilinearEntries n (W x) ∈ (normalRowEntryMap μ Fbar U x).range) :
    let N := inImageNormalDisplacement μ Fbar U W
    let e := OpenPartialHomeomorph.refl D
    (fun x => chartHistoryTensor g μ (F + μ • N) e x -
      chartHistoryTensor g μ F e x - W x + normalMixedTensor Werr N x) =
      (fun x => -orderedGram (fderiv ℝ N x) (fderiv ℝ N x)) := by
  intro N e
  have hN : ContDiff ℝ ∞ N :=
    contDiff_inImageNormalDisplacement_of_tsupport μ Fbar U W hO hbuf hrow hW hU hinj
  have hstrain : (fun x => μ⁻¹ • normalMixedTensor Fbar N x) = fun x => -W x :=
    inImage_normal_strain_eq_of_tsupport μ Fbar U W hO hbuf
      (hFbar.contDiffOn.of_le (by simp)) (fun i => (hU i).differentiableOn (by simp)) hn
      (fun i => (hrow i).of_le (by simp)) (hW.of_le (by simp)) hinj himage
  have he : e ∈ IsManifold.maximalAtlas IM ∞ D := IsManifold.chart_mem_maximalAtlas (I := IM) (0 : D)
  have hcross (G : D → V) (hG : ContDiff ℝ ∞ G) (x v w : D) :
      chartBilinCoefficient e (metricCrossTerm (I := IM) G N) v w x =
        normalMixedTensor G N x v w :=
    metricCrossTerm_chart_eqOn e he G N hG.contMDiff hN.contMDiff v w (show x ∈ e.target from mem_univ x)
  have hgram (x v w : D) : chartBilinCoefficient e (inducedMetric (I := IM) N) v w x =
      orderedGram (fderiv ℝ N x) (fderiv ℝ N x) v w :=
    congrArg (fun T : Form => T v w)
      (chartTensorField_inducedMetric_eqOn e he N hN.contMDiff (show x ∈ e.target from mem_univ x))
  funext x
  ext v w
  let p := e.symm x
  let a := inverseChartTangent e x v
  let b := inverseChartTangent e x w
  have htransfer := normalized_actual_metric_transfer F Fbar Werr N hF.contMDiff hFbar.contMDiff
    hWerr.contMDiff hN.contMDiff μ hμ hdiff p (g.inner p).toLinearMap₁₂
  have hslots := congrArg (fun T : LinearMap.BilinForm ℝ (TangentSpace IM p) => T a b) htransfer
  have hupdate : chartHistoryTensor g μ (F + μ • N) e x v w = chartHistoryTensor g μ F e x v w -
      μ⁻¹ * chartBilinCoefficient e (metricCrossTerm (I := IM) Fbar N) v w x -
      chartBilinCoefficient e (inducedMetric (I := IM) N) v w x -
      chartBilinCoefficient e (metricCrossTerm (I := IM) Werr N) v w x := by
    change ((μ^2)⁻¹ • ((g.inner p).toLinearMap₁₂ - inducedMetric (I := IM) (F + μ • N) p)) a b =
      ((μ^2)⁻¹ • ((g.inner p).toLinearMap₁₂ - inducedMetric (I := IM) F p)) a b -
        μ⁻¹ * metricCrossTerm (I := IM) Fbar N p a b - inducedMetric (I := IM) N p a b -
        metricCrossTerm (I := IM) Werr N p a b
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using hslots
  rw [hcross Fbar hFbar x v w, hgram x v w, hcross Werr hWerr x v w] at hupdate
  have hnegative := congrArg (fun T : Form => T v w) (congrFun hstrain x)
  change μ⁻¹ * normalMixedTensor Fbar N x v w = -(W x v w) at hnegative
  change chartHistoryTensor g μ (F + μ • N) e x v w - chartHistoryTensor g μ F e x v w -
    W x v w + normalMixedTensor Werr N x v w = -orderedGram (fderiv ℝ N x) (fderiv ℝ N x) v w
  linarith only [hupdate, hnegative]

end CriticalEmbedding.NewBatch09
