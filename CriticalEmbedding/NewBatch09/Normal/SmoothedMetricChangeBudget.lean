import CriticalEmbedding.NewBatch09.Normal.FrameMetricChangeBudget
import CriticalEmbedding.NewBatch09.Normal.SmoothingHistoryBudget
import CriticalEmbedding.NewBatch09.Normal.ChartHistoryGerms

noncomputable section
open Set Filter Manifold Bundle MeasureTheory GlobalEmbedding.Offline
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.NewBatch09
open Installation Installation.NativeAccelerationJets Convergence Convergence.Smoothing
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
variable {n q : ℕ}
local notation "D" => E n
local notation "V" => E (criticalDim n)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
local notation "IM" => 𝓘(ℝ, D)

private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

/-- The same actual chart smoothing supplies the supported history price for
the original metric change of the canonical finite normal displacement. -/
theorem inImage_frame_smoothed_originalResidual_change_jetBudget
    (g : ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : D → Type _))
    (μ : ℝ) (hμ : μ ≠ 0) (F Fbar Werr : D → V)
    (hF : ContDiff ℝ ∞ F) (hFbar : ContDiff ℝ ∞ Fbar)
    (hWerr : ContDiff ℝ ∞ Werr) (hdiff : F - Fbar = μ • Werr)
    (frame : D → E q →L[ℝ] V) (strength : D → E q →L[ℝ] E q)
    (W : D → Form) {O : Set D} (hO : IsOpen O) (hbuf : tsupport W ⊆ O)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) (a T KE KA : ℝ) (R : Fin q → ℝ)
    (ha : 0 < a)
    (hframe : ContDiffOn ℝ ∞ frame O)
    (hstrength : ContDiffOn ℝ ∞ strength O)
    (hW : ContDiffOn ℝ ∞ W O)
    (hrow : ∀ i, ContDiffOn ℝ ∞
      (normalizedNormalShapeRow μ Fbar
        (fun x => frame x (strength x (EuclideanSpace.single i 1)))) O)
    (hn : ∀ i, ∀ x ∈ O, frame x (strength x (EuclideanSpace.single i 1)) ∈
      (LinearMap.range (fderiv ℝ Fbar x).toLinearMap)ᗮ)
    (hfloor : ∀ x ∈ O, ∀ v : E q, a * ‖v‖ ≤
      ‖normalRowSynthesis μ Fbar
        (fun i y => frame y (strength y (EuclideanSpace.single i 1))) x v‖)
    (himage : ∀ x ∈ O, bilinearEntries n (W x) ∈
      (normalRowEntryMap μ Fbar
        (fun i y => frame y (strength y (EuclideanSpace.single i 1))) x).range)
    (hR : ∀ i, WeightedJetBound (J+1) δ O
      (normalizedNormalShapeRow μ Fbar
        (fun x => frame x (strength x (EuclideanSpace.single i 1)))) (R i))
    (hT : WeightedJetBound (J+1) δ O W T)
    (hE : WeightedJetBound (J+1) δ O frame KE)
    (hA : WeightedJetBound (J+1) δ O strength KA)
    {M ι : Type*} [TopologicalSpace M] [ChartedSpace D M]
    (m : ℕ) (hJm : J ≤ m)
    (part : SmoothPartitionOfUnity ι IM M univ)
    (atlas : ι → OpenPartialHomeomorph M D)
    (hatlas : ∀ i, atlas i ∈ IsManifold.maximalAtlas IM ∞ M)
    (hpart : part.IsSubordinate (fun i => (atlas i).source))
    (θ : ι → D → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (atlas i).target)
    (Fstar Wold : M → V) (hWold : ContMDiff IM 𝓘(ℝ,V) ∞ Wold)
    (aobs : OpenPartialHomeomorph M D)
    (haobs : aobs ∈ IsManifold.maximalAtlas IM ∞ M)
    (hQ : tsupport W ⊆ aobs.target)
    {b u h ε : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hu : 0 < u) (hh : 0 < h)
    (hbwidth : b = u * h^ε) (hratio : (δ : ℝ)/u ≤ h^ε)
    (L : ℕ) {CP CT BW : ℝ} (hCP0 : 0 ≤ CP) (hCT0 : 0 ≤ CT) (hBW0 : 0 ≤ BW)
    (hL : ∀ z ∈ tsupport W, (part.fintsupport (aobs.symm z)).card ≤ L)
    (hCP : ∀ z ∈ tsupport W, ∀ i ∈ part.fintsupport (aobs.symm z), ∀ k ≤ J+1,
      ‖iteratedFDeriv ℝ k ((part i) ∘ aobs.symm) z‖ ≤ CP)
    (hCT : ∀ z ∈ tsupport W, ∀ i ∈ part.fintsupport (aobs.symm z),
      ∀ k, 1 ≤ k → k ≤ J+1 →
        ‖iteratedFDeriv ℝ k ((atlas i) ∘ aobs.symm) z‖ ≤ CT^k)
    (hbuffer : ∀ z ∈ tsupport W, ∀ i ∈ part.fintsupport (aobs.symm z),
      Metric.ball (atlas i (aobs.symm z)) (2*b) ⊆ (atlas i).target)
    (hplateau : ∀ z ∈ tsupport W, ∀ i ∈ part.fintsupport (aobs.symm z),
      EqOn (θ i) (fun _ => 1) (Metric.ball (atlas i (aobs.symm z)) (2*b)))
    (hsource : ∀ z ∈ tsupport W, ∀ i ∈ part.fintsupport (aobs.symm z),
      ∀ w ∈ Metric.ball (atlas i (aobs.symm z)) (2*b),
        u^m * ‖iteratedFDeriv ℝ (m+3) (Wold ∘ (atlas i).symm) w‖ ≤ BW)
    (hcur : ∀ x ∈ tsupport W,
      F =ᶠ[𝓝 x] (Fstar + μ • Wold) ∘ (aobs.symm : D → M))
    (hbar : ∀ x ∈ tsupport W,
      Fbar =ᶠ[𝓝 x]
        (Fstar + μ • chartSmoothing volume
          (scaledMomentKernel b (smoothingKernel n m)) part atlas θ Wold) ∘
            (aobs.symm : D → M)) :
    let H := uniformMomentCost m L CP CT 0 BW * u^2 * h^(ε * ((m+2 : ℕ) : ℝ))
    let N := inImageNormalDisplacement μ Fbar
      (fun i x => frame x (strength x (EuclideanSpace.single i 1))) W
    let P := 2^(J+1) * (2^(J+1) * KE * KA) *
      halfCoefficientJetBudget (J+1) a (Real.sqrt (n : ℝ) * ∑ i, R i)
        (Real.sqrt (n : ℝ) * T)
    let e := OpenPartialHomeomorph.refl D
    JetBudget J δ Set.univ Set.univ
      (fun x => chartHistoryTensor g μ (F + μ • N) e x -
        chartHistoryTensor g μ F e x - W x)
      (2^J * ((P / (δ : ℝ))^2 + 2 * H * (P / (δ : ℝ)))) := by
  dsimp only
  let SW : M → V := chartSmoothing volume
    (scaledMomentKernel b (smoothingKernel n m)) part atlas θ Wold
  let H := uniformMomentCost m L CP CT 0 BW * u^2 * h^(ε * ((m+2 : ℕ) : ℝ))
  have hsrc : WeightedJetBound J δ (tsupport W)
      (fderiv ℝ ((Wold - SW) ∘ (aobs.symm : D → M))) H := by
    exact chartSmoothing_history_weightedJetBound n m J hJm part atlas hatlas hpart
      θ hθ hc hs Wold hWold aobs haobs hQ δ hb hb1 hu hh hbwidth hratio L
      hCP0 hCT0 hBW0 hL hCP hCT hbuffer hplateau hsource
  have hg := chartHistoryError_eventuallyEq aobs Fstar Wold SW F Fbar Werr μ hμ
    hdiff hcur hbar
  have hHist : WeightedJetBound J δ (tsupport W) (fderiv ℝ Werr) H :=
    chartHistoryVelocity_weightedJetBound_of_germs aobs Wold SW Werr hg J δ hsrc
  exact inImage_frame_originalResidual_change_jetBudget g μ hμ F Fbar Werr
    hF hFbar hWerr hdiff frame strength W hO hbuf J δ a T KE KA R ha hframe
    hstrength hW hrow hn hfloor himage hR hT hE hA H hHist

end CriticalEmbedding.NewBatch09
