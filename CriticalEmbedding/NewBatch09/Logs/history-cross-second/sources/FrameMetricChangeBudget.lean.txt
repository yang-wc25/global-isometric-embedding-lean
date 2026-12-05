import CriticalEmbedding.NewBatch09.Normal.OriginalMetricChangeBudget
import CriticalEmbedding.NewBatch09.Normal.InImageVelocityBudgets
import CriticalEmbedding.NewBatch09.Normal.BilinearEntryLower

/-! Actual frame inputs and the supported history price control the full
uncompensated change of the same independently specified original metric. -/

noncomputable section
open Set Manifold Bundle
open scoped ContDiff BigOperators

namespace CriticalEmbedding.NewBatch09

open Installation Installation.NativeAccelerationJets Convergence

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

/-- Actual geometric and finite-order input tables produce the uncompensated
original-residual change budget. History velocity is paid only on the closed
support of the forcing; the same coefficient and position table are derived. -/
theorem inImage_frame_originalResidual_change_jetBudget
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
    (H : ℝ) (hHist : WeightedJetBound J δ (tsupport W) (fderiv ℝ Werr) H) :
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
  let U : Fin q → D → V :=
    fun i x => frame x (strength x (EuclideanSpace.single i 1))
  let N := inImageNormalDisplacement μ Fbar U W
  let B := ‖bilinearEntries n‖ * ∑ i, R i
  let P := 2^(J+1) * (2^(J+1) * KE * KA) *
    halfCoefficientJetBudget (J+1) a (Real.sqrt (n : ℝ) * ∑ i, R i)
      (Real.sqrt (n : ℝ) * T)
  have hU (i : Fin q) : ContDiffOn ℝ ∞ (U i) O :=
    hframe.clm_apply (hstrength.clm_apply contDiffOn_const)
  have hrowJ (i : Fin q) :
      ContDiffOn ℝ (J+1 : ℕ) (normalizedNormalShapeRow μ Fbar (U i)) O :=
    (hrow i).of_le (by simp)
  have hAjet := normalRowEntryMap_weightedJetBound μ Fbar U hO (J+1) δ R hrowJ hR
  have hclass : ∀ x ∈ O, normalRowEntryMap μ Fbar U x ∈ FirstJetClass.firstJets B a := by
    intro x hx
    constructor
    · have h := hAjet.2 0 (Nat.zero_le (J+1)) x hx
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h
    · intro v
      exact (hfloor x hx v).trans
        (norm_le_bilinearEntries n (normalRowSynthesis μ Fbar U x v))
  have hinj : ∀ x ∈ O, Function.Injective (normalRowEntryMap μ Fbar U x) := by
    intro x hx
    exact UniformPolar.injective_of_lower _ a ha (hclass x hx).2
  have hframeJ : JetBudget (J+1) δ O O frame KE :=
    ⟨hframe.of_le (by simp), hE⟩
  have hstrengthJ : JetBudget (J+1) δ O O strength KA :=
    ⟨hstrength.of_le (by simp), hA⟩
  have hbud := inImage_frame_global_velocity_selfGram_jetBudgets μ Fbar frame strength W
    hO hbuf J δ B a T KE KA R ha hrow hW hclass hR hT hframeJ hstrengthJ
  have hpos : JetBudget (J+1) δ Set.univ Set.univ N P := by
    simpa only [norm_bilinearEntries] using hbud.1
  have hP : WeightedJetBound (J+1) δ (tsupport W) N P :=
    ⟨hpos.2.1, fun k hk x _ => hpos.2.2 k hk x (mem_univ x)⟩
  exact inImage_originalResidual_change_jetBudget g μ hμ F Fbar Werr hF hFbar hWerr
    hdiff U W hO hbuf hU hW hrow hn hinj himage J δ hP H hHist

end CriticalEmbedding.NewBatch09
