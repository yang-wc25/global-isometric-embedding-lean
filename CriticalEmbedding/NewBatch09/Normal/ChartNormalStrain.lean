import CriticalEmbedding.NewBatch09.Normal.NormalStrainJets
import CriticalEmbedding.Convergence.Smoothing.TensorFieldPairings
import CriticalEmbedding.Installation.NativeNaturality
import GlobalEmbedding.Paper.NormalSpace

/-! The genuine manifold linear strain, observed in a true maximal chart.
The normal constraint concerns the same map whose actual differential occurs
in the strain. The historical cross and quadratic Gram are separate terms. -/

noncomputable section
open Manifold Bundle Set Function GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators

namespace CriticalEmbedding.NewBatch09

open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "IV" => 𝓘(ℝ, E N)

private local instance dualNorm : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ (ChartForm (E n)) := inferInstance

/-- A coordinate derivative is in the actual manifold differential image.
Thus the same genuine normal field is orthogonal in the chosen chart. -/
theorem normalField_chart_mem_orthogonal
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (P Z : M → E N) (hP : ContMDiff IM IV ∞ P)
    {O : Set (E n)} (hOe : O ⊆ e.target)
    (hn : ∀ y ∈ O, Z (e.symm y) ∈ normalSpace (I := IM) P (e.symm y))
    {y : E n} (hy : y ∈ O) :
    (Z ∘ (e.symm : E n → M)) y ∈
      (LinearMap.range (fderiv ℝ (P ∘ (e.symm : E n → M)) y).toLinearMap)ᗮ := by
  change Z (e.symm y) ∈ Installation.PolarGap.firstJetNormal
    (fderiv ℝ (P ∘ (e.symm : E n → M)) y)
  rw [Installation.chart_firstJetNormal_eq P e he y (hOe hy)
    (hP.contMDiffAt.mdifferentiableAt (by simp))]
  exact hn y hy

/-- This is the original normalized manifold linearStrain, with both slots
transported through the same inverse chart. No normality is needed here. -/
theorem chartLinearStrain_eqOn_normalMixed
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (P Z : M → E N) (hP : ContMDiff IM IV ∞ P) (hZ : ContMDiff IM IV ∞ Z) (μ : ℝ) :
    EqOn (chartTensorField e (linearStrain (I := IM) μ P Z))
      (fun y => μ⁻¹ • normalMixedTensor (P ∘ (e.symm : E n → M))
        (Z ∘ (e.symm : E n → M)) y) e.target := by
  intro y hy
  change chartTensorField e (μ⁻¹ • metricCrossTerm (I := IM) P Z) y = _
  rw [chartTensorField_smul]
  change μ⁻¹ • chartTensorField e (metricCrossTerm (I := IM) P Z) y = _
  congr 1
  rw [chartTensorField_metricCrossTerm_eqOn e he P Z hP hZ hy]
  ext v w
  rfl

/-- Differentiation preserves the exact normalization on the same open buffer. -/
theorem chartLinearStrain_jet_eq
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (P Z : M → E N) (hP : ContMDiff IM IV ∞ P) (hZ : ContMDiff IM IV ∞ Z)
    (μ : ℝ) (k : ℕ) {O : Set (E n)} (hO : IsOpen O) (hOe : O ⊆ e.target)
    {x : E n} (hx : x ∈ O) :
    iteratedFDerivWithin ℝ k (chartTensorField e (linearStrain (I := IM) μ P Z)) O x =
      μ⁻¹ • iteratedFDerivWithin ℝ k
        (normalMixedTensor (P ∘ (e.symm : E n → M)) (Z ∘ (e.symm : E n → M))) O x := by
  have hm : ContDiffOn ℝ ∞
      (normalMixedTensor (P ∘ (e.symm : E n → M)) (Z ∘ (e.symm : E n → M))) O := by
    apply ((chartTensorField_metricCrossTerm_contDiffOn e he P Z hP hZ).mono hOe).congr
    intro y hy
    rw [chartTensorField_metricCrossTerm_eqOn e he P Z hP hZ (hOe hy)]
    ext v w
    rfl
  have heq := (chartLinearStrain_eqOn_normalMixed e he P Z hP hZ μ).mono hOe
  rw [iteratedFDerivWithin_congr (𝕜 := ℝ) heq hx k]
  change iteratedFDerivWithin ℝ k
    (μ⁻¹ • normalMixedTensor (P ∘ (e.symm : E n → M)) (Z ∘ (e.symm : E n → M))) O x = _
  exact iteratedFDerivWithin_const_smul_apply (i := k) (a := μ⁻¹)
    ((hm x hx).of_le (by simp)) hO.uniqueDiffOn hx

/-- The full original linear-strain tensor is paid by normal values and their
derivatives only through order k, and the comparison-map Hessian jets. -/
theorem chartLinearStrain_normal_jet_le
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (P Z : M → E N) (hP : ContMDiff IM IV ∞ P) (hZ : ContMDiff IM IV ∞ Z)
    (μ : ℝ) (k : ℕ) {O : Set (E n)} (hO : IsOpen O) (hOe : O ⊆ e.target)
    (hn : ∀ y ∈ O, Z (e.symm y) ∈ normalSpace (I := IM) P (e.symm y))
    {x : E n} (hx : x ∈ O) :
    ‖iteratedFDerivWithin ℝ k (chartTensorField e (linearStrain (I := IM) μ P Z)) O x‖ ≤
      2 * |μ⁻¹| * ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) *
        ‖iteratedFDeriv ℝ d (Z ∘ (e.symm : E n → M)) x‖ *
        ‖iteratedFDeriv ℝ (k - d + 2) (P ∘ (e.symm : E n → M)) x‖ := by
  have hp := ((hP.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono hOe
  have hz := ((hZ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono hOe
  have hnormal := fun y hy => normalField_chart_mem_orthogonal e he P Z hP hOe hn (y := y) hy
  have hbound := normalMixedTensor_jet_le (P ∘ (e.symm : E n → M))
    (Z ∘ (e.symm : E n → M)) hO k (hp.of_le (by simp)) (hz.of_le (by simp)) hnormal hx
  rw [chartLinearStrain_jet_eq e he P Z hP hZ μ k hO hOe hx,
    norm_smul, Real.norm_eq_abs, iteratedFDerivWithin_of_isOpen _ hO hx]
  exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg μ⁻¹)).trans_eq (by ring)

/-- Weighted finite-order form of the same actual manifold tensor estimate. -/
theorem chartLinearStrain_normal_weighted_jet_le
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (P Z : M → E N) (hP : ContMDiff IM IV ∞ P) (hZ : ContMDiff IM IV ∞ Z)
    (μ : ℝ) (k : ℕ) {O : Set (E n)} (hO : IsOpen O) (hOe : O ⊆ e.target)
    (hn : ∀ y ∈ O, Z (e.symm y) ∈ normalSpace (I := IM) P (e.symm y))
    {x : E n} (hx : x ∈ O) (δ : ℝ) (hδ : 0 ≤ δ) :
    δ^k * ‖iteratedFDerivWithin ℝ k (chartTensorField e (linearStrain (I := IM) μ P Z)) O x‖ ≤
      2 * |μ⁻¹| * ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) *
        (δ^d * ‖iteratedFDeriv ℝ d (Z ∘ (e.symm : E n → M)) x‖) *
        (δ^(k-d) * ‖iteratedFDeriv ℝ (k - d + 2) (P ∘ (e.symm : E n → M)) x‖) := by
  have hp := ((hP.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono hOe
  have hz := ((hZ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono hOe
  have hnormal := fun y hy => normalField_chart_mem_orthogonal e he P Z hP hOe hn (y := y) hy
  have hbound := normalMixedTensor_weighted_jet_le (P ∘ (e.symm : E n → M))
    (Z ∘ (e.symm : E n → M)) hO k (hp.of_le (by simp)) (hz.of_le (by simp)) hnormal hx δ hδ
  rw [chartLinearStrain_jet_eq e he P Z hP hZ μ k hO hOe hx,
    norm_smul, Real.norm_eq_abs, iteratedFDerivWithin_of_isOpen _ hO hx]
  calc
    _ = |μ⁻¹| * (δ^k * ‖iteratedFDeriv ℝ k
        (normalMixedTensor (P ∘ (e.symm : E n → M)) (Z ∘ (e.symm : E n → M))) x‖) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbound (abs_nonneg μ⁻¹)).trans_eq (by ring)

end CriticalEmbedding.NewBatch09
