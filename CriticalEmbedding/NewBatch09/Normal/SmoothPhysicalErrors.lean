import CriticalEmbedding.Reference.MetricReserve
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates

/-! Smoothness of the actual normalized and original-scale physical residual errors. -/

noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology
namespace CriticalEmbedding.NewBatch09
open Installation Convergence.Smoothing Correction.Phase1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "Form" => ChartForm D
local notation "SectionM" => TensorSection (I := IM) (M := M)
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

private theorem originalResidual_smooth_section (g : MetricM) (F : M → Y)
    (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F) :
    ContMDiff IM (𝓘(ℝ,D).prod 𝓘(ℝ,Form)) ∞
      (fun x => TotalSpace.mk' Form x (continuousTensorSection (originalResidual g F) x)) := by
  obtain ⟨B, hB, hgram⟩ := Reference.exists_smooth_height_gram F hF
  have heq : continuousTensorSection (originalResidual g F) = g.inner - B := by
    funext x
    ext v w
    change g.inner x v w - GlobalEmbedding.Paper.inducedMetric (I := IM) F x v w =
      g.inner x v w - B x v w
    rw [hgram x v w]
  rw [heq]
  exact g.contMDiff.sub_section hB.2

/-- The new and old endpoints determine smooth residual sections in the actual
tangent bundle. Subtracting the supplied physical tensor at either scale
preserves this section regularity. -/
theorem physicalResidualErrors_contMDiff_sections
    (g : MetricM) (μ : ℝ) (F N : M → Y)
    (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hN : ContMDiff IM 𝓘(ℝ,Y) ∞ N)
    (T : (x : M) → TangentForm D x)
    (hT : ContMDiff IM (𝓘(ℝ,D).prod 𝓘(ℝ,Form)) ∞
      (fun x => TotalSpace.mk' Form x (T x))) :
    let Tlin : SectionM := fun x => (T x).toLinearMap₁₂
    let Rchange := originalResidual g (F + μ • N) - originalResidual g F
    let Err := (μ ^ 2)⁻¹ • Rchange - Tlin
    let Raw := Rchange - μ ^ 2 • Tlin
    ContMDiff IM (𝓘(ℝ,D).prod 𝓘(ℝ,Form)) ∞
        (fun x => TotalSpace.mk' Form x (continuousTensorSection Err x)) ∧
      ContMDiff IM (𝓘(ℝ,D).prod 𝓘(ℝ,Form)) ∞
        (fun x => TotalSpace.mk' Form x (continuousTensorSection Raw x)) := by
  intro Tlin Rchange Err Raw
  have hFnew := hF.add (GlobalEmbedding.Offline.contMDiff_const_rescale N hN μ)
  have hnew := originalResidual_smooth_section g (F + μ • N) hFnew
  have hold := originalResidual_smooth_section g F hF
  have hsub : continuousTensorSection Rchange =
      continuousTensorSection (originalResidual g (F + μ • N)) -
        continuousTensorSection (originalResidual g F) := by
    funext x
    ext v w
    rfl
  have hchange : ContMDiff IM (𝓘(ℝ,D).prod 𝓘(ℝ,Form)) ∞
      (fun x => TotalSpace.mk' Form x (continuousTensorSection Rchange x)) := by
    rw [hsub]
    exact hnew.sub_section hold
  have herr : continuousTensorSection Err = (μ ^ 2)⁻¹ • continuousTensorSection Rchange - T := by
    funext x
    ext v w
    rfl
  have hraw : continuousTensorSection Raw = continuousTensorSection Rchange - μ ^ 2 • T := by
    funext x
    ext v w
    rfl
  rw [herr, hraw]
  exact ⟨(hchange.const_smul_section (a := (μ ^ 2)⁻¹)).sub_section hT,
    hchange.sub_section (hT.const_smul_section (a := μ ^ 2))⟩

end CriticalEmbedding.NewBatch09
