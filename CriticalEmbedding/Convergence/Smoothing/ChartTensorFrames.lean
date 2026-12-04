module

public import CriticalEmbedding.Convergence.Smoothing.ChartTensorSmoothing
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Native tensor frames for supplied members of the maximal smooth atlas.
All tangent vectors are transported through the derivative of the actual
coordinate map or its inverse. Only the tangent space of the normed model is
identified with the model itself. -/

@[expose] public section
noncomputable section
open Set Function Manifold IsManifold Bundle
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence.Smoothing

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The actual forward tangent map in an arbitrary chosen coordinate chart. -/
def forwardChartFrame (e : OpenPartialHomeomorph M E) (x : M) :
    TangentSpace 𝓘(ℝ,E) x →L[ℝ] E :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x)).toContinuousLinearMap.comp
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (e : M → E) x)

/-- The inverse tangent map lands at the inverse-chart point. -/
def backwardChartFrame (e : OpenPartialHomeomorph M E) (z : E) :
    E →L[ℝ] TangentSpace 𝓘(ℝ,E) (e.symm z) :=
  (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (e.symm : E → M) z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap

theorem maximalChart_mdifferentiable {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) : e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩

/-- On its source the frame is a genuine continuous linear equivalence.
It uses the two actual derivatives of the local diffeomorphism. -/
def maximalChartFrame {e : OpenPartialHomeomorph M E} (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {x : M} (hx : x ∈ e.source) : TangentSpace 𝓘(ℝ,E) x ≃L[ℝ] E :=
  ((maximalChart_mdifferentiable he).mfderiv hx).trans (NormedSpace.fromTangentSpace (e x))

theorem maximalChartFrame_apply {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {x : M} (hx : x ∈ e.source)
    (v : TangentSpace 𝓘(ℝ,E) x) : maximalChartFrame he hx v = forwardChartFrame e x v := rfl

/-- Equality of the base points is witnessed by the chart inverse identity
before comparing the two actual inverse tangent maps. -/
theorem maximalChartFrame_symm_apply {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {x : M} (hx : x ∈ e.source) (v : E) :
    (maximalChartFrame he hx).symm v = (e.left_inv hx) ▸ backwardChartFrame e (e x) v := by
  have cast_eq (y : M) (h : y = x) (w : TangentSpace 𝓘(ℝ,E) y) :
      (h ▸ w : TangentSpace 𝓘(ℝ,E) x) = tangentSpaceCast 𝓘(ℝ,E) y x w := by
    subst y
    rfl
  rw [cast_eq]
  rfl

/-- The frame change of any two supplied charts is the ordinary Fréchet
derivative of their coordinate transition at the observation coordinate. -/
theorem maximalChartTransition_apply {e d : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {z : E} (hz : z ∈ d.target) (hc : d.symm z ∈ e.source) (v : E) :
    forwardChartFrame e (d.symm z) (backwardChartFrame d z v) =
      fderiv ℝ ((e : M → E) ∘ (d.symm : E → M)) z v := by
  have h := mfderiv_comp_apply z
    ((contMDiffAt_of_mem_maximalAtlas he hc).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas hd hz).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  rw [mfderiv_eq_fderiv] at h
  exact (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (d.symm z))) h).symm

/-- Original covariant components in the actual inverse chart frame. -/
def maximalTensorCoordinates (e : OpenPartialHomeomorph M E) (D : (x : M) → TangentForm E x)
    (z : E) : ChartForm E := by
  letI : IsNormableSpace ℝ (TangentSpace 𝓘(ℝ,E) (e.symm z)) :=
    (tangentSpaceCastModel 𝓘(ℝ,E) (e.symm z)).isNormableSpace
  exact (D (e.symm z)).bilinearComp (backwardChartFrame e z) (backwardChartFrame e z)

/-- Restore the model coefficients to the actual tangent fiber in both slots. -/
def maximalTensorReconstruct (e : OpenPartialHomeomorph M E) (B : E → ChartForm E) (x : M) :
    TangentForm E x := by
  letI : IsNormableSpace ℝ (TangentSpace 𝓘(ℝ,E) x) := (tangentSpaceCastModel 𝓘(ℝ,E) x).isNormableSpace
  exact (B (e x)).bilinearComp (forwardChartFrame e x) (forwardChartFrame e x)

/-- The observed tensor uses two copies of the actual derivative of the
supplied transition. Neither chart has to be a distinguished chartAt. -/
theorem maximalTensorCoordinates_reconstruct {e d : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {z : E} (hz : z ∈ d.target) (hc : d.symm z ∈ e.source) (B : E → ChartForm E) :
    maximalTensorCoordinates d (maximalTensorReconstruct e B) z =
      (B (e (d.symm z))).bilinearComp (fderiv ℝ ((e : M → E) ∘ (d.symm : E → M)) z)
        (fderiv ℝ ((e : M → E) ∘ (d.symm : E → M)) z) := by
  ext v w
  exact congrArg₂ (fun u t => B (e (d.symm z)) u t)
    (maximalChartTransition_apply he hd hz hc v) (maximalChartTransition_apply he hd hz hc w)

theorem maximalTensorCoordinates_reconstruct_self {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {z : E} (hz : z ∈ e.target) (B : E → ChartForm E) :
    maximalTensorCoordinates e (maximalTensorReconstruct e B) z = B z := by
  have hgerm : (e : M → E) ∘ (e.symm : E → M) =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) (fun _ hw => e.right_inv hw)
  rw [maximalTensorCoordinates_reconstruct he he hz (e.map_target hz), hgerm.fderiv_eq, fderiv_id,
    e.right_inv hz]
  ext v w
  rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- In a distinguished chart, the native forward differential is precisely
the forward map of the actual tangent-bundle trivialization. -/
theorem forwardChartFrame_chartAt (c : M) {x : M} (hx : x ∈ (chartAt E c).source) :
    forwardChartFrame (chartAt E c) x =
      (trivializationAt E (TangentSpace 𝓘(ℝ,E)) c).continuousLinearMapAt ℝ x := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ,E)) hx]
  ext v
  rfl

/-- The two slot inputs in an arbitrary chart can be computed from the
actual section components in any overlapping distinguished chart. -/
theorem maximalTensorCoordinates_via_chartAt {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (c : M) {z : E}
    (hz : z ∈ e.target) (hc : e.symm z ∈ (chartAt E c).source) (D : (x : M) → TangentForm E x) :
    maximalTensorCoordinates e D z =
      (formToChart E c (e.symm z) (D (e.symm z))).bilinearComp
        (fderiv ℝ ((chartAt E c) ∘ (e.symm : E → M)) z)
        (fderiv ℝ ((chartAt E c) ∘ (e.symm : E → M)) z) := by
  let t := trivializationAt E (TangentSpace 𝓘(ℝ,E)) c
  have hm : e.symm z ∈ t.baseSet := hc
  have hvec (v : E) : t.symm (e.symm z) (fderiv ℝ ((chartAt E c) ∘ (e.symm : E → M)) z v) =
      backwardChartFrame e z v := by
    rw [← maximalChartTransition_apply (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) c) he hz hc,
      forwardChartFrame_chartAt c hc, ← t.symmL_apply (R := ℝ) hm]
    exact t.symmL_continuousLinearMapAt (R := ℝ) hm _
  ext v w
  simp only [maximalTensorCoordinates, ContinuousLinearMap.bilinearComp_apply, formToChart_apply E hc]
  rw [hvec, hvec]

theorem maximalTensorCoordinates_chartAt (c : M) {z : E} (hz : z ∈ (chartAt E c).target)
    (D : (x : M) → TangentForm E x) :
    maximalTensorCoordinates (chartAt E c) D z =
      formToChart E c ((chartAt E c).symm z) (D ((chartAt E c).symm z)) := by
  let e := chartAt E c
  have hsame : (e : M → E) ∘ (e.symm : E → M) =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) (fun _ hw => e.right_inv hw)
  rw [maximalTensorCoordinates_via_chartAt (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) c) c hz
    (e.map_target hz), hsame.fderiv_eq, fderiv_id]
  ext v w
  rfl

private theorem linearIsometry_comp_contDiffOn {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F ≃ₗᵢ[ℝ] G) {f : E → F} {U : Set E} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (L ∘ f) U := L.contDiff.comp_contDiffOn hf

private theorem modelPullback_contDiffOn {U : Set E} {A : E → ChartForm E} {J : E → E →L[ℝ] E}
    (hA : ContDiffOn ℝ ∞ A U) (hJ : ContDiffOn ℝ ∞ J U) :
    ContDiffOn ℝ ∞ (fun z => (A z).bilinearComp (J z) (J z)) U := by
  let flip : ChartForm E ≃ₗᵢ[ℝ] ChartForm E := ContinuousLinearMap.flipₗᵢ ℝ E E ℝ
  let p : E → ChartForm E := fun z => (A z).comp (J z)
  have hp : ContDiffOn ℝ ∞ p U := hA.clm_comp hJ
  have hflip := linearIsometry_comp_contDiffOn (F := ChartForm E) (G := ChartForm E) flip hp
  exact linearIsometry_comp_contDiffOn (F := ChartForm E) (G := ChartForm E) flip (hflip.clm_comp hJ)

/-- A smooth section of the genuine Hom bundle has smooth bilinear
coefficients in every supplied maximal-atlas chart. -/
theorem maximalTensorCoordinates_contDiffOn {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {D : (x : M) → TangentForm E x}
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (D x))) :
    ContDiffOn ℝ ∞ (maximalTensorCoordinates e D) e.target := by
  intro z hz
  let c := e.symm z
  let U := e.target ∩ e.symm ⁻¹' (chartAt E c).source
  have hU : IsOpen U := e.isOpen_inter_preimage_symm (chartAt E c).open_source
  have hzU : z ∈ U := ⟨hz, mem_chart_source E c⟩
  let A (w : E) := formToChart E c (e.symm w) (D (e.symm w))
  let T := (chartAt E c) ∘ (e.symm : E → M)
  have hA : ContDiffOn ℝ ∞ A U := by
    intro w hw
    have hm : e.symm w ∈ (formTriv E c).baseSet := ⟨hw.2, hw.2, mem_univ _⟩
    have hs := ((formTriv E c).contMDiffAt_section_iff (IB := 𝓘(ℝ,E)) (s := D) hm).mp
      (hD.contMDiffAt (x := e.symm w))
    exact ((hs.comp w (contMDiffAt_symm_of_mem_maximalAtlas he hw.1)).contDiffAt).contDiffWithinAt
  have hT : ContDiffOn ℝ ∞ T U := by
    intro w hw
    exact (((contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) c) hw.2).comp w
      (contMDiffAt_symm_of_mem_maximalAtlas he hw.1)).contDiffAt).contDiffWithinAt
  have hJ := (contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hT |>.2
  have hlocal : ContDiffOn ℝ ∞ (maximalTensorCoordinates e D) U :=
    (modelPullback_contDiffOn hA hJ).congr (fun w hw => maximalTensorCoordinates_via_chartAt he c hw.1 hw.2 D)
  exact (hlocal.contDiffAt (hU.mem_nhds hzU)).contDiffWithinAt

#print axioms maximalTensorCoordinates_chartAt
#print axioms forwardChartFrame_chartAt
#print axioms maximalTensorCoordinates_via_chartAt
#print axioms maximalTensorCoordinates_contDiffOn
#print axioms maximalChartFrame_apply
#print axioms maximalChartFrame_symm_apply
#print axioms maximalChartTransition_apply
#print axioms maximalTensorCoordinates_reconstruct
#print axioms maximalTensorCoordinates_reconstruct_self

end CriticalEmbedding.Convergence.Smoothing
end
