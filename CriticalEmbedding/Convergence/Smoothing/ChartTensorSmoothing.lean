module

public import CriticalEmbedding.Convergence.Smoothing.ChartSmoothing
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Chart smoothing in the actual covariant two-tensor bundle

A tangent trivialization acts in both arguments through the inherited
iterated-Hom bundle. Coefficients are convolved only in the fixed model
space. Reconstruction and the partition sum take place in the fiber at
the observation point.
-/

@[expose] public section
open Function Set MeasureTheory Manifold IsManifold Filter Bundle
open scoped ContDiff Topology Convolution BigOperators

namespace CriticalEmbedding.Convergence.Smoothing
noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

abbrev ChartForm := E →L[ℝ] E →L[ℝ] ℝ

abbrev TangentForm (x : M) :=
  TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ

abbrev formTriv (c : M) := trivializationAt (ChartForm E) (TangentForm E : M → Type _) c

private theorem formTriv_mem_base {c x : M} (hx : x ∈ (chartAt E c).source) :
    x ∈ (formTriv E c).baseSet := by
  change x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).baseSet ∩
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).baseSet ∩ univ)
  exact ⟨hx, hx, mem_univ _⟩

/-- The canonical Hom coordinates of one covariant form on the actual tangent fiber. -/
def formToChart (c x : M) (B : TangentForm E x) : ChartForm E :=
  (formTriv E c ⟨x,B⟩).2

/-- The inverse coordinate map of the same iterated-Hom trivialization. -/
def formFromChart (c x : M) (B : ChartForm E) : TangentForm E x :=
  (formTriv E c).symm x B

theorem formToChart_apply {c x : M} (hx : x ∈ (chartAt E c).source)
    (B : TangentForm E x) (v w : E) :
    formToChart E c x B v w =
      B ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symm x v)
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symm x w) := by
  change ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ,E))
    (E →L[ℝ] ℝ) (fun z : M => TangentSpace 𝓘(ℝ,E) z →L[ℝ] ℝ) c x c x B v w = _
  rw [inCoordinates_apply_eq₂ (E₃ := fun _ : M => ℝ) (F₃ := ℝ)
    (show x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ,E)) c).baseSet from hx)
    (show x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ,E)) c).baseSet from hx) (mem_univ x)]
  simp

theorem formToChart_fromChart {c x : M} (hx : x ∈ (chartAt E c).source) (B : ChartForm E) :
    formToChart E c x (formFromChart E c x B) = B := by
  exact congrArg Prod.snd ((formTriv E c).apply_mk_symm (formTriv_mem_base E hx) B)

theorem formFromChart_apply {c x : M} (hx : x ∈ (chartAt E c).source)
    (B : ChartForm E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    formFromChart E c x B v w =
      B ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) c).continuousLinearMapAt ℝ x v)
        ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) c).continuousLinearMapAt ℝ x w) := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ,E)) c
  have h := formToChart_apply E hx (formFromChart E c x B)
    (e.continuousLinearMapAt ℝ x v) (e.continuousLinearMapAt ℝ x w)
  rw [formToChart_fromChart E hx] at h
  have he : x ∈ e.baseSet := hx
  have hinv (a : TangentSpace 𝓘(ℝ,E) x) : e.symm x (e.continuousLinearMapAt ℝ x a) = a := by
    rw [← e.symmL_apply (R := ℝ) he]
    exact e.symmL_continuousLinearMapAt (R := ℝ) he a
  change B (e.continuousLinearMapAt ℝ x v) (e.continuousLinearMapAt ℝ x w) =
    formFromChart E c x B (e.symm x (e.continuousLinearMapAt ℝ x v))
      (e.symm x (e.continuousLinearMapAt ℝ x w)) at h
  rw [hinv, hinv] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- Transport from the observation frame to the input frame is the actual
derivative of their coordinate change, with no orthogonality assumption. -/
theorem tangentChartChange_eq_fderiv {c d x : M}
    (hc : x ∈ (chartAt E c).source) (hd : x ∈ (chartAt E d).source) :
    ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) c).continuousLinearMapAt ℝ x).comp
      ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) d).symmL ℝ x) =
      fderiv ℝ ((chartAt E c) ∘ (chartAt E d).symm) (chartAt E d x) := by
  ext v
  rw [ContinuousLinearMap.comp_apply, TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hc,
    TangentBundle.symmL_trivializationAt_eq_core hd]
  apply ((tangentBundleCore 𝓘(ℝ,E) M).coordChange_comp
    (achart E d) (achart E x) (achart E c) x ⟨⟨hd, mem_chart_source E x⟩, hc⟩ v).trans
  change fderivWithin ℝ ((chartAt E c) ∘ (chartAt E d).symm) (range (id : E → E)) _ v = _
  rw [range_id, fderivWithin_univ]
  rfl


/-- The observed components of the reconstructed form include two copies
of the same chart Jacobian. Differentiating the observed components therefore
requires the atlas bounds for this derivative as well as for the base map. -/
theorem formToChart_fromOtherChart {c d x : M}
    (hc : x ∈ (chartAt E c).source) (hd : x ∈ (chartAt E d).source) (B : ChartForm E) :
    formToChart E d x (formFromChart E c x B) =
      B.bilinearComp (fderiv ℝ ((chartAt E c) ∘ (chartAt E d).symm) (chartAt E d x))
        (fderiv ℝ ((chartAt E c) ∘ (chartAt E d).symm) (chartAt E d x)) := by
  ext v w
  rw [formToChart_apply E hd, formFromChart_apply E hc, ContinuousLinearMap.bilinearComp_apply,
    ← tangentChartChange_eq_fderiv E hc hd]
  simp only [ContinuousLinearMap.comp_apply, (trivializationAt E (TangentSpace 𝓘(ℝ,E)) d).symmL_apply (R := ℝ)
    (show x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ,E)) d).baseSet from hd)]

variable [MeasurableSpace E] [BorelSpace E]

def tensorCoordinateInput (c : M) (θ : E → ℝ) (D : (x : M) → TangentForm E x) : E → ChartForm E :=
  cutoffCoordinateInput (chartAt E c) θ (fun x => formToChart E c x (D x))

omit [MeasurableSpace E] [BorelSpace E] in
theorem tensorCoordinateInput_contDiff (c : M) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hs : tsupport θ ⊆ (chartAt E c).target) {D : (x : M) → TangentForm E x}
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (D x))) :
    ContDiff ℝ ∞ (tensorCoordinateInput E c θ D) := by
  apply contMDiff_iff_contDiff.mp
  apply contMDiff_of_tsupport
  intro y hy
  have hy' := hs (cutoffCoordinateInput_tsupport_subset (chartAt E c) θ
    (fun x => formToChart E c x (D x)) hy)
  have hx := (chartAt E c).map_target hy'
  have hh := ((formTriv E c).contMDiffAt_section_iff (IB := 𝓘(ℝ,E))
    (formTriv_mem_base E hx)).mp (hD.contMDiffAt (x := (chartAt E c).symm y))
  exact hθ.contMDiff.contMDiffAt.smul
    (hh.comp y (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas c) hy'))

def chartTensorTerm (μ : Measure E) (K : E → ℝ) (c : M) (θ : E → ℝ)
    (D : (x : M) → TangentForm E x) (x : M) : TangentForm E x :=
  formFromChart E c x (chartConvolution μ K (chartAt E c) θ
    (fun y => formToChart E c y (D y)) x)

def chartTensorSmoothing [Fintype ι] (μ : Measure E) (K : E → ℝ)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (c : ι → M) (θ : ι → E → ℝ)
    (D : (x : M) → TangentForm E x) (x : M) : TangentForm E x :=
  ∑ i, part i x • chartTensorTerm E μ K (c i) (θ i) D x

omit [MeasurableSpace E] [BorelSpace E] in
/-- The same chart reconstructs a smooth fiber section from locally smooth model values. -/
theorem formFromChart_contMDiffOn (c : M) {g : M → ChartForm E}
    (hg : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ChartForm E) ∞ g (chartAt E c).source) :
    ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (formFromChart E c x (g x))) (chartAt E c).source := by
  apply ((formTriv E c).contMDiffOn_section_iff (IB := 𝓘(ℝ,E)) (n := ∞)
    (s := fun x => formFromChart E c x (g x)) (chartAt E c).open_source
    (fun _ hx => formTriv_mem_base E hx)).mpr
  exact hg.congr (fun x hx => formToChart_fromChart E hx (g x))

private def coordinateIntegral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) (K : E → ℝ) (f : E → G) : E → G :=
  K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f

private theorem tensorConvolution_contDiff (μ : Measure E) {K : E → ℝ} (hK : LocallyIntegrable K μ)
    (c : M) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ (chartAt E c).target) {D : (x : M) → TangentForm E x}
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (D x))) :
    ContDiff ℝ ∞ (coordinateIntegral E μ K (tensorCoordinateInput E c θ D)) := by
  exact modelConvolution_contDiff (F := ChartForm E) μ hK
    (cutoffCoordinateInput_hasCompactSupport (chartAt E c) hc (fun x => formToChart E c x (D x)))
    (tensorCoordinateInput_contDiff E c hθ hs hD)

set_option backward.isDefEq.respectTransparency false in
theorem chartTensorTerm_contMDiffOn (μ : Measure E) {K : E → ℝ} (hK : LocallyIntegrable K μ)
    (c : M) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ (chartAt E c).target) {D : (x : M) → TangentForm E x}
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (D x))) :
    ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (chartTensorTerm E μ K c θ D x))
      (chartAt E c).source := by
  apply formFromChart_contMDiffOn E c (g := chartConvolution μ K (chartAt E c) θ
    (fun x => formToChart E c x (D x)))
  have hconv := tensorConvolution_contDiff E μ hK c hθ hc hs hD
  intro x hx
  exact (hconv.comp_contMDiffAt (contMDiffAt_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) c) hx)).contMDiffWithinAt

theorem chartTensorSmoothing_contMDiff [Fintype ι] (μ : Measure E) {K : E → ℝ}
    (hK : LocallyIntegrable K μ) (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ)
    (c : ι → M) (hpart : part.IsSubordinate (fun i => (chartAt E (c i)).source))
    {θ : ι → E → ℝ} (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (chartAt E (c i)).target)
    {D : (x : M) → TangentForm E x}
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (D x))) :
    ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (chartTensorSmoothing E μ K part c θ D x)) := by
  apply ContMDiff.sum_section
  intro i _
  exact (part i).contMDiff.contMDiffOn.smul_section_of_tsupport
    (chartAt E (c i)).open_source (hpart i) (chartTensorTerm_contMDiffOn E μ hK
      (c i) (hθ i) (hc i) (hs i) hD)

#print axioms tangentChartChange_eq_fderiv
#print axioms formToChart_fromOtherChart
#print axioms formToChart_apply
#print axioms formFromChart_apply
#print axioms tensorCoordinateInput_contDiff
#print axioms chartTensorSmoothing_contMDiff

end
end CriticalEmbedding.Convergence.Smoothing
