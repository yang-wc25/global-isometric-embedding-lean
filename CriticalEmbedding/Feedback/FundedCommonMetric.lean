import CriticalEmbedding.Feedback.FundedShapeCollapse
import CriticalEmbedding.Convergence.PhysicalNormalMeanSourcePrices

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedCommonMetric
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedCommonMetricFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedCommonMetricFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {idx Room M : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx] [Fintype Room]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M
local notation "V" => CriticalEmbedding.E q
local notation "Form" => ChartForm X
local notation "RoomTensor" => SymmetricTensorSection (I:=IM) (M:=M)

open GlobalEmbedding.Continuation
local notation "MetricG" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

private theorem fundedSquare_map_product (D : X →L[ℝ] X) (u v : X) :
    symmetricSquareLinearMap D.toLinearMap (symmetricSquareProduct X u v) =
      symmetricSquareProduct X (D u) (D v) := by
  unfold symmetricSquareLinearMap
  erw [symmetricBilinearDescend_product] <;> rfl

section Common
variable {F : M → Y} {e d : OpenPartialHomeomorph M X} {σ : ℝ}
  (C : NormalMeanChart S q F d σ) (N : NormalMeanChart S q F e σ)

def fundedStressPush (J : X →L[ℝ] X) : S →L[ℝ] S :=
  (C.stress.symm.toLinearMap.comp
    ((symmetricSquareLinearMap J.toLinearMap).comp N.stress.toLinearMap)).toContinuousLinearMap

theorem fundedStressPush_product (J : X →L[ℝ] X) (u v : X) :
    fundedStressPush C N J (N.stress.symm (symmetricSquareProduct X u v)) =
      C.stress.symm (symmetricSquareProduct X (J u) (J v)) := by
  change C.stress.symm (symmetricSquareLinearMap J.toLinearMap
    (N.stress (N.stress.symm _))) = _
  rw [N.stress.apply_symm_apply,fundedSquare_map_product]

/-- A transported common metric gives commuting kernel projections. The
row intertwining needed for this follows from shape and full range. -/
theorem funded_common_metric_projector
    (hd : d ∈ maximalAtlas IM ∞ M) (he : e ∈ maximalAtlas IM ∞ M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) 2 F)
    (dim : q+n = criticalDim n) {p : X} (hp : p ∈ N.domain)
    (imm : Injective (fderiv ℝ (F ∘ (e.symm : X → M)) p))
    (src : e.symm p ∈ d.source) (hc : d (e.symm p) ∈ C.domain) :
    let z := d (e.symm p)
    let J := fderiv ℝ ((d : M → X) ∘ (e.symm : X → M)) p
    let U := fundedStressPush C N J
    (∀ v w, C.metric z (U v) (U w) = N.metric p v w) →
      ∀ v, U (N.kernelPart p v) = C.kernelPart z (U v) := by
  intro z J U isometry
  let B := N.row p
  let D := C.row z
  let R := metricRowRightInverse (N.metric p) B
  have inj : Injective U := by
    apply (injective_iff_map_eq_zero U).mpr
    intro v hv
    by_contra ne
    have pos := N.positive p hp v ne
    rw [← isometry,hv,map_zero,ContinuousLinearMap.zero_apply] at pos
    exact lt_irrefl _ pos
  have onto : Surjective U := (LinearMap.injective_iff_surjective (f:=U.toLinearMap)).mp inj
  have forward (w : S) (hw : w ∈ B.ker) : D (U w) = 0 := by
    let t := D (U w)
    let φ := ((-2:ℝ) • (InnerProductSpace.toDual ℝ V t).comp D).comp U
    have kill := (funded_owner_shape_response C N hd he smooth dim hp imm src hc t φ
      (fun u v ↦ by
        change -2 * inner ℝ t (D (fundedStressPush C N J
          (N.stress.symm (symmetricSquareProduct X u v)))) =
          -2 * inner ℝ t (D (C.stress.symm (symmetricSquareProduct X (J u) (J v))))
        rw [fundedStressPush_product])).1 w hw
    change -2 * inner ℝ t t = 0 at kill
    exact (inner_self_eq_zero (𝕜:=ℝ)).mp ((mul_eq_zero.mp kill).resolve_left (by norm_num))
  let A := D.comp (U.comp R)
  have fact (w : S) : D (U w) = A (B w) := by
    have zero := forward (N.kernelPart p w) (N.kernelPart_mem hp w)
    change D (U (w - R (B w))) = 0 at zero
    rw [map_sub,map_sub,sub_eq_zero] at zero
    exact zero
  have full : Surjective A := by
    intro b
    obtain ⟨w,rfl⟩ := C.onto z hc b
    obtain ⟨v,rfl⟩ := onto w
    exact ⟨B v,(fact v).symm⟩
  have unique : Injective A :=
    (LinearMap.injective_iff_surjective (f:=A.toLinearMap)).mpr full
  intro v
  change U (N.kernelPart p v) = metricKernelProjection (C.metric z) D (U v)
  apply metricKernelProjection_unique (C.metric z) (C.positive z hc) D (C.onto z hc)
    (U v) (U (N.kernelPart p v))
  · exact forward _ (N.kernelPart_mem hp v)
  · intro r hr
    obtain ⟨w,rfl⟩ := onto r
    have inKer : w ∈ B.ker := by
      change B w = 0
      apply unique
      rw [← fact,map_zero]
      exact hr
    rw [← map_sub,isometry]
    exact metricKernelProjection_orthogonal (N.metric p) B v w inKer

theorem funded_common_metric_covector
    (hd : d ∈ maximalAtlas IM ∞ M) (he : e ∈ maximalAtlas IM ∞ M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) 2 F)
    (dim : q+n = criticalDim n) {p : X} (hp : p ∈ N.domain)
    (imm : Injective (fderiv ℝ (F ∘ (e.symm : X → M)) p))
    (src : e.symm p ∈ d.source) (hc : d (e.symm p) ∈ C.domain) :
    let z := d (e.symm p)
    let J := fderiv ℝ ((d : M → X) ∘ (e.symm : X → M)) p
    let U := fundedStressPush C N J
    (∀ v w, C.metric z (U v) (U w) = N.metric p v w) →
      ∀ ξ ψ : StrongDual ℝ S, ξ.comp U = ψ →
      N.frame p (fundedSolveCoordinates N p ψ) = C.frame z (fundedSolveCoordinates C z ξ) := by
  intro z J U isometry ξ ψ moved
  let b := fundedSolveCoordinates C z ξ
  let φ := ψ - fundedShapeDefect N p ψ
  have moved' (v : S) : ξ (U v) = ψ v := DFunLike.congr_fun moved v
  have commutes (v : S) : U (N.kernelPart p v) = C.kernelPart z (U v) :=
    funded_common_metric_projector C N hd he smooth dim hp imm src hc isometry v
  have fit : φ = (ξ - fundedShapeDefect C z ξ).comp U := by
    apply ContinuousLinearMap.ext
    intro v
    change ψ v - fundedShapeDefect N p ψ v = ξ (U v) - fundedShapeDefect C z ξ (U v)
    rw [fundedShapeDefect_apply,fundedShapeDefect_apply,moved',← commutes,moved']
  have image : fundedShapeImage C z b =
      normalMeanStressReader C.stress (ξ - fundedShapeDefect C z ξ) := by
    rw [map_sub,fundedShapeImage_split C z ξ,add_sub_cancel_right]
  have original : fundedSolveCoordinates N p φ = fundedSolveCoordinates N p ψ := by
    have same : metricRowCoefficient (N.metric p) (N.row p) φ =
        metricRowCoefficient (N.metric p) (N.row p) ψ := by
      let R := metricRowRightInverse (N.metric p) (N.row p)
      apply ContinuousLinearMap.ext
      intro v
      change ψ (R v) - (ψ (R v) - ψ (R (N.row p (R v)))) = ψ (R v)
      have right : N.row p (R v) = v :=
        metricRowRightInverse_rightInverse (N.metric p) (N.positive p hp) (N.row p) (N.onto p hp) v
      rw [right,sub_self,sub_zero]
    unfold fundedSolveCoordinates
    rw [same]
  have result := (funded_owner_shape_response C N hd he smooth dim hp imm src hc b φ
    (fun u v ↦ by
      change φ (N.stress.symm (symmetricSquareProduct X u v)) =
        fundedShapeImage C z b (J u) (J v)
      rw [fit,image,ContinuousLinearMap.comp_apply]
      exact congrArg (ξ - fundedShapeDefect C z ξ) (fundedStressPush_product C N J u v))).2
  rw [original] at result
  exact result

/-- With a common transported metric all unmasked responses coincide
even for a tensor which does not annihilate the shape kernel. -/
theorem funded_common_metric_response
    (hd : d ∈ maximalAtlas IM ∞ M) (he : e ∈ maximalAtlas IM ∞ M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) 2 F)
    (dim : q+n = criticalDim n) {p : X} (hp : p ∈ N.domain)
    (imm : Injective (fderiv ℝ (F ∘ (e.symm : X → M)) p))
    (src : e.symm p ∈ d.source) (hc : d (e.symm p) ∈ C.domain) :
    let z := d (e.symm p)
    let J := fderiv ℝ ((d : M → X) ∘ (e.symm : X → M)) p
    let U := fundedStressPush C N J
    (∀ v w, C.metric z (U v) (U w) = N.metric p v w) →
      ∀ T : RoomTensor,
      N.frame p (fundedSolveCoordinates N p (N.readGlobalMeanTensor T p)) =
        C.frame z (fundedSolveCoordinates C z (C.readGlobalMeanTensor T z)) := by
  intro z J U isometry T
  let ψ := N.readGlobalMeanTensor T p
  let ξ := C.readGlobalMeanTensor T z
  have moved : ξ.comp U = ψ := by
    apply N.nativeSlotMap_injective
    funext i
    let u := nativeSlotBasis n i.1
    let v := nativeSlotBasis n i.2
    change C.readGlobalMeanTensor T z (fundedStressPush C N J
      (N.stress.symm (symmetricSquareProduct X u v))) =
      N.readGlobalMeanTensor T p (N.stress.symm (symmetricSquareProduct X u v))
    rw [fundedStressPush_product,C.readGlobalMeanTensor_slot,N.readGlobalMeanTensor_slot]
    exact (quarticPacketComponent_chart_transition d e hd he T.val p u v (N.inside hp) src).symm
  exact funded_common_metric_covector C N hd he smooth dim hp imm src hc isometry ξ ψ moved

end Common

section ActualMetric
variable (site : Site) (g : MetricG)

/-- The same physical metric at one unscaled atlas point. All other
data of a selected chart, in particular its row and support, are retained. -/
def fundedMetricChart (a : idx)
    (C : NormalMeanChart S q site.reference (site.chart a) site.σ) :
    NormalMeanChart S q site.reference (site.chart a) site.σ :=
  let menu := BufferedScalarAtlas.actualChartStressMetricMenu site.atlas g (fun _ ↦ C.stress)
  let φ := fun y : X ↦ site.center a + (site.scale:ℝ) • y
  have valid : MapsTo φ C.domain (menu.1.domain a) := by
    rw [menu.2.1]
    exact fun _ hy ↦ C.inside hy
  have smooth : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_id.const_smul (site.scale:ℝ))
  { C with
    metric := fun y ↦ menu.1.metric a (φ y)
    metricSmooth := (menu.1.smooth a).comp smooth.contDiffOn valid
    positive := fun y hy ↦ menu.1.positive a (φ y) (valid hy) }

private theorem fundedSquare_product {U W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] (D : U →ₗ[ℝ] W) (u v : U) :
    symmetricSquareLinearMap D (symmetricSquareProduct U u v) =
      symmetricSquareProduct W (D u) (D v) := by
  unfold symmetricSquareLinearMap
  erw [symmetricBilinearDescend_product] <;> rfl

/-- Pure stresses read the same prescribed metric before the common
native rescaling. -/
theorem fundedMetricChart_pure (a : idx)
    (C : NormalMeanChart S q site.reference (site.chart a) site.σ)
    (z : X) (hz : z ∈ (site.chart a).target) (u v s t : X) :
    let H : TensorSection (I:=IM) (M:=M) := fun x ↦ (g.inner x).toLinearMap₁₂
    let y := site.center a + (site.scale:ℝ) • z
    let h := fun r w ↦ quarticPacketComponent (site.atlas.chart a) r w H y
    (fundedMetricChart site g a C).metric z
        (C.stress.symm (symmetricSquareProduct X u v))
        (C.stress.symm (symmetricSquareProduct X s t)) =
      (1/2:ℝ) * (h u s * h v t + h u t * h v s) := by
  intro H y h
  let menu := BufferedScalarAtlas.actualChartStressMetricMenu site.atlas g (fun _ ↦ C.stress)
  let e := site.atlas.chart a
  let x := e.symm y
  let L := (backwardChartFrame e y).toLinearMap
  have live : y ∈ e.target := hz
  change menu.1.metric a y _ _ = _
  rw [menu.2.2.2 a y live]
  change stressMetricForm g x ((stressFiberEquiv IM M x).symm
    (symmetricSquareLinearMap L (C.stress (C.stress.symm (symmetricSquareProduct X u v)))))
    ((stressFiberEquiv IM M x).symm
    (symmetricSquareLinearMap L (C.stress (C.stress.symm (symmetricSquareProduct X s t))))) = _
  rw [C.stress.apply_symm_apply,C.stress.apply_symm_apply,fundedSquare_product,
    fundedSquare_product,stressMetricForm_product] <;> rfl

/-- The common native width cancels in the first derivative of a
transition, with no relation between the two origins. -/
private theorem fundedMetricChart_jacobian (a i : idx) (p : X)
    (hp : p ∈ (site.chart i).target)
    (src : (site.chart i).symm p ∈ (site.chart a).source) :
    let d := site.atlas.chart a
    let e := site.atlas.chart i
    let x := site.center i + (site.scale:ℝ) • p
    let R := (d : M → X) ∘ (e.symm : X → M)
    let S₀ := (site.chart a : M → X) ∘ ((site.chart i).symm : X → M)
    fderiv ℝ S₀ p = fderiv ℝ R x ∧
      site.center a + (site.scale:ℝ) • S₀ p = R x := by
  intro d e x R S₀
  have hit : x ∈ e.target ∩ (e.symm : X → M) ⁻¹' d.source := ⟨hp,src⟩
  have diff : DifferentiableAt ℝ R x :=
    ((maximalTransition_contDiffOn (site.atlas.smoothChart a) (site.atlas.smoothChart i)).contDiffAt
      ((e.isOpen_inter_preimage_symm d.open_source).mem_nhds hit)).differentiableAt (by simp)
  let q₀ := (site.scale:ℝ)⁻¹ • (R (site.center i) - site.center a)
  have same : S₀ = fun y ↦ nativePosition R (site.center i) site.scale y + q₀ := by
    funext y
    change (site.scale:ℝ)⁻¹ • (R (site.center i + (site.scale:ℝ) • y) - site.center a) =
      (site.scale:ℝ)⁻¹ • (R (site.center i + (site.scale:ℝ) • y) - R (site.center i)) +
      (site.scale:ℝ)⁻¹ • (R (site.center i) - site.center a)
    rw [← smul_add,sub_add_sub_cancel]
  constructor
  · rw [same,fderiv_add_const]
    exact Installation.fderiv_nativePosition R (site.center i) site.scale p diff
  · change site.center a + (site.scale:ℝ) • ((site.scale:ℝ)⁻¹ • (R x - site.center a)) = _
    rw [smul_smul,mul_inv_cancel₀ site.scale.property.ne',one_smul,add_comm,sub_add_cancel]

theorem fundedMetricChart_isometry (a i : idx)
    (C : NormalMeanChart S q site.reference (site.chart a) site.σ)
    (N : NormalMeanChart S q site.reference (site.chart i) site.σ)
    (p : X) (hp : p ∈ (site.chart i).target)
    (src : (site.chart i).symm p ∈ (site.chart a).source) :
    let z := site.chart a ((site.chart i).symm p)
    let J := fderiv ℝ ((site.chart a : M → X) ∘ ((site.chart i).symm : X → M)) p
    let U := fundedStressPush C N J
    ∀ v w, (fundedMetricChart site g a C).metric z (U v) (U w) =
      (fundedMetricChart site g i N).metric p v w := by
  intro z J U
  let d := site.atlas.chart a
  let e := site.atlas.chart i
  let x := site.center i + (site.scale:ℝ) • p
  let y := site.center a + (site.scale:ℝ) • z
  let H : TensorSection (I:=IM) (M:=M) := fun w ↦ (g.inner w).toLinearMap₁₂
  let R := (d : M → X) ∘ (e.symm : X → M)
  have jac : J = fderiv ℝ R x := (fundedMetricChart_jacobian site a i p hp src).1
  have point : y = R x := (fundedMetricChart_jacobian site a i p hp src).2
  have tensor (u v : X) :
      quarticPacketComponent d (J u) (J v) H y = quarticPacketComponent e u v H x := by
    rw [jac,point]
    exact (quarticPacketComponent_chart_transition d e (site.atlas.smoothChart a)
      (site.atlas.smoothChart i) H x u v hp src).symm
  have hz : z ∈ (site.chart a).target := (site.chart a).map_source src
  let A := (fundedMetricChart site g a C).metric z
  let B := (fundedMetricChart site g i N).metric p
  let slot := fun u v : X ↦ N.stress.symm (symmetricSquareProduct X u v)
  have first (u v : X) : (A (U (slot u v))).comp U = B (slot u v) := by
    apply N.nativeSlotMap_injective
    funext k
    let s := nativeSlotBasis n k.1
    let t := nativeSlotBasis n k.2
    change (fundedMetricChart site g a C).metric z
      (fundedStressPush C N J (N.stress.symm (symmetricSquareProduct X u v)))
      (fundedStressPush C N J (N.stress.symm (symmetricSquareProduct X s t))) =
        (fundedMetricChart site g i N).metric p
          (N.stress.symm (symmetricSquareProduct X u v))
          (N.stress.symm (symmetricSquareProduct X s t))
    rw [fundedStressPush_product,fundedStressPush_product,
      fundedMetricChart_pure site g a C z hz,fundedMetricChart_pure site g i N p hp]
    change (1/2:ℝ) * (quarticPacketComponent d (J u) (J s) H y *
      quarticPacketComponent d (J v) (J t) H y + quarticPacketComponent d (J u) (J t) H y *
      quarticPacketComponent d (J v) (J s) H y) = _
    rw [tensor,tensor,tensor,tensor] <;> rfl
  intro v w
  have both : ((A.toContinuousLinearMap.flip (U w)).comp U) =
      B.toContinuousLinearMap.flip w := by
    apply N.nativeSlotMap_injective
    funext k
    exact DFunLike.congr_fun (first (nativeSlotBasis n k.1) (nativeSlotBasis n k.2)) w
  exact DFunLike.congr_fun both v

/-- With the actual chart menu there is no compatibility restriction
on the input tensor. This is an alternate metric on the very same rows. -/
theorem fundedMetricChart_response (a i : idx)
    (C : NormalMeanChart S q site.reference (site.chart a) site.σ)
    (N : NormalMeanChart S q site.reference (site.chart i) site.σ)
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    {p : X} (hp : p ∈ N.domain)
    (src : (site.chart i).symm p ∈ (site.chart a).source)
    (hc : site.chart a ((site.chart i).symm p) ∈ C.domain) (T : RoomTensor) :
    let z := site.chart a ((site.chart i).symm p)
    let C' := fundedMetricChart site g a C
    let N' := fundedMetricChart site g i N
    N.frame p (fundedSolveCoordinates N' p (N.readGlobalMeanTensor T p)) =
      C.frame z (fundedSolveCoordinates C' z (C.readGlobalMeanTensor T z)) := by
  intro z C' N'
  have maximal (j : idx) : site.chart j ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart j) (site.center j) site.scale
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  exact funded_common_metric_response (NormalMeanChart.fundedDivided site a C')
    (NormalMeanChart.fundedDivided site i N') (maximal a) (maximal i)
    (smooth.of_le (by simp)) dim hp (funded_divided_chart_injective site imm i p (N.inside hp))
    src hc (fundedMetricChart_isometry site g a i C N p (N.inside hp) src) T

end ActualMetric

/-- A positive stress form with lower constant c and upper constant M
changes the price of any right inverse by at most M/c. -/
theorem fundedMetric_inverse_le (A : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ v : S, v ≠ 0 → 0 < A v v)
    {c M₀ : ℝ} (hc : 0 < c) (lower : ∀ v : S, c * ‖v‖^2 ≤ A v v)
    (upper : ‖A.toContinuousLinearMap‖ ≤ M₀)
    (B : S →L[ℝ] V) (R : V →L[ℝ] S) (right : RightInverse R B) :
    ‖metricRowRightInverse A B‖ ≤ M₀/c * ‖R‖ := by
  have hm := (norm_nonneg _).trans upper
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let t := metricRowRightInverse A B v
  by_cases zero : ‖t‖ = 0
  · change ‖t‖ ≤ _
    rw [zero]
    positivity
  have ht : 0 < ‖t‖ := lt_of_le_of_ne' (norm_nonneg _) zero
  have killed : t - R v ∈ B.ker := by
    change B (t - R v) = 0
    rw [map_sub,right v,show B t = v from
      metricRowRightInverse_rightInverse A positive B right.surjective v,sub_self]
  have eq : A t t = A t (R v) := by
    have orth := metricKernelProjection_orthogonal A B (R v) (t - R v) killed
    change A (R v - (R v - metricRowRightInverse A B (B (R v)))) (t - R v) = 0 at orth
    rw [sub_sub_cancel,right v,map_sub,sub_eq_zero] at orth
    exact orth
  have bound : c * ‖t‖^2 ≤ M₀ * ‖t‖ * (‖R‖ * ‖v‖) := calc
    _ ≤ A t t := lower t
    _ = A t (R v) := eq
    _ ≤ ‖A t (R v)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖A.toContinuousLinearMap‖ * ‖t‖ * ‖R v‖ := A.toContinuousLinearMap.le_opNorm₂ t (R v)
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right upper ht.le) (R.le_opNorm v)
      (norm_nonneg _) (by positivity)
  change ‖t‖ ≤ _
  apply le_of_mul_le_mul_left _ (mul_pos hc ht)
  calc
    c * ‖t‖ * ‖t‖ = c * ‖t‖^2 := by ring
    _ ≤ _ := bound
    _ = c * ‖t‖ * (M₀/c * ‖R‖ * ‖v‖) := by field_simp <;> ring

/-- The multiplier is fixed by the original atlas, g and j. It is
independent of centers, width, order, masks and the number of rooms. -/
theorem fundedMetricChart_inverse_price (ag : BufferedScalarAtlas idx n M)
    (g : MetricG) (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (site : Site), site.atlas = ag →
      ∀ (a : idx) (C : NormalMeanChart S q site.reference (site.chart a) site.σ),
      C.stress = j → ∀ p ∈ C.domain, p ∈ site.obs a →
      ‖metricRowRightInverse ((fundedMetricChart site g a C).metric p) (C.row p)‖ ≤
        K * ‖metricRowRightInverse (C.metric p) (C.row p)‖ := by
  let menu := BufferedScalarAtlas.actualChartStressMetricMenu ag g (fun _ ↦ j)
  have per (i : idx) : ∃ k : ℝ, 0 ≤ k ∧ ∀ y ∈ menu.1.samples i,
      ∀ B : S →L[ℝ] V, ∀ R : V →L[ℝ] S, RightInverse R B →
        ‖metricRowRightInverse (menu.1.metric i y) B‖ ≤ k * ‖R‖ := by
    have cont := (menu.1.smooth i).continuousOn.mono (menu.1.inside i)
    have pos := fun y (hy : y ∈ menu.1.samples i) ↦ menu.1.positive i y (menu.1.inside i hy)
    obtain ⟨c,hc,low⟩ := SignedPencils.P03.exists_pos_coercivity_of_metric_on_compact
      (menu.1.compact i) (menu.1.metric i) cont pos
    obtain ⟨u,up⟩ := (menu.1.compact i).exists_bound_of_continuousOn cont
    refine ⟨max u 0/c,div_nonneg (le_max_right _ _) hc.le,?_⟩
    intro y hy B R inverse
    exact fundedMetric_inverse_le (menu.1.metric i y) (pos y hy) hc (low y hy)
      ((up y hy).trans (le_max_left _ _)) B R inverse
  choose k nn price using per
  refine ⟨∑ i, k i,Finset.sum_nonneg (fun i _ ↦ nn i),?_⟩
  intro site same a C stress p hp obs
  let y := site.center a + (site.scale:ℝ) • p
  have sample : y ∈ menu.1.samples a := by
    rw [menu.2.2.1]
    change y ∈ tsupport (ag.cutoff a)
    rw [← same]
    change p ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff a) (site.center a) site.scale) at obs
    rw [nativeOuterCutoff_tsupport] at obs
    exact obs
  have met : (fundedMetricChart site g a C).metric p = menu.1.metric a y := by
    change (BufferedScalarAtlas.actualChartStressMetricMenu site.atlas g
      (fun _ ↦ C.stress)).1.metric a y = _
    rw [stress,same] <;> rfl
  rw [met]
  exact (price a y sample (C.row p) (metricRowRightInverse (C.metric p) (C.row p))
    (metricRowRightInverse_rightInverse (C.metric p) (C.positive p hp) (C.row p) (C.onto p hp))).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f:=k) (fun i _ ↦ nn i)
        (Finset.mem_univ a)) (norm_nonneg _))

/-- The quoted price at masked points gives a price on a full open
domain. Shrinking does not alter any of the functions or supports of
the original chart. The unit slack handles a zero original price. -/
theorem fundedMetricChart_domain_price (ag : BufferedScalarAtlas idx n M)
    (g : MetricG) (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (site : Site), site.atlas = ag →
      ∀ (a : idx) (C : NormalMeanChart S q site.reference (site.chart a) site.σ),
      C.stress = j → C.support ⊆ site.obs a →
      ∀ B : ℝ, (∀ y ∈ C.domain, ‖metricRowRightInverse (C.metric y) (C.row y)‖ ≤ B) →
      ∃ D : NormalMeanChart S q site.reference (site.chart a) site.σ,
        D.domain ⊆ C.domain ∧ D.support = C.support ∧ D.stress = C.stress ∧
        D.row = C.row ∧ D.frame = C.frame ∧ D.metric = C.metric ∧ D.forcing = C.forcing ∧
        ∀ y ∈ D.domain,
          ‖metricRowRightInverse ((fundedMetricChart site g a D).metric y) (D.row y)‖ ≤ K * B + 1 := by
  obtain ⟨K,nn,price⟩ := fundedMetricChart_inverse_price (q:=q) ag g j
  refine ⟨K,nn,?_⟩
  intro site same a C stress covered B cap
  let L := fundedMetricChart site g a C
  let R := fun y ↦ metricRowRightInverse (L.metric y) (L.row y)
  have smooth : ContDiffOn ℝ ∞ R L.domain :=
    (contMDiffOn_metricRowRightInverse L.metric L.row L.metricSmooth.contMDiffOn
      L.rowSmooth.contMDiffOn L.positive L.onto).contDiffOn
  let U := C.domain ∩ (fun y ↦ ‖R y‖) ⁻¹' Iio (K*B+1)
  have inside : U ⊆ C.domain := inter_subset_left
  have opened : IsOpen U :=
    smooth.continuousOn.norm.isOpen_inter_preimage L.openDomain isOpen_Iio
  have buffer : C.support ⊆ U := by
    intro y hy
    have hit := C.buffered hy
    have bound : ‖R y‖ ≤ K*B := (price site same a C stress y hit (covered hy)).trans
      (mul_le_mul_of_nonneg_left (cap y hit) nn)
    exact ⟨hit,lt_of_le_of_lt bound (lt_add_one _)⟩
  let D : NormalMeanChart S q site.reference (site.chart a) site.σ := {
    domain := U, openDomain := opened, inside := inside.trans C.inside
    support := C.support, compact := C.compact, buffered := buffer
    stress := C.stress, metric := C.metric, row := C.row, frame := C.frame, forcing := C.forcing
    metricSmooth := C.metricSmooth.mono inside, rowSmooth := C.rowSmooth.mono inside
    frameSmooth := C.frameSmooth.mono inside, forcingSmooth := C.forcingSmooth.mono inside
    positive := fun y hy ↦ C.positive y (inside hy)
    onto := fun y hy ↦ C.onto y (inside hy)
    vanishes := fun y hy ↦ C.vanishes y (inside hy)
    normal := fun y hy ↦ C.normal y (inside hy)
    shape := fun y hy ↦ C.shape y (inside hy) }
  refine ⟨D,inside,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro y hy
  exact (show ‖R y‖ < K*B+1 from hy.2).le

variable (site : Site) (g : MetricG) (chart : Room → idx)
  (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
local notation "owner" => (fun l ↦ site.chart (chart l))
local notation "paid" => (fun l ↦ fundedMetricChart site g (chart l) (N l))

/-- All derivatives of the resulting sum on this overlap are the
derivatives of one unmasked chart answer. There is no kernel test on T. -/
theorem fundedMetricChart_jets
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (C : NormalMeanChart S q site.reference (site.chart a) site.σ)
    {z : X} (hz : z ∈ C.domain) {T : RoomTensor} {fields : Room → QuarticMeanField n M}
    (formula : FundedOwnerFormula site part owner paid T fields)
    (k : ℕ) :
    iteratedFDeriv ℝ k ((finiteNormalMean Finset.univ fields).field ∘
      ((site.chart a).symm : X → M)) z =
      iteratedFDeriv ℝ k (fun y ↦ C.frame y
        (fundedSolveCoordinates (fundedMetricChart site g a C) y (C.readGlobalMeanTensor T y))) z := by
  let d := site.chart a
  let W := fun y ↦ C.frame y
    (fundedSolveCoordinates (fundedMetricChart site g a C) y (C.readGlobalMeanTensor T y))
  have same : (finiteNormalMean Finset.univ fields).field ∘ (d.symm : X → M) =ᶠ[𝓝 z] W := by
    filter_upwards [C.openDomain.mem_nhds hz] with y hy
    let x := d.symm y
    have one : ∑ l, part l x = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using part.sum_eq_one (Set.mem_univ x)
    have total : ∑ l, part l x • W y = W y := by rw [← Finset.sum_smul,one,one_smul]
    change (∑ l, (fields l).field) x = W y
    rw [Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl ?_) total
    intro l _
    rw [show (fields l).field x = fundedOwnerField site part owner paid T l d y from
      congrFun (formula.field_eq src mapped l d) y]
    let e := owner l
    let p := e x
    let φ := (N l).readGlobalMeanTensor T p
    let R := metricRowRightInverse ((paid l).metric p) ((N l).row p)
    let J := (InnerProductSpace.toDual ℝ V).symm
    change (N l).frame p (J ((-1/2:ℝ) • (part l x • φ).comp R)) = part l x • W y
    have mask : (part l x • φ).comp R = part l x • φ.comp R := rfl
    rw [mask,smul_comm (-1/2:ℝ) (part l x),map_smul,map_smul]
    by_cases off : part l x = 0
    · rw [off,zero_smul,zero_smul]
    apply congrArg (fun w : Y ↦ part l x • w)
    have live : x ∈ tsupport (part l) := subset_tsupport _ off
    have hp : p ∈ (N l).domain := (N l).buffered (by
      rw [mapped l]
      exact ⟨x,live,rfl⟩)
    have back : e.symm p = x := e.left_inv (src l live)
    have src' : e.symm p ∈ d.source := by rw [back]; exact d.map_target (C.inside hy)
    have atObs : d (e.symm p) = y := by rw [back]; exact d.right_inv (C.inside hy)
    have hc : d (e.symm p) ∈ C.domain := by rw [atObs]; exact hy
    have answer : (N l).frame p (fundedSolveCoordinates (paid l) p φ) = W (d (e.symm p)) :=
      fundedMetricChart_response site g a (chart l) C (N l) dim imm hp src' hc T
    rw [atObs] at answer
    exact answer
  exact (same.iteratedFDeriv ℝ k).eq_of_nhds

#print axioms funded_common_metric_projector
#print axioms funded_common_metric_response
#print axioms fundedMetricChart_isometry
#print axioms fundedMetricChart_response
#print axioms fundedMetricChart_inverse_price
#print axioms fundedMetricChart_domain_price
#print axioms fundedMetricChart_jets
end FundedCommonMetric
end CriticalEmbedding.Convergence
end
