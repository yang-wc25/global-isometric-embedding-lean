import CriticalEmbedding.Coefficients.NativeRadialFieldRoom
import CriticalEmbedding.Coefficients.NativePlacedSpatialTables
import CriticalEmbedding.Feedback.MeanStressExt
import CriticalEmbedding.Endpoint.MeanModeAssembly
import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import CriticalEmbedding.Convergence.PhysicalPacketTransitions
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Realized Row Part & Placed Normal Remainder

Extracted cleanly from `NativeMeasuredSmoothedShape.lean` (`section RealizedRowPart` plus
`nativeNormalMaterialPatch` / `native_normal_patch_open`), with zero dependence on
`NativePurchasedShapeHistory`, `NativeOriginalMaterialSpectralRoom`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle Manifold

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Convergence
  _root_.CriticalEmbedding.Convergence.Smoothing _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

/-- The physical material patch of a native coordinate ball. -/
def nativeNormalMaterialPatch (e : OpenPartialHomeomorph M Model) (z : Model) (d : ℝ) : Set M :=
  e.source ∩ e ⁻¹' Metric.ball z d

theorem native_normal_patch_open (e : OpenPartialHomeomorph M Model) (z : Model) (d : ℝ) :
    IsOpen (nativeNormalMaterialPatch e z d) :=
  e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball

section RealizedRowPart

variable {qFrame : ℕ}
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
variable {F : M → CriticalEmbedding.E (criticalDim n)} {eN : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σN : ℝ}
local notation "ObsOut" => CriticalEmbedding.E qFrame

/-- The compactly supported normal chart for the weighted row part of the
demand. Its frame, metric, shape and absolute scale are those of the
original chart. -/
def measuredRowPartChart (N : NormalMeanChart Fibre qFrame F eN σN)
    (weight : Model → ℝ) (smooth : ContDiffOn ℝ ∞ weight N.domain) : NormalMeanChart Fibre qFrame F eN σN :=
  { N with
    support := N.support ∩ tsupport weight
    compact := N.compact.inter_right (isClosed_tsupport weight)
    buffered := fun _ hz => N.buffered hz.1
    forcing := fun z => weight z • ((metricRowCoefficient (N.metric z) (N.row z) (N.forcing z)).comp (N.row z))
    forcingSmooth := by
      have inv : ContDiffOn ℝ ∞ (fun z => metricRowRightInverse (N.metric z) (N.row z)) N.domain :=
        (contMDiffOn_metricRowRightInverse N.metric N.row N.metricSmooth.contMDiffOn N.rowSmooth.contMDiffOn
          N.positive N.onto).contDiffOn
      exact smooth.smul ((N.forcingSmooth.clm_comp inv).clm_comp N.rowSmooth)
    vanishes := by
      intro z hz off
      by_cases inSupport : z ∈ N.support
      · have zero : weight z = 0 := by
          by_contra nz
          exact off ⟨inSupport, subset_tsupport weight nz⟩
        simp [zero]
      · simp [N.vanishes z hz inSupport, metricRowCoefficient] }

/-- The projected demand kills the whole true kernel. The ambient normal
position is exactly the original position times the same weight, and the
unrepresented part is the weighted demand on the metric kernel projection. -/
theorem measured_row_part_spec (N : NormalMeanChart Fibre qFrame F eN σN)
    (weight : Model → ℝ) (smooth : ContDiffOn ℝ ∞ weight N.domain) :
    let R := measuredRowPartChart N weight smooth
    let residual := fun z => weight z • (N.forcing z).comp (metricKernelProjection (N.metric z) (N.row z))
    ∀ z ∈ N.domain,
      (∀ Q ∈ (N.row z).ker, R.forcing z Q = 0) ∧
      R.coefficient z = weight z • N.coefficient z ∧ R.position z = weight z • N.position z ∧
      (∀ Q : Fibre, R.forcing z Q + residual z Q = weight z * (N.forcing z Q)) ∧
      (∀ Q ∈ (N.row z).ker, residual z Q = weight z * (N.forcing z Q)) := by
  intro R residual z hz
  obtain ⟨whole, ker, coef, _⟩ :=
    fullDemandParts_weighted (N.metric z) (N.positive z hz) (N.row z) (N.onto z hz)
      (N.forcing z) (weight z)
  have coefficients : R.coefficient z = weight z • N.coefficient z := by
    change (-1 / 2 : ℝ) • metricRowCoefficient (N.metric z) (N.row z)
      (weight z • fullRowDemand (N.metric z) (N.row z) (N.forcing z)) =
      weight z • ((-1 / 2 : ℝ) • metricRowCoefficient (N.metric z) (N.row z) (N.forcing z))
    rw [coef, smul_comm]
  have placed : R.position z = weight z • N.position z := by
    change N.frame z ((InnerProductSpace.toDual ℝ ObsOut).symm (R.coefficient z)) = _
    rw [coefficients, map_smul, map_smul]
    rfl
  exact ⟨fun Q h => (ker Q h).1, coefficients, placed,
    fun Q => congrArg (fun T : StrongDual ℝ Fibre => T Q) whole, fun Q h => (ker Q h).2⟩

/-- The unweighted chart has the same physical normal position on its
domain. The residual covector restricts to the original covector on the
entire shape kernel. -/
theorem measured_row_projection (N : NormalMeanChart Fibre qFrame F eN σN) :
    let R := measuredRowPartChart N (fun _ => (1 : ℝ)) contDiffOn_const
    (∀ z ∈ N.domain, ∀ Q ∈ (N.row z).ker, R.forcing z Q = 0) ∧ EqOn R.position N.position N.domain ∧
    ∀ z ∈ N.domain, let res := (N.forcing z).comp (metricKernelProjection (N.metric z) (N.row z))
      R.forcing z + res = N.forcing z ∧
        res.comp (N.row z).ker.subtypeL = (N.forcing z).comp (N.row z).ker.subtypeL := by
  intro R
  have read := measured_row_part_spec N (fun _ => (1 : ℝ)) contDiffOn_const
  refine ⟨fun z hz => (read z hz).1, fun z hz => ?_, ?_⟩
  · simpa only [one_smul] using (read z hz).2.2.1
  · intro z hz res
    constructor
    · ext Q
      simpa only [one_smul, one_mul, _root_.add_apply] using (read z hz).2.2.2.1 Q
    · ext Q
      change ((N.forcing z).comp (metricKernelProjection (N.metric z) (N.row z))) Q.val = N.forcing z Q.val
      simpa only [one_smul, one_mul] using (read z hz).2.2.2.2 Q.val Q.property

/-- The relative interiors of the selected material collars carry a
smooth partition on the original compact manifold, including its empty
case. All weights vanish off their own material charts. -/
theorem finite_normal_material_partition {ι₀ : Type*} [Fintype ι₀]
    (e : ι₀ → OpenPartialHomeomorph M Model) (center : ι₀ → Model) (width : ι₀ → ℝ)
    (cover : ∀ p : M, ∃ i, p ∈ nativeNormalMaterialPatch (e i) (center i) (width i / 2)) :
    ∃ part : SmoothPartitionOfUnity ι₀ IM M (univ : Set M),
      part.IsSubordinate (fun i => nativeNormalMaterialPatch (e i) (center i) (width i / 2)) ∧
      ∀ p : M, ∑ i, part i p = 1 := by
  let U := fun i => nativeNormalMaterialPatch (e i) (center i) (width i / 2)
  have union : (univ : Set M) ⊆ ⋃ i, U i := fun p _ => mem_iUnion.mpr (cover p)
  obtain ⟨part, inside⟩ := SmoothPartitionOfUnity.exists_isSubordinate IM isClosed_univ U
    (fun i => native_normal_patch_open _ _ _) union
  exact ⟨part, inside, fun p => by simpa only [finsum_eq_sum_of_fintype] using part.sum_eq_one (mem_univ p)⟩

theorem place_masked_normal_row (N : NormalMeanChart Fibre qFrame F eN σN)
    (maximal : eN ∈ IsManifold.maximalAtlas IM ∞ M)
    (mask : M → ℝ) (hmask : ContMDiff IM 𝓘(ℝ, ℝ) ∞ mask)
    (smoothF : ContMDiff IM 𝓘(ℝ, Target) ∞ F) (scale : σN ≠ 0) :
    let w := mask ∘ (eN.symm : Model → M)
    ∃ P : QuarticMeanField n M, tsupport P.field ⊆ tsupport mask ∧
      (∀ y ∈ N.domain, P.field ∘ (eN.symm : Model → M) =ᶠ[𝓝 y] fun z => w z • N.position z) ∧
      ∀ y ∈ N.domain, ∀ u v : Model,
        let Q := N.stress.symm (symmetricSquareProduct Model u v)
        quarticPacketComponent eN u v (linearStrain (I := IM) σN F P.field) y =
          w y * (fullRowDemand (N.metric y) (N.row y) (N.forcing y) Q) := by
  intro w
  have hw : ContDiffOn ℝ ∞ w N.domain :=
    (hmask.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas maximal)).contDiffOn.mono N.inside
  let R := measuredRowPartChart N w hw
  obtain ⟨P, supp, germ⟩ := R.exists_placed maximal
  refine ⟨P, supp.trans (native_weight_image_support N mask), ?_, ?_⟩
  · intro y hy
    refine (germ y hy).trans ?_
    filter_upwards [N.openDomain.mem_nhds hy] with z hz
    exact (measured_row_part_spec N w hw z hz).2.2.1
  · intro y hy u v Q
    have hs := R.strain maximal smoothF scale hy (germ y hy) u v
    have ann : R.forcing y (R.kernelPart y Q) = 0 :=
      (measured_row_part_spec N w hw y hy).1 (R.kernelPart y Q) (R.kernelPart_mem hy Q)
    have hs' : quarticPacketComponent eN u v (linearStrain (I := IM) σN F P.field) y =
        R.forcing y Q - R.forcing y (R.kernelPart y Q) := hs
    rw [ann, sub_zero] at hs'
    exact hs'

/-- Place all weighted row parts in the same finite physical cover. In
every observing chart the sum of the transported row demands and their
kernel complements equals the original full stress covector. Each placed
displacement realizes its own summand in that chart. -/
theorem finite_placed_mean_demand {ι₀ : Type*} [Fintype ι₀]
    (F : M → Target) (σ : ℝ) (smoothF : ContMDiff IM 𝓘(ℝ, Target) ∞ F) (scale : σ ≠ 0)
    (e : ι₀ → OpenPartialHomeomorph M Model) (maximal : ∀ i, e i ∈ IsManifold.maximalAtlas IM ∞ M)
    (N : (i : ι₀) → NormalMeanChart Fibre qFrame F (e i) σ)
    (T : TensorSection (I := IM) (M := M)) (center : ι₀ → Model) (width : ι₀ → ℝ)
    (cover : ∀ p : M, ∃ i, p ∈ nativeNormalMaterialPatch (e i) (center i) (width i / 2))
    (inside : ∀ i, Metric.ball (center i) (width i / 2) ⊆ (N i).domain)
    (forcing : ∀ i, EqOn (N i).forcing
      ((integerFeedbackStressRead (N i).stress) ∘ chartTensorField (e i) T) (Metric.ball (center i) (width i / 2))) :
    ∃ part : SmoothPartitionOfUnity ι₀ IM M (univ : Set M), ∃ P : ι₀ → QuarticMeanField n M,
      part.IsSubordinate (fun i => nativeNormalMaterialPatch (e i) (center i) (width i / 2)) ∧
      (∀ i, tsupport (P i).field ⊆ tsupport (part i)) ∧
      (∀ i, ∀ z ∈ (N i).domain, (P i).field ∘ ((e i).symm : Model → M) =ᶠ[𝓝 z]
        fun t => (part i) ((e i).symm t) • (N i).position t) ∧
      ∀ (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
        obs ∈ IsManifold.maximalAtlas IM ∞ M → ∀ y ∈ obs.target,
        let p := obs.symm y
        let R := fun i => ((e i) : M → Model) ∘ (obs.symm : Model → M)
        let J := fun i => fderiv ℝ (R i) y
        let back := fun i => meanObserverStressMap j (N i).stress (J i)
        let row := fun i => ((part i) p) •
          ((fullRowDemand ((N i).metric (R i y)) ((N i).row (R i y)) ((N i).forcing (R i y))).comp (back i))
        let rem := fun i => ((part i) p) •
          ((fullKernelDemand ((N i).metric (R i y)) ((N i).row (R i y)) ((N i).forcing (R i y))).comp (back i))
        ((∑ i, row i) + (∑ i, rem i) = integerFeedbackStressRead j (chartTensorField obs T y)) ∧
        (∀ i, ∀ u v : Model,
          quarticPacketComponent obs u v (linearStrain (I := IM) σ F (P i).field) y =
            row i (j.symm (symmetricSquareProduct Model u v))) := by
  classical
  obtain ⟨part, sub, total⟩ := finite_normal_material_partition e center width cover
  choose P support germ strain using fun i =>
    place_masked_normal_row (N i) (maximal i) (part i) (part i).contMDiff smoothF scale
  refine ⟨part, P, sub, support, germ, ?_⟩
  intro j obs ho y hy p R J back row rem
  have piece (i : ι₀) : row i + rem i = (part i p) • integerFeedbackStressRead j (chartTensorField obs T y) := by
    by_cases mem : p ∈ tsupport (part i)
    · have hp := sub i mem
      have paid := inside i hp.2
      have sum := (fullDemandParts_exact ((N i).metric (R i y)) ((N i).positive _ paid)
        ((N i).row (R i y)) ((N i).onto _ paid) ((N i).forcing (R i y))).1
      have corrected : ((N i).forcing (R i y)).comp (back i) =
          integerFeedbackStressRead j (chartTensorField obs T y) := by
        have hRy : R i y = (e i) p := rfl
        rw [hRy, forcing i hp.2]
        exact mean_observer_tensor_read j (N i).stress obs (e i) ho (maximal i) T y hy hp.1
      ext q
      have localRead := congrArg (fun t : StrongDual ℝ Fibre => t (back i q)) sum
      have matchRead := congrArg (fun t : StrongDual ℝ Fibre => t q) corrected
      change (part i p) * _ + (part i p) * _ = (part i p) * _
      rw [← mul_add]
      exact congrArg ((part i p) * ·) (localRead.trans matchRead)
    · have zero : part i p = 0 := by
        by_contra nz
        exact mem (subset_tsupport (part i) nz)
      simp only [row, rem, zero, zero_smul, zero_add]
  constructor
  · rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i, (part i p) • integerFeedbackStressRead j (chartTensorField obs T y) :=
        Finset.sum_congr rfl (fun i _ => piece i)
      _ = _ := by rw [← Finset.sum_smul, total p, one_smul]
  · intro i u v
    by_cases mem : p ∈ tsupport (part i)
    · have hp := sub i mem
      have ps : (e i).symm (R i y) = p := (e i).left_inv hp.1
      have transfer : quarticPacketComponent obs u v (linearStrain (I := IM) σ F (P i).field) y =
          quarticPacketComponent (e i) (J i u) (J i v) (linearStrain (I := IM) σ F (P i).field) (R i y) :=
        quarticPacketComponent_chart_transition (e i) obs (maximal i) ho
          (linearStrain (I := IM) σ F (P i).field) y u v hy hp.1
      have own := strain i (R i y) (inside i hp.2) (J i u) (J i v)
      have own' : quarticPacketComponent (e i) (J i u) (J i v) (linearStrain (I := IM) σ F (P i).field) (R i y) =
          (part i) p *
            fullRowDemand ((N i).metric (R i y)) ((N i).row (R i y)) ((N i).forcing (R i y))
              ((N i).stress.symm (symmetricSquareProduct Model (J i u) (J i v))) := by
        simpa only [Function.comp_apply, ps] using own
      dsimp only [row, back]
      rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, mean_observer_stress_product]
      exact transfer.trans own'
    · have off : obs.symm y ∉ tsupport (P i).field := fun h => mem (support i h)
      have zero : part i p = 0 := by
        by_contra nz
        exact mem (subset_tsupport (part i) nz)
      have curve := quarticMetricPath_off_support F (P i).field (obs.symm y) off
        (inverseChartTangent obs y u) (inverseChartTangent obs y v)
      rw [deriv_actual_metric_path F (P i).field smoothF (P i).smooth] at curve
      change σ⁻¹ * metricCrossTerm (I := IM) F (P i).field (obs.symm y)
        (inverseChartTangent obs y u) (inverseChartTangent obs y v) = (part i p) * _
      rw [curve, mul_zero, zero, zero_mul]

/-- The physical sum of the held normal fields has precisely the sum of
the observer row readings as its full stress covector. Symmetrization
commutes with the finite sum even without choosing a material frame. -/
theorem finite_mean_strain_observer {κ : Type*} [Fintype κ]
    (P : κ → QuarticMeanField n M) (F : M → Target) (σ : ℝ)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model)
    (y : Model) (A : κ → StrongDual ℝ Fibre)
    (reading : ∀ i, ∀ u v : Model,
      quarticPacketComponent obs u v (linearStrain (I := IM) σ F (P i).field) y =
        A i (j.symm (symmetricSquareProduct Model u v))) :
    integerFeedbackStressRead j (chartTensorField obs
      (linearStrain (I := IM) σ F (finiteNormalMean Finset.univ P).field) y) = ∑ i, A i := by
  classical
  have strain (u v : Model) :
      chartTensorField obs (linearStrain (I := IM) σ F (finiteNormalMean Finset.univ P).field) y u v =
        ∑ i, A i (j.symm (symmetricSquareProduct Model u v)) := by
    have fields := (finite_normal_mean_strain Finset.univ P F σ).2 (obs.symm y)
      (inverseChartTangent obs y u) (inverseChartTangent obs y v)
    exact fields.trans (Finset.sum_congr rfl (fun i _ => reading i u v))
  apply mean_stress_read_ext j
  intro u v
  rw [integerFeedbackStressRead_product, strain u v, strain v u]
  have symm : symmetricSquareProduct Model v u = symmetricSquareProduct Model u v := symmetricSquareProduct_comm Model v u
  rw [symm, _root_.sum_apply]
  ring

/-- After placing the normal mean, its entire deficit in an observing
chart is the sum of the transported projected kernel demands. The same
identity holds at every order of the observer derivatives. -/
theorem finite_measured_remaining_jets {κ : Type*} [Fintype κ]
    (P : κ → QuarticMeanField n M) (T : TensorSection (I := IM) (M := M)) (F : M → Target) (σ : ℝ)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model)
    (A K : κ → Model → StrongDual ℝ Fibre) (U : Set Model)
    (charged : ∀ y ∈ U, (∑ i, A i y) + (∑ i, K i y) = integerFeedbackStressRead j (chartTensorField obs T y))
    (read : ∀ y ∈ U, ∀ i, ∀ u v : Model,
      quarticPacketComponent obs u v (linearStrain (I := IM) σ F (P i).field) y =
        A i y (j.symm (symmetricSquareProduct Model u v))) :
    let loss := fun y => integerFeedbackStressRead j (chartTensorField obs T y) -
      integerFeedbackStressRead j (chartTensorField obs
        (linearStrain (I := IM) σ F (finiteNormalMean Finset.univ P).field) y)
    let rest := fun y => ∑ i, K i y
    EqOn loss rest U ∧ ∀ m : ℕ, EqOn (iteratedFDerivWithin ℝ m loss U)
      (iteratedFDerivWithin ℝ m rest U) U := by
  intro loss rest
  have eq : EqOn loss rest U := by
    intro y hy
    change _ - _ = ∑ i, K i y
    rw [finite_mean_strain_observer P F σ j obs y (fun i => A i y) (read y hy), ← charged y hy]
    abel
  exact ⟨eq, fun m => eq.iteratedFDerivWithin (𝕜 := ℝ) m⟩

/-- The exact residual seen in every material chart after placing a single
smooth partition of normal displacements. -/
def PlacedNormalRemainder {ι₀ : Type*} [Fintype ι₀]
    (F : M → Target) (σ : ℝ)
    (e : ι₀ → OpenPartialHomeomorph M Model)
    (N : (i : ι₀) → NormalMeanChart Fibre qFrame F (e i) σ)
    (T : TensorSection (I := IM) (M := M)) (center : ι₀ → Model) (width : ι₀ → ℝ) : Prop :=
  ∃ part : SmoothPartitionOfUnity ι₀ IM M (univ : Set M), ∃ P : ι₀ → QuarticMeanField n M,
    part.IsSubordinate (fun i => nativeNormalMaterialPatch (e i) (center i) (width i / 2)) ∧
    (∀ i, tsupport (P i).field ⊆ tsupport (part i)) ∧
    (∀ i, ∀ z ∈ (N i).domain, (P i).field ∘ ((e i).symm : Model → M) =ᶠ[𝓝 z]
      fun t => (part i) ((e i).symm t) • (N i).position t) ∧
    ∀ (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
      obs ∈ IsManifold.maximalAtlas IM ∞ M →
      let R := fun i => ((e i) : M → Model) ∘ (obs.symm : Model → M)
      let K := fun i y => (part i (obs.symm y)) •
        ((fullKernelDemand ((N i).metric (R i y)) ((N i).row (R i y)) ((N i).forcing (R i y))).comp
          (meanObserverStressMap j (N i).stress (fderiv ℝ (R i) y)))
      let loss := fun y => integerFeedbackStressRead j (chartTensorField obs T y) -
        integerFeedbackStressRead j (chartTensorField obs
          (linearStrain (I := IM) σ F (finiteNormalMean Finset.univ P).field) y)
      let rest := fun y => ∑ i, K i y
      EqOn loss rest obs.target ∧ ∀ m : ℕ, EqOn (iteratedFDerivWithin ℝ m loss obs.target)
        (iteratedFDerivWithin ℝ m rest obs.target) obs.target

/-- One material partition and one family of placed fields work in all
observing charts. The target and all its derivatives retain precisely
the transported kernel residual of the same weighted charts. -/
theorem finite_placed_mean_residual {ι₀ : Type*} [Fintype ι₀]
    (F : M → Target) (σ : ℝ) (smoothF : ContMDiff IM 𝓘(ℝ, Target) ∞ F) (scale : σ ≠ 0)
    (e : ι₀ → OpenPartialHomeomorph M Model) (maximal : ∀ i, e i ∈ IsManifold.maximalAtlas IM ∞ M)
    (N : (i : ι₀) → NormalMeanChart Fibre qFrame F (e i) σ)
    (T : TensorSection (I := IM) (M := M)) (center : ι₀ → Model) (width : ι₀ → ℝ)
    (cover : ∀ p : M, ∃ i, p ∈ nativeNormalMaterialPatch (e i) (center i) (width i / 2))
    (inside : ∀ i, Metric.ball (center i) (width i / 2) ⊆ (N i).domain)
    (forcing : ∀ i, EqOn (N i).forcing
      ((integerFeedbackStressRead (N i).stress) ∘ chartTensorField (e i) T) (Metric.ball (center i) (width i / 2))) :
    PlacedNormalRemainder F σ e N T center width := by
  obtain ⟨part, P, sub, supp, germ, reads⟩ :=
    finite_placed_mean_demand F σ smoothF scale e maximal N T center width cover inside forcing
  refine ⟨part, P, sub, supp, germ, ?_⟩
  intro j obs ho R K loss rest
  let A := fun i y => (part i (obs.symm y)) •
    ((fullRowDemand ((N i).metric (R i y)) ((N i).row (R i y)) ((N i).forcing (R i y))).comp
      (meanObserverStressMap j (N i).stress (fderiv ℝ (R i) y)))
  exact finite_measured_remaining_jets P T F σ j obs A K obs.target
    (fun y hy => (reads j obs ho y hy).1) (fun y hy => (reads j obs ho y hy).2)

/-- Resolve the remaining whole covector using the actual selected
angular intensities. Their excess away from the kernel is compensated by
the normal coefficient in the same chart. -/
theorem selected_physical_mean_residual {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {Θ : Type*} [MeasurableSpace Θ]
    (N : NormalMeanChart S₀ qFrame F eN σN) {y : Model} (hy : y ∈ N.domain)
    (A : PhysicalMeanCover N y hy Θ) (grade : ℕ) (C : ℝ) (T : StrongDual ℝ S₀) :
    let K := fullKernelDemand (N.metric y) (N.row y) T
    let angular := A.leading (A.selected grade C K)
    let excess := angular - K
    let coefficient := (1 / 2 : ℝ) • metricRowCoefficient (N.metric y) (N.row y) excess
    (∀ Q ∈ (N.row y).ker, excess Q = 0) ∧
    (fullRowDemand (N.metric y) (N.row y) T + angular - (2 : ℝ) • coefficient.comp (N.row y) = T) := by
  intro K angular excess coefficient
  have zero (Q : S₀) (h : Q ∈ (N.row y).ker) : excess Q = 0 :=
    A.selected_kills_kernel grade C K Q h
  have comp := metricRowCoefficient_comp (N.metric y) (N.positive y hy) (N.row y)
    (N.onto y hy) excess zero
  have whole := (fullDemandParts_exact (N.metric y) (N.positive y hy) (N.row y) (N.onto y hy) T).1
  refine ⟨zero, ?_⟩
  apply ContinuousLinearMap.ext
  intro Q
  have slot := congrArg (fun l : StrongDual ℝ S₀ => l Q) comp
  change metricRowCoefficient (N.metric y) (N.row y) excess ((N.row y) Q) = angular Q - K Q at slot
  have sum := congrArg (fun l : StrongDual ℝ S₀ => l Q) whole
  change fullRowDemand (N.metric y) (N.row y) T Q + K Q = T Q at sum
  change fullRowDemand (N.metric y) (N.row y) T Q + angular Q -
    2 * ((1 / 2 : ℝ) * metricRowCoefficient (N.metric y) (N.row y) excess ((N.row y) Q)) = T Q
  rw [slot]
  linarith

end RealizedRowPart

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
