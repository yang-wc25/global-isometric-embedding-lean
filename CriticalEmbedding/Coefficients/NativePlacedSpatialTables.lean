import CriticalEmbedding.Coefficients.NativeRadialFieldRoom
import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds
import CriticalEmbedding.Coefficients.NativeActiveMaterialPartition
import CriticalEmbedding.Coefficients.NativeSquaredMaterialPartition
import CriticalEmbedding.NewBatch09.Normal.ShapeRowSynthesis

/-!
# Placed Spatial Material Tables & Collar Difference Charts

Extracted cleanly from `NativeMeasuredSmoothedShape.lean` (zero dependence on
`NativePurchasedShapeHistory`, `NativeOriginalMaterialSpectralRoom`, or `OriginalTerminalTemplates`),
preserving exact namespaces and signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
  Continuation
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {«ι» : Type*} [Fintype «ι»] {qFrame : ℕ}
  {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  {F : M → CriticalEmbedding.E (criticalDim n)} {eN : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σN : ℝ}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "ObsOut" => CriticalEmbedding.E qFrame

theorem native_weight_image_support (N : NormalMeanChart Fibre qFrame F eN σN)
    (mask : M→ℝ) :
    eN.symm '' (N.support ∩ tsupport (mask ∘ (eN.symm : Model→M))) ⊆ tsupport mask := by
  rintro _ ⟨z,hz,rfl⟩
  have target := N.inside (N.buffered hz.1)
  have atz := eN.continuousOn_symm.continuousAt (eN.open_target.mem_nhds target)
  by_contra off
  have vanish : (mask ∘ (eN.symm : Model→M)) =ᶠ[𝓝 z] 0 := by
    filter_upwards [atz.tendsto.eventually (notMem_tsupport_iff_eventuallyEq.mp off)] with t ht
    exact ht
  exact (notMem_tsupport_iff_eventuallyEq.mpr vanish) hz.2

/-- Use the paid coordinate collar for the computed angular difference.
The material mask can have support away from the original forcing bump. -/
def materialCollarDifferenceChart
    (N : NormalMeanChart Fibre qFrame F eN σN) (K : Set Model)
    (compact : IsCompact K) (inside : K⊆N.domain) (mask : M→ℝ)
    (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask) (maximal : eN∈IsManifold.maximalAtlas IM ∞ M)
    (covered : ∀ z∈N.domain,mask (eN.symm z)≠0→z∈K)
    (difference : Model→StrongDual ℝ Fibre) (smooth : ContDiffOn ℝ ∞ difference N.domain) :
    NormalMeanChart Fibre qFrame F eN σN :=
  let cut := mask ∘ (eN.symm : Model→M)
  { N with
    support := K∩tsupport cut
    compact := compact.inter_right (isClosed_tsupport cut)
    buffered := fun _ hz => inside hz.1
    forcing := fun z => -(cut z • difference z)
    forcingSmooth := (((regular.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas maximal)).contDiffOn.mono N.inside).smul smooth).neg
    vanishes := by
      intro z hz off
      have zero : cut z=0 := by
        by_contra nz
        exact off ⟨covered z hz nz,subset_tsupport cut nz⟩
      rw [zero,zero_smul,neg_zero] }


/-- The entire forcing of the compactly supported normal displacement.
Only one actual mask enters the Leibniz estimate; the uncut covector is
priced on the same observing set and at the same width. -/
theorem materialCollarDifferenceChart_forcingJet
    (N : NormalMeanChart Fibre qFrame F eN σN) (K : Set Model)
    (compact : IsCompact K) (inside : K⊆N.domain) (mask : M→ℝ)
    (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask) (maximal : eN∈IsManifold.maximalAtlas IM ∞ M)
    (covered : ∀ z∈N.domain,mask (eN.symm z)≠0→z∈K)
    (w : Model→StrongDual ℝ Fibre) (smooth : ContDiffOn ℝ ∞ w N.domain)
    (J : ℕ) (v : {x:ℝ // 0<x}) (Z : Set Model) (sub : Z⊆N.domain) (W B : ℝ)
    (paidMask : ForcingJet J v N.domain Z (mask ∘ (eN.symm:Model→M)) W)
    (paidDifference : ForcingJet J v N.domain Z w B) :
    ForcingJet J v N.domain Z
      (materialCollarDifferenceChart N K compact inside mask regular maximal covered w smooth).forcing
      ((2:ℝ)^J*W*B) :=
  ForcingJet.neg N.openDomain sub (ForcingJet.product N.openDomain sub paidMask paidDifference)

/-- The affine geometry and the physical tensor pay the uncut difference
first. This exposes the additional exact mask charge on the actual
normal chart with its realized row, frame and support. -/
theorem materialCollarDifferenceChart_zero_price {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {Θ : Type*} [MeasurableSpace Θ]
    (N : NormalMeanChart S₀ qFrame F eN σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Θ)
    (table : MaterialPrimaryTable A) (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ)
    (J : ℕ) (v : {x:ℝ // 0<x}) (Z : Set Model) (sub : Z⊆N.domain)
    (B₀ B₁ Bₜ : ℝ) (off : ForcingJet J v N.domain Z (N.zeroMeanOffset A) B₀)
    (response : ForcingJet J v N.domain Z (N.zeroMeanResponse A) B₁)
    (target : ForcingJet J v N.domain Z (chartTensorField eN T.val) Bₜ)
    (K : Set Model) (compact : IsCompact K) (inside : K⊆N.domain)
    (mask : M→ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (maximal : eN∈IsManifold.maximalAtlas IM ∞ M)
    (covered : ∀ z∈N.domain,mask (eN.symm z)≠0→z∈K)
    (W : ℝ) (paidMask : ForcingJet J v N.domain Z (mask ∘ (eN.symm:Model→M)) W) :
    let uncut := N.materialMeanDifference A table T C 0
    let fee := |C| * B₀+(2:ℝ)^J*B₁*(‖integerFeedbackStressRead N.stress‖*Bₜ)
    ∃ data : ForcingJet J v N.domain Z uncut fee,
      ForcingJet J v N.domain Z (materialCollarDifferenceChart N K compact inside mask regular maximal
        covered uncut data.smooth).forcing ((2:ℝ)^J*W*fee) := by
  intro uncut fee
  have data : ForcingJet J v N.domain Z uncut fee :=
    table.zeroDifference_forcingJet_of_offset_response T C J v Z sub B₀ B₁ Bₜ off response target
  exact ⟨data,materialCollarDifferenceChart_forcingJet N K compact inside mask regular maximal
    covered uncut data.smooth J v Z sub W fee paidMask data⟩

/-- The full physical strain for one grade of one material table on its
purchased collar. The displacement has support in the original mask and
the power of the normalization scale is the one in the comparison map. -/
theorem placed_material_table_difference {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {Θ : Type*} [MeasurableSpace Θ]
    (N : NormalMeanChart S₀ qFrame F eN σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Θ)
    (table : MaterialPrimaryTable A) (T : SymmetricTensorSection (I:=IM) (M:=M))
    (C : ℝ) (grade : ℕ) (K : Set Model) (compact : IsCompact K) (inside : K⊆N.domain)
    (mask : M→ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (maximal : eN∈IsManifold.maximalAtlas IM ∞ M)
    (covered : ∀ z∈N.domain,mask (eN.symm z)≠0→z∈K)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (scale : σN≠0)
    (smooth : ContDiffOn ℝ ∞ (N.materialMeanDifference A table T C grade) N.domain) :
    let delta := N.materialMeanDifference A table T C grade
    let chart := materialCollarDifferenceChart N K compact inside mask regular maximal covered delta smooth
    ∃ P : QuarticMeanField n M,tsupport P.field⊆tsupport mask ∧
      (∀ z∈N.domain,P.field ∘ (eN.symm : Model→M) =ᶠ[𝓝 z] chart.position) ∧
      EqOn (integerFeedbackStressRead N.stress ∘ chartTensorField eN
        (linearStrain (I:=IM) σN F P.field)) (fun z=>-(mask (eN.symm z) • delta z)) N.domain := by
  intro delta chart
  obtain ⟨P,hP,germ⟩ := chart.exists_placed maximal
  refine ⟨P,?_,germ,?_⟩
  · apply hP.trans
    rintro _ ⟨z,hz,rfl⟩
    exact native_weight_image_support chart mask ⟨z,⟨hz,hz.2⟩,rfl⟩
  · intro z hz
    have slot (u v : Model) : chartTensorField eN (linearStrain (I:=IM) σN F P.field) z u v =
        -(mask (eN.symm z)*delta z (N.stress.symm (symmetricSquareProduct Model u v))) := by
      let Q := N.stress.symm (symmetricSquareProduct Model u v)
      have kernel : chart.kernelPart z Q ∈ (N.row z).ker := chart.kernelPart_mem hz Q
      have zero := N.materialMeanDifference_kills_kernel A table T C grade z hz _ kernel
      have h := chart.strain (P:=P) maximal smoothF scale hz (germ z hz) u v
      change chartTensorField eN (linearStrain (I:=IM) σN F P.field) z u v =
        -(mask (eN.symm z)*delta z Q) - -(mask (eN.symm z)*delta z (chart.kernelPart z Q)) at h
      change delta z (chart.kernelPart z Q)=0 at zero
      simpa only [zero,mul_zero,neg_zero,sub_zero] using h
    change integerFeedbackStressRead N.stress (chartTensorField eN (linearStrain (I:=IM) σN F P.field) z) = _
    apply mean_stress_read_ext N.stress
    intro u v
    rw [integerFeedbackStressRead_product,slot u v,slot v u,symmetricSquareProduct_comm Model v u]
    change (-(mask (eN.symm z)*delta z (N.stress.symm (symmetricSquareProduct Model u v)))+
      -(mask (eN.symm z)*delta z (N.stress.symm (symmetricSquareProduct Model u v))))/2 =
      -(mask (eN.symm z)*delta z (N.stress.symm (symmetricSquareProduct Model u v)))
    ring

/-- Transport the local full leading field to every observer. Outside
the support the realized displacement has zero strain, including where
the observing chart has no overlap with the source chart. -/
theorem placed_material_observer
    (F : M→Target) (σ : ℝ) (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (P : QuarticMeanField n M)
    (e : OpenPartialHomeomorph M Model) (he : e∈IsManifold.maximalAtlas IM ∞ M)
    (j₁ : Fibre≃ₗ[ℝ] SymmetricSquare Model) (U : Set Model) (mask : M→ℝ)
    (support : tsupport P.field⊆tsupport mask)
    (covered : tsupport mask ⊆ e.source∩e ⁻¹' U)
    (leading : Model→StrongDual ℝ Fibre)
    (localEq : ∀ y∈U,integerFeedbackStressRead j₁ (chartTensorField e
        (linearStrain (I:=IM) σ F P.field) y) + mask (e.symm y) • leading y =
        mask (e.symm y) • integerFeedbackStressRead j₁ (chartTensorField e T.val y)) :
    ∀ (j : Fibre≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
    obs∈IsManifold.maximalAtlas IM ∞ M →
      let R := (e:M→Model) ∘ (obs.symm:Model→M)
      let cut := mask ∘ (obs.symm:Model→M)
      let total := fun y => integerFeedbackStressRead j (chartTensorField obs
        (linearStrain (I:=IM) σ F P.field) y) + cut y • (leading (R y)).comp
          (meanObserverStressMap j j₁ (fderiv ℝ R y))
      let target := fun y => cut y • integerFeedbackStressRead j (chartTensorField obs T.val y)
      EqOn total target obs.target ∧ ∀ k : ℕ,EqOn (iteratedFDerivWithin ℝ k total obs.target)
        (iteratedFDerivWithin ℝ k target obs.target) obs.target := by
  intro j obs ho R cut total target
  have equality : EqOn total target obs.target := by
    intro y hy
    let p := obs.symm y
    by_cases active : p∈tsupport mask
    · obtain ⟨he₀,hU⟩ := covered active
      have back : e.symm (R y)=p := e.left_inv he₀
      let B := meanObserverStressMap j j₁ (fderiv ℝ R y)
      have strain := mean_observer_tensor_read j j₁ obs e ho he
        (linearStrain (I:=IM) σ F P.field) y hy he₀
      have trueTarget := mean_observer_tensor_read j j₁ obs e ho he T.val y hy he₀
      apply ContinuousLinearMap.ext
      intro Q
      have s := DFunLike.congr_fun strain Q
      have t := DFunLike.congr_fun trueTarget Q
      change integerFeedbackStressRead j₁ (chartTensorField e (linearStrain (I:=IM) σ F P.field) (R y)) (B Q)=_ at s
      change integerFeedbackStressRead j₁ (chartTensorField e T.val (R y)) (B Q)=_ at t
      change integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) σ F P.field) y) Q+
        mask p*(leading (R y) (B Q)) = mask p*integerFeedbackStressRead j (chartTensorField obs T.val y) Q
      rw [←s,←t]
      have h := DFunLike.congr_fun (localEq (R y) hU) (B Q)
      simpa only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,back] using h
    · have zero : mask p=0 := by
        by_contra nz
        exact active (subset_tsupport mask nz)
      have off : p∉tsupport P.field := fun h=>active (support h)
      have zeroSlot (u v : Model) : chartTensorField obs (linearStrain (I:=IM) σ F P.field) y u v = 0 := by
        have curve := quarticMetricPath_off_support F P.field p off
          (inverseChartTangent obs y u) (inverseChartTangent obs y v)
        rw [deriv_actual_metric_path F P.field smoothF P.smooth] at curve
        change σ⁻¹*metricCrossTerm (I:=IM) F P.field p (inverseChartTangent obs y u) (inverseChartTangent obs y v)=0
        rw [curve,mul_zero]
      have zeroRow : integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) σ F P.field) y)=0 := by
        apply mean_stress_read_ext j
        intro u v
        rw [integerFeedbackStressRead_product,zeroSlot u v,zeroSlot v u]
        simp
      change integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) σ F P.field) y) +
        mask p • _ = mask p • _
      rw [zeroRow,zero,zero_smul,zero_smul,zero_add]
  exact ⟨equality,fun k => equality.iteratedFDerivWithin (𝕜:=ℝ) k⟩

/-- Place the actual smooth zero-grade difference from a prescribed table.
The same full covector identity and its derivatives hold in every
observing chart, including off the material mask. -/
theorem placed_material_table_zero {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {Θ : Type*} [MeasurableSpace Θ]
    (N : NormalMeanChart S₀ qFrame F eN σN) (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Θ)
    (table : MaterialPrimaryTable A) (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ)
    (smooth : ContDiffOn ℝ ∞ (N.materialMeanDifference A table T C 0) N.domain)
    (K : Set Model) (compact : IsCompact K) (inside : K⊆N.domain)
    (mask : M→ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask) (maximal : eN∈IsManifold.maximalAtlas IM ∞ M)
    (maskSupport : tsupport mask ⊆ eN.source ∩ eN ⁻¹' K)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (scale : σN≠0) :
    let e := eN
    let delta := N.materialMeanDifference A table T C 0
    let leading := N.primaryMeanLeadingOnChart A table T C
    let covered : ∀ z∈N.domain,mask (e.symm z)≠0→z∈K := fun z hz nz => by
      have h := (maskSupport (subset_tsupport mask nz)).2
      change e (e.symm z)∈K at h
      simpa only [e.right_inv (N.inside hz)] using h
    ∃ P : QuarticMeanField n M,tsupport P.field⊆tsupport mask ∧
      (∀ z∈N.domain,P.field ∘ (e.symm : Model→M) =ᶠ[𝓝 z]
        (materialCollarDifferenceChart N K compact inside mask regular maximal covered delta smooth).position) ∧
      ∀ (j : S₀≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let R := (e:M→Model) ∘ (obs.symm:Model→M)
        let cut := mask ∘ (obs.symm:Model→M)
        let total := fun y => integerFeedbackStressRead j (chartTensorField obs
          (linearStrain (I:=IM) σN F P.field) y) + cut y • (leading (R y)).comp
            (meanObserverStressMap j N.stress (fderiv ℝ R y))
        let target := fun y => cut y • integerFeedbackStressRead j (chartTensorField obs T.val y)
        EqOn total target obs.target ∧ ∀ k : ℕ,EqOn (iteratedFDerivWithin ℝ k total obs.target)
          (iteratedFDerivWithin ℝ k target obs.target) obs.target := by
  intro e delta leading covered
  let cut := mask ∘ (e.symm : Model→M)
  obtain ⟨P,support,germ,read⟩ := placed_material_table_difference N A table T C 0 K compact
    inside mask regular maximal covered smoothF scale smooth
  refine ⟨P,support,germ,?_⟩
  apply placed_material_observer F σN smoothF T P e maximal N.stress N.domain mask support
    (fun p hp => ⟨(maskSupport hp).1,inside (maskSupport hp).2⟩) leading
  intro z hz
  have coefficient : leading z-delta z=integerFeedbackStressRead N.stress (chartTensorField e T.val z) := by
    rw [← show N.readGlobalMeanTensor T z=integerFeedbackStressRead N.stress (chartTensorField e T.val z) from
      congrFun (N.readGlobalMeanTensor_eq_fixedStressRead T) z]
    simpa only [leading,NormalMeanChart.primaryMeanLeadingOnChart,dite_eq_left hz] using
      (N.materialMeanDifference_coefficients A table T C ⟨z,hz⟩).1
  have strain : integerFeedbackStressRead N.stress (chartTensorField e
      (linearStrain (I:=IM) σN F P.field) z)= -(cut z • delta z) := read hz
  change _ + cut z • leading z = cut z • _
  rw [strain,←coefficient,smul_sub]
  abel


/-- The complete positive-grade diagonal on the original material chart.
Outside the domain the value is unused by any placed mask. -/
def materialPositiveTableRow {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {Θ : Type*} [MeasurableSpace Θ]
    (N : NormalMeanChart S₀ qFrame F eN σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Θ)
    (table : MaterialPrimaryTable A) (T : SymmetricTensorSection (I:=IM) (M:=M))
    (C : ℝ) (a : ℕ) (z : Model) : StrongDual ℝ S₀ :=
  if hz : z∈N.domain then
    let stage := constructedMeanGrade A (fun w=>N.readGlobalMeanTensor T w.val) C table.operator
    table.operator 0 (stage (a+1)).2 ⟨z,hz⟩ +
      ∑ j : Fin (a+1),table.operator (j.val+1) (stage ((a+1)-(j.val+1))).2 ⟨z,hz⟩
  else 0

theorem materialPositiveTableRow_eq {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {Θ : Type*} [MeasurableSpace Θ]
    (N : NormalMeanChart S₀ qFrame F eN σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Θ)
    (table : MaterialPrimaryTable A) (T : SymmetricTensorSection (I:=IM) (M:=M))
    (C : ℝ) (a : ℕ) (z : Model) (hz : z∈N.domain) :
    materialPositiveTableRow N A table T C a z=N.materialMeanDifference A table T C (a+1) z := by
  simpa only [materialPositiveTableRow,dite_eq_left hz] using
    (sub_eq_zero.mp ((N.materialMeanDifference_coefficients A table T C ⟨z,hz⟩).2 a))

/-- A single placement cancels the entire signed positive-grade coefficient,
including every lower input grade. The same equality is transported to
every observer, with all derivatives taken there. -/
theorem placed_material_table_succ {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {Θ : Type*} [MeasurableSpace Θ]
    (N : NormalMeanChart S₀ qFrame F eN σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Θ)
    (table : MaterialPrimaryTable A) (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ) (a : ℕ)
    (smooth : ContDiffOn ℝ ∞ (N.materialMeanDifference A table T C (a+1)) N.domain)
    (K : Set Model) (compact : IsCompact K) (inside : K⊆N.domain)
    (mask : M→ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask) (maximal : eN∈IsManifold.maximalAtlas IM ∞ M)
    (maskSupport : tsupport mask ⊆ eN.source ∩ eN ⁻¹' K)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (scale : σN≠0) :
    let e := eN
    let delta := N.materialMeanDifference A table T C (a+1)
    let diagonal := materialPositiveTableRow N A table T C a
    let covered : ∀ z∈N.domain,mask (e.symm z)≠0→z∈K := fun z hz nz => by
      have h := (maskSupport (subset_tsupport mask nz)).2
      change e (e.symm z)∈K at h
      simpa only [e.right_inv (N.inside hz)] using h
    ∃ P : QuarticMeanField n M,tsupport P.field⊆tsupport mask ∧
      (∀ z∈N.domain,P.field ∘ (e.symm : Model→M) =ᶠ[𝓝 z]
        (materialCollarDifferenceChart N K compact inside mask regular maximal covered delta smooth).position) ∧
      ∀ (j : S₀≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let R := (e:M→Model) ∘ (obs.symm:Model→M)
        let cut := mask ∘ (obs.symm:Model→M)
        let total := fun z=>integerFeedbackStressRead j (chartTensorField obs
          (linearStrain (I:=IM) σN F P.field) z) + cut z • (diagonal (R z)).comp
            (meanObserverStressMap j N.stress (fderiv ℝ R z))
        EqOn total 0 obs.target ∧
          ∀ k : ℕ,EqOn (iteratedFDerivWithin ℝ k total obs.target)
            (iteratedFDerivWithin ℝ k (0 : Model→StrongDual ℝ S₀) obs.target) obs.target := by
  intro e delta diagonal covered
  obtain ⟨P,support,germ,reads⟩ := placed_material_table_difference N A table T C (a+1) K compact
    inside mask regular maximal covered smoothF scale smooth
  let zeroTensor : SymmetricTensorSection (I:=IM) (M:=M) := ⟨fun _=>0,fun _=>⟨fun _ _=>rfl⟩⟩
  have zeroRead (j : S₀≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model) (z : Model) :
      integerFeedbackStressRead j (chartTensorField obs zeroTensor.val z)=0 := by
    apply mean_stress_read_ext j
    intro u v
    rw [integerFeedbackStressRead_product]
    change ((0:ℝ)+0)/2=0
    norm_num
  have localRead (z : Model) (hz : z∈N.domain) :
      integerFeedbackStressRead N.stress (chartTensorField e (linearStrain (I:=IM) σN F P.field) z) +
        mask (e.symm z) • diagonal z =
          mask (e.symm z) • integerFeedbackStressRead N.stress (chartTensorField e zeroTensor.val z) := by
    have strain : integerFeedbackStressRead N.stress (chartTensorField e (linearStrain (I:=IM) σN F P.field) z) =
        -(mask (e.symm z) • delta z) := reads hz
    rw [strain,show diagonal z=delta z from materialPositiveTableRow_eq N A table T C a z hz,
      zeroRead,smul_zero,neg_add_cancel]
  refine ⟨P,support,germ,?_⟩
  intro j obs ho R cut total
  have original := (placed_material_observer F σN smoothF zeroTensor P e maximal N.stress N.domain mask support
    (fun p hp => ⟨(maskSupport hp).1,inside (maskSupport hp).2⟩) diagonal localRead j obs ho).1
  have all : EqOn total 0 obs.target := by
    intro z hz
    calc
      total z = cut z • integerFeedbackStressRead j (chartTensorField obs zeroTensor.val z) := original hz
      _ = 0 := by rw [zeroRead,smul_zero]
  exact ⟨all,fun k=>all.iteratedFDerivWithin (𝕜:=ℝ) k⟩

/-- The total normal displacement reads as the sum of its full
constituent stress covectors in any one observing chart. -/
theorem finite_placed_tensor_read {I : Type*} [Fintype I]
    (F : M→Target) (σ : ℝ) (P : I→QuarticMeanField n M)
    (j : Fibre≃ₗ[ℝ] SymmetricSquare Model) (e : OpenPartialHomeomorph M Model) (y : Model) :
    integerFeedbackStressRead j (chartTensorField e (linearStrain (I:=IM) σ F
      (finiteNormalMean Finset.univ P).field) y) =
      ∑ i,integerFeedbackStressRead j (chartTensorField e (linearStrain (I:=IM) σ F (P i).field) y) := by
  classical
  have forms : chartTensorField e (linearStrain (I:=IM) σ F (finiteNormalMean Finset.univ P).field) y =
      ∑ i,chartTensorField e (linearStrain (I:=IM) σ F (P i).field) y := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp only [_root_.sum_apply]
    exact (finite_normal_mean_strain Finset.univ P F σ).2 (e.symm y)
      (inverseChartTangent e y v) (inverseChartTangent e y w)
  rw [forms,map_sum]

/-- Use the prescribed physical partition and the tables purchased for
its masks. One finite sum of placed fields leaves exactly the complete
transported leading fields of those tables throughout every observer. -/
theorem finite_placed_material_table_zero {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {I : Type*} [Fintype I]
    (F : M→Target) (σ : ℝ) (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (scale : σ≠0)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ)
    (e : I→OpenPartialHomeomorph M Model) (maximal : ∀ i,e i∈IsManifold.maximalAtlas IM ∞ M)
    (N : ∀ i,NormalMeanChart S₀ qFrame F (e i) σ)
    (Θ : I→Type*) [∀ i,MeasurableSpace (Θ i)]
    (A : ∀ i,(z:(N i).domain)→PhysicalMeanCover (N i) z.val z.property (Θ i))
    (table : ∀ i,MaterialPrimaryTable (A i))
    (smooth : ∀ i,ContDiffOn ℝ ∞ ((N i).materialMeanDifference (A i) (table i) T C 0) (N i).domain)
    (part : SmoothPartitionOfUnity I IM M (univ:Set M))
    (K : I→Set Model) (compacts : ∀ i,IsCompact (K i)) (inside : ∀ i,K i⊆(N i).domain)
    (buffers : ∀ i,tsupport (part i)⊆(e i).source ∩ (e i) ⁻¹' K i) :
    let delta := fun i => (N i).materialMeanDifference (A i) (table i) T C 0
    let lead := fun i => (N i).primaryMeanLeadingOnChart (A i) (table i) T C
    let covered : ∀ i,∀ z∈(N i).domain,part i ((e i).symm z)≠0→z∈K i := fun i z hz nz => by
      have h := (buffers i (subset_tsupport (part i) nz)).2
      change (e i) ((e i).symm z) ∈ K i at h
      simpa only [(e i).right_inv ((N i).inside hz)] using h
    ∃ P : I→QuarticMeanField n M,(∀ i,tsupport (P i).field⊆tsupport (part i)) ∧
      (∀ i z, z∈(N i).domain → (P i).field ∘ ((e i).symm : Model→M) =ᶠ[𝓝 z]
        (materialCollarDifferenceChart (N i) (K i) (compacts i) (inside i) (part i) (part i).contMDiff
          (maximal i) (covered i) (delta i) (smooth i)).position) ∧
      ∀ (j : S₀≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let R := fun i => ((e i):M→Model) ∘ (obs.symm:Model→M)
        let loss := fun y => integerFeedbackStressRead j (chartTensorField obs T.val y) -
          integerFeedbackStressRead j (chartTensorField obs
            (linearStrain (I:=IM) σ F (finiteNormalMean Finset.univ P).field) y)
        let paid := fun y => ∑ i,(part i (obs.symm y)) • ((lead i (R i y)).comp
          (meanObserverStressMap j (N i).stress (fderiv ℝ (R i) y)))
        EqOn loss paid obs.target ∧ ∀ k : ℕ,EqOn (iteratedFDerivWithin ℝ k loss obs.target)
          (iteratedFDerivWithin ℝ k paid obs.target) obs.target := by
  classical
  intro delta lead covered
  choose P support germs observed using fun i => placed_material_table_zero (N i) (A i) (table i) T C
    (smooth i) (K i) (compacts i) (inside i) (part i) (part i).contMDiff (maximal i) (buffers i) smoothF scale
  refine ⟨P,support,germs,?_⟩
  intro j obs obsChart R loss paid
  have eq : EqOn loss paid obs.target := by
    intro y hy
    let tar := integerFeedbackStressRead j (chartTensorField obs T.val y)
    let strain := fun i => integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) σ F (P i).field) y)
    let primary := fun i => (part i (obs.symm y)) • ((lead i (R i y)).comp
      (meanObserverStressMap j (N i).stress (fderiv ℝ (R i) y)))
    have localRead (i : I) : strain i+primary i=(part i (obs.symm y)) • tar :=
      (observed i j obs obsChart).1 hy
    have masks : ∑ i,part i (obs.symm y)=1 := by
      simpa only [finsum_eq_sum_of_fintype] using part.sum_eq_one (mem_univ (obs.symm y))
    have all : (∑ i,strain i)+(∑ i,primary i)=tar := by
      rw [←Finset.sum_add_distrib,Finset.sum_congr rfl (fun i _=>localRead i),←Finset.sum_smul,masks,one_smul]
    change tar-integerFeedbackStressRead j (chartTensorField obs
      (linearStrain (I:=IM) σ F (finiteNormalMean Finset.univ P).field) y)=∑ i,primary i
    rw [finite_placed_tensor_read F σ P j obs y]
    change tar-(∑ i,strain i)=∑ i,primary i
    rw [←all]
    abel
  exact ⟨eq,fun k => eq.iteratedFDerivWithin (𝕜:=ℝ) k⟩

section PlacedSpatialTable

open CriticalEmbedding.Endpoint
variable {Jₛ Pₛ : Type*} [Fintype Jₛ] [NormedAddCommGroup Pₛ] [NormedSpace ℝ Pₛ]
  [FiniteDimensional ℝ Pₛ] [MeasurableSpace Pₛ] [BorelSpace Pₛ] {Kθ : Set Pₛ}
  {Lₛ : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {iₛ : «ι»}

/-- Use the same Gaussian family's plans, laws and polarization to buy
the full degree-zero difference and place the compensating displacement.
The identity on the whole observer tensor, including its spatial jets,
uses the very table whose label energies were verified. -/
theorem spatial_table_placed_zero {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (N : NormalMeanChart S₀ qFrame F (Lₛ.chart iₛ) σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=Lₛ) (i:=iₛ) A Jₛ)
    (pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j))
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ)
    (coeff : ∀ j:Jₛ,G.Coefficients j
      ((constructedMeanGrade A (fun z => N.readGlobalMeanTensor T z.val) C (G.table pol).operator 0).2))
    (order : ℕ) (raw : ContDiffOn ℝ ∞ (chartTensorField (Lₛ.chart iₛ) T.val) N.domain)
    (K : Set Model) (compact : IsCompact K) (inside : K⊆N.domain)
    (mask : M→ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (maximal : Lₛ.chart iₛ∈IsManifold.maximalAtlas IM ∞ M)
    (maskSupport : tsupport mask ⊆ (Lₛ.chart iₛ).source ∩ (Lₛ.chart iₛ) ⁻¹' K)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (scale : σN≠0) :
    let e := Lₛ.chart iₛ
    let table := G.table pol
    let delta := N.materialMeanDifference A table T C 0
    let leading := N.primaryMeanLeadingOnChart A table T C
    let covered : ∀ z∈N.domain,mask (e.symm z)≠0→z∈K := fun z hz nz => by
      have h := (maskSupport (subset_tsupport mask nz)).2
      change e (e.symm z)∈K at h
      simpa only [e.right_inv (N.inside hz)] using h
    ∃ smooth : ContDiffOn ℝ ∞ delta N.domain,∃ fee≥0,
      (∀ v : {x:ℝ // 0<x},(v:ℝ)≤1→∀ b:ℝ,
        WeightedJetBound order v N.domain (chartTensorField e T.val) b →
        WeightedJetBound order v N.domain delta (fee+‖integerFeedbackStressRead N.stress‖*b)) ∧
      ∃ P : QuarticMeanField n M,tsupport P.field⊆tsupport mask ∧
        (∀ z∈N.domain,P.field ∘ (e.symm : Model→M) =ᶠ[𝓝 z]
          (materialCollarDifferenceChart N K compact inside mask regular maximal covered delta smooth).position) ∧
        ∀ (j : S₀≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
          obs∈IsManifold.maximalAtlas IM ∞ M →
          let R := (e:M→Model) ∘ (obs.symm:Model→M)
          let cut := mask ∘ (obs.symm:Model→M)
          let total := fun y => integerFeedbackStressRead j (chartTensorField obs
            (linearStrain (I:=IM) σN F P.field) y) + cut y • (leading (R y)).comp
              (meanObserverStressMap j N.stress (fderiv ℝ R y))
          let target := fun y => cut y • integerFeedbackStressRead j (chartTensorField obs T.val y)
          EqOn total target obs.target ∧ ∀ k : ℕ,EqOn (iteratedFDerivWithin ℝ k total obs.target)
            (iteratedFDerivWithin ℝ k target obs.target) obs.target := by
  intro e table delta leading covered
  obtain ⟨smooth,fee,nonneg,buy⟩ :=
    G.exists_zero_difference_price_of_chartTensor pol T C coeff order raw
  exact ⟨smooth,fee,nonneg,buy,placed_material_table_zero N A table T C smooth K compact inside
    mask regular maximal maskSupport smoothF scale⟩

/-- At positive degree the same Gaussian table pays its whole uncut
diagonal before the observing width and the final mask are supplied.
All native lower intensities refer to this table's own recursion. -/
theorem spatial_table_positive_cut_price {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (N : NormalMeanChart S₀ qFrame F (Lₛ.chart iₛ) σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=Lₛ) (i:=iₛ) A Jₛ)
    (pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j))
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ) (grade J : ℕ)
    (coeff : ∀ b : Fin ((grade+1)+1),∀ j,G.Coefficients j
      ((constructedMeanGrade A (fun z=>N.readGlobalMeanTensor T z.val) C (G.table pol).operator
        ((grade+1)-b.val)).2)) :
    let w := N.materialMeanDifference A (G.table pol) T C (grade+1)
    ∃ fee≥0,∀ v : {x:ℝ // 0<x},(v:ℝ)≤1→∀ (Z : Set Model), Z⊆N.domain →
      ∃ data : ForcingJet J v N.domain Z w fee,
        ∀ (K : Set Model) (compact : IsCompact K) (inside : K⊆N.domain)
          (mask : M→ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
          (maximal : Lₛ.chart iₛ∈IsManifold.maximalAtlas IM ∞ M)
          (covered : ∀ z∈N.domain,mask ((Lₛ.chart iₛ).symm z)≠0→z∈K) (W : ℝ),
          ForcingJet J v N.domain Z (mask ∘ ((Lₛ.chart iₛ).symm:Model→M)) W →
          ForcingJet J v N.domain Z (materialCollarDifferenceChart N K compact inside mask regular maximal
            covered w data.smooth).forcing ((2:ℝ)^J*W*fee) := by
  intro w
  obtain ⟨smooth,fee,nonneg,pay⟩ := G.exists_positive_difference_price pol T C grade coeff J
  refine ⟨fee,nonneg,?_⟩
  intro v hv Z sub
  have data : ForcingJet J v N.domain Z w fee :=
    ⟨smooth,smooth.of_le (by simp),(pay v hv).1,fun k hk z hz=>(pay v hv).2 k hk z (sub hz)⟩
  refine ⟨data,?_⟩
  intro K compact inside mask regular maximal covered W paidMask
  exact materialCollarDifferenceChart_forcingJet N K compact inside mask regular maximal
    covered w data.smooth J v Z sub W fee paidMask data


open GlobalEmbedding.Offline in
/-- The cost for the native volume integral precedes the observing scale and
set. The tensor price is needed only on that set. The returned rows represent
the diagonal of this family's own polarized table. -/
theorem spatial_uncut_zero_on_subset {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (N : NormalMeanChart S₀ qFrame F (Lₛ.chart iₛ) σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=Lₛ) (i:=iₛ) A Jₛ)
    (pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j))
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ)
    (coeff : ∀ j,G.Coefficients j
      ((constructedMeanGrade A (fun z=>N.readGlobalMeanTensor T z.val) C (G.table pol).operator 0).2))
    (order:ℕ) :
    let table := G.table pol
    let f := table.diagonalIntegrand T C 0
    ∃ fee≥0,∀ v:{s:ℝ // 0<s},(v:ℝ)≤1 →
      ∃ rows : MaterialIntegralRows order v N.domain volume f,rows.price=fee ∧
      ∀ (Z : Set Model),Z⊆N.domain → ∀ tensorFee:ℝ,
        ForcingJet order v N.domain Z (chartTensorField (Lₛ.chart iₛ) T.val) tensorFee →
        ForcingJet order v N.domain Z (N.materialMeanDifference A table T C 0)
          (fee+‖integerFeedbackStressRead N.stress‖*tensorFee) := by
  intro table f
  have data (u:Fin (0+1)) (j:Jₛ) : G.Coefficients j
      ((constructedMeanGrade A (fun z=>N.readGlobalMeanTensor T z.val) C table.operator (0-u.val)).2) := by
    simpa only [Nat.zero_sub] using coeff j
  have purchase (k:ℕ) := G.exists_diagonal_rows pol T C 0 data k
  let mean := fun z : Model => ∫ t, f t z
  have meanSmooth : ContDiffOn ℝ ∞ mean N.domain := by
    apply materialIntegral_smooth N.openDomain
    intro k
    obtain ⟨_,_,pay⟩ := (purchase k).2
    obtain ⟨r,_⟩ := pay ⟨1,one_pos⟩ le_rfl
    exact ⟨r⟩
  obtain ⟨fee,nonneg,pay⟩ := (purchase order).2
  refine ⟨fee,nonneg,?_⟩
  intro v hv
  obtain ⟨rows,hr⟩ := pay v hv
  refine ⟨rows,hr,?_⟩
  intro Z sub tensorFee tensorData
  let read := integerFeedbackStressRead N.stress
  let target := read ∘ chartTensorField (Lₛ.chart iₛ) T.val
  have targetEq : N.gradeTarget T 0=target := by
    change N.gradeTarget T 0=integerFeedbackStressRead N.stress ∘ chartTensorField (Lₛ.chart iₛ) T.val
    rw [←N.readGlobalMeanTensor_eq_fixedStressRead T]
    funext z
    simp [NormalMeanChart.gradeTarget]
  have identity : EqOn (N.materialMeanDifference A table T C 0) (fun z=>mean z-target z) N.domain := by
    intro z hz
    simpa only [targetEq] using table.difference_eq_nativeIntegral volume T C 0 (G.table_native pol)
      (purchase order).1 z hz
  have meanJet : ForcingJet order v N.domain Z mean fee := by
    rw [←hr]
    exact ⟨meanSmooth,meanSmooth.of_le (by simp),rows.weighted.1,
      fun k hk z hz => rows.weighted.2 k hk z (sub hz)⟩
  have calcJet := ForcingJet.sub N.openDomain sub meanJet
    (ForcingJet.linear N.openDomain sub read tensorData)
  exact ForcingJet.congr N.openDomain sub calcJet identity

section GridPart

open GlobalEmbedding.Offline IsManifold Installation.NativeAccelerationJets

variable [DecidableEq «ι»] {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀]
  [FiniteDimensional ℝ S₀]
variable (site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M) (offset : «ι» → CriticalEmbedding.E n)
  (gridWidth : {s:ℝ // 0<s}) (idx : «ι») (cell : Fin n→ℤ)
local notation "chartₚ" => site.chart idx
local notation "gridMaskₚ" => physicalGridMask site.atlas site.center site.scale offset gridWidth idx cell
local notation "gridBodyₚ" => physicalGridSourceBody site.atlas site.center site.scale offset gridWidth idx cell
variable (N : NormalMeanChart S₀ qFrame F (site.chart idx) σN)
  (K : Set (CriticalEmbedding.E n)) (compact : IsCompact K) (inner : K⊆N.domain)
  (part : M→ℝ) (regular : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ part)
  (covered : ∀ z∈N.domain,part ((site.chart idx).symm z)≠0→z∈K)
local notation "bothₚ" => (fun x : M => gridMaskₚ x * part x)
local notation "areaₚ" => ((N.domain∩gridBodyₚ)∩K)
local notation "paidChartₚ" w:arg hw:arg => materialCollarDifferenceChart N K compact inner bothₚ
  ((physicalGridMask_smooth site.atlas site.center site.scale offset gridWidth idx cell).mul regular)
  (nativeChart_mem_maximalAtlas (site.atlas.smoothChart idx) _ _)
  (fun z hz nz => covered z hz (fun null => nz (by simp only [null,mul_zero]))) w hw

/-- On the intersection of the physical cell and the refinement collar the two
cutoffs have separate prices. Outside that intersection the same forcing vanishes
in a neighborhood, so derivatives of the uncut table are needed only inside. -/
theorem material_grid_part_forcing_price (J : ℕ) (v : {s:ℝ // 0<s})
    (small : (gridWidth:ℝ)≤1) (fit : (v:ℝ)≤gridWidth)
    (w : Model→StrongDual ℝ S₀) (Qprice B : ℝ)
    (paidPart : ForcingJet J v N.domain areaₚ (part ∘ ((chartₚ).symm:Model→M)) Qprice)
    (uncut : ForcingJet J v N.domain areaₚ w B) :
    let W : ℝ := carrierObservationCutoffPrice site.atlas J
    let corrected := paidChartₚ w uncut.smooth
    ForcingJet J v N.domain N.domain corrected.forcing ((2:ℝ)^J*((2:ℝ)^J*W*Qprice)*B) := by
  intro W corrected
  have sub : areaₚ⊆N.domain := fun _ h => h.1.1
  have grid := normalMean_physical_mask_jets site offset gridWidth idx cell J v small fit
    N.domain N.openDomain N.inside
  have localGrid : ForcingJet J v N.domain areaₚ
      (gridMaskₚ ∘ ((chartₚ).symm:Model→M)) W :=
    ⟨grid.smooth,grid.budget.1,grid.budget.2.1,fun k hk z hz => grid.budget.2.2 k hk z (sub hz)⟩
  have both : ForcingJet J v N.domain areaₚ (bothₚ ∘ ((chartₚ).symm:Model→M))
      ((2:ℝ)^J*W*Qprice) := ForcingJet.product N.openDomain sub localGrid paidPart
  have restricted : ForcingJet J v N.domain areaₚ corrected.forcing
      ((2:ℝ)^J*((2:ℝ)^J*W*Qprice)*B) :=
    ForcingJet.neg N.openDomain sub (ForcingJet.product N.openDomain sub both uncut)
  refine ⟨corrected.forcingSmooth,corrected.forcingSmooth.of_le (by simp),restricted.budget.2.1,?_⟩
  intro k hk z hz
  by_cases present : z∈areaₚ
  · exact restricted.budget.2.2 k hk z present
  have vanish : corrected.forcing =ᶠ[𝓝 z] (0 : Model→StrongDual ℝ S₀) := by
    by_cases physical : z∈gridBodyₚ
    · have out : z∉K := fun h => present ⟨⟨hz,physical⟩,h⟩
      filter_upwards [N.openDomain.mem_nhds hz,compact.isClosed.isOpen_compl.mem_nhds out] with a ha hK
      have zero : part ((chartₚ).symm a)=0 := by
        by_contra ne
        exact hK (covered a ha ne)
      change -((gridMaskₚ ((chartₚ).symm a)*part ((chartₚ).symm a)) • w a)=0
      rw [zero,mul_zero,zero_smul,neg_zero]
    · filter_upwards [physicalGridMask_native_germ_off site offset gridWidth idx cell
        (N.inside hz) physical] with a zero
      change gridMaskₚ ((chartₚ).symm a)=0 at zero
      change -((gridMaskₚ ((chartₚ).symm a)*part ((chartₚ).symm a)) • w a)=0
      rw [zero,zero_mul,zero_smul,neg_zero]
  rw [(vanish.iteratedFDeriv ℝ k).eq_of_nhds]
  exact ((ForcingJet.zero (n:=n) (V:=StrongDual ℝ S₀) (N:=J) (ell:=v)
    (U:=N.domain) (Z:=N.domain)).budget.2.2 k hk z hz).trans restricted.budget.2.1

/-- Place the one displacement for the actual material table. Its support is
in both physical masks. Each subsequent velocity estimate uses the same field,
native frame and grade, even if the refinement meets only part of the grid cell. -/
theorem placed_grid_part_material_table {Θ₀ : Type*} [MeasurableSpace Θ₀]
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Θ₀) (table : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (scalar : ℝ) (grade : ℕ)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (nonzero : σN≠0)
    (smooth : ContDiffOn ℝ ∞ (N.materialMeanDifference A table T scalar grade) N.domain) :
    let w := N.materialMeanDifference A table T scalar grade
    let corrected := paidChartₚ w smooth
    let cols := fun (j:Fin qFrame) (z:Model) => N.frame z (EuclideanSpace.single j 1)
    let Fc := F ∘ ((chartₚ).symm:Model→M)
    ∃ P : QuarticMeanField n M, tsupport P.field⊆tsupport gridMaskₚ∩tsupport part ∧
      (∀ z∈N.domain,P.field ∘ ((chartₚ).symm:Model→M) =ᶠ[𝓝 z] corrected.position) ∧
      EqOn (integerFeedbackStressRead N.stress ∘ chartTensorField chartₚ
        (linearStrain (I:=IM) σN F P.field))
        (fun z=>-((gridMaskₚ ((chartₚ).symm z)*part ((chartₚ).symm z)) • w z)) N.domain ∧
      ∀ (J:ℕ) (v:{s:ℝ // 0<s}), (gridWidth:ℝ)≤1 → (v:ℝ)≤gridWidth →
      ∀ Qprice B upper lower frame : ℝ,∀ row:Fin qFrame→ℝ,0<lower →
      ForcingJet (J+1) v N.domain areaₚ (part ∘ ((chartₚ).symm:Model→M)) Qprice →
      ForcingJet (J+1) v N.domain areaₚ w B →
      (∀ j, ContDiffOn ℝ ∞ (normalizedNormalShapeRow σN Fc (cols j)) N.domain) →
      (∀ z∈N.domain, normalRowEntryMap σN Fc cols z ∈ FirstJetClass.firstJets upper lower) →
      (∀ j, WeightedJetBound (J+1) v N.domain (normalizedNormalShapeRow σN Fc (cols j)) (row j)) →
      JetBudget (J+1) v N.domain N.domain N.frame frame →
      let W : ℝ := carrierObservationCutoffPrice site.atlas (J+1)
      let rawFee := (2:ℝ)^(J+1)*((2:ℝ)^(J+1)*W*Qprice)*B
      ∃ cost : RealizedNormalMean.SourcePrices corrected J v,
        cost.upper=upper ∧ cost.lower=lower ∧ cost.frame=frame ∧ cost.row=row ∧
        cost.forcing=‖normalMeanStressReader N.stress‖*rawFee ∧
        ForcingJet J v N.domain N.domain (fderiv ℝ (P.field ∘ ((chartₚ).symm:Model→M)))
          (cost.positionPrice corrected/(v:ℝ)) := by
  intro w corrected cols Fc
  have bothReg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ bothₚ := (physicalGridMask_smooth site.atlas site.center site.scale offset gridWidth idx cell).mul regular
  have maxChart := nativeChart_mem_maximalAtlas (site.atlas.smoothChart idx) (site.center idx) site.scale
  have bothCovered (z:Model) (hz:z∈N.domain) (non:bothₚ ((chartₚ).symm z)≠0) : z∈K :=
    covered z hz (fun null => non (by simp only [null,mul_zero]))
  obtain ⟨P,support,germ,strain⟩ := placed_material_table_difference N A table T scalar grade K compact
    inner bothₚ bothReg maxChart bothCovered smoothF nonzero smooth
  have maskSub : tsupport bothₚ⊆tsupport gridMaskₚ∩tsupport part := by
    apply closure_minimal _ ((isClosed_tsupport gridMaskₚ).inter (isClosed_tsupport part))
    intro x hx
    change gridMaskₚ x*part x≠0 at hx
    exact ⟨subset_tsupport gridMaskₚ (fun h => hx (by rw [h,zero_mul])),
      subset_tsupport part (fun h => hx (by rw [h,mul_zero]))⟩
  refine ⟨P,support.trans maskSub,germ,strain,?_⟩
  intro J v small fit Qprice B upper lower frame row lowerPos qjet uncut shape guard rows frameJet W rawFee
  have charge : ForcingJet (J+1) v N.domain N.domain corrected.forcing rawFee :=
    material_grid_part_forcing_price site offset gridWidth idx cell N K compact inner part regular
      covered (J+1) v small fit w Qprice B qjet uncut
  let reader := normalMeanStressReader N.stress
  have read := ForcingJet.neg N.openDomain (Set.Subset.rfl : N.domain⊆N.domain)
    (ForcingJet.linear N.openDomain (Set.Subset.rfl : N.domain⊆N.domain) reader charge)
  let cost : RealizedNormalMean.SourcePrices corrected J v := {
    upper:=upper,lower:=lower,forcing:=‖reader‖*rawFee,frame:=frame,row:=row,positive:=lowerPos,
    shape:=shape,classBound:=guard,rowJets:=rows,forcingJets:=⟨read.budget.2.1,read.budget.2.2⟩,
    frameJets:=frameJet }
  have kills (z:Model) (hz:z∈corrected.domain) (a:S₀) (ha:a∈(corrected.row z).ker) :
      corrected.forcing z a=0 := by
    change -((gridMaskₚ ((chartₚ).symm z)*part ((chartₚ).symm z))*w z a)=0
    rw [show w z a=0 from N.materialMeanDifference_kills_kernel A table T scalar grade z hz a ha,mul_zero,neg_zero]
  exact ⟨cost,rfl,rfl,rfl,rfl,rfl,RealizedNormalMean.placed_native_velocity corrected cost P kills germ⟩

/-- Grade zero of a polarized Gaussian family. The displacement is placed before
the derivative order or observing width is chosen. At each order its native-volume
rows pay the uncut diagonal, with the physical tensor measured only on the common
observation body. Both cutoff prices then enter the same displacement estimate. -/
theorem spatial_grid_part_zero_velocity
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=site) (i:=idx) A Jₛ)
    (pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j))
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (scalar:ℝ)
    (coeff : ∀ j,G.Coefficients j
      ((constructedMeanGrade A (fun z=>N.readGlobalMeanTensor T z.val) scalar (G.table pol).operator 0).2))
    (smoothTensor : ContDiffOn ℝ ∞ (chartTensorField chartₚ T.val) N.domain)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (nonzero : σN≠0) :
    let table := G.table pol
    let w := N.materialMeanDifference A table T scalar 0
    let cols := fun (j:Fin qFrame) (z:Model) => N.frame z (EuclideanSpace.single j 1)
    let Fc := F ∘ ((chartₚ).symm:Model→M)
    ∃ smooth : ContDiffOn ℝ ∞ w N.domain,let corrected := paidChartₚ w smooth
    ∃ P : QuarticMeanField n M, tsupport P.field⊆tsupport gridMaskₚ∩tsupport part ∧
      (∀ z∈N.domain,P.field ∘ ((chartₚ).symm:Model→M) =ᶠ[𝓝 z] corrected.position) ∧
      EqOn (integerFeedbackStressRead N.stress ∘ chartTensorField chartₚ
        (linearStrain (I:=IM) σN F P.field))
        (fun z=>-((gridMaskₚ ((chartₚ).symm z)*part ((chartₚ).symm z)) • w z)) N.domain ∧
      ∀ J:ℕ,∃ diagonalFee≥0,∀ v:{s:ℝ // 0<s},(gridWidth:ℝ)≤1 → (v:ℝ)≤gridWidth →
        ∃ rows : MaterialIntegralRows (J+1) v N.domain volume (table.diagonalIntegrand T scalar 0),
          rows.price=diagonalFee ∧ ∀ Qprice tensorFee upper lower frame : ℝ,∀ row:Fin qFrame→ℝ,0<lower →
          ForcingJet (J+1) v N.domain areaₚ (part ∘ ((chartₚ).symm:Model→M)) Qprice →
          ForcingJet (J+1) v N.domain areaₚ (chartTensorField chartₚ T.val) tensorFee →
          (∀ j,ContDiffOn ℝ ∞ (normalizedNormalShapeRow σN Fc (cols j)) N.domain) →
          (∀ z∈N.domain,normalRowEntryMap σN Fc cols z ∈ FirstJetClass.firstJets upper lower) →
          (∀ j,WeightedJetBound (J+1) v N.domain (normalizedNormalShapeRow σN Fc (cols j)) (row j)) →
          JetBudget (J+1) v N.domain N.domain N.frame frame →
          let B := diagonalFee+‖integerFeedbackStressRead N.stress‖*tensorFee
          let W : ℝ := carrierObservationCutoffPrice site.atlas (J+1)
          let charge := (2:ℝ)^(J+1)*((2:ℝ)^(J+1)*W*Qprice)*B
          ∃ cost : RealizedNormalMean.SourcePrices corrected J v,
            cost.upper=upper ∧ cost.lower=lower ∧ cost.frame=frame ∧ cost.row=row ∧
            cost.forcing=‖normalMeanStressReader N.stress‖*charge ∧
            ForcingJet J v N.domain N.domain (fderiv ℝ (P.field ∘ ((chartₚ).symm:Model→M)))
              (cost.positionPrice corrected/(v:ℝ)) := by
  intro table w cols Fc
  have smooth := (G.exists_zero_difference_price_of_chartTensor pol T scalar coeff 0 smoothTensor).1
  refine ⟨smooth,?_⟩
  intro corrected
  obtain ⟨P,supp,germ,strain,placement⟩ := placed_grid_part_material_table site offset gridWidth idx cell
    N K compact inner part regular covered A table T scalar 0 smoothF nonzero smooth
  refine ⟨P,supp,germ,strain,?_⟩
  intro J
  obtain ⟨fee,nonneg,price⟩ := spatial_uncut_zero_on_subset N A G pol T scalar coeff (J+1)
  refine ⟨fee,nonneg,?_⟩
  intro v small fit
  obtain ⟨rows,same,tableData⟩ := price v (fit.trans small)
  refine ⟨rows,same,?_⟩
  intro Qprice tensorFee upper lower frame row pos qjet raw geometry classBound rowJets frameJets B W charge
  have body : areaₚ⊆N.domain := fun _ hz=>hz.1.1
  exact placement J v small fit Qprice B upper lower frame row pos qjet
    (tableData areaₚ body tensorFee raw) geometry classBound rowJets frameJets

/-- Read the actual square partition in every chart of the physical grid.
After the partition and compact observation bodies are fixed, one scale pays all
refinement derivatives. The physical grid mask keeps its original atlas price at
every admissible grid spacing. The refined masks sum to that same mask in every
derivative order on the solving domain. -/
theorem finite_refined_physical_mask_jets {I : Type*} [Fintype I]
    (P : SmoothPartitionOfUnity I IM M (univ:Set M)) (sourceChart : I→OpenPartialHomeomorph M Model)
    (source : ∀ j,tsupport (P j:M→ℝ)⊆(sourceChart j).source)
    (tested : «ι»→Set Model) (closed : ∀ i,IsCompact (tested i))
    (inTarget : ∀ i,tested i⊆(site.chart i).target) (J:ℕ) :
    let Q := materialSquarePartition P
    ∃ late>0,∀ (i:«ι») (o:«ι»→Model) (b₁:{s:ℝ // 0<s}) (m₁:Fin n→ℤ)
      (v:{s:ℝ // 0<s}),(b₁:ℝ)≤1 → (v:ℝ)≤b₁ → (v:ℝ)≤late →
      ∀ (O Z:Set Model),IsOpen O → O⊆(site.chart i).target → Z⊆O∩tested i →
      let e := site.chart i
      let maskGrid := physicalGridMask site.atlas site.center site.scale o b₁ i m₁
      let cut := maskGrid ∘ (e.symm:Model→M)
      let part := fun j => (Q j:M→ℝ) ∘ (e.symm:Model→M)
      let cellWeight := fun j z => cut z * part j z
      let W : ℝ := carrierObservationCutoffPrice site.atlas J
      (∀ j,ForcingJet J v O Z (part j) 1 ∧ ForcingJet J v O Z (cellWeight j) ((2:ℝ)^J*W)) ∧
      (∀ z,∑ j,cellWeight j z=cut z) ∧
      ∀ k z,z∈O → ∑ j,iteratedFDeriv ℝ k (cellWeight j) z=iteratedFDeriv ℝ k cut z := by
  classical
  intro Q
  have supp (j:I) : tsupport (Q j:M→ℝ)⊆(sourceChart j).source := by
    simpa only [Q,materialSquarePartition_tsupport] using source j
  have atlasChart (i:«ι») : site.chart i∈IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have estimate (i:«ι») : ∃ B>0,∀ (z:Model),z∈tested i → ∀ j:I,∀ k≤J,
      ‖iteratedFDeriv ℝ k ((Q j:M→ℝ) ∘ ((site.chart i).symm:Model→M)) z‖≤B := by
    obtain ⟨back,_,_,_,prices⟩ := material_partition_observer_jets Q sourceChart supp
      (site.chart i) (atlasChart i)
    obtain ⟨B,pos,price⟩ := prices (tested i) (closed i) (inTarget i) J
    exact ⟨B,pos,fun z hz j k hk => by simpa only [back j] using price z hz j k hk⟩
  choose B Bpos price using estimate
  let total := 1+∑ i,B i
  have positive : 0<total := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => (Bpos i).le)
  refine ⟨min 1 (1/total),lt_min zero_lt_one (one_div_pos.mpr positive),?_⟩
  intro i o b₁ m₁ v small fit width O Z op inside testedZ e maskGrid cut part cellWeight W
  have grid := normalMean_physical_mask_jets site o b₁ i m₁ J v small fit O op inside
  have sub : Z⊆O := fun _ hz => (testedZ hz).1
  have gridPrice : ForcingJet J v O Z cut W :=
    ⟨grid.smooth,grid.budget.1,grid.budget.2.1,fun k hk z hz => grid.budget.2.2 k hk z (sub hz)⟩
  have one : (v:ℝ)≤1 := width.trans (min_le_left _ _)
  have vb : (v:ℝ)*total≤1 := (le_div_iff₀ positive).mp (width.trans (min_le_right _ _))
  have btotal : B i≤total := (Finset.single_le_sum (fun j _ => (Bpos j).le) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
  have regularPart (j:I) : ContDiffOn ℝ ∞ (part j) O :=
    (((Q j).contMDiff).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (atlasChart i))).contDiffOn.mono inside
  have partFee (j:I) : ForcingJet J v O Z (part j) 1 := by
    refine ⟨regularPart j,(regularPart j).of_le (by simp),zero_le_one,?_⟩
    intro k hk z hz
    cases k with
    | zero =>
      rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg (Q.nonneg j (e.symm z))]
      exact Q.le_one j (e.symm z)
    | succ l =>
      have power : (v:ℝ)^(l+1)≤(v:ℝ) := by
        simpa only [pow_one] using
          (pow_le_pow_of_le_one v.property.le one (Nat.succ_le_succ (Nat.zero_le l)))
      exact (mul_le_mul power ((price i z (testedZ hz).2 j _ hk).trans btotal)
        (norm_nonneg _) v.property.le).trans vb
  have totalMask (z:Model) : ∑ j,cellWeight j z=cut z := by
    change ∑ j,cut z * Q j (e.symm z)=cut z
    rw [←Finset.mul_sum]
    have unity : ∑ j,Q j (e.symm z)=1 := by
      simpa only [finsum_eq_sum_of_fintype] using Q.sum_eq_one (Set.mem_univ (e.symm z))
    rw [unity,mul_one]
  refine ⟨fun j => ⟨partFee j,?_⟩,totalMask,?_⟩
  · simpa only [mul_one] using (ForcingJet.product op sub gridPrice (partFee j))
  · intro k z hz
    have regs (j:I) (_:j∈(Finset.univ:Finset I)) : ContDiffAt ℝ k (cellWeight j) z :=
      ((grid.smooth.mul (regularPart j)).contDiffAt (op.mem_nhds hz)).of_le (by simp)
    rw [←iteratedFDeriv_fun_sum_apply regs,show (fun y => ∑ j,cellWeight j y)=cut from funext totalMask]


end GridPart

/-- The union uses the physical centers at the given lattice spacing and the
actual supports of all the center masks. It does not depend on the observer. -/
def finiteMaterialLatticeSites {L : Type*} [Fintype L] (χ : L→Model→ℝ)
    (compact : ∀ l,HasCompactSupport (χ l)) (r : {s:ℝ // 0<s}) : Finset (Fin n→ℤ) :=
  Finset.univ.biUnion fun l => physicalLatticeSites (tsupport (χ l)) (compact l) r

@[simp] theorem mem_finiteMaterialLatticeSites {L : Type*} [Fintype L] (χ : L→Model→ℝ)
    (compact : ∀ l,HasCompactSupport (χ l)) (r : {s:ℝ // 0<s}) (m : Fin n→ℤ) :
    m∈finiteMaterialLatticeSites χ compact r ↔ ∃ l,physicalLatticeSite (r:ℝ) m∈tsupport (χ l) := by
  classical
  simp only [finiteMaterialLatticeSites, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact exists_congr fun l => mem_physicalLatticeSites (tsupport (χ l)) (compact l) r m

private theorem lattice_error_on_material_union {L Y : Type*} [Fintype L]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (χ : L→Model→ℝ) (compact : ∀ l,HasCompactSupport (χ l))
    (l : L) (H : Model×Model→Y) (off : ∀ z∉tsupport (χ l),∀ y,H (z,y)=0)
    (r : {s:ℝ // 0<s}) (d : ℝ) :
    physicalLatticeError (finiteMaterialLatticeSites χ compact r) (r:ℝ) d H =
      physicalLatticeError (physicalLatticeSites (tsupport (χ l)) (compact l) r) (r:ℝ) d H := by
  classical
  let S := physicalLatticeSites (tsupport (χ l)) (compact l) r
  let U := finiteMaterialLatticeSites χ compact r
  have sub : S⊆U := fun m hm => (mem_finiteMaterialLatticeSites χ compact r m).2
    ⟨l,(mem_physicalLatticeSites _ _ _ _).1 hm⟩
  funext x
  let f := fun m : Fin n→ℤ => H (physicalLatticeSite (r:ℝ) m,siteOffset d x (physicalLatticeSite (r:ℝ) m))
  have same : ∑ m∈S,f m = ∑ m∈U,f m := by
    apply Finset.sum_subset sub
    intro m _ hm
    exact off _ (fun hz => hm ((mem_physicalLatticeSites _ _ _ _).2 hz)) _
  change (r.val/d)^n • (∑ m∈U,f m) - _ = (r.val/d)^n • (∑ m∈S,f m) - _
  rw [same]

private theorem material_mesh_limit (g J : ℕ) {B d V ε : ℝ}
    (hB : 0<B) (hd : 0<d) (hV : 0≤V) (he : 0<ε) :
    ∃ limit > 0, limit ≤ d ∧ ∀ r, 0 < r → r ≤ limit → ∀ v, 0 ≤ v → v ≤ V → ∀ q ≤ J,
      (v/d)^q*(r/d)^(g+1)*B<ε := by
  let H := (1+V/d)^J*B
  have one : (1:ℝ)≤1+V/d := le_add_of_nonneg_right (div_nonneg hV hd.le)
  have hH : 0<H := mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one one) _) hB
  let t := min 1 (ε/(2*H))
  have ht : 0<t := lt_min zero_lt_one (div_pos he (mul_pos two_pos hH))
  refine ⟨d*t,mul_pos hd ht,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le).trans_eq (mul_one _)
  intro r hr hrt v hv hvV q hq
  have rle : r/d≤t := (div_le_iff₀ hd).2 (by simpa [mul_comm] using hrt)
  have r1 := rle.trans (min_le_left _ _)
  have rn := div_nonneg hr.le hd.le
  have power : (r/d)^(g+1)≤r/d := by
    rw [pow_succ]
    exact mul_le_of_le_one_left rn (pow_le_one₀ rn r1)
  have vb : v/d≤1+V/d := (div_le_div_of_nonneg_right hvV hd.le).trans (by linarith)
  have vp : (v/d)^q≤(1+V/d)^J :=
    (pow_le_pow_left₀ (div_nonneg hv hd.le) vb q).trans (pow_le_pow_right₀ one hq)
  calc
    _ = (r/d)^(g+1)*((v/d)^q*B) := by ring
    _ ≤ (r/d)*H := mul_le_mul power (mul_le_mul_of_nonneg_right vp hB.le)
      (mul_nonneg (pow_nonneg (div_nonneg hv hd.le) _) hB.le) rn
    _ ≤ (ε/(2*H))*H := mul_le_mul_of_nonneg_right (rle.trans (min_le_right _ _)) hH.le
    _ = ε/2 := by field_simp [hH.ne']
    _ < ε := by linarith

/-- The whole covector error is smooth for the specified finite set of physical sites.
Both the original center integral and the finite sum differentiate at fixed sites. -/
theorem material_lattice_error_smooth {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (N : NormalMeanChart S₀ qFrame F (Lₛ.chart iₛ) σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=Lₛ) (i:=iₛ) A Jₛ)
    (pol : ∀ a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (a : Jₛ) (t : MeanIntensityField A) (E₀ : G.Coefficients a t) (j : ℕ)
    (χ : Model→ℝ) (reg : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ⊆N.domain) (grid : Finset (Fin n→ℤ)) (r d : ℝ) :
    ContDiff ℝ ∞ (physicalLatticeError grid r d (G.windowedOriginalTensor pol a t j χ)) := by
  let H := fun p : Model×Model => G.windowedOriginalTensor pol a t j χ (p.1,siteOffset d p.2 p.1)
  obtain ⟨sj,off,_⟩ := G.exists_windowedOriginalTensor_mixed_rows pol a t E₀ j 0 χ reg compact inside
  have sh : ContDiff ℝ ∞ H := sj.comp
    (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_fst).const_smul d⁻¹))
  have integralSmooth := (compact_center_integral_jet (tsupport χ) compact
    H sh (fun z hz y => off z hz _)).1
  have sumSmooth : ContDiff ℝ ∞ (fun z => ∑ m∈grid,H (physicalLatticeSite r m,z)) :=
    ContDiff.sum fun _ _ => sh.comp (contDiff_const.prodMk contDiff_id)
  exact (sumSmooth.const_smul ((r/d)^n)).sub (integralSmooth.const_smul ((d^n)⁻¹))

/-- All terms of a finite selection of stages and labels use one union of
original spatial sites. Their complete covector errors are summable with a
common mixed-order price, fixed before the lattice, packet and observing
widths. Any prescribed mesh below the returned cutoff attains the tolerance. -/
theorem finite_material_lattice_window {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {L : Type*} [Fintype L]
    (N : NormalMeanChart S₀ qFrame F (Lₛ.chart iₛ) σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=Lₛ) (i:=iₛ) A Jₛ)
    (pol : ∀ a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (label : L→Jₛ) (stage : L→MeanIntensityField A) (grade : L→ℕ)
    (coeff : ∀ l,G.Coefficients (label l) (stage l))
    (χ : L→Model→ℝ) (reg : ∀ l,ContDiff ℝ ∞ (χ l))
    (compact : ∀ l,HasCompactSupport (χ l)) (inside : ∀ l,tsupport (χ l)⊆N.domain)
    (g J : ℕ) :
    let row := fun l => G.windowedOriginalTensor pol (label l) (stage l) (grade l) (χ l)
    let err := fun (r d : {s:ℝ // 0<s}) l =>
      physicalLatticeError (finiteMaterialLatticeSites χ compact r) (r:ℝ) (d:ℝ) (row l)
    let read := fun r d (v:ℝ) (q:ℕ) (x:Model) => ∑ l:L,v^q*‖iteratedFDeriv ℝ q (err r d l) x‖
    ∃ B>0,(∀ r d : {s:ℝ // 0<s},(r:ℝ)≤(d:ℝ)→(d:ℝ)≤1→∀ v:ℝ,0≤v→∀ q≤J,∀ x,
      read r d v q x≤(v/(d:ℝ))^q*((r:ℝ)/(d:ℝ))^(g+1)*B) ∧
      (∀ r d : {s:ℝ // 0<s},∀ v:ℝ,0≤v→∀ q x,
        v^q*‖iteratedFDeriv ℝ q (fun z => ∑ l:L,err r d l z) x‖≤read r d v q x) ∧
      ∀ d : {s:ℝ // 0<s},(d:ℝ)≤1→∀ V:ℝ,0≤V→∀ ε>0,∃ limit>0,limit≤(d:ℝ) ∧
        ∀ r : {s:ℝ // 0<s},(r:ℝ)≤limit→∀ v:ℝ,0≤v→v≤V→∀ q≤J,∀ x,read r d v q x<ε := by
  classical
  intro row err read
  obtain ⟨C,hC,buy⟩ := G.exists_original_tensor_lattice_error pol (g+1) J
  choose c hc M₁ hM₁ paid using fun l => buy (label l) (stage l) (coeff l) (grade l)
    (χ l) (reg l) (compact l) (inside l)
  let fee := fun l => C*((g+1+n+1+1:ℕ):ℝ)*
    (M₁ l*∫ y:Model,Real.exp (-(c l)*‖y‖^2))
  let B := (∑ l:L,|fee l|)+1
  have hB : 0<B := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  have bound (r d : {s:ℝ // 0<s}) (rd : (r:ℝ)≤(d:ℝ)) (d1 : (d:ℝ)≤1)
      (v : ℝ) (hv : 0≤v) (q : ℕ) (hq : q≤J) (x : Model) :
      read r d v q x≤(v/(d:ℝ))^q*((r:ℝ)/(d:ℝ))^(g+1)*B := by
    let factor := (v/(d:ℝ))^q*((r:ℝ)/(d:ℝ))^(g+1)
    have fnn : 0≤factor := mul_nonneg (pow_nonneg (div_nonneg hv d.property.le) _)
      (pow_nonneg (div_nonneg r.property.le d.property.le) _)
    have term (l : L) : v^q*‖iteratedFDeriv ℝ q (err r d l) x‖ ≤ factor*|fee l| := by
      have same := lattice_error_on_material_union χ compact l (row l)
        (fun z hz y => by simp [row,SpatialGaussianFamily.windowedOriginalTensor,image_eq_zero_of_notMem_tsupport hz])
        r (d:ℝ)
      change v^q*‖iteratedFDeriv ℝ q
          (physicalLatticeError (finiteMaterialLatticeSites χ compact r) (r:ℝ) (d:ℝ) (row l)) x‖ ≤ _
      rw [same]
      calc
        _ ≤ _ := paid l r d rd d1 v hv q hq x
        _ = factor*fee l := by dsimp [factor,fee]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) fnn
    calc
      _ ≤ ∑ l:L,factor*|fee l| := Finset.sum_le_sum fun l _ => term l
      _ = factor*(∑ l:L,|fee l|) := by rw [Finset.mul_sum]
      _ ≤ factor*B := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) fnn
  have combined (r d : {s:ℝ // 0<s}) (v : ℝ) (hv : 0≤v) (q : ℕ) (x : Model) :
      v^q*‖iteratedFDeriv ℝ q (fun z => ∑ l:L,err r d l z) x‖ ≤ read r d v q x := by
    have smoothTerm (l : L) : ContDiff ℝ ∞ (err r d l) :=
      material_lattice_error_smooth N A G pol (label l) (stage l) (coeff l) (grade l)
        (χ l) (reg l) (compact l) (inside l) (finiteMaterialLatticeSites χ compact r) (r:ℝ) (d:ℝ)
    rw [iteratedFDeriv_fun_sum_apply (fun l _ => (smoothTerm l).contDiffAt.of_le (by simp))]
    calc
      _ ≤ v^q*(∑ l:L,‖iteratedFDeriv ℝ q (err r d l) x‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hv _)
      _ = read r d v q x := by dsimp only [read]; rw [Finset.mul_sum]
  refine ⟨B,hB,bound,combined,?_⟩
  intro d hd V hV ε he
  obtain ⟨limit,pos,le,small⟩ := material_mesh_limit g J hB d.property hV he
  refine ⟨limit,pos,le,?_⟩
  intro r hr v hv hV' q hq x
  exact (bound r d (hr.trans le) hd v hv q hq x).trans_lt (small (r:ℝ) r.property hr v hv hV' q hq)


/-- Pull back a complete error covector along an actual coordinate change. The
compact price contains its derivatives through order J and the derivatives of
the two-slot stress transformation, hence the derivatives of the Jacobian
through order J. It is fixed before the error field is chosen. -/
theorem compact_material_observer_error_price {S₀ : Type*} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (own obs : OpenPartialHomeomorph M Model)
    (he : own∈IsManifold.maximalAtlas IM ∞ M) (ho : obs∈IsManifold.maximalAtlas IM ∞ M)
    (jOwn jObs : S₀≃ₗ[ℝ] SymmetricSquare Model) (K : Set Model) (compact : IsCompact K)
    (overlap : ∀ x∈K,x∈obs.target ∧ obs.symm x∈own.source) (J : ℕ) :
    let R := (own:M→Model) ∘ (obs.symm:Model→M)
    let back := fun z => meanObserverStressMap jObs jOwn (fderiv ℝ R z)
    ∃ C>0,∀ h : Model→StrongDual ℝ S₀,ContDiff ℝ ∞ h → ∀ q≤J,∀ x∈K,∀ b≥0,
      (∀ i≤q,‖iteratedFDeriv ℝ i h (R x)‖≤b) →
      ‖iteratedFDeriv ℝ q (fun z => (h (R z)).comp (back z)) x‖≤C*b := by
  classical
  intro R back
  let U := obs.target ∩ (obs.symm:Model→M) ⁻¹' own.source
  have oU : IsOpen U := obs.symm.continuousOn.isOpen_inter_preimage obs.open_target own.open_source
  have KU : K⊆U := fun x hx => overlap x hx
  have sr : ContDiffOn ℝ ∞ R U := by
    intro x hx
    exact (((contMDiffAt_of_mem_maximalAtlas he hx.2).comp x
      (contMDiffAt_symm_of_mem_maximalAtlas ho hx.1)).contDiffAt).contDiffWithinAt
  have sq := (smooth_symmetric_square_transport (E:=Model) (F:=Model) (n:=∞)).comp_contDiffOn
    (sr.fderiv_of_isOpen oU (m:=∞) (by simp))
  have sb : ContDiffOn ℝ ∞ back U := by
    change ContDiffOn ℝ ∞ (fun x => jOwn.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((symmetricSquareMapL (fderiv ℝ R x)).comp jObs.toContinuousLinearEquiv.toContinuousLinearMap)) U
    exact contDiffOn_const.clm_comp (sq.clm_comp contDiffOn_const)
  obtain ⟨C₁,c₁,base⟩ := compactChartFiniteOrders (I:=Unit) J (fun _=>R) (fun _=>K)
    (fun _=>U) (fun _=>compact) (fun _=>oU) (fun _=>KU) (fun _=>sr.of_le (by simp))
  obtain ⟨C₂,c₂,hback⟩ := compactChartFiniteOrders (I:=Unit) J (fun _=>back) (fun _=>K)
    (fun _=>U) (fun _=>compact) (fun _=>oU) (fun _=>KU) (fun _=>sb.of_le (by simp))
  let T := max 1 (((J+1:ℕ):ℝ)*C₁)
  have scale (x:Model) (hx:x∈K) : spatialRowJetScale R x J≤T := by
    apply max_le (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ ∑ _i∈Finset.range (J+1),C₁ :=
        Finset.sum_le_sum fun i hi => base () i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x hx
      _ = _ := by simp [nsmul_eq_mul]
  letI : NormedAddCommGroup (S₀ →L[ℝ] S₀) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup ((S₀ →L[ℝ] S₀) →L[ℝ] S₀ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup ((S₀ →L[ℝ] ℝ) →L[ℝ] (S₀ →L[ℝ] S₀) →L[ℝ] S₀ →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let lift := ContinuousLinearMap.compL ℝ S₀ S₀ ℝ
  let cost := fun q : ℕ => ∑ i∈Finset.range (q+1),(q.choose i:ℝ)*
    ((i.factorial:ℝ)*‖lift‖*T^i)*C₂
  have nn (q : ℕ) : 0≤cost q := by
    have tnn : 0≤T := zero_le_one.trans (le_max_left _ _)
    exact Finset.sum_nonneg fun i _ => by dsimp only; positivity
  let C := (∑ i∈Finset.range (J+1),cost i)+1
  have cpos : 0<C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _=>nn i) zero_lt_one
  refine ⟨C,cpos,?_⟩
  intro h sh q hq x hx b hb jets
  let H := lift ∘ h
  have sH : ContDiff ℝ ∞ H := lift.contDiff.comp sh
  have fixed (i : ℕ) (hi : i≤q) : ‖iteratedFDeriv ℝ i H (R x)‖≤‖lift‖*b :=
    (lift.norm_iteratedFDeriv_comp_left (sh.contDiffAt (x:=R x)) (by simp : (i:ℕ∞ω)≤∞)).trans
      (mul_le_mul_of_nonneg_left (jets i hi) (norm_nonneg _))
  have composed (i : ℕ) (hi : i≤q) :
      ‖iteratedFDeriv ℝ i (H ∘ R) x‖≤((i.factorial:ℝ)*‖lift‖*T^i)*b := by
    have bound := spatial_operator_comp_price R H oU isOpen_univ sr sH.contDiffOn x (KU hx)
      (mem_univ _) J i (hi.trans hq) (‖lift‖*b) (fun j hj => fixed j (hj.trans hi))
    apply bound.trans
    have nonneg : 0≤spatialRowJetScale R x J := zero_le_one.trans (le_max_left _ _)
    calc
      _ ≤ (i.factorial:ℝ)*(‖lift‖*b)*T^i := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ nonneg (scale x hx) _) (by positivity)
      _ = _ := by ring
  have prod := norm_iteratedFDerivWithin_clm_apply (sH.comp_contDiffOn sr) sb oU.uniqueDiffOn (KU hx)
    (by simp : (q:ℕ∞ω)≤∞)
  rw [iteratedFDerivWithin_of_isOpen q oU (KU hx)] at prod
  change ‖iteratedFDeriv ℝ q (fun z => (H (R z)) (back z)) x‖≤C*b
  apply prod.trans
  calc
    _ ≤ ∑ i∈Finset.range (q+1),((q.choose i:ℝ)*((i.factorial:ℝ)*‖lift‖*T^i)*C₂)*b := by
      apply Finset.sum_le_sum
      intro i hi
      have iq := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_of_isOpen i oU (KU hx),
        iteratedFDerivWithin_of_isOpen (q-i) oU (KU hx)]
      calc
        _ ≤ ((q.choose i:ℝ)*(((i.factorial:ℝ)*‖lift‖*T^i)*b))*C₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (composed i iq) (by positivity))
            (hback () (q-i) ((Nat.sub_le q i).trans hq) x hx) (norm_nonneg _)
            (mul_nonneg (by positivity) ((norm_nonneg _).trans (composed i iq)))
        _ = _ := by ring
    _ = cost q*b := by dsimp only [cost]; rw [Finset.sum_mul]
    _ ≤ C*b := mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (fun i (_:i∈Finset.range (J+1))=>nn i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))).trans (le_add_of_nonneg_right zero_le_one)) hb

private theorem weighted_material_sum_jet {L Y : Type*} [Fintype L]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : L→Model→Y) (reg : ∀ l,ContDiff ℝ ∞ (H l))
    (gain : L→ℝ) (cap : ∀ l,‖gain l‖≤1) (q : ℕ) (x : Model) :
    ‖iteratedFDeriv ℝ q (fun z => ∑ l:L,gain l • H l z) x‖ ≤
      ∑ l:L,‖iteratedFDeriv ℝ q (H l) x‖ := by
  classical
  rw [iteratedFDeriv_fun_sum_apply (fun l _ =>
    ((reg l).const_smul (gain l)).contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro l _
  rw [iteratedFDeriv_const_smul_apply' (a:=gain l) ((reg l).contDiffAt.of_le (by simp)),norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (cap l)

/-- Spatially constant coefficients may be set after the mesh is chosen. This keeps
all signed stage combinations with coefficient norm at most one on the same sites,
including powers of the positive packet width in the unit interval. -/
theorem finite_material_weighted_observer_lattice_window {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {L : Type*} [Fintype L]
    (N : NormalMeanChart S₀ qFrame F (Lₛ.chart iₛ) σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=Lₛ) (i:=iₛ) A Jₛ)
    (pol : ∀ a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (label : L→Jₛ) (stage : L→MeanIntensityField A) (grade : L→ℕ)
    (coeff : ∀ l,G.Coefficients (label l) (stage l))
    (χ : L→Model→ℝ) (reg : ∀ l,ContDiff ℝ ∞ (χ l))
    (compact : ∀ l,HasCompactSupport (χ l)) (inside : ∀ l,tsupport (χ l)⊆N.domain)
    (g J : ℕ) (obs : OpenPartialHomeomorph M Model)
    (he : Lₛ.chart iₛ∈IsManifold.maximalAtlas IM ∞ M)
    (ho : obs∈IsManifold.maximalAtlas IM ∞ M) (jObs : S₀≃ₗ[ℝ] SymmetricSquare Model)
    (K : Set Model) (compactK : IsCompact K)
    (overlap : ∀ x∈K,x∈obs.target ∧ obs.symm x∈(Lₛ.chart iₛ).source) :
    let R := (Lₛ.chart iₛ:M→Model) ∘ (obs.symm:Model→M)
    let back := fun z => meanObserverStressMap jObs N.stress (fderiv ℝ R z)
    let row := fun l => G.windowedOriginalTensor pol (label l) (stage l) (grade l) (χ l)
    let own := fun (gain : L→ℝ) (r d : {s:ℝ // 0<s}) x =>
      ∑ l:L,gain l • physicalLatticeError (finiteMaterialLatticeSites χ compact r) (r:ℝ) (d:ℝ) (row l) x
    let actual := fun gain r d z => (own gain r d (R z)).comp (back z)
    ∃ B>0,(∀ gain r d z (u w : Model),
      actual gain r d z (jObs.symm (symmetricSquareProduct Model u w)) =
        own gain r d (R z) (N.stress.symm (symmetricSquareProduct Model (fderiv ℝ R z u) (fderiv ℝ R z w)))) ∧
      (∀ gain:L→ℝ,(∀ l,‖gain l‖≤1) → ∀ r d : {s:ℝ // 0<s},(r:ℝ)≤(d:ℝ)→(d:ℝ)≤1→∀ v:ℝ,0≤v→∀ q≤J,∀ x∈K,
      v^q*‖iteratedFDeriv ℝ q (actual gain r d) x‖≤(v/(d:ℝ))^q*((r:ℝ)/(d:ℝ))^(g+1)*B) ∧
      ∀ d : {s:ℝ // 0<s},(d:ℝ)≤1→∀ V:ℝ,0≤V→∀ ε>0,∃ limit>0,limit≤(d:ℝ) ∧
        ∀ r : {s:ℝ // 0<s},(r:ℝ)≤limit→∀ gain:L→ℝ,(∀ l,‖gain l‖≤1) → ∀ v:ℝ,0≤v→v≤V→∀ q≤J,∀ x∈K,
          v^q*‖iteratedFDeriv ℝ q (actual gain r d) x‖<ε := by
  classical
  intro R back row own actual
  obtain ⟨C,cpos,price⟩ := compact_material_observer_error_price
    (Lₛ.chart iₛ) obs he ho N.stress jObs K compactK overlap J
  obtain ⟨D₀,dpos,each,_,_⟩ := finite_material_lattice_window N A G pol label stage grade
    coeff χ reg compact inside g J
  let B := C*D₀
  have bpos : 0<B := mul_pos cpos dpos
  have bound (gain : L→ℝ) (hgain : ∀ l,‖gain l‖≤1) (r d : {s:ℝ // 0<s}) (rd : (r:ℝ)≤(d:ℝ)) (d1 : (d:ℝ)≤1)
      (v : ℝ) (hv : 0≤v) (q : ℕ) (hq : q≤J) (x : Model) (hx : x∈K) :
      v^q*‖iteratedFDeriv ℝ q (actual gain r d) x‖ ≤ (v/(d:ℝ))^q*((r:ℝ)/(d:ℝ))^(g+1)*B := by
    let b := (1/(d:ℝ))^q*((r:ℝ)/(d:ℝ))^(g+1)*D₀
    have bn : 0≤b := mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg zero_le_one d.property.le) _)
      (pow_nonneg (div_nonneg r.property.le d.property.le) _)) dpos.le
    let H := fun l => physicalLatticeError (finiteMaterialLatticeSites χ compact r) (r:ℝ) (d:ℝ) (row l)
    have sh₀ (l : L) : ContDiff ℝ ∞ (H l) := material_lattice_error_smooth N A G pol
      (label l) (stage l) (coeff l) (grade l) (χ l) (reg l) (compact l) (inside l)
      (finiteMaterialLatticeSites χ compact r) (r:ℝ) (d:ℝ)
    have sh : ContDiff ℝ ∞ (own gain r d) :=
      ContDiff.sum fun l _ => (sh₀ l).const_smul (gain l)
    have src (i : ℕ) (hi : i≤q) : ‖iteratedFDeriv ℝ i (own gain r d) (R x)‖≤b := by
      have point := each r d rd d1 1 zero_le_one i (hi.trans hq) (R x)
      simp only [one_pow,one_mul] at point
      apply (weighted_material_sum_jet H sh₀ gain hgain i (R x)).trans
      apply point.trans
      have scale : (1:ℝ)≤1/(d:ℝ) := (le_div_iff₀ d.property).2 (by simpa only [one_mul] using d1)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ scale hi)
        (pow_nonneg (div_nonneg r.property.le d.property.le) _)) dpos.le
    have obsBound := price (own gain r d) sh q hq x hx b bn src
    calc
      _ ≤ v^q*(C*b) := mul_le_mul_of_nonneg_left obsBound (pow_nonneg hv _)
      _ = _ := by dsimp only [B,b]; rw [div_eq_mul_inv v,one_div,mul_pow]; ring
  refine ⟨B,bpos,?_,bound,?_⟩
  · intro gain r d z u w
    exact congrArg (own gain r d (R z)) (mean_observer_stress_product jObs N.stress (fderiv ℝ R z) u w)
  intro d d1 V hV ε heps
  obtain ⟨limit,pos,le,small⟩ := material_mesh_limit g J bpos d.property hV heps
  refine ⟨limit,pos,le,?_⟩
  intro r hr gain hgain v hv hvV q hq x hx
  exact (bound gain hgain r d (hr.trans le) d1 v hv q hq x hx).trans_lt (small _ r.property hr v hv hvV q hq)


/-- The same finite lattice approximates the entire material tensor in another chart.
The coordinate cost is uniform on its actual compact overlap and is bought before
any lattice spacing. No identification of the two chart Jacobians is assumed. -/
theorem finite_material_observer_lattice_window {S₀ : Type} [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] {L : Type*} [Fintype L]
    (N : NormalMeanChart S₀ qFrame F (Lₛ.chart iₛ) σN)
    (A : (z:N.domain)→PhysicalMeanCover N z.val z.property Kθ)
    (G : SpatialGaussianFamily (site:=Lₛ) (i:=iₛ) A Jₛ)
    (pol : ∀ a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (label : L→Jₛ) (stage : L→MeanIntensityField A) (grade : L→ℕ)
    (coeff : ∀ l,G.Coefficients (label l) (stage l))
    (χ : L→Model→ℝ) (reg : ∀ l,ContDiff ℝ ∞ (χ l))
    (compact : ∀ l,HasCompactSupport (χ l)) (inside : ∀ l,tsupport (χ l)⊆N.domain)
    (g J : ℕ) (obs : OpenPartialHomeomorph M Model)
    (he : Lₛ.chart iₛ∈IsManifold.maximalAtlas IM ∞ M)
    (ho : obs∈IsManifold.maximalAtlas IM ∞ M) (jObs : S₀≃ₗ[ℝ] SymmetricSquare Model)
    (K : Set Model) (compactK : IsCompact K)
    (overlap : ∀ x∈K,x∈obs.target ∧ obs.symm x∈(Lₛ.chart iₛ).source) :
    let R := (Lₛ.chart iₛ:M→Model) ∘ (obs.symm:Model→M)
    let back := fun z => meanObserverStressMap jObs N.stress (fderiv ℝ R z)
    let row := fun l => G.windowedOriginalTensor pol (label l) (stage l) (grade l) (χ l)
    let own := fun (r d : {s:ℝ // 0<s}) x =>
      ∑ l:L,physicalLatticeError (finiteMaterialLatticeSites χ compact r) (r:ℝ) (d:ℝ) (row l) x
    let actual := fun r d z => (own r d (R z)).comp (back z)
    ∃ B>0,(∀ r d z (u w : Model),
      actual r d z (jObs.symm (symmetricSquareProduct Model u w)) =
        own r d (R z) (N.stress.symm (symmetricSquareProduct Model (fderiv ℝ R z u) (fderiv ℝ R z w)))) ∧
      (∀ r d : {s:ℝ // 0<s},(r:ℝ)≤(d:ℝ)→(d:ℝ)≤1→∀ v:ℝ,0≤v→∀ q≤J,∀ x∈K,
      v^q*‖iteratedFDeriv ℝ q (actual r d) x‖≤(v/(d:ℝ))^q*((r:ℝ)/(d:ℝ))^(g+1)*B) ∧
      ∀ d : {s:ℝ // 0<s},(d:ℝ)≤1→∀ V:ℝ,0≤V→∀ ε>0,∃ limit>0,limit≤(d:ℝ) ∧
        ∀ r : {s:ℝ // 0<s},(r:ℝ)≤limit→∀ v:ℝ,0≤v→v≤V→∀ q≤J,∀ x∈K,
          v^q*‖iteratedFDeriv ℝ q (actual r d) x‖<ε := by
  classical
  intro R back row own actual
  obtain ⟨B,positive,value,price,select⟩ := finite_material_weighted_observer_lattice_window
    N A G pol label stage grade coeff χ reg compact inside g J obs he ho jObs K compactK overlap
  let gain : L→ℝ := fun _ => 1
  have cap (l:L) : ‖gain l‖≤1 := by simp [gain]
  refine ⟨B,positive,?_,?_,?_⟩
  · intro r d z u w
    simpa only [gain,one_smul] using value gain r d z u w
  · intro r d rd d1 v hv q hq x hx
    simpa only [gain,one_smul] using price gain cap r d rd d1 v hv q hq x hx
  · intro d d1 V hV ε heps
    obtain ⟨limit,pos,le,all⟩ := select d d1 V hV ε heps
    refine ⟨limit,pos,le,?_⟩
    intro r hr v hv hvV q hq x hx
    simpa only [gain,one_smul] using all r hr gain cap v hv hvV q hq x hx


end PlacedSpatialTable


#print axioms native_weight_image_support
#print axioms placed_material_table_zero
#print axioms placed_material_table_succ
#print axioms finite_placed_tensor_read
#print axioms finite_placed_material_table_zero
#print axioms material_grid_part_forcing_price
#print axioms placed_grid_part_material_table
#print axioms spatial_grid_part_zero_velocity
#print axioms finite_refined_physical_mask_jets
#print axioms finite_material_lattice_window
#print axioms compact_material_observer_error_price
#print axioms finite_material_weighted_observer_lattice_window
#print axioms finite_material_observer_lattice_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
