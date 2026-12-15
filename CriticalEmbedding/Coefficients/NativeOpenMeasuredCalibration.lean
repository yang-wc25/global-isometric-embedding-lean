import CriticalEmbedding.Coefficients.NativeRegisteredCalibration
import CriticalEmbedding.Stress.KernelSurjectivityPersistence
import CriticalEmbedding.SignedPencils.P04.PhysicalShapePhaseWindow

/-!
# Affine measured rows on an open physical domain

The output change has the measured value and full first derivative at
the same point. The normal chart is built on the given open domain
intersected with the full-rank locus of that calibrated row. Its
adjoint frame and its compactly supported forcing use the same row.
-/

noncomputable section

open Set Function Filter Bundle Manifold IsManifold Matrix Module
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Endpoint CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.FirstJetClass
open Installation.PolarGap GlobalEmbedding.NormalPolar CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils.P04

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem mean_first_order_extension {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X→Y) (y : X) (reg : DifferentiableAt ℝ f y) :
    let jet := fun z : X => f y + fderiv ℝ f y (z-y)
    ContDiff ℝ ∞ jet ∧ jet y = f y ∧ HasFDerivAt jet (fderiv ℝ f y) y := by
  intro jet
  have diff : HasFDerivAt (fun z : X => z-y) (ContinuousLinearMap.id ℝ X) y := (hasFDerivAt_id y).sub_const y
  have derivative := (fderiv ℝ f y).hasFDerivAt.comp y diff
  refine ⟨contDiff_const.add ((fderiv ℝ f y).contDiff.comp (contDiff_id.sub contDiff_const)),?_,?_⟩
  · simp only [jet,sub_self,map_zero,add_zero]
  · simpa only [jet,Function.comp_def,ContinuousLinearMap.comp_id] using derivative.const_add (f y)

/-- Choose a smooth output change with the value and full first derivative of
the measured rows. All factors are computed from the given physical row at
the same point, including its variation transverse to the kernel. -/
theorem smooth_measured_row_calibration_affine {X E₀ Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (metric : E₀≃L[ℝ] StrongDual ℝ E₀) (positive : ∀ q:E₀,q≠0→0<metric q q)
    (ref measured : X→E₀→L[ℝ] Y) (y : X)
    (smooth : ContDiffAt ℝ ∞ ref y) (onto : Surjective (ref y))
    (reg : DifferentiableAt ℝ measured y) (base : ref y=measured y)
    (kernel : ∀ᶠ z in 𝓝 y,(ref z).ker≤(measured z).ker) :
    ∃ change : X→Y→L[ℝ] Y,ContDiff ℝ ∞ change ∧ change y=ContinuousLinearMap.id ℝ Y ∧
      (change y).comp (ref y)=measured y ∧
      fderiv ℝ (fun z => (change z).comp (ref z)) y=fderiv ℝ measured y ∧
      ∃ L : X→L[ℝ](Y→L[ℝ]Y),change=fun z=>ContinuousLinearMap.id ℝ Y+L (z-y) := by
  let R (z : X) := metricRowRightInverse metric (ref z)
  let T (z : X) := (measured z).comp (R z)
  have hs := (metricRowRightInverse_smooth metric positive (ref y) onto).comp y smooth
  have hR : DifferentiableAt ℝ R y := hs.differentiableAt (by simp)
  have hT : DifferentiableAt ℝ T y := reg.clm_comp hR
  have surj : ∀ᶠ z in 𝓝 y,Surjective (ref z) :=
    smooth.continuousAt.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds onto)
  have eq : (fun z => (T z).comp (ref z)) =ᶠ[𝓝 y] measured := by
    filter_upwards [surj,kernel] with z h k
    have right := metricRowRightInverse_rightInverse metric positive (ref z) h
    apply ContinuousLinearMap.ext
    intro q
    have mem : q-R z (ref z q)∈(ref z).ker := by
      change ref z (q-R z (ref z q))=0
      rw [map_sub,right,sub_self]
    have zero := k mem
    change measured z (q-R z (ref z q))=0 at zero
    exact (sub_eq_zero.mp ((map_sub (measured z) q _).symm.trans zero)).symm
  let change (z : X) := T y+fderiv ℝ T y (z-y)
  obtain ⟨hc,hval,hd⟩ := mean_first_order_extension T y hT
  have same : T y=ContinuousLinearMap.id ℝ Y := by
    apply ContinuousLinearMap.ext
    intro w
    change measured y (R y w)=w
    rw [←base]
    exact metricRowRightInverse_rightInverse metric positive (ref y) onto w
  have href := (smooth.differentiableAt (by simp)).hasFDerivAt
  have hd₁ := hd.clm_comp href
  have hd₂ := hT.hasFDerivAt.clm_comp href
  refine ⟨change,hc,hval.trans same,?_,?_,fderiv ℝ T y,?_⟩
  · exact (congrArg (fun h : Y→L[ℝ] Y => h.comp (ref y)) hval).trans eq.eq_of_nhds
  · calc
      fderiv ℝ (fun z => (change z).comp (ref z)) y
          = fderiv ℝ (fun z => (T z).comp (ref z)) y := by
            rw [hd₁.fderiv,hd₂.fderiv,hval]
      _ = fderiv ℝ measured y := eq.fderiv_eq

  · funext z
    change T y+fderiv ℝ T y (z-y)=_
    rw [same]

theorem smooth_measured_row_calibration {X E₀ Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (metric : E₀≃L[ℝ] StrongDual ℝ E₀) (positive : ∀ q:E₀,q≠0→0<metric q q)
    (ref measured : X→E₀→L[ℝ] Y) (y : X)
    (smooth : ContDiffAt ℝ ∞ ref y) (onto : Surjective (ref y))
    (reg : DifferentiableAt ℝ measured y) (base : ref y=measured y)
    (kernel : ∀ᶠ z in 𝓝 y,(ref z).ker≤(measured z).ker) :
    ∃ change : X→Y→L[ℝ] Y,ContDiff ℝ ∞ change ∧ change y=ContinuousLinearMap.id ℝ Y ∧
      (change y).comp (ref y)=measured y ∧
      fderiv ℝ (fun z => (change z).comp (ref z)) y=fderiv ℝ measured y := by
  obtain ⟨change,sm,self,base',jets,_⟩ := smooth_measured_row_calibration_affine metric positive
    ref measured y smooth onto reg base kernel
  exact ⟨change,sm,self,base',jets⟩

variable {n qFrame : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

variable (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

/-- Calibrate on the supplied open set only. The same physical frame
supplies the kernel inclusion, and a bump inside the full-rank locus
keeps the forcing unchanged near the chosen center. -/
theorem registered_normal_chart_on_open
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ q:Fibre,q≠0→0<metric q q)
    (F : M→Target) (e : OpenPartialHomeomorph M Model)
    (σ : ℝ) (O : Set Model) (opened : IsOpen O) (inside : O⊆e.target)
    (y : Model) (hy : y∈O) (dim : finrank ℝ Target=finrank ℝ Model+finrank ℝ ObsOut)
    (hF : ContDiffOn ℝ ∞ (F ∘ (e.symm : Model→M)) O)
    (imm : ∀ z∈O,Injective (fderiv ℝ (F ∘ (e.symm : Model→M)) z))
    (actual : Model→ObsOut→L[ℝ] Target) (measured : Model→Fibre→L[ℝ] ObsOut)
    (normal : ∀ z∈O,∀ v,actual z v∈firstJetNormal (fderiv ℝ (F ∘ (e.symm : Model→M)) z))
    (reading : ∀ z∈O,PhysicalRowReading tensor σ (F ∘ (e.symm : Model→M)) actual
      (fun _=>ContinuousLinearMap.id ℝ ObsOut) measured z)
    (onto : Surjective (measured y)) (reg : DifferentiableAt ℝ measured y)
    (forcing : Model→StrongDual ℝ Fibre) (hforcing : ContDiffOn ℝ ∞ forcing O) :
    ∃ «D» : NormalMeanChart Fibre qFrame F e σ,
      «D».domain=O∩{z | Surjective («D».row z)} ∧
      AffineMeasuredShapeChart tensor F e σ y actual «D» ∧
      y∈«D».domain ∧ «D».domain⊆O ∧ «D».stress=tensor ∧ «D».metric=(fun _=>metric) ∧
      «D».row y=measured y ∧ fderiv ℝ «D».row y=fderiv ℝ measured y ∧ «D».forcing=ᶠ[𝓝 y] forcing := by
  classical
  let F₁ := F ∘ (e.symm : Model→M)
  let N (z : Model) := firstJetNormal (fderiv ℝ F₁ z)
  let ref (z : Model) : ObsOut→L[ℝ] Target := (N z).starProjection.comp (actual y)
  let id₀ := fun _ : Model => ContinuousLinearMap.id ℝ ObsOut
  let R := physicalMaterialShapeRow tensor σ F₁ ref id₀
  have hRef : ContDiffOn ℝ ∞ ref O := (prepaid_normal_projector_smooth F₁ opened hF imm).clm_comp contDiffOn_const
  have refNormal (z : Model) (a : ObsOut) : ref z a∈N z := (N z).starProjection_apply_mem _
  have hR : ContDiffOn ℝ ∞ R O := prepaid_physical_shape_row_smooth tensor σ F₁ opened hF ref hRef
    (fun z _ a => refNormal z a)
  have readR (z : Model) (hz : z∈O) : PhysicalRowReading tensor σ F₁ ref id₀ R z :=
    physicalMaterialShapeRow_read tensor σ F₁ ref id₀ (hF.contDiffAt (opened.mem_nhds hz))
  have sameFrame : ref y=actual y := ContinuousLinearMap.ext fun a =>
    Submodule.starProjection_eq_self_iff.mpr (normal y hy a)
  have measuredRef : PhysicalRowReading tensor σ F₁ ref id₀ measured y := by
    intro v w
    rw [reading y hy,sameFrame]
  have base : R y=measured y :=
    (measuredRef.eq_material (hF.contDiffAt (opened.mem_nhds hy))).symm
  have sur : Surjective (R y) := by rw [base]; exact onto
  have sy := hR.contDiffAt (opened.mem_nhds hy)
  have surNear : ∀ᶠ z in 𝓝 y,Surjective (R z) :=
    sy.continuousAt.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds sur)
  have kernels : ∀ᶠ z in 𝓝 y,(R z).ker≤(measured z).ker := by
    filter_upwards [opened.mem_nhds hy,surNear] with z hz hr
    exact (registered_normal_row_kernel tensor F₁ σ z dim (imm z hz) ref actual R measured
      (refNormal z) (normal z hz) (readR z hz) (reading z hz) hr).2
  obtain ⟨T,hT,_,values,jets,L,affine⟩ := smooth_measured_row_calibration_affine metric positive R measured y
    sy sur reg base kernels
  let row (z : Model) := (T z).comp (R z)
  let frame (z : Model) := (ref z).comp (T z).adjoint
  let adj : (ObsOut→L[ℝ] ObsOut) ≃ₗᵢ[ℝ] (ObsOut→L[ℝ] ObsOut) := ContinuousLinearMap.adjoint
  have sr : ContDiffOn ℝ ∞ row O := hT.contDiffOn.clm_comp hR
  have sf : ContDiffOn ℝ ∞ frame O :=
    hRef.clm_comp (adj.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hT).contDiffOn
  let V:=O∩{z | Surjective (row z)}
  have openV:IsOpen V:=sr.continuousOn.isOpen_inter_preimage opened
    CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have atV:y∈V:=⟨hy,by change Surjective (row y);rw [show row y=measured y from values];exact onto⟩
  have inO:V⊆O:=inter_subset_left
  obtain ⟨d,hd,sub⟩ := Metric.isOpen_iff.mp openV y atV
  let bump : ContDiffBump y := ⟨d/3,2*d/3,by linarith,by linarith⟩
  let record : NormalMeanChart Fibre qFrame F e σ := {
    domain := V
    openDomain := openV
    inside := inO.trans inside
    support := tsupport bump
    compact := bump.hasCompactSupport
    buffered := by
      rw [bump.tsupport_eq]
      exact (Metric.closedBall_subset_ball (show bump.rOut<d by dsimp [bump]; linarith)).trans sub
    stress := tensor
    metric := fun _=>metric
    row := row
    frame := frame
    forcing := fun z => bump z • forcing z
    metricSmooth := contDiffOn_const
    rowSmooth := sr.mono inO
    frameSmooth := sf.mono inO
    forcingSmooth := bump.contDiff.contDiffOn.smul (hforcing.mono inO)
    positive := fun _ _ => positive
    onto := fun _ hz => hz.2
    vanishes := fun z _ off => by
      have zero : bump z=0 := by
        by_contra nz
        exact off (subset_tsupport bump nz)
      rw [zero,zero_smul]
    normal := fun z _ b => refNormal z ((T z).adjoint b)
    shape := by
      intro z hz a b
      change T z (R z (tensor.symm (symmetricSquareProduct Model a b)))=
        σ⁻¹ • (frame z).adjoint (nativeSecondFormArray F₁ z a b)
      rw [readR z (inO hz),ContinuousLinearMap.comp_id,map_smul]
      simp only [frame,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
        ContinuousLinearMap.comp_apply] }
  have chart : AffineMeasuredShapeChart tensor F e σ y actual record := by
    refine ⟨L,?_,?_⟩
    · funext z
      change (T z).comp (R z)=_
      rw [affine]
    · funext z
      change (ref z).comp (T z).adjoint=_
      rw [affine]
  refine ⟨record,rfl,chart,atV,inO,rfl,rfl,values,jets,?_⟩
  filter_upwards [bump.eventuallyEq_one] with z hz
  change bump z • forcing z=forcing z
  rw [show bump z=1 from hz,one_smul]

#print axioms smooth_measured_row_calibration_affine
#print axioms smooth_measured_row_calibration
#print axioms registered_normal_chart_on_open

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
