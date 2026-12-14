import CriticalEmbedding.SignedPencils.P04.PhysicalShapePhaseWindow

/-! Affine calibration of the measured row and the lower bound for
the projection of the calibrated frame on its original image. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Function Filter CriticalEmbedding.Phase1 CriticalEmbedding.SignedPencils.P04
open scoped ContDiff Topology InnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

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
      rw [map_sub,right (ref z q),sub_self]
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

/-- Compare the projection on the material frame's own image and the
affine output change separately. The spatial smallness does not involve
the smallest singular value of the initial frame. -/
theorem projected_frame_relative_floor {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U:X→L[ℝ]Y) (P₀ P₁:Y→L[ℝ]Y) (L:X→L[ℝ]X) (gain:ℝ) (positive:0≤gain)
    (atCenter:∀ u,P₀ (U u)=U u) (floor:∀ u,gain*‖u‖≤‖U u‖)
    (projector:‖P₁-P₀‖≤(1:ℝ)/2) (slope:‖L‖≤(1:ℝ)/2) :
    ∀ u:X,(gain/4)*‖u‖≤‖P₁ (U ((ContinuousLinearMap.id ℝ X+L).adjoint u))‖ := by
  intro u
  let T:=(ContinuousLinearMap.id ℝ X+L).adjoint
  have change:T u=u+L.adjoint u:=by
    simp only [T,map_add,ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply]
  have adj:‖L.adjoint‖=‖L‖:=ContinuousLinearMap.adjoint.norm_map L
  have move:‖L.adjoint u‖≤(1/2:ℝ)*‖u‖:=
    (L.adjoint.le_opNorm u).trans (mul_le_mul_of_nonneg_right (adj.le.trans slope) (norm_nonneg _))
  have ineq:‖u‖≤‖T u‖+‖L.adjoint u‖:=by
    calc ‖u‖=‖T u-L.adjoint u‖:=by rw [change];simp
         _≤_:=norm_sub_le _ _
  let w:=U (T u)
  have compare:‖(P₁-P₀) w‖≤(1/2:ℝ)*‖w‖:=
    ((P₁-P₀).le_opNorm w).trans (mul_le_mul_of_nonneg_right projector (norm_nonneg _))
  have original:P₀ w=w:=atCenter (T u)
  have image:‖w‖≤‖P₁ w‖+‖(P₁-P₀) w‖:=by
    calc ‖w‖=‖P₁ w-(P₁-P₀) w‖:=by rw [ContinuousLinearMap.sub_apply,original];simp
         _≤_:=norm_sub_le _ _
  have lower:gain*(‖u‖/2)≤‖w‖:=
    (mul_le_mul_of_nonneg_left (by linarith only [ineq,move] : ‖u‖/2≤‖T u‖) positive).trans (floor (T u))
  change (gain/4)*‖u‖≤‖P₁ w‖
  linarith only [lower,compare,image]

#print axioms smooth_measured_row_calibration_affine
#print axioms smooth_measured_row_calibration
#print axioms projected_frame_relative_floor

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
