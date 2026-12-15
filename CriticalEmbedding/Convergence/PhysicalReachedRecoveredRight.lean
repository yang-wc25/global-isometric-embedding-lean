import CriticalEmbedding.Convergence.PhysicalReachedRadialPencilPrice

/-! Recover the actual two right polarizations from the two radial ground
vectors. The metric is not assumed to be the Euclidean metric of the frame. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Coefficients.Continuation
open NativeStress GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ContDiff InnerProductSpace ComplexOrder
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false

variable {n h : ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "Out" => CriticalEmbedding.E h
variable {S Y : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem mixed_read_injective (j:S≃ₗ[ℝ]SymmetricSquare Model)
    {ξ:StrongDual ℝ Model} (nz:ξ≠0) :
    Injective (mixedStressCovector j ξ) := by
  intro β γ eq
  obtain ⟨u,hu⟩ : ∃ u:Model,ξ u≠0 := by
    by_contra! h
    exact nz (ContinuousLinearMap.ext fun v ↦ h v)
  have product (v:Model) :
      β u * ξ v + β v * ξ u = γ u * ξ v + γ v * ξ u := by
    have test := DFunLike.congr_fun eq (j.symm (symmetricSquareProduct Model u v))
    simp only [mixedStressCovector_apply,LinearEquiv.apply_symm_apply,
      contractionKernelCovectorEval_apply,contractionKernelQuotientMap_product,
      ContinuousLinearMap.comp_apply,map_smul,map_add,smul_eq_mul] at test
    change (1/2:ℝ)*(β u*ξ v + β v*ξ u) = (1/2:ℝ)*(γ u*ξ v + γ v*ξ u) at test
    linarith only [test]
  have h : β u=γ u := mul_right_cancel₀ hu (by linarith only [product u])
  apply ContinuousLinearMap.ext
  intro v
  have rel := product v
  rw [h] at rel
  exact mul_right_cancel₀ hu (add_left_cancel rel)

/-- A single named output frame and a single surjective row suffice;
nothing about the other, moving kernel, is needed for this recovery. -/
theorem measured_right_injective
    (j:S≃ₗ[ℝ]SymmetricSquare Model) (metric:S≃L[ℝ]StrongDual ℝ S)
    (positive:∀ q:S,q≠0→0<metric q q)
    (C:S→L[ℝ]Out) (onto:Surjective C)
    (frame:Out→L[ℝ]Y) (single:Injective frame)
    {ξ β γ:StrongDual ℝ Model} (nz:ξ≠0)
    (left:mixedStressPencil j C ξ β=0) (right:mixedStressPencil j C ξ γ=0)
    (same:
      frame ((InnerProductSpace.toDual ℝ Out).symm (metricRowCoefficient metric C (mixedStressCovector j ξ β))) =
      frame ((InnerProductSpace.toDual ℝ Out).symm (metricRowCoefficient metric C (mixedStressCovector j ξ γ)))) :
    β=γ := by
  have eq := (InnerProductSpace.toDual ℝ Out).symm.injective (single same)
  have read (v:StrongDual ℝ Model) (live:mixedStressPencil j C ξ v=0) :
      (metricRowCoefficient metric C (mixedStressCovector j ξ v)).comp C=mixedStressCovector j ξ v :=
    (mixedStressCovector_coefficient_iff j C onto metric positive ξ v live _).mpr rfl
  exact mixed_read_injective j nz ((read β left).symm.trans
    ((congrArg (fun T:StrongDual ℝ Out ↦ T.comp C) eq).trans (read γ right)))

/-- The constants in the physical row can therefore be read before
the radial gain and the final ordinary packet are chosen. -/
theorem measured_right_radial
    (j:S≃ₗ[ℝ]SymmetricSquare Model) (metric:S≃L[ℝ]StrongDual ℝ S)
    (positive:∀ q:S,q≠0→0<metric q q) (basis:Basis (Fin n) ℝ Model)
    (C:S→L[ℝ]Out) (dC:Model→L[ℝ]S→L[ℝ]Out) (onto:Surjective C)
    (frame:Out→L[ℝ]Y) (single:Injective frame)
    (ξ:StrongDual ℝ Model) (nz:ξ≠0) (β:Fin 2→StrongDual ℝ Model) (Q:Fin 2→S)
    (H:Matrix (Fin n) (Fin n) ℂ) (sample:NativePhysicalSampleAt j metric basis C dC ξ β Q H)
    (a b:ℝ) (ha:0<a) (hb:b≠0)
    (γ:Fin 2→StrongDual ℝ Model) (live:∀ i,mixedStressPencil j C (a • ξ) (γ i)=0)
    (same:∀i,frame ((InnerProductSpace.toDual ℝ Out).symm
        (metricRowCoefficient metric C (mixedStressCovector j (a • ξ) (γ i)))) =
      (a*b) • frame ((InnerProductSpace.toDual ℝ Out).symm
        (metricRowCoefficient metric C (mixedStressCovector j ξ (β i))))) :
    γ=fun i ↦ b • β i := by
  have scaled := (native_sample_radial j metric basis C dC ξ β Q H sample a b ha hb).1
  funext i
  refine measured_right_injective j metric positive C onto frame single
    (smul_ne_zero ha.ne' nz) (live i) (scaled.1 i) ?_
  have mixed : mixedStressCovector j (a • ξ) (b • β i)=(a*b) • mixedStressCovector j ξ (β i) := by
    ext q
    simp [mixedStressCovector,ContinuousLinearMap.comp_apply,mul_assoc,mul_left_comm]
  simpa only [mixed,metricRowCoefficient,ContinuousLinearMap.smul_comp,map_smul]
    using same i

#print axioms measured_right_radial
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
