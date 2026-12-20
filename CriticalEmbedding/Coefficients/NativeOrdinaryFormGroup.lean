import CriticalEmbedding.Coefficients.NativePencilOpening

/-!
# Shared `AddCommGroup` instance on submodules of bilinear forms

Provides one canonical non-private `@[instance_reducible]` `ordinaryFormAddGroup`
constant parameterized by `[NormedAddCommGroup X] [NormedSpace ℝ X]` so
`NativeOrdinarySpectrumData`, `NativeOrdinaryReserveReadings`,
`NativeGroupReserveReadings`, `NativeOrdinaryProgramReserve`, and downstream
spectrum modules all synthesize the exact same pointer-identical
`AddCommGroup W` instance with identical arguments, together with abstract-`W`
bridge lemmas so concrete material modules never unify two distinct
`AddCommGroup W` instances.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Module CriticalEmbedding.SignedPencils.P03
open scoped Classical InnerProductSpace

@[instance_reducible] def ordinaryFormAddGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

section Bridge
attribute [local instance] ordinaryFormAddGroup

theorem ordinaryOpeningRiesz_pair_eval {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (z v : CubicKernelCoordinates (Module.Dual ℝ C.ker)) :
    ⟪z, v⟫_ℝ = (cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)).symm v
      ((originalOpeningRiesz W C).symm z) := by
  have h := originalOpeningRiesz_pair W C ((originalOpeningRiesz W C).symm z) v
  rw [(originalOpeningRiesz W C).apply_symm_apply z] at h
  exact h

end Bridge

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
