import CriticalEmbedding.Coefficients.NativePencilOpening

/-!
# Shared `AddCommGroup` instance on submodules of bilinear forms

Provides one canonical non-private `ordinaryFormAddGroup` constant parameterized
by `[NormedAddCommGroup X] [NormedSpace ℝ X]` so `NativeOrdinarySpectrumData`,
`NativeOrdinaryReserveReadings`, `NativeGroupReserveReadings`,
`NativeOrdinaryProgramReserve`, and downstream spectrum modules all synthesize
the exact same pointer-identical `AddCommGroup W` instance with identical
arguments.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

def ordinaryFormAddGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
