import CriticalEmbedding.SignedPencils.P02.FiniteSumTrace
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Analysis.Complex.Basic

/-! # The finite even and odd exterior representations and their characters -/

namespace CriticalEmbedding.SignedPencils.P02

noncomputable def exteriorParityTrace (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (evenPart : Bool) : ℂ :=
  ∑ q ∈ Finset.range (Module.finrank ℂ V + 1),
    if decide (Even q) = evenPart then LinearMap.trace ℂ (⋀[ℂ]^q V)
      (exteriorPower.map q (-(LinearMap.id : Module.End ℂ V))) else 0

/-- Finite direct sum of all exterior powers of the chosen parity. The finite
product gives the direct sum over precisely the degrees from zero through
the dimension. -/
abbrev parityExteriorSpace (V : Type*) [AddCommGroup V] [Module ℂ V] (evenPart : Bool) :=
  (q : (Finset.range (Module.finrank ℂ V + 1)).filter (fun i => decide (Even i) = evenPart)) →
    ⋀[ℂ]^(q : ℕ) V

noncomputable def parityExteriorAction (V : Type*) [AddCommGroup V] [Module ℂ V]
    (evenPart : Bool) : Module.End ℂ (parityExteriorSpace V evenPart) :=
  LinearMap.pi fun q =>
    (exteriorPower.map (q : ℕ) (-(LinearMap.id : Module.End ℂ V))).comp (LinearMap.proj q)

theorem trace_parityExteriorAction (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (evenPart : Bool) :
    LinearMap.trace ℂ (parityExteriorSpace V evenPart) (parityExteriorAction V evenPart) =
      exteriorParityTrace V evenPart := by
  rw [parityExteriorAction, trace_finite_direct_sum]
  unfold exteriorParityTrace
  rw [← Finset.sum_filter]
  exact Finset.sum_coe_sort _ (fun q => LinearMap.trace ℂ (⋀[ℂ]^q V)
    (exteriorPower.map q (-(LinearMap.id : Module.End ℂ V))))

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.trace_parityExteriorAction
