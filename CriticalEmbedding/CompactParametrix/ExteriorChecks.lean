module

import CriticalEmbedding.CompactParametrix.ExteriorTrace
import Mathlib.Algebra.CharP.Two

/-! Consumers for the scalar action and graded trace on the actual exterior powers. -/

namespace CriticalEmbedding.CompactParametrix

section Scalar

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

-- Every scalar acts as the identity in degree zero, including the zero scalar.
example (a : R) :
    exteriorPower.map 0 (a • (LinearMap.id : V →ₗ[R] V)) =
      (LinearMap.id : (⋀[R]^0 V) →ₗ[R] (⋀[R]^0 V)) := by
  rw [exteriorPower_map_smul_id, pow_zero, one_smul]

end Scalar

section Trace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

example (q : ℕ) (h : Module.finrank K V < q) :
    LinearMap.trace K (⋀[K]^q V) (exteriorPower.map q (-(LinearMap.id : V →ₗ[K] V))) = 0 := by
  rw [trace_exteriorPower_neg_id, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero]

example (hzero : Module.finrank K V = 0) :
    (∑ q ∈ Finset.range (Module.finrank K V + 1),
      (-1 : K) ^ q * LinearMap.trace K (⋀[K]^q V)
        (exteriorPower.map q (-(LinearMap.id : V →ₗ[K] V)))) = 1 := by
  rw [alternating_trace_exteriorPower_neg_id, hzero, pow_zero]

-- In characteristic two the field-valued sum vanishes in all positive dimensions.
example [CharP K 2] (hpos : 0 < Module.finrank K V) :
    (∑ q ∈ Finset.range (Module.finrank K V + 1),
      (-1 : K) ^ q * LinearMap.trace K (⋀[K]^q V)
        (exteriorPower.map q (-(LinearMap.id : V →ₗ[K] V)))) = 0 := by
  rw [alternating_trace_exteriorPower_neg_id, CharTwo.two_eq_zero (R := K), zero_pow hpos.ne']

end Trace

#print axioms exteriorPower_map_smul_id
#print axioms exteriorPower_map_neg_id
#print axioms trace_exteriorPower_neg_id
#print axioms alternating_trace_exteriorPower_neg_id

end CriticalEmbedding.CompactParametrix
