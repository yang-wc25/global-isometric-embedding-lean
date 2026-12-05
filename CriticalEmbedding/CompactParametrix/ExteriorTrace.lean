module

public import CriticalEmbedding.CompactParametrix.ExteriorScalar
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Trace

/-! The sign action on the exterior powers of a finite-dimensional space.
The alternating character of the genuine induced action is two to the dimension. -/

@[expose] public section

namespace CriticalEmbedding.CompactParametrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- In exterior degree `q`, the trace of the induced negative identity has
sign `(-1)^q` and multiplicity `choose (finrank K V) q`. -/
theorem trace_exteriorPower_neg_id (q : ℕ) :
    LinearMap.trace K (⋀[K]^q V) (exteriorPower.map q (-(LinearMap.id : V →ₗ[K] V))) =
      (-1 : K) ^ q * ((Module.finrank K V).choose q : K) := by
  rw [exteriorPower_map_neg_id (R := K) (V := V), map_smul, LinearMap.trace_id,
    smul_eq_mul, exteriorPower.finrank_eq]

/-- The alternating trace of the induced sign action sums all binomial multiplicities.
This includes the degree-zero exterior power of the zero-dimensional space. -/
theorem alternating_trace_exteriorPower_neg_id :
    (∑ q ∈ Finset.range (Module.finrank K V + 1),
      (-1 : K) ^ q * LinearMap.trace K (⋀[K]^q V)
        (exteriorPower.map q (-(LinearMap.id : V →ₗ[K] V)))) =
      (2 : K) ^ Module.finrank K V := by
  simp_rw [trace_exteriorPower_neg_id, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow,
    one_mul]
  simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using
    congrArg (fun n : ℕ ↦ (n : K)) (Nat.sum_range_choose (Module.finrank K V))

end CriticalEmbedding.CompactParametrix
