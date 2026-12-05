module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! The action of a scalar on the actual exterior power has degree equal to
the exterior degree. This includes degree zero and the sign involution. -/

public section

namespace CriticalEmbedding.CompactParametrix

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Scaling each vector in a wedge of degree `q` scales the wedge by `a ^ q`. -/
theorem exteriorPower_map_smul_id (q : ℕ) (a : R) :
    exteriorPower.map q (a • (LinearMap.id : V →ₗ[R] V)) =
      a ^ q • (LinearMap.id : (⋀[R]^q V) →ₗ[R] (⋀[R]^q V)) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change exteriorPower.map q (a • (LinearMap.id : V →ₗ[R] V)) (exteriorPower.ιMulti R q v) =
    a ^ q • exteriorPower.ιMulti R q v
  rw [exteriorPower.map_apply_ιMulti]
  change exteriorPower.ιMulti R q (fun i ↦ a • v i) = a ^ q • exteriorPower.ιMulti R q v
  simpa using (exteriorPower.ιMulti R q).map_smul_univ (fun _ : Fin q ↦ a) v

/-- The sign involution induces multiplication by `(-1)^q` in exterior degree `q`. -/
theorem exteriorPower_map_neg_id (q : ℕ) :
    exteriorPower.map q (-(LinearMap.id : V →ₗ[R] V)) =
      (-1 : R) ^ q • (LinearMap.id : (⋀[R]^q V) →ₗ[R] (⋀[R]^q V)) := by
  simpa only [neg_one_smul] using exteriorPower_map_smul_id (V := V) q (-1 : R)

end CriticalEmbedding.CompactParametrix
