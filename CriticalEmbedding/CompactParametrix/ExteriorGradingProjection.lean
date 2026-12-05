module

public import CriticalEmbedding.CompactParametrix.ExteriorHilbertProjection
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-! The Hilbert-coordinate projection and the canonical exterior-algebra degree component. -/

public section

namespace CriticalEmbedding.CompactParametrix

/-- Blade coordinates intertwine the canonical grading projection with the orthogonal projection. -/
theorem exteriorHilbertDegreeProjection_apply_equiv
    (m q : ℕ) (x : ExteriorAlgebra ℂ (Fin m → ℂ)) :
    exteriorHilbertDegreeProjection m q (exteriorHilbertEquiv m x) =
      exteriorHilbertEquiv m (GradedAlgebra.proj (fun r : ℕ => ⋀[ℂ]^r (Fin m → ℂ)) q x) := by
  induction x using DirectSum.Decomposition.inductionOn (fun r : ℕ => ⋀[ℂ]^r (Fin m → ℂ)) with
  | zero => simp only [map_zero]
  | @homogeneous r y =>
    have hmem : exteriorHilbertEquiv m y.val ∈
        (exteriorHilbertDegreeProjection m r).toLinearMap.range := by
      rw [exteriorHilbertDegreeProjection_range]
      exact ⟨y.val, y.property, rfl⟩
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hmem
    by_cases hr : r = q
    · subst r
      rw [GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same (fun k : ℕ => ⋀[ℂ]^k (Fin m → ℂ)) y.property, ← hz]
      exact DFunLike.congr_fun (exteriorHilbertDegreeProjection_idempotent m q) z
    · rw [GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_ne (fun k : ℕ => ⋀[ℂ]^k (Fin m → ℂ)) y.property hr,
        map_zero, ← hz]
      exact DFunLike.congr_fun (exteriorHilbertDegreeProjection_comp_of_ne (Ne.symm hr)) z
  | add a b ha hb => simp only [map_add, ha, hb]

end CriticalEmbedding.CompactParametrix
