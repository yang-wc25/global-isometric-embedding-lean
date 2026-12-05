module

import CriticalEmbedding.CompactParametrix.ExteriorHilbertProjection

/-! Consumers of the actual Hilbert projections onto homogeneous exterior powers. -/

namespace CriticalEmbedding.CompactParametrix

private theorem homogeneous_mem_projection_range (m q : ℕ) (x : ⋀[ℂ]^q (Fin m → ℂ)) :
    exteriorHilbertEquiv m (x : ExteriorAlgebra ℂ (Fin m → ℂ)) ∈
      (exteriorHilbertDegreeProjection m q).toLinearMap.range := by
  rw [exteriorHilbertDegreeProjection_range]
  exact ⟨(x : ExteriorAlgebra ℂ (Fin m → ℂ)), x.property, rfl⟩

-- Every element of the actual qth exterior power is fixed by the qth Hilbert projection.
example (m q : ℕ) (x : ⋀[ℂ]^q (Fin m → ℂ)) :
    exteriorHilbertDegreeProjection m q (exteriorHilbertEquiv m (x : ExteriorAlgebra ℂ (Fin m → ℂ))) =
      exteriorHilbertEquiv m (x : ExteriorAlgebra ℂ (Fin m → ℂ)) := by
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp (homogeneous_mem_projection_range m q x)
  rw [← hz]
  exact DFunLike.congr_fun (exteriorHilbertDegreeProjection_idempotent m q) z

-- An element of a different actual exterior power is killed.
example {m q r : ℕ} (hqr : q ≠ r) (x : ⋀[ℂ]^r (Fin m → ℂ)) :
    exteriorHilbertDegreeProjection m q (exteriorHilbertEquiv m (x : ExteriorAlgebra ℂ (Fin m → ℂ))) =
      0 := by
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp (homogeneous_mem_projection_range m r x)
  rw [← hz]
  exact DFunLike.congr_fun (exteriorHilbertDegreeProjection_comp_of_ne hqr) z

-- With zero underlying coordinates the entire Hilbert space is the vacuum degree.
example : exteriorHilbertDegreeProjection 0 0 = ContinuousLinearMap.id ℂ (ExteriorHilbert 0) := by
  simpa using sum_exteriorHilbertDegreeProjection 0

-- Every full Hilbert vector projects to zero in degrees above the dimension.
example {m q : ℕ} (h : m < q) : exteriorHilbertDegreeProjection m q = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  apply (WithLp.linearEquiv 2 ℂ (Finset (Fin m) → ℂ)).injective
  funext s
  change exteriorHilbertDegreeProjection m q z s = 0
  have hs : s.card ≤ m := by simpa only [Fintype.card_fin] using s.card_le_univ
  rw [exteriorHilbertDegreeProjection_apply, ite_eq_right (hs.trans_lt h).ne]

-- Adding all homogeneous components reconstructs each full Hilbert vector.
example (m : ℕ) (z : ExteriorHilbert m) :
    (∑ q ∈ Finset.range (m + 1), exteriorHilbertDegreeProjection m q z) = z := by
  simpa only [sum_apply, ContinuousLinearMap.id_apply] using
    DFunLike.congr_fun (sum_exteriorHilbertDegreeProjection m) z

#print axioms exteriorHilbertDegreeProjection
#print axioms exteriorHilbertDegreeProjection_apply
#print axioms exteriorHilbertDegreeProjection_range
#print axioms exteriorHilbertDegreeProjection_adjoint
#print axioms exteriorHilbertDegreeProjection_idempotent
#print axioms exteriorHilbertDegreeProjection_comp_of_ne
#print axioms sum_exteriorHilbertDegreeProjection

end CriticalEmbedding.CompactParametrix
