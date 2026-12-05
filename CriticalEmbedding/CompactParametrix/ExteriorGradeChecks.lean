module

import CriticalEmbedding.CompactParametrix.ExteriorGrades

/-! Consumers of the inclusions of the actual exterior degrees into the full Hilbert model. -/

namespace CriticalEmbedding.CompactParametrix

-- Degree zero contributes the vacuum coordinate even when the underlying space is zero.
example (m : ℕ) :
    exteriorDegreeInclusion m 0
        (EuclideanSpace.single (⟨∅, rfl⟩ : Set.powersetCard (Fin m) 0) (1 : ℂ)) =
      EuclideanSpace.single (∅ : Finset (Fin m)) 1 :=
  exteriorDegreeInclusion_single m 0 _

-- An actual homogeneous element has the same norm in its degree and its full Hilbert coordinates.
example (m q : ℕ) (x : ⋀[ℂ]^q (Fin m → ℂ)) :
    ‖exteriorHilbertEquiv m (x : ExteriorAlgebra ℂ (Fin m → ℂ))‖ = ‖exteriorDegreeEquiv m q x‖ := by
  rw [← exteriorDegreeInclusion_apply_equiv m q x, LinearIsometry.norm_map]

-- If q exceeds m, the actual degree-q element has every full algebra coordinate zero.
example {m q : ℕ} (hmq : m < q) (x : ⋀[ℂ]^q (Fin m → ℂ)) :
    exteriorHilbertEquiv m (x : ExteriorAlgebra ℂ (Fin m → ℂ)) = 0 := by
  have hx : exteriorDegreeEquiv m q x = 0 := by
    apply (WithLp.linearEquiv 2 ℂ (Set.powersetCard (Fin m) q → ℂ)).injective
    funext s
    have hcard : (s : Finset (Fin m)).card = q := s.property
    have hle : q ≤ m := by
      simpa only [hcard, Fintype.card_fin] using (s : Finset (Fin m)).card_le_univ
    exact (hmq.not_ge hle).elim
  rw [← exteriorDegreeInclusion_apply_equiv m q x, hx, map_zero]

-- Orthogonality between homogeneous elements uses their inclusions as actual algebra elements.
example {m q r : ℕ} (h : q ≠ r)
    (x : ⋀[ℂ]^q (Fin m → ℂ)) (y : ⋀[ℂ]^r (Fin m → ℂ)) :
    inner ℂ (exteriorHilbertEquiv m (x : ExteriorAlgebra ℂ (Fin m → ℂ)))
      (exteriorHilbertEquiv m (y : ExteriorAlgebra ℂ (Fin m → ℂ))) = 0 := by
  rw [← exteriorDegreeInclusion_apply_equiv m q x, ← exteriorDegreeInclusion_apply_equiv m r y]
  exact inner_exteriorDegreeInclusion_eq_zero h _ _

#print axioms ExteriorDegreeHilbert
#print axioms exteriorDegreeEquiv
#print axioms exteriorDegreeEquiv_basis
#print axioms exteriorDegreeInclusion
#print axioms exteriorDegreeInclusion_basis
#print axioms exteriorDegreeInclusion_single
#print axioms exteriorDegreeInclusion_comp
#print axioms exteriorDegreeInclusion_apply_equiv
#print axioms exteriorDegreeInclusion_range
#print axioms inner_exteriorDegreeInclusion_eq_zero

end CriticalEmbedding.CompactParametrix
