import CriticalEmbedding.CompactParametrix.ExteriorParityProjection

/-! The parity sum fixes the actual parity representation and has its expected range. -/

namespace CriticalEmbedding.CompactParametrix

open CriticalEmbedding.SignedPencils.P02

-- Its range is the range of the original parity inclusion, by Mathlib's range formula.
example (m : ℕ) (b : Bool) :
    (∑ q ∈ ExteriorParityDegrees m b, exteriorHilbertDegreeProjection m q).toLinearMap.range =
      (exteriorParityInclusion m b).toLinearMap.range := by
  let U := (exteriorParityInclusion m b).toLinearMap.range
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  have hp : (∑ q ∈ ExteriorParityDegrees m b, exteriorHilbertDegreeProjection m q) =
      U.starProjection := sum_exteriorHilbertDegreeProjection_parity_eq_starProjection m b
  rw [hp]
  exact Submodule.range_starProjection U

-- Start in the original algebraic representation and enter the full Hilbert space.
example (m : ℕ) (b : Bool) (x : parityExteriorSpace (Fin m → ℂ) b) :
    (∑ q ∈ ExteriorParityDegrees m b, exteriorHilbertDegreeProjection m q)
        (exteriorParityInclusion m b (exteriorParityEquiv m b x)) =
      exteriorParityInclusion m b (exteriorParityEquiv m b x) := by
  let U := (exteriorParityInclusion m b).toLinearMap.range
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  have hp : (∑ q ∈ ExteriorParityDegrees m b, exteriorHilbertDegreeProjection m q) =
      U.starProjection := sum_exteriorHilbertDegreeProjection_parity_eq_starProjection m b
  rw [hp]
  exact Submodule.starProjection_eq_self_iff.mpr ⟨exteriorParityEquiv m b x, rfl⟩

-- The genuine orthogonal projection onto the odd sector in dimension zero is the zero operator.
example :
    let U := (exteriorParityInclusion 0 false).toLinearMap.range
    letI : CompleteSpace U := FiniteDimensional.complete ℂ U
    U.starProjection = 0 := by
  have hmenu : ExteriorParityDegrees 0 false = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hn
    have hn0 : n = 0 := by simpa [Module.finrank_fin_fun] using Finset.mem_range.mp hr
    subst n
    simp at hp
  simpa only [hmenu, Finset.sum_empty] using
    (sum_exteriorHilbertDegreeProjection_parity_eq_starProjection 0 false).symm

#print axioms sum_exteriorHilbertDegreeProjection_parity_eq_starProjection

end CriticalEmbedding.CompactParametrix
