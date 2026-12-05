import CriticalEmbedding.CompactParametrix.ExteriorParityTransport
import CriticalEmbedding.CompactParametrix.ExteriorHilbertProjection

/-! The orthogonal projection onto one parity sector is the sum over its actual degrees. -/

noncomputable section

namespace CriticalEmbedding.CompactParametrix

/-- Summing the genuine homogeneous projections of the chosen parity projects onto
the image of the corresponding blade-coordinate inclusion. -/
theorem sum_exteriorHilbertDegreeProjection_parity_eq_starProjection (m : ℕ) (b : Bool) :
    let U := (exteriorParityInclusion m b).toLinearMap.range
    letI : CompleteSpace U := FiniteDimensional.complete ℂ U
    (∑ q ∈ ExteriorParityDegrees m b, exteriorHilbertDegreeProjection m q) = U.starProjection := by
  classical
  let U := (exteriorParityInclusion m b).toLinearMap.range
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  change (∑ q ∈ ExteriorParityDegrees m b, exteriorHilbertDegreeProjection m q) = U.starProjection
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro s
  rw [sum_apply]
  change EuclideanSpace.projₗ (𝕜 := ℂ) s
    (∑ q ∈ ExteriorParityDegrees m b, exteriorHilbertDegreeProjection m q x) = _
  rw [map_sum]
  change (∑ q ∈ ExteriorParityDegrees m b, exteriorHilbertDegreeProjection m q x s) =
    U.starProjection x s
  simp_rw [exteriorHilbertDegreeProjection_apply]
  rw [Finset.sum_ite_eq]
  have hbound : s.card ∈ Finset.range (Module.finrank ℂ (Fin m → ℂ) + 1) := by
    rw [Module.finrank_fin_fun]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ))
  have hmenu : s.card ∈ ExteriorParityDegrees m b ↔ decide (Even s.card) = b :=
    Finset.mem_filter.trans (and_iff_right hbound)
  by_cases hs : decide (Even s.card) = b
  · rw [ite_eq_left (hmenu.mpr hs)]
    let e := EuclideanSpace.basisFun (Finset (Fin m)) ℂ
    let t : {s : Finset (Fin m) // decide (Even s.card) = b} := ⟨s, hs⟩
    have hmem : e s ∈ U := by
      refine ⟨EuclideanSpace.single t (1 : ℂ), ?_⟩
      change exteriorParityInclusion m b (EuclideanSpace.single t 1) =
        EuclideanSpace.basisFun (Finset (Fin m)) ℂ s
      rw [EuclideanSpace.basisFun_apply]
      unfold exteriorParityInclusion
      apply LinearIsometry.piLpExtendByZero_apply_single
    have hfix : U.starProjection (e s) = e s := Submodule.starProjection_eq_self_iff.mpr hmem
    calc
      x s = inner ℂ (e s) x := (EuclideanSpace.basisFun_inner ..).symm
      _ = inner ℂ (U.starProjection (e s)) x := by rw [hfix]
      _ = inner ℂ (e s) (U.starProjection x) := U.inner_starProjection_left_eq_right _ _
      _ = U.starProjection x s := EuclideanSpace.basisFun_inner ..
  · rw [ite_eq_right (fun h ↦ hs (hmenu.mp h))]
    symm
    obtain ⟨y, hy⟩ := U.starProjection_apply_mem x
    rw [← hy]
    apply LinearIsometry.piLpExtendByZero_apply_eq_zero
    rintro ⟨t, ht⟩
    exact hs ((congrArg (fun a : Finset (Fin m) ↦ decide (Even a.card)) ht).symm.trans t.property)

end CriticalEmbedding.CompactParametrix
