module

public import CriticalEmbedding.CompactParametrix.ExteriorGrades
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The orthogonal projections onto the genuine degrees of the complex exterior algebra. -/

@[expose] public noncomputable section

namespace CriticalEmbedding.CompactParametrix

/-- The orthogonal projection onto the Hilbert-coordinate image of an exterior degree. -/
def exteriorHilbertDegreeProjection (m q : ℕ) : ExteriorHilbert m →L[ℂ] ExteriorHilbert m := by
  let U := (exteriorDegreeInclusion m q).toLinearMap.range
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  exact U.starProjection

/-- A blade coordinate survives precisely when its cardinality is the projected degree. -/
theorem exteriorHilbertDegreeProjection_apply (m q : ℕ) (x : ExteriorHilbert m)
    (s : Finset (Fin m)) :
    exteriorHilbertDegreeProjection m q x s = if s.card = q then x s else 0 := by
  let U := (exteriorDegreeInclusion m q).toLinearMap.range
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  change U.starProjection x s = _
  by_cases hs : s.card = q
  · rw [ite_eq_left hs]
    let b := EuclideanSpace.basisFun (Finset (Fin m)) ℂ
    let t := Set.powersetCard.ofCard hs
    have hmem : b s ∈ U :=
      ⟨EuclideanSpace.basisFun (Set.powersetCard (Fin m) q) ℂ t,
        exteriorDegreeInclusion_basis m q t⟩
    have hfix : U.starProjection (b s) = b s := Submodule.starProjection_eq_self_iff.mpr hmem
    calc
      U.starProjection x s = inner ℂ (b s) (U.starProjection x) :=
        (EuclideanSpace.basisFun_inner ..).symm
      _ = inner ℂ (U.starProjection (b s)) x := (U.inner_starProjection_left_eq_right _ _).symm
      _ = x s := by rw [hfix]; exact EuclideanSpace.basisFun_inner ..
  · rw [ite_eq_right hs]
    obtain ⟨y, hy⟩ := U.starProjection_apply_mem x
    rw [← hy]
    apply LinearIsometry.piLpExtendByZero_apply_eq_zero
    rintro ⟨t, ht⟩
    exact hs ((congrArg Finset.card ht).symm.trans t.property)

/-- The range is the image of the actual exterior-power submodule under blade coordinates. -/
theorem exteriorHilbertDegreeProjection_range (m q : ℕ) :
    (exteriorHilbertDegreeProjection m q).toLinearMap.range =
      (⋀[ℂ]^q (Fin m → ℂ)).map (exteriorHilbertEquiv m).toLinearMap := by
  let U := (exteriorDegreeInclusion m q).toLinearMap.range
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  exact (Submodule.range_starProjection U).trans (exteriorDegreeInclusion_range m q)

/-- Every homogeneous degree projection on the full Hilbert space is self-adjoint. -/
theorem exteriorHilbertDegreeProjection_adjoint (m q : ℕ) :
    (exteriorHilbertDegreeProjection m q).adjoint = exteriorHilbertDegreeProjection m q := by
  let U := (exteriorDegreeInclusion m q).toLinearMap.range
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  exact isSelfAdjoint_starProjection U

/-- Applying the same degree projection twice is the original projection. -/
theorem exteriorHilbertDegreeProjection_idempotent (m q : ℕ) :
    (exteriorHilbertDegreeProjection m q).comp (exteriorHilbertDegreeProjection m q) =
      exteriorHilbertDegreeProjection m q := by
  let U := (exteriorDegreeInclusion m q).toLinearMap.range
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  exact U.isIdempotentElem_starProjection

/-- Projections onto two distinct exterior degrees annihilate each other. -/
theorem exteriorHilbertDegreeProjection_comp_of_ne {m q r : ℕ} (hqr : q ≠ r) :
    (exteriorHilbertDegreeProjection m q).comp (exteriorHilbertDegreeProjection m r) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro s
  change exteriorHilbertDegreeProjection m q (exteriorHilbertDegreeProjection m r x) s = 0
  rw [exteriorHilbertDegreeProjection_apply]
  split
  next hs =>
    rw [exteriorHilbertDegreeProjection_apply, ite_eq_right (fun hr => hqr (hs.symm.trans hr))]
  next => rfl

/-- The finite sum of all genuine degree projections is the identity, including in dimension zero. -/
theorem sum_exteriorHilbertDegreeProjection (m : ℕ) :
    (∑ q ∈ Finset.range (m + 1), exteriorHilbertDegreeProjection m q) =
      ContinuousLinearMap.id ℂ (ExteriorHilbert m) := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro s
  rw [sum_apply]
  change EuclideanSpace.projₗ (𝕜 := ℂ) s
      (∑ q ∈ Finset.range (m + 1), exteriorHilbertDegreeProjection m q x) = x s
  rw [map_sum]
  change (∑ q ∈ Finset.range (m + 1), exteriorHilbertDegreeProjection m q x s) = x s
  simp_rw [exteriorHilbertDegreeProjection_apply]
  have hs : s.card ∈ Finset.range (m + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ))
  exact Finset.sum_ite_eq_of_mem (Finset.range (m + 1)) s.card (fun _ => x s) hs

end CriticalEmbedding.CompactParametrix
