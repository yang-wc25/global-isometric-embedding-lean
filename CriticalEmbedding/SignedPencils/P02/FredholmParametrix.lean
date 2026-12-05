import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Abel

/-! # Compact parametrices in the complex Hilbert spaces of TeX 1709–1736

Finite-dimensional projections onto spans of finite nets approximate each
compact error in operator norm. This permits the use of finite-rank
quasi-inverses in Mathlib's Fredholm criterion.
-/

namespace CriticalEmbedding.SignedPencils.P02

open ContinuousLinearMap
open scoped Topology LinearMap.FiniteRangeSetoid

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]

/-- Approximate the compact image of the unit ball by its projection onto a
span of finitely many centers. -/
theorem exists_finiteRank_approximation (K : E →L[ℂ] F) (hK : IsCompactOperator K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : E →L[ℂ] F, R.toLinearMap.HasFiniteRange ∧ ‖K - R‖ < ε := by
  obtain ⟨s, hs, himage⟩ := hK.image_closedBall_subset_compact 1
  obtain ⟨c, _, hc, hcover⟩ := hs.finite_cover_balls (half_pos hε)
  let U := Submodule.span ℂ c
  let : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ hc
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  let R := U.starProjection.comp K
  refine ⟨R, ?_, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  · exact (LinearMap.HasFiniteRange.of_finite_dom (f := U.subtype)).comp_right
      (U.orthogonalProjectionOnto.comp K).toLinearMap
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le
  intro x hx
  have hxs : K x ∈ s := himage ⟨x, by simp [Metric.mem_closedBall, dist_zero_right, hx], rfl⟩
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hcover hxs)
  obtain ⟨hv', hd⟩ := Set.mem_iUnion.mp hv
  change ‖K x - U.starProjection (K x)‖ ≤ ε / 2
  rw [← dist_eq_norm, U.dist_starProjection_eq_infDist]
  exact (Metric.infDist_le_dist_of_mem (Submodule.subset_span hv')).trans (Metric.mem_ball.mp hd).le

variable [CompleteSpace E]

/-- The stability of Fredholmness under an arbitrary compact perturbation on
a Hilbert target follows from finite-rank approximation and norm-openness. -/
theorem fredholm_add_compact {T : E →L[ℂ] F} (hT : T.IsFredholm)
    (K : E →L[ℂ] F) (hK : IsCompactOperator K) : (T + K).IsFredholm := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hT.eventually_nhds
  obtain ⟨R, hR, herr⟩ := exists_finiteRank_approximation K hK hε
  have hnear : (T + (K - R)).IsFredholm := hball (by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using herr)
  have h := hnear.add_hasFiniteRange hR
  rwa [show T + (K - R) + R = T + K by abel] at h


/-- The integer index is constant along the entire line of compact perturbations. -/
theorem index_add_compact {T : E →L[ℂ] F} (hT : T.IsFredholm)
    (K : E →L[ℂ] F) (hK : IsCompactOperator K) : (T + K).index = T.index := by
  let A (t : ℝ) := T + (t : ℂ) • K
  have hc : Continuous A := by dsimp [A]; fun_prop
  have hf (t : ℝ) : (A t).IsFredholm := fredholm_add_compact hT _ (hK.smul (t : ℂ))
  have hloc : IsLocallyConstant (fun t => (A t).index) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    exact (hc.tendsto t).eventually (hf t).eventually_nhds_index_eq
  simpa [A] using hloc.apply_eq_of_preconnectedSpace 1 0

variable [CompleteSpace F]

/-- Two compact parametrix defects imply Fredholmness. Quasi-inverting the two
Fredholm products gives a left and a right inverse modulo finite rank. They
agree modulo finite rank by associativity. -/
theorem fredholm_of_compact_parametrix (T : E →L[ℂ] F) (S : F →L[ℂ] E)
    (hleft : IsCompactOperator (S.comp T - ContinuousLinearMap.id ℂ E))
    (hright : IsCompactOperator (T.comp S - ContinuousLinearMap.id ℂ F)) : T.IsFredholm := by
  have hST : (S.comp T).IsFredholm := by
    have h := fredholm_add_compact
      (ContinuousLinearMap.IsFredholm.id (𝕜 := ℂ) (E := E)) _ hleft
    rwa [show ContinuousLinearMap.id ℂ E + (S.comp T - ContinuousLinearMap.id ℂ E) =
      S.comp T by abel] at h
  have hTS : (T.comp S).IsFredholm := by
    have h := fredholm_add_compact
      (ContinuousLinearMap.IsFredholm.id (𝕜 := ℂ) (E := F)) _ hright
    rwa [show ContinuousLinearMap.id ℂ F + (T.comp S - ContinuousLinearMap.id ℂ F) =
      T.comp S by abel] at h
  obtain ⟨u, hu⟩ := hST.exists_isQuasiInverse
  obtain ⟨v, hv⟩ := hTS.exists_isQuasiInverse
  let L := u.comp S
  let R := S.comp v
  have hl : L.toLinearMap ∘ₗ T.toLinearMap ≈ LinearMap.id := hu.1
  have hr : T.toLinearMap ∘ₗ R.toLinearMap ≈ LinearMap.id := hv.2
  have heq : L.toLinearMap ≈ R.toLinearMap := calc
    L.toLinearMap = L.toLinearMap ∘ₗ LinearMap.id := rfl
    _ ≈ L.toLinearMap ∘ₗ (T.toLinearMap ∘ₗ R.toLinearMap) := by grw [hr]
    _ = (L.toLinearMap ∘ₗ T.toLinearMap) ∘ₗ R.toLinearMap := rfl
    _ ≈ LinearMap.id ∘ₗ R.toLinearMap := by grw [hl]
    _ = R.toLinearMap := rfl
  exact ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := L)
    ⟨hl, (show R.toLinearMap.IsRightQuasiInverse T.toLinearMap from hr).congr heq (Setoid.refl _)⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- Finite-rank continuous errors factor through a locally compact vector space. -/
theorem compact_of_finiteRank (K : E →L[ℂ] F) (hK : K.toLinearMap.HasFiniteRange) :
    IsCompactOperator K := by
  let : FiniteDimensional ℂ K.range := Module.Finite.of_fg hK.fg_range
  let : LocallyCompactSpace K.range := .of_finiteDimensional_of_complete ℂ K.range
  exact (isCompactOperator_of_locallyCompactSpace_dom K.rangeRestrict).clm_comp K.range.subtypeL

theorem fredholm_iff_exists_compact_parametrix (T : E →L[ℂ] F) :
    T.IsFredholm ↔ ∃ S : F →L[ℂ] E,
      IsCompactOperator (S.comp T - ContinuousLinearMap.id ℂ E) ∧
      IsCompactOperator (T.comp S - ContinuousLinearMap.id ℂ F) := by
  constructor
  · intro hT
    obtain ⟨S, hS⟩ := hT.exists_isQuasiInverse
    exact ⟨S, compact_of_finiteRank _ (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hS.1),
      compact_of_finiteRank _ (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hS.2)⟩
  · rintro ⟨S, hl, hr⟩
    exact fredholm_of_compact_parametrix T S hl hr


omit [CompleteSpace E] [CompleteSpace F] in
/-- Compactness survives restriction to closed invariant subspaces of the
domain and codomain. On the Toeplitz spaces these are the two sign sectors. -/
theorem compact_restrict (K : E →L[ℂ] F) (hK : IsCompactOperator K)
    (P : Submodule ℂ E) (Q : Submodule ℂ F) (hQ : IsClosed (Q : Set F))
    (h : ∀ x ∈ P, K x ∈ Q) : IsCompactOperator (K.restrict h) :=
  (hK.comp_clm P.subtypeL).codRestrict (fun x => h x x.2) hQ

/-- A parametrix preserving a pair of closed subspaces gives a Fredholm
operator on those sectors. -/
theorem fredholm_restrict_of_compact_parametrix (T : E →L[ℂ] F) (S : F →L[ℂ] E)
    (hleft : IsCompactOperator (S.comp T - ContinuousLinearMap.id ℂ E))
    (hright : IsCompactOperator (T.comp S - ContinuousLinearMap.id ℂ F))
    (P : Submodule ℂ E) (Q : Submodule ℂ F)
    (hP : IsClosed (P : Set E)) (hQ : IsClosed (Q : Set F))
    (hT : ∀ x ∈ P, T x ∈ Q) (hS : ∀ y ∈ Q, S y ∈ P) :
    (T.restrict hT).IsFredholm := by
  let : CompleteSpace P := hP.isComplete.completeSpace_coe
  let : CompleteSpace Q := hQ.isComplete.completeSpace_coe
  apply fredholm_of_compact_parametrix (T.restrict hT) (S.restrict hS)
  · exact compact_restrict _ hleft P P hP fun x hx => P.sub_mem (hS _ (hT _ hx)) hx
  · exact compact_restrict _ hright Q Q hQ fun y hy => Q.sub_mem (hT _ (hS _ hy)) hy

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.exists_finiteRank_approximation
#print axioms CriticalEmbedding.SignedPencils.P02.fredholm_add_compact
#print axioms CriticalEmbedding.SignedPencils.P02.index_add_compact
#print axioms CriticalEmbedding.SignedPencils.P02.fredholm_of_compact_parametrix
#print axioms CriticalEmbedding.SignedPencils.P02.fredholm_iff_exists_compact_parametrix
#print axioms CriticalEmbedding.SignedPencils.P02.fredholm_restrict_of_compact_parametrix
