import CriticalEmbedding.SignedPencils.P02.ClosedGapCover
import Mathlib.Analysis.InnerProductSpace.SingularValues

namespace CriticalEmbedding.SignedPencils.P02

open Set Module

/-- The paper orders singular values increasingly. Here the argument `s` has
mathlib's zero-based decreasing order. At index zero we use the full-rank gap. -/
def singularGap (n j : ℕ) (s : ℕ → ℝ) : Prop :=
  if j = 0 then 0 < s (n - 1) else s (n - j) < s (n - j - 1)

section LinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]

theorem singularGap_zero_iff {n : ℕ} (hn : 0 < n) (hE : finrank ℝ E = n)
    (T : E →ₗ[ℝ] F) :
    singularGap n 0 T.singularValues ↔ finrank ℝ T.range = n := by
  change 0 < T.singularValues (n - 1) ↔ _
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range]
  have hle := T.finrank_range_le
  rw [hE] at hle
  omega

/-- A point of corank `j<c≤n` belongs to its own gap, including the index
zero for full rank. No symmetry or injectivity of the matrix is required. -/
theorem singularGap_at_corank {n c : ℕ} (hcn : c ≤ n)
    (hE : finrank ℝ E = n) (T : E →ₗ[ℝ] F) (hcor : n - finrank ℝ T.range < c) :
    singularGap n (n - finrank ℝ T.range) T.singularValues := by
  have hle := T.finrank_range_le
  rw [hE] at hle
  by_cases heq : n - finrank ℝ T.range = 0
  · rw [heq, singularGap_zero_iff (by omega) hE]
    omega
  · rw [singularGap, ite_eq_right heq]
    have hidx : n - (n - finrank ℝ T.range) = finrank ℝ T.range := by omega
    rw [hidx, LinearMap.singularValues_finrank_range_self,
      LinearMap.singularValues_pos_iff_lt_finrank_range]
    omega

end LinearMap

/-- The open gaps cover any parameter space once each decreasing singular-value
coordinate is continuous and every point belongs to a gap. The result
retains closed compact pieces for the paper's extension of bundle maps. -/
theorem compactClosedSingularGapCover {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {n c : ℕ} (s : X → ℕ → ℝ) (hs : ∀ i, Continuous (fun x => s x i))
    (hcor : ∀ x, ∃ j : Fin c, singularGap n j (s x)) :
    ∃ Y : Fin c → Set X, (⋃ i, Y i = univ) ∧
      (∀ i, IsClosed (Y i) ∧ IsCompact (Y i)) ∧
      ∀ i, Y i ⊆ {x | singularGap n i (s x)} := by
  apply compactClosedCover
  · intro j
    by_cases hj : (j : ℕ) = 0
    · simpa only [singularGap, ite_eq_left hj] using isOpen_lt continuous_const (hs (n - 1))
    · simpa only [singularGap, ite_eq_right hj] using isOpen_lt (hs (n - j)) (hs (n - j - 1))
  · apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨j, hj⟩ := hcor x
    exact mem_iUnion.mpr ⟨j, hj⟩

#print axioms singularGap_at_corank
#print axioms compactClosedSingularGapCover

end CriticalEmbedding.SignedPencils.P02
