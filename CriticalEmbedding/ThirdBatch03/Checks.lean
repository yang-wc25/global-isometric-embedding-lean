import CriticalEmbedding.ThirdBatch03.RectangularLossTwo
import CriticalEmbedding.ThirdBatch03.SparseKernelBridge

/-! Independent type, axiom, and boundary checks for the short-support rank test. -/

namespace CriticalEmbedding.ThirdBatch03

open Set MeasureTheory CriticalEmbedding.Incidence
open scoped ContDiff

example
    {p n j : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (U : Set X) (hU : IsOpen U)
    (a : (Fin p → ℝ) × X → (Fin n → Fin j → ℝ))
    (ha : ContDiffOn ℝ ∞ a (univ ×ˢ U))
    (hsub : ∀ (z : (Fin p → ℝ) × X), z.2 ∈ U →
      (Matrix.of (a z)).rank + 2 ≤ j →
      Function.Surjective (fderiv ℝ (fun q => a (q, z.2)) z.1))
    (hdim : ∀ r : ℕ, r ≤ n → r + 2 ≤ j →
      Module.finrank ℝ X < (n - r) * (j - r)) :
    volume (Prod.fst '' {z : (Fin p → ℝ) × X |
      z.2 ∈ U ∧ (Matrix.of (a z)).rank + 2 ≤ j}) = 0 :=
  rectangularLossTwo_projection_null U hU a ha hsub hdim

example
    {n d j r : ℕ} (hd : 4 * d < n + 4)
    (hj : j ≤ 2 * d) (hr : r + 2 ≤ j) :
    n < (n - r) * (j - r) :=
  short_support_rank_codimension hd hj hr

example
    {p n j d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hX : Module.finrank ℝ X = n)
    (hd : 4 * d < n + 4) (hj : j ≤ 2 * d)
    (U : Set X) (hU : IsOpen U)
    (a : (Fin p → ℝ) × X → (Fin n → Fin j → ℝ))
    (ha : ContDiffOn ℝ ∞ a (univ ×ˢ U))
    (hsub : ∀ (z : (Fin p → ℝ) × X), z.2 ∈ U →
      (Matrix.of (a z)).rank + 2 ≤ j →
      Function.Surjective (fderiv ℝ (fun q => a (q, z.2)) z.1)) :
    volume (Prod.fst '' {z : (Fin p → ℝ) × X |
      z.2 ∈ U ∧ (Matrix.of (a z)).rank + 2 ≤ j}) = 0 :=
  rectangularLossTwo_projection_null_of_short_support hX hd hj U hU a ha hsub

example
    {ι κ : Type*} [Fintype ι]
    (P : Matrix κ ι ℝ) (S : Finset ι)
    (h : S.card ≤ (P.submatrix id (fun i : S => (i : ι))).rank + 1) :
    Module.finrank ℝ (Funded.supportedFirstKernel P (S : Set ι)) ≤ 1 :=
  supportedFirstKernel_finrank_le_one_of_columnRank P S h

example
    {ι : Type*} [Fintype ι] {n : ℕ}
    (P : Matrix (Fin n) ι ℝ) (d : ℕ)
    (h : ∀ S : Finset ι, 2 ≤ S.card → S.card ≤ 2 * d →
      S.card ≤ (P.submatrix id (fun i : S => (i : ι))).rank + 1) :
    UniqueShortNull P d :=
  uniqueShortNull_of_columnRanks P d h

-- Zero or one column precludes loss of two, even on a host of arbitrary dimension.
example {p n j : ℕ} (hj : j ≤ 1) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (U : Set X) (hU : IsOpen U)
    (a : (Fin p → ℝ) × X → (Fin n → Fin j → ℝ))
    (ha : ContDiffOn ℝ ∞ a (univ ×ˢ U)) :
    volume (Prod.fst '' {z : (Fin p → ℝ) × X |
      z.2 ∈ U ∧ (Matrix.of (a z)).rank + 2 ≤ j}) = 0 :=
  rectangularLossTwo_projection_null U hU a ha
    (fun _ _ h => by omega) (fun _ _ h => by omega)

-- At n = 1, j = 2 the offending rectangular stratum has the empty pivot.
-- The dimension bill is still strict even though the matrix has more columns than rows.
example : 1 < (1 - 0) * (2 - 0 : ℕ) :=
  short_support_rank_codimension (n := 1) (d := 1) (j := 2) (r := 0) (by decide) (by decide) (by decide)

-- Replacing the strict tail bound by a weak one would admit an equal-dimensional stratum.
example : 4 * 2 = 4 + 4 ∧ ¬ (4 < (4 - 2) * (4 - 2 : ℕ)) := by decide

-- A single supported column needs no rank lower bound, for an arbitrary row type.
example {κ : Type*} (P : Matrix κ (Fin 1) ℝ) :
    Module.finrank ℝ (Funded.supportedFirstKernel P (Set.univ : Set (Fin 1))) ≤ 1 := by
  have hset : ((Finset.univ : Finset (Fin 1)) : Set (Fin 1)) = Set.univ := Finset.coe_univ
  rw [← hset]
  exact supportedFirstKernel_finrank_le_one_of_columnRank P Finset.univ (by simp)

-- The empty support budget never requires a submatrix test.
example {ι : Type*} [Fintype ι] {n : ℕ} (P : Matrix (Fin n) ι ℝ) :
    UniqueShortNull P 0 :=
  uniqueShortNull_of_columnRanks P 0 (fun _ h₂ h₀ => by omega)

-- The elected scalar is nonzero and multiplies the first actual kernel vector.
example {ι : Type*} [Fintype ι] {n : ℕ} (P : Matrix (Fin n) ι ℝ) (d : ℕ)
    (h : ∀ S : Finset ι, 2 ≤ S.card → S.card ≤ 2 * d →
      S.card ≤ (P.submatrix id (fun i : S => (i : ι))).rank + 1)
    (u v : ι → ℝ) (hu : IsShortNull P d u) (hv : IsShortNull P d v) :
    ∃ c : ℝ, c ≠ 0 ∧ v = c • u :=
  uniqueShortNull_of_columnRanks P d h u v hu hv

section
set_option pp.universes true
#check @rectangularLossTwo_projection_null
#check @short_support_rank_codimension
#check @rectangularLossTwo_projection_null_of_short_support
#check @supportedFirstKernel_finrank_le_one_of_columnRank
#check @uniqueShortNull_of_columnRanks
end

#print axioms rectangularLossTwo_projection_null
#print axioms short_support_rank_codimension
#print axioms rectangularLossTwo_projection_null_of_short_support
#print axioms supportedFirstKernel_finrank_le_one_of_columnRank
#print axioms uniqueShortNull_of_columnRanks

end CriticalEmbedding.ThirdBatch03
