# Frozen local interfaces for ThirdBatch03

Phase 1 declarations only. They are not Lean proofs and have not yet been compiled.
Any type correction must be documented before proof acceptance; no premise may be weakened or added silently.

## RectangularLossTwo.lean

```lean
import CriticalEmbedding.Coefficients.Continuation.RectangularMinorCover
import CriticalEmbedding.Coefficients.Continuation.RectangularRankIncidence

namespace CriticalEmbedding.ThirdBatch03
open Set MeasureTheory
open scoped ContDiff

theorem rectangularLossTwo_projection_null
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
      z.2 ∈ U ∧ (Matrix.of (a z)).rank + 2 ≤ j}) = 0

theorem short_support_rank_codimension
    {n d j r : ℕ} (hd : 4 * d < n + 4)
    (hj : j ≤ 2 * d) (hr : r + 2 ≤ j) :
    n < (n - r) * (j - r)

theorem rectangularLossTwo_projection_null_of_short_support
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
      z.2 ∈ U ∧ (Matrix.of (a z)).rank + 2 ≤ j}) = 0

end CriticalEmbedding.ThirdBatch03
```

## SparseKernelBridge.lean

```lean
import CriticalEmbedding.Incidence.Interfaces
import CriticalEmbedding.Incidence.ShortNullReduction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

namespace CriticalEmbedding.ThirdBatch03
open CriticalEmbedding.Incidence

theorem supportedFirstKernel_finrank_le_one_of_columnRank
    {ι κ : Type*} [Fintype ι]
    (P : Matrix κ ι ℝ) (S : Finset ι)
    (h : S.card ≤ (P.submatrix id (fun i : S => (i : ι))).rank + 1) :
    Module.finrank ℝ (Funded.supportedFirstKernel P (S : Set ι)) ≤ 1

theorem uniqueShortNull_of_columnRanks
    {ι : Type*} [Fintype ι] {n : ℕ}
    (P : Matrix (Fin n) ι ℝ) (d : ℕ)
    (h : ∀ S : Finset ι, 2 ≤ S.card → S.card ≤ 2 * d →
      S.card ≤ (P.submatrix id (fun i : S => (i : ι))).rank + 1) :
    UniqueShortNull P d

end CriticalEmbedding.ThirdBatch03
```

The `κ` row type in the first bridge is intentionally arbitrary; the column type is finite, so the matrix map has a finite-dimensional domain. No separate decidable-equality hypothesis is exposed.
