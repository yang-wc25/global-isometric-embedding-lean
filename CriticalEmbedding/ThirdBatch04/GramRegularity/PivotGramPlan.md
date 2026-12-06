# C01.4.H4–H5 · Exact homogeneous zero set on a pivot chart

Proposed two-leaf continuation of the real and complex Gram calculation at lines 946–958, fixed TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The first statement is a finite algebraic identity over an arbitrary field. The second matches the real joint normal map in H3 to the original rank and Gram equations at exactly the same marked data. Both permit empty pivots and complements. Pending registration, only the statements and their source dependencies are proposed here.

Proposed file `CriticalEmbedding/ThirdBatch04/GramRegularity/PivotGramZero.lean` and namespace `CriticalEmbedding.ThirdBatch04.GramRegularity`. Import the original `RectangularPivot`, `RectangularSchurNormal`, `Mathlib.Data.Matrix.ColumnRowPartitioned` and `Mathlib.Logic.Equiv.Fin.Basic`. The two outputs are logically independent of H3's differentiation proof; the second must use the identical chart and column order to combine with H3 in a later application.

```lean
theorem gram_eq_zero_iff_pivotRows {K M N : Type*} [Field K]
    [Fintype M] [Fintype N] {c : ℕ}
    (P : Matrix M N K) (i : Fin c ↪ M) (j : Fin c ↪ N)
    (Q : Matrix N N K) (hpiv : (P.submatrix i j).det ≠ 0)
    (hr : P.rank ≤ c) :
    P * Q * P.transpose = 0 ↔
      (P.submatrix i id) * Q * (P.submatrix i id).transpose = 0

theorem rectangularRankAndGramZero_iff_jointZero {c m n : ℕ}
    (Q : Matrix (Fin (c + n)) (Fin (c + n)) ℝ)
    (z : RectPivotData c m n × RectBlock m n)
    (hz : z ∈ rectangularPivotOpen c m n) :
    let fullRows : Matrix (Fin c ⊕ Fin m) (Fin (c + n)) ℝ :=
      (Matrix.fromBlocks (Matrix.of z.1.1) (Matrix.of z.1.2.1)
        (Matrix.of z.1.2.2) (Matrix.of z.2)).submatrix
        id (finSumFinEquiv : Fin c ⊕ Fin n ≃ Fin (c + n)).symm
    let topRows : RectPivotData c m n × RectBlock m n →
        Matrix (Fin c) (Fin (c + n)) ℝ := fun w =>
      (Matrix.fromCols (Matrix.of w.1.1) (Matrix.of w.1.2.1)).submatrix
        id (finSumFinEquiv : Fin c ⊕ Fin n ≃ Fin (c + n)).symm
    (fullRows.rank = c ∧ fullRows * Q * fullRows.transpose = 0) ↔
      rectangularNormal z = 0 ∧ topRows z * Q * (topRows z).transpose = 0
```

**First leaf.** Let `R = P.submatrix i id`, `A = P.submatrix i j`, and `L = P.submatrix id j * A⁻¹`. `reconstructRectangularAtPivot P i j hpiv hr` gives `P = L * R` by associativity. Thus `P * Q * P.transpose = L * (R * Q * R.transpose) * L.transpose` even for nonsymmetric or singular `Q`. This establishes the reverse direction. For the forward direction, select row and column `i` in the full Gram matrix. `Matrix.submatrix_mul_equiv` with the contracted index equivalence `Equiv.refl N`, followed by `Matrix.transpose_submatrix`, identifies the restriction with `R * Q * R.transpose`. The distinct column selection `j` only identifies the pivot. Both Gram matrices still contract the entire original index `N` against precisely `Q`.

**Second leaf.** Write `e = finSumFinEquiv : Fin c ⊕ Fin n ≃ Fin (c+n)`. Use H4's first leaf directly on `fullRows`. Select `i = Function.Embedding.inl` and `j = Function.Embedding.inl.trans e.toEmbedding`. The resulting minor is the original upper-left block `Matrix.of z.1.1`; the selected row array is exactly `topRows z` (evaluate separately on each summand using `fromBlocks_apply₁₁`, `fromBlocks_apply₁₂` and `fromCols_apply_inl`, `fromCols_apply_inr`). This leaves `Q` on `Fin (c+n)` throughout. If the proof is instead written on the native sum-indexed block, pull the same `Q` back along `e` on both indices and use `Matrix.submatrix_mul_equiv`; a fresh unconnected `Q` would change the equation. `Matrix.rank_submatrix` for equivalences identifies the rank of `fullRows` with the rank of the native `fromBlocks`. `Matrix.rank_of_det_ne_zero` and `rank_submatrix_le` give `c ≤ fullRows.rank` on `hz`. The `.1` of `rectangularNormalChartSpec z hz` gives the opposite inequality exactly when the Schur residual vanishes. This is the `rank = c` consumer, with no symmetry or nondegeneracy hypothesis on `Q` at the set-equality step. H3 needs both extra hypotheses on `Q` for the normal differential.

Fixed sources: original `RectangularPivot.lean` blob `8c41be7da9f1f6c160e61022cbc6dbd2200aed16`, `RectangularSchurNormal.lean` blob `a96c618885316203c51db6f362157b9627b314db`; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `Mathlib/Data/Matrix/Mul.lean:1211`, `Mathlib/LinearAlgebra/Matrix/Rank.lean:236,302,326` and `Mathlib/Data/Matrix/ColumnRowPartitioned.lean:63`. Once proved, these equations identify the original zero set on a named pivot; the family of charts, the cost of a varying formal witness, and the numerical fiber estimate are separate steps.

## Registration and ownership

Main `2079beb53a14c2823de97c61bfa8e3a45544fe77`, complete nontruncated tree `7cdcabad69406f02601be2187eda6d60000e2b7b` (12625 entries), and the accumulated complete Issue 1 ledger (668 comments through `7461452140`) were checked. No matching declaration or `PivotGramZero.lean` path was found. The original C01.4, C02.1 and Coefficients continuation owners keep their parent nodes and original source paths. The exclusive new source is `ThirdBatch04/GramRegularity/PivotGramZero.lean`; the complete headers and imports are in `pivot-gram-declarations.txt`.

H4 is the field-generic selected-row identity `gram_eq_zero_iff_pivotRows`. H5 is the real chart identity `rectangularRankAndGramZero_iff_jointZero`. H5 depends on H4 and the original rectangular normal chart specification. Neither depends on the H3 differentiation proof. The H5 topRows function is literally the one frozen for H3 in `1cd68b060868be35f0c8db1619c878e752d39cab`, and Q remains indexed by the original `Fin (c+n)` throughout.

The original three roles have reviewed both headers and the two matrix factorizations. At registration, these files are text-only interfaces and a proof plan; no new Lean body or native validation is claimed. After publication and full readback, the proof must preserve both headers, reuse the existing reconstruction and Schur results, and pass strict author/native and independent checks, actual full type and axiom queries, and explicit/default Lake gates. No new public definitions, coordinate equivalence wrapper, dependency package or root integration is proposed.

For independent contract review, P with rows (0,1) and (0,2), first selected row and second selected column, and Q with rows (0,1),(0,0) gives a nonsymmetric singular form with both Gram matrices zero. Thus the arbitrary-Q statement is substantive and the selected row and column embeddings can differ. The rank input cannot be omitted: P=I_2, c=1 and Q=diag(0,1) has zero first-row Gram but nonzero full Gram. These are mathematical contract checks, not new accepted Lean examples or counterexamples to the paper.

On the actual pivot chart, H5 proves rank exactly c rather than only an upper bound: the nonzero pivot supplies the lower bound. H3 separately supplies its symmetry and nondegeneracy requirements on Q for normal rank. A chart cover, moving formal witnesses, the same numerical/raw parameter lifts and the common numerical fiber estimate remain external producer obligations.
