# C01.4.H3 · Joint real Schur and Gram normal

For the rank-c sample in the nondegenerate quotient in manuscript lines
946–958, put a=c+m and r=c+n. Use the original real rectangular chart
`RectPivotData c m n × RectBlock m n`. Its block entries are `((A,(B,C)),E)`.
One new public declaration can give both the exact range and its numerical
dimension. This is a proposed signature only.

```lean
namespace CriticalEmbedding.ThirdBatch04.GramRegularity

open CriticalEmbedding.Coefficients.Continuation
open scoped Matrix.Norms.Elementwise

theorem rectangularSchurGramFDeriv_range_finrank {c m n : ℕ}
    (Q : Matrix (Fin (c + n)) (Fin (c + n)) ℝ)
    (hQ : Q.IsSymm) (hdet : Q.det ≠ 0)
    (z : RectPivotData c m n × RectBlock m n)
    (hz : z ∈ rectangularPivotOpen c m n) :
    let topRows : RectPivotData c m n × RectBlock m n →
        Matrix (Fin c) (Fin (c + n)) ℝ := fun w =>
      (Matrix.fromCols (Matrix.of w.1.1) (Matrix.of w.1.2.1)).submatrix
        id (finSumFinEquiv : Fin c ⊕ Fin n ≃ Fin (c + n)).symm
    let joint := fun w : RectPivotData c m n × RectBlock m n =>
      (rectangularNormal w, topRows w * Q * (topRows w).transpose)
    let R := LinearMap.range (fderiv ℝ joint z).toLinearMap
    R = (⊤ : Submodule ℝ (RectBlock m n)).prod
        (selfAdjointMatricesSubmodule (1 : Matrix (Fin c) (Fin c) ℝ)) ∧
      Module.finrank ℝ R = m * n + c * (c + 1) / 2

end CriticalEmbedding.ThirdBatch04.GramRegularity
```

## Actual hypotheses

On the pivot-open set A has nonzero determinant. It is the c-by-c
initial-column submatrix of T=topRows(z), so T has rank c. Right
multiplication by the same invertible Q gives rank(TQ)=c. This derives
the input to H1; it is unnecessary to postulate an independent frame.
Symmetry makes the second derivative component symmetric. Nondegeneracy
of Q is the manuscript's quotient assumption; the rank calculation
technically only needs rank(TQ)=c at this point. Q is fixed in both
components of the derivative and contributes no parameter dimension.

The range formula holds at every point of the open pivot chart. It requires
neither rank(P)=c, Schur(z)=0, nor the homogeneous equation. To use it as
a *normal at a zero*, the application separately supplies joint(z)=0. To
identify those zeros with a particular original incidence, one must prove
the algebraic equivalence described below. Empty pivots and either empty
complement are admissible.

## Minimal dependencies

1. Use the original `rectangularNormal`, `isOpen_rectangularPivot`,
   `contDiffOn_rectangularNormal` and `fderiv_rectangularNormal_vertical`
   from `CriticalEmbedding.Coefficients.Continuation.RectangularSchurNormal`
   (blob `a96c618885316203c51db6f362157b9627b314db`). The selected rows
   use Mathlib `Matrix.fromCols` from `Mathlib.Data.Matrix.ColumnRowPartitioned`
   and `finSumFinEquiv` from `Mathlib.Logic.Equiv.Fin.Basic`. This conversion
   is just the fixed standard coordinate order for H1's Fin-indexed domain.
   No template or alternative chart representation is required.
2. At T use the proposed H1, `gramFDeriv_range_of_fullRowRank`, and the
   proven G4, `symmetricMatrix_finrank`. For a symmetric H, use H1 to
   choose a variation Z with Gram derivative H. Split Z along its first c
   and last n columns; change just A and B by these two blocks. The bottom
   two blocks are initially fixed. Let V₀ be the actual derivative of the
   Schur residual on this variation. For a requested Schur output V, add
   (0,V−V₀) in the original chart. The existing vertical identity gives
   the correction V−V₀, while the selected rows remain fixed in this
   second direction. Linearity of the derivative gives the pair (V,H).
3. For the reverse inclusion use the chain rule and H1 on arbitrary top
   variations. Smoothness of row assembly follows from finite linear
   coordinate reindexing; the polynomial Gram map is smooth. The top
   coordinate projection admits the explicit split variation of step 2.
   Use `Submodule.prodEquiv`, `Module.finrank_prod`, the finite Pi-space
   dimensions and G4 to compute the rank. No H2 or measure projection
   theorem is required by this local derivative statement.

## Subsequent algebraic incidence identification

On this chart, `rectangularRankIffSchurZero` over an arbitrary field
identifies rank(P) ≤ c with S=0; the pivot gives the reverse lower rank
bound. Under S=0, `reconstructRectangularAtPivot` expresses the whole
matrix as P=LT with L=P[:,j]A⁻¹ and top rows T. Thus
PQPᵀ=L(TQTᵀ)Lᵀ. Conversely TQTᵀ is the chosen principal row-and-row
submatrix of PQPᵀ even off the rank stratum. These two directions identify
the original Gram-zero test with the selected-row Gram-zero test on S=0.
They are future algebraic adapters and are not premises of H3. The
quotient form must be carried into the same column order on both sides if
one starts from a nonstandard pivot on the original matrix.

H3 treats the actual real block chart with one fixed nondegenerate Q.
A chosen-minor chart cover, passage from the original D to its varying
quotients, image stratification and the later numerical specialization
are separate obligations. The old analytic Schur results are real, so
this candidate does not yet produce a complex codimension estimate.

## Phase-one registration and fixed boundaries

The baseline main is `e4e77477c01763ebb5523aa1348473903bdeae1c`, complete nontruncated tree `496d3acbcfbb4a6ede3f92462440428f5bee22d8` (12476 entries). The entire accumulated Issue 1 ledger contains 656 comments through `7461159344`; there is no matching public name or `SchurGram.lean` claim. Shared instructions, public root and package pins are unchanged. This extends the original C01.4 graph and its C02.1 consumer in the already owned ThirdBatch04/GramRegularity path, with no transfer of either parent node or any original chart/avoidance producer.

The sole proposed source is `SchurGram.lean`. The complete signature and imports are in `schur-gram-declaration.txt`. The original affine packet is published at `4de6e08e7730b58b10643f4c2e6af3dbc7e8c3ca`; all 53 packet files were fully read back, then explicit/default Lake and strict eight-theorem queries actually passed again. H1/H2 were planned in `dbfdf3531fce194793aaf7dc8081da27004fa187`; their final source blob `4d008e159d8d62c6d36d33a61efbe97fb890c7a1` has passed author and independent source validation and awaits publication with its ten-declaration aggregate. H3 uses the stated H1, not an unproved substitute.

All three roles have reviewed the full H3 header and the simultaneous-direction argument. There are no H3 proof bodies or compile claims at this registration. Publish and read back this plan before implementation. Private continuous-linear coordinate maps may be used for the fixed row assembly and its explicit right inverse. The public statement must keep this exact top-row order, fixed Q, pivot-open set, actual Frechet derivative and product submodule. No symmetry-space alias, second Schur chart, or package change is introduced.

Validate the final source with strict native Lean, its complete signature and actual kernel axioms, a separately rebuilt consumer, and the updated explicit/default Lake targets. Include the empty pivot and complementary blocks. A later incidence consumer must additionally identify the actual bad set in these coordinates and pay for every ancillary and marked variable; H3 itself is not that producer.
