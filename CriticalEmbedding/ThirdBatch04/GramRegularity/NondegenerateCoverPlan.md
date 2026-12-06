# H8: the actual nondegenerate homogeneous Gram bad set

## Status, scope and source

This is the phase-one plan for one complementary successor in the existing
GramRegularity dependency graph, registered in
[Issue comment 7462575029](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7462575029).
It has no canonical proof body or native result at this plan's publication. The preceding H3–H6 fourteen-theorem
gate remains the first integration target; this proposal does not change its
frozen inputs or enlarge that aggregate.

Node: C01.4.H8. Owned source:
`CriticalEmbedding/ThirdBatch04/GramRegularity/NondegenerateCover.lean`.
Sole public name:
`CriticalEmbedding.ThirdBatch04.GramRegularity.gramNondegenerateBadProjectionNull`.
All chart bookkeeping remains private. No original C01.4/C02.1/C02.4 ownership,
global entry point, package configuration, or another window's path changes.

The fixed manuscript is commit
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 946–966. This step assembles
the real nonempty isotropic rank strata after the local normal calculation.
It does not assert the all-complex-plane exclusion or numerical
specialization.

The registration audit used main
`8af627fbbff082f9bf6f72f49736efc8788897ed`, its complete 13072-entry tree,
and 742 Issue comments through 7462560929. The three original direct agents
independently reviewed the complete 892-byte header (SHA256
`3c648e745b5ebb38e9a691f2b16d719caa31910cd7d63973b584bb3da1fcde82`).
The published pure-rank cover and other owners' original nodes remain theirs.

## Complete frozen statement

```lean
theorem gramNondegenerateBadProjectionNull {p a r : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (Q : (Fin p → ℝ) × X → Matrix (Fin r) (Fin r) ℝ)
    (Y : (Fin p → ℝ) × X → Matrix (Fin a) (Fin r) ℝ)
    (hQ : ContDiffOn ℝ ∞ Q U) (hY : ContDiffOn ℝ ∞ Y U)
    (hlift : ∀ z ∈ U, (Q z).IsSymm → (Q z).det ≠ 0 →
      Y z * Q z * (Y z).transpose = 0 →
      ∀ Z : Matrix (Fin a) (Fin r) ℝ, ∃ δ : Fin p → ℝ,
        fderiv ℝ Q z (δ, 0) = 0 ∧ fderiv ℝ Y z (δ, 0) = Z)
    (hfee : ∀ c : ℕ, c ≤ a → 2 * c ≤ r →
      Module.finrank ℝ X < (a - c) * (r - c) + c * (c + 1) / 2) :
    volume (Prod.fst '' {z : (Fin p → ℝ) × X | z ∈ U ∧
      (Q z).IsSymm ∧ (Q z).det ≠ 0 ∧
      Y z * Q z * (Y z).transpose = 0}) = 0
```

The same actual Q, Y, parameter and marked source occur in both the lift input
and the literal bad set. Q need only be symmetric and nondegenerate at the bad
marks. U may couple parameters and marks. The conclusion is outer volume,
without an assumed measurable projected set. All marked variables must be
included in X and paid for by its real finrank.

No rank, pivot, chosen subspace, codimension, local chart cover or normal
submersion is supplied as an extra hypothesis. The rank/pivot decomposition
is produced from the actual Y. The stated finite family of numerical
inequalities is the exact fee input; a later arithmetic producer must pay it.
The fee includes c=0. If a or r is zero, its strict inequality is impossible
for an ordinary finite-dimensional X; this boundary is retained without a
positivity premise being silently added.

## Reuse inventory and boundary

- H6 `gramHomogeneousRankBadProjectionNull`: the actual rank/Gram bad-set
  projection on a named original rectangular pivot chart. Its final source
  must pass the author and independent native gates before H8 is accepted.
- H4 `gram_eq_zero_iff_pivotRows`: the original full Gram equation restricts
  to the actual independent selected rows. It is consumed with the actual
  rank-sized minor; no new Gram reconstruction is introduced.
- H2 `isotropicFrame_rank_and_normalRank`: on those same independent rows
  and the same Q, it gives 2*c ≤ r. No dimension estimate is assumed.
- Original `existsInvertibleRectangularPivot`, source
  `RectangularMinorCover.lean`, blob
  `35d056f0de41208c2c33aa07207121bb59d48330`: a genuine rank-sized minor,
  including rank zero.
- Original `regroupRectangular` and `regroupRectangular_surjective`, source
  `RectangularRankIncidence.lean`, blob
  `0a01094449bd7e91c2e6a38d3190d425922dd545`: exactly the existing block
  coordinate grouping and its surjectivity.
- Pinned Mathlib `Matrix.reindexLinearEquiv`, finite-dimensional
  `LinearEquiv.toContinuousLinearEquiv`, `Equiv.Perm.exists_extending_pair`,
  `Matrix.rank_submatrix`, `Matrix.rank_submatrix_le`,
  `Matrix.rank_of_det_ne_zero`, `Matrix.submatrix_mul_equiv`,
  `Matrix.transpose_submatrix`, `Matrix.det_submatrix_equiv_self`,
  `measure_iUnion_null`, and `measure_mono_null`.

ThirdBatch03's published `rectangularLossTwo_projection_null` (source blob
`ef9c6038307c5734a49997c9518f43359d863a0b`) is the existing all-pivot cover for
a different, rank-only bad set. It has no Gram term or moving ancillary form
and cannot supply H8's extra triangular normal fee. Its five chart helpers
are private. H8 therefore uses the original public block grouping and
Mathlib's public reindex linear equivalence and Matrix.ofLinearEquiv directly, and the existing
permutation-extension theorem at the coverage step. It neither republishes
that rank-loss theorem nor asks its owner to alter a frozen module.

H7's actual original-(D,P) quotient family is independent of H8. A future
degenerate-form consumer must prove that the subset to which it applies H8
really satisfies H8's lift input. In particular a lift known only at
rank(D)=r and P D Pᵀ=0 does not automatically hold at every point of the
larger quotient-Gram bad set. One must supply an appropriate fixed-rank
marked family, prove the required equality on its host, or use a separately
proved relative-incidence argument. H8 itself adds no such assumption.
For example, with ambient D=I₂, requested rank r=1, the first principal
pivot and P=(0,1), the quotient readout is Y=0 with Q=1 although the
original rank is two and P D Pᵀ=1. A constant such family has a vacuous
lift premise on its original rank-one bad set, but no onto derivative on
the additional quotient bad points. This is an interface counterexample,
not a counterexample to the manuscript.

## Exact chart identities

For an admissible c, let m=a-c and n=r-c. Use row and column equivalences

`e : (Fin c ⊕ Fin m) ≃ Fin a`,
`f : (Fin c ⊕ Fin n) ≃ Fin r`.

Let `g : Fin (c+n) ≃ Fin r := finSumFinEquiv.symm.trans f`.
Read Y through

`regroupRectangular c m n ((Matrix.reindexLinearEquiv ℝ ℝ e.symm f.symm) Y)`.

When Lean requires the function-valued RectBlock carrier explicitly, use
the inverse of the existing `Matrix.ofLinearEquiv ℝ`, upgraded to the same
continuous linear equivalence in finite dimension, before regrouping. This
preserves the original elementwise/Pi norm and does not add a new API.

The form on the original H6 column convention is exactly
`Q' = Q.submatrix g g`, and the literal fullRows in H6 is exactly
`Y.submatrix e g`. Reindexing only Y would give the wrong Gram equation.
Two applications of `Matrix.submatrix_mul_equiv` yield

`fullRows * Q' * fullRows.transpose = (Y * Q * Y.transpose).submatrix e e`.

The column and row equivalences give both directions of the zero equation,
form symmetry, determinant nonvanishing and the unchanged sample rank.
These are identities for the same actual values, not a chosen equivalent
form or a new sample.

## Fine dependency graph

| Step | Dependencies | Independently checkable output |
|---|---|---|
| H8.1 | Mathlib reindex linear equivalence; original regroup | The fixed rectangular readout is continuous linear and onto. |
| H8.2 | Matrix reindex/transpose/multiplication/determinant APIs | The literal fullRows, rank, symmetry, nondegeneracy and full Gram identities above, including reverse implications. |
| H8.3 | H8.1–H8.2; actual Q/Y smoothness | The reindexed Q and grouped Y are smooth on the original U. |
| H8.4 | H8.1–H8.3; the one original hlift | At a chart bad mark, an arbitrary block variation is obtained by one delta that also fixes Q'. |
| H8.5 | H8.2–H8.4; H6; the fee for c | The actual chart bad-set parameter projection has outer volume zero. |
| H8.6 | Original rank-sized minor; rank APIs; H4; H2 | For each actual bad Y, c=rank Y satisfies c≤a and 2*c≤r. |
| H8.7 | H8.6; Mathlib permutation extension | Actual pivot row/column embeddings extend to e/f, placing that same bad mark in an H8.5 chart. |
| H8.8 | H8.5 and H8.7; countable-union nullity | The literal original full bad-set projection is null. |

H8.1 and H8.2 are independent; H8.6 can be checked separately from the
derivative transfer. For H8.4, choose the requested full matrix variation
using H8.1's surjectivity, then apply the original common lift once.
The chain rule sends its two actual derivative identities to the grouped
readout and reindexed form. Separate surjectivity claims do not suffice.

For H8.6, a rank-sized nonzero minor with row/column embeddings i,j gives
B=Y.submatrix i id. The selected minor has rank c, hence B has rank c.
H4 sends the original Gram zero equation to B Q Bᵀ=0. H2 then supplies the
claimed isotropic bound with the same nondegenerate Q.

The cover may be expressed in Lean using the countable type
`{c : ℕ // c ≤ a ∧ 2*c ≤ r}` and the finite types of e and f.
Every chart has the same raw parameter space and X; no dimension is
discarded by the union. This is exactly the existing outer-measure nullity
machinery, not a new general transversality theorem.

## Review and acceptance

The latest-main and Issue ownership check and registration precede this
publication. Before proof bodies, publish this full header and graph and
fully read both back. Only the original theorem-proof agent then implements
the owned source; no new team, child agent or automatic task is started.

Acceptance requires a strict native source check, a separate full-type
consumer, actual per-theorem `#print axioms`, and independent recompilation
from an initially empty project object prefix. Native work uses the original
shared lock, Lean 4.35.0, the existing pins, and one thread.

Useful independent consumers include:

- a=1,r=2 with constant diag(1,-1) and the unrestricted two-coordinate row:
  the actual bad set is the union of the two null lines, and the fee is one;
- a=2,r=2 with the same form and unrestricted full 2×2 sample: both the
  rank-zero and rank-one strata occur, and every admissible fee exceeds one;
- an empty dimension, retaining the impossible fee explicitly rather than
  adding a hidden nonempty premise;
- the known varying-Q example T=(s,t),
  Q=[[0,t],[t,-2s]] on (1,2)²: TQTᵀ vanishes identically while dT is onto,
  but no common ancillary-preserving lift exists. This checks why the
  original conjunction on the same delta must remain.

These are tests of this conditional real incidence statement, not verified
counterexamples to the manuscript or a proof of its global theorem.
A source candidate or one author success does not increment the accepted
public theorem count. The fourteen-declaration packet and G4 export
maintenance remain separate, with their own immutable inputs and receipts.
