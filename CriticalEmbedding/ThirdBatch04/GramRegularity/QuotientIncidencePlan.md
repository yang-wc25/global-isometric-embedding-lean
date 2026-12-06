# H9: original Gram incidence on a parameter domain with bounded form rank

This is the phase-one plan registered in
[Issue comment 7463008429](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7463008429).
It has no canonical proof body or native result at this publication. It is
a separate successor after H7 and H8 and does not delay or modify the
fourteen-declaration integration plan. The existing global target remains
unchanged. The published All/Checks still enumerate ten accepted declarations.

The registration audit used main
`33b2f9620c29ed88acf9d243ae0152de43617918`, its complete 13141-entry tree and
764 Issue comments through 7462968985. The original reuse agent independently
read the full 66173-byte latest comment increment. All three original roles
reviewed the complete 942-byte header (SHA256
`3b6a3c9ac10c08e6bf6f6653a5a9f0963e7beae5fce5c99e47fb0d430b2d89b9`).
Only `CriticalEmbedding/ThirdBatch04/GramRegularity/QuotientIncidence.lean`
is the new canonical source path; all intermediate lemmas remain private.

Complete frozen declaration in the existing GramRegularity namespace:

```lean
theorem gramOriginalRankBoundedBadProjectionNull {p a v r : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (D : (Fin p → ℝ) × X → Matrix (Fin v) (Fin v) ℝ)
    (P : (Fin p → ℝ) × X → Matrix (Fin a) (Fin v) ℝ)
    (hD : ContDiffOn ℝ ∞ D U) (hP : ContDiffOn ℝ ∞ P U)
    (hsymm : ∀ z ∈ U, (D z).IsSymm)
    (hrank : ∀ z ∈ U, (D z).rank ≤ r)
    (hlift : ∀ z ∈ U, (D z).rank = r →
      P z * D z * (P z).transpose = 0 →
      ∀ W : Matrix (Fin a) (Fin v) ℝ, ∃ δ : Fin p → ℝ,
        fderiv ℝ D z (δ, 0) = 0 ∧ fderiv ℝ P z (δ, 0) = W)
    (hfee : ∀ c : ℕ, c ≤ a → 2 * c ≤ r →
      Module.finrank ℝ X < (a - c) * (r - c) + c * (c + 1) / 2) :
    volume (Prod.fst '' {z : (Fin p → ℝ) × X | z ∈ U ∧
      (D z).rank = r ∧ P z * D z * (P z).transpose = 0}) = 0
```

The conclusion is the literal original P D Pᵀ equation on the actual
rank-r part of the supplied domain. The form is allowed to be degenerate in
the original v-dimensional space. Both D and P may depend on raw parameters
and marks; the input supplies one and the same raw delta fixing dD and
realizing any requested dP at each original bad mark.

## Why the global rank bound is explicit

The hypotheses hsymm and hrank hold on all of U, not only at the final
rank-r bad marks. This is a theorem for an actual smooth form family whose
rank is bounded on its parameter domain. A caller using a rank-stratum
parameterization must prove these facts for that same family and pay every
parameter coordinate in X. No chart of the singular rank locus or its
dimension is assumed to have been produced by this statement.

This condition addresses the precise obstruction in the H8 plan. For
D=I₂, r=1, the first principal pivot and P=(0,1), the quotient Q=1,Y=0
would give an extra quotient bad point with original Gram equal to one.
Such a D violates hrank. On the present U and a nonzero r-principal
pivot, the pivot gives rank D≥r and hrank gives rank D=r. H7 then gives
the actual Gram equality at every point of that pivot window. Hence every
quotient bad point used by H8 is an original bad point where hlift applies.

This explicit family-level condition is not a proposed amendment to
Theorem 1. It is a required producer obligation in the original rank
decomposition. Arbitrary D families without this condition still need a
separately justified relative-incidence treatment.

## Existing inputs

- H7 symmetricGramQuotientFamilyAtPivot, on the original D and P. Its exact
  family is ((D[i,i])⁻¹, P D[:,i]). It provides smoothness on its pivot
  window, symmetry/nondegeneracy, the full Gram identity for every P, and
  one left inverse L of D[:,i] with actual joint derivative
  dFamily(D,P)(0,ZL)=(0,Z).
- H8 gramNondegenerateBadProjectionNull, for the same actual quotient family
  and its whole homogeneous Gram bad set.
- Original Phase1Check.existsPrincipalPivot, source
  CriticalEmbedding/Coefficients/Checks/PrincipalPivot.lean, Git blob
  58e64a038d945a184bc5738519049d691f0e1377.
- Mathlib Continuous.matrix_submatrix and Continuous.matrix_det (Topology.Instances.Matrix), ContinuousOn.isOpen_inter_preimage, matrix rank of a nonzero determinant,
  rank_submatrix_le, smooth composition and product derivative, and the
  existing outer-measure union lemmas.

No smoothly varying left inverse is required. L is selected only at a
given point to lift a given tangent direction. No matrix inverse
regularity is re-proved.

## Fine proposed dependency graph

| Step | Dependencies | Output |
|---|---|---|
| H9.1 | Matrix submatrix linear map and determinant continuity; hD on open U | For each fixed embedding i:Fin r↪Fin v, U_i=U∩D⁻¹{det D[i,i]≠0} is open. |
| H9.2 | H7 smooth family; hD/hP | The actual Q_i and Y_i are smooth on the same U_i. |
| H9.3 | Nonzero pivot rank; rank_submatrix_le; hrank | Every point of U_i has actual rank D=r. |
| H9.4 | H7; hsymm/hrank; H9.3 | On U_i, Q_i is symmetric and nondegenerate, and P D Pᵀ=Y_i Q_i Y_iᵀ for the same original P. Both zero equations are equivalent. |
| H9.5 | H7 pointwise left inverse and joint derivative; H9.2–H9.4; hlift | Given Z, use W=ZL once in the original hlift, then compose actual derivatives to get one delta with dQ_i=0 and dY_i=Z. |
| H9.6 | H8; H9.1–H9.5; the same fee | Each actual quotient bad set on U_i has null raw projection. |
| H9.7 | Original principal pivot existence at rank D=r; H9.4 | Every original bad point lies in one of these same quotient bad sets. |
| H9.8 | H9.6/H9.7; measure_iUnion_null and measure_mono_null | The original rank-r Gram bad set has null projection. |

The embeddings form a finite type even if it is empty. If r>v, there are no
rank-r bad points; no extra r≤v input should be added. The empty sample or
r=0 boundaries retain the c=0 fee, which cannot be strictly positive for a
finite-dimensional marked source of nonnegative dimension.

## Source and validation boundaries

This is a real chart statement for the manuscript's fixed-rank
nondegenerate-quotient count (fixed paper commit
60a95780c6dbbfca98a43b67b6837965cf17ff1d, lines 946–966).
It does not select numerical data, produce the marked rank-stratum charts,
prove the dimension fee, or establish the all-complex-plane exclusion.

The three original roles have reviewed the full header and actual API chain,
and the latest-main/Issue check and registration precede this publication.
Before any canonical body, this graph and complete header must be fully read
back by the coordinator and independent reviewer. Only the coordinator then
writes this owned source. H7 and H8 need their own real native and independent
acceptance before this dependent source is accepted or published. No new
native queue, team, child agent or automatic task is part of this step.

Useful later consumers: D=diag(1,0) with an unrestricted original 1×2 sample
and no continuous mark (the actual bad condition is its first coordinate
being zero); and a=2,v=2,r=1,p=4,X=ℝ with u(t)=(1−t,t), D=u uᵀ and four
free entries of P. The latter family has rank one everywhere, its two
principal pivots respectively disappear at t=1 and t=0, and the only
admissible c=0 has fee two, strictly greater than the one marked dimension.
Nonzero rank-one bad samples occur at both endpoints, so both principal
windows have a real role. Empty-pivot/r>v boundaries and D=I₂/r=1 test the
explicit rank-bound hypothesis. An a=1,r=1 family with a one-dimensional
mark would not meet the fee and must not be presented as a valid consumer.
