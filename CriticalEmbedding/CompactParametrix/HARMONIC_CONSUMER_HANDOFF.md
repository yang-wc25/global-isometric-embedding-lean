# From the Hardy–Koszul blocks to the equivariant index

B04's local `k5-build02` built `HilbertKoszul` in 2877 Lake jobs, and `k5-axioms02` exited successfully. Its `hilbertKoszulDelta` is the actual bounded sum of shifts tensored with coordinate contractions on `HardySpace m ⊗[ℂ] ExteriorHilbert m`. Its adjoint uses the coordinate creation operators. Publication of that K5 source was still unconfirmed at this review. The B03 exterior adjoint and tensor-completeness inputs had already reached main at `551883148319e1b8760d36deb85f3b2c50b9b72f`. The earlier `HARMONIC_REUSE.md` records the first K5 build as it stood at that review.

## The finite total-degree block

Let `Q_d` denote B04's planned orthogonal projection onto total Hardy-plus-exterior degree `d`. To apply `polynomialKoszul_closed_exact_homogeneous`, B04 needs a polynomial preimage **in that same degree** for each vector in `Q_d.range`. Global density supplies norm approximations. The homotopy takes an exact polynomial input, so a proof identifying the finite block image, or proving the image dense inside that same finite-dimensional block and closed there, is needed. The operator commutation with `δ` and `δ.adjoint` then carries a harmonic vector to a harmonic vector in each block.

For `d > 0`, choose such a polynomial preimage of `Q_d x`. The intertwining equality `polynomialHilbertKoszulMap_delta` and injectivity transfer closedness to the preimage. Polynomial exactness supplies a primitive, whose image places `Q_d x` in the actual range of `δ`. The harmonic kernel identity gives `Q_d x ∈ δ.adjoint.ker`, and `ContinuousLinearMap.orthogonal_range` identifies that kernel with `δ.rangeᗮ`. Thus `Q_d x = 0`. The proof still needs B04's joint detection by total degree, the degree-zero constants, and the action on the vacuum to identify the genuine even and odd kernels. [Mathlib adjoint and range](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L199)

## Even-to-odd compression

For a genuine bounded idempotent `P`, Mathlib already provides
`ContinuousLinearMap.IsIdempotentElem.isClosed_range`. Its proof identifies
the range with the kernel of `id - P`. Once B04 proves idempotence of its actual
completed parity projections, this supplies their range closedness without a
finite-dimensional hypothesis or a new closed-range wrapper.
[Mathlib idempotent range](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Idempotent.lean#L101)

Let `E` and `O` be the actual closed even and odd subspaces of the completed tensor model, with the induced Hilbert structures. For the self-adjoint `D = δ + δ.adjoint`, the compression and its adjoint have the forms

```lean
T = O.orthogonalProjectionOnto ∘L D ∘L E.subtypeL
T.adjoint = E.orthogonalProjectionOnto ∘L D ∘L O.subtypeL
```

`ContinuousLinearMap.adjoint_comp`, `Submodule.adjoint_subtypeL`, and `Submodule.adjoint_orthogonalProjectionOnto` give the second equality. Write `hEO` and `hOE` for B04's required proofs that `D` maps the even sector into the odd sector and conversely. The projections then fix the respective images pointwise. Thus `T = D.restrict hEO` and `T.adjoint = D.restrict hOE`, identifying each kernel with the harmonic vectors in its sector. [Mathlib composition and subspace adjoints](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L135)

For Fredholmness, use original window 6's published sector theorem directly. Given sector closedness proofs `hE`, `hO` and the compact-square proof `hK : IsCompactOperator (D.comp D - ContinuousLinearMap.id ℂ _)`, the application `fredholm_restrict_of_compact_parametrix D D hK hK E O hE hO hEO hOE` proves `(D.restrict hEO).IsFredholm`. Both full-space errors are the same square defect because the operator and its parametrix are both `D`. The published theorem restricts the two defects internally. [Published sector parametrix](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/a85f6b858597df6cf839c88da374d5c0c858838d/CriticalEmbedding/SignedPencils/P02/FredholmParametrix.lean#L135)

Pass that Fredholm proof to original window 6's published `fredholmIndexTrace_eq_one_of_harmonic_line`, together with the intertwining actions, a nonzero fixed vector `v`, `T.ker = ℂ ∙ v`, and `T.adjoint.ker = ⊥`. Its proof obtains surjectivity from the closed Fredholm range and `T.orthogonal_range`. The concrete total-degree and vacuum identifications belong to B04, and the equivariant Fredholm index and character assembly belong to original window 6. [Published harmonic-line consumer](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/a85f6b858597df6cf839c88da374d5c0c858838d/CriticalEmbedding/SignedPencils/P02/FredholmUnitIndex.lean)
