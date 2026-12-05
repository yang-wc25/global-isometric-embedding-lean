# Finite Hilbert tensor factor: CP15 frozen interface

Claim: [Issue 1 comment 7442172887](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7442172887).
Frozen before source implementation at 2026-12-05 17:27:19 UTC, against main
`a85f6b858597df6cf839c88da374d5c0c858838d` and pinned Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Scope and reuse

The actual Mathlib inner-product tensor product with a finite Euclidean factor
is already isometric to a finite Hilbert sum. Constructing this equivalence
supplies its completeness from completeness of the other factor. In particular,
it does not assume completeness of the tensor product as a new analytic input.
The other factor may be infinite-dimensional and need not be separable.

Original window 6 retains Fredholm tensor kernels, cokernels, index and trace.
B04 retains actual Koszul creation/contraction algebra, Hardy operators and
polynomial normalization/insertion. CP14/14e retain the actual complex exterior
coordinate model and degree inclusions. This leaf supplies none of those again.
The original FredholmTensorIndex and TensorIndexTrace modules have been checked
at the immutable main revision above; their algebraic and Fredholm interfaces
do not construct the isometry or completeness below. The independent auditor
confirmed that separation.

Reuse imports:

- `Mathlib.Analysis.InnerProductSpace.TensorProduct`: the actual tensor norm,
  inner product, `inner_tmul`, and subsequent `adjoint_mapL` consumer.
- `Mathlib.LinearAlgebra.TensorProduct.Pi`: `TensorProduct.piScalarRight`.
- `Mathlib.Analysis.InnerProductSpace.PiL2`: finite Hilbert sums.
- `WithLp.linearEquiv`, `LinearEquiv.isometryOfInner`, and
  `IsometryEquiv.completeSpace`.

## Frozen public signatures

Producer file: `TensorEuclidean.lean`, owner reuse_bridge. Namespace:
`CriticalEmbedding.CompactParametrix`. Variables:

```lean
(𝕜 H J : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
[InnerProductSpace 𝕜 H] [Fintype J]
```

1. CP15a:

```lean
noncomputable def tensorEuclideanEquivPiLp :
    H ⊗[𝕜] EuclideanSpace 𝕜 J ≃ₗᵢ[𝕜] PiLp 2 (fun _ : J => H)
```

The underlying algebraic equivalence is the composition of the actual
`WithLp.linearEquiv` on the right tensor factor, `TensorProduct.piScalarRight`,
and the inverse `WithLp.linearEquiv` on the target. Inner preservation is proved
on pure tensors, then extended by tensor induction in both arguments.

2. CP15b:

```lean
@[simp] theorem tensorEuclideanEquivPiLp_tmul_apply
    (x : H) (v : EuclideanSpace 𝕜 J) (j : J) :
    tensorEuclideanEquivPiLp 𝕜 H J (x ⊗ₜ[𝕜] v) j = v j • x
```

The optional inverse-coordinate boundary is also frozen before implementation:
with `[DecidableEq J]`,

```lean
@[simp] theorem tensorEuclideanEquivPiLp_symm_single (j : J) (x : H) :
    (tensorEuclideanEquivPiLp 𝕜 H J).symm (PiLp.single 2 j x) =
      x ⊗ₜ[𝕜] EuclideanSpace.single j 1
```

3. CP15c:

```lean
theorem completeSpace_tensorEuclidean [CompleteSpace H] :
    CompleteSpace (H ⊗[𝕜] EuclideanSpace 𝕜 J)
```

This is a named proof from the displayed isometry and actual finite PiLp
completeness. No global instance is installed; consumers can use `letI` when
needed. The empty index type is allowed throughout. No finite-dimensionality
or separability hypothesis on H is permitted.

## Validation and outgoing edge

Independent_audit owns `TensorEuclideanChecks.lean`: empty indices, a genuine
pure tensor coordinate, its inverse, completeness without any finite-dimensional
H assumption, and a literal consumer of existing tensor adjoint calculus after
installing only the derived completeness proof. Query the transitive axioms of
every public declaration. An uncompiled source is a draft; actual strict Lean
and explicit Lake outputs must be archived before public completion is claimed.

Dependencies: CP15a uses the three existing equivalences and tensor inner product;
CP15b verifies the actual underlying map; CP15c depends on CP15a and finite PiLp
completeness. The outgoing edge is the CP14 finite exterior factor in the actual
Hardy Hilbert tensor. Sphere integration, harmonic kernel computation, Koszul
index, and Theorem 1 remain separate open nodes.

## CP16: actual compact tensor maps, frozen before source implementation

Claim: [Issue 1 comment 7442251168](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7442251168).
Frozen at 2026-12-05 17:32:07 UTC against main
`a249026dce380858371e56fe2700fc467569c6f2`. Producer file:
`TensorCompact.lean`, owner proof. Audit file: `TensorCompactChecks.lean`.
All source files remain in this packet. CP15 is a real dependency, and its
uncompiled draft status is not promoted by registration of this edge.

CP16a uses the same `(𝕜 H J)` variables as CP15. For a second inner-product
space `H'`, freeze:

```lean
theorem tensorEuclideanEquivPiLp_rTensor_apply
    (T : H →L[𝕜] H') (z : H ⊗[𝕜] EuclideanSpace 𝕜 J) (j : J) :
    tensorEuclideanEquivPiLp 𝕜 H' J
        ((T.rTensor (EuclideanSpace 𝕜 J)) z) j =
      T (tensorEuclideanEquivPiLp 𝕜 H J z j)
```

CP16b deliberately retains the endomorphism signature used by the actual
Hardy commutators and B04's already published matrix-block theorem:

```lean
theorem isCompactOperator_rTensor_euclidean
    {T : H →L[𝕜] H} (hT : IsCompactOperator T) :
    IsCompactOperator (T.rTensor (EuclideanSpace 𝕜 J))
```

Its sole producer of finite-matrix compactness is the existing
`CriticalEmbedding.NewBatch04.isCompactOperator_blockOperator`, from
`CriticalEmbedding/NewBatch04/MatrixBlocks.lean` published in `1042c1f19e1c587b5d97c02a60f9ed671a4fe02f`.
Use `Matrix.diagonal (fun _ : J => T)`, then transport through CP15's actual
isometry and `PiLp.continuousLinearEquiv`. The latter changes to the finite
product topology; it is not falsely called an isometry for the sup norm.
CP16a proves that the transported operator is the given `T.rTensor`, so the
conclusion is about the original tensor operator and norm. No second generic
finite-block compactness proof is allowed.

CP16c lets `G` be any inner-product space, without completeness or finite
dimension:

```lean
theorem isCompactOperator_mapL_euclidean
    {T : H →L[𝕜] H} (hT : IsCompactOperator T)
    (g : EuclideanSpace 𝕜 J →L[𝕜] G) :
    IsCompactOperator (TensorProduct.mapL T g)
```

Factor the actual map as `g.lTensor H` after `T.rTensor (EuclideanSpace 𝕜 J)`;
reuse Mathlib's `ContinuousLinearMap.mapL_comp_rTensor` and compact-map
composition. Empty J is included. Neither H nor G needs a completeness or
finite-dimensionality hypothesis.

The independent audit must instantiate the result with a published actual
B04 Hardy commutator, as well as the empty finite factor and all public
declaration axiom queries. This supplies compact tensor errors to the original
Koszul-square argument; it does not take ownership of the Koszul expansion,
CAR, harmonic kernel, or index calculation.
