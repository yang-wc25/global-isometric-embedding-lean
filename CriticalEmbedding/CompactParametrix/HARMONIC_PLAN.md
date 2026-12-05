# CP20 — square-zero Hilbert energy and the actual harmonic kernel

The two signatures below are frozen before any implementation at 2026-12-05 19:03:19 UTC. B04 explicitly requested these unique generic producers in [Issue 1 comment 7443624618](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7443624618), in response to B03's prior read-only reuse review. The complete 297-comment history through 7443638867 and the latest main `2e634036ced75121993cd076e259f9daaaa3280b` were checked. The new 91-file main delta affects only B07; its 13 nonhistorical source/document files match their published Git blobs. No existing packet source, public entry, Lake file or pin changed.

Registered and fully read back in [Issue 1 comment 7443667955](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7443667955) before implementation.

## Exact signatures and file ownership

Namespace `CriticalEmbedding.CompactParametrix`. Proof owns `SquareZeroHilbert.lean`; independent_audit owns `SquareZeroHilbertChecks.lean`. Reuse_bridge checks the existing Mathlib input signatures and does not create a second producer. Root coordinates the same single compile queue and publication. No additional agent or descendant is created.

```lean
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]

theorem norm_add_adjoint_sq_of_square_zero (δ : E →L[𝕜] E)
    (hδ : δ.comp δ = 0) (x : E) :
    ‖(δ + δ.adjoint) x‖ ^ 2 = ‖δ x‖ ^ 2 + ‖δ.adjoint x‖ ^ 2

theorem ker_add_adjoint_eq_inf_of_square_zero (δ : E →L[𝕜] E)
    (hδ : δ.comp δ = 0) :
    (δ + δ.adjoint).ker = δ.ker ⊓ δ.adjoint.ker
```

These are exactly two new theorems and no new definition. The space may be infinite dimensional, the zero space and zero differential are included, and the field may be real or complex. No normality, finite dimensionality, closed-range assumption, or preproved orthogonality is an input. The sum uses the genuine Mathlib Hilbert adjoint of the same bounded operator.

## Fine dependency graph and reuse

- CP20a: evaluate `δ.comp δ = 0` at the same x; use `ContinuousLinearMap.adjoint_inner_right` to show the genuine cross term is zero; apply `norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero` and convert products to squares.
- CP20b: identify the actual submodule kernel. It may consume CP20a and nonnegativity of norm squares, or directly apply Mathlib `ContinuousLinearMap.ker_self_comp_adjoint` to the equation obtained by applying δ to `(δ + δ.adjoint) x = 0`. Both routes retain the same actual operator and kernels.
- CP20 audit: independently consume the exact signatures, include a concrete nonzero square-zero operator with its actual adjoint and the zero-differential/zero-space boundary where practical, and query exactly both public theorem names. Strict direct Lean and an explicit consumer Lake build are required before source publication.

Only existing Mathlib inner-product/adjoint results are imported. The parent source revision is the pinned manuscript at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX lines 1753–1766. `HARMONIC_REUSE.md` identifies the specific existing lemmas and B04's actual proposed consumer.

## Preserved ownership and remaining work

B04 retains the actual Hardy/Koszul δ and D, the precise compact square error, positive-total-degree contraction, its actual orthogonal degree projections and the full harmonic-kernel calculation. Original window 6 retains the even-to-odd Fredholm and equivariant-index production. This packet supplies the two generic implications requested by B04; it does not assume or claim the concrete constant-kernel identification, Fredholmness, index one, or Theorem 1. CP20 sources are excluded from the already frozen CP14e/16/17 and CP18/19 packets.
