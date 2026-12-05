# Independent audit of the bounded Hardy–Koszul differential

K5 proves that the actual normalized shift–contraction differential
squares to zero on its full tensor space, gives its genuine complex
Hilbert adjoint, and proves self-adjointness of their sum. Both strict
source checks, the native axiom audit and the explicit Lake build passed.
I recomputed all 8, 13, 14 and 13 tracked input hashes in their respective
receipts. The current files agree with both before-and-after digests.
All four raw log SHA-256 values match the zero-exit receipts.

| Receipt | Check | Time | Raw log SHA-256 |
|---|---|---:|---|
| k5a-normalized02 | Strict normalized algebraic differential | 2.823 s | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| k5b-hilbert02 | Strict Hilbert differential and adjoint | 8.620 s | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| k5-axioms02 | Native output of all 15 declarations | 2.072 s | `0ef891eb06e2ddd8b2db02f333daba48346c55fd08934783b220b1a0e3f4df9a` |
| k5-build02 | Explicit Lake build completed 2877 jobs | 10.725 s | `23b0afcc33ae90c68e53b5c322fb8d6bec3c09cd6db5d3da56916fac5e7aa45b` |

## Declarations, dependencies and scope

NormalizedKoszulAlgebra.lean has source SHA-256
`110f96f3c18004c8e2b0c5bb30de4fc1a55cf93adf379da0ceb277574836658a`.
Its sole public declaration is `normalizedKoszulDelta_square`.
HilbertKoszul.lean has source SHA-256
`cd9c93f0f503a7bcc565c6a9aeebe3de7bb3e9fdf2a1f55d14d42d29598514d0`.
Its 14 public names, in source order, are

- `HardyKoszulSpace`, `hardyKoszulSpace_complete`, `hardyKoszulEquiv`, `hardyKoszulEquiv_tmul`
- `polynomialHilbertKoszulMap`, `polynomialHilbertKoszulMap_injective`, `hilbertKoszulDelta`, `hilbertKoszulDelta_tmul`
- `hilbertKoszulDelta_transport`, `polynomialHilbertKoszulMap_delta`, `hilbertKoszulDelta_square`
- `hilbertKoszulDelta_adjoint`, `hilbertKoszulDirac`, `hilbertKoszulDirac_adjoint`

All names above have namespace `CriticalEmbedding.NewBatch04`.
The 15 names in the two sources, the 15 queries in HilbertKoszulAxioms.lean,
and the native outputs agree exactly in order. Each closure contains
precisely `propext`, `Classical.choice` and `Quot.sound`.

The six B03 files recorded in CP14_CP15_REUSE.json were independently
fetched in full from immutable upstream commit
`551883148319e1b8760d36deb85f3b2c50b9b72f`. Each returned Git blob and
every source byte agree with the local dependency. This includes the
exterior Hilbert coordinates, actual adjoint and tensor completeness
producers, as well as their checks.

1. **Algebraic domain.** The left tensor factor permits every Hardy
   coefficient vector. Interchanging the two finite indices uses the
   proved commutativity of the shifts and anticommutativity of the actual
   contractions. Extensionality of tensor maps gives square zero on
   every vector of the entire algebraic tensor product.
2. **Full Hilbert domain.** The chosen space is the actual Mathlib tensor
   product with the finite exterior Euclidean factor. CP15 proves it is
   complete. The map transporting the right factor is onto, and it
   intertwines the normalized differential with the declared finite sum
   of bounded tensor maps. Thus the square-zero result covers the entire
   complete space. The polynomial map is the composite of that very same
   transport with the proven injective N3 inclusion.
3. **Genuine adjoint.** CP14 identifies the Hilbert adjoint of actual
   exterior creation with actual contraction. Taking the adjoint gives
   the reverse identity. The adjoint of the declared differential is the
   sum of the bounded tensor maps with factors `(hardyShift j).adjoint`
   and transported `exteriorCreate j`. Adjoint additivity and involution
   then give self-adjointness of `hilbertKoszulDirac`.
4. **Zero variables.** The index set `Fin 0` is empty, so the normalized
   differential, its bounded transport and their Dirac operator are zero.
   Completeness still holds. The claims require no compactness, positive
   dimension, harmonic-kernel formula or equivariant index as input.

## Combined fourth-packet scope

The seven producer modules for M2, M3 and K5 contribute respectively
21, 12 and 15 declarations. Independently enumerating the seven sources,
concatenating the three successful native audits, and reading the 48 names
in SphereKoszulAxioms.lean and SPHERE_KOSZUL_AXIOM_TARGETS.json give
identical ordered lists of 48 distinct names. SphereKoszulAll.lean imports
the M2 aggregate, the M3 Gram endpoint and the K5 Hilbert endpoint.
K6's exact square expansion, the compact-error calculation, the harmonic
subspace and the equivariant index lie outside these 48 results. The
combined fourth-packet build, native audit and publication have separate
receipts from the module-specific gates above.
