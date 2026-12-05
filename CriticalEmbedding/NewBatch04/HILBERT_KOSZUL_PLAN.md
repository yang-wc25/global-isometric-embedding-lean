# K5: the actual bounded Hardy–Koszul differential

This finite subgraph is fixed before its implementation. It consumes B03's
published CP14 and CP15 at `551883148319e1b8760d36deb85f3b2c50b9b72f`.
All six producer/check source files were fetched in full from that immutable
commit and matched the local bytes and Git blobs; see `CP14_CP15_REUSE.json`.
The latest inspected main was `4c15bdc83fef604e1c24cfa37496c17e6ca54516`;
the Issue inventory was checked through comment `7443171380`.
No Hilbert exterior, adjoint-matrix or finite tensor coordinate construction
is repeated in B04.

## K5a: normalized differential on the entire algebraic tensor

Root owns `NormalizedKoszulAlgebra.lean`. Its one new public theorem is

```lean
normalizedKoszulDelta_square (m : ℕ) :
  (normalizedKoszulDelta m).comp (normalizedKoszulDelta m) = 0
```

The underlying space is the actual `HardySpace m ⊗[ℂ] ExteriorFiber m`
from N3, with no restriction to polynomial vectors. Use the existing
`normalizedKoszulDelta_tmul`, actual `hardyShift_comp_comm` and actual
`exteriorContract_anticommute`. Tensor extensionality and cancellation of
the transposed finite double sum prove the equality. There is no new
operator definition, density assumption or asserted anticommutation law.
The polynomial differential square-zero theorem remains its original
producer; this extends the normalized operator to its entire stated domain.

## K5b: bounded operator and genuine adjoint

Root owns `HilbertKoszul.lean`, with independent review by the original
B04 review agent. Write `CP = CriticalEmbedding.CompactParametrix`.

| Definition or conclusion | Exact object |
| --- | --- |
| `HardyKoszulSpace m` | `HardySpace m ⊗[ℂ] CP.ExteriorHilbert m`, with Mathlib tensor inner product |
| Completeness | Directly `CP.completeSpace_tensorEuclidean ℂ (HardySpace m) (Finset (Fin m))`; local use of the proved instance |
| `hardyKoszulEquiv m` | `TensorProduct.congr (LinearEquiv.refl ℂ _) (CP.exteriorHilbertEquiv m)` from the N3 algebraic target |
| `polynomialHilbertKoszulMap m` | That same equivalence composed with `polynomialHardyTensor m`; injectivity from the two actual factors |
| `hilbertKoszulDelta m` | `∑ j, TensorProduct.mapL (hardyShift j) (CP.exteriorHilbertOperator (exteriorContract j))` |
| Transport | Equality of actual linear maps `δ_H.toLinearMap ∘ U = U ∘ normalizedKoszulDelta m` |
| Polynomial intertwining | The same inclusion carries `polynomialKoszulDelta` to `δ_H` |
| Square zero | `δ_H.comp δ_H = 0`, transported from K5a through the actual onto `U` |
| Adjoint | `δ_H.adjoint = ∑ j, mapL (hardyShift j).adjoint (CP.exteriorHilbertOperator (exteriorCreate j))` |
| `hilbertKoszulDirac m` | `δ_H + δ_H.adjoint`; prove its genuine self-adjointness |

The contract/create operators are literally B04 K1's actual maps.
B03 `exteriorHilbertOperator_adjoint_creation` applies to them by unfolding
their definitions, and adjoint involution gives the reverse identity.
Mathlib `TensorProduct.adjoint_mapL` then computes the actual Hilbert adjoint.
There is no extra Hilbert completion type: CP15 proves that this tensor
product is already complete because its right factor is finite dimensional.
All definitions and square-zero/adjoint statements permit `m = 0`; then
the differential and Dirac operators are zero.

## Boundaries and dependencies

The graph is N3 + K1 + actual Hardy commutativity -> K5a;
CP14 + CP15 + N3 + K5a -> K5b. B03 alone retains CP14e/CP16/CP17/CP18.
The compact square error is a later consumer of CP16; exterior parity and
degree projections consume CP17/18 after immutable publication. Total-degree
harmonic exactness, kernel/cokernel identification, equivariant index and
the global embedding theorem remain open. No compactness, harmonic-kernel
or main-theorem conclusion is counted in this K5 subgraph.

The frozen third packet of six modules and 37 declarations is unchanged.
These K5 files require their own source, combined build and native axiom
checks before any publication. Only the original three B04 direct agents
remain in use, and root alone publishes the owned prefix.
