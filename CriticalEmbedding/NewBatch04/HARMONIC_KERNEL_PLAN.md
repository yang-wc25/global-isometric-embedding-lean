# K7f: the exact completed Hardy–Koszul harmonic kernel

This plan freezes the final concrete kernel interface before implementation.
The fresh intake is main `f955d3cdaa5814fb0934e9c317f795b9ea9327d6`, with
1047 foreign source/control entries verified against their published Git
blobs and 324 previously published B04 paths unchanged. All 358 Issue
comments were inspected through `7444586769`; the concrete kernel remains
B04's complementary producer, distinct from original window 6's generic
index consumer and B03's generic CP20 Hilbert lemma.

It uses the same complete `HardyKoszulSpace`, bounded differential and actual
Hilbert adjoint defined in K5, the exact test-vector energy identity K7d,
and K7c/e's actual vacuum and coefficient reconstruction. It does not use
an independently chosen Hilbert space, assume polynomial density in all
sphere L2, or assume that an arbitrary harmonic vector has finite degree.

## One public theorem

The proposed file is `HilbertHarmonicKernel.lean`, owned by the root, with
one public declaration in `CriticalEmbedding.NewBatch04`:

```lean
theorem hilbertKoszulDirac_ker_eq_span_vacuum (m : ℕ) :
  (hilbertKoszulDirac m).ker =
    Submodule.span ℂ ({hardyKoszulVacuum m} : Set (HardyKoszulSpace m))
```

There are no additional operator, vector, compactness, harmonic-vanishing,
grade, connectedness or dimension-positivity premises. Completeness of the
same tensor space is the proved K5 instance. The zero-dimensional case is
handled explicitly, retaining its one-dimensional vacuum space.

## Dependency graph

| Step | Proved inputs | Output required here |
|---|---|---|
| Actual harmonic split | K5 `hilbertKoszulDelta_square`; fixed B03 CP20 `ker_add_adjoint_eq_inf_of_square_zero` | From actual `D x = 0`, deduce both `δ x = 0` and `δ* x = 0` |
| Positive-degree tests | K7d exact energy; K5 genuine self-adjointness; actual adjoint pairing | Every single/blade test of positive total degree has inner product zero with x |
| All coordinates | K7e's CP15 coefficient identity and reconstruction | x is its explicit vacuum coefficient times the same vacuum |
| Reverse inclusion | K7c actual Dirac annihilation; bounded linearity | Every scalar multiple of the actual vacuum lies in the kernel |
| Dimension zero | `Fin 0`, the natural Hardy degree and `Finset (Fin 0)` | No positive-total-degree coordinate exists; K7e reconstructs every vector from its sole vacuum coefficient |

B03 CP20's two complete sources were retrieved and compared in full at
immutable commit `fe3b1384bb3308e73c09a433e51007c3d9841a4a`, recorded in
`CP20_REUSE.json`. The producer's Git blob is
`211e197ce580390da50bc53e7717071b87498aa1`. The generic lemma requires only
the actual complete RCLike Hilbert structure and square-zero differential;
it does not ask for normality, finite dimension or closed range. This proof
consumes that published producer without duplicating it.

## Positive dimension and complex pairing

Assume internally `hm : 0 < m`, take `a : HardyIndex m` and
`s : Finset (Fin m)`, and set `q = s.card`. Pinned Mathlib's exterior basis
formula places `exteriorBladeBasis m s` in the actual qth exterior power.
Apply K7d with that vector and coefficient 1. CP14's public basis formula
identifies its image with `EuclideanSpace.single s 1`, giving the test
vector used by K7e. No contraction-degree transport or total-degree
projection-commutation theorem is needed here.

Write this test vector as y, and set the real natural-degree scalar
`d = degree a + s.card`. Pair the exact equality

`(k+m) • D(D y) = d • y + δ(δ* y)`

with x in the second slot. Self-adjointness of D and `D x = 0` give
`inner ℂ (D(D y)) x = 0`. The actual adjoint identity and `δ* x = 0` give
`inner ℂ (δ(δ* y)) x = 0`. First-slot scalar multiplication conjugates
the scalar. Here d is the complex cast of a natural number and is real,
so its conjugate is d. For `0 < d`, its complex cast is nonzero and the
remaining equality forces `inner ℂ y x = 0`.

K7e derives the explicit scalar reconstruction from these actual tests.
`Submodule.mem_span_singleton` converts that result into the forward
kernel inclusion. K7c and linearity give the reverse inclusion. No
conclusion about the kernel is provided as an input to this theorem.

## Zero dimension and scope

When m=0, the coordinate index `Fin 0 → ℕ` has only its zero exponent and
`Finset (Fin 0)` has only the empty set. Their total degree is always zero.
The positive-degree hypothesis in K7e is therefore impossible for every
coordinate, and its conclusion expresses every vector as the vacuum
multiple. The actual Dirac vacuum calculation gives the reverse inclusion
as before. The proof does not discard the empty blade or declare the
exterior factor to be zero.

The theorem identifies the actual completed kernel as a complex line,
whose nonzero norm-one generator is K7c. Parity actions, the even-to-odd
Fredholm restriction, index character, projective bundle obstruction and
real-pencil/global embedding assembly remain with their existing owners.
This leaf is not Theorem 1.

The root will register this exact single-node graph after a fresh main
and claims check and independent plan review. Production waits for that
registration; its strict/Lake/native verification additionally waits for
the genuine K7c/d/e compiled dependencies. Failed attempts and all
unresolved elaboration issues will remain recorded.
