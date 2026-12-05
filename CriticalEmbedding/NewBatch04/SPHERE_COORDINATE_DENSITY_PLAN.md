# M6a: the actual sphere coordinates generate a dense star algebra

This plan precedes `SphereCoordinateDensity.lean`. It supplies the concrete
approximation input for the continuous-symbol Toeplitz compact-error proof.
The module imports the existing `PolynomialSphereEvaluation.lean` and pinned
Mathlib `Topology.ContinuousMap.StoneWeierstrass`. It introduces no additional
measure, Hilbert space, Toeplitz map or generic approximation theorem.

## One public declaration

In namespace `CriticalEmbedding.NewBatch04`:

```lean
theorem sphereCoordinates_starAlgebra_dense (m : ℕ) :
  (StarAlgebra.adjoin ℂ (Set.range (sphereCoordinate m))).topologicalClosure = ⊤
```

The ambient algebra is exactly `C(ComplexUnitSphere m, ℂ)`, with its sup norm
topology from the compact actual unit sphere in `EuclideanSpace ℂ (Fin m)`.
The `StarAlgebra.adjoin` already contains complex constants, sums, products
and conjugates of the actual coordinate functions. The conclusion concerns
the star algebra, not the holomorphic polynomial image alone.

The statement includes m=0. Its sphere is empty and point separation is
vacuous; the standard Stone–Weierstrass theorem permits an empty compact
domain. No `Nonempty` or dimension-positivity premise is added.

## Small dependency graph and proof

1. The published `sphereCoordinate_apply` is literal coordinate evaluation.
   If two sphere points have every coordinate equal, `PiLp.ext` identifies
   their ambient vectors and `Subtype.ext` identifies the original points.
   Therefore distinct sphere points differ at some coordinate.
2. `StarAlgebra.subset_adjoin` places that separating continuous coordinate
   in the same generated star algebra. The expected
   `Subalgebra.SeparatesPoints` statement concerns the image of the subalgebra
   under coercion to functions; supply the actual continuous-map witness.
3. Apply the existing public
   `ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`
   once to that same star algebra and its proved separation property.
   The compact sphere instance comes from the existing finite-dimensional
   Euclidean model, including dimension zero.

The pinned theorem is in Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Existing production sources were
searched for the exact Stone–Weierstrass producer and the same sphere
coordinate adjoin, without finding a previously implemented bridge.
The root will additionally refresh main and Issue ownership before code.

This leaf alone does not identify mixed-symbol Toeplitz compression with
normally ordered coefficient words, prove its compact semicommutator,
or supply a Fredholm/index theorem. B03 retains the generic actual Holder
multiplier adjoint CP21; original window 6 retains the already published
generic compact-commutator/norm-limit tools. Those will be reused by the
remaining M6 leaves. The harmonic-kernel chain continues independently.

The root owns the single producer and its one-name native query. Strict
warnings, an actual Lake build and original `#print axioms` are required
before any completion claim. The original independent reviewer checks
the exact scope and zero-dimensional boundary. No additional agent or
scheduled process is introduced.
