# Normalized polynomial and degree bridges

This third B04 packet extends the already published core
`1042c1f19e1c587b5d97c02a60f9ed671a4fe02f` and continuation
`503412ca3a8185d22246ae2d2cffee9ab0a7abe5`. Its six production modules have
37 distinct public declarations. Their exact names and source hashes are
recorded in `BRIDGE_AXIOM_TARGETS.json` and `BRIDGE_MANIFEST.json`.

| Node | Actual output | Inputs |
|---|---|---|
| N1 | Positive factorial normalization and the actual Hardy shift recurrence | Factorials, square root, published shift weights |
| N2 | Injective polynomial coefficient map, exact support, coordinate preimages, dense range and multiplication intertwining | N1, actual multivariate polynomials and complete coefficient space |
| N3 | Injective algebraic tensor map and exact Koszul differential intertwining | N2, published actual exterior algebra and polynomial differential |
| K2b | Explicit primitive in the same positive total-degree polynomial–exterior span | Published polynomial homotopy identity |
| K3b | Finite-degree cutoffs, equality with the partial sum of degree projections, and strong convergence | Published genuine degree projections and `lp.hasSum_single` |
| M1 | Complex and finite-product Gaussian monomial moments with the actual Lebesgue measures | Mathlib Gamma integral and finite-product integration |

The dependency graph is acyclic. In particular, the normalization is defined
before the polynomial map, and the sphere moment is not an assumption of
that map. The algebraic exactness theorem uses the already proved homotopy
identity, not an assumed exactness law. The finite-degree exhaustion uses
the summable coordinates of the actual complete Hardy coefficient space.

## Exact conclusions

For `m > 0` and a multi-index `a : Fin m → ℕ`, the normalization is

\[
d_a=\sqrt{\frac{\bigl(\prod_j a_j!\bigr)(m-1)!}{(|a|+m-1)!}}.
\]

The Lean definition also permits `m = 0`, using natural-number subtraction;
its unique multi-index then has normalization one.

The actual linear injection `J` sends a polynomial coefficient `c_a` to
`d_a c_a`. Every single coordinate vector has an explicit polynomial preimage,
and finite sums of those vectors are dense in the complete coefficient
Hilbert space. Multiplication by `X_j` intertwines with the already
constructed bounded shift `S_j`. The tensor map uses the same `J` and the
actual exterior algebra; it is injective by flatness over the scalar field.
Its differential identity is an equality of actual linear maps on the
entire algebraic tensor product.

The homogeneous polynomial Koszul submodule is the span of the actual
monomial–blade tensors with holomorphic degree plus exterior length `d`.
The proved homotopy preserves that span. If `d > 0`, a closed vector `x`
there has the explicit primitive `(d : ℂ)⁻¹ • s x` in the same span.
The proof does not divide by zero and does not assert that the homotopy
extends to a globally bounded Hilbert operator.

The actual cutoff through holomorphic degree `K` equals the sum
`P_0 + ⋯ + P_K` applied to each vector, and these values converge in norm to
that vector. This is strong convergence. For `m > 0`, a unit coordinate
of degree `K+1` shows that the operator-norm error is at least one at every
stage. No operator-norm convergence claim is made.

The Gaussian moments are genuine integrals:

\[
\int_{\mathbb C}|z|^{2n}e^{-|z|^2}\,dz=\pi n!,\qquad
\int_{\mathbb C^m}\prod_j |z_j|^{2a_j}
 e^{-\sum_j|z_j|^2}\,dz=\pi^m\prod_j a_j!.
\]

No moment formula or integrability hypothesis is supplied as an input.
The product theorem also includes `m = 0`, where the product space has one
point and the integral is one. The unit sphere in that zero-dimensional
space is empty; a probability sphere construction requires `m > 0` and
belongs to the subsequent M2 work.

## Verification and immutable readback

All six source modules have actual successful strict compilation receipts.
The normalization group's 23 native queries, homogeneous group's six,
degree-completion group's six and Gaussian group's two cover exactly the
37 public names. Every recorded native closure uses only standard Lean
axioms. `BRIDGE_INDEPENDENT_AUDIT.md` gives the separate source, signature,
boundary and log review. The combined BridgeAll build actually exited 0 at 18:31:42 UTC on
2026-12-05. Its fresh strict BridgeAxioms process exited 0 at 18:31:44 UTC,
with exactly 37 targets and standard axioms only; every import-closure
source hash stayed unchanged. These commands are recorded separately in
`BRIDGE_MANIFEST.json` and `logs/bridge-{build01,axioms01}`.

The second published packet was read back in full: all 77 changed files
matched their original bytes and Git blobs. A fresh main-ref read and a
parent/child tree comparison confirmed the commit and the exact owned
allowlist. `READBACK_CONTINUATION.json` records the subsequent isolated
snapshot reproduction, including its 983 fixed published source/configuration
files, independent 154-target query input, and actual per-command receipts.
The isolated build and fresh strict 154-target process both actually passed
on 2026-12-05 at 18:31:28 and 18:31:32 UTC respectively. Every one of the
983 snapshot files still matched its published hash after both commands.

## Further obligations

This packet does not yet identify the coefficient space unitarily with
the closure of holomorphic polynomials in sphere L². Actual Haar transport,
radial integration and probability sphere moments are separate M2 nodes;
rotation invariance, cross-monomial orthogonality and the completed unitary
map remain required. Hilbert exterior coordinates, finite-factor tensor
completeness and compactness, and exterior-degree projections consume
B03's unique CP14–CP17 producers. No withdrawn K4 duplicate is restored.

The genuine Hilbert Koszul harmonic kernel, equivariant index, projective
bundle obstruction, real-pencil producer and global critical-dimensional
embedding assembly remain open. Theorem 1 is not proved, and no fatal
counterexample to the manuscript has been established.
