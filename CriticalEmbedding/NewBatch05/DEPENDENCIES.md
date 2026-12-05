# B05 proof DAG and interfaces

The independent subgraph below was fixed before implementation. UT1–UT4 and UT5a/b/d now have successful strict compilation and the aggregate 37-declaration independent axiom audit. The upstream shared DAG stays unfrozen; its public entry is unchanged.

| Node | Concrete mathematical output | Input dependencies | Intended file |
| --- | --- | --- | --- |
| B05.UT1a | For an open symmetric-time relation G containing the time diagonal, a monotone finite subdivision of [0,1] with each interval square in G | Compact projection, product neighborhoods, Mathlib interval cover subdivision | UnitSubdivision.lean |
| B05.UT1b | One finite subdivision uniformly over compact B of a genuine continuous unit section homotopy, with positive inner products and hence positive 1+inner on every edge | UT1a, continuous actual fiber inner product | UnitSubdivision.lean |
| B05.UT2a | Finite time-ordered product of the already proved step isometries; sends initial unit to final unit, inverse formula, preserves inner products | Installation.PulseRotation, induction | FiniteTransport.lean |
| B05.UT2b | Actual typed isometric equivalence of perpendicular subspaces, natural under fiber isometries, relative identity at constant chains | UT2a | FiniteTransport.lean |
| B05.UT3 | Transport and inverse continuous on total spaces for a possibly nontrivial continuous Riemannian vector bundle | UT1b, UT2a, existing step formula, bundle continuous operations | BundleTransport.lean |
| B05.UT4 | One relative line-complement transport from an actual supplied unit homotopy, independent checks with exact signatures/axioms | UT1–UT3 | Checks.lean and AUDIT.md |

External edge: actual endpoint unit homotopy -> B05.UT1–UT3 -> original S04a's same-bundle complement identification. Homotopy existence, stable orthogonalization, cancellation iteration and final smoothing remain separate nodes.

## Complementary extension, registered in Issue comment 7441052713

| Node | Concrete output | Dependencies and exact extra inputs | Status |
| --- | --- | --- | --- |
| B05.UT5a | Jointly continuous normalized two-chord unit homotopy with exact endpoint and midpoint values | UT3 continuous bundle operations; supplied continuous auxiliary unit avoiding both antipodes | Strictly compiled in `TwoStepBridge.lean` |
| B05.UT5b | Same two-step fiber isometry, continuous inverse and actual perpendicular equivalence | UT2–UT3 and the same three named units | Strictly compiled in `TwoStepBridge.lean` |
| B05.UT5c1 | Rank of the finite parameter test for avoiding a named line equals fiber rank minus one | Existing finite supported spanning family, surjective synthesis, injective inner-product readout | Draft, outside first verification packet |
| B05.UT5c2 | One finite parameter avoiding both endpoint lines simultaneously | Original Stress finite-parameter avoidance on a disjoint union of two mark spaces; strict rank minus one greater than base dimension | Draft, outside first verification packet |
| B05.UT5c3 | Actual smooth auxiliary unit section | UT5c1–c2, normalization of the same synthesized section, smooth metric and endpoint units on a compact boundaryless self-model manifold | Draft, outside first verification packet |
| B05.UT5d | Extend a zero-slice unit homotopy to the entire pulse interval in the actual pullback total space | Pullback topology, same original fiber at every pulse value, explicit pulse contraction | Strictly compiled in `PullbackInterval.lean` |
| B05.UT5e | Actual pullback transport and perpendicular-space homeomorphism, preserving identity at stationary fibers | UT1–UT3, pullback inducing embedding, UT5d for the interval specialization | Signature and implementation in progress; outside first packet |
| B05.UT5f | Preserve zero-slice smoothness during continuous cylinder cancellation | Separate down/middle/up transports; relative identity of contractions; smooth two-step middle rotation | Precise interface under independent review; not yet proved |
| B05.UT5g | A smooth unit in the same open hemisphere as any given continuous unit of a nontrivial smooth bundle | Original finite supported spanning sections; Mathlib convex section selection on the halfspaces `0 < inner p v`; positive normalization | Registered before implementation in Issue comment 7441327639; outside first packet |

The two-line election is for nontrivial bundles. B02 owns fixed-ambient omitted directions and fixed-hyperplane coordinates. B10 owns the nonisometric transverse-complement input. Neither is reimplemented here. UT5c cannot be applied directly to the pulse cylinder using a boundaryless theorem. UT5d handles that boundary only after the actual target pullback and zero-slice homotopy have been supplied.

For UT5f the intended invariant at each cancellation stage is continuity on the full cylinder and smoothness on the pulse-zero slice. The downward and upward contractions are stationary at that slice, so their constructed transports must be the identity there. The middle transport must be the same smooth two-step operation built using the elected unit. Full iteration and the final global smooth approximation are still separate nodes.

UT5g supplies an alternative that accepts continuous endpoints at every iteration. Smooth them into their own open hemispheres, elect one auxiliary unit for the two resulting smooth sections using UT5c, then concatenate the four chords from the original first unit to its approximation, to the auxiliary unit, to the second approximation, to the original second unit. No new avoidance margin or globally smooth original endpoints are assumed. The final globally smooth bundle isomorphism remains a separate approximation step. B10's actual `projectedStableEquiv` and inverse formulas are the intended reuse for nonisometric named-line cancellation; their linear algebra is not duplicated here.

## Fixed quantifier and type commitments

1. A base B with a topology and CompactSpace B. No Nonempty B premise.
2. One real normed inner-product fiber E b for each b, a genuine vector-bundle topology and continuous fiber metric. No identification of different fibers is assumed.
3. A homotopy H : unitInterval -> (b : B) -> E b with joint continuity into its actual total space and norm exactly one.
4. Produce m : Nat and t : Nat -> unitInterval, with t 0 = 0, t m = 1, and edge positivity for every j<m and every b. A finite product is formed inside each same E b.
5. Produce Q b : E b ≃ₗᵢ[ℝ] E b with Q b (H 0 b) = H 1 b. Show the actual forward and inverse bundle maps continuous, then restrict to the true orthogonal complements.
6. The isometry is an output constructed from H. It is not an assumption, typeclass promise, or axiom.
7. Smoothness, when supplied, concerns the selected time slices in base variables; no unsupported smoothing of a topological homotopy is asserted.

## Existing work excluded

Original Stress moving-mark incidence and whole-coefficient submersion remain with original #5. Existing Installation.PulseRotation is imported, not reimplemented. B01's low-rank quadratic detection is disjoint. No root Lake, public Target, shared DAG, or another window's file will be edited.

