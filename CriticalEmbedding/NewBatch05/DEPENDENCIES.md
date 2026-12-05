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

## Continued production and smoothing subgraph

The first packet was published at `f031f662a4ca2418646b3135811335f1051aa077`; all 50 files were fully read back and matched, and its post-readback three-target Lake build exited 0 (2,899 jobs). The following statuses concern ongoing work after that immutable packet.

| Node | Exact output and dependency | Current status |
| --- | --- | --- |
| UT5c | An actual smooth common auxiliary unit avoiding both prescribed endpoint antipodes in a nontrivial bundle | All 5 public declarations strictly compiled, standard three axioms |
| UT5e | Real pullback transport, inverse and perpendicular-space homeomorphism, retaining stationary-fiber identity | Both declarations strictly compiled and independently queried |
| UT5f | Extend a supplied zero-slice isometry exactly to the cylinder; the entire operator agrees on the zero slice | Strictly compiled and independently queried in `RelativePullbackTransport.lean` |
| UT5g | Continuous unit to smooth unit with strictly positive pairing | `hemisphere-03` strict exit 0, both declarations use only standard axioms |
| UT5g2 | Elect a continuous complement transport from continuous endpoint units using UT5c/g and the same two successive transports | `continuous-unit-01` strict exit 0; actual same Q and both perpendicular-space formulas |
| UT5e2 | Elect the full pulse transport without a supplied homotopy or supplied auxiliary section | `dimension-pulse-02` strict exit 0; actual zero-slice election then UT5f |
| UT5h1 | Convex positive-pairing tests and their uniform positivity on a neighborhood, with a fixed finite source model and actual Riemannian target fibers | `positive-pairing-02` strict exit 0; five declarations, standard axioms |
| UT5h2 | Continuous actual bundle injection to a smooth Hom section satisfying those same directional tests | `smooth-bundle-02` strict exit 0; UT5h1, original supported spanning sections, actual source chart and Mathlib convex selection |
| UT5h3 | Same smooth equivalence and its smooth inverse for equal-rank input equivalences | `smooth-bundle-02` strict exit 0; existing `Phase1.contMDiff_bundle_inverse`; qualitative equivalence |
| UT6 | Actual one-line cancellation between nontrivial bundles, preserving the same fiber CLE and inverse on total spaces | `NamedLineCancellation.lean` strict source and independent consumer exit 0; belongs to the subsequent packet |
| UT7 | Elect and cancel two actual stable splittings into the same pulse target | `elected-cancel-07` strict source exit 0; standard three axioms; no supplied transport or pullback-metric premise |
| UT8 | Actual canonical Riesz right inverse and smooth scalar-row kernel splitting | Strict producer and independent eight-query reader exited 0; standard three axioms; `RieszRowSplitting.lean` |
| UT9 | Prefixes and next residual rows of the same full held operator | `held-prefix-02` strict exit 0, all 22 public queries standard; `HeldRowPrefixes.lean` |
| UT10 | The inherited smooth metric class on the actual Euclidean-model kernel, with unchanged norm | `kernel-structure-02` strict exit 0, three standard-axiom queries; subsequent packet only |
| UT11 | Actual kernel atlas under pullback, with a genuine diffeomorphism preserving the original vector | Strict producer and five-query independent import exit 0; subsequent packet only |
| UT12 | Actual equal-kernel, zero/full-prefix and successor-prefix total-space identifications | `held-prefix-atlas-02` strict exit 0, eleven standard-axiom queries; subsequent packet only |
| UT13 | Same stable equivalence and inverse on actual product-of-pullback total spaces | `stable-pullback-01` strict exit 0, one standard-axiom query; subsequent packet only |
| UT14 | Finite sequence of actual unstabilized comparisons, with one same final equivalence and inverse | `finite-line-03` strict exit 0, one standard-axiom query; explicit initial comparison and actual stable maps remain inputs |
| UT15 | Each actual held-prefix stable split and both actual Euclidean-model total-space actions | First strict source and independent import exit 0; seven standard-axiom queries; subsequent packet only |
| UT16 | Full actual held/reference kernel comparison from the original rows and arbitrary independent smooth metric | `held-comparison-06` strict exit 0; one standard-three axiom query; abstract indexed-family metric adapter preserves the concrete original kernel atlases |
| UT17 | Same actual operator's smoothness in a pulled-back Hom bundle and its material Hom lift | Full strict source and four-query independent import exit 0; three standard-three closures and one empty closure; later packet only |
| UT18 | Smooth the actual comparison using an arbitrary independent metric, and package the same selected maps as a diffeomorphism | `metric-smoothing-02` strict exit 0, both standard-three queries; later packet only |
| UT19 | The full held-kernel comparison with smooth forward and inverse Hom sections and its actual total-space diffeomorphism | `smooth-held-04` strict exit 0, one standard-three query; original restricted/pullback metric, explicit original target family; prior three failed runs retained |
| UT20 | Actual Euclidean fixed-material kernel pullback and canonical composition of smooth pullbacks | Strict source and independent eight-query import `03` exited 0; every query standard three; original Euclidean kernel parameter criteria and UT11/UT17 |
| UT21 | Iterated actual pullback of the native material-kernel atlas compared with the composite material pullback | First strict source and four-query independent import exited 0; all standard three; the same base and physical vector in both directions |
| UT22 | Smooth fiberwise linear comparison to the genuinely fixed material kernel over M | Strict source and independent import attempt 04 exited 0, one standard-three axiom query; the same UT17 fixed marks, one UT19 selected family and UT21 actual atlas comparison; separate from the fifth packet |
| UT23 | Actual change from original parameter order to the reordered material ambient and native kernel total spaces | `material-order-06` whole-file strict exit 0; six native queries with standard three axioms; actual product permutation, UT11/UT20 and original Euclidean kernel criteria; separate from the fifth packet |
| UT24 | The same selected smooth fiberwise linear comparison over the original parameter order | `original-material-03` whole-file strict exit 0; one native standard-three query; one UT22 selection and the actual UT23/UT20 identifications, with the identical underlying equivalence retained across the proved model equality |
| UT25 | Original Hom-section regularity iff the same actual linear total-space action is regular; both Hom sections of one specified equivalence from its actual diffeomorphism | `hom-evaluation-01` whole-file strict exit 0; two native standard-three queries; no smooth-bundle, compactness, metric or nonempty-base premise, and only the source model is assumed finite dimensional |
| UT26 | Both original Hom sections and both total-space formulas of the same selected original-order material-kernel comparison | Registered 7445348458; first strict source and independent import both exited 0, one native standard-three query; consumes UT24 once and UT25 once, retaining that same S and diffeomorphism; separate from packet six |
| UT27 | Analytic charts on the original period-2π angle and the same angle-to-Circle diffeomorphism at any order | Registered 7445414192 after five complete interfaces and exact chart-transition reuse were independently reviewed in `ANGLE_ATLAS_PLAN.md`, before `AngleAtlas.lean` existed; actual topology and both physical functions retained; original reuse agent owns implementation |

UT6 takes a continuous stabilized `J_x : (U_x × ℝ) ≃L V_x`, its continuous inverse, a section `k`, and an actual continuous fiber isometry `Q` carrying normalized `J_x(0,1)` to `k_x`. It constructs `C_x : U_x ≃L k_xᗮ` and a base-preserving homeomorphism from `TotalSpace U` to the actual perpendicular total space. Its forward action is the projection of `Q J(w,0)` and its inverse is the first component of `J⁻¹ Q⁻¹`. The unit norm and continuity of `k` follow from these inputs. The rank-based producer supplies `Q` in the intended pulse application. The initial stabilized data, identifications of the remaining canonical summands and the full finite iteration remain separate obligations.

Exact B10 reuse for UT6: `TransverseComplement.lean` blob `ab9d3b231c7fa8225af88bbf906b298cf1b5705f`, `ProjectedStableInverse.lean` blob `418c54ba3671679c549b77a1c8fb553ae873792c`, both verified on published main. Their pointwise projection algebra is not duplicated.

UT7 (`ElectedLineCancellation.lean`) takes two actual stable splittings
`J_z : (U_z × ℝ) ≃L D_a` and `K_z : (W_z × ℝ) ≃L D_a` into the same interval-pullback target,
with continuous forward and inverse total-space actions. The target is a smooth Riemannian
bundle on the compact boundaryless zero slice, of rank greater than its base dimension plus one.
UT5e2 elects one `Q` for their normalized last images. UT6 applied to `J,Q` and to `K,id`
then gives two equivalences to the same true perpendicular space. Composing the first with
the inverse of the second yields one `U_z ≃L W_z` and a base-preserving homeomorphism
of the actual total spaces, with both formulas agreeing with that same fiber equivalence.
No `Q`, homotopy or auxiliary section appears as an input of UT7. The identity of the
remaining target follows from the second actual stable splitting, without treating its
transverse image as orthogonal or replacing the ordinary product norm by a Hilbert norm.
The complete finite iteration and production of its successive stable splittings remain
separate nodes.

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

