# New batch B05: actual bundle transport, election and smoothing

This window supplements, without replacing, the original Stress S04a claim. Its own Issue #1 registration is [7440954569](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7440954569). Baseline: a862fc21c96dc7041e485a5c4f620df6d0a19391.

The mathematical source remains 60a95780c6dbbfca98a43b67b6837965cf17ff1d, TeX blob c823daa54a9eac94ac2c2fc5926082c84ab415ab, lines 1542–1546. The desired construction takes an actual continuous homotopy of unit sections of one Riemannian vector bundle over a compact base and constructs a continuous fiberwise isometry transporting its endpoints and their perpendicular complements.

## Verified first packet

The following five producer modules and their four concrete consumers passed strict Lean 4.35.0 compilation. `Checks.lean` prints the transitive axioms of all 37 public declarations exactly once; every result is exactly `propext`, `Classical.choice`, `Quot.sound`. The raw logs and matching source-hash receipts are in `verification/`; the mathematical and independent kernel review is in `AUDIT.md`.

| Module | Constructed output | Required geometric input |
| --- | --- | --- |
| `UnitSubdivision.lean` | One finite subdivision with positive inner products in every fiber | Jointly continuous unit homotopy over a compact base |
| `FiniteTransport.lean` | Ordered composition of actual rotations; inverse, naturality and true perpendicular isometric equivalence | A finite unit chain with nonzero rotation denominators |
| `BundleTransport.lean` | The actual forward and inverse total-space maps, and a homeomorphism of the endpoint perpendicular total spaces | A continuous Riemannian vector bundle and the supplied unit homotopy |
| `TwoStepBridge.lean` | Explicit normalized two-chord homotopy and continuous two-step transport | A continuous auxiliary unit avoiding the two antipodes |
| `PullbackInterval.lean` | Homotopy of actual pullback sections over the entire pulse interval | A unit homotopy on the pulse-zero slice |

The four consumers check an empty base, ordinary product-coordinate continuity, correction of an isometry from a different stabilized bundle, and a closed three-edge chain in dimension three with nontrivial action on the perpendicular plane. Relative identity requires stationarity of the whole sampled homotopy at the point; endpoint equality alone is insufficient.

The first packet was published as `f031f662a4ca2418646b3135811335f1051aa077`,
with expected parent `39fa74c5c73065ee001b42b4e853d0925110895f` and `force=false`.
All 50 submitted UTF-8 contents were read back at that immutable commit and
matched in full. The three explicit Lake targets passed both before
publication (2,899 jobs, 34.23 seconds) and after readback (2,899 jobs,
2.25 seconds). The original seven Lean files remain frozen.

`All.lean` is the first isolated producer import. `Checks.lean` also includes
the first concrete consumers and explicit axiom queries. The public
dependency graph and entry remain unchanged. The public entry currently
defines the proposed Theorem 1 as a proposition and has no proof of it.

## Verified second packet

The eight modules below have actual strict compiler successes and native
axiom queries. Their independent joint check passed for all 19 producer
declarations and four concrete consumers in `ChecksNext.lean`: 23 of 23
queries returned exactly the three standard axioms. Its eight imported
source files and eight imported objects stayed hash-identical throughout
the check. The explicit four-target Lake integration also actually passed:
3,224 jobs in 37.84 seconds. All 17 source files in the two released scopes
remained unchanged during that build. `AllNext.lean` imports only these
second-packet producers.

| Module | Actual output | Material premises and boundaries |
| --- | --- | --- |
| `TwoLineElection.lean` | One actual smooth auxiliary unit avoiding both antipodes | Compact Hausdorff boundaryless smooth base; smooth metric bundle; `dim(base)+1 < rank(fiber)`; no global frame |
| `HemisphereApproximation.lean` | Smooth unit with strictly positive pairing against the given continuous unit | Compact smooth base with corners and the actual smooth metric; no rank inequality |
| `PullbackTransport.lean` | Forward/inverse transport and perpendicular homeomorphism in the genuine pullback bundle | Supplied unit homotopy; exact relative stationarity retained |
| `RelativePullbackTransport.lean` | Full pulse isometry extending the same prescribed zero-slice operator | Genuine pullback; full operator equality on the zero slice |
| `ContinuousUnitTransport.lean` | Elect one actual isometry between arbitrary continuous unit endpoints | The two-line rank condition; no supplied auxiliary section or homotopy |
| `DimensionPulseTransport.lean` | Elect one full-pulse isometry and both actual perpendicular-space maps | Actual pullback of the smooth metric bundle; election only on its boundaryless zero slice |
| `PositivePairingSelection.lean` | Convex directional positivity, injectivity, and one neighborhood controlling all source directions | Finite source model and jointly continuous evaluation in the actual target bundle |
| `SmoothBundleIsomorphism.lean` | Smooth fiber injection, or one smooth fiber equivalence together with its same smooth inverse | Actual continuous forward evaluation; actual fiber injectivity or equivalence; compact smooth base with corners |

The last construction is qualitative: it preserves positive pairing with
the original map and hence injectivity. It does not assert isometry or a
prescribed operator-norm error. Its output is sufficient to smooth a
continuous bundle isomorphism after a completed cancellation construction.
It uses the original `Phase1.contMDiff_bundle_inverse`.

The four independent consumers address a genuine real line bundle, a
uniform positive pairing floor including the empty base, failure of norm
closeness under arbitrary positive scalar multiplication, and the actual
bijectivity of the straight segment from the original equivalence to the
same selected smooth equivalence.

## Continuing proof nodes

`DEPENDENCIES.md` and `ROW_CANCELLATION_PLAN.md` fix the subsequent fine
interfaces before implementation. UT6 constructs a true one-line
transverse-complement equivalence by directly importing B10's published
projection algebra. UT7 elects the needed isometry and cancels two actual
stable splittings into the same pullback target. These are separate from
the fixed second packet.

UT8 constructs the canonical Riesz right inverse of a surjective scalar
row, then uses Mathlib's actual right-inverse splitting. UT9 retains the
same named coordinates in every prefix of a full held epimorphism. The
proposed finite iteration uses these actual successive kernels with the
original restricted metric and the already published nested-kernel
identifications. The full finite iteration, its precise pullback/model
identifications, and the manuscript's original held-surjectivity input
are still open. A condition on a supplied held map is not its existence.

Three direct Astra Ultra agents only; no descendants, schedules or wake-ups. All code changes are confined to this directory. No custom axiom, admitted proof, or unchecked geometric input is permitted.

## Exact reuse

- Lean 4.35.0, compiler eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
- Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 (Apache 2.0), already pinned by root Lake/manifest.
- globalEmbedding 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b, existing dependency only. No parallelizable or plus-one endpoint is consumed.
- CriticalEmbedding.Installation.PulseRotation: existing rotation formula, true ambient isometry, sends-held identity, orthogonal-image identity and smooth dependence. Do not duplicate these proofs.
- Mathlib.Topology.UnitInterval: exists_monotone_Icc_subset_open_cover_unitInterval.
- Mathlib.Topology.Maps.Proper.Basic: isClosedMap_fst_of_compactSpace / isClosedMap_snd_of_compactSpace.
- Mathlib topology/geometry of Riemannian bundles for fiberwise inner products, addition and scalar multiplication.
- Original Stress supported spanning sections and finite-parameter avoidance for a single common parameter; Mathlib's convex smooth-section selector for the actual halfspaces/Hom fibers.
- Original Foundations smooth bundle inverse and kernel atlas/metric/nested-kernel comparison; B10's published `TransverseComplement` and `ProjectedStableInverse` only for subsequent UT6/UT7.
- JanetCartan bfbed1e1b5b191c0932f05b597406dc6e9374db1 and SphereEversion 33ab3d626854a0f0f04ed5772e3102d652e96475 were inventoried against REUSE.md; no new import or source copying is needed. Their known licensing/full local-endpoint compilation boundaries remain unchanged.

An empty base is allowed. Orientation, connectedness and a global frame are not assumptions.

