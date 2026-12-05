# New batch B05: transport along a homotopy of unit sections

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

`All.lean` is the isolated producer import. `Checks.lean` also includes the concrete consumers and explicit axiom queries. The public dependency graph and entry remain unchanged. This packet supplies the transport part of S04a; the initial stable isomorphism, its orthogonalization, existence of the endpoint homotopy, cancellation iteration and final smooth approximation are separate obligations. The public entry currently defines the proposed Theorem 1 as a proposition and has no proof of that proposition.

## Continuing proof nodes

`DEPENDENCIES.md` records the fine dependency graph before implementation. The next producer elects an actual smooth auxiliary section in a nontrivial bundle, using the existing supported spanning sections and finite-parameter avoidance. Its required strict inequality is `rank(E) - 1 > dim M`. It must be applied on the boundaryless pulse-zero slice, with an actual identification of the target as a pullback. An uncompiled draft is not part of the verified packet.

The interval bridge supplies continuous homotopies. Iterated cancellation must also preserve the needed smoothness on the zero slice or prove an intermediate approximation theorem. The mixed-regularity plan separates downward pulse contraction, a smooth middle rotation and upward pulse expansion. Its relative-identity and smoothness conclusions remain separate checks until compiled.

Three direct Astra Ultra agents only; no descendants, schedules or wake-ups. All code changes are confined to this directory. No custom axiom, admitted proof, or unchecked geometric input is permitted.

## Exact reuse

- Lean 4.35.0, compiler eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
- Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 (Apache 2.0), already pinned by root Lake/manifest.
- globalEmbedding 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b, existing dependency only. No parallelizable or plus-one endpoint is consumed.
- CriticalEmbedding.Installation.PulseRotation: existing rotation formula, true ambient isometry, sends-held identity, orthogonal-image identity and smooth dependence. Do not duplicate these proofs.
- Mathlib.Topology.UnitInterval: exists_monotone_Icc_subset_open_cover_unitInterval.
- Mathlib.Topology.Maps.Proper.Basic: isClosedMap_fst_of_compactSpace / isClosedMap_snd_of_compactSpace.
- Mathlib topology/geometry of Riemannian bundles for fiberwise inner products, addition and scalar multiplication.
- JanetCartan bfbed1e1b5b191c0932f05b597406dc6e9374db1 and SphereEversion 33ab3d626854a0f0f04ed5772e3102d652e96475 were inventoried against REUSE.md; no new import or source copying is needed. Their known licensing/full local-endpoint compilation boundaries remain unchanged.

An empty base is allowed. Orientation, connectedness and a global frame are not assumptions.

