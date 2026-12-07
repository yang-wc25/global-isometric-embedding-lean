# Ownership and source boundary

This phase freezes only TB10.N01.C5.A1, an anonymous consumer at the proposed path CriticalEmbedding/ThirdBatch10/BufferedAffineCheck.lean. It uses the original C5 producer and the same literal scalar Φ(y,t)=r(p(y),s₀(y)+a*t). No proof body or canonical Lean file is present.

ThirdBatch10/Checks.lean already handles a fixed affine contraction of a globally measurable scalar under a source with bounded density. The new head obtains a measurable buffer from pointwise ambient C¹ information and permits p and s₀ to vary measurably with y. Its abstract source μ remains arbitrary.

The earlier ThirdBatch08/FIXED_MATERIAL_SOURCE_SKETCH.md remains prior work. At project commit 29351dba8920dc806f96f2702897a6ad2dbf48f9 it is 5764 bytes, Git 4e4e1a127412e3bc5f51231f86e640a8fe613aff, SHA-256 785afde86b94d71f93fd3e34ab71299587ad783f04e0e1610e3d10f2c2aad09b. It already describes fixed p, Unit transverse space and an actual one-dimensional source law inside the protected time interval, using the existing scalar extension. Its ownership is unchanged. A1 adds no physical chart, opening direction, phase/frame identity, arithmetic bad-event producer or sampling-law identification.

For H31, the caller supplies inclusion of the entire original closed box into the same guard. If s₀ is taken from the moving hitting time τ, its measurable restriction and extension must preserve τ on the parameter support. A uniform time window follows after shrinking near p₀ by continuity and τ(p₀)=t₀ strictly inside the guard. A bound on center displacement plus a*max(|lo|,|hi|) strictly below the distance from t₀ to the endpoints is sufficient. Pointwise interior membership alone does not give a common margin. If p changes with the slice time, the additional parameter derivative remains unpaid by this head.

P need not be finite dimensional, complete or second countable. The real factor supplies the product Borel instance. Y has only a measurable structure. Finite-order neighbourhood regularity is applied at order 1, and each full real time curve supplies ambient endpoint neighbourhoods. No global measurability of r or finiteness of μ is introduced.

C5 remains an archived unaccepted candidate. Its canonical BufferedSubmersion.lean was absent in the independent fixed-28b5b899 query. The single import in this header is a dependency interface, not evidence of an installed or accepted module. The original native gates remain required. Exact Theorem 1 is open.
