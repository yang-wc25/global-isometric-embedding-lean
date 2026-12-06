# AH40 reuse inventory

The existing compatible dependency graph is retained. No Lake or toolchain file is changed.

## Existing external assets

| Asset | Pinned source and exact use |
|---|---|
| Lean / Mathlib | Lean 4.35.0, compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Use genuine quadratic maps, continuous-linear operator norms, finite function norms, measure monotonicity and real powers. |
| Parallelizable export | `yang-wc25/global-embedding-lean@3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` is already in Lake. Its older endpoint assumes parallelizability and targets `s_n+1`; it is not the requested theorem. AH38 already reaches the appropriate low-level Schur and physical-reading interfaces. |
| Development archive | Existing inventory `yang-wc25/global-embedding@e81c8183cb1d6c7ccd6ef7643fa292ec31afe991`; no private archive or overlapping implementation is copied. |
| Local critical-dimension proof | Existing inventory `ivwumupy/JanetCartan@bfbed1e1b5b191c0932f05b597406dc6e9374db1`, local embedding for dimension at least five. Earlier licensing/full-endpoint audit limits remain. This local PDE endpoint is not needed for AH40 and is not substituted for the global construction. |
| Sphere eversion | Existing upstream inventory `33ab3d626854a0f0f04ed5772e3102d652e96475`; adapted namespaced sources already occur in the old export. No second package or nonexistent K-theory theorem is introduced. |

The prior root [REUSE.md](../../../REUSE.md), B01 [REUSE.md](../REUSE.md), and AH38 [REUSE.md](../NativeOrdinaryFamily/REUSE.md) were read again at the AH40 baseline. Their exact identities are recorded in `source-intake.json`; this packet does not claim a new full build of those external endpoints.

## Actual leaf inputs and comparison sources

| Source | Git blob | UTF-8 bytes | Role |
|---|---|---:|---|
| `CriticalEmbedding/CompactParametrix/SCHUR_JET_REUSE_HANDOFF.md` | `d9dba84279119d30ccd55710e54aa996f2f1257e` | 7199 | B03's existing argument, lines 22 and 24; mathematical credit |
| `CriticalEmbedding/NewBatch01/FiniteJet.lean` | `c0fc8b66b7e789075d6a8acc5af436f39712857d` | 7774 | Actual quadratic coefficient functional and outer-product evaluation |
| `CriticalEmbedding/NewBatch01/HostJetFloor.lean` | `bf81a087a971e9306a68eb0477e6f6e926273f1d` | 4199 | Fixed homogeneous coordinate equivalence and coefficient norm |
| `CriticalEmbedding/NewBatch01/HostRefinements/QuadraticNormalization.lean` | `e200c136ec0f7cb6410ce63351e8cdfb1f60aeea` | 3015 | Published coefficient-norm scalar law |
| `CriticalEmbedding/NewBatch01/NativeOrdinaryFamily/Reference.lean` | `5635bce51cd6b391aaaef33f7e504af9e0831922` | 13204 | AH38 exact geometric and prescribed-metric producer |
| `CriticalEmbedding/NewBatch07/Sublevel/NormalizedFamilySublevel.lean` | `5f63f0531545753e065e00179574b48463401ef8` | 3049 | Comparison: stronger analytic/compact/density interface reselects an index |
| `CriticalEmbedding/NewBatch07/Sublevel/PositiveMultiplierSublevel.lean` | `2fc786426286da6c2e1274c434058b59b53c560c` | 3556 | Comparison: compact continuous positive multiplier; reusable real-power calculation |

Root fetched each complete body at `b304a112525dc2d1864477d9b21f3902f4d808f7` and recomputed its length and Git identity against the complete tree. SHA-256 values and actual imports are in [source-intake.json](Logs/ah40-phase1-01/source-intake.json). Independent review also checked the seven tree identities and recovered the AH38 original header exactly.

B07's existing general estimates are not re-proved. Neither comparison source directly accepts a pointwise bounded physical test direction and retains a previously supplied `N` with the explicit new floor. The new producer adds precisely that adapter. It does not assume a compact family of quadratics, a continuous choice of `v`, or a varying-frame uniform bound.

## Coverage and deduplication limits

At `0063ce8c`, 1544 Lean paths were enumerated, and 121 related canonical B01/B07 sources were actually read: 82 local sources checked against Git and 39 pinned remote sources. Fourteen newly published B10 canonical sources were additionally read after `b304a112`. The GitHub code index reported incomplete results even for a known positive query. This is not a claim that all 1544 sources were read or searched completely.

The complete pre-registration Issue 1 ledger had 593 comments, ending at `7458317295`, ordered `[id,body]` digest `624feb3d96bb895d7dfd8057adec68c19451bce13c9c7a6cceda5eceb1952af8`. No AH40/new-path/public-name claim occurred there, and the proposed directory was absent from the full 11282-leaf tree. Root then registered `7458518432`; root and independent review actually read it back.

B10's eight new first-jet interfaces are retained. AH40 neither copies them nor claims their downstream geometric obligations. Root's foreign update review read all fourteen new canonical files and six supporting UTF-8 files, 20 bodies totaling 285082 bytes. The independent reviewer read 23 UTF-8 bodies totaling 336214 bytes. Neither review read the 25 compressed bodies through this connector, which rejects non-UTF-8 blob content. Full-tree identities establish preservation of all 166 additions; these limited body reviews are not labeled complete binary evidence validation.

## Exclusions and handoff

Original P05.02.a owns the full determinant Hessian and uniform actual physical `b,M`; Q02.04 and B07/C11 own the radial coefficient, sampling law and measurable joint event. The fixed second-frame coordinate bound is internal to this adapter. A moving frame's common bound remains an explicit downstream input.

AH39's one public and three anonymous declarations remain unchanged. Its two actual post-publication receipt bodies and the publication-comment review are carried forward verbatim in this packet. No new native compilation result is inferred from them.
