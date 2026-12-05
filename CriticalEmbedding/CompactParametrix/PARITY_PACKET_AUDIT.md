# Independent audit of the exterior parity representation and its projection

For $V=\mathbb C^m$, the published `P02.parityExteriorSpace V b` is the dependent product of the actual exterior powers over the degrees $0\le q\le m$ of parity `b`. Its published action applies $\Lambda^q(-I_V)$ on each component. CP18 uses that same space, filter and action. The forward blade-index equivalence retains each underlying subset. Its inverse recovers the degree as the cardinality of that subset. The coordinate evaluation law identifies each entry with the corresponding entry of the original degree component.

`exteriorParityEquiv` is a complex linear equivalence on the original algebraic representation. `exteriorParityInclusion` is an isometry between Euclidean spaces. Extending coordinates by zero embeds the selected parity blades into the full exterior Hilbert model. After this inclusion each family equals the sum of its original homogeneous components in the exterior algebra. The action used on the full space is induced by `ExteriorAlgebra.map` applied to $-I_V$. Thus it fixes the unit in degree zero and sends a vector generator in degree one to its negative. For $m=0$ the even space contains the vacuum and the odd space is zero.

CP19 has one public operator identity. The sum of the CP17 orthogonal degree projections over exactly the original parity filter equals `U.starProjection`, where `U` is the range of the actual CP18 inclusion. The theorem constructs completeness of `U` from finite dimensionality. The selected-coordinate calculation uses the corresponding basis vector in the range and self-adjointness of the projection. Every opposite-parity coordinate vanishes on the range by extension by zero. The range and fixed-vector consequences already come from Mathlib.

## Verification checkpoint

The CP18 interface was registered before implementation in Issue 1 comment `7443077531`. CP19 was registered in `7443389655`. Their frozen signatures are in `PARITY_PLAN.md` and `PARITY_PROJECTION_PLAN.md` respectively.

| Source | SHA-256 at this checkpoint | Observed verification |
| --- | --- | --- |
| `ExteriorParity.lean` | `96eba78eb5bf4341b88a46effd2902cf36e49fc2fc8613d3d661247fdb46d483` | Strict Lean exit 0 in 2.225 s, `Logs/ExteriorParity-exterior07.log` |
| `ExteriorParityTransport.lean` | `b8b388c0b96d381e15b4b08c30bf361901f21d46c310b1f70067ea41f548b7b6` | Strict Lean exit 0 in 2.573 s, `Logs/ExteriorParityTransport-exterior07.log` |
| `ExteriorParityChecks.lean` | `e975de987a01a6c6e5274898f3d142d67d3d36b33fc96185b5f90271cca8e61a` | Five consumer examples and eight axiom queries pending |
| `ExteriorParityProjection.lean` | `7477853900692ff9f535b9f23a2b42f55916d95815c17868f906ddd2424657ce` | Strict producer pending |
| `ExteriorParityProjectionChecks.lean` | `32855d09cbf1b16b4265403d56d45266e6624ef938e1596426895ab0a47f1625` | Three consumer examples and one axiom query pending |

The two successful strict receipts match both source hashes and the raw-log hashes `e63073df996ca1953c76832ebaa6676195024efa9974ddbb39b57338e2b00dc8` and `0bd29abc59685770f00a2e457ca493015d1e6039ea049cbd657156832993d462`. Both used Lean 4.35.0, warnings as errors and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The sources use ordinary Lean imports to consume the published `P02.ExteriorParitySum` interface.

The CP18 consumer tests the even vacuum and zero odd family at dimension zero, a degree-one generator in dimension one, independent degrees zero and two in one dimension-two even family, and the full action on an arbitrary original family transported through the coordinate equivalence. The CP19 consumer tests the native projection range and fixed-vector formulas and the zero odd projection at $m=0$. The shared `sectors_lake08` time limit skipped these parity commands. All nine consumer axiom results and the combined parity Lake gate are pending at this checkpoint.

## First consumer execution

The batch `sectors_lake09` strictly compiled `ExteriorParityProjection.lean` at source SHA-256 `7477853900692ff9f535b9f23a2b42f55916d95815c17868f906ddd2424657ce` in 3.285 seconds, exit zero. Its raw log has SHA-256 `a3b4250f191393b0b9a7771b8358a1ed33f56263a4949439bacf81c002022a03`.

Both consumer commands ran and exited one. The CP18 vacuum example required an explicit function out of `Fin 0`. The CP19 zero-dimensional odd example required a proof that the original filtered degree set is empty. The two raw logs have SHA-256 `f80684621cd4673804520502608dff09e019d108e70075eeb7caab5d314c882e` and `1686fa68b692edd907b0738b1e41017cff55cc27661dfa6b7ad9eafb5e8d9117` respectively. The raw compiler output printed all eight CP18 queries and the CP19 query, each with the standard three axioms. The revised consumers await strict rechecks and the parity packet awaits its own Lake gate.

## Completed strict gates

Both repaired consumers passed with warnings treated as errors using the same pinned Lean and Mathlib. All eight CP18 declarations and the CP19 identity appeared in the successful native axiom output, each with precisely `propext`, `Classical.choice` and `Quot.sound`. The independent check compared the nine printed names to the nine queries and verified both source hashes and raw log hashes.

| Consumer | Source SHA-256 | Strict raw log | Raw SHA-256 | Exit and elapsed |
| --- | --- | --- | --- | --- |
| `ExteriorParityChecks.lean` | `4b98cf5441f8eaa03e4222ea9d680224292677e6267e6af57b8c39fc8e896dc3` | `Logs/ExteriorParityChecks-degree_post20.log` | `ae980cd5494738ff7a85d2f8b5eb3950ee88374bca91f2c865db5eb4f085cafa` | 0, 4.182 s |
| `ExteriorParityProjectionChecks.lean` | `d70c6bf095d07244c6fcc41949455019223c51daf6a29c3cd9626f04f5f455a0` | `Logs/ExteriorParityProjectionChecks-degree_post20.log` | `a4a475ee2f275872fe9c29921c81fb84041e10076bb6f7691c888487754d3cd7` | 0, 2.726 s |

All five parity source files have strict exit-zero receipts. Their nine public declarations consist of four theorems, three definitions and two abbreviations. All eight anonymous consumer examples now elaborate. An explicit Lake build targeting the parity consumers is pending at this checkpoint.

## Completed explicit Lake gate

Lake targeted the two parity consumers, the square-zero Hilbert consumer and the unchanged project target. It built all seven packet modules and completed 2,684 jobs with exit zero in 27.947706 seconds. The command began at 19:20:22.007005 UTC on 2026-12-05. The independent check recomputed all 14 tracked source hashes, confirmed equality before and after the build, and compared all 11 packet axiom outputs with the three consumer source files. The nine parity declarations and the two square-zero theorems each printed the standard three axioms. The shared raw log is `Logs/selected-lake-parity_energy_lake21.log` (SHA-256 `5d4144cd14fa785058bf715bc93ba5124deb4e8f29492ee1b0ee71c4801d110f`) and the paired JSON hash is `5c0a6b9e46733623057c57eb62cf9a4b74c73b35c708a828184b86525f177a0f`.

Lake printed 12 module-format notices. One was the ordinary-format `ExteriorParityChecks` import of `Mathlib.Tactic.NormNum`. Four were from the original two P02 trace modules and seven were from the existing induced-metric and target-proposition modules. The ordinary parity files consume the published P02 representation, and their strict direct Lean runs returned zero. The two upstream P02 modules also reported their own axioms under their own namespace.
