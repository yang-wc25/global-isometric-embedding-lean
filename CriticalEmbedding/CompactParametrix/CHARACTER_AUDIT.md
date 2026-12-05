# Character of the sign action on exterior powers

CP13 proves the finite-dimensional character calculation used at manuscript lines 1776–1783. If a scalar acts by $aI$ on a module, it acts by $a^q I$ on its actual degree-$q$ exterior power. For a finite-dimensional vector space of dimension $m$ over a field $K$, the trace of the induced negative identity on that exterior power is $(-1)^q\binom{m}{q}$ in $K$. Its alternating trace, summed over $q=0,\ldots,m$, is $2^m$ in $K$. The complex representation in the manuscript is a specialization.

| Public theorem in `CriticalEmbedding.CompactParametrix` | Hypotheses and result |
| --- | --- |
| `exteriorPower_map_smul_id` | Scalar action on the actual exterior power of a module over any commutative ring. |
| `exteriorPower_map_neg_id` | Specialization to $-I$ over the same ring and module. |
| `trace_exteriorPower_neg_id` | Trace in one exterior degree over any field and finite-dimensional vector space. |
| `alternating_trace_exteriorPower_neg_id` | Alternating trace through the ambient dimension, including dimension zero. |

`ExteriorChecks.lean` contains four independently written consumers. Every scalar, including zero, induces the identity in degree zero. Degrees above the ambient dimension have zero trace. A space of dimension zero has alternating trace one. In characteristic two the field-valued alternating trace vanishes in every positive dimension.

## Strict Lean verification

Lean 4.35.0 ran each file with `-j1 -DwarningAsError=true` against Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All three commands exited zero. The source and raw log SHA-256 values below were independently recomputed from disk and checked against each receipt. Each source hash agreed both before and after its command.

| Source | Source SHA-256 | Raw log under `Logs/` | Log SHA-256 | Seconds |
| --- | --- | --- | --- | ---: |
| `ExteriorScalar.lean` | `a25e88766f6fc6740db07910dccb84e674840e31a27711170f5dd5cde49edbd2` | `ExteriorScalar-cp13_01.log` | `899aaaea93df389c89690eb6eff0b10cd1dd9304066df20a9f01c48db074a399` | 2.027 |
| `ExteriorTrace.lean` | `2b889612754c504c2ac5669e97c958335ceffad65a114fc2adb6ffe5e54ff925` | `ExteriorTrace-ext_all01.log` | `5df8da1fb396a776e12f53c597e1337339d5853790af049ed46c253021f736bd` | 1.622 |
| `ExteriorChecks.lean` | `128a09d91b9cc5e5a578af186022d71465a2679299933e1f2106d9612ea9f564` | `ExteriorChecks-ext_all01.log` | `8cfa82912e455f2874c6569be5224cb000d0f2c2717f5f5dcb141e2d9d088ba2` | 1.418 |

The strict consumer printed the transitive axioms for all four named theorems. Each list was exactly `propext`, `Classical.choice`, and `Quot.sound`.

## Lake verification

On 2026-12-05 at 17:35:54 UTC the combined command `lake build --fail-fast +CriticalEmbedding.CompactParametrix.ExteriorChecks:olean CriticalEmbedding` started. It exited zero after 6.656 seconds and reported 2,665 jobs. Its log contains the same four explicit axiom lists. The independent check also matched all three source hashes against the hashes recorded before and after that build. Seven previously existing module-format warnings were replayed in `GlobalEmbedding.Paper.InducedMetric` and `CriticalEmbedding.Foundations.Target`. The three CP13 sources were warning-free.

The combined raw log is `Logs/ExteriorChecks-lake-ext_lake03.log`, SHA-256 `e20cdf199b3eba5a29fbc7cd18c1b6f308204ff0f0ff7e650fa56dc96cb45636`. Its command receipt is `Logs/ExteriorChecks-lake-ext_lake03.json`, SHA-256 `48f0597c9ab17b3e76b67c660b3ddac285421bb488f9e6e1f428c73304c59565`.

The verified result supplies the exterior character factor in the manuscript's equivariant index calculation. The default project target exposes the target proposition. Proving Theorem 1 additionally requires the actual analytic pairing and the remaining manuscript implications.
