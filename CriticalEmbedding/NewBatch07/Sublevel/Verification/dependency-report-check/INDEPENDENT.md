# Independent audit of the two-packet dependency graph

The final second-packet gate passed all 28 recorded commands. Independent verification recomputed the SHA-256 of all 13 source files named in the gate, checked every recorded exit and log, and parsed the strict `#print axioms` output. Each of the 26 roots in the second manifest and each of the 88 roots in the two-packet aggregate reported exactly `Classical.choice`, `Quot.sound` and `propext`. The 26 individually parsed closures also matched the gate's `axioms.json` entry for entry. The gate records the version check, 13 module/check Lake targets, the repository root target and 13 warnings-as-errors Lean checks. The repository root target checks the current public proposition. The mathematical proof of Theorem 1 remains open.

The gate's raw `summary.json` records `2026-12-05T17:40:23.648155+00:00` through `2026-12-05T17:41:59.930234+00:00`. These are the gate process's own timestamps. Earlier strict receipts and filesystem displays retain their own clocks.

## Reachability and private proofs

The dependency reporter exited zero. Its raw stdout parses as the same JSON object as `dependencies.json`. An independent traversal from the union of both declaration manifests checked the local targets of every edge in `typeDeps` and `valueDeps`.

| Check | Independent result |
|---|---:|
| Distinct public roots with the exact manifest module | 88 of 88 |
| Reachable local nodes with inspected type and body | 98 of 98 |
| Local theorem bodies / definition bodies | 96 / 2 |
| Distinct directed local edges in the union of types and bodies | 127 |
| Named private helpers / additional generated helpers | 5 / 5 |
| External leaves with identified defining modules | 1,403 of 1,403 |
| Missing values, unresolved targets or external leaves without a defining module | 0 |

Every local node is reachable from a manifest root. Every reported external leaf occurs in a local type or body. The graph follows local constants recursively to the boundary of the two checked packets. The separate recursive axiom queries cover the axiom dependencies of external results as well.

| Named private helper | Public declaration with a direct edge |
|---|---|
| `exists_interlaced_deriv_zeros` | `exists_iteratedDeriv_eq_zero_interior`, `exists_iteratedDeriv_eq_zero_of_nodes` |
| `iteratedDeriv_eval_polynomial` | `exists_iteratedDeriv_eq_factorial_sum_interior` |
| `exists_window_of_analytic_germ` | `exists_compact_analytic_sublevel_bound` |
| `exists_product_window_of_analytic_slice` | `exists_uniform_sublevel_of_continuous_angular_jets` |
| `angular_slice_contDiffAt_of_joint` | `exists_uniform_analytic_sublevel_bound`, `exists_uniform_analytic_sublevel_bound_of_open_host` |

The five generated helpers occur in the proofs or definitions for scalar sublevel constants, packing, parametric local estimates, and the first-nonzero-order product formula. The normalized-family theorem reaches 52 local nodes including itself. Its three direct local dependencies are the open-host continuous-angular-jet estimate, the positive multiplier estimate and the compact density estimate. The coalescing-root example directly uses the smooth open-host theorem and the proved curvature of the same shifted square. Its explicit half-power counterpart directly uses that curvature and the interval estimate.

## Recomputed SHA-256 values

| Artifact | SHA-256 |
|---|---|
| `../run-second-2026-12-05/summary.json` | `0f50fcba9ea18fad6e26002726d8563fea7b936128fe9a60caef07c01f8c9635` |
| `../run-second-2026-12-05/axioms.json` | `798df6ff0307397670a60f6ac5511069ab0699684304a859af6adc2b98d9267f` |
| `../run-second-2026-12-05/strict-ChecksSecond.log` | `2efa70f6094dbf77011b8975ce14f3e10cb15d3b98833faa8b0fde19ef265d45` |
| `../strict-second-initial-success/AllChecks-strict.log` | `13a953056771e391c4da53726884c9435a9ace32f433d02d8caf49b0dc288029` |
| `../DependencyReport.lean` | `c9f891875cb8bc4a8b1516993a8150c8878a24ec82f3dfbb526047d44d4255a9` |
| `strict.log` | `c13cbdfa076192e424b132d782bbeed6541a3ff06ab277d7a4da06a371f94b68` |
| `dependencies.json` | `b8c8baae3da157757ed3de6c95a2af02529e995cf128f50e55bd6267a229fef9` |
