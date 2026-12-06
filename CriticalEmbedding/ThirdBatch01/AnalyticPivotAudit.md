# Native audit of the moving analytic pivot

## First joint attempt

On 2026-12-06 the command `successors-build-01` requested both KernelChecks and AnalyticPivotChecks. The joint command exited 1. The kernel targets were accepted and the only failing target was MovingRegisterAnalyticPivot. The initial analytic producer was 13119 bytes, Git `cf158eb94b42052bb06b4b4f6f96ad9514d9b80d`, SHA-256 `137bfb2d3cd88b590002f41942f4df72d6cdbdae6e80263b0696775ca89f2d86`. The independent reviewer matched the raw log digest `3b9f81bba84d0ced35f40356c067ddf00e7b6a4daf761adfd85e3bff04657406` and all 21 inputs across the receipt’s start and finish snapshots.

| Initial producer line | Observed Lean diagnostic |
| ---: | --- |
| 69 | Composition inferred the subtype inclusion as the inner map instead of the specified function into the ambient space. |
| 76 | The qualified constant `Matrix.mulLinearMap` was unknown. The fixed Mathlib source defines `mulLinearMap` in the root namespace. |
| 77 | The composed bundled bilinear map did not match the expected matrix product at the preceding unresolved definition. |
| 190 | Rewriting did not find the product of the pivot and its inverse. |
| 214 | The conversion of the kernel projection to a continuous linear map failed to infer compatible module structures. |
| 228 | Composition with the kernel inclusion inferred an inner map with a different source. |
| 265 | Rewriting did not find the actual pullback rank until the first coordinate of the inverse witness was identified with the original matrix. |

The dependent file AnalyticPivotChecks did not elaborate in this attempt. This run produced no axiom result for the analytic pivot theorem and no accepted result for its two complex examples.

## Repair awaiting native validation

The second producer candidate is 13888 bytes, Git `63f75f792dfadead0ae0967ca19871df079a158e`, SHA-256 `836e1da2a0890477dcf6ce5d95df938a5737ccb99b2647b0c8cbd8be80dc4722`. Static comparison preserves the sole public statement byte for byte. It keeps the same fixed kernel, global forward map, inverse on the named pivot open, and all actual rank tests on the same matrix of rank r. The revised proof makes the inner functions explicit, lifts ambient analyticity into the symmetric subspace and then its fixed kernel, and transports the inverse rank using the right-inverse identity. The complex checks retain SHA-256 `d8f57f0cdbcbe88ec74151620c0a0452803f7b3d7c510dcbeb6112364d5a206c`.

At this audit the second producer had received static review. A successful native result, the full printed public type, the axiom output and acceptance of the two complex examples were pending. The separately planned real-smooth consumer also awaited native validation. Theorem 1 remains open.

## Native results through 21:03 UTC on 2026-12-06

Lean accepted `registerRestrictionAnalyticPivotChart` in `successors-lease-02-build-04`. Its public statement matches the frozen plan byte for byte. In the final inverse rank argument the proof reads the compressed form directly on the explicit inverse witness. This uses the same matrix, the determinant condition on the chosen pivot, the hypothesis that its rank is r, and the specified cutoff k. The single theorem retains the local 800000-heartbeat limit.

| Lease command | Exit | Observed result |
| --- | ---: | --- |
| `build-01` and `build-02` | 1 each | Both ran the 13888-byte producer and reached the 200000-heartbeat limit at `whnf` in the last rank argument. A failed copy guard left the same input for the second run. |
| `build-03` | 1 | The first run with the local 800000-heartbeat change reached 800000 at the last rank argument. |
| `build-04` | 1 | The revised producer built in 29 seconds. The complex checks reported one error in the empty-pivot set identity and one in the one-by-one matrix computation. |
| `build-05` | 1 | The complex checks still reported the empty-pivot simplification error. The first real-smooth consumer failed to synthesize continuity of real scalar multiplication on the concrete nested product in the open-target argument. |
| `build-06` | 0 | `All` and `AnalyticPivotChecks` both built in 25 seconds. The build completed with 2583 jobs and zero warnings or errors. |
| `build-07` | 0 | `AnalyticPivotRealChecks` built in 21 seconds. The build completed with 2562 jobs and zero warnings or errors. |

The two complex examples call the producer. The empty pivot gives source and target the whole space, with the image equality still restricted to matrices of rank zero. For the one-by-one matrix with entry `Complex.I`, the global forward map reads the negative of the input entry under ordinary transpose. The real example uses the same chart for every pair of embeddings over ℂ. It derives global real smoothness of the forward map and real smoothness of the inverse on `e.target`, with the two coordinate formulas and all rank-cutoff image equalities from that witness. A local proof on abstract real normed spaces supplies unique differentiability of the open target. The three examples introduce zero public declarations.

The dedicated query prints a readable conclusion with universe parameters and no ellipses. With `pp.explicit` false, Lean leaves inferable arguments implicit and can omit inferable types on existential binders. The published plan specifies the complete 1578-byte public statement, preserved byte for byte in the accepted source. These results come from `successors-lease-02-analytic-query-01`. This 414-byte query exited 0. Its 5166-byte output contains zero printer ellipses and the axiom list `[propext, Classical.choice, Quot.sound]`. Its SHA-256 is `4aa2a72a9e7404838e1cfc3b15969b599e8795b8495619c0daedf7f9e22e7c4c`. The original explicit `#check` in the accepted consumer prints 21 ellipses. Independent comparison of the command receipts found identical start and finish digests for all 23 tracked inputs to the dedicated query and all 24 inputs to each successful consumer build. The build-06 and build-07 raw logs have SHA-256 `0897f0b0433914bd07fdad1b6ac8cd8d596082594c21c9936c45accb5bd78229` and `4212a1bb95a9cde0188ec78f13f3e0d70c60a90799eefcec825182282b41746e` respectively.

| Accepted source | Bytes | Git blob |
| --- | ---: | --- |
| `MovingRegisterAnalyticPivot.lean` | 13923 | `e5341b3587a35ff9ce8c7dd7c6d9fbfce105b193` |
| `AnalyticPivotChecks.lean` | 2874 | `d3def077e48a3610470557676848273d565b89ca` |
| `AnalyticPivotRealChecks.lean` | 2444 | `bb9e5d5740d7b5167502ab3b86da084a03f89321` |
| `All.lean` | 222 | `ad218e0480bf31a4e2e70ded24e1d7fccf4593f5` |

The local `All` entry adds a public import of the analytic pivot producer, which also publicly imports `MovingRegisterKernel`. The dimension theorem remains available through its dedicated legacy import `MovingRegisterKernelDimension`. The lease commands above validate these specific declarations and consumers. The paper’s Theorem 1 remains open.
