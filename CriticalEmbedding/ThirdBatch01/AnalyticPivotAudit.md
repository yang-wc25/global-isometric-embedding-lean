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
