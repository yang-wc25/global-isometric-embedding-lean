# Independent native audit of the symmetric register kernel

Lean accepted both kernel theorems and both anonymous consumers. The joint Lake command `successors-build-01` built `MovingRegisterKernelDimension` in 142 seconds and `KernelChecks` in 162 seconds. It exited 1 because the separate `MovingRegisterAnalyticPivot` target failed. Its dependent `AnalyticPivotChecks` did not run. The earlier `kernel-build-01` log records a successful 7.5-second build of `MovingRegisterKernel`.

## Checked sources

| File | Bytes | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| MovingRegisterKernel.lean | 5851 | `b0d3288332d4f84b3c02ad6ede43e78739fa3af6` | `8ad10d743e4a9d4679548f782c0a0e100379c0346515d0cb38afa93e5c7d64cb` |
| MovingRegisterKernelDimension.lean | 3062 | `2f70e19fe2416db558da90722bd6b97eb82047ba` | `08c85d4e538dc8630c53a60dd458690aa5bb3b2215240d59d5e7191ca9b9495d` |
| KernelChecks.lean | 2107 | `6c7d0464ecd7da860531a03d9901653f7e012b77` | `7cc8181122f61a32e1b251ca358a26e59c38a26c2b95d56a669899d336fb6ecb` |

The 21 source SHA-256 values in the joint receipt agree at submission, start and finish. Native execution held lock inode 934756 from 18:24:23 to 18:29:31 UTC on 2026-12-06. The independent reviewer recomputed the SHA-256 of the complete raw log as `3b9f81bba84d0ced35f40356c067ddf00e7b6a4daf761adfd85e3bff04657406`.

## Public types and uses

`KernelChecks` ran explicit-argument and universe-enabled type queries for `CriticalEmbedding.ThirdBatch01.registerSymmetricKernelCoordinates` and `CriticalEmbedding.ThirdBatch01.registerSymmetricKernelFinrank`. Lean’s printer emits 38 `⋯` markers in the coordinate theorem’s type. The dimension theorem’s printed type contains none. The two producer sources contain the full accepted statements. An additional query with printer settings that retain these subterms is pending. For each declaration the axiom query printed exactly `[propext, Classical.choice, Quot.sound]`. The coordinate theorem uses the kernel of the original pullback on symmetric forms and transports every rank threshold. The dimension theorem counts this kernel for every finite rectangular matrix over a field, using its actual rank.

The first consumer uses the empty pivot for the zero two-by-three matrix over `ZMod 2` and transports the rank-zero test through the returned equivalence. The second applies the dimension theorem to an arbitrary invertible square matrix and proves that the original symmetric pullback has zero kernel.

## Warnings and release state

The dimension theorem file emitted one module-system warning for `Mathlib.LinearAlgebra.FiniteDimensional.Defs` and five style warnings on its local `letI` instances at lines 46–50. The check file emitted two module-system warnings for `Mathlib.Algebra.Field.ZMod` and `Mathlib.LinearAlgebra.Dimension.Finite`. The imported window 04 dimension module emitted three module-system warnings for its matrix sesquilinear-form, dimension-constructions and symmetric-cardinality imports. The two producers and their check file contain no proof placeholders or custom axiom declarations.

At this audit, the dedicated top-level Lake release command for the two kernel theorems was pending. The accepted kernel proofs concern a finite-dimensional matrix restriction. Theorem 1 remains open.
