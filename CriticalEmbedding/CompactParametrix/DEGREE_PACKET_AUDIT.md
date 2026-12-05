# Independent audit of exterior degrees and compact tensor errors

This packet has three mathematical interfaces and three independent consumer files. The six sources add 16 theorems, three definitions and one abbreviation. All 20 names appear in the three consumer axiom queries, and all 13 anonymous examples use the actual objects in their respective interfaces.

| Interface | Result | Named declarations | Consumer examples |
| --- | --- | ---: | ---: |
| CP14e | The actual degree-$q$ exterior power has Euclidean coordinates on $q$-subsets. Its isometric inclusion in the full Hilbert model commutes with the original algebraic inclusion and different degrees are orthogonal. | 10 | 4 |
| CP16 | A compact endomorphism tensored with a bounded operator from a finite Euclidean space is compact. The theorem allows any right-hand codomain and any dimension of the first space. | 3 | 4 |
| CP17 | The true orthogonal projection onto the degree-$q$ image keeps exactly the coordinates on $q$-subsets. The projections are self-adjoint and idempotent, distinct degrees annihilate each other, and their sum through the ambient dimension is the identity. | 7 | 5 |

The degree consumers use the vacuum at dimension zero, the norm of an actual homogeneous element, orthogonality of elements from distinct original exterior powers, and the vanishing of the homogeneous space above the dimension. The projection consumers obtain a preimage from the actual range theorem. Same-degree vectors are fixed and other-degree vectors are killed. A separate test shows the entire projection is zero above the dimension, and another reconstructs every vector by summing the finite list of projections.

The compact-tensor consumer includes the actual published Hardy commutator $S_j^*S_l-S_lS_j^*$ acting on normalized coefficient space. The producer directly uses B04's published finite compact block-matrix theorem at the diagonal matrix and transfers compactness through the CP15 coordinate equivalence. Detailed cache provenance and the Hardy application appear in `TENSOR_COMPACT_AUDIT.md`.

## Strict verification

Each row below had exit zero with `-DwarningAsError=true` on Lean 4.35.0, using Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The independent audit checked each source against both hashes in the command receipt and rehashed the actual raw log. All 20 printed names matched the corresponding consumer queries. Each printed exactly `propext`, `Classical.choice` and `Quot.sound`.

| Source | Source SHA-256 | Log under `Logs/` | Log SHA-256 |
| --- | --- | --- | --- |
| `ExteriorGrades.lean` | `d6f0c2caeb87cb9c9d7816effd983984b08c50e1b336a55471923f5082c36ccd` | `ExteriorGrades-continuation06.log` | `1d8b264ffbb3b8af0a353491836509faef129e8f4d0ae141b45e8d0a5971b068` |
| `ExteriorGradeChecks.lean` | `d90e8733ac277928dbe3672e106e2ea005814eeb818ba314e91d0ec6d730fa22` | `ExteriorGradeChecks-hilbert_post15.log` | `bbdf62f0328192abf4adabd52f3d8985c9633fe2886cab1424f8a043cf8cd2f1` |
| `TensorCompact.lean` | `5af72a49bcb0471eb09287f4a64342a199c65682f25aa22d1ff163a0d0ab8e70` | `TensorCompact-continuation06.log` | `adcc664f8af51127a0b94677425d99aace19dc361111d19a2b3dd0a6f2b2645e` |
| `TensorCompactChecks.lean` | `613ee30e4adb9f15c055403a6551e24d0bde7591c91edf295c4a7be6f1c04c1d` | `TensorCompactChecks-continuation06.log` | `a659437a01024da2327562fb819c47dae29070bb2b42c7952fce0fa900f0c28e` |
| `ExteriorHilbertProjection.lean` | `bac4d4d9358452e85c2639b3aaecd4fbe4f389a6832594ae5fd6fde2cac89af1` | `ExteriorHilbertProjection-exterior07.log` | `481052d94fc3f1fe267cdffe255dea78738d470183209b8e3040a31f7d3f6d9c` |
| `ExteriorHilbertProjectionChecks.lean` | `dff546507fa6fe598603b33755a03ba0580a12d0fe769b0e871319967ac17a4f` | `ExteriorHilbertProjectionChecks-exterior07.log` | `89202f463ab340d775fbf71ad81802ac95bf86a6fa313aeddf2f4381947b8906` |

## First combined Lake attempt

The first combined run recorded separate builds for all six packet modules and seven published B04 dependency modules. It printed all 20 axiom queries and reached the replay of `CriticalEmbedding.Foundations.Target`. The shared time limit expired after 29.035 seconds. The recorded exit code is 124 and the log ends without the Lake completion line. The 17 recorded source hashes were identical before and after this command. The scheduled parity declarations belonged to later commands in the same batch and were skipped. A completed combined Lake run for these six sources is still pending at this checkpoint.

The raw first-attempt log `Logs/selected-lake-sectors_lake08.log` has SHA-256 `da6f798ab59d3941d8a2bc43fd22b12c188858a184102d7552ae434c3b6f8f9d`, and its paired JSON has SHA-256 `bc6507b1d35be36595462ae1208f3d531845aae202249584949dc90b7bf4f2f9`. The 20 declarations concern the finite exterior grades and compact tensor errors. The completed Hardy/Koszul operator, its harmonic kernel and its equivariant Fredholm index have separate dependencies.

## Completed combined Lake gate

The second invocation of the same three consumer targets and the unchanged project target completed successfully with 2,920 jobs, exit zero, in 2.390 seconds. Its start time was 2026-12-05 at 19:03:30.803643 UTC. This invocation replayed all three consumer modules using the local products built in the preceding attempt. The 20 qualified names printed by Lake exactly matched the 20 distinct source queries. Each output contained precisely `propext`, `Classical.choice` and `Quot.sound`. All 17 tracked project sources matched the receipt before and after execution. The seven module-format warnings came from the unchanged `GlobalEmbedding.Paper.InducedMetric` and `CriticalEmbedding.Foundations.Target` modules.

The successful Lake subcommand is documented in `Logs/selected-lake-sectors_lake09.log` (SHA-256 `9fe079facd05dd30ee754c5f6df34e604055af4777e6dbd877de29e6bf45e08d`) and its paired JSON (SHA-256 `fd4d316fe1dc646eadbea7a286741909dc6f471311aa2f32f3d38756c199ed13`). The outer runner subsequently exited one because two consumer commands for the separate unpublished parity work failed. Those commands concern the later CP18/19 interfaces. The 20 sector declarations have now passed direct strict checks and the combined Lake gate.
