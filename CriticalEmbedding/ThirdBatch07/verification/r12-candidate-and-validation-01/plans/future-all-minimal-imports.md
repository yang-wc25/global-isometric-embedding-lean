# Future public entry point after the nine pending theorems pass

The existing All.lean has three direct imports: PhysicalMixedGram, TransportedResidualGram and FourModeResidualJets. Preserve all three. The only two additional production imports needed are

    import CriticalEmbedding.ThirdBatch07.TerminalQuadraticGram
    import CriticalEmbedding.ThirdBatch07.MaskedTerminalQuadratic

Every module and declaration in the table below is qualified by CriticalEmbedding.ThirdBatch07. The paths are taken from the actual canonical candidate sources. Repeated dependency routes through R7 and R8 are represented once per declaration by a shortest path. The All → prefix means the proposed future top-level import, not the current accepted entry point.

| Label | Public declaration (append to the namespace prefix) | Path from future All | Producer blob |
| --- | --- | --- | --- |
| Q1 | `TerminalQuadraticGram.terminal_quadratic_remainder_jets` | All → TerminalQuadraticGram | `2327eae364c11842a840e2b8f9671545a998c971` |
| Q2 | `StrongDonorGram.strong_gramOperator_divided_slow_column_jets` | All → MaskedTerminalQuadratic → TerminalQuadraticTensor → StrongDonorGram | `284c2afdef30604e1b60a8dde0d9fda19c5e5bd5` |
| Q3 | `TerminalQuadraticTensor.terminal_quadratic_divided_tensor_jets` | All → MaskedTerminalQuadratic → TerminalQuadraticTensor | `421f64ca1cb5030ae6908a6c0c7d0aa8e0b8da6f` |
| R4 | `FourModeSlowVelocity.exists_fourModePrimitive_slow_velocity_budget` | All → MaskedTerminalQuadratic → FourModeResidualPacketGram → MaskedFourModeSlowVelocity → FourModeSlowVelocity | `70245e10e29deeaf70015074646790ab7c0f971e` |
| R5 | `MaskedFourModeSlowVelocity.exists_masked_fourModePrimitive_slow_velocity_budget` | All → MaskedTerminalQuadratic → FourModeResidualPacketGram → MaskedFourModeSlowVelocity | `290ed4a61ae08468727ae8c1a85a2ee583e0019c` |
| R6 | `MaskedFourModeFastVelocity.exists_masked_fourModePrimitive_fast_velocity_budget` | All → MaskedTerminalQuadratic → FourModeResidualPacketGram → MaskedFourModeFastVelocity | `0ad4f75df8818508de4a7963def5953c8fef69fd` |
| R7 | `FourModeResidualPacketGram.exists_residual_packet_fast_gram_comparison` | All → MaskedTerminalQuadratic → FourModeResidualPacketGram | `dc33b71602d9c417890ec9822aad28268f46eb8d` |
| R8 | `MaskedFourModeFinitePosition.exists_masked_fourModePrimitive_finite_position_budget` | All → MaskedTerminalQuadratic → MaskedFourModeFinitePosition | `56b25307ca19ce868640ee24cfccedccfed64c07` |
| R9 | `MaskedTerminalQuadratic.exists_masked_terminal_quadratic_fast_gram_budget` | All → MaskedTerminalQuadratic | `78386809a31278f665aac905b1afe6a4238cd77f` |

An exhaustive set-cover check across all nine public producer candidates found exactly this two-module minimum. The current All reaches none of the nine. Q1 and R9 each have no incoming edge from any other candidate producer; the two independent test modules that import Q1 or R9 are outside the public production entry point. Q3 does not import Q1: it proves the full tensor statement by its own Q2 route. Explicitly adding the other seven producers to All would be redundant.

**New project modules in the complete transitive closure, relative to the current All:** `Installation.TangentGramJets`, `ThirdBatch07.FourModeResidualPacketGram`, `ThirdBatch07.FourModeSlowVelocity`, `ThirdBatch07.MaskedFourModeFastVelocity`, `ThirdBatch07.MaskedFourModeFinitePosition`, `ThirdBatch07.MaskedFourModeSlowVelocity`, `ThirdBatch07.MaskedTerminalQuadratic`, `ThirdBatch07.StrongDonorGram`, `ThirdBatch07.TerminalQuadraticGram`, `ThirdBatch07.TerminalQuadraticTensor`. New external-source imports in the recorded traversal: 0.

The prospective closure has no R10, R11 or R12 module and no independent-checks module in ThirdBatch07. Those three private consumers retain their own verification paths. No private-name or axioms access is required by the proposed All imports. After the real producer and independent native gates succeed, Checks can continue importing All alone and exercise the nine public names shown above. Acceptance still requires compiling that final All/Checks combination and recording its actual axioms and strict-command receipts.

Snapshot of current entry files: All.lean 5c4c5df1650ea53c7f1657f9ac80ba6631cf605d; Checks.lean c063866d87e0a2900923dcff9f65479f54bd5ff7. These entry files were only read. The original package pins and source import graph are unchanged.
