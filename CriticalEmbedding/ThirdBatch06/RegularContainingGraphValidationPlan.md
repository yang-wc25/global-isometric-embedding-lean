# Native validation for the first-equation containing graph

This is the phase-one plan for Issue #1 claim 7465663199. It authorizes no proof body before the coordinator and the original independent reviewer complete the immutable-commit readback of the full producer, both consumer heads and the appended micro-DAG. No R1 command has run. The current sole native request remains session 74499, whose ten-source set and original driver are frozen.

## Exact input boundary

The producer is `CriticalEmbedding/ThirdBatch06/RegularContainingGraph.lean`. Its first 1,193 UTF-8 bytes must equal the sole Lean fence in `RegularContainingGraphBlueprint.md`, SHA-256 `f34cbee64ae9475d8206149c1a63d33a4d79aa4d8325090f106a7a6df7cb3314`. It adds only `CriticalEmbedding.ThirdBatch06.exists_regular_containing_graph_preserving_first_zero`; every intermediate proof obligation stays local to this theorem.

The sole-import reader is `CriticalEmbedding/ThirdBatch06/RegularContainingGraphChecks.lean`. Its first 1,297 bytes equal the first fence in `RegularContainingGraphConsumerPlan.md`, SHA-256 `f4889a626be28bcb2749ca5b8f2537a57db8d36045ad9e887b5872534acc08cb`. The second complete anonymous declaration is the plan's 423-byte second fence, SHA-256 `6e220c827f935394cb77aa81d19924bf712040bac0b2647e707e03612bf1fc46`. Both declarations retain independent universes and all original local hypotheses. Neither example can be counted from a producer-only build.

After the reader's two bodies are available, one isolated private replay replaces only the two anonymous declaration keywords with `private theorem regularContainingGraphProjectionAudit` and `private theorem regularContainingGraphUnrestrictedTargetAudit`. All hypotheses, conclusions and proof bodies remain byte-identical. The private file keeps the same single producer import, opens and universes. It queries the complete types and axioms of both private declarations. Its immutable directory will be `R1AuditReplay/Source_<reader-sha256-prefix>/`, chosen only after the exact reader bytes exist. It exports zero public names and is not a replacement for the canonical reader.

The canonical reader also queries the complete public theorem type and `#print axioms`. Every public or private `#print axioms` query is locally wrapped by `set_option pp.all false in` and `set_option pp.universes false in`, while the corresponding `#check @...` keeps the command-line universe printing and high pretty-printer step limit. This preserves the existing literal axiom-name checks without hiding universe parameters in the theorem types. The printed report must show only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound` as needed. An omitted type, ellipsis, unexpected hypothesis, custom axiom or error-recovery placeholder is not an acceptance.

## Reuse without modifying another owner's source

Before this eventual native slot, restore only the unchanged project dependencies into the sparse local checkout, with fixed-commit content, UTF-8 length, Git blob and SHA-256 receipts:

| Existing project source | Verified Git blob |
| --- | --- |
| `CriticalEmbedding/Stress/KernelSurjectivity.lean` | `c3722abbfa214e303b9342bad9dbd2b2f817078b` |
| `CriticalEmbedding/Stress/Phase1/FiberInterface.lean` | `3d5f18f043b17903762e10abdd2882c350bb062c` |

The reviewed source commit is `ad925355140465b3f258efca84231fbf17e86b27`. Check fresh main again before reuse. If an upstream source changed, retain the old evidence and review the real change before choosing the actual input. Neither file is an owned edit or a new remote publication. Reuse Yang's original `GlobalEmbedding.Paper.RegularLevelLocalGraph` at the existing globalEmbedding pin `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Existing local object presence by itself establishes no successful elaboration.

## Five serial native gates

The future adapter retains the existing shared-lock runner, SHA-256 `e5d96f3f9e83e5a63d68ff98cbaf5f2486718d4b8d04782498b7440c94b481f5`. It uses the preexisting `/workspace/shared/critical-lean-build.lock` without creating, deleting, replacing or bypassing it. The coordinator is the only native runner. It freezes the actual twenty owned canonical source files then present, the two unchanged original Stress dependencies and the single exact private replay before queueing, after acquiring the lock and around each command.

| Stage | Exact command shape and purpose |
| --- | --- |
| Explicit dependencies and reader | `lake build CriticalEmbedding.ThirdBatch06.RegularContainingGraphChecks CriticalEmbedding`; must build the actual new producer and both consumer bodies. |
| Public producer | `lake env lean -j1 -DwarningAsError=true CriticalEmbedding/ThirdBatch06/RegularContainingGraph.lean` |
| Canonical consumers and public queries | `lake env lean -j1 -DwarningAsError=true -Dpp.maxSteps=1000000 -Dpp.universes=true CriticalEmbedding/ThirdBatch06/RegularContainingGraphChecks.lean` |
| Identical private consumer audit | `lake env lean -j1 -DwarningAsError=true -Dpp.maxSteps=1000000 -Dpp.universes=true R1AuditReplay/Source_<reader-sha256-prefix>/RegularContainingGraphAudit.lean` |
| Default project | `lake build`, with the original target and configuration unchanged. |

All five must actually return zero, retain complete raw logs and before/after input hashes, and pass an independent review of full public and private types and axioms. A first failing command stops this package and releases the original lock. Retain every failure and its actual diagnostic before making a minimal repair with the frozen statement heads unchanged. No Lean warning suppression or imported-axiom assumption is permitted.

The ordinary Lake stages preserve Lake's legacy-module graph warnings in the actual log. These graph-traversal warnings are distinct from direct Lean diagnostics; the three direct Lean stages continue to use `-DwarningAsError=true`. This is the already used ThirdBatch06 gate, not a modification of ThirdBatch05's modern `--wfail` contract. A default build checks its actual default entry; it does not by itself prove the global embedding theorem.

## Ordering and acceptance

Keep the existing sequence: current cubic joint package, the PJ/WP/SQ readers, SM1, NI1, UP1, then R1. Do not install R1 sources, restore its dependencies or start another native request while the current sole request is pending. A candidate saved in intake is not a source accepted into the canonical twenty-file set.

Successful completion of this plan would add one public theorem and two anonymous consumers to the genuinely accepted earlier results. It does not accept the actual Stress marked geometry, any countable or global coverage, a manifold structure on the joint zero set, or the paper's Theorem 1. The exact global theorem remains open until the repository's complete end-to-end release gate has actually passed.

