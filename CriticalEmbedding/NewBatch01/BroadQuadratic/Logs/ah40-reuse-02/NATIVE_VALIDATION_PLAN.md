# AH40 native validation plan — not executed

This is a preparation record, not a command log. AH40 has zero native Lean/Lake runs and zero type or axiom query outputs. The original executor's latest lightweight check at 15:02:52 UTC failed before process creation with HTTP 502. No alternate executor, environment, CI job or additional team is authorized by this plan.

## Inputs and original entry

Use the original workspace `/workspace/scratch/bba1b095a077/repo` and the existing `/workspace/shared/critical-lean-build.lock`. Root remains the only native runner. Inspect the actual workspace, current HEAD/index and any real surviving logs after the original connection returns. Do not infer present filesystem contents or a process exit from an old session identifier. Never replace the lock, force a branch, reset foreign work or kill another worker.

Re-read current main, the complete claim ledger and applicable instructions before mutations. Reconcile the existing checkout under the shared lock using its existing main and actual state; preserve every foreign entry. Verify the pinned Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, Lake configuration and all existing manifest pins. This archive changes none of them.

`native-inputs.json` identifies all four intended canonical inputs. The two proof texts are the immutable draft-01 bodies. Only their exact leading UNCOMPILED comment lines are to be removed before the first native run; the remaining bytes, including the frozen 1259-byte public and 4724-byte anonymous headers, stay identical. This preparation only calculates those resulting hashes in memory. `All.lean.txt` and `Checks.lean.txt` are complete uncompiled entry-point proposals. Canonical files are still absent at the source snapshot.

Before executing, save the actual frozen source bodies, their identities, actual toolchain/pins, full command argument arrays, working directories and import search order. Reuse the earlier runner infrastructure only after inspecting its actual recovered body and adapting its module list; this plan does not assert that an old runner is currently present or has been executed.

## Required gates

| Gate group | Intended checks | Status |
|---|---|---|
| Author proof prefix | Strict compile of `SecondHost`, then `NativeConsumer`, using that prefix's new producer artifact. | NOT RUN |
| Independent proof prefix | Fresh, separate strict compile of the same two frozen sources, with its own producer first in the actual import path. | NOT RUN |
| Both entry-point prefixes | Compile `All` and `Checks` in each of the two prefixes. `All` imports only the producer; `Checks` imports both `All` and the anonymous consumer. | NOT RUN |
| Fresh public import query | In a new process, import only `BroadQuadratic.All` and print the public signature and its transitive axioms. | NOT RUN |
| Explicit Lake build | Build `CriticalEmbedding.NewBatch01.BroadQuadratic.All` and `CriticalEmbedding.NewBatch01.BroadQuadratic.Checks` jointly in the actual repository. | NOT RUN |
| Default Lake build | Run the repository's default `lake build` and preserve its actual exit status and output, including pre-existing warnings. | NOT RUN |
| Lake-environment public query | Run the same public import/type/axiom query against the actual Lake artifacts. | NOT RUN |

The groups contain twelve planned process gates if each listed module is compiled separately. This is not an executed count or a guarantee that no diagnostic repair will be needed. Additional tests should resolve a concrete failure or satisfy a required release check. Earlier AH39 success cannot stand in for these AH40 gates.

## Signature and axioms

The proposed queries use `pp.deepTerms true`, `pp.universes true` and `pp.maxSteps 100000`, followed by `#print sig` and `#print axioms` for `CriticalEmbedding.NewBatch01.second_host_sublevel_of_bounded_directional_witness`. The pinned Lean parser and elaborator were read to verify these are real commands; the pinned delaborator source confirms that depth and step limits are separate sources of omitted output. These display options do not change a proof or its premises.

Check the actual output for all quantifiers and typeclasses, the fixed `e` and same `ν, μ, T, K`, the original unit-coefficient hypothesis, the pointwise physical witness, `L/m/s`, the strict cutoff and the final ENNReal bound. Reject omitted `⋯` in the public type output and adjust only display limits if required. Retain the anonymous consumer's exact original geometry and its same existential witnesses. No wrapper theorem, extra geometric assumption or new public name is part of this work.

Record the axiom list actually reported; accept only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no unchecked gap axiom. Never fill in the expected list before a successful query. A textual absence of placeholders is not kernel verification. Inspect actual strict-compiler and build diagnostics and compare produced artifact identities without inventing equality between outputs made with different compilation metadata.

If a candidate fails, preserve the real diagnostic and its input hash, then repair the claimed source and run the affected required gates on the new frozen input. Do not label speculative elaboration concerns as observed errors. The definition equality, norm instances, quadratic scaling and dependent consumer destructuring remain untested.

## Publication and scope

Only after successful actual gates may the canonical AH40 sources be proposed as checked. Prepare the concrete release from freshest main, preserve the complete parent tree, use `expected_sha` and `force=false`, and perform both root and independent full post-publication body reads. If a mutation response is lost, inspect actual remote state before any retry; retain missing acknowledgements as UNKNOWN.

The prior draft commit `4b43bf5e17bad031dba8bbac4737139e5252b038` was confirmed by actual full post reads. Its original CAS acknowledgement and exact update times remain lost; the carried receipts do not recover them. This preparation leaves the exact paper Theorem 1 OPEN and does not discharge the actual geometric and sampling obligations listed in `ACTUAL_HOST_REUSE.md`.
