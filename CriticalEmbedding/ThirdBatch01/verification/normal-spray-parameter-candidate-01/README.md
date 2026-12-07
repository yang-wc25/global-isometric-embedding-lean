# SR1 candidate: implemented, uncompiled

The anonymous consumer in [Consumer.lean.txt](Consumer.lean.txt) is a proof
candidate under the exact registered header. It is **UNCOMPILED**.
No SR1 Lean, Lake, type-printing or axiom-query command has been run.
There is no canonical `NormalSprayParameterChecks.lean` file in this packet,
no new public name and no aggregate import change.

## Phase-one gate actually completed first

The scope was registered in Issue #1 comment
[7469751935](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7469751935).
The complete phase-one plan was actually published at
`c8d493113dfdf21b87d75e2fd12d3a152070561d` after root and independent
candidate review. Root then freshly read back all ten published files at
`2026-12-07 02:36:15 UTC`; the original independent auditor separately did
the same at `2026-12-07 02:36:54 UTC`. Both full readbacks totalled 77,958
bytes. Only after both checks did the root authorize this proof body.

The original full candidate PRE, parent-only PRE, actual root POST and
actual independent POST are preserved unchanged in the four adjacent
`normal-spray-parameter-phase1-*.json` records in the parent verification
directory. Their older pending-state fields retain their historical meaning.
The publication and phase-two authorization are recorded in
[Issue #1 comment 7470045651](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7470045651).

## Candidate and exact proof boundary

| Text | UTF-8 bytes | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| Complete candidate | 2626 | `736d11e0abafbf823b0d14f4097a6ab9d4c2366c` | `84c7e514a846f45333e99ecf9109e9381a20cbfbee81167704a10ee20309e356` |
| Frozen original header, with LF | 1023 | `bed6b6f531e5a6d1735c1fb5507a22c05c7697d6` | `e3afc939d26163073e0903c51e929de2bcff54bb008e5d90db6a35ef1ea1080c` |
| Appended proof body, with final LF | 1603 | `1ffb695656e771d9e26c11bfc6c4ecef514d9e44` | `851ae45cfc50acb37a11efabeb43fd5fbab83fcec75c22e5ab0fab626c1dd6a3` |

The body calls `referenceNormalSphereSpray_realizes` once and retains the
same a before all inputs u. At the specified y, its local fact `ht` uses the
linearity of `referenceNormalFourColumns` and the radial functional; the
given plateau condition χ(y) = 1 removes the identical cutoff. The local
fact `hline` then applies `columnEnergy_smul` to the exact radius
normalization, identifying `spray (s • a) 1 y` with `spray a s y`.
Equality of the two evaluated curves transports the original `ha u`.

No Y topology, compactness or smoothness, immersion of f, energy equation,
rank condition, positive target dimension, or global normal frame is added.
The result is pointwise at the supplied y and K. It does not choose
independent velocities at different marks, assemble labels, identify the
actual compression or Grassmann derivatives, or complete the election.

Root, original proof, original reuse and original independent audit retained
the same source and boundaries. No `sorry`, `admit`, custom axiom or
unsafe declaration occurs in this candidate. This source inspection does
not establish that Lean elaboration or simplification succeeds.
The original independent
[static source/query review](independent-static-review.json) states that limit.

## Same-body query and printing revision

[SignatureQuery.lean.txt](SignatureQuery.lean.txt) is the selected 2,979-byte
unrun v2 query. Its first line imports the actual planned canonical consumer.
It then preserves the original upstream import, opens, universes and entire
source, replacing the unique anonymous declaration token by
`private theorem normalSprayParameterAudit`. The 65-byte importing prefix
and 254-byte printer suffix are recorded in
[query-identity.json](query-identity.json).
Removing those exact strings and reversing the unique rename restores all
2,626 source bytes, including the original header and identical proof body.

[SignatureQuery-v1.lean.txt](SignatureQuery-v1.lean.txt) preserves the original
2,980-byte unrun query. V2 changes only `pp.explicit false` to
`pp.explicit true`; this is a printer-design revision, not a response to
any observed compiler error. Both versions preserve `pp.universes true`,
`pp.proofs true`, `pp.deepTerms true` and finite
`pp.maxSteps 1000000` for the type check. The axiom command locally
disables universe printing and queries the exact private clone.

The resulting future `#print axioms` output belongs to that private
same-body theorem. The anonymous producer itself must separately pass
the actual explicit build and be loaded by the query's first import.
Pinned Lean handles `example` inside `withoutModifyingEnv`, so this
anonymous check is not a new public theorem available for later name-based
axiom printing. [Lean source](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Elab/MutualDef.lean#L1195-L1205)

## Native work still required

The full [phase-one plan](../../NormalSprayParameterCheckPlan.md) specifies
the two future native gates. Its project source graph contains 18 existing
modules and 20 project-to-project edges; it does not include a complete
recursive Mathlib inventory or observed local build artifacts.
The five Stress modules' existing successful strict logs are upstream
history, not SR1 acceptance.

The execution environment remains offline at candidate preparation.
All new strings and identity records were prepared through the surviving
remote tools and session memory. They were not represented as files
materialized on the offline host. No new runtime, controller, lock
attempt, queue or automated wake-up was created.

The original A1 lease `affine-projection-lease-04`, session `90272`,
still has unknown command and controller exits after transport loss.
Lock release remains unobserved. On restoration, recover that original
evidence and verify actual current inputs before a later expressly
recorded serialized validation opportunity. Do not infer termination
from missing session metadata, or reuse A1's different frozen cache
inventory as SR1's preflight.

Actual producer/query exit codes, complete type output, observed standard
axioms, loaded artifact provenance and independent native review are all
pending. Previously accepted component proofs stay accepted, A1 remains
open, and the exact global Theorem 1 remains OPEN.
