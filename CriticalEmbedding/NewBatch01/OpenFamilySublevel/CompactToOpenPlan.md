# AH41.CO: reuse one compact-to-open proof on the same native family

Registered in [Issue 1 / 7464278347](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464278347). This is a phase-one addition to the existing AH41 scope. Both new declarations are body-free at this checkpoint.

| Planned change | Exact statement and role |
|---|---|
| One public `CompactToOpen.lean` | [Complete 1015-byte header](Logs/ah41-compact-open-phase1-01/CompactToOpen.lean.header.txt). An arbitrary indexed ENNReal evaluator on a pseudometric material space; estimates on every compact subset of an open guard imply one power bound on a smaller open neighborhood. |
| One anonymous `NativeReferenceConsumer.lean` | [Complete 5926-byte header](Logs/ah41-compact-open-phase1-01/NativeReferenceConsumer.lean.header.txt). One AH38 call, all original witnesses and compact conclusions retained, then the same selected family's open estimate after fixing μ and its AH40 directional consequence. |
| Versioned successor `Gram.lean` | Original public statement unchanged. Move its existing numerical compact-sequence argument into the shared theorem and invoke it with the original unit-quadratic subtype. Current Gram v1 and all eight original sources remain frozen. |

The [nine mathematical nodes](Logs/ah41-compact-open-phase1-01/DAG.md) precede implementation; the machine-readable DAG appends those nodes and verification node AH41.CO.V while preserving the prior sixteen nodes. [V1–V5](Logs/ah41-compact-open-phase1-01/VerificationPlan.md) specify actual source, public type/axiom, anonymous same-body, affected dependency and package gates. Default Lake is required separately under this repository's existing release protocol, as are explicit new module targets. The unchanged current aggregator imports cannot establish the new consumer's acceptance.

[Reuse review](CompactToOpenReuse.md) and [independent phase-one review](Logs/ah41-compact-open-phase1-01/independent-phase1-review.md) were fully read before registration. Their proposal/no-registration wording records their earlier provenance; the actual later claim and full readback are in this packet. The generic implication adds no f-continuity, local compactness, completeness or inhabitedness premise. The native caller retains all original AH38 assumptions and does not infer unexported forward analytic germs.

Implementation starts only after this phase-one packet has been published and independently read in full. A new Gram body and changed dependency closure require fresh verification even with unchanged types. The existing AH41.RC, original eight-source queue and all historical gates retain separate status. No proof body, canonical Lean source or completed new Lean/Lake command is included here. Theorem 1 remains OPEN.
