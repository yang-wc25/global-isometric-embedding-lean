# Failed recovery, preserved artifacts and the PI1 proof repair

**Session 21194 failed. No new native theorem acceptance is recorded here. The exact Theorem 1 remains OPEN.** This additive checkpoint preserves the observed terminal result and full journals, the available completed artifacts, and a body-only repair of the already registered PI1 node. It leaves the historical running snapshots, old source variants and all earlier gates unchanged.

## Actual terminal evidence

| Observation | Actual result |
| --- | --- |
| Original shared lease | Device 65040, inode 934756; acquired 2026-12-06T23:31:12.220654Z |
| Canonical target | `CriticalEmbedding.ThirdBatch09.Checks`; started 23:31:12.511929Z, ended 2026-12-07T00:59:42.057167Z |
| Canonical / controller / original executor exits | 137 / 75 / 75 |
| Original remaining six commands | NOT STARTED |
| Worker journal | 91 distinct paired invocations: 89 exits 0, two exits −9 |
| Two interrupted compiler children | `GlobalEmbedding.Offline.MetricLimit` and `CriticalEmbedding.Foundations.Phase1.Interfaces` |
| Configured storage/module guard | Not triggered: 42 new Mathlib objects and 228,786,176 allocated upper bytes |
| Old lost session 89980 | UNKNOWN; original 2,107-byte report unchanged |
| Theorem 1 | OPEN |

The one actual Lake error reports compiler exit 247 for MetricLimit; the wrapper's negative −9 return maps to that byte exit. It is distinct from the canonical command's final 137 and the controller's 75. No source-line elaboration error or attributable signal sender was captured. Parent release was recorded at 00:59:42.064560Z. The terminal tool response and both actual terminal reviews are in `terminal-and-reviews.json`; both journals are retained in full.

The original worker already inserted exactly `-j1`. It used no positive `-M` memory limit. The current source and ELF review explains the cooperative nature of that flag; neither a memory snapshot nor the unbaselined host OOM counter determines why either child was killed. The negative cache search found no loadable artifact group for either module in its stated scope. Its original 68-root count lacks the contemporaneous per-root list, which is explicitly not reconstructed.

## Reusable completed work

All 89 successful workers have their actual adjacent zero exit, canonical Built line, and one complete same-upper trace/output group. Root and independent records retain 443 payload hashes (55,812,378 bytes), 443 corresponding hash sidecars (7,088 bytes), and 89 original traces (412,905 bytes). The 3,740 prior lower trace hashes are unchanged. Of the original 3,870 source modules, 3,829 currently have complete structural groups; 41 remain absent: 25 project, 14 Mathlib and two globalEmbedding modules.

`completed-artifacts.json` gives every identity and the 14 dependency levels of the remaining set. These are reusable inputs, not a new successful Checks build, strict replay or type/axiom gate. A future Lake invocation must decide freshness from the real pinned source and trace context.

## PI1 v2 body-only repair

The pinned `Submodule.mem_dualAnnihilator` has an implicit submodule and one explicit functional argument. At producer line 113 the original call supplied two positional arguments. The proposed repair is:

```lean
(Submodule.mem_dualAnnihilator (W := B.ker) reading).mpr
```

This changes 17 bytes net in the proof body. The 1,496-byte public declaration head, all assumptions and conclusion are unchanged. The original 6,664-byte producer remains intact; the isolated v2 candidate is 6,681 bytes, SHA-256 `c517c59573b1736cc713af6a6b12e3fd9ae658bbb10f598e7fa75e3ac408f289`. Reversing that one replacement recovers every original byte. The same 3,187-byte consumer and its 1,905-byte frozen head remain unchanged. The original public/private probes are reused verbatim; private renaming reverses to the exact consumer, including its 1,073-byte proof.

`pi1-v2-repair.json` retains the exact candidate, diff, identity and query contract, source API review, and independent reviews. It is **STATIC_ONLY_PENDING_NATIVE**. The probes require one public type/axiom pair, then two private-file types and three axiom commands, including the original first public check. Future execution must resolve the real v2 producer, not an older object with the same declaration name.

## Dependency-guided continuation

Two independent actual source traversals agree on all ten candidate closures. PI1 v2 has 3,757 producer and 3,758 consumer non-toolchain source modules. Neither includes any of the 41 unfinished original modules, the V1/V2/Checks chain, SC1 or LG1. Its 110 consumer imports outside the original closure must still be supplied and validated in a separate context.

| Existing target pair | Overlap with original 41 unfinished modules |
| --- | --- |
| SC1 producer / Checks | Four project modules each; neither killed module |
| LG1 producer / Checks | The same four project modules; neither killed module |
| PI1 v2 producer / Checks | Zero / zero |
| PI2 producer / Checks | Zero / zero |
| PI3 producer / Checks | Zero / one; Checks directly imports the killed Interfaces |

The next selected work is a separately scoped PI1 v2 validation. It must pay its own canonical target, fresh strict producer and consumer, full public/private type and standard-axiom checks, actual default-build receipt, terminal and independent reviews. The default root imports a target definition; its compilation is not Theorem 1. No new PI1 runtime was executed for this checkpoint. The original SC1 and LG1 prepared first-success gates remain unsatisfied and unchanged.

The existing SF1/C2 source-delta preparation is also preserved. It adds 43 source names beyond the first/SC1/LG1 union, with no new Mathlib names, and records the exact ordered owned-producer reuse required by each distinct consumer. It is source preparation only.

## Scope and provenance

All changes stay under `CriticalEmbedding/ThirdBatch09/`: this new archive and append-only audit/reuse notes. There are 0 canonical Lean changes, 0 new mathematical claims and 0 new native acceptances. Existing claims, phase-one signatures, 83/94/132 fixed-input groups and other owners' trees remain unchanged. The preceding publication's completed root and independent immutable readbacks are in `previous-main-readbacks.json`; they do not pretend to be readbacks of this new candidate.

The original three direct agents continue their assigned work. No branch, force push, new team, descendant or scheduled wake is introduced. The full exact theorem and its common actual geometric construction remain open.
