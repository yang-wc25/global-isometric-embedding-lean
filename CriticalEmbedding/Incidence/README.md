# Incidence: first-stage interface and dependency review

**Continuation (2026-12-04):** actual standalone construction proofs now accompany
this original review. See [Continuation.md](Continuation.md) for the common
incidence buffers, smooth sites, copy partitions, boundary first jets and
short-null reductions, their exact remaining inputs, and reproducible checks.
The original review below is retained as historical phase-one evidence.
The next actual proof checkpoint is recorded in
[SecondContinuation.md](SecondContinuation.md), including joint jets, nested
selectors, the same measuring inverse and the exact old-row synthesis.

Window **3/10** owns only `CriticalEmbedding/Incidence/`. This packet concerns
G01–G05, with the complete prescribed-metric theorem left unchanged. It does not
prove G04, construct the final embedding, or discharge the project release gate.
The common interfaces and the root dependency graph remain subject to the
coordinator's freeze.

## Source and scope

- Initial target main: `349ac48fa159f454cdab696d10c332cbfcc2e09e`.
- First resynchronized baseline: `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed`.
- Foundations synchronization: `88a480c880f0e77c33557b1231b2a0d4f98f9d0a`.
- Reviewed baseline after synchronizing Convergence, Correction and Stress: `03a4ae9d9160d9e47416e9fc4813452f474171df`.
- Fixed paper: [`60a95780c6dbbfca98a43b67b6837965cf17ff1d`](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex),
  TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, primary lines 347–841.
- Read the root coordination, dependency, reuse and dispatch documents and
  Issue #1 before this work. The initial complete tree contains no root
  `AGENTS.md`. The root manifest added at the newer baseline is retained exactly;
  its blob is `a6c3c72629c4c9cf5736e04bae9707f7ec47f9b0`.

The source was obtained from the actual remote main by commit, and the fetched
files were checked by their Git blob hashes. A private native Git clone was not
available in this runtime. Exactly three direct `gpt-6.2-astra / ultra` agents
worked on definitions/reuse, proofs, and independent review. They started no
descendants and no schedules.

## Reviewable contents

| File | What it establishes or specifies |
|---|---|
| [proof-blueprint.md](proof-blueprint.md) | Eighteen intermediate obligations, precise source ranges, explicit hypotheses, the order of choices, full algebra proof inputs, and a sufficient integer inventory bound. |
| [dependencies.json](dependencies.json) | Fifty-one smaller nodes, ten proposed external input interfaces, internal dependency edges and fanout, and cross-owner ordering constraints. The internal graph is acyclic; the common graph still needs coordinator review. |
| [definitions-reuse.md](definitions-reuse.md) | Fixed revisions, actual upstream declaration names, licenses found or not found, interface differences, and actual declaration-probe receipts. |
| [coordinator-handoff.md](coordinator-handoff.md) | Exact early/late slot split, actual tensor/kernel adapter, the zero-coupling Stress input correction, one final section and late parameter order. |
| [independent-audit.md](independent-audit.md) | The first unclosed input, flag and erasure hypotheses, the empty-family correction, the public/private rank argument, and the limits of each checked result. |
| [Interfaces.lean](Interfaces.lean) | Candidate coordinate predicates and constructors for formal support, evaluated rows, short nulls, baseline relations, codes, protected copies and the actual row table. |
| [AlgebraTargets.lean](AlgebraTargets.lean) | Candidate proposition signatures for the five private moments and the two payment identities. |
| [PlaneOrderTarget.lean](PlaneOrderTarget.lean) | Candidate signatures comparing the Mathlib projective-plane order with the cardinality of the finite field. |

The three interface modules contain definitions and proposition targets. They
are not added to the root entry-point imports. Successful elaboration of a
proposition definition is recorded only as an interface check. The isolated
proved algebra statements and their literal input are preserved under `logs/`;
they are not substituted for geometric construction theorems.

## Required dependency correction

The root draft places all of G04/G05 before C01/C02. The source already uses
the fixed-plane sparse exclusions at line 361. Those exclusions are established
in the later numerical and jet paragraphs, and must be split off from the
statements about the attained bundle W. The proposed order is:

1. Finite formal incidence and template inventory, coefficient injectivity,
   and explicit degree bounds.
2. The raw matrix, numerical-specialization and genuine-jet tests from #4,
   including all permitted layouts. They do not assume the final support cover,
   final code or a full-rank W.
3. The actual old-star rewrites, complementary fallbacks, baseline null line,
   colored supported sites, one code election and the full row-rank proof.
4. The downstream #4 statements on that same W, followed by the actual #5/#6
   section and signed-window choices.
5. A final positive measuring coupling, selected after the entire finite list
   of strict tests and derivative grades is known.

The inverse family `(Id - epsilon * L)^(-1)` can be constructed before the
last choices. Its persistence theorem quantifies over a **given finite** list
of open conditions. This separates the inverse-family lemma from the later
application and avoids feeding the actual Installation choice back into G05.
The JSON's external labels are interface proposals, not assertions that those
Lean declarations exist or that another window has been reassigned.

## Concrete mathematical results and corrections

The finite field and projective plane can use the pinned Mathlib directly.
`Configuration.ofField` provides the plane, while the configuration and
projectivization counting theorems supply the needed order comparison. No
separate construction of a splitting field is necessary in this module.

For the **inventory alone**, the blueprint proves the following sufficient
bound. If `n >= 2^20`, and B is the number of old-point, old-edge and new funding
slots, then `16 * B <= n^2` and `16 * (q - B) >= 3 * n^2`. Natural subtraction
and the division in q are justified on that tail. This number is not the
dimension threshold of Theorem 1: the jet, topology and analytic inequalities
require their own estimates.

The independent review found a literal empty-set exception in lines 688–692.
For a forbidden family consisting of a nonempty K and the empty set, taking the
maximum of distances to its nonempty members has minimum zero. Set the
thickening of the empty set to the empty set and first remove every forbidden
family containing an empty member. For the remaining finite families the
positive-distance argument works. If the baseline loss set Z is empty, choose
zero sites. This correction imposes no nonemptiness condition on M or the donors.

Several hypotheses are explicit in this packet:

- The row-synthesis image consists of **symmetric** sparse matrices satisfying
  the line readings.
- Each fixed flag has a surjective two-jet variation separately. The flags
  share scalar functions, so independent joint jets of all flags are not assumed.
- The rank-two and seven-block arguments concern one formal matrix before its
  material substitution. `coordinateMasterRows` uses the same P for every block.
- The baseline relation space and the contravariant held kernel W are different
  spaces. The latter has rank `N-q=2*n-1` only after the actual row map is proved
  surjective and the symmetric-tensor adapter is available.
- Whole funding templates cannot be discarded in the later complex erasure
  count. Positive coupling is passed through the compact strict rank windows.
- A primary list includes `u`, `v`, and `u+v`. Fourier averaging uses the
  nonzero frequencies on one axis being distinct up to sign after equal
  frequencies have been combined; it does not assume independence of that list.

## Validation and its limits

Use Lean 4.35.0, release commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The root Lake pins are unchanged.

The verified five-moment, five-slot matrix and three-slot matrix identities are
in [logs/algebra-stdin.lean.txt](logs/algebra-stdin.lean.txt), with the exact
commands, hashes, output and exit values in
[logs/algebra-check.log](logs/algebra-check.log). The current compiled `AlgebraTargets` is independently replayed in
[logs/algebra-current.log](logs/algebra-current.log), using the saved input
[logs/algebra-current.lean.txt](logs/algebra-current.lean.txt). All three print exactly
`[propext, Classical.choice, Quot.sound]`. The independent seven-moment numerator
check in [logs/audit-moment.lean.txt](logs/audit-moment.lean.txt) exits zero and
prints no axioms; see [logs/audit-moment.log](logs/audit-moment.log).

[logs/reuse-mathlib-source.log](logs/reuse-mathlib-source.log) checks twenty
declarations from seven Mathlib modules. Thirteen missing dependency objects
were compiled serially from source with hashes matching the pinned commit,
into this window's temporary object directory. All thirteen builds and the
combined probe exit zero. The earlier missing-object failures and the separate
plane-order signature check remain in [logs/reuse-mathlib.log](logs/reuse-mathlib.log).

The four selected export providers also passed a combined eight-declaration
probe. Fifteen missing export objects and two missing Mathlib objects were
built from their exact fixed-source blobs into this window's overlay; every
build and the probe exited zero. The actual prints for
`finite_parameter_avoidance`, `finite_parameter_avoidance_submanifold`, and
`symmetricSquare_finrank` contain only the same three standard Lean axioms.
See [logs/reuse-export-source.log](logs/reuse-export-source.log).

During simultaneous work on the shared machine, several later imports timed
out and one broader cache request was intentionally interrupted. Their logs
are retained as failures or interruptions. A later serial check of the revised
coordinate interface completed successfully; the actual final Lake and
publication checks are recorded separately under `logs/`. The success of an
individual probe is never used to relabel an earlier unfinished run.

The prepublication `lake build` exits zero (2608 jobs), first on the earlier
root baseline in [logs/lake-build-prepublish.log](logs/lake-build-prepublish.log),
then after the Foundations synchronization in
[logs/lake-build-synced-base.log](logs/lake-build-synced-base.log).
The final synchronized-base replay is recorded in
[logs/lake-build-final-base.log](logs/lake-build-final-base.log).
That default target checks the current root proposition. The owned candidate
modules are built explicitly in
[logs/owned-modules-prepublish.log](logs/owned-modules-prepublish.log) and
[logs/owned-modules-final-base.log](logs/owned-modules-final-base.log). Neither
build is evidence of an existence theorem for the geometric construction.

## Freeze request and first unresolved proof

The first unresolved geometric implication is at **lines 361–365**. Its Lean
proof needs the preselected raw sparse-rank exclusion and the simultaneous
genuine-jet election for every permitted layout. Freedom to vary the jets at
one point does not prove that a single set of smooth scalar functions works
everywhere. Subsequent old-graph case classification, support refinement,
rank table and smooth bundle assembly are also open proof obligations.

For a freeze, the coordinator must reconcile the proposed raw #4 ports with
the common finite-name and symmetric-tensor types, the actual q-slot interface
from #2, and the downstream finite-window ports. Entries with no concrete
Lean signature in the JSON are marked as requiring a layout or manifold
adapter; they are not represented by unchecked hypotheses or custom instances.

The later Coefficients handoff separates generic raw tests from the actual
common scalar election. Three raw leaves cover individual flag second jets,
original-register loss strata and short-list host strata; raw M1 uses the
generic jet method and is supplied to that same election. See
[coordinator-handoff.md](coordinator-handoff.md) for the seven Coefficients ports.

The original final acceptance requirements remain: the same global smooth F,
the independently supplied original metric, exact critical target dimension,
an absolute threshold chosen before M and g, all allowed empty/disconnected/
nonorientable cases, whole-project build, and an axiom audit of the **proved**
endpoint. There is no proved endpoint in this packet on which that final axiom
audit could be run.

## Published packet and replay

The first 35-file packet was published at
`54a5bea694bb823489625c559856471fe29206f0`, based on synchronized main
`7f50b0a152756c0968995a85207e984ce08666cf`, using a matching expected SHA and
`force=false`. Every file was read back in full and matched by content and
Git blob; see [logs/postpublication-readback.json](logs/postpublication-readback.json).
The subsequent default build, explicit three-module build, public entry-point
check, three algebra proofs and independent moment check all exited zero;
see [logs/postpublication-build.log](logs/postpublication-build.log). The
proofs and their axiom scope are unchanged. The later handoff refines
cross-window dependencies before a freeze; it adds no shared proof integration.
