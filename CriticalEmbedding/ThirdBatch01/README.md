# Third batch window 01 — complementary inputs

Baseline intake: 22fcd03a065211a384c9747eb23875d787b5e384; claim guard:
d168aac74c00c613596481203a011b8d9bff09c8. Claim:
https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460519624

This directory extends the existing DEPENDENCY_GRAPH.md; it is not a replacement
graph or ledger. The public target remains OPEN. The existing shared interfaces
and public entry point are not changed. Source is fixed at
60a95780c6dbbfca98a43b67b6837965cf17ff1d, TeX blob
c823daa54a9eac94ac2c2fc5926082c84ab415ab.

## Stage-one boundaries and dependency edges

| Leaf | Exact scope | Existing input | Downstream use |
| --- | --- | --- | --- |
| TB01.R1 | Linear map Q ↦ AᵀQA; explicit restriction right inverse LᵀDL | Fixed Mathlib matrix multiplication, transpose, rank | TB01.R2/R3 |
| TB01.R2 | From an actual invertible rank-sized row/column pivot of the same A, construct A=CB, LC=I, BR=I, and rank(AᵀQA)=rank(CᵀQC) | Coefficients.Continuation.reconstructRectangularAtPivot; existsInvertibleRectangularPivot | Actual-register input at fixed TeX 1322–1335 |
| TB01.R3 | Symmetric forms and every rank-bad set transported in both directions | R1, R2 | Input to original C04 owner; no rank-stratum dimension or actual jet-election claim |
| TB01.C1 | A uniform positive chord lower bound for f(a,·), for all nearby same parameters a | ContDiffAt → strict derivative; bounded-below finite-dimensional injective linear map; ThirdBatch05.exists_uniform_mark_chord_lower_of_bound | TB01.C2 |
| TB01.C2 | Coalescing distinct same-parameter collisions imply noninjective mark derivative | C1; Filter limits with NeBot | Local coordinate input at fixed TeX 1513; not the original S02 bundle closedness |

The rank chart/codimension implementation belongs to the original Coefficients
team (T.rankCharts). The geometric BadCover, actual section trivializations,
and compact projection belong to the original Stress team. No path or claim of
either team is taken over.

## Frozen interfaces before proof bodies

The restriction file uses `K` a field, arbitrary finite index types `M,N`,
and an actual matrix `A : Matrix M N K`. The pivot rows and columns are
independent embeddings `Fin r ↪ M` and `Fin r ↪ N`; the hypotheses are
`(A.submatrix i j).det ≠ 0` and `A.rank ≤ r`. The exported existence version
selects `r=A.rank` from the existing finite-minor-cover theorem. The same
columns `C=A.submatrix id j` occur in every statement. Rank zero is allowed.
Ambient Q ≠ 0 does not imply nonzero restriction. No uniform bound on a moving
pivot inverse and no smoothness across rank changes is claimed.

Planned namespace: `CriticalEmbedding.ThirdBatch01`.
Planned restriction declarations: `registerFormPullback`,
`RegisterRestrictionAt`, `registerRestrictionAtPivot`,
`existsRegisterRestriction`. `RegisterRestrictionAt` records the
actual factorization, two one-sided inverses, the principal-column submatrix
identity, rank identity, symmetric right inverse and equality of the images
of the symmetric rank-at-most-k sets for every natural k. It is to be proved,
not assumed by a target theorem.

The chord input has real normed vector spaces P,E,F, with E finite dimensional.
For `f : P × E → F`, `hf : ContDiffAt ℝ 1 f (p,x)` and injectivity of
`fderiv ℝ (fun y => f (p,y)) x`, prove
`∃ c>0, ∃ U∈𝓝 p, ∃ V∈𝓝 x, ∀ a∈U, ∀ y∈V, ∀ z∈V,
c * ‖y-z‖ ≤ ‖f(a,y)-f(a,z)‖`.
The parameter derivative cancels because the same a is used at both points.
No injectivity of the total derivative, finite dimension of P/F, or
completeness of these spaces is assumed. The collision consumer quantifies
an arbitrary nontrivial filter, converging a,y,z, eventual y≠z and eventual
equality of f(a,y),f(a,z).

Planned chord declarations: `exists_uniform_vertical_chord_lower`,
`not_injective_vertical_fderiv_of_coalescing_collisions`.

Cross-window de-duplication: Issue #1 comments 7460570369 and 7460610602
assign the strict-derivative difference estimate to ThirdBatch05.U1.
TB01.C1 directly calls that producer after obtaining its explicit lower bound;
TB01.C2 consumes TB01.C1. The independent uncompiled difference-quotient draft
is not part of the published implementation. ThirdBatch05 retains its compact
exception-set topology and sphere retraction; this window retains only the
original C1/C2 public signatures. Publication of C1/C2 requires the actual U1
source to have been incorporated and compiled, not merely a promised theorem.

## Reuse and checks

The existing Lake file and manifest already pin Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679 and globalEmbedding
3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b on Lean 4.35.0.
JanetCartan bfbed1e1b5b191c0932f05b597406dc6e9374db1 and SphereEversion
33ab3d626854a0f0f04ed5772e3102d652e96475 have compatible exact Mathlib pins;
their local or parallelizable endpoints do not prove this global target.
No new dependency or duplicate SphereEversion declaration is introduced.

Exactly three direct gpt-6.2-astra ultra agents: definitions/reuse,
proof, independent audit. The root serializes native compilation under the
existing shared build lock. Validation must include the explicit new module
targets, their Checks entry point, complete public types and actual
#print axioms output, and default lake build. A default build alone only
checks the old target-definition import. There are no sorry/admit/custom
axioms to be used. Any unrun gate remains NOT RUN.

Initial stage-one status: interfaces and ownership checked; proof bodies and
native proof validation NOT RUN. Historical version checks do not certify any
new proof. A filesystem reconnect made the first local installation invisible;
restoration uses the same execution entry and does not impute a result to any
unrun or unobserved command.

## First local verification checkpoint

On 2026-12-06 the locked `first-packet-05` run finished all six commands with
exit code zero: the explicit All/MatrixChecks/Checks Lake build (2506 jobs),
the default Lake build (2608 jobs), strict elaboration of the chord producer,
two independent strict type/axiom queries, and strict elaboration of the root
entry. The final matrix producer had already passed a separate strict run.
The six public declarations each printed exactly `propext`, `Classical.choice`,
and `Quot.sound`. All fifteen recorded input source hashes remained unchanged.
The default build retained seven pre-existing module-system warnings and still
checks only the target-definition entry; it does not establish Theorem 1.

The analytic runs used the owner's read-only U1 snapshot, Git blob
`cce69086805b2272fc2b5551a08025aea4907535`. Publication and immutable readback of
that source on main are required before publishing the dependent C1/C2 source.
Local success is not a statement that the source has already been published.
The failed check attempts 01–04 and their original output remain preserved.
The independent local findings are recorded in AUDIT.md.

Issue comment 7461098317 records a further duplicate check: window 05's
already registered K2 owns the compact-mark C¹ equation consumer. The local
unregistered candidate for the same conclusion was withdrawn before a
production file was created. Its wording or change of derivative notation
does not create a distinct task. Only C1/C2 are retained here.
