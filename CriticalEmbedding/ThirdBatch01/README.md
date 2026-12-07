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

## First source release

The first source bundle contains MovingRegisterRestriction.lean, ParametricRootSeparation.lean, All.lean, MatrixChecks.lean and Checks.lean. Its two definitions and four theorems are the exact bytes accepted by first-packet-05 and described in AUDIT.md. The U1 publication gate was completed by immutable fetch at `7793831c64ea1a9e96f47eb5c00ccff357395841`; both the root and the independent reviewer compared the complete source with the tested snapshot and obtained the same blob. The actual imported project sources and public configuration were also compared with current main.

`verification/first-packet-native-records.json` retains the original UTF-8 stdout and receipts, including every earlier failed attempt, with per-file byte counts and SHA-256 hashes. `first-packet-manifest.json` distinguishes the actual import closure from other merely materialized sources. A further published-chord repeat completed on 2026-12-06 at 17:25:01 UTC after the unchanged upstream source was published. The explicit All/Checks build and fresh warning-as-error Checks both exited zero, with unchanged inner source snapshots. Its fresh type/axiom output is byte-identical to chord-query-05. These additional original records are in published-chord-native-records.json; the independent source and dependency guard is in first-release-independent-guard.json.

R4/R5 and the moving analytic pivot chart have separate plans and validation. Their source is excluded from this first release. A passed R4 build is not a passed R5 or whole-kernel packet. The main theorem, all actual geometry and common elections, and its final axiom check remain OPEN.

## Accepted symmetric-kernel source bundle

`MovingRegisterKernel.lean` supplies `registerSymmetricKernelCoordinates` for the kernel of the original symmetric pullback. It retains the exact coordinate and inverse formulas and transports every rank threshold. `MovingRegisterKernelDimension.lean` imports the published window 04 dimension theorem and proves `registerSymmetricKernelFinrank` over every field. `KernelChecks.lean` consumes both results at the zero rectangular matrix over `ZMod 2` and at an arbitrary invertible square matrix.

Lean accepted R4 in `kernel-build-01`, then R5 and both consumers in `successors-build-01`. The latter command reported successful R5 and KernelChecks builds of 142 and 162 seconds, respectively, and printed only `propext`, `Classical.choice` and `Quot.sound` for each theorem. Its overall exit code was **1**, because the separately requested R6 producer failed; its dependent AnalyticPivotChecks did not run. R6 source is excluded from this kernel bundle. The accepted producer and consumer bytes are unchanged.

The original explicit/universe type queries ran successfully. The R5 type has no printer ellipses, while the R4 type has 38; a readable query without those omissions remains pending. The complete accepted mathematical statements are present in the producer files. The dedicated kernel-only top-level exit-zero command is also pending. This source release records the accepted modules and does not report either pending command as successful. The earlier default Lake result belongs to the first packet and checks the unchanged target-definition root; no fresh default run is claimed here.

`KernelAudit.md`, `verification/kernel-release-manifest.json` and `verification/kernel-release-native-records.json` record the exact source and dependency hashes, warnings, original failed attempts, accepted targets, complete logs and remaining checks. The raw joint failure and its 21-source archive are preserved. Historical failed source recovered from a checkpoint or from exact hash-matching import transformations is identified by its provenance. All first-packet verification files retain their original contents.

R6 continues under `MovingRegisterAnalyticPivotPlan.md`. `AnalyticPivotRealCheckPlan.md` adds one anonymous consumer of the same complex chart as a real smooth map; its interface was published before its body. The rank-stratum dimensions, actual raw geometry, projective and real descent, and common elections remain with the original owners. Theorem 1 remains OPEN.

## Follow-up audit and reuse boundaries

The same-scope follow-up documents the first failed analytic-pivot attempt
in `AnalyticPivotAudit.md`. Its seven actual diagnostics, joint exit 1,
unchanged inputs, accepted kernel targets, and unrun analytic consumers
remain distinct. The repaired R6 proof has static review and awaits the
original native queue; this documentation does not publish or accept that
producer. The already published kernel sources and historical native
records are unchanged.

`MovingRegisterHandoff.md` now also checks the proposed internal split
m' = 2n+1, q' = s_n-2n-1, h' = n+1, w' = 2n+1. The arbitrary-index matrix
interfaces can be reused unchanged. The ordinary-square count must still
come from the same conditional raw fiber, and the one- and two-direction
kernel bounds become h'+J and J+2 if the new actual restricted rank is at
least q'-J. The separate all-plane election, geometry, deletion robustness,
and real descent remain open and owned by their original coordinators.

The real-smooth consumer plan records the later sequencing adjustment:
a proof candidate may be written and statically reviewed in intake after
the immutable plan's two full readbacks. Its canonical promotion waits for
the current R6 command to finish, and actual acceptance requires its R6
dependency and the explicit consumer build. The mathematical header and
one-witness statement are unchanged. Its current candidate is uncompiled.

The verification directory now includes the original root and independent
publication receipts for the accepted kernel bundle at
`bea66577f7887b89401dccf32474ce948d21fba3` and the real-consumer plan at
`bd96b4002e9908c6f53c4d659eb5de3fd60c1cb7`. These are immutable-content
readback records, not new Lean runs. The R4 readable signature query, R6,
its complex examples, and the real-smooth consumer remain pending at this
follow-up. Theorem 1 remains open.

## Accepted analytic pivot and real smooth consumer, 2026-12-06

`MovingRegisterAnalyticPivot.lean` now proves the previously frozen R6 declaration
`registerRestrictionAnalyticPivotChart`. The accepted 13923-byte source preserves
the complete 1578-byte public head. It gives one open partial homeomorphism on the
chosen nonzero-minor chart, with a fixed symmetric kernel coordinate, a globally
analytic forward map, an analytic inverse on the actual target, and the two
specified coordinate formulas. For every cutoff k its image identity still
requires the same register matrix to have rank r on both sides. Complex matrices
use ordinary transpose.

The producer built in `successors-lease-02-build-04`; that command exited 1 because
the first complex consumers failed. After their recorded proof repairs,
`successors-lease-02-build-06` built both `All` and `AnalyticPivotChecks`, exiting 0
with 2583 jobs. The two accepted anonymous consumers cover the empty pivot with
the rank-zero condition retained and the one-by-one matrix `[Complex.I]`, whose
readout is `-Q`. The final 2874-byte Checks file preserves both original example
statements.

`AnalyticPivotRealChecks.lean` is a third, anonymous consumer. Its final 2444-byte
source retains the entire frozen 1727-byte head. It restricts the same complex
analytic chart to real scalars, obtaining a globally real C-infinity forward map
and a real C-infinity inverse on `e.target`, together with the same formulas and
every rank-cutoff image equality. The initial concrete `ContinuousSMul` inference
failure was repaired inside the proof by applying the open-set smoothness fact
through abstract real normed spaces. `successors-lease-02-build-07` exited 0 with
2562 jobs. No new public declaration is introduced by the three consumers.

The dedicated 581-byte kernel query and 414-byte analytic query both exited 0.
Their readable outputs contain zero printer-ellipsis markers. They retain Lean's
normal omission of inferable arguments under `pp.explicit=false`; the complete
public source heads remain in the published interface plans. Each queried theorem
has exactly `[propext, Classical.choice, Quot.sound]`. The earlier R4 output with
38 ellipses and the R6 explicit output with 21 ellipses are preserved as historical
outputs, rather than relabeled as complete printouts.

`All.lean` now has 222 bytes: the old 149 bytes followed by one public import of
R6, which itself publicly imports R4. This module entry therefore covers R1--R4,
R6 and C1/C2. R5 remains available through the accepted legacy
`MovingRegisterKernelDimension` and `KernelChecks` entry, because its upstream G4
source is still legacy. This packet neither changes that upstream file nor
converts the old module entry to legacy. The 144-byte figure in Issue comment
7464837376 was a transcription error; the correct historical size is 149 bytes,
with the already recorded blob `464ce1687d13a33a6d600394a93f351760777b7e`.

`verification/analytic-pivot-release-manifest.json` records the actual commands,
accepted sources, dependency guard, public heads and remaining boundaries.
`verification/analytic-pivot-native-records.json` losslessly preserves every
command receipt, raw log and complete source snapshot from this native lease,
including every exit-1 attempt and the accidental replay of the old producer.
It states its compression format and includes per-file digests. Earlier kernel
and first-packet records remain byte-for-byte unchanged. The original shared lock
was explicitly released after the accepted real consumer; no additional native
request was started for this release.

These are accepted component proofs and actual consumers. This packet does not
perform a new whole-repository build or change the root `CriticalEmbedding.lean`,
which still imports the target definition. Real scalar restriction is not a
real-locus dimension descent. Rank-stratum charts, projective witness dimensions,
the common numerical choice on the actual raw parameter fiber, the physical
geometry and the final Theorem 1 assembly remain with their original owners and
remain open. No endpoint completion is claimed.

## R6.F open-host family consumer: frozen plan, 2026-12-06

The next edge of the existing R6 chain is a single anonymous consumer with an
arbitrary matrix family A(p) smooth on an open parameter host O. Its complete
1863-byte file head and internal dependency steps are frozen in
`AnalyticPivotFamilyCheckPlan.md`; Issue #1 comment 7465702482 records the scope.
Both directions retain the original p, even when different parameters have the
same matrix A(p). The hypothesis is local smoothness on O; no global smoothness,
finite-dimensional or complete parameter space, injectivity or submersion of A
is added. The empty host and empty pivot are included, and the exact-rank
condition remains on both sides of every bad-set image equality.

This phase-one packet adds no Lean source, proof acceptance or public name. The
implementation waits for both immutable full readbacks of this plan. Its future
native checks are one explicit consumer Lake build and an exact same-body private
declaration query for the actual type and axioms. The original R6 producer and
accepted consumers are unchanged. The original Coefficients host still supplies
the actual A and all held constraints; real descent, codimension and the common
election are not supplied by this check. Theorem 1 remains open.

The verification directory adds `analytic-pivot-publication.json` and
`analytic-pivot-independent-readback.json`.
They preserve the actual root and independent full-readback evidence for the
accepted R6 publication at 0d15805485ff565dbad158b764bee1d405d503a8. These are
publication receipts, not new native runs. No native session is active at this
phase-one preparation.

## R6.F candidate and executor disconnection, 2026-12-06

The frozen family consumer now has one 6605-byte candidate. Both independent
static reviews retained the complete 1863-byte header and the same-parameter
inverse and rank-image arguments. This is implementation evidence only. The
candidate and the 5198-byte same-body private query generator are preserved in
`verification/analytic-family-recovery-01/`, together with the exact phase-one
independent readback and a record of the original request and remaining gates.

The sole native lease `analytic-family-lease-01` (session 77845) was submitted on
the existing shared lock at 22:06 UTC. The last successful observation, at
22:09:35 UTC, still reported `WAITING_FOR_LOCK` and `commands=[]`. The executor
then disconnected; collecting the session outcome failed with a transport
recovery timeout. There is no obtained Lean exit code or command log. The
candidate remains unaccepted; its final execution outcome is unknown.
No replacement native request has been started. Recovery must inspect the
original lease and any resulting command records before deciding what to run.

The complete candidate and generator were recovered from the surviving tool
text, with their UTF-8 lengths, Git blobs and SHA-256 values recomputed and
matched to the original fingerprints. The original 6915-byte root phase-one
publication receipt is still on the offline executor; the recovery record
retains its exact known fingerprints and the surviving full-readback results,
without claiming to reproduce that original receipt. The independent 2831-byte
receipt is recovered byte for byte.

`MovingRegisterHandoff.md` also records existing projectivization and finite
coordinate APIs for the original C04 owner. Nonzero Q is equivalent to a
nonzero pair (z,D) on a nonsingular pivot fiber; the rank identification further
uses rank A = r. Normalizing all original Q entries covers the D = 0, z ≠ 0
axis and must include off-diagonal entries. Actual held-intersection dimensions,
real descent and the common parameter election remain open. No new public
mathematical claim or Theorem 1 completion is asserted.

## R6.F accepted: smooth families on an open parameter set

The family consumer `AnalyticPivotFamilyChecks.lean` has now passed both planned native gates. It is one anonymous example and adds no public declaration. The final source has 6646 UTF-8 bytes and SHA-256 `a32438df07b08ea81f73ec2aed716782886baf5b3115c51083c365be8ad252e0`. Its entire 1863-byte frozen header is unchanged. It transports the accepted R6 chart along the same locally smooth A(p), over any real normed parameter space and an arbitrary open O. Both directions preserve p, and the image equality holds for every rank cutoff on the same exact-rank stratum.

The original `analytic-family-lease-01` was uncollectable after the transport loss. Restoration found only its unchanged 267-byte waiting receipt, with no command artifacts; its historical native outcome remains UNKNOWN. The recovered managed session ID returned `Unknown process id 77845`. An explicitly labelled recovery attempt used the original shared flock, checked the old receipt and lock identity inside that lock, and left the old records untouched. The first recovery build failed at the final projection because Lean inferred its source product incorrectly. The sole repair supplies that source type; it changes only the proof body.

| Actual recovery command | Exit | Duration | Evidence |
|---|---:|---:|---|
| `02-build-01`: original family source | 1 | 14.300351 s | 2962-byte failure log; original 25-source snapshot retained |
| `02-build-02`: repaired family target | 0 | 7.483885 s | 2566 jobs; 956-byte log; 25 inputs unchanged |
| `02-query-01`: exact-body private type/axiom query | 0 | 8.285472 s | 4698-byte log; 26 inputs unchanged |

The query reversibly renames the anonymous declaration, preserving all 1641 type bytes and all 4783 proof-body bytes. Its actual axiom output is exactly `propext`, `Classical.choice`, `Quot.sound`; the complete readable type contains no ellipsis. The normal printer setting `pp.explicit=false` still omits inferable arguments. The final guard rechecked the 24 previously accepted sources, the two new Lean inputs and all ten tracked-clean dependency pins. The recovery lease explicitly released at `2026-12-06T23:20:50.677304+00:00`; the root collected wrapper exit 0.

[Release manifest](verification/analytic-family-release-manifest.json), [exact native records](verification/analytic-family-native-records.json), [same-body identity](verification/analytic-family-query-identity.json), [independent native review](verification/analytic-family-native-independent-review.json) and [mathematical review](verification/analytic-family-proof-review.md) retain the actual evidence. The previously unavailable 6915-byte phase-one root readback was recovered exactly after restoration and is preserved in [its original receipt](verification/analytic-family-recovery-01/phase1-publication.json). Historical UNKNOWN records retain their original meaning. No whole-project or Theorem 1 acceptance is claimed: the actual common elections, algebraic/real-locus dimension estimates, geometric assembly and global endpoint remain open.

## A1: affine point witnesses under spectral projection (phase one)

Issue #1 comment 7467433583 registers TB01.A1 with the complete 960-byte header in [AffinePointProjectionPlan.md](AffinePointProjectionPlan.md). One planned public theorem identifies membership of the given affine point x in the projection of a constructible spectral set with actual witness coordinates y over the same algebraically closed field. It retains x, independent universes, finite coordinate types and their empty cases. The six local proof steps use pinned Mathlib's constructible pieces, Jacobson closed points and Nullstellensatz.

This is a complementary input to the original T.complexDim and the fixed-data NI1 incidence. NI1 remains a phase-one external consumer, not an accepted dependency. The original owners retain concrete polynomial families, moving/projective incidence, all dimension and real-locus claims and elections. The registered statement supplies none of those conclusions. The [reuse review](verification/affine-point-projection-reuse.md) and [independent phase-one audit](verification/affine-point-projection-phase1-audit.md) record the exact boundary. Proof body and native verification are pending until both fixed-commit phase-one readbacks finish.

The unchanged post-publication receipts for accepted R6.F are now archived as [root readback](verification/analytic-family-release-publication.json) and [independent readback](verification/analytic-family-release-independent-readback.json). Their observations and historical pending fields are preserved; they do not certify A1.

## A1 candidate and actual private-runtime checkpoint

After the phase-one double readback, the A1 body and its importing query were prepared with the exact frozen head. They remain **UNCOMPILED**. The first explicit native opportunity returned wrapper 75 on the original shared lock, with zero native commands and no retry queue. No A1 declaration or `All` import is accepted here. [Candidate and runtime evidence](verification/affine-point-candidate-01/RuntimeCheckpoint.md) preserves the actual preparation, independent physical checks, activation and busy result, including both complete compressed inventories. [Consumer handoff](AffinePointProjectionConsumerHandoff.md) identifies the precise NI1 coordinate substitution, the moving-pair quantifier order, and the remaining original P01.04.c/P01.05.a and C04 obligations. Theorem 1 remains OPEN; the original three roles continue.

## A1 reuse and blocked-native continuation

The follow-up [runtime record](verification/affine-point-reuse-02/RuntimeContinuation.md) retains the complete second and third manual lock opportunities. Both returned 75 with no session or native command. A1 therefore still has zero actual producer/type/axiom runs. The complete first-command verifier is reviewed source only; All.lean and every canonical Lean file remain unchanged.

The [coordinate-closure note](AffinePointClosureReuse.md), [four-direction cubic audit](FourDirectionCubicAudit.md), [real-open polynomial reuse](RealOpenPolynomialReuse.md), and [actual slow-family Sard handoff](ActualSlowFamilySardReuse.md) identify existing APIs and preserve their actual-input obligations. The latter uses the original Coefficients null-projection and common-election theorems, including both closed-pulse endpoint faces in the same countable election. These add no public declaration or claim. P01.04/P01.05 and C04 keep their original owners; A1 and the exact Theorem 1 remain open.

## Fourth A1 lease and compact-mark reuse

The fourth explicit lock opportunity acquired the original shared lock. Its full
read-only guard actually exited 0 and verified the frozen runtime inputs. The
runner then recorded submission of the first dependency command,
`lake build +Mathlib.RingTheory.Artinian.Ring`. Transport was lost before any
terminal result was collected. Both command and controller exits remain unknown,
and lock release is unobserved; A1's producer and type/axiom query were not
submitted. [The retained actual tool returns and continuation boundary](verification/affine-point-lease-04/README.md)
preserve these facts without replacing the earlier three busy records or
inventing inaccessible local receipt contents.

[The common-rotation-neighborhood handoff](CommonRotationNeighborhoodReuse.md)
identifies the existing compactness and surjective-operator APIs for one
parameter ball over the whole compact marked space, including pulse endpoints.
It records the original actual-family obligations and does not add a public
wrapper, mathematical claim or native acceptance. All canonical Lean sources,
the frozen A1 head and body, and all earlier accepted results remain unchanged.
The original three roles continue; the exact Theorem 1 remains OPEN.

## SR1: actual normal-spray parameter direction (phase one)

Issue #1 comment 7469751935 registers a single anonymous consumer under
`NormalSprayParameterChecks.lean`. Its [complete 1023-byte header and four-step graph](NormalSprayParameterCheckPlan.md)
freeze the derivative of the actual reference-normal sphere family at time 1
along s ↦ s • a, preserving one ambient a for all inputs u at the specified
slow point. It reuses the accepted upstream time-derivative theorem and leaves
the finite-label compression, Grassmann derivatives and common election with
the original owners. The statement adds no smoothness or compactness of Y,
global frame, immersion, energy equation, rank or positive-dimension premise.

This phase-one packet has no SR1 proof body, canonical Lean file or public
declaration. Both actual main readbacks must finish before implementation.
Two future native gates remain: an explicit consumer build and a fresh
importing query containing the exact same proof under a private name for its
complete type and axioms. SR1's actual dependency closure must be verified
separately from the A1 runtime. A1 remains open and its fourth dependency
terminal remains UNKNOWN_AFTER_TRANSPORT_LOSS.

The preceding fourth-lease publication's complete root POST and independent
PRE/POST receipts are preserved under `verification/affine-point-lease-04-*.json`.
Their original historical states are unchanged. The exact Theorem 1 remains
OPEN and the same original three roles continue.

## SR1 candidate prepared under the published header

The SR1 phase-one commit `c8d493113dfdf21b87d75e2fd12d3a152070561d`
passed both actual full main readbacks before implementation. Its
[candidate packet](verification/normal-spray-parameter-candidate-01/README.md)
now preserves a 2626-byte anonymous proof candidate with the original
1023-byte header and a 1603-byte body. The body retains one ambient a for
all input readings and identifies the actual time-1 parameter line with
the existing time curve. The original three roles completed source review.

The packet also preserves both unrun query versions, their reversible
same-body identity, and the four original phase-one PRE/POST receipts.
Selected v2 enables explicit type printing; its future axiom output belongs
to the same-body private clone. SR1 still has no native result or accepted
canonical file. The execution environment is offline, the A1 fourth lease
still has unknown terminal status, and no replacement native was started.
The original owners retain the full-family assembly and exact Theorem 1.

## SR1.L interface and operator-family handoff

The [SR1 candidate publication](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/9c79705469d75bd0b7e09bf3881c3f45563f6ecb) now has both complete actual POST readbacks, recorded in Issue #1 [7470412195](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7470412195). The three original receipts are preserved in `verification/normal-spray-parameter-candidate-publication.json` and its independent PRE/POST companions. That publication was an uncompiled archive; SR1 native invocations remain zero.

[NormalSprayFamilyReuse.md](NormalSprayFamilyReuse.md) identifies existing smooth-operator, finite-sum, actual-normal-target and same-raw-line derivative interfaces. Its fixed citations and complete source identities are recorded in `verification/normal-spray-family-sources.json`. Actual family and election ownership remain unchanged.

[Registration 7470554057](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7470554057) adds only the anonymous local SR1.L line-identity check to the existing [plan](NormalSprayParameterCheckPlan.md). The 1155-byte head fixes one explicit normal-valued direction for every time and input. It has been independently checked for the actual subspace, quantifier order and zero/negative-radius boundary. This packet freezes the interface before any body. There is no new public name, native result or accepted producer. A1 session 90272 remains unknown; Theorem 1 is OPEN.

## SR1.L candidate 01

The published SR1.L interface completed root and independent full POST before its proof body was written; see [7470826047](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7470826047). `verification/normal-spray-line-candidate-01/` now archives the exact 2571-byte anonymous candidate, a reversible 2904-byte same-body private query, query identities and the original independent static review. The fixed 1155-byte header is unchanged. The 1416-byte body proves the proposed all-real-parameter path equality by the existing normal projection fix and column-energy scaling.

These files remain uncompiled text. There is no actual type or axiom output and no canonical Lean, aggregate or dependency change. The four original phase-one publication receipts are preserved alongside the archive. The latest read-only recovery observation records the unavailable original session and HTTP 502 before an environment command could be observed; A1's two exits remain unknown and lock release remains unobserved. Theorem 1 is OPEN.

[NormalSkewRotationReuse.md](NormalSkewRotationReuse.md) records the existing whole-coefficient skew generator, its matching historical isolated native receipt, Frobenius vectorization, and conditional orthogonal lifts of the same actual normalized family. The new combination applications remain unverified; the original all-mark family owner is unchanged.

## TB01.SR1.R: actual four-column path and the existing rotation — phase one

Registration [7471539713](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7471539713) adds one anonymous consumer to the existing SR1 plan. Its 735-byte complete head is frozen in `verification/normal-spray-rotation-phase1-header.txt`. With the actual positive radius, four-column energy and radial tangent, the displayed `PulseRotation.rotation` sends the original four-column vector to the columns of the very same `coefficientSpherePath` for every real time. The intermediate identification uses the existing hemisphere chart. No new public helper is required.

The [existing plan](NormalSprayParameterCheckPlan.md) contains the exact head and four-step dependency order. The [reuse record](verification/normal-spray-rotation-phase1-reuse.md) and [source check](verification/normal-spray-rotation-phase1-sources.json) pin 13 project modules, their 11 internal edges and the direct Mathlib boundary. These are source checks; no runtime artifact or recursive Mathlib build is asserted.

This phase has no proof body, canonical Lean materialization or native acceptance. Implementation starts only after publication and both actual full POST reviews. The original P01.01.e family, all owners, Lake pins and `All.lean` remain as recorded. The prior SR1.L 91565b8 candidate publication's four complete original receipts are retained, as is the later failed read-only environment probe. A1's original dependency/controller exits are unknown; no lock release was observed. Exact Theorem 1 remains OPEN.

## SR1.R proof candidate and current execution view

The [rotation candidate archive](verification/normal-spray-rotation-candidate-01/) now contains a 2989-byte anonymous consumer and a reversible 3338-byte same-body query. The 735-byte declaration published at aea7238dc1ad7075f2c32add5896b768a9a4d423 is unchanged. Implementation followed root and independent actual full POSTs; the original independent static source review is included. All original imports and quantifiers are preserved. The candidate remains UNCOMPILED with no actual type, axiom output or new public name.

[ActualCoefficientRankNeighborhoodReuse.md](ActualCoefficientRankNeighborhoodReuse.md) connects the original scalar rank-window results to the open rank locus and compact all-mark neighborhood argument. It requires the same actual family's joint continuity and the original surjectivity inputs. Its lower-rank statement does not assert constant rank along perturbations. The source record retains the reversible wording clarification and distinguishes the original owner's historical strict native evidence from this session.

The later current-mount observations are archived with the four complete SR1.R phase-one receipts. A read-only root command can run, but the original task, shared-lock and compiler paths were not present in the visible mount. No old terminal status was recovered, no replacement controller or lock was made, and no new Lean/Lake invocation occurred. The old A1 exits remain UNKNOWN. The original environment or matching snapshot has been requested; source work continues under the same ownership. Exact Theorem 1 remains OPEN.

## SR1.O whole-operator consumer — phase one registered

[Claim 7472356765](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7472356765) adds one complementary anonymous application inside the existing SR1 graph: the same full-time reference spray is jointly smooth as an ambient four-column continuous linear map. The upstream pointwise joint theorem and finite-domain operator criterion already supply the two steps; no new public producer is needed.

The unchanged 1669-byte head, 559-byte micrograph, original 1739-byte independent interface review, 3081-byte reuse delta and complete 19-project source inventory are in `verification/normal-spray-operator-phase1-*`. The complete actual project source reads total 70349B. Runtime and recursive Mathlib checks are pending. The plan and interfaces preserve all original prefixes and explain the exact parameter order and assumptions.

This phase also archives the six complete original SR1.R PRE/rebase-PRE/actual-POST tickets from [7472311405](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7472311405), preserving their original timestamps and then-current fields. SR1.R's actual main commit was a2b7aa56b711b71e2c646cbe60b3eec021f8c2e1; its source remains uncompiled.

SR1.O has no proof body, canonical Lean or new native result. Implementation follows only after both phase-one actual full POST reviews. All original runtime/lock and A1 UNKNOWN states are retained; no replacement runtime is assumed. The original three-agent team and owner boundaries continue. Exact Theorem 1 remains OPEN.

## SR1.O proof candidate and same-body query — native gates pending

After the phase-one actual POSTs at 05:10:48 and 05:11:08 UTC, the 05:11:44 gate released the original proof role. The 1881-byte anonymous candidate in `verification/normal-spray-operator-candidate-01/Consumer.lean.txt` retains all 1669 head bytes and adds a 212-byte body. At each original product point and fixed input, it directly uses the existing joint spray theorem and finite-domain operator criterion. No replacement family or extra premise is introduced.

The reversible 2230-byte query retains the same head and body under a private name. Original reuse and independent static reviews agree on the exact bytes and parameter order. Neither source nor query has been run; no new canonical Lean, public name, type or axiom output is published. The four original phase-one receipts from [7472499563](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7472499563) are retained with their original-time fields.

The data-only recovery handoff from [7472663450](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7472663450) records the actual cross-window full read of NB10's fixed official compiler archive. Verified archive bytes do not establish an executable runtime or release the original A1 lock. Original A1 exits remain UNKNOWN and the single-queue recovery gate remains pending. The exact main theorem stays OPEN; work continues on same-family derivative reuse without duplicate downloads or teams.

## SR1.D phase-one interface — derivative on the actual raw parameter space

The next registered anonymous application is [TB01.SR1.D](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7473018339), planned at `NormalSprayDerivativeChecks.lean`. Its 1044-byte frozen head and 1169-byte three-leaf micrograph are stored in `verification/normal-spray-derivative-phase1-01/`. For each fixed y with positive radius, one continuous linear map is the Fréchet derivative at raw zero of the actual time-one spray as a whole ambient operator, and equals the original reference tangent on every raw direction. All four universes, arbitrary A and cutoff, and N=0 remain in the head.

The proof route reuses the existing linear tangent projection, the Hilbert–Schmidt coordinate equivalence and its separate column-norm identity, then the hemisphere map's Fréchet derivative. It does not infer a whole derivative from evaluations along lines. Four entry imports lead to 24 project sources, 93816 bytes, of which 19 full source reads are reused and five are newly read. The original independent reviewer checked the exact head and selected ten source files; the broader source graph is explicitly attributed to the coordinator. The bounded duplicate check is retained in full.

This package also preserves the eight original SR1.O phase-two PRE/rebase-PRE/actual-POST receipts from [7472976781](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7472976781). SR1.O remains uncompiled. No D proof body, canonical Lean file, public name or new native execution exists at this phase. Both actual phase-one POSTs must precede implementation. Original A1 exits and lock release remain unresolved; recovery of archive data is not runtime activation. The exact Theorem 1 is OPEN.

## SR1.D proof candidate and verified recovery data

The original 1044-byte header now has a 2822-byte body in `verification/normal-spray-derivative-candidate-01/Consumer.lean.txt`. The 3866-byte candidate constructs the whole raw-parameter derivative; the 4223-byte private query reverses exactly to it. Phase-one actual POSTs at 05:48:13 and 05:48:41 UTC preceded the 05:49:31 body release. The original five receipts and independent static review are preserved. Native compilation, import, full type and axioms remain unobserved.

`NormalSphereTangentProjectionReuse.md` explains the existing pointwise right inverse and Frobenius projection under the additional geometric hypotheses. These facts need no duplicate claim. The all-mark family and compression obligations remain with their original owner.

The sibling `verification/runtime-data-staging-01/` contains the approved data-only materializer, actual completion record, independent whole-tar comparison, complete compressed member table, and fixed source/cache handoff. One official archive expansion and both full rereads succeeded; no toolchain program or shared lock was used. The 2636-module noncore dependency set and 204 direct core frontier are data inventories, not native acceptance. The old A1 controller and command exits remain UNKNOWN. Its correct 9796-byte controller Git blob is `45d888c889bf2e4fa2806c76d788835747d5f167`; the old README's 41-character spelling was a transcription error, while the original archive manifest was correct. The exact Theorem 1 remains OPEN.
