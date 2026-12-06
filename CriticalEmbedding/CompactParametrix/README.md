# New batch 3: compact operators and actual exterior interfaces

This independently owned auxiliary directory supplies reusable steps for the pinned manuscript's Toeplitz and equivariant Fredholm arguments. Original window 6 retains `SignedPencils/P02`, its full compact-parametrix theorem, perturbation and sign-index results. This packet does not prove the global embedding theorem.

## Baseline, claims and scope

- Target source baseline: `a862fc21c96dc7041e485a5c4f620df6d0a19391`.
- Mathematical source: `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`, `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`; the compact-error argument starts at lines 1710–1734.
- Initial claim: [Issue 1 comment 7440966364](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7440966364).
- Contraction after concurrent-owner review, and new projected-subquotient bridge: [Issue 1 comment 7441241780](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7441241780).
- Only this new directory is writable by this team. Original owners, new-batch owners, shared definitions, Lake configuration and global graph are unchanged.
- Exactly three direct gpt-6.2-astra agents with ultra reasoning: definitions/reuse, proofs, and independent audit. No descendants, timers or automatic wakeups.

## Public analytic endpoints

For bounded maps T:E→F and S:F→E, the left error is id_E−ST and the right error is id_F−TS. The spaces can differ and can be infinite dimensional.

| File | Proved conclusion | Actual assumptions |
| --- | --- | --- |
| `Kernel.lean` | The actual kernel of T has finite dimension | Compact left error; complete nontrivially normed scalar field |
| `ClosedRange.lean` | T is bounded below on its actual kernel's orthogonal complement | Compact left error; real or complex inner product spaces |
| `ClosedRange.lean` | The actual range of T is closed | Previous assumptions and completeness of E |
| `Kernel.lean` | The actual quotient F/range T has finite dimension | Compact right error and closed range; complete nontrivially normed scalar field |
| `Adjoint.lean` | The actual kernel of T.adjoint has finite dimension | Compact right error alone; real or complex Hilbert spaces |

`CoreChecks.lean` consumes these results with the same T and S, including both quotient conclusions after interchanging their roles. All five transitive axiom queries return only `propext`, `Classical.choice`, and `Quot.sound`. Exact strict Lean commands, source hashes, exit status and output are recorded under `Logs/`. Root `lake build` is an auxiliary integration check: the unchanged root entry point still declares the target proposition rather than proving Theorem 1.

## Algebraic bridge

### Verification status for the first source publication

The first source publication is commit `719f2457637a27fa6349e88506932c879bfba1e3`. All 50 changed files were fully read back at that immutable commit and matched both text and Git blob. The seven downloaded Lean sources were materialized before the actual combined Lake invocation, which passed 2628 jobs in 14.963 seconds. Its final packaged consumers printed all 18 declaration closures, using only `propext`, `Classical.choice`, and `Quot.sound` (two declarations need no choice). Independent review rehashed the actual sources and raw log and checked exact declaration coverage. All production sources also have matching strict direct-Lean exit-0 receipts; the separate final analytic consumer rerun passed. The redundant separate algebraic consumer rerun was canceled before it began compiling (exit 130); its final-package Lake consumer had already passed all 13 declarations. The cancellation receipt is archived and is not counted as a success. The original `AUDIT.md` retains the honest pending status at initial publication, and `POST_PUBLICATION_AUDIT.md` records the subsequent completion. This auxiliary result does not meet the global theorem's release gate.

CP12 identifies actual kernels and cokernels after restricting T to the ranges of intertwining idempotents. It is built over an arbitrary field from Mathlib's actual submodule quotients and first isomorphism theorem. The precise signatures and ownership were frozen in `INTERFACES.md` and `DAG.json` before implementation. Its status is recorded separately from the five analytic results.

Original window 6 published `SignedPencils/P02/FredholmTraceSector.lean` in `3c062c7457e72334ad54216eae6aaa8e7902a554`. It directly imports this packet's `ProjectedCokernel` and uses both `projectedKernelEquiv` and `projectedCokernelEquiv` to identify the actual fixed-sector trace character. Its specialized trace, compact-invariance and composition results remain the original owner's production and validation responsibility. No second trace or sign-index definition is added or counted here.

## Reuse and publication discipline

The existing lakefile directly supplies Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and the previous parallelizable global embedding export. The earlier local JanetCartan formalization, parallelization work and adapted SphereEversion assets are inventoried in the root reuse record and the pinned SignedPencils reuse audit; their hypotheses are not substituted for the present global theorem. No dependency pin or import subtree is changed here.

After detecting concurrent original-window-6 implementations, this team withheld its independently checked full Atkinson, perturbation, invariant/eigenspace, and averaged-parametrix sources from publication. Their overlapping complex specializations count once, through the original owner. `PUBLICATION_SCOPE.md` distinguishes public files from local cross-checks. Publication uses the latest main as parent, `expected_sha` and `force=false`, with full file readback and rechecking of the readback contents.

Remaining upstream obligations include integrating the actual Hardy/Toeplitz compact errors, the Koszul and representation-index calculation, the K-theory obstruction, and the geometric/global convergence chain. CP13 is independently verified in the separate character packet described below. CP14's basic Hilbert model and CP15 now have their own complete strict and explicit Lake checks. The degree inclusions, compact tensor maps, degree projections and parity transport retain separate verification states. No auxiliary theorem, conditional interface or default build is represented as completion of Theorem 1.

## Actual exterior-power character (CP13)

The additional sources `ExteriorScalar.lean`, `ExteriorTrace.lean`, and
`ExteriorChecks.lean` provide four theorems about Mathlib’s actual exterior powers.
Over a commutative ring the induced scalar action in degree q is a^q times the
identity. Over any field and finite-dimensional vector space, the induced negative
identity has trace (-1)^q times the binomial coefficient, and its alternating trace
is 2 raised to the dimension. The degree-zero, above-dimension, zero-dimensional,
and characteristic-two cases are separately checked.

All three sources passed strict direct Lean, and the explicit character-check
Lake target plus the unchanged root passed 2665 jobs on 2026-12-05. Both consumer
runs queried the exact four theorem names and returned only the standard three
axioms. `CHARACTER_AUDIT.md` and `CHARACTER_VERIFICATION.json` contain the exact
commands, raw log and source hashes, boundary cases, and scope. This adds four
theorems to the previous 18 declarations; it does not close the analytic index
pairing or Theorem 1.

The character publication is commit `541e91e33af26eacbdcdc49251db6d27b56ef945`.
All 21 files matched complete remote readback. A separate postpublication Lake
command rebuilt all three downloaded CP13 modules after clearing only their
local reproducible build artifacts. It passed 2665 jobs in 9.494 seconds, with
all four standard-axiom closures and unchanged source hashes. Exact evidence and
independent review are in `CHARACTER_POST_PUBLICATION_VERIFICATION.json` and
`CHARACTER_POST_PUBLICATION_AUDIT.md`. The containing short verification batch
also checked separate unfinished continuation files; their recorded failures
are not counted as CP13 failures or promoted to successes.

CP14’s unique ownership and B04’s agreement to consume this model are recorded
in `CP14_DEDUP.md`. CP15’s actual finite Hilbert tensor equivalence and CP16’s
transport of B04’s published compact block theorem were frozen in
`TENSOR_PLAN.md`; neither belongs to the earlier character source allowlist.

## Finite exterior Hilbert model and tensor factor (CP14 basic and CP15)

The next source packet contains exactly six files: `ExteriorHilbert.lean`,
`ExteriorMatrix.lean`, `ExteriorAdjoint.lean`, `ExteriorHilbertChecks.lean`,
`TensorEuclidean.lean`, and `TensorEuclideanChecks.lean`. It adds ten theorems,
four definitions and one abbreviation, with thirteen independent examples.

The exterior algebra is identified with complex Euclidean coordinates on its
actual ordered blade basis. In these coordinates, the Hilbert adjoint of
creation by a coordinate generator is the existing Clifford contraction.
The proof computes the genuine signed insertion and deletion matrices; its
consumers check vacuum and top degree, a negative two-blade sign, the reverse
adjoint and conjugation of a complex coefficient.

The tensor equivalence sends an actual pure tensor `x ⊗ v` to the family
`j ↦ v j • x`. It is a linear isometry onto the finite Hilbert sum and has the
stated inverse on single coordinates. Completeness follows from completeness
of the first factor; that factor may have arbitrary dimension. The independent
checks include the empty right factor and the actual Mathlib tensor-adjoint
theorem with distinct source and target spaces.

All six sources have matching strict direct-Lean exit-zero receipts. The actual
combined Lake command for both consumers and the unchanged root passed 2901
jobs in 17.615 seconds at 2026-12-05 18:24:45 UTC. All six modules were built,
all eight project-source hashes remained unchanged, and all fifteen exact
public declaration queries used only `propext`, `Classical.choice` and
`Quot.sound`. The seven replayed warnings belong to the previously existing
external metric and target modules. `HILBERT_PACKET_AUDIT.md`,
`HILBERT_VERIFICATION.json`, and `TENSOR_AUDIT.md` record the evidence, exact
assumptions and independent review. Earlier failed attempts retain their raw
logs and are not counted as successes.

This packet brings the cumulative source scope to 27 theorems and ten
definitions or abbreviations, 37 declarations in sixteen Lean source/check
files. Its source commit is `551883148319e1b8760d36deb85f3b2c50b9b72f`.
All forty packet files matched complete text and Git-blob readback; thirty-eight
were actual changes and two previously published frozen plans were unchanged.
After materializing the six downloaded sources, only those modules' 96
reproducible build artifacts were removed. The subsequent actual Lake command
rebuilt all six, passing 2901 jobs in 17.432 seconds with all fifteen exact
standard-axiom closures and unchanged hashes of all eight project sources.
`READBACK_HILBERT.json`, `HILBERT_POST_PUBLICATION_VERIFICATION.json` and
`HILBERT_POST_PUBLICATION_AUDIT.md` preserve the separate readback and rebuilding
gates. The containing short runner exited one because later checks on separate
unpublished drafts failed; its published-source Lake subcommand passed.

## Actual exterior degrees, compact tensors and projections (CP14e, CP16 and CP17)

The next source packet adds six files: `ExteriorGrades.lean`,
`ExteriorGradeChecks.lean`, `TensorCompact.lean`, `TensorCompactChecks.lean`,
`ExteriorHilbertProjection.lean` and `ExteriorHilbertProjectionChecks.lean`.
They contain sixteen theorems, three definitions and one abbreviation, with
thirteen independent examples. The cumulative source allowlist is then 43
theorems and fourteen definitions or abbreviations: 57 declarations in 22
Lean source/check files.

The degree inclusion is a genuine linear isometry from Euclidean coordinates
of the actual degree-q exterior power into the full blade model. Its commuting
square and range theorem identify the original algebraic submodule. The degree
projection is Mathlib's actual orthogonal projection onto that same range;
its coordinate mask gives self-adjointness, idempotence, vanishing between
distinct degrees and the finite reconstruction of every full exterior vector.
The vacuum and degrees above the dimension are included.

The compact tensor theorem transfers B04's already published compact block
operator result through CP15. It sends a compact endomorphism of an arbitrary
real or complex inner-product space and any bounded map out of a finite
Euclidean factor to the actual compact tensor operator. Neither left space
nor right codomain is required to be complete or finite dimensional. A
consumer uses B04's actual Hardy commutator, retaining the same operators.

All six sources passed strict direct Lean. The first combined Lake command
actually built all six modules and all seven B04 project dependencies, but
hit its 29-second shared lease limit and returned 124. A later actual command
completed all 2920 jobs in 2.390 seconds from those genuine artifacts. All
seventeen project-source hashes remained unchanged and all twenty exact
standard-axiom query outputs were present. The seven warnings belong to the
unchanged external metric and target modules. `DEGREE_PACKET_AUDIT.md`,
`DEGREE_VERIFICATION.json` and `TENSOR_COMPACT_AUDIT.md` distinguish the two
runs and preserve all immediately preceding failures.

The source commit is `221eb7596850b2416b6cf672b6581335b1846b23`, based on
`34763f93c4340e6be3fc2671ea75a0f039c7e28b` with a non-force compare-and-swap.
All 44 files matched complete remote text and Git-blob readback, including two
unchanged previously published plans; the compare contained exactly 42
allowlisted changes. After the six downloaded sources were materialized,
only those modules' 96 reproducible build artifacts were removed. The actual
postpublication command then rebuilt all six, completing 2920 jobs in 16.009
seconds. All 17 project-source hashes were stable, and all 20 exact native
axiom queries used only the standard three axioms. `READBACK_DEGREE.json`,
`DEGREE_POST_PUBLICATION_VERIFICATION.json` and
`DEGREE_POST_PUBLICATION_AUDIT.md` preserve the download, cache reset, actual
build chronology and independent verification.

CP18's two parity producers and CP19's projection-identity producer have
strict exit-zero receipts. The first independent consumers printed all nine
standard-axiom queries, but each returned one due to a dimension-zero consumer
elaboration failure. Those consumers were repaired without changing any
production statement. Both repaired consumers subsequently passed strict
Lean with all nine exact standard-axiom queries. Their separate explicit Lake gate completed 2684 jobs successfully; the
parity sources enter the separate five-file packet described below. `PARITY_PLAN.md` and `PARITY_PROJECTION_PLAN.md` preserve the exact
original representation and action. These source files remain outside the
degree packet and its count.

B04 explicitly requested the two generic square-zero Hilbert energy and
kernel implications in Issue comment 7443624618. CP20 was then frozen in
`HARMONIC_PLAN.md` and registered at 7443667955 before implementation.
It adds no normality, finite-dimensionality, closed-range or precomputed
orthogonality assumption. Both producer and independent consumer passed
strict Lean, including a nonzero square-zero map on the real Hilbert plane
and the zero-dimensional complex boundary. Both exact theorem closures use
only the standard three axioms. Their explicit Lake gate completed 2684 jobs successfully. These sources
remain excluded from the earlier degree packet and enter the next source
allowlist below.
`HARMONIC_REUSE.md` records the existing Mathlib inputs and the independent
hand calculation of B04's proposed Dirac square, without counting that
calculation as a Lean result. The actual Hardy harmonic kernel, equivariant
index and Theorem 1 remain open upstream obligations.

## Square-zero Hilbert energy and kernel (CP20)

`SquareZeroHilbert.lean` proves precisely the norm-square identity for
`delta + delta.adjoint` and the equality of its actual kernel with the
intersection of the two actual kernels. `SquareZeroHilbertChecks.lean`
contains three independent examples: a nonzero square-zero map on the real
Hilbert plane, a vector excluded from its harmonic kernel, and an arbitrary
operator on the zero-dimensional complex Hilbert space. The production
statements allow complete real or complex Hilbert spaces of arbitrary
dimension and impose only the actual square-zero equation on the bounded
operator.

Both sources passed strict Lean. The joint explicit Lake gate for these
consumers and the separately scoped parity consumers completed 2684 jobs
in 27.948 seconds, with all seven new modules actually built and all fourteen
project-source hashes stable. Its eleven new declaration queries comprise
exactly the two CP20 theorems and nine separately counted parity declarations.
Each closure uses only the standard three axioms. The joint log contains
twelve module-format warnings: seven from the existing target/metric imports,
four from original P02 legacy imports and one from the parity consumer's
Mathlib tactic import. No check or warning was disabled.

The two CP20 files add two theorems and no definitions: the cumulative source
allowlist becomes 45 theorems and fourteen definitions or abbreviations,
59 declarations in 24 Lean source/check files. The five parity files are not
part of this two-source allowlist. `HARMONIC_AUDIT.md` and
`HARMONIC_VERIFICATION.json` record the prepublication gates. The separate
readback and actual postpublication rebuild are now recorded below.
`HARMONIC_CONSUMER_HANDOFF.md` maps the remaining actual total-degree,
closed-sector and fixed-vacuum requirements to B04 and original window 6,
using the existing Mathlib and published Fredholm restriction APIs.


CP20 was then published as `fe3b1384bb3308e73c09a433e51007c3d9841a4a`,
using `b74fc0943d1597a7ea45ca996b894b68a3b8a6b0` as the actual expected
parent. All nineteen files matched full text and Git-blob readback; seventeen
were changes and the two frozen plans/reuse notes were unchanged. Its two
downloaded Lean sources were materialized at 2026-12-05 19:24:01.914002 UTC.
`READBACK_ENERGY.json` records this separate gate. The actual reconstruction
of these downloaded sources subsequently passed, as documented below.

## Original parity representation and projection (CP18 and CP19)

The separate five-file source allowlist adds `ExteriorParity.lean`,
`ExteriorParityTransport.lean`, `ExteriorParityChecks.lean`,
`ExteriorParityProjection.lean` and `ExteriorParityProjectionChecks.lean`.
It contains four theorems, three definitions and two abbreviations, with
eight independent examples. Added after CP20, these bring the cumulative
source scope to 49 theorems and nineteen definitions or abbreviations:
68 declarations in 29 Lean source/check files.

The coordinate equivalence uses original window 6's actual parity-filtered
finite product of exterior powers and its actual induced negative-identity
action. Its isometric inclusion between Euclidean coordinate spaces maps
each original family to the same sum of its genuine homogeneous components.
The full action is induced from negative identity on the generators and
therefore fixes the degree-zero vacuum. The parity sum of the existing degree
projections is precisely the orthogonal projection onto the actual inclusion
range. No independent norm is asserted on the original algebraic finite
product, and no sign-trace or Fredholm-index producer is duplicated.

All five sources have strict exit-zero receipts. Their exact nine declarations
and eight actual-object examples are independently checked, including both
zero-dimensional parity spaces. The explicit joint consumer Lake command
completed 2684 jobs with all five sources, both original P02 dependencies,
and the separate two CP20 files actually built. Fourteen source hashes stayed
fixed; its nine parity closures and two separately counted CP20 closures
use only the standard three axioms. The twelve module-format warnings and
three earlier failing command records are retained. `PARITY_PACKET_AUDIT.md`
and `PARITY_VERIFICATION.json` give the exact source/log hashes and scope.
Immutable complete readback and the actual downloaded-source rebuild were
subsequently completed as separate gates, recorded below.

## Published parity and energy: reconstruction and remaining interfaces

The parity source commit is `7c9e53c85b32a9cd14019ade16807e8ee0967d7a`.
All 34 allowlisted files matched full text and Git blobs; the comparison
contained exactly 30 changed paths. Its five downloaded sources and the
two downloaded CP20 sources were rebuilt after only their 72 reproducible
build products were removed. The actual Lake command began at
2026-12-05 19:37:00.156562 UTC, rebuilt all seven modules, and completed
2684 jobs with exit zero in 21.828431 seconds. All fourteen tracked project
source hashes remained unchanged. The nine parity and two energy closures
were printed again with only the standard three axioms. The twelve module
format warnings, including one in our parity consumer, remain documented.

`PARITY_POST_PUBLICATION_VERIFICATION.json`,
`HARMONIC_POST_PUBLICATION_VERIFICATION.json` and
`PARITY_ENERGY_POST_PUBLICATION_AUDIT.md` preserve the distinct source
commits, download times, actual reconstruction and exact declaration counts.
The earlier verification and failure records retain their historical status.
This evidence update adds no Lean declaration; the cumulative public scope
remains 68 declarations in 29 source/check files.

The remaining analytic interfaces are documented in
`HARMONIC_QD_REUSE_AUDIT.md` and `TOEPLITZ_CONSUMER_HANDOFF.md`. They use
existing published APIs and distinguish B04's active, unpublished interfaces.
In particular, total-degree projection ranges need actual homogeneous
polynomial preimages, and the continuous-symbol Toeplitz step still needs
the actual mixed-monomial compression identity and point separation. These
are source audits and proof outlines, not new formalized theorems. The
concrete Hardy kernel, equivariant index and Theorem 1 remain open.

## Actual multiplier adjoints and grading identity (CP21 and CP22)


The new sources are LpMultiplierAdjoint.lean and ExteriorGradingProjection.lean,
with their two independent check files. They add exactly two theorems and
zero public definitions. The multiplier theorem identifies the adjoint of
Mathlib's actual Holder multiplication by an arbitrary L-infinity symbol
on L2 for every measure over a real or complex scalar field. The grading
theorem identifies the actual Hilbert orthogonal projection in blade
coordinates with the canonical exterior-algebra degree component, for
arbitrary vectors and natural degrees, including dimension zero and degrees
above the dimension.

The seven independent examples include real symbols, a genuine imaginary
constant over a one-point Dirac measure, continuous symbols under the
actual map into L-infinity, the zero-dimensional vacuum, out-of-range
degrees, and actual creation/contraction degree formulas. The two production
statements retain their frozen signatures. All elaboration repairs and
previous failed commands remain archived with their original source bytes.

All four final sources have matching strict direct-Lean exit-zero receipts.
The final explicit Lake invocation completed 3068 jobs in
5.044685 seconds with eleven project-source hashes unchanged
and exactly two native axiom queries, each containing only propext,
Classical.choice, and Quot.sound. It reported 7
existing module-format warnings and zero warnings in these four sources.
LP_GRADING_VERIFICATION.json distinguishes actual builds from cache
replays and links every strict source receipt; LP_GRADING_PACKET_AUDIT.md
records the independent review.

This source allowlist brings the cumulative total to 51 theorems and
nineteen definitions or abbreviations: 70 declarations in 33 Lean
source/check files. Full immutable readback and an actual reconstruction
of the downloaded sources are subsequent gates. The actual sphere-symbol
product integration, completed Hardy harmonic kernel, equivariant index
and global embedding theorem retain their own proof obligations.

## CP21/22 immutable readback and reconstruction

Source commit 8b64fcae5097893c918758075c4a1e99a55d1535 was published with parent/expected SHA
e19957e9f5d92c1286939be12f3b3b935d4cffa4 and force=false. All 61 files matched complete
UTF-8 and Git-blob readback, and the compare contained exactly those
61 allowlisted paths. The four downloaded Lean sources were materialized
at 2026-12-05T20:38:01.825551+00:00; only their 64 reproducible build artifacts
were removed afterwards. The subsequent actual Lake invocation started
at 2026-12-05T20:40:22.261138+00:00 and rebuilt all four modules. It completed
3068 jobs in 12.085352 seconds with exit zero, eleven unchanged
project-source hashes and exactly two public axiom closures using only
the standard three axioms. There were 7 existing format
warnings and zero warnings in these sources. The readback, cache reset
and actual compilation are separately recorded in
LP_GRADING_POST_PUBLICATION_VERIFICATION.json. This adds no declaration
to the cumulative 70 in 33 Lean source/check files.


## Theorem 1 signature audit and completed evidence readback

TARGET_SIGNATURE_AUDIT.md compares the exact pinned manuscript with the
public target at project commit 1bab1f12. It checks the threshold before
the manifold and metric, exact critical dimension, the same map in every
conclusion, and empty, disconnected and nonorientable sources. The pointwise
boundedness field of the Riemannian metric structure follows mathematically
from positive definiteness in each finite-dimensional fibre. The review
records the fixed-universe interpretation explicitly and reuses the existing
Phase 1 countability, empty-source and embedding implications.

The public entry currently imports a well-formed proposition. A proof of
that proposition still requires the actual global construction for arbitrary
inputs on a common dimension tail. This audit contributes no Lean declaration
and claims no new compilation. The cumulative public scope remains 70
declarations in 33 source/check files.

READBACK_LP_GRADING_EVIDENCE.json separately records all ten complete
files from evidence commit 1bab1f12, each matching its frozen UTF-8 content,
SHA-256 and Git blob. Its exact ten-path comparison contains no Lean source
change. The original source publication, downloaded-source reconstruction
and subsequent evidence publication remain distinct verified events.

After the completed build, the workspace reclaimed 623 reproducible files
under its own .lake/build, totaling 69,107,401 recorded file bytes. The
receipt Logs/completed-own-cache-reclamation-20261205T2050.json retains the
per-file inventory. Sources, raw verification records, shared dependencies
and other workspaces were untouched. Future builds must recreate any needed
local products; the cleanup is not a compilation result.

## Measure-preserving pullback of Holder products (CP23)

LpPullback.lean proves one naturality equation for Mathlib's actual Holder
evaluation and its actual pullback between two measure spaces. The scalar
field may be any nontrivially normed field, the three normed coefficient
spaces may differ, and the three exponents need only satisfy HolderTriple.
The statement adds no completeness, finite-measure, invertibility or
exponent-at-least-one assumption. It introduces no public definition.

The four anonymous consumers check an actual complex L2 operator equation,
a noninjective projection between finite fair-coin probability spaces,
a vector-valued product with output exponent one half, and zero measures.
Their full statements and proofs were preserved when the private fair
measure was written as the same half-weight Dirac sum, removing the
Bernoulli distribution's unused prerequisite chain. The frozen plan and
the two bounded partial builds preserve the previous representation.

The final explicit Lake gate completed 3030 jobs in
9.197455 seconds with exit zero and all four project source
hashes unchanged. Both final files have separate strict exit-zero receipts.
The actual full signature and single native axiom query were printed;
the closure contains only standard Lean axioms. The log records
7 existing warnings and zero warnings in these two
sources. LP_PULLBACK_VERIFICATION.json and LP_PULLBACK_PACKET_AUDIT.md
retain every actual attempt, the unchanged statement and the exact inputs.

B04 has published its actual all-dimension Hilbert harmonic-kernel theorem
in commit51681b9c, directly using CP20. Its concrete antipodal and matrix
symbol successors retain their original ownership.

The source allowlist now has 52 theorems and nineteen definitions or
abbreviations: 71 public declarations in 35 source/check files. This is
one additional generic theorem. LP_PULLBACK_CONSUMER_HANDOFF.md describes
B04's remaining actual sphere/Hardy identification; the derivative-order
and signed-pencil audits preserve the original owners and add no Lean
claim. The main embedding theorem remains open. Complete immutable source
readback and actual reconstruction are separate subsequent gates.

## CP23 immutable readback and reconstruction

Source commit 6045657af4aab039070d9a3a529b09b1295f27f3 has exactly 36 allowlisted file changes,
all verified by full UTF-8, SHA-256 and Git-blob readback. The two downloaded
Lean sources were materialized at 2026-12-05T21:33:39.677813+00:00; only their 32
reproducible build artifacts were removed afterwards. The actual invocation
started at 2026-12-05T21:41:50.827222+00:00 and freshly built both modules. It completed
3030 jobs in 10.601168 seconds with exit zero and all four project
source hashes unchanged. The actual full type and the sole public axiom
closure were printed; the closure has only propext, Classical.choice and
Quot.sound. There were 7 existing warnings and none in these
two sources. The separate readback, reset and actual compilation receipts
are bound in LP_PULLBACK_POST_PUBLICATION_VERIFICATION.json. This adds no
declaration to the 71 already published. The main theorem remains open.

## Joint import of all published declarations

PublishedChecks.lean imports all 35 previously published source and check
files into one Lean environment, then queries the exact same 71 public
declarations. The source is only 35 imports and 71 fully qualified axiom
queries, with no new definition, theorem, instance, alias or option.
Its purpose is to detect integration failures such as the actual generated
instance-name collision reported and repaired by B01. The original phase,
35-file source inventory and 71-name plan were published in c07e47bc.

The final joint Lake command completed 3114 jobs with exit zero
in 4.846155 seconds and actually built the observer. A new
direct Lean process then executed all 71 native queries in
2.463481 seconds with exit zero. Each exact name and axiom
set agrees with the seven historical raw logs: kernelProjection and
kernelProjection_apply use propext and Quot.sound; the other 69 declarations
also use Classical.choice. There are no custom axioms or unproved admission
tokens in the 35 published inputs. All 47 project source hashes and all
control hashes remain unchanged. The observer and direct process have no
warnings; Lake records 12 existing module-format warnings. The direct
command used the default warning policy, without disabling a linter.

Four preceding bounded attempts ended with actual exit124 while rebuilding
dependencies. They did not execute the observer or its fresh native query.
Every raw log, source snapshot and receipt remains archived. These failures
are distinct from the final successful joint environment.
PUBLISHED_IMPORT_VERIFICATION.json binds these records, and
PUBLISHED_IMPORT_AUDIT.md independently checks the complete name-to-axiom
mapping. Observer publication adds one file and zero mathematical declarations:
the public scope remains 71 declarations, now in 36 source/check/observer
files. Immutable observer readback and downloaded-source reconstruction
are separate subsequent gates.

ANCILLARY_SPECIALIZATION_AUDIT.md checks the passage from a numerical
specialization to actual fixed ancillary fibers. Its explicit counterexamples
reject invalid quantifier shortcuts; the named-template producers remain
with original window4. The earlier global-phase and stalled-square audits
have the same read-only scope. These documents do not supply the missing
global embedding proof. The public root still defines its target proposition.

## Published observer readback and reconstruction

Source commit 925ca9762631c14ca6eb936233e78ce8e28c92b0 was published with expected parent
326829d73ea80eb19e0baf931c9a082f7bb817b5 and force=false. All 34 files matched immutable full UTF-8,
SHA-256 and Git-blob readback; the comparison contains exactly those paths.
The downloaded observer was materialized at 2026-12-05T21:59:46.444151+00:00.
Only its eight ordinary Lean build artifacts were cleared, retaining the
previously validated dependencies. The actual postpublication Lake command
started at 2026-12-05T22:00:21.087611+00:00, freshly built the observer and completed
3114 jobs in 4.748838s with exit0. Its own71 axiom
queries matched the exact historical mapping. A fresh direct Lean process
at 2026-12-05T22:00:25.838672+00:00 returned0 in 2.121154s and
reproduced the same71 reports. Both commands kept all47 project inputs and
the controls unchanged. Lake retained12 existing warnings; the observer
and direct invocation had none. Their actual default warning policy was
preserved. This verifies the published observation entry and adds no
mathematical declaration. The embedding theorem remains open.

## Endpoint handoffs and remaining actual-history inputs

SAME_SEQUENCE_ENDPOINT_AUDIT.md checks the final manuscript argument on one
history of physical increments, including fixed-chart residual constants,
all derivative orders, and the two separate height budgets. Its examples
show why amplitude decay alone does not bound a changing residual constant
and why derivative control alone does not preserve separation of components.
They refute only the omitted-hypothesis shortcuts, not the manuscript.

ENDPOINT_REUSE_HANDOFF.md identifies the already published terminal theorems
for the same physical series, metric and projected height. It records the
actual source blobs and pinned external dependencies. The genuine upstream
obligation is to construct legal operations and their simultaneous estimates
for that same history. Original windows8,9,10 keep these nodes; no duplicate
endpoint or mathematical declaration is added. The postpublication audit
independently checks both documents alongside the actual observer rebuild.

## Toeplitz parity/index handoff and one-line diagnostic

TOEPLITZ_PARITY_INDEX_HANDOFF.md and TOEPLITZ_INDEX_REUSE_HANDOFF.md
identify the even-to-odd Fredholm restriction carrying the fixed vacuum
index, and distinguish it from the full self-adjoint Dirac operator. The
actual two compressed symbols share one Hardy factor. Their arrows and
actions need the same tensor permutations and parity inclusions before
applying the published finite-tensor trace and composition formulas.
The source inventory fixes the public and owner-working statuses at
d2dffa22 and cb125d40; later owner work does not change that dated snapshot.
TOEPLITZ_HANDOFF_AUDIT.md independently checks the mathematics, 19 public
source blobs, the working-source records and the diagnostic described below.

B04's fifth amplified-comparison attempt failed in a generic map_sub
instance inference. A scratch copy of that exact source changed only this
proof step to LinearIsometryEquiv.map_sub and appended one native query.
The strict direct-Lean diagnostic ran on 5 December 2026 at22:16:52.214889
UTC, exited0 in19.809215s, and printed only the standard three axioms.
All42 owner project sources,41 imported project objects and3 controls
were unchanged. No owner source or object was written. The copied source
and runner are archived as text under Logs/Diagnostics/ampd_map_sub_01.
Issue7446555484 gives the repair to B04 for its own integration and gates;
this scratch diagnostic is not a B04 release. No B03 mathematical node,
Lean module or declaration is added. The inventory remains71 declarations
and36 producer/consumer/observer files. The unconditional main theorem
is still open, and the original three agents continue the upstream review.

## Fixed-energy path fiber and finite angular approximation

FIXED_ENERGY_PATH_FIBER_AUDIT.md keeps the initial good coefficient tuple
variable while fixing the enlarged terminal point. The corresponding
homotopy fiber uses exactly the available n-connectivity over the
(n+1)-dimensional slow base. The actual held kernel remains the same
through the simultaneous all-angle condition, smoothing and radial
normalization. The positive lower bound applies to the compression's
adjoint on unit target vectors. FIXED_ENERGY_REUSE_HANDOFF.md records
twelve fixed public source blobs and distinguishes two working B05
floor files from public artifacts at7feced08. Existing smooth convex
section gluing can approximate an already elected continuous section;
it does not construct the nonconvex path-fiber election.

FIXED_ENERGY_FOURIER_HANDOFF.md implements the paper's uniform Fourier
approximation by finite angular samples in one actual Hom bundle. Scalar
Fourier density gives a common finite frequency box, smooth slow
coefficients including at the pulse boundary, and the required adjoint
floor on the same moving kernels. A nonnegative discrete Fejer grid
gives an alternative with exact unit weight and a uniform tail estimate.
FIXED_ENERGY_HANDOFF_AUDIT.md independently checks these calculations,
the reuse scope, and all15 files of the prior Toeplitz handoff readback.

These are mathematical and reuse handoffs, with no new Lean module,
declaration, claimed node or compiler run. The published inventory
remains71 declarations and36 producer, consumer and observer files.
Original Stress keeps the geometric comparison, all-mark election and
Fourier endpoint, and B05 keeps its floor interfaces. The unconditional
main theorem remains open. Work continues with the same three agents.

## Normalized cubature and actual integer carrier handoffs

NORMALIZED_CUBATURE_CONDITIONING_AUDIT.md records the fixed normalized
probability law, rectangular moment right inverse and one positive
weight rule for every tuple in the product of strata. Physical angle
contraction is performed afterwards; its inverse conditioning cannot
be priced as though those coordinates remained normalized. The
precision P is fixed before h is reduced, and the raw draws, rather
than the jointly computed weights, define the local-lemma events.

NORMALIZED_CUBATURE_REUSE_HANDOFF.md identifies an existing stronger
route through globalEmbedding's genuine exponential-moment inverse.
The actual centered nonconstant moments must first have a strictly
positive witness in every nonzero direction. The imported stability
and smooth-inverse theorems then give a common smooth weight function
on the allowed tuples, normalized to total mass one. The independent
NORMALIZED_CUBATURE_HANDOFF_AUDIT.md checks the mathematics and native
evidence. Lake built six missing pinned dependency modules and
completed2622 jobs in16.447294s with21 existing compatibility warnings.
The final strict native probe exited0 in2.923588s: eight full signatures,
six reports containing only the three standard axioms, and zero
warnings. The controller's first path error and the native attempt's
unsupported printing options remain archived with their original
probes; neither failed attempt is reported as a pass.

INTEGER_CARRIER_PHASE_AVERAGE_AUDIT.md and its independent
INTEGER_CARRIER_PHASE_HANDOFF_REVIEW.md retain the actual signed
integer labels of every nonzero carrier. Fifth/third-root averaging
extracts zero exactly through weight four, while the fine labels+2
and-1 coincide on third roots. Combining those carriers would put
an unbounded fast oscillation in the slow envelope. The old neutral
demand is invariant under all auxiliary unit phases; the same fine
fit and the same successful samples at both widths can remain fixed.

Original Correction retains its Q02 and Q04 construction. These
handoffs and text-only native records add no project Lean module,
B03 mathematical declaration or claim. The public inventory remains
71 declarations and36 producer/consumer/observer files. The actual
embedding theorem remains open, and the same three agents continue.

## Full determinant, Schur jet and raw-label election

FULL_DETERMINANT_SCHUR_JET_AUDIT.md keeps one actual determinant frame
through the angular second derivative and the radial polynomial.
At an ordinary double, a complementary determinant floor and a
bounded right inverse for the Schur derivative give a positive
Hessian witness; a common frame bound transfers it to the quadratic
coefficient norm. The five-dimensional pencil example separates
the rational Schur determinant from the full homogeneous determinant
on a radial rectangle. It is not asserted to realize physical
stress data. SCHUR_JET_REUSE_HANDOFF.md identifies B01's actual
Schur derivative and normalization interfaces and B07's positive
multiplier theorem. FULL_DETERMINANT_SCHUR_JET_REVIEW.md independently
checks the calculation and the public source interfaces. Original
SignedPencils P05.02.a and Correction Q02.04 retain the physical
two-jet, coefficient and event identifications.

RAW_LABEL_LOCAL_LEMMA_AUDIT.md requires each bad event to be
independent of the joint avoidance of all its nonneighbors.
Raw-coordinate product blocks supply that property; pairwise
event independence does not. The finite-event induction, measurable
rational exclusions, cluster count and late scale condition are
recorded, with the actual one-sample construction left to Q02.05.
RAW_LABEL_LOCAL_LEMMA_REVIEW.md independently checks this contract
and the preceding 29-file correction handoff readback.

A scratch Lean diagnostic proves three incidence facts for the
eight lines through the origin in the 49-point plane over F7:
each line has seven points, distinct lines meet at one point, and
their union is the entire plane. Uniform-probability values are
mathematical consequences, not additional native probability
theorems. The first run failed at the recursion-depth limit and
its recovered sorryAx output remains archived as a failed gate.
A local maxRecDepth4096 on the last proof is the only source
change. The corrected strict run exited0 in2.430201s with zero
warnings; all three native reports contain only the standard
three axioms, and all57 tracked inputs remain unchanged.

This packet adds zero project Lean modules, public B03 producer
declarations or claimed nodes. Its three diagnostic proof terms
are archived as text. The project inventory remains71 declarations
and36 source/check/observer files. The actual embedding theorem
remains open, and work continues with the same three agents.

## Generic finite local lemma and the strict exponential criterion

FiniteLocalLemma.lean proves CP24 on an actual probability measure.
For a finite index set S, measurable events have mass at most
x(1-x)^D, designated neighborhoods have at most D indices, and
each event factors against the joint avoidance of every permitted
nonneighbor block. Then the actual avoidance mass is at least
(1-x)^|S|. All individual hypotheses are restricted to S; the
ambient index type need not be finite. The proof multiplies
insertion bounds on proper finite subsets and never divides by
a conditioning probability. Empty S, D=0 and x=0 are included.

FiniteLocalLemmaExp.lean proves CP25 using the same law and events.
The manuscript's strict condition exp(1)*p*(D+1)<1 implies the
explicit lower bound exp(-|S|/(D+1)). The single parameter choice
x=1-exp(-1/(D+1)) works for every natural D. No sign assumption
on p or preselected successful point is added. The independent
reader extracts a point directly from this positive actual mass.

The two independent readers contain five anonymous applications.
The CP24 test uses the uniform law on Fin4 x Fin4: one event
reads the first coordinate and two identical events read the
second. The latter two are neighbors of one another; together
they are independent of the first event. Actual joint counting
gives3/16=(1/4)(3/4), and the true avoidance9/16 exceeds the
derived1/8. The CP25 test uses two identical singleton events on
Fin8, checks exp(1)/4<1 using an existing exponential bound,
and independently computes avoidance7/8. Empty families and
the extraction of the same actual sample are also checked.

Both producer sources passed strict compilation on their first
attempts. Fresh native queries print the exact registered heads
and only propext, Classical.choice and Quot.sound. The CP24
reader's first Lake build had one redundant-simpa lint; one
line of proof was repaired and the strict reader then passed.
The first CP25 Lake gate failed in two reader proof steps:
a natural-one/real-one conversion and a constant intersection
identity. The exact failed source, complete output and receipt,
including its root bad-import messages, remain archived. Only
those two reader proof steps changed. The corrected strict
reader and final root build pass without modifying root,
dependency or owner sources. Final Lake gates complete2712
and2713 jobs, each retaining seven existing module-format
warnings; all six strict producer/query/reader stages have
zero warnings. All tracked input hashes are stable per stage.

The packet adds two public theorems and four source/check
files, bringing the published auxiliary inventory to73
declarations and40 files once this release is committed.
The earlier71-name PublishedChecks observer and all prior
receipts remain unchanged. The preclaim scope/reuse notes,
two frozen plans, actual ten-stage records and independent
reviews are retained. This is a generic input to original
Correction Q02.05. Its physical laws, events, geometric
counts, scale limits and one tuple at both widths remain
with that owner. The full embedding theorem is still open.

## Finite actual nodes from a centered probability law

PositiveMeanFiniteSupport.lean proves CP26. For a continuous,
integrable, zero-mean vector map on an open-positive probability
space with full finite-dimensional real span, it produces one
finite nonempty set of actual sample points whose evaluations
have a strictly positive inner product in every nonzero direction.
The proof uses the original law in both integrals. It derives a
positive reading from open positivity, covers the compact unit
sphere by the resulting open hemispheres, and inserts an actual
probability sample to retain nonemptiness in dimension zero.
No finite sample family, sign choice, Borel/compact source
condition or nontrivial target condition is an extra premise.

The three anonymous consumers compute the real Boolean law
with outputs-1,+1 and force both original points into the same
returned set; check a zero-dimensional target; and pass the
returned subtype directly to the existing positive-span stability
theorem. The original probability law, nonconstant polynomial
moment model, smooth positive weight family and election remain
Correction Q02.02's concrete obligations. The two static reuse
notes explain the open-ball subtype and a polynomial identity
proof of full span without claiming those owner models are
implemented. The constant mass row is kept separate.

The producer passed strict compilation on its first attempt.
A fresh strict import prints the exact registered public head
and only the conventional three axioms. The first Lake build
failed in the reader's singleton probability proof because
normalization rewrote the Boolean universe before the uniform
law formula. The one local proof edit applies that formula
first. All example propositions, the law and the producer are
unchanged. The failed source and all root import diagnostics
remain archived. The corrected reader passes strict checking;
the final Lake build completes3030 jobs. The three strict
stages have zero warnings. Each Lake log retains11 existing
module-format warnings plus4 from the new ordinary reader's
direct Mathlib imports while consuming the legacy dependency.
The five actual stages are four passes and one preserved failure.
This source release adds1 public theorem and2 files, so the
auxiliary published inventory becomes74 declarations and42
producer/check/observer files when committed.

## Postpublication checks of the finite local lemma pair

The preceding82-file source release is commit840273db0a38a5a8555462d01ed97ef893b70495.
All82 immutable files were read back and independently verified.
Only the64 derived artifacts for its four new source names were
removed. Both downloaded source pairs were then actually rebuilt
in2712- and2713-job Lake gates, exit0, each with7 existing warnings.
Each real reader printed the standard axiom closure. A combined
fresh strict query printed both full types and both closures in
1.580 seconds, exit0, with no warnings and64 stable inputs.
Its original controller returned2 because the parser expected
bare axiom names while pp.universes printed Classical.choice.{u}
and Quot.sound.{u}. That receipt and raw output remain unchanged.
An independently reviewed static revalidation accepts exactly
the three literal tokens actually printed. It runs no new Lean
process and does not turn the original controller exit into0.
All four query input objects equal the actual rebuild outputs.
The historical71-name observer remains unchanged; these records
are not presented as a new joint74-name observation. Theorem1
still needs its geometric, probabilistic and iterative assembly.

## Joint avoidance from independent coordinates and finite incidence

FiniteLocalLemmaIncidence.lean proves CP27. Every active event is
measurable for the join of its finite raw-coordinate sigma-algebras.
The coordinates are jointly independent under the incoming probability
law. An active event uses at most k coordinates; each used coordinate
has a menu containing that event and at most c other labels. Erasing
the event and taking the union of its menus gives a graph of degree
at most k*c. The whole coordinate union of any nonneighbor subfamily
is disjoint from the event's own support. Existing Mathlib independence
of joined sigma-algebras therefore supplies the joint avoidance
identity for the same graph and law. CP25 then gives the actual
probability lower bound exp(-|S|/(k*c+1)) when exp(1)*p*(k*c+1)<1.
Menus may include inactive labels, and the event/coordinate types
need not be finite. Empty event families and zero incidence parameters
use the same statement. No successful sample is a premise.

The three anonymous consumers use the actual uniform law on two
eight-sided coordinates. The main example has three events, of which
the last two coincide. It proves avoidance49/64, the CP27 lower bound
exp(-3/2), and the failure of independence between the repeated pair.
The remaining examples keep an inactive label in a menu and use an
empty active family with k=c=0 and p=-1. All three statements and
their proof tails remain unchanged from the first attempted reader.

The producer passed its first strict gate in2.435 seconds. The first
Lake gate failed at the private reader's class reducibility, ambient
measurable-space inference, joined-sigma-algebra inference and a
finite-product API. Four precise private edits repair those issues;
no linter is disabled. The initial source, three error-recovery
warnings and root bad-import diagnostics remain archived. A fresh
producer query and the corrected strict reader pass with zero
warnings. The final Lake gate actually builds the reader and completes
2745 jobs in7.456 seconds, retaining only7 existing module-format
notices. Five actual stages comprise four passes and one preserved
failure. Four native public-name axiom reports occur, three in accepted
gates; every report lists only propext, Classical.choice and Quot.sound.
The fresh query displays the outer type and all universes. The exact
registered source header checks the local MeasurableSet instance,
which normal pretty-printing hides; the mandatory postdownload query
will print implicit arguments explicitly. No further build result is
claimed here. After publication this adds1 theorem and2 source files,
bringing the auxiliary inventory to75 declarations and44 source,
check or observer files. The historical71-name observer is unchanged.

The application note records why the actual graph degree D can be
better than k*c at a fixed scale. Four independent modulo-eight
coordinates and two copies of their zero-sum event give D=1,k*c=4,
p=1/8: exp(1)/4<1 but5*exp(1)/8>1. If the manuscript supplies the
actual graph and its joint independence, CP25 can use D directly.
If p(h)*(B(h)+1) tends to zero, k<=4 and c=ceil(B(h)), then
k*c+1<=5*(B(h)+1), so a sufficiently small scale pays this constant.
The concrete laws, events, geometric counts, marginal estimates and
one tuple for both widths remain the original Correction owner's work.

## Actual postdownload verification of the centered-law finite nodes

The preceding CP26 release d52b9da6b0cb18e1cc7b33037e49c04adf385997
has70 immutable files read back and independently verified. Its first
cache-reset helper mistakenly expected32 artifacts; the ordinary
reader has8 and the module producer16, totaling24. That helper
returned1 before deleting anything. The caller then mistakenly ran
attempt06, a successful cached replay. Both errors and the complete
output are preserved; attempt06 is excluded from source-rebuild and
fresh-query evidence. A corrected exact24-path whitelist removed
only those two names' derived artifacts. Attempt07 then actually
rebuilt both downloaded files,3030 jobs in19.645 seconds, exit0.
Attempt08 freshly queried the complete public type and standard
axioms in2.733 seconds, exit0 and zero warnings. Both queried objects
match the actual rebuild outputs. These22 postpublication artifacts,
their verification record and the70-file readback are included here.
The full prescribed-metric embedding theorem remains open.
