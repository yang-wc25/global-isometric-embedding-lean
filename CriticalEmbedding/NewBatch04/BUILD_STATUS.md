# Core verification status

## Checked scope

The initial core has eleven production/check modules, plus `All.lean` and
`Axioms.lean`. All 88 public handwritten definitions and theorems are enumerated
in `AXIOM_TARGETS.json`. Independent source extraction matched that list exactly.
Eight private helpers are covered transitively by the exported declarations.
The source scan found no `sorry`, `admit`, custom axiom, or opaque declaration
in this core; the actual kernel axiom trace is the decisive check.

## Runtime and actual commands

- Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Existing globalEmbedding export `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.
- Each of the eleven sources was actually compiled with
  `lean -j 1 -DwarningAsError=true` or `lake env lean` with the same flags.
  Source-hash-matched receipts are listed in `CORE_MANIFEST.json`.
- `lake build CriticalEmbedding.NewBatch04.All` exited 0 with 2525 jobs
  (`logs/packet-build02.log`). This includes the final H5 audit source.
- `lake env lean -j 1 -DwarningAsError=true .../Axioms.lean` exited 0.
  Its full raw output has exactly 88 target results, each using a subset of
  `{propext, Classical.choice, Quot.sound}` (`logs/axioms-core02.log`).
- The actual default `lake build` exited 0, 2608 jobs
  (`logs/default-build01.log`). Existing imported sources replay module-style
  warnings; those are not warnings in this new core.
- After main advanced to `6625cb0f0b998ada37c46741b9f28c1e6d3fa75f`, the root
  configuration and target blobs were checked unchanged and the actual combined
  `lake build CriticalEmbedding.NewBatch04.All CriticalEmbedding` exited 0
  (`logs/core-parent6625-build.log`).

The default target only imports the definition of the target proposition. None
of these commands proves the main global embedding theorem. This isolated
contribution is not represented as a compilation of all other owners' modules.

Earlier failed source attempts and explicitly interrupted attempts remain in
the archived core logs. A failed or interrupted command is never included among
the final successful source-hash-matched checks. All compiler invocations use
a shared voluntary lock; there is no scheduled job or automatic wake-up.

## Current proof boundary

Proved: actual coefficient Hilbert shifts/adjoints; finite-rank diagonal
approximation; compact Hardy commutators; constant/one-variable checks; exact
sphere relation; word identities; finite rectangular block multiplication and
compact errors; pointwise symbol multiplication order and sphere/disk audits.

The separate later packets now also prove the actual sphere-L² unitary,
continuous-symbol Toeplitz compression and its norm bound, the bounded
complete Koszul Hilbert differential and adjoint, and its compact Dirac
square error and, in the sixth packet below, the exact actual harmonic kernel.
Open: equivariant index and bundle obstruction;
the real-pencil geometric producer; and the global construction of the
same smooth isometric embedding in exact critical dimension. Theorem 1
is not proved. No fatal mathematical contradiction has been established.

The H5 adapter/finite-polynomial consumers and K1/K2 sources are separate
continuing work, outside this core's claimed 88-target verification scope.
Their graph and published-dependency boundary are explicit in
`DEPENDENCIES.md` and `KOSZUL_PLAN.md`.

## Separate continuation and post-publication evidence

The original eleven-source core was fully read back at immutable commit
1042c1f19e1c587b5d97c02a60f9ed671a4fe02f, then actually rebuilt in an isolated
snapshot with its root entry. That combined build and a fresh strict
88-target axiom process exited 0. The 797 snapshot files still match their
original Git blobs; see READBACK_CORE.json and the two post-core receipts.

Six additional sources now have actual strict hash-matched receipts, a
successful combined Lake target (2566 jobs), and 66 exact public-declaration
axiom results. CONTINUATION_MANIFEST.json enumerates the sources and checks.
This does not change the first core's 88-target scope or the open status
of the global main theorem. Plans and unmerged proofs for later leaves
remain separate.

## Third packet and second immutable reproduction

The six-source `BridgeAll` target actually exited 0 on 2026-12-05 at
18:31:42 UTC. Its fresh strict `BridgeAxioms` process exited 0 at
18:31:44 UTC with exactly the 37 listed public names and only standard
Lean axioms. The command import-closure hashes agree before and after
both commands. See `logs/bridge-build01` and `logs/bridge-axioms01`.
The six earlier strict source receipts and independent source/list audit
are retained in `BRIDGE_MANIFEST.json` and `BRIDGE_INDEPENDENT_AUDIT.md`.

The second commit `503412ca3a8185d22246ae2d2cffee9ab0a7abe5` was reproduced
from 823 verified parent source/configuration files and all 160 cumulative
published B04 files in a new snapshot with no local build artifacts.
The actual core + continuation + root Lake build exited 0 after 61.095s
at 18:31:28 UTC. A fresh strict query process checked all 154 prior public
names, exactly and with standard axioms only, at 18:31:32 UTC. All 983
published snapshot files still have their expected SHA-256 and Git blobs.
The additional audit input contains only imports and `#print axioms`
queries and is explicitly recorded as a new validation input, not as an
original file from that commit. The build and query raw logs and receipts
are `logs/post-continuation-{build,axioms}`; full integrity details are
in `READBACK_CONTINUATION.json`. Queue time is recorded separately.

M2, M3 and K5 production sources are excluded from this six-source packet
and must pass their own complete gates. The main theorem remains open.

## Fourth packet and third immutable reproduction

M2/M3/K5 now has its own successful gates. The seven producer sources
contribute 21 + 12 + 15 = 48 public declarations. Every source has an
actual zero-exit strict receipt, and the three native audits match the
exact source-order target lists. The aggregate SphereKoszulAll Lake build
completed 3174 jobs with exit 0 in 8.708 seconds, followed by a fresh
strict SphereKoszulAxioms process with exactly 48/48 expected names,
each with the standard three axioms, exit 0 in 2.270 seconds. Both
commands completed on 2026-12-05 at 19:06 UTC. Their 21/22 import inputs
are hash-identical before, after and at independent review. See
SPHERE_KOSZUL_MANIFEST.json and logs/sphere-koszul-{build01,axioms01}.
The later K6 first-attempt failure in the same finite wrapper is separate;
it neither changes those two actual successful commands nor belongs to
this package.

The third published commit 0a9f473ff233d8252602e940b5ceeca2d47ff7d8 was
reproduced from 906 verified parent source/configuration files and 241
cumulative B04 files in an initially empty-build snapshot. The actual
core + continuation + bridge + root build completed 3005 jobs with exit
0 in 69.494 seconds at 18:52:57 UTC. A new strict query for precisely
191 cumulative declarations exited 0 at 18:53:00 UTC with only standard
axioms. The 1147 snapshot files retain both their original SHA-256 and
Git blobs. READBACK_BRIDGE.json, the post-bridge receipts, and
POST_BRIDGE_INDEPENDENT_AUDIT.md record the evidence. The query source
is explicitly a validation addition, not falsely labelled an original
file of that publication.

M4 and K6 implementations are separate ongoing work. The exact Dirac
compact error, actual harmonic kernel, parity/index/bundle obstruction,
real-pencil theorem and global geometric chain remain open. No main
theorem or fatal counterexample is claimed.

## Fifth packet and fourth immutable reproduction

All eight M4/M5/K6 source files have actual hash-matched strict receipts.
Their independent native groups contain 17, 10, 2 and 1 exact names.
The joint ToeplitzKoszulAll plus root Lake invocation completed 3244 jobs
in 4.094 seconds with exit 0 at 20:03:49 UTC on 2026-12-05. The separate
strict native query completed in 2.399 seconds with exit 0 at 20:03:51 UTC;
all 30 expected declarations have exactly the three standard axioms.
The two commands tracked 39 and 38 project sources respectively, unchanged
before and after. Raw logs, failed attempts and machine receipts remain
under logs, with the exact producer manifest and independent audit in
TOEPLITZ_KOSZUL_MANIFEST.json and TOEPLITZ_KOSZUL_INDEPENDENT_AUDIT.md.

K6b's theorem alone uses local maxRecDepth=2048 for elaboration. The
actual statement, warning-as-error checks, immutable CP16 reuse and native
axiom trace are unchanged in strength. Its four preceding failed attempts
are preserved and not counted as successful verification.

The fixed fourth commit c84f8c4112ddd864677eb3af7bdbe5b2c76f29e3 was
reproduced from 992 foreign and 324 cumulative B04 files. Starting with
an empty local build, the actual cumulative build completed 3244 jobs,
exit 0, in 96.662 seconds. Its additional query initially failed only
because a module-style wrapper imported legacy ContinuationAll. The
corrected plain-import wrapper then checked all 239 ordered public names,
exit 0 in 3.331 seconds, using only standard axioms. The two query inputs
and raw failures remain explicitly distinguished; no original published
source changed. The full 1316-file inventory still matches both hashes.
READBACK_SPHERE_KOSZUL.json and its independent audit record these results.

At the fifth packet, the actual harmonic kernel, continuous Toeplitz compact-
error extension, parity/index, real-pencil assembly and exact global Theorem 1
were still open. K7 implementations are not part of that fifth 30-name scope;
their later verified kernel result is recorded below.

## Sixth packet and fifth immutable reproduction

Seven new sources contain exactly twenty public declarations. Every source
has a successful strict warning-as-error receipt and an exact native query.
The aggregate HarmonicDensityAll plus root build completed 3239 jobs, exit 0,
in 7.366505 seconds at 20:38:24 UTC on 2026-12-05. A separate fresh query
checked all twenty names, exit 0 in 2.428271 seconds, each with exactly the
three standard axioms. The build and query have 37 and 36 unchanged project
source inputs respectively. HARMONIC_DENSITY_MANIFEST.json lists the seven
source hashes, individual checks, and complete combined command receipts.

The final kernel signature quantifies only over natural m and equates the
actual Dirac kernel with the span of the actual norm-one vacuum. Its proof
includes dimension zero, produces its own positive-degree coefficient
vanishing, and uses the immutable CP20 generic theorem without duplicating
it. The independent audits check the energy sign, conjugation convention,
coordinate identity, and absence of additional logical premises. M6a's
star-algebra density likewise includes dimension zero. K7f's missing-object
and rewrite failures, and the earlier K7b/d/e failures, remain preserved.

The fifth publication 50c28530118568bcde126f9ff333e96c4bf8db12 was reproduced
from all 1503 fixed files, initially without local build artifacts. The
actual cumulative build completed 3260 jobs, exit 0, in 125.527633 seconds;
the fresh 269-name query exited 0 in 3.023210 seconds. All SHA-256 and Git
blob checks match. READBACK_TOEPLITZ_KOSZUL.json and its independent audit
preserve this evidence, including the separate historical parent-build exit
0 and controller decision-timeout exit 124 from publication.

At the sixth packet, the later coordinate-word, normal-symbol, exterior-parity
and continuous compact-error sources were excluded from its twenty-name scope.
The seventh packet below verifies those separate declarations. The equivariant
index, real-pencil theorem and global Theorem 1 remain open.

## Seventh combined packet and sixth immutable reproduction

ContinuousParityAll and its fresh plain-import native query completed on 2026-12-05 at 21:23:13 and 21:23:17 UTC: actual 3203-job Lake build, exit 0 in 8.550757 seconds; exact 32-name native query, exit 0 in 3.666434 seconds. The 46 and 47 project-input closures are unchanged. All 32 outputs list exactly propext, Classical.choice and Quot.sound. The eight strict source gates, individual Lake/native results and preserved failures are bound in CONTINUOUS_PARITY_MANIFEST.json. Legacy module-migration guidance remains in Lake output; no warning is removed from the recorded logs.

The sixth immutable commit 51681b9c78719bddd0a582f88438f776152a0541 passed its real empty-build reproduction: 3269 jobs/157.949776 seconds/exit 0 and fresh 289-name query/4.097980 seconds/exit 0. All 1733 downloaded fixed files retain both hashes. The separate final publication controller exited 0/released, while its actual history [124,1,0,0,124,0] is preserved. These checks and the independent audit are recorded in READBACK_HARMONIC_DENSITY.json and POST_HARMONIC_DENSITY_INDEPENDENT_AUDIT.md.

This packet closes the actual scalar continuous Toeplitz compactness edge and constructs both actual coefficient-Hilbert involutions. Its 32 declarations bring the verified cumulative count to 321. At the seventh packet, actual sphere-antipodal restriction, continuous rectangular-matrix specialization, equivariant index, real-pencil geometry and the exact global theorem were separate successor scopes; no result is assumed merely because its plan exists.

## Eighth joint packet and seventh immutable reproduction

Four actual sources and twelve exact public names now pass their individual strict, Lake and native gates and the joint plain-import validation. The 3176-job combined build exited 0 in 13.032164 seconds at 21:41:47 UTC on 2026-12-05, tracking 41 unchanged project sources. The fresh query exited 0 in 2.921223 seconds at 21:41:50 UTC, with 42 unchanged inputs and twelve exact standard-three-axiom results. Its raw output and all earlier failures are recorded in ANTIPODAL_MATRIX_MANIFEST.json and the independent audits.

The fixed seventh commit f7259096ee141996594fd06b59638a3c67a1639f was actually rebuilt from an initially absent build directory: 3280 jobs/213.782719 seconds/exit 0, followed by 321 exact native queries/3.548603 seconds/exit 0. Its 1899 fixed files and both command input closures match before/after hashes. The independent finite 360-second runner remained unchanged and completed without timeout. READBACK_CONTINUOUS_PARITY.json records the actual results; the separate previously cached parent gate is not called a cold build.

A10a/b's actual antipodal restriction and M7a/b's continuous matrix specialization are therefore proved in this scope. A10c, K10 and M8 remain excluded from these twelve declarations and have separate plans and checks. Their further completion does not itself establish the original global theorem.
