# First B01 packet: executed verification

This packet proves the isolated original-quadratic test on actual ordinary Schur patches. It does not prove Theorem 1. The unchanged public entry is a definition of the requested proposition and has not acquired an embedding witness.

## Successful commands

All commands used the existing Lean 4.35.0 compiler, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and the unchanged pinned `lake-manifest.json`. The exact absolute executable, environment, source SHA256/Git blob hashes, UTC start, elapsed time, exit code and raw output are retained in the named receipts. Shared-lock waiting time is included in elapsed times.

| Verification | Actual result | Evidence |
|---|---|---|
| Independent strict source build from a new object directory, without reading preexisting B01 objects | All 16 proof sources and Checks, 17/17 exit 0; source bytes unchanged | `Logs/audit-final/receipt.json`, per-source raw logs |
| Every exported declaration, plus the concrete rank-one boundary example | 50/50 actual `#check @...` and `#print axioms`; each closure contains only `propext`, `Classical.choice`, `Quot.sound` | `Checks.lean`, `Logs/audit-final/Checks.log` |
| `lake build CriticalEmbedding.NewBatch01.All CriticalEmbedding.NewBatch01.Checks` | Exit 0, 2588 jobs | `Logs/lake-first-packet/packet.log` |
| `lake build` | Exit 0, 2608 jobs | `Logs/lake-first-packet/default.log` |
| `lake env lean -j1 -DwarningAsError=true CriticalEmbedding.lean` | Exit 0, independent public-entry compilation | `Logs/lake-first-packet/public-entry.log` |

The first explicit packet build and independent audit query all implemented declarations, rather than relying on the default root's target definition. The default build records preexisting module-system import advisories in `Foundations/Target.lean`; that owner’s file was not changed. The independent strict public-entry command itself exited 0 without output.

## Exact scope and preserved attempts

Only the 16 proof imports in `All.lean`, `All.lean` itself, and `Checks.lean` are in the first packet's Lean source list. The current source contains no placeholder proof or custom axiom. `FiniteJet`, `QuadraticUnitSphere`, `HostJetFloor` and `Continuation/` are subsequent work and are excluded from this packet. The former generic analytic-jet draft is not published; its required general producers are reused from B07.

Earlier unsuccessful elaborations and source-hash-specific checks are retained as history, not relabelled as successes. In particular the first `OrdinaryQuadratic` associated-form simplification hit the deterministic heartbeat bound; the final polarization proof passed with the default bound. A redundant early Schur-germ Lake command was interrupted during shared-resource contention. The additional standalone `Foundations/Target.lean` check queued after all three successful Lake/public-entry gates was also interrupted by this lead with exit 130 after a long shared-lock wait. Its interruption is recorded in `extra-check-interrupted.json`; it is not a fourth successful gate. No other window's process was interrupted.

## Synchronization and publication

Initial source baseline was `a862fc21c96dc7041e485a5c4f620df6d0a19391`. Before publication, additions under NewBatch08, SignedPencils, NewBatch02, NewBatch05 and NewBatch10 were synchronized from main through `fd305bfd033c7263af928a9a93cc68c01304e10d`, verifying each changed blob against the GitHub compare result. These updates did not alter B01's imported project sources, its pinned package sources, the public target, the lakefile or the manifest. All tested packet hashes remained unchanged. The final write uses a freshly checked current parent, an expected SHA and `force=false`; the resulting commit and full-file readback evidence are recorded in Issue 1 and the next work checkpoint.

The remaining actual pencil/onto derivative, signed opening, analytic host production, finite jets/material-parameter persistence, sublevel estimates, P02 and global construction remain explicit dependencies. See `DAG.md` and `Audit.md` for the exact distinction between the proved local statements and the requested endpoint.

## Subsequent continuation

The first packet's commit and complete 101-file readback are recorded in
`Logs/publication-910747cf.json`. The historical scope above is preserved.
The subsequent 14-source, 70-declaration packet has its own exact inventory,
executed results and remaining gates in [Continuation/BUILD.md](Continuation/BUILD.md).
It adds actual ordinary-host production and same-pencil consumers under the
specified transverse high-node hypotheses. This does not produce the high
node, signed physical opening, material-family uniformity or global embedding.

The continuation was published as `2a5ffede6cbd84f8ec5c9e2e9f3b40401895845a`,
with all 137 changed files fully read back and matched. The following
seven-source, twelve-declaration consumer packet has separate executed
evidence in [ActualHosts/BUILD.md](ActualHosts/BUILD.md). Its independent
checks do not change the historical first or second packet counts.

The ActualHosts packet was published as
`76851e705cadfebd76bd49e13e9984aedb412afc`, with complete 64-file readback.
Its explicit 2931-job build, default 2608-job build and fresh twelve-name
strict canonical queries all exited 0, with all 66 recorded inputs unchanged.
The eight-declaration successor has separate evidence in
[HostRefinements/BUILD.md](HostRefinements/BUILD.md). Later radial and immersed
pencil work is excluded from that successor's aggregate imports and gates.

The HostRefinements packet was published as
`f4314ecd4a9bc2d461dcf3fb2d6040f71d27ec9a` with complete 48-file readback.
Its explicit 2933-job build, default 2608-job build and fresh eight-name strict
queries all exited 0 with 68 unchanged inputs. The next four-source,
seven-name aggregate has its own evidence in
[PencilGeometry/BUILD.md](PencilGeometry/BUILD.md). Later UnitImmersion and
UnitMeasure work is not included in those seven names.

PencilGeometry was published as
`b07dac267928fd39705a253f0706a4cfd34c16da` with complete 55-file readback.
Its explicit 2940-job build, default 2608-job build and fresh seven-name
strict canonical queries all exited 0 with 75 unchanged inputs. The next
two-source, two-name scope is documented separately in
[UnitImmersion/BUILD.md](UnitImmersion/BUILD.md); later UnitMeasure and
GramFamily declarations remain outside those two names.

UnitImmersion was published as
`239525aa85eddb4a3c1dcd0d220c53b2c5295433` with complete 37-file readback.
Its explicit 2943-job build, default 2608-job build and fresh two-name strict
queries all exited 0 with 77 unchanged inputs. The next scopes have their
own evidence in [UnitMeasure/BUILD.md](UnitMeasure/BUILD.md) and
[GramFamily/BUILD.md](GramFamily/BUILD.md). Their later FamilySublevel and
ReferenceFamily consumers are kept outside those aggregates.

UnitMeasure was published as `f955d3cdaa5814fb0934e9c317f795b9ea9327d6` with complete 38-file readback. Its explicit 2965-job, default 2608-job and fresh two-name strict queries all exited 0 with 83 unchanged inputs. The eighth scope has separate author, independent and canonical evidence in [GramFamily/BUILD.md](GramFamily/BUILD.md); all three canonical gates completed with 73 unchanged inputs. FamilySublevel and ReferenceFamily are excluded from its two declarations.

GramFamily was published as `fc1d8b4a771cf46c84bb29d8101ff95bddcf4d67` with complete 34-file readback. Its explicit 2939-job/default 2608-job/fresh two-name gates all exited 0 with 73 unchanged inputs. [FamilySublevel/BUILD.md](FamilySublevel/BUILD.md) separately records the sole next declaration and its completed author, independent and canonical verification. The AH18 reference-preserving producer and AH19/AH20 consumers are not counted in that aggregate.

FamilySublevel was published as `34a18f1881a9e78410d4623d8298d5486ad86232` with complete 34-file readback. Its explicit 2940-job/default 2608-job/fresh one-name gates all exited 0 with 74 unchanged inputs. The next two-source/two-name scope records actual author, independent and canonical evidence in [ReferenceFamily/BUILD.md](ReferenceFamily/BUILD.md). The subsequent reference-sublevel and radial-immersion declarations are excluded.

ReferenceFamily was published as `a78925621a872a7cc10eb515455729c00f09db8e` with complete 38-file readback. Its explicit 2496-job/default 2608-job/fresh two-name gates all exited 0 with 10 unchanged inputs. The next one-source/one-name scope has actual author, independent and canonical evidence in [ReferenceSublevel/BUILD.md](ReferenceSublevel/BUILD.md): explicit 2954 jobs, default 2608 jobs and fresh one-name query, all exit 0 with 78 unchanged inputs. Later radial immersion, finite Gram readings, radial measure and native tangent-cometric work are excluded from this aggregate.

ReferenceSublevel was published as `dba769b24b3f0da4dfdc4e3f36ea91ba9aaad533` with complete 32-file readback. Its explicit 2954-job/default 2608-job/fresh one-name gates all exited 0 with 78 unchanged inputs. The next one-source/one-name scope has separate author, independent and canonical evidence in [RadialImmersion/BUILD.md](RadialImmersion/BUILD.md): explicit 2938 jobs, default 2608 jobs and fresh one-name query, all exit 0 with 72 unchanged inputs. Later GramCoefficients, RadialMeasure and NativeGram sources are excluded.

RadialImmersion was published as `11083a2da31f38a2bfd40eb43c0009b0eda7e1db` with complete 31-file readback. Its explicit 2938-job/default 2608-job/fresh one-name gates all exited 0 with 72 unchanged inputs. The next one-source/one-name scope is [GramCoefficients/BUILD.md](GramCoefficients/BUILD.md), with formal author attempt 05, independent source verification and canonical 2436-job/default 2608-job/fresh one-name gates all completed. Its 11 canonical inputs remain unchanged. Author attempt 04 used an earlier dependency object and is retained as history, not a release gate. Later RadialMeasure, NativeGram and further draft plans are excluded.

GramCoefficients was published as `799d5b714f471e911dccd84754a02b352d8ce600` with complete 44-file readback. Its formal author 05, independent verification and canonical 2436-job/default 2608-job/fresh one-name gates all exited 0 with 11 unchanged inputs. The next one-source/one-name [RadialMeasure/BUILD.md](RadialMeasure/BUILD.md) records author, independent and canonical success: 2960 explicit jobs, 2608 default jobs and fresh one-name query, with 78 unchanged inputs. All later native-cometric and registered successor sources remain excluded.

### AH21 joint-import repair after the thirteenth publication

The first actual AH25 combined import exposed an anonymous local-instance name collision between two individually verified leaves. The original failure is retained, and [GramCoefficients/Compatibility.md](GramCoefficients/Compatibility.md) records the minimal statement-preserving fix. Formal author 07, an independent fresh three-source combined consumer, and canonical repaired All/Checks, default and exact-query gates all exited 0. The permanent query now includes QuadraticUnitSphere. The repaired explicit build completed 2482 jobs with 12 unchanged inputs; the default completed 2608 jobs. No theorem is newly introduced by this repair. The previously prepared RadialMeasure publication is deferred until this repair has been published and the metadata is rebased; its mathematical source and all 78 inputs remain unchanged.

The statement-preserving AH21 compatibility repair was published as `8baf34cc64f130b669be3ecf58c183cb5f5efed0` with 40/40 complete content/blob readbacks and exact compare/full-tree preservation. The revised RadialMeasure packet uses that published baseline and the corresponding readback receipt. Its source and all 78 gate inputs are unchanged by the repair; AH21 is outside its dependency closure, so no optional repeat build is counted.

RadialMeasure was published as `37f3fca6e65cc383cfe8a8cfee5fc54d9669509a`
with 30/30 full content/blob readbacks, exact compare and complete-tree
preservation. The next one-source, one-name scope has separate evidence in
[NativeGram/BUILD.md](NativeGram/BUILD.md). Its current permanent joint entry
also imports ReferenceSublevel.Gram: canonical pass 02 completed 3192
explicit jobs, 2608 default jobs and a fresh strict one-name query, all
exit zero with 83 unchanged inputs. Pass-01 isolated-entry evidence stays
archived under its original scope. Later NativeSublevel, ReferenceImmersion
and RadialSublevel production sources are excluded from this publication.

NativeGram was published as `eafd718ad2232e4f1e6f3e673fba1fb820e0d83c`
with43 full content/blob readbacks and exact compare/full-tree preservation.
The next one-source, one-name scope has its own actual joint verification
in [NativeSublevel/BUILD.md](NativeSublevel/BUILD.md): explicit3193 jobs,
default2608 jobs and a fresh strict one-name query all exited zero with
84 unchanged inputs. Its original import failure, unchanged production
source, repaired dependencies and independent three-source check remain
fully recorded. ReferenceImmersion, RadialSublevel and later radial-family
sources are separate scopes and are not counted as this declaration.

NativeSublevel was published as `5f3ad6f8a66ccf00af2ca094022773e965c37192`
with30 full readbacks and exact compare/full-tree preservation. The next
one-source, one-name scope is
[ReferenceImmersion/BUILD.md](ReferenceImmersion/BUILD.md), whose actual
strict author, independent and canonical verification all succeeded.
The canonical explicit2083-job, default2608-job and fresh one-name gates
all exited zero with8 unchanged inputs. It is a same-family neighborhood
restriction; it does not select a different implicit solution branch.
The later radial sublevel and native radial sources remain separate.

ReferenceImmersion was published as `8a4c0b1a1d7ecdc28aa4786ee68487f88543194b`
with32 full readbacks and complete-tree preservation. Its first ref-update
attempt returned an internal GitHub error. Independent branch/ref reads
and a divergent commit comparison confirmed that the attempted commit
was absent from main. After exact synchronization of76 intervening B09/B03
blobs, the unchanged frozen packet was committed on the new parent and
the second ref update succeeded. The complete original response and
recovery observations are in `Logs/publication-8a4c0b1a.json`.

The next scope combines the two separately authored radial sublevel
producers in [RadialSublevel/BUILD.md](RadialSublevel/BUILD.md). Its single
canonical entry completed2968 explicit jobs,2608 default jobs and a fresh
strict two-name full-type query, all exit zero with86 unchanged inputs.
The original fixed-material transfer and its actual elected-host consumer
retain distinct source proofs and all their historical attempts. The later
material-family and native radial sources are not counted in these two.

RadialSublevel was published as `0332d60c9489f102475b156a8ea070e15a305786`
with 55 complete readbacks and exact compare/full-tree preservation.
The next one-source, one-name scope has separate author, independent
and canonical evidence in
[RadialFamilySublevel/BUILD.md](RadialFamilySublevel/BUILD.md).
Its explicit 2955-job build, default 2608-job build and fresh one-name
full-type query all exited zero with 73 unchanged inputs. The common
radial constants are proved uniform on a compact material guard using
the actual joint map. The native prescribed-metric consumer, moving
pencil and joint inverse-germ producers remain separate later scopes.

RadialFamilySublevel was published as `7feced08c68e50c63f8d924df8c46480442fe0b4`
with35 full readbacks and exact compare/full-tree preservation. Its receipt
includes both intervening foreign synchronizations and the unchanged
73-input gate evidence. The next single-source, single-name native
prescribed-metric consumer has its separate verification in
[NativeRadialSublevel/BUILD.md](NativeRadialSublevel/BUILD.md): explicit3204
jobs, default2608 jobs and a fresh strict full-type query all exited zero
with87 unchanged inputs. Its independent fresh109-source/108-prerequisite
check also succeeded. This scope preserves the previously selected family,
actual prescribed metric, angular guard and material-uniform constants.
The target Theorem1 remains open; moving-pencil, joint-inverse and joint
Schur producers are separate scopes and are not counted in this result.

NativeRadialSublevel was published as `495cbbc731b7f50b1f2a934a537663915607a289`
with31 complete immutable readbacks and exact compare/full-tree preservation.
The next one-source, one-name scope is
[MovingPencil/BUILD.md](MovingPencil/BUILD.md). Its final author source and
query, independent fresh source/query, and all three canonical gates
actually exited zero. The canonical explicit2680-job build took
44.267625473 seconds, the default2608-job build5.188543893 seconds, and
the fresh strict query3.322242647 seconds, with34 unchanged inputs.
Earlier author typeclass failures, the time-budget exit and an original
dependency's existing warning-as-error failure remain in their records;
that dependency was subsequently built under its original default policy.
No source belonging to its owner was modified. The current theorem uses
the canonical norms and no new instance. AH31, AH32 and AH33 remain
separate production scopes outside this publication.

MovingPencil was published as `071b5eebdc848d8769767dbff458191d3d1efea5`
with46 complete immutable readbacks and exact compare/full-tree preservation.
The next single-source, single-name scope is
[RadialFamilyImmersion/BUILD.md](RadialFamilyImmersion/BUILD.md). Its second
author source/query and independent fresh source/query exited zero; the
initial two function-inference errors are retained. The canonical explicit
2940-job build, default2608-job build and fresh strict full-type query
actually exited zero with74 unchanged inputs. Its direct published
producer inputs are AH16a and AH20. It introduces no finite-dimensional,
complete, Borel or nontrivial structure on the angular model. AH32, AH33
and the newly registered native guard restriction are separate scopes.

Two small cache-reclamation receipts record this window's response to the
observed shared disk shortage. Only its already-extracted compressed
download archives and verified redundant retired object files were
removed or deduplicated. Every source, log, verification graph, active
moving-pencil/Schur prefix and canonical build artifact was preserved;
other windows were untouched. Historical hardlinked object prefixes are
read-only: any future producer must use a fresh output prefix.

RadialFamilyImmersion was published as `6c92a8c6bca8fa898948870f2af19b1ed4dad5ed`
with39 complete immutable readbacks and exact full-tree preservation.
Its first ref-update call returned GitHub UNKNOWN. Two independent ref
reads and commit comparison proved that the old-parent attempt was not
on main. After synchronizing33 B10 and74 B09 published blobs, including
a further preflight head change before the second write, the unchanged
packet was committed against the latest parent and the second update
succeeded. Logs/publication-6c92a8c6.json retains the raw error, ancestry
observations, exact foreign synchronization and final39-file readback.

The next one-source, one-name scope is
[MovingSchur/BUILD.md](MovingSchur/BUILD.md). Its first strict author
source/query and independent53-source/52-prerequisite fresh source/query
all exited zero. The canonical explicit2681-job, default2608-job and
fresh strict full-type query actually exited zero with35 unchanged
inputs. This is the complete material-plus-angle derivative on the
stated open pivot domain, retaining the original chosen physical kernel
chart. Its separate axiom-output formatting check initially rejected a
line-wrapped list and was corrected without source or raw-log changes;
that metadata error is not counted as a failed Lean command. AH33,
AH34 and the newly registered nonzero-scalar identity remain later scopes.

MovingSchur was published as `0b06e058328e53aabc22b5af213faf7aba4c6810`
with33 complete immutable readbacks and exact compare/full-tree preservation.
The next one-source, one-name scope is
[MovingGram/BUILD.md](MovingGram/BUILD.md). Its first strict author source
and query, independent114-source/113-prerequisite fresh source and query,
and all three canonical gates actually exited zero. The canonical explicit
3187-job build took13.486057768 seconds, default2608-job build1.827036875
seconds, and fresh strict full-type query3.205551989 seconds, with85 unchanged
inputs. Its closure contains only propext, Classical.choice and Quot.sound.
Two root metadata postprocessing errors are retained separately from the
successful Lean processes. They did not alter source or raw gate evidence.
The metric, selected physical kernel chart and angular family stay fixed;
the smaller material domain pays actual chart and normalization conditions.
AH34, AH35 and the newly registered cross-rank conditional theorem remain
separate scopes. The prescribed-metric embedding target is still open.

MovingGram was published as `42e04f8d3e2610752de2ac5215747828241dbef6`
with35 complete immutable readbacks and exact compare/full-tree preservation.
The next one-source, one-name scope is
[NativeRadialImmersion/BUILD.md](NativeRadialImmersion/BUILD.md).
Its third author source/query, independent107-source/106-prerequisite
fresh source/query and all three canonical gates actually exited zero.
The canonical explicit3180-job build took17.610571097 seconds,
default2608-job build4.827026984 seconds, and the fresh strict full-type
query3.089251250 seconds, with81 unchanged inputs. The first parser
failure and second proof-rewrite failure are preserved with their source
snapshots and raw output. The complete mathematical header remains that
registered in the DAG; the documented top-level Bundle opening was narrowed
to avoid a notation collision. No failure is hidden or counted as success.
The future HD5 handoff records exactly which compact material set must
lie in the newly restricted domain and retains AH29's Borel assumptions.
B07's unpublished production and later physical laws are not part of these
checks. The prescribed-metric embedding theorem remains open.

NativeRadialImmersion was published as `789b3743256e1ef3e0a6d149e00bbe61b5d912f5`
with40 complete immutable readbacks and exact compare/full-tree preservation.
The unchanged packet was based on the latest main after55 B09,23 B03
and78 B05 foreign files were synchronized exactly. Two head changes were
observed before writing Git objects; the sole actual ref update succeeded.
The full receipt preserves that distinction and all three synchronizations.

The next one-source, one-name scope is
[SchurScaling/BUILD.md](SchurScaling/BUILD.md). The second author source/query,
independent fresh source/query and all three canonical gates actually
exited zero. The initial final-evaluation proof failure and source snapshot
remain recorded. The canonical explicit2498-job build took22.746989808
seconds, default2608-job build5.693984931 seconds, and fresh strict query
2.974554397 seconds, with8 unchanged inputs. The actual default log has
SHA25681a9a5831aa1c222c48c7b4e52f4a02899d78813316d8ca7fef1da516bd1fd53;
it is not substituted by another scope's default output. The single public
type carries no finite-dimensional or complete target-space assumption.
Its axiom closure contains only propext, Classical.choice and Quot.sound.
The root target remains a proposition awaiting the full proof.

SchurScaling was published as `88af3ffbaa769c14b3eee9bdd64b9d1f458633aa`
with38 complete immutable readbacks and exact compare/full-tree preservation.
The next one-source, one-name scope is
[SchurNormalTransport/BUILD.md](SchurNormalTransport/BUILD.md).
The first strict author source/query, independent fresh source/query and
all three canonical gates actually exited zero. The author used four
published pinned Upgrade inputs; the independent five-source graph
includes those four prerequisites and the one new source. The complete
510-byte registered public header is unchanged. The canonical explicit
2501-job build took17.118471159 seconds, default2608-job build5.467600706
seconds, and fresh strict full-type query2.656495184 seconds, with8
unchanged project/control inputs. The actual default raw hash is
9bebe61117a28d71bdc6871802f8060ea56aee878b7403f1d85c9b48a5f07fe1.
The source and query had no failed author attempt. Its single public
closure contains only propext, Classical.choice and Quot.sound.
These gates establish the conditional normal-transport result, while
the prescribed-metric global embedding theorem remains open.

SchurNormalTransport was published as `a994be8f5ea5261a788b96f783e41bfbf994c4df`
with30 complete immutable readbacks and exact compare/full-tree preservation.
The next one-source, one-name scope is
[RecenteredSchur/BUILD.md](RecenteredSchur/BUILD.md). The third author source
and query, independent46-source/45-prerequisite fresh source and query,
and all three canonical gates actually exited zero. The first author
elaboration budget failure and second conjunction-typing failure remain
with exact source snapshots and raw output. Explicit intermediate types
and the existing local synthesis-depth policy fixed those proof terms;
the954-byte public header did not change. The canonical explicit2660-job
build took31.226756464 seconds, default2608-job build4.839548016 seconds,
and fresh strict query2.832592187 seconds, with31 unchanged inputs. Its
single native closure contains only propext, Classical.choice and Quot.sound.
The mathematical output is the common pre-election angular neighborhood,
not an election of an ordinary point or a proof of the global embedding.

RecenteredSchur was published as `8cd239c54f3707dfdd32f36b4bae7b37ada637dc`
with44 complete immutable readbacks and exact compare/full-tree preservation.
The independent reviewer then fetched all44 actual remote blobs, both
complete parent/child trees and the one-commit compare. The result is39
new paths,5 modified paths and zero deletions; the other10148 parent blobs
are unchanged. The122 post-freeze B05/B09 updates were also
independently checked:116 new and6 modified paths, zero existing Lean
changes, no31-input or44-payload overlap. The independent receipt is
[NativeOrdinaryFamily/Logs/publication28-independent-readback.json](NativeOrdinaryFamily/Logs/publication28-independent-readback.json).

AH38 production is now in progress under its two explicit registrations
7448012862 and7448073143. The initial3986-byte header was strengthened
before the first compiler call to expose its same readout's analyticity.
The current4011-byte header and all previous zero-compile drafts are
recorded in the phase-one receipts. No AH38 success or global embedding
proof is claimed by this work-in-progress entry.

AH38 NativeOrdinaryFamily has now completed its author, independent and
canonical gates. Its one13204-byte production source has one public
declaration; the separate anonymous consumer actually calls AH38 and
AH34 with the same angle, host, prescribed metric, coordinate family and
original guard. The consumer's initial binder-elaboration failures and
explicit-forall correction are preserved; its full mathematical type is
unchanged up to that binder notation and bound proof names. The final
production4011-byte head matches the explicitly strengthened registration.
The canonical3234-job build took156.332729453 seconds, the default2608-job
build7.202132203 seconds, and the fresh single-name strict query
32.665368099 seconds. All114 inputs are unchanged; both target axiom
reports contain only the three standard Lean axioms. All actual failures
and source snapshots remain in the scope logs. The complete original
global embedding theorem is still open.
