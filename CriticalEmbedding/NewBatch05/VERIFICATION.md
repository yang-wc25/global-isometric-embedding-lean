# Verification commands and receipts

The pinned toolchain is Lean 4.35.0, compiler commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The unmodified root Lake files pin
Mathlib and globalEmbedding. The first packet was tested against target baseline
`a862fc21c96dc7041e485a5c4f620df6d0a19391`.

Run from the repository root:

```sh
lake build CriticalEmbedding.NewBatch05.All CriticalEmbedding.NewBatch05.Checks CriticalEmbedding
lake env lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch05/Checks.lean
```

The default `CriticalEmbedding` target is the existing proposition-definition
entry. Building it is a compatibility check and is not a proof of Theorem 1.
The explicit three-target command above actually exited 0 in 34.23 seconds
(2,899 jobs); its exact receipt and full output are `packet1-lake.json` and
`packet1-lake.log`. The existing upstream modules emitted module-system import
warnings. The new producers and independent consumer also have their separate
warning-as-error successes described below.
`Checks.lean` tests the five actual producer modules and four concrete consumers
and queries all 37 public declarations. Each queried axiom closure is exactly
`propext`, `Classical.choice`, `Quot.sound`. No custom axiom or admitted proof is
used by those declarations.

`verify.py TAG COMMAND ...` saves the actual command, exit status, duration,
source hashes before and after, raw output and its SHA256. Existing tags are
never overwritten. On this shared host, new compiler commands voluntarily use
`flock -x /workspace/shared/critical-lean-build.lock` outside that wrapper, with
one Lean worker. This serializes our own queued compiler processes and does not
interrupt another team's process.

The imported agent receipts are copied verbatim. Their command paths record the
actual original invocation; the corresponding logs are archived here with these
names:

| Receipt | Archived raw outputs |
| --- | --- |
| `unit-subdivision.json` | `unit-subdivision-producer.log`, `unit-subdivision-axioms.log` |
| `finite-transport.json` | `finite-transport-producer.log`, `finite-transport-axioms.log` |
| `pulse-rotation-upstream.json` | `pulse-rotation-upstream.log` |
| `pullback-interval.json` | `pullback-interval-producer.log`, `pullback-interval-axioms.log` |
| `checks-independent.json` | `checks-independent.log` |
| `bundle-05.json` | `bundle-05.log` |
| `two-step-01.json` | `two-step-01.log` |
| `packet1-lake.json` | `packet1-lake.log` |

The earlier `dependency-build*`, `bundle-basics*` and failed `bundle-02` through
`bundle-04` attempts are retained with their real exit statuses. An interrupted
or failed attempt provides no successful verification evidence. Cache restoration
receipts concern dependencies, not theorem compilation. Any additional draft
outside the first packet must receive its own strict build and independent axiom
audit before being listed as proved.

## First-packet publication and actual readback build

The first packet was published as
`f031f662a4ca2418646b3135811335f1051aa077`, with parent/expected SHA
`39fa74c5c73065ee001b42b4e853d0925110895f` and `force=false`.
`packet1-readback.json` records all 50 complete submitted contents matching
the immutable commit. After this readback the same three explicit Lake
targets actually exited 0 again: 2,899 jobs, 2.248133 seconds, raw output
SHA256 `3370784cb40e63ec7f06da28baf278739cac9c0f2190d1cc26b5c54d4bd5a575`.
The first seven Lean source hashes still match the published packet.

## Second packet: frozen 19 producers and 4 independent consumers

| Production source | Successful strict receipt | Queried public declarations |
| --- | --- | --- |
| `TwoLineElection.lean` | `election-strict-03.json` | 5 |
| `HemisphereApproximation.lean` | `hemisphere-03.json` | 2 |
| `PullbackTransport.lean` | `pullback-transport.json` | 2 |
| `RelativePullbackTransport.lean` | `relative-pullback-transport.json` | 1 |
| `ContinuousUnitTransport.lean` | `continuous-unit-01.json` | 1 |
| `DimensionPulseTransport.lean` | `dimension-pulse-02.json` | 1 |
| `PositivePairingSelection.lean` | `positive-pairing-02.json` | 5 |
| `SmoothBundleIsomorphism.lean` | `smooth-bundle-02.json` | 2 |

The independent `ChecksNext.lean` compilation used
`-j1 -DwarningAsError=true`, the real common module search path, and a
separate output object. The success receipt is
`checks-next-independent-02.json`; it checks every printed declaration
against the exact 23-query source list and checks all eight imported source
hashes and eight imported object hashes before and after. Actual exit: 0.
Every closure is exactly `propext`, `Classical.choice`, `Quot.sound`.

- Consumer source SHA256:
  `1da64a5afb55b2ad7da7d7f75e5e2d0a4d3a3b18fa076fc56a7706e24fdd9020`.
- Complete independent output SHA256:
  `1961af5b168322d682f5e0435a3fb61fa743ab2c895d74fef459bd57ee2d4111`.
- Independent consumer object SHA256:
  `1cf55bf1da6b541b2b139fcdcac8f607ae7dfcfedbd8a6f0ccd2bd440f2d8e6e`.

The first independent attempt exited 1 because an unused smooth-metric
typeclass was carried into the fourth consumer. Its real receipt and log
are retained as `checks-next-independent-01.*`. The corrected statement
keeps the actual continuous target metric needed by the producer; it does
not add an assumption. The final strict run, rather than an axiom print
from a failed run, supplies the successful evidence.

Earlier unsuccessful election, hemisphere, positive-pairing, smoothing and
pullback-instance attempts keep their actual exits in the raw receipts.
Lean error recovery can mention `sorryAx` in a failed run; none of those
outputs is used as evidence for a proved declaration. No source admits or
custom axioms are introduced by the successful packet.

The required integration command is:

```sh
lake build CriticalEmbedding.NewBatch05.AllNext CriticalEmbedding.NewBatch05.ChecksNext CriticalEmbedding.NewBatch05.Checks CriticalEmbedding
```

This exact four-target command actually exited 0 as `packet2-lake-01`:
3,224 jobs in 37.844713 seconds, beginning at 2026-12-05 17:44:13 UTC.
All 17 sources in the two packet scopes have equal before/after/current
hashes. Its complete output SHA256 is
`fb25ccfa50bcbb84f7339095adc7be4196e8cb7c718b88df8615a69775860880`.
Upstream module-system import warnings are preserved; the separate strict
producer and independent consumer runs are the warning-as-error evidence.

The synchronized prepublication parent is
`78b81fa5167c954496b28462b5d38e06a164c099`; publication uses an exact
expected SHA and `force=false`. The source sync receipts record matching
Git blobs for all copied upstream additions. Neither this explicit build
nor the unchanged default proposition-definition entry is the Theorem 1
release gate. The first entry still has no inhabitant proving the target.

`NamedLineCancellation`, `ElectedLineCancellation`, `RieszRowSplitting`
and `HeldRowPrefixes` are subsequent registered leaves. Their sources and
future checks do not enlarge this second packet's 23-query count.

## Second-packet immutable readback and follow-up build

Publication commit: `3e8dce032a5906c03f7683e16dccb92a7dda1db9`.
Parent/expected SHA: `78b81fa5167c954496b28462b5d38e06a164c099`.
The non-forced reference update succeeded. `packet2-readback.json`
records 69 of 69 full contents and Git blobs matching at that exact
commit, including the unmodified carriage returns in an upstream cache
log. No path outside this window was changed by the publication.

`packet2-post-readback-lake` actually ran the same four-target command
and exited 0: 3,224 jobs, 2.900633 seconds. Its complete output SHA256 is
`33a87c7f2830b7d854325c907fb3fcff009623bd26b5533125c0998b63d380e1`.
The accompanying `packet2-post-readback-lake-scope.json` checks all 17
released source hashes against both the pre-run and post-run snapshots.
The build reused valid Lake artifacts where available; this result is
reported as the actual follow-up Lake build, not as a forced source
recompilation. The independent strict source/import evidence above
remains the proof verification.

## Third-packet production and integration evidence

- `NamedLineCancellation-receipt-02.json`: actual strict source and
  separate full-signature/axiom consumer exit 0. Source SHA256
  `581c1edea66f1213814745d15588c5dcd05d2ced7fbd34a63875fe30a26eb29f`.
- `RieszRowSplitting-receipt-03.json`: actual strict source and separate
  eight-declaration full-signature/axiom consumer exit 0. Source SHA256
  `0e28e558afa67efea86eba130e4d0db1b5015ddcfa00ecfab82d8debbc8a73b0`.
  The independent output SHA256 is
  `700153c9b48553c9dc845d3316f4dcb3ced5f8753b1b1680414f91e4254d9ca0`.
- `held-prefix-02.json`: actual strict source exit 0 in 6.060989 seconds,
  with 22 public native axiom queries, all exactly the standard three.
  Source SHA256
  `38d57fd9737b1c50ea96cdee7a2b7c727c89c3aa0defa942b58f2a8dad8a1394`;
  log SHA256
  `f7823289362624a96897953eb4d4bba28dbc15e873827dc0935bf925f485903f`.
  The matching scope receipt checks before/after/current source equality.

Earlier failed named-line, Riesz-row and prefix attempts are retained.
`elected-cancel-07` subsequently exited 0 in 7.834114 seconds with source
SHA256 `6b4b84ffddee752c72bcb22b3c65cc57ffd3b2ee251bcbdbd4927fa9d185c63d`.
Its native query returned exactly the standard three axioms; raw log
SHA256 `411ef3d6c7a684044ffecde31a9477635474c48e40c0429055766ebcb99a8d30`.
Attempts 01--06 are archived with their actual failures. The final
pullback-metric helper uses the actual original bilinear witness in the
same pulled-back chart, resolving the previously unequal instance paths.

The independent `ChecksCancellation.lean` run actually exited 0 on its
first attempt. `checks-cancellation-independent-01.json` verifies all
32 producer queries and four independent consumers exactly, with
unchanged hashes for the four imported sources and their four genuine
imported objects. All 36 closures are exactly the standard three axioms.

- Independent source SHA256:
  `9ec714dddb16ee403da78cb2323edb17f30909828aa7f52c375b1f830218b556`.
- Complete independent log SHA256:
  `f7013174a173ea5238d799653883770a8cd8e93cc0422a0d00e629b09542e90c`.
- Independent object SHA256:
  `2e49564918687903c644c368c61fc60c380d15c528a0fbc07c72291f388381f5`.
- Frozen mathematical audit SHA256:
  `ba626c361091de1cfce988996816da39f54c1aee7eae6a920c1bf23f692589ea`.

The exact integration command, recorded as `packet3-lake-01`, is:

```sh
lake build CriticalEmbedding.NewBatch05.AllCancellation CriticalEmbedding.NewBatch05.ChecksCancellation CriticalEmbedding.NewBatch05.ChecksNext CriticalEmbedding.NewBatch05.Checks CriticalEmbedding
```

This command actually exited 0: 3,247 jobs in 56.312874 seconds. The
complete raw output SHA256 is
`720943f250350e906da84c1a7bd42e7e69c3e63ff10ba636f8db225a065d20ca`.
All 23 source hashes in the three packet scopes agree before and after
the build and with the current files. Upstream module-system import
warnings remain in the output; separate strict source and consumer
successes provide the warning-as-error checks for the new declarations.

No success is inferred from a failed run's error-recovery axiom output.
UT10--UT16 are subsequent registered leaves
and are not part of this fixed third-packet scope. The same first two
packet sources and audits remain frozen.

## Third-packet immutable readback

Commit `83cdb6fdf70f87f272cbbf69e3e2d4e1eeca03a5` was published with
parent/expected SHA `99ded0ab9d605ecec736ac23e5939aa28d580608` and
`force=false`. `packet3-readback.json` records all 60 complete contents
and Git blobs matching the immutable commit. The created tree's exact
60-path change set was checked before the ref update, with no deletion
or path outside this window; the commit's parent and tree were also
read back. Its post-readback five-target build actually exited 0 under
the shared lock: 3,247 jobs in 2.234915 seconds. The raw log SHA256 is
`b8a5829340184635f6eb7f75dcf30f3417776bc4702c3c26c1f62986e6aa03d3`.
`packet3-post-readback-lake-scope.json` checks all 23 source hashes
against the immutable packet, before/after snapshots and current files.
The result is the actual follow-up Lake build with valid cached artifacts,
not a claimed forced source rebuild.

## Fourth packet: actual metric, atlas and finite-chain producers

The six new production modules each have successful warning-as-error
source checks. The agent-produced modules also have their separate
full-signature native import checks, archived unchanged.

| Production source | Successful strict receipt | Public declarations |
| --- | --- | ---: |
| `KernelRiemannianStructure.lean` | `kernel-structure-02.json` | 3 |
| `PullbackKernelAtlas.lean` | `PullbackKernelAtlas-receipt-03.json` | 5 |
| `HeldPrefixAtlas.lean` | `held-prefix-atlas-02.json` | 11 |
| `PullbackStableEquivalence.lean` | `stable-pullback-01.json` | 1 |
| `FiniteLineCancellation.lean` | `finite-line-03.json` | 1 |
| `HeldPrefixStableSplitting.lean` | `HeldPrefixStableSplitting-receipt-01.json` | 7 |

The independent reader `ChecksKernelChain.lean` actually exited 0 on
attempt 03 with `-j1 -DwarningAsError=true`. It queried all 28 producer
declarations and three substantive external consumers. Every one of the
31 closures is exactly `propext`, `Classical.choice`, `Quot.sound`.
All six imported source hashes, six actual imported object hashes and
the consumer source remained unchanged.

- Consumer source SHA256:
  `60f565e67de64553eae68f76fc5d71de3334ed760865b5896b02e4f937eb630f`.
- Independent raw output SHA256:
  `cff3a0b78f2ae693a5cb51bc66a62ef2a0fed0e685b1c5637d785da287cebabf`.
- Independent object SHA256:
  `3d740527c6c3846023eeff5dbf9e234678283b09e6ba5a9a006fb7c74417e0ab`.
- Frozen mathematical audit SHA256:
  `2cabe6cb3bc326d77fb5ec294d513b3d6590957a4872b732e9a140482f9653d5`.

The consumers check the actual ambient diffeomorphism of a zero-row
kernel, the triangular two-row readings of successive Riesz splits
including the original cross term, and the zero-transition finite
comparison without a rank inequality. The last still has its explicit
initial equivalence and actual continuity premises.

Independent attempts 01 and 02 remain archived with their actual failed
exits. They exposed a local interval-notation collision, preservation of
the base-model variable in the zero-transition consumer, and four
`letI`-style errors inside proofs. The producer attempts are likewise
retained. In particular `finite-line-02` had standard axiom output but
still failed the file-level documentation parser check; only attempt 03
is successful. No failed-run axiom output contributes to this count.

The exact six-target integration command is recorded as `packet4-lake-01`:

```sh
lake build CriticalEmbedding.NewBatch05.AllKernelChain CriticalEmbedding.NewBatch05.ChecksKernelChain CriticalEmbedding.NewBatch05.ChecksCancellation CriticalEmbedding.NewBatch05.ChecksNext CriticalEmbedding.NewBatch05.Checks CriticalEmbedding
```

This command actually exited 0: 3,269 jobs in 201.432854 seconds. Its
complete raw log SHA256 is
`5b73253e3421ceefa3917b2ea2db6d3c14125055e04ace90f01e182f740c32f0`.
All 31 source hashes in the four packet scopes agree before and after
the build and with the current files. Upstream module import warnings
are retained; the separate producer and independent strict checks
provide the warning-as-error evidence for these declarations.
This packet excludes UT16--UT20 implementations and their later
audits. The independent count across the four fixed scopes is 127, not
a proof of the global target theorem or its incoming geometric data.

## Fourth-packet immutable readback and actual follow-up build

The fourth packet was published at
`5141253d4fad314a0e434eb17ea376110eb2055b`, with parent/expected SHA
`078f11997b6a2493f372d446d44d1f9b1c704a0b` and `force=false`.
All 75 complete submitted contents and Git blobs matched the immutable
commit, and its tree difference is exactly the 75 owned paths with no
deletion. Both parent and tree were read back. The last two preparation
updates changed only synchronization receipts and the manifest parent;
the independent reviewer reconstructed each prior frozen candidate to
verify that fact.

Eight downloaded Lean contents were actually written to their paths.
All 31 frozen source hashes matched before the same six-target follow-up
Lake command, which actually exited 0: 3,269 jobs in 2.937378 seconds.
The exact raw log SHA256 is
`77021a61d690e25e032fab408e5d79d6921fca32ed2ab431fe1c9998ea931707`.
The recorded 31-source before/after/current hashes remain equal.
This used valid existing build artifacts; it is not a claimed forced
clean source rebuild. The complete receipts are `packet4-readback.json`,
`packet4-post-readback-lake.json` and its `-scope.json` companion.

## Fifth packet: full held-kernel comparison and actual material pullback

This scope adds precisely five producers, `ChecksFullKernelComparison.lean`,
and `AllFullKernelComparison.lean` to the 31 frozen sources of packets 1--4.
UT21--UT24 implementations are excluded from this 38-source scope.

| Producer | Actual successful check | Public native queries |
| --- | --- | ---: |
| `HeldKernelComparison` (UT16) | `held-comparison-06`, strict exit 0 | 1 |
| `MaterialRowPullback` (UT17) | `MaterialRowPullback-receipt-03`, strict source and independent import exit 0 | 4 |
| `MetricBundleSmoothing` (UT18) | `metric-smoothing-02`, strict exit 0 | 2 |
| `SmoothHeldKernelComparison` (UT19) | `smooth-held-04`, strict exit 0 | 1 |
| `MaterialKernelPullback` (UT20) | `MaterialKernelPullback-receipt-03`, strict source and independent import exit 0 | 8 |

The independent aggregate reader's third whole-file strict run exited 0.
Its exact set comprises the 16 producer declarations and three substantive
consumers; the packet validator checks all 19 fully qualified names.
Eighteen closures are exactly `propext`, `Classical.choice`, `Quot.sound`.
`CriticalEmbedding.NewBatch05.material_fixed_mark_rows_surjective` has an
empty closure. All five producer sources, their five imported objects and
the independent reader remained unchanged during that check.

- Reader source SHA256:
  `c2c929ef1f823561006d2b6e7af8fa73e5753af3916c12eab390a5b6593ac8b6`.
- Independent audit SHA256:
  `81c79b3fb6669e0977a133a1c99fd55f7184947567840e53895887b61b5620d0`.
- Actual stdout SHA256:
  `4c1709d375596e1450a7df666c34627cecc9a862a95048b677fc160677f9424e`.
- Independent receipt SHA256:
  `7b60d647c5d5ed1222330ff687fca3d1d3da1245b2b3ebccdd6d1a006bffc65b`.
- Independent consumer object SHA256:
  `c2b2d0602a5894952276d3fa4f37abe078a0c20fae80bc12cf3667a5fc4f8991`.

The consumers prove invertibility throughout every real linear segment
from the given continuous equivalence to the same smooth approximation,
test both fixed material marks using one explicit onto row, and identify
the actual composite-base kernel with the twice-pulled original kernel
by a diffeomorphism preserving the physical vector in both directions.
None assumes that the independent target metric induces the original
model norm. The same selected maps, actual kernel atlases, and closed
pulse interval are retained.

The reader's attempts 01 and 02 remain whole-file failures, even though
many printed axiom queries already had standard closures. Exact sources,
raw logs and receipts for all three reader attempts and all four UT19
attempts are preserved. UT18 attempt 01 was recovered by reversing its
four recorded `letI` edits, and its complete bytes match both original
receipt hashes. UT16 attempts 04 and 05 were likewise recovered and
matched against their original hashes; complete sources for UT16 attempts
01--03 were not found. Their original raw logs, actual failure statuses,
and recorded source hashes remain available. No diagnostic probe is
substituted for a missing exact source, and recovery is not a compiler
rerun. The dedicated recovered-source receipts record this distinction.

The five checked independent scopes total 146 native axiom queries.
The exact seven-target Lake command is:

```text
lake build CriticalEmbedding.NewBatch05.AllFullKernelComparison CriticalEmbedding.NewBatch05.ChecksFullKernelComparison CriticalEmbedding.NewBatch05.ChecksKernelChain CriticalEmbedding.NewBatch05.ChecksCancellation CriticalEmbedding.NewBatch05.ChecksNext CriticalEmbedding.NewBatch05.Checks CriticalEmbedding
```

`packet5-lake-01` actually exited 0: 3,276 jobs in 88.417505837 seconds.
Its raw stdout SHA256 is
`455881a9b1f8542c72ff3ec33999e59c98e8c45fb2c10fd77e23bffde73dcb0c`.
All 38 frozen source hashes agree before, after and at the subsequent
independent validation. Other registered draft files are outside this
scope and do not enter its producer import.
The initial geometric held epimorphism, original S04a ReferenceEpi and
the prescribed-metric main theorem remain open.

## Fifth-packet immutable readback and actual follow-up build

The fifth packet was published at
`d72d50c1e0dbab451d9f6cdaeb0eae8a5c752aee`, with parent/expected SHA
`8b64fcae5097893c918758075c4a1e99a55d1535` and `force=false`.
All 107 complete UTF-8 contents and Git blobs matched. The immutable
commit metadata and complete trees give exactly 107 changed owned paths,
with no deletions or changes to other owners. The independent reviewer
also reconstructed the Git root tree from the parent and the 107 blobs,
obtaining `3a67640c7c71cccbc076ed00b491831801c47330` exactly.

The final 119 upload batches contain 1,722,836 bytes. Candidate SHA256 is
`7a3ebfb325a288b48bbe74db8b9cfa2fac7b44326dc70c8d858958ed0c5cd734`;
manifest SHA256 is
`01ebc76123496543335aefbc297dbd102c758701f64e7043b10f94232214e1b8`.
Two preparation head advances occurred before any Git write. Relative
to the first independently frozen candidate, they added only the two
synchronization receipts and changed the manifest's parent field.

All seven downloaded Lean files were actually materialized at their
source paths, and all 38 frozen sources matched. The same seven-target
follow-up Lake command actually exited 0: 3,276 jobs in 2.155943459
seconds. Raw stdout SHA256 is
`44335591798217d5fae0734f1183e5ba5bbf7cbae1642f80b85afe37e6e970ff`.
The 38 before/after/current hashes remained equal. This is a real build
using valid existing artifacts, not a forced clean rebuild. Evidence is
in `packet5-readback.json`, `packet5-post-readback-lake.json`, its log,
and its `-scope.json` companion; these post-publication records are
retained for the next checkpoint.


## Sixth packet: original-order material kernel and independent consumers

The sixth scope contains four producers and two import/check modules. The
38 previously published source hashes remain frozen; the six additions
bring the integration scope to 44 sources. UT25, UT26 and UT27 are excluded
from this source scope and its declaration count, even if their separate
producer receipts have succeeded.

| Producer | Actual strict success | Public query count |
| --- | --- | --- |
| `IteratedMaterialKernelPullback.lean` | `IteratedMaterialKernelPullback-receipt-01.json`, source and import both 0 | 4 |
| `FixedMaterialKernelComparison.lean` | `FixedMaterialKernelComparison-receipt-04.json`, source and import both 0 | 1 |
| `MaterialOrderTransport.lean` | `material-order-06.json`, whole strict file 0 | 6 |
| `OriginalMaterialKernelComparison.lean` | `original-material-03.json`, whole strict file 0 | 1 |

UT24's successful strict run took 52.892638211 seconds. Its source SHA-256
is `5525b0b4e56625adbc1767d3855777edd27eee1e105aa906eb11f98c0eeaada5`
and its raw output SHA-256 is
`fcb7114c543fc607ed1881cbef46838d526f3249ddcf3e78647a6e18bc349d2a`.
Its first two attempts really exited 1. The first attempted to simplify
inside an existential witness type without changing its product model.
The second proved the model equality but field access on a private-family
witness triggered chart-instance synthesis timeouts. The successful proof
first ascribes the same witness to the literal old-model source and target,
then rewrites only its two smoothness fields by the proved model equality.
Its underlying equivalence and the selected fiber family remain unchanged.
All three exact sources, receipts and raw outputs are retained.

`ChecksMaterialComparison.lean` passed whole-file strict attempt 05. Its
source SHA-256 is
`1b2acda4f38ab9a3c3e7aebe86fd2c46775de7fab3aa6df4c8ed580f62c64be0`,
the raw SHA-256 is
`af69b76c6fd9f13e1f312fc109d35a0820807a929d852adadca2ac0954069ed6`,
and the receipt SHA-256 is
`d358b781b07f34adab30583a9497455b2bba86cd7f4efa80f3b3041ff6736c61`.
All twelve producer names and three substantive consumers printed exactly
`propext`, `Classical.choice`, `Quot.sound`. The four producer sources,
four imported objects and reader source stayed equal before and after.
The independent object SHA-256 is
`02a5c7a44ccbb6a3d53d191566c7cdcad2e688fb9bbf3a9d31d266a57f3d1eb6`.
The frozen mathematical audit has SHA-256
`7bf30e629d743d89a5d630c8e22bdbf9cda769eabe8ec9b888abe0941424394c`.
The first four failed reader runs retain their exact sources, raw outputs
and actual nonzero exits. A `sorryAx` printed by error recovery in those
failed files is not counted as proof evidence.

The three consumers check smoothness of an iterated kernel pullback by
its actual base curve and physical ambient vector, both ambient/kernel
order-change squares, and smooth transport of arbitrary real-parameter
curves and material scalar readings through one selected family and one
selected diffeomorphism. The same pulse and angle are fixed throughout.
The reader does not assume the still-unconstructed ReferenceEpi exists.
The six independent scopes contain 161 native query occurrences.

The exact integration command is:

```sh
lake build CriticalEmbedding.NewBatch05.AllMaterialComparison CriticalEmbedding.NewBatch05.ChecksMaterialComparison CriticalEmbedding.NewBatch05.ChecksFullKernelComparison CriticalEmbedding.NewBatch05.ChecksKernelChain CriticalEmbedding.NewBatch05.ChecksCancellation CriticalEmbedding.NewBatch05.ChecksNext CriticalEmbedding.NewBatch05.Checks CriticalEmbedding
```

`packet6-lake-01` actually exited 0: 3,282 jobs in 191.817015317 seconds.
Its raw output SHA-256 is
`ea0a737647d201cee6ed9da638ef2ec20ea205e87902a87b1d9d63df44337a20`.
Every one of the 44 scope source hashes matched before, after and at
packaging. Existing upstream module-system import warnings remain in the
raw output. The distinct strict producer and independent reader successes
are the warning-as-error checks. The unchanged default root entry still
only defines the main proposition, so this build does not close Theorem 1.

## Workspace-capacity recovery during the sixth scope

A private snapshot write failed with ENOSPC before the first material
reader Lean process started. Its operational receipt explicitly records
`lean_started=false`, a null Lean exit, and a retrospective description of
the observed launcher failure; it does not fabricate Lean output. Separate
actual Lean attempts begin at reader 01.

Completed private reader objects and historical API tree JSON were archived
losslessly with matching round-trip hashes. Under the original shared
build lock, the complete owned build cache was copied to an independent
tmpfs directory: 613 files, 239,523,100 regular-file bytes. Every file hash
and symlink target matched before switching the original logical build
path to a symlink. All 43 then-frozen sources matched before and after.
The full inventory is `build-storage-migration-01.json`. This operation
is a storage migration, not a Lean validation; the pinned dependencies,
toolchain and other windows were untouched. Later compiler runs retain
the same complete module namespace through the original build path.


## Sixth-packet immutable readback and actual follow-up build

Publication commit: `733bfa5bdec9e204b0dea2564f4fed6877e9a47b`.
Parent and expected SHA: `68fdb24509ff610194b2356d2b1e81c59b97f8b8`.
Published tree: `575a56d5c3b7801b6e212b173babcc7a7538a3a9`.
The single actual reference update succeeded with `force=false`. Three
prior read-only preflights detected advancing main before any Git writes;
their exact metadata and external-source sync records are retained.
The independent reviewer reconstructed the Git directory tree from the
parent and the 101 submitted blobs and obtained exactly the published tree.
The complete parent/child change is the 101 owned paths with no deletions.

All 101 complete UTF-8 contents and Git blobs matched at the immutable
commit. The final candidate SHA-256 was
`67392a385c744bd6d21145b6db92a10732f7e780a418cef28e674ef650da34b2`;
the manifest SHA-256 was
`1eae6ccfb2833d5f1acac0582f1f2a50bc0649c5da52f281f1511b28a8d51df6`.
The payload comprised 1,432,913 bytes in 100 upload batches. Before
publication, independent selection review removed two UT26 raw logs that
an overly broad filename prefix had included; the corrected selector and
explicit exclusion guard kept the sixth scope fixed. No affected draft
was submitted to GitHub. `packet6-selection-fix-01.json` preserves the
exact removed entries and the earlier candidate hash.

The first readback receipt serialization accidentally replaced its file
list by the candidate file count. The complete downloads had already been
compared exactly. The corrected receipt restores all 101 entries, and
`packet6-readback-metadata-correction-01.json` records the field collision
without changing any verification, compiler or Git outcome. The final
readback receipt SHA-256 is
`8ec3998a90bdd366ef4d7dac2a16632fd96e1e979dd626a17ba7588e4dfb57e1`.

After the six actually downloaded Lean sources were materialized,
`packet6-post-readback-lake` ran the same eight-target command and exited 0:
3,282 jobs in 2.303603688 seconds. The raw output SHA-256 is
`62608677ca983abb415a25200427025f3efeb11e92b7874703ab379ed0583d7b`.
All 44 published scope source hashes matched before, after and currently.
The follow-up used valid build artifacts; it is not a forced clean source
recompilation. The default root proposition still has no inhabitant
proving the manuscript theorem.

## Subsequent prescribed-metric operators: strict producer gates

These two producer results are outside both the published sixth scope
and the fixed seventh Hom/angle scope. They do not increase either
scope's query count. Their independent numerical reader is specified
first in `METRIC_OPERATORS_PACKET_PLAN.md`, SHA256
`24e8b26fe6eb2c112ae6cdb80599c9e45358546f647332a044f8b3e589c3074a`.

UT28, registered as 7445959117, passed
`prescribed-metric-floor-source-02`: strict exit 0 in 4.422468251 seconds.
Its source SHA256 is
`4dac8743af7a9c2255874ef74a8586781745cc4293885534129a8aed25e7be79`,
its object SHA256 is
`716d5743641fd6e449b15c511ed627dceb83981fe5dd1703adce8df5209746d7`,
and its raw output SHA256 is
`bdaf63a7ad56154233cd03cf23094285579bf6a9bc15cfc0809ac54c1ba3be96`.
The sole native axiom closure is exactly the standard three. Its first
strict run exited 1 at the final conversion from physical norms to the
input bilinear forms. Two explicit definitional inner-product equalities
resolve that conversion for the same chosen adjoint; the public head
is unchanged. The exact failed and successful source snapshots, raw
logs and receipts remain archived. Error-recovery `sorryAx` in the failed
output is not proof evidence.

The separate `prescribed-metric-floor-reader-01` actually exited 0 in
2.419869 seconds. It identifies source and residual target with precisely
the same original topological bundle and supplies two independent
continuous metrics, preserving both the pairing and the bound for the
same witness. Its sole native query also has the standard-three closure.
Seven previously missing original Stress modules were generated by
separate actual Lake `leanArts` runs, each under the common lock. Their
original sources and the existing eight dependency frontiers remained
unchanged. The actual Lake traces, complete outputs and dependency
recovery runners are retained; no trace was fabricated.

UT29, registered as 7446104081, passed `metric-kernel-extension-02`:
strict exit 0 in 5.614959075 seconds. Its source SHA256 is
`4e596f4a01d7fa123b241e7279ae7c514ab854af49ab52693d3f7a662084f26c`,
its object SHA256 is
`230dce621493b919d580600e3703ad9273eb6d17a7846b2d6d8e896d66023a5f`,
and its raw output SHA256 is
`4c886c643e224c3a74a2e37159f50102fee10f1020e9057830ef81b8a830db7d`.
Its sole native query uses exactly the standard three axioms. First run
01 failed because tactic introductions consumed the goal's let-bound
atlas and projection instead of the following operator and its
smoothness hypothesis. Explicitly reducing those lets fixes the proof
without changing the public statement. Both exact sources and actual
outputs are retained. Root independently compared the complete public
statement with its frozen plan, modulo whitespace only.

The original `KernelLift` was UT29's only missing import. Its actual
canonical Lake build exited 0: 2,614 jobs in 10.225718076 seconds,
including the new source compilation. The existing source and protected
object hashes were unchanged. Its raw SHA256 is
`ebc19a8e0c8f307807c65c8f7d578268f974e9a7352b5269e9f9e252068d1ca5`.
Pre-existing upstream style warnings remain in that original-module log;
the separate new-producer gate passed with warnings treated as errors.
The independent four-query scope subsequently passed strict attempt 03
in 7.317676932 seconds, with all five source/object identities unchanged.
All four native axiom closures are exactly the standard three. The raw
SHA256 is `0d1b7d2545abe92768b5194de82d8e2902804a69cb000cc6cb94beb5a9163b0a`;
the successful receipt SHA256 is
`3b7927a0cfc4b6f00b6aabd3aa5b559f760d94e68a43985416e8c19399bd8e94`.
The first two whole-file runs both remain failures, including attempt 02
whose four correct native closures accompanied a strict linter failure.
Its four-query Lake integration and eighth publication are still pending.


## Seventh reader: actual original torus and material transport

`ChecksHomAngle.lean` passed whole-file strict attempt 02 in
33.342836614 seconds. Its ten distinct native queries cover all eight
UT25--27 names and both predeclared consumers, and every closure is
exactly `propext`, `Classical.choice`, `Quot.sound`. The reader SHA256 is
`b47420a4c725cf089ae62fc441056bb66d5a1f629b916fa51a0315f3a775d2fa`;
the raw output SHA256 is
`8970775d74ae34176e86ac582f668eff4e7eba11d2ddf6ad43c3fb36c481d1b2`;
the receipt SHA256 is
`f4a1d3d3ecd31badb050fd766049c90cadc5507d006a7fd49b0407b9a7431f9c`.
The eleven inputs comprise three producer sources and objects, the
reader, and the two direct original support sources and objects. All
were unchanged across the actual run. Attempt 01 exited 1 on three
proof-local instance-binding style diagnostics; its ten printed closures
alone do not make that whole attempt successful. Exactly those three
bindings changed before attempt 02, with both public contracts retained.
The root review and both exact attempt snapshots remain archived.

The support imports are the original `TerminalHaar.AngularTorus` and
`GlobalEmbedding.Paper.FreeFiniteProductManifold`, not replacement
aliases or duplicate product-manifold results. Their 147-module missing
closure was recovered from the fixed source versions: 34 verified real
Lake donors and 113 actual native compilations. The frozen final native
inventory rechecks 1,151 installed outputs. Its SHA256 is
`0e85c05d07d193e32907b7763bf75db9184e3d60e68eb09e702810260a9d4824`.
At that inventory checkpoint the 113 new native modules and six earlier
angle dependencies still lacked real Lake traces. Subsequent canonical
Lake executions have their own `torus-canonical-*` records; the native
recovery by itself is not reported as a completed Lake integration.
The seventh 49-source, nine-target integration subsequently passed as
recorded below. Publication and readback are separate subsequent steps.

## Subsequent compact physical floor: strict producer and import gates

UT30, registered as 7446314325, keeps the same restricted adjoint chosen
by UT28 and uses the actual compact-set induction theorem. Its public
statement selects that adjoint and its physical pairing before the global
continuity and surjectivity premises, then returns one positive constant
for the entire compact product. It adds neither a Hausdorff nor a
nonempty-base hypothesis and makes no continuity claim about the chosen
adjoint family. Its full head agrees with the frozen plan.

`compact-metric-floor-source-02` actually exited 0 in 2.926926954 seconds.
The source SHA256 is
`6fc72d3b399e1f6431d41bb52a19b786c38bccc219cad97455239499176c7148`,
the object SHA256 is
`66f4fcf3cf64b5c26d9c2fa918b4491c4e0e7b688e7626d16372c072165a3321`,
and the raw SHA256 is
`2b59b8b03d54d9cc8aa6a127f7b60b2043855acc98d44d1be00a3148a3e0dfc0`.
The separate import reader exited 0 in 2.303477628 seconds and printed
the full strong-quantifier interface. Both native queries use exactly
the standard three axioms. The first producer attempt exited 1 because
Lean could not infer the held model in the UT28 application. Explicit
model and bundle parameters fix that application; the public head did
not change. Both source snapshots and the import reader snapshot,
actual raw outputs, before/after inputs and root review are preserved.

UT30 is outside the seventh and eighth implementation scopes. The ninth
plan `MATERIAL_FLOOR_PACKET_PLAN.md`, SHA256
`e707a068c79a9c7919ead8eaad420985c37e9c63cf3c24e053709209541ff8e6`,
was read by the root and independent auditor before its reader was
implemented. Its intended two queries cover UT30 and one consumer with
a single material comparison chosen before every given reference row.
The ninth reader subsequently passed strict attempt 03, as recorded below.
Its Lake integration and publication remain pending.


## Ninth reader: the same ambient material row and its physical floor

The frozen independent reader SHA256 is
`1e102f095a3564ec4ea8790df13f151a162e812763a6e96e5135a2eef058818d`.
It passed whole-file strict attempt 03 in 39.118858103 seconds, querying
UT30 and `ChecksMaterialFloor.original_material_extension_with_uniform_floor`.
Both exact native closures are the standard three axioms. All seven
producer-source, imported-object and reader identities were unchanged.
The successful raw output SHA256 is
`22a0344cc5e8e1ac831691d08125e6a1e55bbb1b355e793a9f7d6a7f5be7afaf`;
the receipt SHA256 is
`117c47d7cddb17f404e6e4d8d2d8cbb7b429c965e79dd969dc4153c6f5eba162`.
The independent audit SHA256 is
`535aaa32db5b98368cc198804a802dd47ab0804782912a7b4661ad3132718b5f`.
The root subsequently read the whole compiled source against the frozen
contract and reparsed the two native names and closures from the raw log.

The first strict run exited 1 on expected-type coercion from the actual
kernel subtype into the physical pullback fiber. The second used the
same subtype value explicitly, but still exited 1 when typeclass search
could not infer the moving kernel's already derived smooth-bundle
instance. Explicit local instance types for the original moving and
fixed kernel prebundles resolved that elaboration in attempt 03. Both
failed sources and outputs remain unchanged in the archive. No smooth
kernel instance or reference-map hypothesis was added to the public head.

The reader fixes the original material comparison before every given
row R, forms T and A before the target metric, and selects the same D
with its unconditional physical pairing before R's smoothness and onto
hypotheses. Under those hypotheses it derives the original ambient Hom
smoothness, the same kernel reading and one positive bound for every
point of (M × I) × Θ. It leaves the manuscript's reference-map existence
and physical held-row construction open. The seventh, eighth and ninth
local independent query totals are 10, 4 and 2; together with the frozen
first six scopes their local total is 177. The intended ninth integration
uses 56 source identities and eleven explicit targets; it is not claimed
successful by the independent source check alone.


## Seventh canonical dependency and integration gates

All 113 newly compiled torus-closure modules and the preceding six angle
Mathlib modules passed separate actual Lake builds, each releasing the
shared lock before the next. There were 119 actual zero exits, with no
timeout or retry. The longest lock was 26.029 seconds and the total
actual Lake time was 612.195 seconds. The final inventory SHA256 is
`2461feee0a03a08debb8fc16758622e7cc76bf7c821d150e6465f5ca5da8fd62`.
All 119 public `.olean` files and the `.ilean`, `.ir`, `.ir.sig` and `.c`
outputs matched the recorded native artifacts. Three coefficient modules
had six changed private/server objects; their old and new hashes are
recorded. The final inventory does not claim every binary stayed equal.
All 119 new traces and 34 donor traces were verified as real Lake traces.
The original native inventory and failed native attempts remain intact.

Historical setup inputs were preserved before the canonical builds.
The 120-entry setup inventory contains 119 complete UTF-8 setup contents
and an exact source/hash for the one long existing Lp setup. That last
1,410,939-byte input was additionally copied byte-for-byte to the owned
verification archive, with SHA256
`26e48c09cb7fd0a01738fad9b80e13dc11582de3b003404bec5b039268a584e3`.
This is archival input evidence, not a fabricated current Lake trace.

The new HomEvaluation and OriginalMaterialKernelHom canonical prebuilds
also exited zero, in 4.510963569 and 25.305418615 seconds. Their current
objects differ from the historical native objects used by the independent
reader. Both source identities remain unchanged; the historical values
are kept and the real new objects/traces are recorded separately.
The actual canonical ChecksHomAngle rebuild then exited zero in
52.435234869 seconds under its 55-second command budget: 4,111 jobs.
All ten queried declarations again printed the standard-three closures.
Its raw SHA256 is
`874dd077565a025db0ba91a526318a27811ed34b9761345f1e934a18d6f437d8`.

Finally `packet7-lake-01` ran the exact nine targets specified in the
scope plan, including the root target and all earlier independent readers.
It exited 0: 4,124 jobs in 10.720707513 seconds. Its raw SHA256 is
`ea45df270a473f445dc16866e3b268ecfe5f5576be1e4c8823ed6a5d75f3edb9`.
All 49 scope source hashes agree before, after and currently. The command
uses valid dependency artifacts and is not a forced clean rebuild.
The original-module warnings remain in the raw output. The independent
new-source strict checks and their actual native closures are separate
evidence. Main-only publication and full immutable readback follow this
completed integration gate; the manuscript theorem remains unproved.

## Checkpoint 2026-12-05T23:16:27.594566+00:00: actual packet 7 readback and later fixed gates

Packet 7 commit `4d3379b332b2ab00283979b8aa3277386fff0542`, single parent
`68ef0ec26210aa910fc44cb3f0dc6615144e8c1d`, tree
`8933c31751e5aa746b6a588905571078e15b1a39`, was installed with expected_sha
and force=false. Its 660 submitted contents (8,766,861 bytes) were fetched
from that immutable commit in full, compared literally, and each Git blob
was recomputed. The delta consists of exactly those owned files. All 498
recursive Git tree byte streams were independently reconstructed. Receipt
`packet7-readback-01.json` SHA256 is
`b8646cd151fa27c41e8f9130104d504c3ec0ac92ef32e0dd8b477dc76643bda3`.
Five fetched source contents were materialized before the exact nine-target
post-readback build: 4,124 jobs, 8.497012071995414 seconds, exit 0; raw SHA
`acc5e2e4f2830b53e6fbc40c3d0a55b02b02adb7fbec7ab471ab2fba12db8046`.
All 49 scoped hashes are equal before/after/current. The actual runner
inventory had 60 local files; later files remain outside that scope.

The exact packet-8 ten-target command completed 4,136 jobs in
24.2126906360063 seconds, exit 0, with 53 scoped hashes equal. Raw SHA
`5b99007ccb5b6606392074894fa4fdfe863aeacb5b334214cb15ba6d9fca1507`.
The exact packet-9 eleven-target command completed 4,139 jobs in
67.8747134150035 seconds, exit 0, with 56 scoped hashes equal. Raw SHA
`af43a25768cdfc505c64f9cd1ffedae3367eb3b593c41ad9520a83c13f8c84d2`.
Both retain their real 60-file environment inventories and preexisting
module warnings. Neither integration result alone establishes publication.
The packet-8/9 builders now also bind the previous manifest to the exact
immutable readback entry and reject later implementation paths explicitly.

UT31 source attempt 02 and independent import 01 exited 0 in
15.110506131008151 and 13.969551521993708 seconds. Attempt 01 remains a
real failure. UT32 source/import attempt 01 both exited 0 in
13.05980524799088 and 13.385767383006169 seconds; each printed the same
standard-three closure, so their equal raw-log hash is expected. UT33
attempt 01 remained a whole-file failure from the redundant tactic after
field_simp. Attempt 02 and independent import 01 exited 0 in
20.741713536990574 and 14.668304749007802 seconds. The same weights are
actually consumed in the Fin 0/M=0 boundary at real and complex targets.

The five-query packet-10 reader's sole attempt exited 0 in
18.964632207 seconds. Source SHA
`fa641a8f27c5b6f4f0d48796594a815243962337926e36cd2f37df41f07b9d0c`;
raw SHA `a57d27e216fb56e698f0ef04a244f111cb5a6ff4b207167a9022c2fb814a726e`;
receipt SHA `4041022597e2012cdf899a214407624f8657c0d9753cf5a774d3b1ec92d6983f`.
Three actual native source/object pairs plus the reader were unchanged.
All five fully qualified queries have exactly the standard three axioms.
The two complete headers match the pre-implementation plan byte for byte.
`AUDIT_TORUS_APPROXIMATION.md` SHA is
`d21c34a23c54e45c0b3065f982cc496c2605e2a8bc248837c16bc7fa32d4a6e0`.
The 61-source integration is separate. These ten local independent scopes
total 182 queries, while seven published scopes total 171 at this checkpoint.
The root target proposition still has no proof term.

## Packet 8 publication checkpoint 2026-12-05T23:23:00.013284+00:00

Commit `114d165353599d0037fba05597528607898ab4da`, parent/expected
`46036e0e7b3177e80ae7e2b70660c2f4256d3c3a`, tree
`3613c6007ceb2272dd1bfacd61459d048db8341f`, one successful force=false CAS.
All 78 submitted UTF-8 files (1,482,182 bytes) matched the immutable full
readback and recomputed Git blobs; exact own delta, 515 binary tree objects
reconstructed. Receipt SHA256 `b99aa2708b7affcd102f708eb3bfd94ee00ea50cafb9342e7e7c9efe6a3bfb80`.
After four fetched Lean sources were materialized, the exact ten-target
post-readback command exited 0: 4136 jobs in 8.018622136994964 seconds.
Raw SHA256 `3677e1ee86a71423380418fdfe6aee51b8471c32baaf4dc2b33efd035ac2325f`. All 53 frozen source hashes were identical
before/after/current. The raw inventory contains 62 current local files,
including later scopes as historical metadata only. Published query scopes
now total 175; the ten separately checked local scopes total 182. The main
theorem remains open. Packet 9's genuine 56-source integration is already
0; its own publication/readback is the next gate.

## Ninth immutable publication and tenth canonical integration checkpoint

Packet 9 is published at `b9bee3773debda321e6c110cda2e4ce3fa0f70e5`, sole parent
`a994be8f5ea5261a788b96f783e41bfbf994c4df`, tree
`e4253c924dc8f33039fed31595d89312cb23286e`. One main update used that exact
expected parent and `force=false`. All 50 submitted files (878,183 UTF-8
bytes) were fetched at the immutable commit and checked literally and by
Git blob; the whole tree has exactly the owned 50-file delta. Rebuilding
532 directory objects from the Git binary format returns the same root.
The readback receipt SHA-256 is
`35b0659ebe332bc796ac0b2d4f9084beba60b2a5dc3098c7278f086665ce9fb3`.
The final manifest SHA-256 is
`c095137bde93134d4b8b02ee95ef66cbf96736d3ae19b09fc9160f3d4a54a0b1`.

After materializing the three actual downloaded Lean sources, the exact
11-target post-readback command completed 4,139 jobs in
9.351137143006781 seconds, exit 0; raw SHA-256
`2ad2297243a5971e800e9c590767a97de467f8b7317dc2dfc9826eeffe5401cc`.
The frozen 56 sources match before, after and current. The runner actually
inventoried 62 files; that inventory is retained without widening the
published scope. The separately frozen scope receipt SHA-256 is
`3d4fc7c9dcc4d60e2f68f53e6ee487eb0d8c23a4bbe7be6729bb2395dde25cc7`.

Packet 10 has now passed its actual exact 12-target command: 4,152 jobs,
38.513079753000056 seconds, exit 0. Raw SHA-256:
`653e4ba37265a24650e5275e7c9094c9c25cc695f7fbaec8e8c15abf5e8bc399`.
All 61 previously frozen scope hashes match before, after and current;
the actual runner inventory is 62. Four separately locked, bounded
canonical prebuilds each completed successfully, including the five native
queries in the consumer. The three producer objects and consumer object
have different bytes from their earlier strict native objects while their
sources are unchanged. Both actual sets and real Lake traces are recorded
in `packet10-prebuild-object-transition-01.json`, SHA-256
`fe70a20a5626ec796121cb047c270232aaff7ae55923e0331216792faa1d7b15`.
No old object is presented as a later canonical object.

The later eleventh reader has a whole-file strict success on attempt 02
(33.809970930 seconds), three exact native queries with only the standard
three axioms, and nine actual direct input hashes equal before and after.
Attempt 01 failed on actual pullback typeclass inference and remains a
failure, with its source and complete raw diagnostic output retained.
This later implementation is outside the tenth publication scope.

## Tenth immutable publication and post-download gate

The tenth packet is published at `72434fcd59c7bdb2bf80658d04a458e937236d13`,
sole expected parent `9ded5c45e50c7af100d8e6199d923ed46fa49285`, tree
`a8ae49751c0cf1277c4160fb4383ff3c8c779dc1`, with one `force=false` main
update. All 82 files (1,400,379 UTF-8 bytes) were fetched in full at that
commit; literal contents and actual Git-blob bytes match. The exact 82-file
change is confined to this window. The 540 reconstructed directory objects
return the same root. Readback receipt SHA-256:
`e8c2a426ca562961795d51e47c45a79881e8a0d3a519a2be3bd4d8766fb2c56f`.
Final manifest SHA-256:
`ca7cdda65bcfa108f6f210c6dd89447e0a724e0f98eabe4c9abf528625b71450`.

The independent audit covers the initial 76-file candidate, SHA-256
`b582f19159b086d4083e7ffdc604a8702711103826e7888e9144f33216245db8`,
and initial manifest `884915d3dfa8184b1e615eef4cdd35acfda60fc695af8b55302763298139f6b3`.
The audit SHA-256 is
`b7991b3c19cdb5cc38661d79eb93a461386c1b3fbe571ab14a3b6c9d55246d55`.
After review, only the audit, the initial candidate/manifest copies and
three precise external-main sync/impact records were appended. The sole
changed manifest field was its expected parent. All audited source and
status-document bytes stayed fixed. The final 82-file candidate SHA-256
is `b531c53e41517a3813b1121b3fcb1061f58f4661c00c886c32af2f914509403f`.

The intervening NewBatch10 update removes only `private ` from its
existing `contMDiff_normalTotalInclusion`. Its source is outside the
138-file project import closure of packets 10 and 11 and the default
entry. `main-sync-48-impact-01.json` records the literal single change and
all of that closure's source digests; public controls and dependency pins
are unchanged. No existing B05 source was rebuilt on a modified foreign
premise.

After materializing the five downloaded Lean files, the exact twelve
targets completed 4,152 jobs in 9.54925535399525 seconds, exit 0. Raw SHA-256:
`284993a983078385710daba1f591a44ffd0448e417efa90230fb57dc48719e34`.
All 61 scope hashes agree before, after and current; the runner's actual
inventory is 64 and is not rewritten to 61. The scope record SHA-256 is
`e362564d3837e17f1802e5fb0f20ead3a39852f73a613098e2eb69b6fe33ed85`.

The eleventh producer canonical prebuild attempts 01 and 02 truly timed
out at 55 seconds, each exit 124 without completion. Their raw logs and
receipts remain. A separately recorded budget allowed only the named
third producer attempt 90 seconds; it completed 3,967 jobs in
73.50616019999143 seconds, exit 0, raw SHA-256
`672eba75a82d420e72dd2243be99129f95429d0b84f627ab413d52aec2117859`.
The source is unchanged throughout. The consumer's canonical gate and
complete thirteen-target integration have separate subsequent evidence.


## Eleventh exact integration before immutable publication

The consumer canonical prebuild attempt 01 timed out at 55 seconds with
exit 124 and no completion; raw SHA-256
`0fd7d3cf9175fa97ca31da98b367ff50050bcc1dbef382503e7231022c1e91e8`.
Its separately recorded 90-second budget permits only attempt 02. That
attempt completed 4,029 jobs in 89.59741088800365 seconds, exit 0, raw
`28322b231fe24b55613b793d6700cfc283809d27a6cf68f8e64d6e05a676f3ad`.
The three own native queries list only the standard three axioms.
Together with the two earlier producer timeouts, every actual failure
remains archived and excluded from the successful-attempt count.

The successful producer and consumer canonical objects differ from their
earlier strict native objects. Their actual bytes and real nonsynthetic
Lake traces are distinguished in `packet11-prebuild-object-transition-01.json`,
SHA-256 `75311e68890a3a63d29e0ce4558c344d115a591e97152764c73bb7d016ab10f5`.
The independently reviewed packing helper permits the two named 90-second
attempts only; it does not relabel older failures or relax any proof gate.

The exact thirteen-target command subsequently completed 4,156 jobs in
74.04204280699196 seconds, exit 0. Raw SHA-256:
`6256e975a07100d514faa282831954170773f7be556ded8387ea72c5b47fc5bc`.
The fixed 64-source scope agrees before, after and current. The runner
actually inventories 65 files, with the later UT35 source outside scope.
That raw inventory is kept intact. The separate scope receipt SHA-256 is
`933cda331dd98caf6fe4748780944fee5bd85ca3dacc0f109b20f525e4444014`.
The current packet still awaits immutable publication, full readback and
the exact post-download command. Main Theorem 1 remains open.


## Eleventh immutable publication and actual post-download gate

Packet 11 is published at `2de2f3e8d384b3edb841d19e9eaebbd993950c5c`,
sole expected parent `7b318b60e5a9b453e08a76d76500ca70d4e5832f`, tree
`1cd0251254eae66d273b900f0504fc3955eead27`, with one `force=false` main
update. All 64 files (1,573,719 UTF-8 bytes) were fetched completely at that
commit and compared by literal content and actual Git blob. The 581
independently rebuilt directory objects return the same root tree. Only
this window's 64 paths changed. Readback SHA-256:
`35c8db59fd750e88a238204ab8f14859f66364946759e4d40d67307bba27a811`.

The initial 58-file candidate SHA-256 was
`c6854f13661f936fed824b6e99d22b7760f82b8b28c578e80848152c62f118d5`,
with manifest `31109dc8a69b26c73d280e0c53974924ab6e5e76063dcc14e0538b327871c1fa`.
The final-selection audit is
`0145d1bd4523cf39bf7008cca24f76c49bd528bbde993936c4ba223e5bfc8954`.
The audit and exact initial candidate/manifest copies, plus foreign-main
syncs 51, 52 and 53, were appended. Only the mathematical manifest's parent
field changed; the other 57 initial file contents remained frozen. Those
syncs comprise 26 B10 files, 70 B03 files and 51 B09 files, with no existing
Lean, owned source, root control or dependency-pin changes. The final
candidate is `2ca9c5c72dc00f8ce30eb17b2271db4ce48e7809ef8e8dba6ae723d8afa8d4f6`;
final manifest is `acc01643eaca1512585a8a904165d6763e86ea5050bc568bbe27b88b556a7048`.

After the three downloaded source files were materialized, the exact
thirteen-target command completed 4,156 jobs in 9.048992454001564 seconds,
exit 0. Raw SHA-256:
`5b081bf6723cf6619ea1ed9ff4f96efae2b448855faf30ae1a605edfe2573226`.
The 64 selected hashes match before, after and current. The actual runner
inventoried 67 sources; the three subsequent material-norm sources are
explicitly outside this published scope. Their inventory also did not
change during the run. Scope receipt SHA-256:
`8abc3f4964d5cd66fd6fdf32267811ae39f8ad1f8ca19ad2f5ce4b7c0cc9a359`.

## Twelfth native proof and fixed canonical scope

UT35, UT36 and the two material-norm consumers have 15 actual strict
processes, retained with their exact sources, receipts and raw output:
UT35 producer/import exits 1,0,1,0; UT36 exits 1,0,1,0; C1-only exits
1,0,0; final combined source/import exits 1,1,0,0. The seven failures
remain failures. The C1-only stage does not add a duplicate query count.

The accepted combined source is
`0e11e5ee1606f1c2af5ac5df700dbee714fa11db62988dbd0128fe543ac0b0b8`.
Source attempt 03 exited 0 in 16.689362933000666 seconds; the separate
full-header import exited 0 in 15.148534564999864 seconds. Both raw logs
are byte-for-byte identical, SHA-256
`8ec41b722660a926e0d2f34424948787a0ce33548f1612ef9627e27d5dd326a4`.
All four prescribed names occur once, each with precisely the standard
three axioms. Both public heads and the C2 private atlas context agree
with their plans; the original C1 declaration and proof remain verbatim.
The independent audit SHA-256 is
`f78a5c5fdcc164c169c45f94c94ca01935bc8326405667b7e990eff3008eaa57`.

After aggregate registration 7448317333 was read back, its exact three
imports were created with SHA-256
`923dbd2a42cfa85f32c44ba99e5a49521f353b8528848b9297c6382ad7a4f80a`.
All 64 inherited sources were compared with the immutable eleventh tree;
adding four new paths fixes 68 selected sources. The pre-Lake scope
receipt is `a746b3f12dbf8c3b418e49164bba83fed4c988ac6f97b7335e69e207e1acac7a`.
The three canonical objects now have successful actual Lake traces, and
the exact fourteen-target build has passed. Remote publication and
post-download verification remain subsequent gates. The local query
count is 189; the published count is 185 at this checkpoint.


### Actual twelfth canonical gates

Each prebuild used the registered 55-second bounded command under the
one shared outer compiler lock. All three completed without a timeout:

| Module | Jobs | Actual seconds | Exit | Raw SHA-256 |
| --- | ---: | ---: | ---: | --- |
| `OperatorNormContinuity` | 2100 | 9.876091668003937 | 0 | `aec08a0fd48ea003e67ca81daaf0ab722079df5f83cd5f5b30c24a29969e9cf3` |
| `PullbackHomAtlas` | 2911 | 44.19574341199768 | 0 | `fc82d0cc8cac4c503eb7f63fb6433a77eb4a8f70f46253bd73c42e3a4d4a67fe` |
| `ChecksMaterialOperatorNorm` | 2914 | 38.8069881679985 | 0 | `5a9d8413f9735cfeb080bd1c0aa9cb2879d6cea8131f878bfcc6a31ee6b4dc21` |

The generated canonical objects are recorded separately from the earlier
strict native objects. Actual nonsynthetic Lake traces bind each module,
its original source command and its olean, ilean and C output hash marks.
The transition receipt is
`a39ee0cac223be0de7871260c96859d3d69debf32fa9b1cbb0d3850cfcee88cc`.
Ordinary-import compatibility messages and replayed earlier warnings
remain in the raw Lake logs; these logs are not represented as the
warning-free independent strict calls.

The exact fourteen-target `packet12-lake-01` command completed 4,160 jobs
in 108.92343106900807 seconds, exit 0. Raw SHA-256:
`8a396812def6c24c5087cbcf66e6c6e96e62cc4e8c192adb1e3fc9111de9b6af`;
actual process receipt SHA-256:
`d6dac525ec74ee12019d3607836b35d055439af02e683a668cb548c7f6e73bbd`.
The fixed 68-source map agrees before, after and currently. The raw
inventory was 68 before and 69 after because the separately registered
`ChecksMaterialPolynomial.lean` was created during this call. That source
is excluded from this packet and this command does not certify it.
The richer scope receipt has SHA-256 `a7595e58956f6b7a8f73e03c8d5187933305f4e85cd83efb2dcfa1513fe27aa9`.

The five separately archived custom Python runners describe eleven of
the original fifteen calls. Those Lean receipts record commands and
inputs, not the runner file hashes at invocation time; the five archive
digests are explicitly separate evidence. All four UT36 calls remain
covered by their actual generic-runner receipts. The final packing helper
`19ce267821131d8c07c118994b48c0b1edf1f36c9f356298a8863a78295c7b08`
has two independent static review receipts,
`686a60e7b289c4bfa4b63e8ea9cccfed391c0c089e67465f6c4e4e81dd8d5101`
and `82446589a9b48c5ad5a950938301f6199fa50c5de3e587e532cb3ac0f83b45d4`.
Static review alone is not publication or post-download verification.


Before the initial twelfth candidate, the next 67-file B03 publication at
`f0c850cff2b84692d17d762f44a7e0209e06e466` was synchronized. The first
exact-blob search found 66 files and exited 1 because the original
`CompactParametrix/DAG.json` bytes were no longer in a local checkout.
The file was fetched at that immutable commit, its UTF-8 Git blob verified
and its exact bytes written. The next synchronization matched all 67
files, exit 0. Both the first failed synchronization and the actual
immutable-download recovery are retained; neither is a Lean result.
No existing Lean source, root control, pin or owned path changed.
