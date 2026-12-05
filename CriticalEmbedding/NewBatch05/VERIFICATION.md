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
