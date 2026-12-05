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
