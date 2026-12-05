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
