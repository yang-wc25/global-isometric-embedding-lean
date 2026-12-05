# Actual verification of finite normalized shape rows

## Scope and actual successful run

FR1–4 is the five-source fifth B09 package. Its successful finite run used
base main `120685f9871f2ea2749b47fc8d7c8286dee0f8dc`, the unchanged Lean 4.35.0
and pinned dependencies, and `/workspace/shared/critical-lean-build.lock`.
`Logs/frame-second/receipts.json` preserves the actual command arrays,
timestamps, five frozen source hashes and runner hash. All six commands
exited zero and each checked the same source hashes before and after running.

The first actual command was:

```sh
lake build CriticalEmbedding.NewBatch09.Normal.FrameChecks CriticalEmbedding
```

It completed 3770 jobs in 7.32 seconds. Five separate fresh Lean processes
then checked the actual sources with `-j 1 -DwarningAsError=true`, explicit
repository root, and local olean/ilean outputs. The complete Lake log retains
its module-system migration messages; this is not a warning-free Lake claim.

| Actual process | Exit | Seconds | Full raw log SHA-256 |
|---|---:|---:|---|
| `lake` | 0 | 7.32 | `ed71ec58c512a6b1b60b5d7dbbf8fc65b0b100cc140912289a46fa93f259b675` |
| `strict-FrameShapeRows` | 0 | 13.07 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `strict-StrengthenedFrameShape` | 0 | 3.30 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `strict-FrameNormalStrain` | 0 | 12.15 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `strict-WeightedFrameStrain` | 0 | 4.93 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `strict-FrameChecks` | 0 | 3.04 | `efc74101ace96ecf7ff40fff5b3c0e9d95c54e0eb87bd2b031d029ecf4a2c08c` |

## Exact independent coverage

The five actual files are FrameShapeRows, StrengthenedFrameShape,
FrameNormalStrain, WeightedFrameStrain and FrameChecks. They contain ten
public producer definitions/theorems and one independent empty-family
regression. Thirteen actual `#print axioms` queries cover those eleven and
two reused exports, the original divided donor row and B08's finite-sum
weighted derivative estimate. The reviewer matches each query by name and
source line to the complete Lake output and the fresh strict check output.
Every actual result contains exactly the three standard axioms `propext`,
`Classical.choice`, and `Quot.sound`.

`Logs/frame-audit.json`, `Logs/frame-source-scan.json` and
`Verification/validate_frame_normal.py` preserve the independent process,
source and query audit. The first successful receipt has SHA-256
`d308c2e67dc4f8049cacfb8c1e0baf49c4e5cc4f28671102ca2158679402dc4a`.
The strict FrameChecks output has SHA-256
`efc74101ace96ecf7ff40fff5b3c0e9d95c54e0eb87bd2b031d029ecf4a2c08c`.
All public signatures and mathematical boundaries are in
`FRAME_NORMAL_AUDIT.md`. The sources of the later IL graph are excluded.

## Failed first attempt retained verbatim

`Logs/frame-first/` records the actual first Lake exit 1 after 56.04 seconds.
All four producer modules built. The empty-family regression in FrameChecks
hit a typeclass search heartbeat limit at the full bilinear operator target.
That failed elaboration printed an error-recovery `sorryAx`; this is not an
accepted theorem or successful query result. Before any edit, all five exact
source files and the runner were copied and matched to the original frozen
hashes in `source-snapshots.json`.

Only the check proof changed: explicit local dual/form norm instances and
slotwise evaluation of the genuine zero displacement avoided the expensive
implicit search. Its theorem type and all thirteen queries were unchanged.
The four producer sources were unchanged. The second complete Lake and all
five fresh strict checks then passed as recorded above.

## Exact synchronization and scope

The later synchronization to main
`b74fc0943d1597a7ea45ca996b894b68a3b8a6b0` copied 40 exact Git blobs.
No existing Lean production file, root entry, Lake configuration, package
pin or B09 input changed. `Logs/main-sync-b74.json` records the full sync.
This synchronization is not described as a new compiler run. The unchanged
root still imports only the definition of the target proposition.

The verified full tensor bound uses genuine coefficient and absolute
normalized shape-row tables. Its whole-window weighted budget is
`2^(J+1) * sum_i C_i * R_i` for positive delta, with no delta<=1 condition
because both factors have already been weighted. It does not produce those
tables. Strengthened frame readings use the adjoint of strength; replacing
that adjoint by strength requires explicit self-adjointness. Genuine normality
and differentiability on the open window remain necessary. The historical
cross term, quadratic self-Gram, Q04 correction, original residual-to-zero,
embedding separation and Theorem 1 remain open.
