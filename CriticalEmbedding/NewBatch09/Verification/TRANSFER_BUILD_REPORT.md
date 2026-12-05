# Transfer build report: TR1–5

## Frozen inputs and real commands

Base main: `503412ca3a8185d22246ae2d2cffee9ab0a7abe5`.
Lean: 4.35.0, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
The unchanged Lake pins are Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`
and globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.
The actual verification process acquired the existing shared compiler lock;
no other team's process was interrupted.

The finite runner was invoked as follows:

```sh
python CriticalEmbedding/NewBatch09/Verification/verify_transfer.py \
  --include-normalized --tag transfer-third \
  --base 503412ca3a8185d22246ae2d2cffee9ab0a7abe5
```

It actually ran:

```sh
lake build CriticalEmbedding.NewBatch09.Transfer.Checks \
  CriticalEmbedding.NewBatch09.Transfer.NormalizedChecks CriticalEmbedding
```

The Lake process completed 3874 jobs, exit 0, in 17.71 seconds. It retained
module-system migration warnings. It was followed by five separate Lean
processes using `-j 1 -DwarningAsError=true --root=<repo>` with actual local
olean/ilean outputs, in this dependency order:

| Module | Exit | Seconds |
|---|---:|---:|
| FiniteMaterialCharts | 0 | 3.85 |
| BlockResidualBounds | 0 | 3.91 |
| Checks | 0 | 2.81 |
| NormalizedMaterialBounds | 0 | 3.41 |
| NormalizedChecks | 0 | 2.36 |

The full absolute commands, timestamps, source hashes, runner hash and raw
output hashes are in `../Logs/transfer-third/receipts.json`. They show the
same five source hashes before and after each command. The audit independently
recomputed the source and raw-output hashes and matched all fourteen exact
axiom names in both Lake and fresh strict output. Each result has exactly
`propext`, `Classical.choice` and `Quot.sound`.

## Actual failed attempts retained

`transfer-first` stopped on the producer's operator-norm nonnegativity
elaboration. The subsequent source uses the actual continuous linear map's
`opNorm_nonneg`. The original runner and failed process output are retained.

`transfer-second` built the producers but failed an independent stage-boundary
regression. The arithmetic proof had to identify `entry r.succ` explicitly
with the expression `entry (r+1)` used in its goal. That failed check's Lean
error-recovery output contains `sorryAx`; it is a failure transcript, never
an accepted proof or successful axiom receipt. The third attempt recompiled
the corrected check and its successful output contains no `sorryAx`.

## Mathematical and publication limits

This package proves transport and normalization consumers. It assumes the
same physical iterate's true material full-tensor estimates or its actual
h-normalized table. It does not construct Q04's actual correction or a
uniform table for it. The actual initial independent metric, chart family,
block indices and same physical successor are retained. History-cross and
quadratic terms must already have been paid in the outgoing estimate.

The ordinary `MetricHistory` array is divided only by mu squared. Its bounded
norm alone does not supply TR5's additional inverse h factor. The published
low-defect comparison bounds at prescribed slots also require their genuine
full-tensor and history-transfer producers before reaching TR5.

The unchanged root target is still only a proposition definition. Explicit
root build success is not Theorem 1. NS/PN candidate sources, results and
incomplete attempts are outside this release scope. The same three direct
agents continue on those previously registered edges.
