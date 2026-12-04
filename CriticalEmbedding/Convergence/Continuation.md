# Window 9: actual convergence continuation

This continues the published quantitative-kernel proof at `30676dd7be8eb291d098ab7e43e70dc29ea32e38`.
The next synchronized main was `2734904cf1c66bfe4403bc1f542aadd75517e29f`;
its 14 changed files were fetched and checked against their Git blob hashes.
The next presubmission sync was `0577312e4abd5a7891a4d02c24dfb2584d6b885b`
(180 further changed files fetched and blob-verified). After main advanced
during the first compare-and-swap attempt, the final lease base was
`df343ac9b44a6fa1f4fa945135abcc748b3e87dc`; all 53 changed Incidence files
were fetched and blob-verified, and `lake build` was rerun successfully.
The failed attempt was not counted as publication. A subsequent presubmission
read found `e795b53505781db33b82360221816394f35036cc`; its 14 changed Foundations
files were fetched and blob-verified before recompilation and the next lease.
Only `CriticalEmbedding/Convergence/` is changed by this window.
The common entry point, Lake files and common DAG remain unchanged.

The fixed paper remains
`global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`.
The claims below concern the actual new Lean proofs, not a proof of Theorem 1.

## What is now proved

| Paper location | Actual declarations / files | Result and remaining scope |
|---|---|---|
| 3424–3444 | `KernelScaling`, `ConvolutionBounds` | The actual signed kernel scales its support by the positive width, preserves mass and L1 cost, and has the required scaled moments. Its actual convolution is identified with the fixed-template Bochner integral. |
| 3440–3455 | `nativeConvolution_low_jet_le`, `nativeConvolution_shifted_gain` | Derivatives of the same integral give a low bound using its L1 norm, or a high bound using the actual kernel derivative integral. The template is elected before the target Banach space, data and width. |
| 3440–3455 | `ChartSmoothing`, `ChartBounds` | Actual maximal-atlas cutoff extensions, a genuine smooth partition, positive common sampling width for a fixed finite atlas, smooth global ambient output, and C3 estimates in observing charts. `atlasC3Cost O P D` uses local overlap and partition/transition bounds, not the total number of charts. Uniform O,P,D for the paper's rescaled geometric family still have to be supplied by I03. |
| 3424–3444, 3542–3556 | `MomentCancellation`, `Approximation`, `UnifiedEstimates` | The explicitly chosen `smoothingKernel d M` has all continuous homogeneous moments through M+2. Banach dual separation proves vector moments for this same kernel. Actual Taylor integration proves a derivative error with source order n+1+j. Tensor components have the power M-i, including the separate i=M endpoint; differentiated displacement has M+2-i and source order M+3. |
| 3556 | `BufferedApproximation` | The outer cutoff is removed by equality of the actual integrals on an open sampling neighborhood, hence by equality of all their jets. Bounds concern the unmodified local input. |
| 3441–3444 | `TensorSymmetry`, `ChartTensorSmoothing`, `ChartTensorSymmetry` | The actual Bochner integral commutes with flipping continuous bilinear forms. Signed convolution, two-slot pullback and weighted finite fiber sums preserve symmetry. The actual double Hom tangent-bundle convolution is globally smooth, and its observing-chart transition is precisely `B.bilinearComp Dtransition Dtransition`. The same assembled operator is proved globally smooth and fiberwise symmetric, with actual integrability of every local convolution term. Quantitative tensor transport is the next isolated step. |
| 3520–3540 | `ErrorTransfer`, `PhysicalTransport` | The existing checked exact metric-transfer identity is bounded in an actual observing tangent frame J. The cross term costs exactly `2 * norm(dWerr ∘ J) * norm(dV ∘ J) * norm(v) * norm(w)`. The actual manifold cross tensor's chart derivatives obey the proved binomial Leibniz bound, and its weighted cost is `2 * 2^i * norm(v) * norm(w) * A * B`. This introduces no global norm or global frame on the tangent bundle. The original prescribed g and the same correction V are retained; the complete high-order transfer assembly is the next step. |
| 3302–3331, 3670 | `nativeConvolution_affine_transport`, `physicalIncrement_jet_norm` | True affine coordinate scaling changes the kernel width to s*b. The actual physical increment s*μ*V(s⁻¹*(x-c)) has derivative norm factor s*μ*(s⁻¹)^j. Nonlinear chart transitions still incur their own derivatives. |
| 2291–2306, 3302–3331 | `native_originalResidual_apply` | The genuine maximal-atlas chart, actual manifold derivative and given g satisfy the original residual's s⁻² covariant pullback identity. The metric is the independently supplied g, without a debit replacement. |
| 3474–3516 | `Scales` | The real powers, previous-block exponent, special first operation, ceiling/floor grades, grade domination, amplitude closed form, amplitude decay and cofinal observed grades are proved. In particular, the incoming exponent is zero only at global operation zero. |
| 3628–3670 | `BlockSchedule` | Finite failed prefixes and uniform positive-power high estimates yield a forced finite exit. Dependent recursion concatenates the actual nonempty finite segments into one state sequence. Each operation is legal, its first successful test is exactly its block boundary, and its observed grades tend to infinity. Entry geometric bounds and summable quotas give summability of the control of that same sequence. Geometric producers of the step relation and entry bounds remain to be instantiated. |

## Same objects and quantifier order

`smoothingKernel d M` is chosen from a proved finite-dilation construction.
It depends only on d and M. The low bound, derivative gains and both Taylor
errors in `UnifiedEstimates` use this function, so they do not identify two
unrelated existential witnesses. The target Banach space can subsequently be
the ambient displacement space or the space of continuous bilinear forms.
Kernel derivative constants are finite after M and the derivative order have
been elected. The uniform low constant uses only the L1 estimate at most 2.

The cutoff theorem uses its plateau on the entire integration buffer. The
chart theorem differentiates only the locally active partition terms and
prices the genuine transition map in the observing chart. Existence of a
finite atlas for a fixed compact manifold does not establish a uniform
physical-atlas bound as s varies; the latter obligation remains explicit.

The block theorem does not assume a pre-existing infinite legal history.
Its premises are finite-prefix continuation, a common finite exit bound at
each attained start, and legality of the next start after passing the test.
The paper's analytic estimates are still needed to discharge those premises
for the actual geometric correction. The scalar construction cannot be
substituted for that missing geometric producer.

## First still-unclosed interfaces

At the global paper order, the installed-reference producer at 3333–3351
and 3457–3470 remains unavailable: from the independent original smooth
positive metric and the absolute admissible coefficient class, after the
finite orders and first threshold have been elected, it must produce the
same physical reference, s, μ, true-normal data, normalized original defect
and height reserves. It must do this without moving the dimension threshold
after the choice of the manifold or imposing parallelizability.

Within the local smoothing subgraph, the next unclosed quantitative claim
is the full covariant two-tensor C3 bound in the actual observing Hom-bundle
coordinates, with the two actual tangent transition factors and the I03
uniform atlas prices. The ambient C3 bound, actual globally smooth
Hom-bundle operator, its true two-slot observing transition and pointwise
symmetry and integrability are already proved for the same operator. Its
quantitative tensor transport is being connected without installing a
candidate in the public entry.

For L03, the Euclidean Taylor discrepancy and its plateau adapter are
proved. The next steps are the observed-chart sum of these discrepancies,
including partition and both tensor-transition derivatives, and the
complete transfer assembly using the now-proved weighted Leibniz bound
for the actual cross Gram term. The simultaneous
finite correction estimates in Q04 still need an actual producer.

For L04, the next missing producer is the actual sequence of smooth physical
increments satisfying these proved block controls. Once those exact maps
have the buffered physical chart estimates, the pinned
`GlobalEmbedding.Offline.smooth_repair_series_metric_limit` applies to the
same series. Its application and the original-g metric/embedding endpoint
must not use a different sequence or a replacement metric.

## Actual verification and reproduction

The recovered runtime is Lean 4.35.0, compiler
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib stays at
`56a005855ea17e0b0958f73ec801ae140b0a1679`; the reused export stays at
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The new source reuse inventory
records exact Git blobs and SHA256 values. Mathlib is Apache-2.0; the export
has no blanket license found, as already recorded in `REUSE_AUDIT.md`.

The original transient runtime was reclaimed between turns. Its earlier
successes were not counted as current runs. The current logs contain actual
recompilation, including failed attempts followed by corrected successes.
Every successful local source invocation uses one Lean thread and
`-DwarningAsError=true`. Historical failed elaborations can print a temporary
`sorryAx` in their error output; no such closure is accepted as a proof.

The first continuation batch contains 15 proof files and a 127-declaration
axiom query, recorded in `ContinuationManifest.json` and
`Checks/ContinuationAxioms.lean`. The prepublication `lake build` exited 0
on the synchronized source. That default target still imports only the
existing target declaration; it does not prove Theorem 1 or replace the
explicit independent compilation of these isolated proofs.

With the shared pinned runtime at the path used in this session:

```sh
python CriticalEmbedding/Convergence/Checks/compile_continuation.py \
  --shared /workspace/scratch/17c4b3643eda \
  --log-tag reproduction-continuation \
  CriticalEmbedding.Convergence.Checks.ContinuationAxioms
```

The runner serializes compilation, checks the actual import closure, reports
missing caches, and writes its own outputs rather than modifying shared
source. It records source hashes, exact commands, exit codes and axiom output
in `Logs/Continuation/`. Add `--fresh` to rebuild the narrow source closure.
Publication uses the fresh main as parent with expected SHA and no force;
the remote file-by-file readback and actual recompilation are recorded
separately after publication.

This batch is a saved intermediate research result. Work continues in the
same owned path. The global theorem remains unproved, and neither an
interface freeze nor an isolated successful build is treated as completion.
