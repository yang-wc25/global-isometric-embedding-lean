# Window 9: actual atlas errors and one finite history

This is the second actual continuation packet, following the published
`b35920652df7a16868f84d9b1f358a2be19795d9`. That packet's 72 files were read
back individually with matching content and Git blobs; its 15 proof sources
and 127-declaration query were independently recompiled after publication.
All 16 strict commands and the actual default `lake build` exited 0. The
original logs and machine-readable readback receipt accompany this packet.

Before this packet, main was synchronized to
`490bbbf03622de3e7bd4edfe4cecd211e318dada`. All 224 changed Endpoint,
Installation and Stress files were fetched and verified against Git blobs.
A subsequent sync to `62a0825d10124937078163498d8f5600868cf8fd` verified
30 further published Incidence files and reran the actual `lake build`.
No unpublished sibling sources were copied. Later lease changes, if any,
are recorded in the publication receipt. Only this window's owned
`CriticalEmbedding/Convergence/` path is changed; public interfaces, Lake,
the common DAG and the root entry remain untouched.

The paper is still exactly
`global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`.
These are proved intermediate results. The unconditional Theorem 1 is not
proved by this packet.

## Actual new proofs

| Source | Fixed paper | Proved result |
|---|---|---|
| `Smoothing/ChartTensorBounds.lean` | 3440–3455 | The actual double-Hom tensor smoothing is estimated in one observing `chartAt`. Both true Jacobian slots are differentiated. The C0 convex partition bound has no total chart-count factor. Higher jets use local overlap, partition derivatives and actual transition derivatives, with an explicit constant independent of width and source magnitude. The high-gain constant retains the finite derivative integrals of the same kernel. |
| `Smoothing/ChartTensorLowBounds.lean` | 3440–3455 | The same tensor operator has one C3 price `tensorAtlasC3Cost O P J`. This uses only kernel L1 at most 2, source jets through order 3, the genuine cutoff plateau and transition derivatives through order 4. No positive derivative of the kernel or negative power of the smoothing width appears in that low constant; it is therefore independent of moment grade. |
| `Smoothing/ChartTensorFrames.lean` | 3302–3331, 3441–3444 | For any actual maximal-atlas chart, its forward and inverse manifold differentials give mutually inverse continuous linear frames. The change of frame is exactly the derivative of the chart transition. Both slots of an arbitrary covariant form reconstruct correctly; the coordinates agree with the existing `chartAt` Hom trivialization, and smoothness of the actual bundle section gives smooth coordinates in the arbitrary chart. |
| `Smoothing/ChartApproximation.lean` | 3541–3556 | The actual ambient discrepancy subtracts the partition reconstruction on its entire germ, before differentiating. Only indices active at the observation center enter. The outer discrepancy is required smooth only on its actual chart target. All derivatives landing on partitions and coordinate transitions are estimated there. The full displacement Taylor estimate includes order zero, which is needed when derivatives land on the partition. |
| `Smoothing/ChartApproximationBounds.lean` | 3548–3556 | All sampled Taylor segments of the unit-support kernel stay in the actual doubled-radius plateau. For the same `smoothingKernel d m` and original smooth map, the assembled ambient error at derivative order n is bounded by `atlasJetCost O P D n * (2 * B * b^(m+3-n))`, for n at most m+2. Lower discrepancy orders are absorbed using b at most 1, after the true reconstruction has been subtracted. |
| `Smoothing/TensorJetEvaluation.lean` | 3541–3569 | Fixed-slot evaluation commutes with the actual tensor jet. Uniform bounds on all two-slot scalar jets recover the full continuous bilinear tensor jet operator norm without loss of constant or derivative order. A positive-width weighted version is proved for the very same coordinate field. |
| `ErrorTransferJets.lean` | 3520–3569 | The original prescribed metric and actual updated map `F + mu*V` satisfy the high-order transfer identity and the complete binomial cross bound. From the two input moment errors and the comparison/velocity estimates for that same V, every i at most M has defect at most `(C+R+2*norm(v)*norm(w)*2^M*A*B) * h^(65/32+1/64)`. Actual incoming/outgoing exponents cover the first step and block switches. |
| `ScaleDecay.lean` | 3569–3579, 3598–3607 | Actual positive powers yield the placement and high-derivative costs. The higher table is summed over the actual finite prefix, with the outgoing width divided by each earlier width. For positive derivative order the sum retains an additional outgoing-width factor. The constants are independent of prefix length. |
| `PrefixBudget.lean` | 3636–3656 | The finite geometric quotas sum exactly. From only the attained finite prefix, the actual amplitude recurrence and its step prices, every earlier position's total variation is below `rho/4`. The last block may be unfinished and have length zero. No assertion about future operations or an infinite sum is used to justify the current prolongation. |
| `PositionHistory.lean` | 3591–3607 | The actual finite recurrence of one W and its installed V gives the exact finite sum of their jets in the same observing map. The weighted derivative-of-velocity inputs are converted to the required position jet order. Zero and positive high-order indices receive their distinct correct bounds. |
| `GradientTable.lean` | 3591–3614 | Compactness and actual smooth starting jets produce the starting price. A common full weighted gradient table is then selected before every finite continuation, operation count, point and requested grade. Low derivatives use the protected C3 table; higher derivatives follow from the same actual velocity history. Empty compact buffers are allowed. |
| `PhysicalResidualBounds.lean` | 3664–3684 | Genuine inverse-chart tangent surjectivity and finite basis expansion turn finite component bounds into eventual bounds on every original tangent pair. For the same physical Fseq and independent g, `delta_j=mu*sqrt(h_j)` tends to zero and `g-gamma(Fseq_j)=delta_j^2*H_j` is proved. The next-step normalized residual retains `C*h_j^(1/64)`. No dimension-positivity, connectedness, orientation or global frame is added. |

The kernel is still elected only from dimension and grade. Both target
Banach spaces, every width and every later input use that same elected
kernel. A bound on the source's order m+3 is what pays the ambient
approximation; this is not replaced by a lower-order assumption.

For the paper's differentiated displacement, put n=i+1 in the actual
ambient estimate and substitute b=u*h^epsilon and B=u^(-m). The remaining
power is exactly `u^2*(v/u)^i*h^(epsilon*(m+2-i))` after multiplying by v^i.
The scalar transfer proof consumes that order and the same V. Constants
for actual chart derivatives remain explicit; no uniform geometric atlas
construction is inferred merely from compactness of a fixed chart family.

## Precise open interfaces and continued work

The new arbitrary-chart frame theorem does not yet construct the entire
arbitrary-chart tensor smoothing operator or its uniform quantitative
family. The currently proved tensor operator and its low/high estimates use
the selected `chartAt` charts. The actual extension to arbitrary physical
material charts is being proved in a separate owned module.

The ambient partition moment discrepancy is now proved. The next local L03
step is the analogous *actual tensor discrepancy*: subtract the same
partition reconstruction of D, transport the local convolved difference
through both actual tangent slots, and apply the same kernel's M-i Taylor
bound, including the i=M direct endpoint. A definition of such a map or a
hypothesis repeating its desired error bound is not that proof.

The scalar high-order metric transfer and the tensor norm reconstruction
are both proved; the actual linear tensor-section carrier still has to be
connected to the continuous coordinate carrier in the same chart before
claiming the assembled full tensor norm estimate. The finite correction
producer must furnish all velocity and comparison estimates for one V.

The L04 results now avoid a circular appeal to future infinite summability.
They still require the geometric legal-step producer and the actual low
C3 protection for each finite prefix. The installed-reference, normal,
coefficient and uniform physical-atlas conditions must belong to that same
original-g construction. GradientTable's price precedes the continuation;
it does not manufacture an admissible geometric continuation.

The synchronized upstream evidence is more precise than a blanket missing
installation statement. Installation now proves an actual single initial
critical graph *from* `Reference.Draft.approximationContract`, as well as
actual slow-radius and normal-polar response leaves. Its published
`Continuation.md` still identifies the same-family coefficient election at
TeX1971–1993, the H5 debit, Reference's `heightExists` and the H2 contract
producer as open. Its I04 full divided second array and moving-record
membership are also open. At this window's incoming boundary, the one
installed reference after the elected finite orders/thresholds in
TeX3333–3351 and 3457–3470 therefore remains unconstructed. In the full
paper order, the Reference producer already remains open at TeX81–93.
None of these obligations is promoted to a new axiom or to a premise of a
claimed unconditional main theorem.

Endpoint's newly synchronized `physicalSeries_embedding` and its
increment/derivative-budget versions are genuine consumers of the same
physical series and original metric. The new PhysicalResidualBounds
supplies exactly the residual-side ingredients from actual chart bounds;
the operation construction, buffered all-order derivative controls and
height charges still must be discharged for that same series.

## Evidence and reproduction

Lean remains 4.35.0, compiler
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Mathlib remains
`56a005855ea17e0b0958f73ec801ae140b0a1679` (Apache-2.0), and the reused export
remains `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The existing exact reuse
inventory and its no-blanket-license-found limit remain unchanged. This
packet also directly uses Mathlib's fixed-source iterated-derivative
composition, product and operator-norm declarations through the declared
pinned import closure.

`ContinuationNextManifest.json` lists the twelve exact source hashes and
83 public declaration queries. Individual successful development logs and
the independent aggregate query record actual `-j1 -DwarningAsError=true`
invocations. Failed attempts remain named as failures; their temporary
elaboration `sorryAx` diagnostics are not accepted proof closures.

```sh
python CriticalEmbedding/Convergence/Checks/compile_continuation.py \
  --shared /workspace/scratch/17c4b3643eda \
  --log-tag reproduction-next \
  CriticalEmbedding.Convergence.Checks.ContinuationNextAxioms
```

Use `--fresh` for a narrow import-closure rebuild. The synchronized default
`lake build` also runs separately; the public root still imports the target
proposition, so that command alone is not evidence of the main theorem.
Every publication retains the exact expected parent SHA and `force=false`.
Each resulting file is read back and recompiled after publication, and the
noncircular postpublication receipt is saved in the following packet.
