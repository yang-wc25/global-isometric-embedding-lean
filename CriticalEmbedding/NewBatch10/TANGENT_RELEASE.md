# Verified tangent cancellation and two-column inverse

This page records the 12-declaration release at `7181940`. The subsequently
verified whole-bundle extension and its 24-name combined audit are documented
in [the extension status](EXTENSION_STATUS.md). The scope and original evidence
of this earlier release remain as recorded below.

This release adds **12 distinct public declarations** to the previously published
46-declaration core. It supplies a formal tangent injection into exactly
`E (2*n-1)` from a given ordinary stable splitting, together with the full
fiberwise two-column inverse and an independent Gram check. It does not construct
the initial stable splitting or assert the prescribed-metric main theorem.

## Exact release scope

| Source | New public declarations | Actual verified result |
|---|---:|---|
| `ObliqueTangentCancellation.lean` | 3 | Same smooth critical tangent injection from joint stable data, restricted stable evaluation, or full stable bundle evaluation. |
| `TwoProjectedStableEquiv.lean` | 8 | Entire left factor identified with the common perpendicular; explicit original-coordinate inverse, continuous version, and smooth inverse evaluation on fixed Banach models. |
| `CancellationChecks.lean` | 1 | Raw Gram minus the two actual normal components, on the same witnesses produced by the tangent cancellation. |

The exact endpoint for the full smooth stable input is
`exists_critical_tangent_injection_of_full_stable_bundle`. The auxiliary bundle
may be nontrivial. Its input is the actual smooth total-space evaluation of
`e x : ((TangentSpace I x × U x) × (ℝ × ℝ)) ≃ₗ[ℝ] E (2*n+1)`.
For a compact smooth source and `2 ≤ n`, its output is one family
`D x : TangentSpace I x →L[ℝ] E (2*n-1)` whose actual tangent total-space
evaluation is smooth and whose fibers are injective. No global tangent frame,
orientation, connectedness or nonemptiness is assumed.

For the stronger coordinate-bearing endpoint, the reconstruction and metric
identities use the same two orthonormal fields, synthesis `S`, projection `Q`,
and tangent map `A`:

```text
D_x = S_x* ∘ Q_x ∘ A_x
S_x(D_x v) = Q_x(A_x v)
⟨D_x v,D_x w⟩ = ⟨Q_x(A_x v),Q_x(A_x w)⟩.
```

Projection can change the unprojected Gram form. The added regression theorem
states the exact difference using the two normal components. These conditional
formal-injection statements are distinct from an actual immersion and from
prescribed metric equality.

## Actual verification

All three release sources have actual strict `lean -j 1
-DwarningAsError=true` exit code zero. `TwoProjectedStableEquiv` printed eight
standard axiom closures; `ObliqueTangentCancellation` printed three;
`CancellationChecks` printed those same three plus its one new check. The 15
printed reports therefore cover **12 distinct names**, each with only
`propext`, `Classical.choice` and `Quot.sound`.

The actual prerequisite command was:

```sh
lake build CriticalEmbedding.NewBatch10.TwoProjectedStableEquiv \
  CriticalEmbedding.NewBatch10.CancellationChecks \
  CriticalEmbedding.Foundations.Phase1.BundleHomOperations \
  CriticalEmbedding.Foundations.Phase1.StressMetric
```

It returned exit code zero and `Build completed successfully (3213 jobs).`
The exact commands, timestamps, source hashes and raw output are preserved in
[the tangent strict receipt](verification/extensions-2026-12-05/oblique-cancellation-1.json),
[the dependency build](verification/extensions-2026-12-05/extension-dependencies-1.json),
and [the first serialized strict round](verification/extensions-2026-12-05/round-1/receipt.json).
That round continued beyond these verified sources and failed on a generic
total-space candidate; its failure is retained and is not counted as a success.
The [independent subset audit](verification/tangent-release-audit.json) fixes the
three-source whitelist, the 12 names, and the complete 25-module project import
closure. Those imports contain no unverified total-space candidate.

The first core was published at
[`fd305bfd`](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/fd305bfd033c7263af928a9a93cc68c01304e10d).
Its [19-file complete readback](verification/core-publication-readback.json) is
archived here. This release does not change its eight source modules or its
`All.lean` and `Checks.lean` entries. B02's coordinate producer is published at
[`39fa74c5`](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/39fa74c5c73065ee001b42b4e853d0925110895f).

## Ongoing work and ownership

The generic smooth total-space trivialization has separately passed its strict
check. The whole-bundle consumer and the common-choice tangent restriction
remain under verification and are not released as proved sources in this
package. The separate 24-name aggregate is excluded as well.

B02 owns the subsequent stable-input-to-immersion and strict-seed adapter under
[HB7](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7442018865).
Its h-principle and strict-seed producers were published at
[`a249026d`](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/a249026dce380858371e56fe2700fc467569c6f2).
B10 does not duplicate that consumer. Original Reference retains construction
of the initial stable splitting, including the normal-bundle Euler and zero
cancellation arguments. The exact metric correction and unconditional Theorem 1
remain open. This publication unblocks downstream composition while the same
three direct workers continue the remaining work.
