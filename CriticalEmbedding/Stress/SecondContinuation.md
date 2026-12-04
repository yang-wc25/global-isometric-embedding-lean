# Stress continuation: actual bundles and marked sphere geometry

This is the continuation after the published and rechecked first proof packet
`490bbbf03622de3e7bd4edfe4cecd211e318dada`. It does not replace the original claim
or phase-one dependency ledger. Only `CriticalEmbedding/Stress/` is owned here.
The public entry, Lake files and unfrozen public DAG have not been changed.

The manuscript is still `yang-wc25/global-isometric-embedding` at
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The primary passage is 1479–1563.
The full main snapshot was subsequently synchronized through
`84fb1f0627186052588e09b84fd6b19a1d57de97` (134 files), then
`03f02c59ef248ef03a0d85329c99ac367c43beca` (63 Correction files), and
`90140c44b701db4cfb968d1a412a27da9fa55cab` (57 Reference files). Every intervening
file was fetched and checked against its Git blob. None changed a Stress source
or one of this packet's direct imports. This is an API-restored source snapshot,
not a local Git clone.

## Verification boundary

`Verification/Publication490bbbfReadback.json` records the exact remote readback
of all 156 files from the first packet. `Publication490bbbfChecks.json` records
the subsequent actual strict compilation of all 20 Lean files and the root
build, all exit 0, with all 104 public declarations audited. There were 89
theorems, 14 definitions and one abbreviation; the data declarations are not
counted as existence proofs.

For this new work, `Verification/SecondContinuationCheckpoint.json` is a
dated source-identity checkpoint. A new source is not a proof certificate
unless a successful receipt matches that source. Failed attempts remain
failures. `LostHandles2113.json` records two lost execution handles for which
no target exit receipt had been obtained; the preserved partial logs are not
success certificates. New tags were used for the rechecks. The checker now
writes actual compiler output to disk while the command runs and writes its
receipt only after the process exits.

`Verification/SecondContinuationManifest.json` identifies the final checked
bytes of the 20 new proof modules and their two isolated aggregators. Every
file passed direct Lean compilation with `-DwarningAsError=true`; the final
receipts are `strict06` or `strict08`. `SecondAll` and `SecondAxiomChecks` also
passed Lake compilation. The axiom checker prints all 116 public declarations:
91 theorems, 24 definitions and one abbreviation. Its complete successful
output contains only `propext`, `Classical.choice`, and `Quot.sound`. Independent
source-to-catalogue and catalogue-to-output checks are in `SecondBatchReview.md`.

The root build on `90140c44` also exited 0. Its entry imports only
`Foundations.Target`, whose `PrescribedMetricTarget` is a proposition definition;
this root build does not supply the main theorem. In one earlier direct run,
`ReferenceSeedEnergy.strict06` exited 1 while a concurrent Lake refresh had not
yet restored its dependency object file. The failure is retained as such;
the sequential `strict08` run checked the same source successfully. Subsequent
dependent build and direct-check stages are kept sequential.

## The actual moving held kernel

The manuscript's source bundle is `Sym²(TM)`, and the held map is the actual
named measuring map. Its kernel is a subspace of that source fiber. It is not
the kernel of a synthesis map on row labels. Residual output is the remaining
normal bundle of the same reference immersion; the two bundles have different
roles even though both are constructed using kernels.

`LocalQuantitativeKernel.lean` proves the exact loss when solving in local
coordinates. If `s` sends the actual source to its model, `t` sends the actual
residual target to its model, and the model solver has bound `L`, the actual
solution has bound

```text
‖s.symm‖ * L * ‖t‖.
```

The same source coordinate is used for both the held and residual maps. The
held target coordinate is used through its linear equivalence, with no norm
factor for the zero held output. Different anchors may have different model
spaces and local bounds. Compact induction takes maxima of the local bounds
and intersects parameter neighborhoods; it includes an empty marked base.

`BundleKernelEstimates.lean` discharges those coordinate hypotheses for actual
continuous Hom-sections over `P × K`, where `K` is compact. The source and
residual bundles have their given continuous Riemannian metrics. It obtains
the operator representatives from `ContinuousLinearMap.inCoordinates`, and
the inverse source and forward target bounds from Mathlib's actual
trivialization estimates. All three chart domains are intersected before
using their continuous linear equivalences. No global frame is chosen.

`BundleKernelConorm.lean` then forms the adjoint at each parameter on that
parameter's actual `ker B`, with its inherited inner product. Finite model
dimensions are transferred through real bundle charts, so the required
completeness is proved. The common preimage bound gives the common adjoint
floor `κ = L⁻¹ > 0`.

These are persistence theorems. They consume surjectivity of the actual
stacked pair at every initial mark. They do not elect the coefficient family
that supplies that initial surjectivity. For the manuscript application the
same final `A₀` is fixed before varying the coupling parameter.

## Nonpolar and two-mark readings

At TeX 1504, the scalar height result must hold before low-rank coefficients
are removed. `NonpolarHeights.lean` uses the Riesz vector minus its projection
onto the radial line. Its nonzero tangential component supplies any scalar
height derivative, with no rank-three hypothesis. The four-column statement
uses `PiLp 2` and the actual physical reading `⟪λ, H r⟫`.

The same module fixes an entire tangent coefficient at one named label and
uses a real `k`-element list among the other labels to compensate in the
actual stress dual. The existence of this list is explicit. The result gives
a pointwise differential lift; a submersion of a full moving-mark incidence
space still requires its local geometric construction.

At TeX 1506–1510, rank at least three becomes available. `TwoHeightTangents`
proves that the span of two rank-one Riesz tensors contains only operators
of rank at most two, and then solves both scalar readings on the actual
sphere tangent. `TwoHeightIndependence` supplies the required Riesz
independence for distinct left lines, or for one nonzero left vector with
two independent input directions.

`TwoMarkIncidenceReadings` retains two possibly different stress fibers
`W₀` and `W₁`. Its distinct-line result uses one coefficient variation for
both equations. For a shared line, scalar weights on the distinguishing
labels produce a vertical change in the second equation while fixing the
whole first equation. Its public statement does not claim that the full
coefficient variation has a specified support outside those labels.

`SecondMarkRowRank` completes the actual second-mark label set to a real
`k`-element list. Zero rows and repeated covectors are permitted. The safe
natural-number lower bound is

```text
finrank W₁ - (k - distinguishingLabels.card).
```

It must not be replaced by `(finrank W₁ - k) + distinguishingLabels.card`.
`SharedLineJointRank` combines this vertical image with the surjective first
projection by rank-nullity. It therefore preserves the separate first and
second fiber dimensions in the actual joint image.

`FourHarmonicReadings`, `CharacterHarmonicVariation` and `MarkedAngularJet`
address the original first and second Fourier modes, the original integer
character, and its actual directional derivative. The energy-coordinate
change is the same fixed invertible four-dimensional map while differentiating
in the angular variable. Their verification status is recorded by their
individual receipts; a blocked dependency is not a successful check of a
consumer.

## Sphere coordinates and the first geometric incidence step

`SphereHemisphereChart.lean` uses the real Hilbert space of four columns, not
the operator norm on continuous linear maps. For `R > 0`, `‖A‖ = R` and
`H ⟂ A`, the coordinate formula is

```text
R / sqrt(R² + ‖H‖²) • (A + H).
```

Its inverse on the positive hemisphere is

```text
R² / ⟪A,P⟫ • P - A.
```

The source requires the true radial tangent hyperplane. The ambient smooth
extension is also useful for differentiation, but its entire domain is not
a sphere coordinate domain. No rank hypothesis is needed for this geometry.

`NonpolarIncidenceGraph.lean` uses the product of these actual tangent
hyperplanes and restores the whole physical coefficient from its four
columns. It constructs the scalar incidence map from the supplied actual
rows, left vector and evaluation columns. Its checked surjectivity proof
uses the named Gram floor and the nonpolar height lifts, not a new premise
asserting that the coordinate derivative is surjective.

The reused `regular_level_local_graph` returns an exact smooth local image
parametrization and the dimension equality on the actual derivative kernel.
Its public signature does not additionally expose an injective chart and a
smooth inverse. Consequently this result is not being reported as a complete
Mathlib manifold atlas. The work here is at a fixed complete mark; the entire
moving-mark incidence and the fixed-whole-coefficient projection are still
separate obligations.

## One reference and actual normal coefficients

`ReferenceNormalVariations.lean` applies the orthogonal projection of the
same reference immersion `f` to all four columns of one ambient parameter.
It proves that the values lie in the actual `normalSpace f x`, that every
normal-valued four-column operator is fixed, and that a single finite
ambient basis generates all fibers. Smoothness uses the pinned
`smooth_immersion_normal_projection`. For horizontal dimension `2*n-1`,
`immersion_normal_rank` gives the true normal rank `n-1`.

`ReferenceNormalSphereSpray` projects the same ambient parameter, removes
its Frobenius radial component, multiplies by the given cutoff, and
normalizes. The physical normality, energy and cutoff identities are kept
separate from its joint smoothness and derivative checks. A given baseline
is an input to this variation theorem; the variation does not itself choose
that baseline.

The `ReferenceRankSeed`, `ReferenceSeedAvoidance` and `ReferenceSeedEnergy`
sequence instead selects a baseline. Its finite parameter is one
ambient four-column operator. Two independent input vectors are the bad
marks, and the pair of actual projected outputs has parameter rank twice
the true normal dimension. The sufficient numerical condition is
`n + 8 < 2*(n-1)`, which follows from the absolute condition `11 ≤ n`.
After avoiding these marked zeros, normalizing by the positive actual sum
of column squares preserves rank and supplies every prescribed positive
smooth radius. This is a rank-three seed construction, not the all-angle
compression epimorphism of TeX 1489–1494.

The closed-manifold interface derives second countability from compactness
and the finite-dimensional chart model. It does not insert a nonempty,
connected, orientable or parallelizable-manifold hypothesis.

## Exact reuse and remaining global dependencies

Mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679` (Apache 2.0);
Lean is 4.35.0, compiler commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

| Actual source | Declarations used or checked | Interface boundary |
| --- | --- | --- |
| Mathlib `Topology/VectorBundle/Riemannian.lean` | `eventually_norm_trivializationAt_lt`, `eventually_norm_symmL_trivializationAt_lt` | Actual continuous Riemannian fiber metrics; these bound forward and inverse chart maps in their proper directions. |
| Mathlib `Topology/VectorBundle/FiniteDimensional.lean` | `VectorBundle.finiteDimensional` | Transfers finite model dimension to the actual fibers; no extra completeness premise. |
| Mathlib `Geometry/Manifold/VectorBundle/ContMDiffSection.lean` | `ContMDiffOn.smul_section_of_tsupport` | Smooth local section multiplied by a cutoff whose closed support stays in the valid chart. |
| Mathlib `Geometry/Manifold/PartitionOfUnity.lean` and `VectorBundle/LocalFrame.lean` | `SmoothBumpCovering.exists_isSubordinate`, `Trivialization.contMDiffOn_localFrame_baseSet` | Actual finite supported sections on a compact base, including the empty base. |
| Pinned global export `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` | `smooth_immersion_normal_projection`, `immersion_normal_rank`, `regular_level_local_graph`, local/countable avoidance declarations | Only the universal statements with their real hypotheses are imported. No old parallelizable or plus-one embedding theorem is used. No blanket root license was identified; implementations are not copied here. |
| Main `84fb1f0`, Foundations `Phase1/NormalBundle.lean`, blob `3808fc3964eb0c7e934359a421fdba27e5101b73` | `immersionNormalRow_ker`, `immersionNormalPrebundle`, `immersionNormalPrebundle_isContMDiff` | The actual normal bundle of the same immersion is now supplied upstream. It is not the held stress kernel. |
| The same main, Foundations `Phase1/KernelLift.lean` and `KernelMetric.lean` | `bundleKernelCodRestrict_contMDiff`, `bundleKernelRiemannianMetric` | Smooth inclusion and inherited metric for the actual kernel, assuming the original morphism and its proved surjectivity. |

The normal-bundle topology gap from the earlier snapshot is now supplied by
the new Foundations packet. The first global producer still missing for
Stress is the complete same-reference zero-coupling G04/C05 row family with
its actual uniform named-list floor. The first remaining Stress geometry is
the full moving-mark incidence and the fixed-whole-coefficient projection.
The exceptional-locus image covers and coalescing-root closedness, twisted
Thom and deletion comparison, connectivity, stable bundle cancellation,
enlarged endpoint and global open-relation section election remain in the
dependency chain. The prescribed-metric Theorem 1 is not yet proved.

## Reproduction

Use the existing root Lake configuration and pinned dependencies. For each
new execution choose a tag that does not already exist:

```sh
python CriticalEmbedding/Stress/Verification/run_checks.py \
  --base-sha ACTUAL_SYNCED_MAIN_SHA --tag new-run \
  --modules LocalQuantitativeKernel BundleKernelEstimates BundleKernelConorm
python CriticalEmbedding/Stress/Verification/run_checks.py \
  --base-sha ACTUAL_SYNCED_MAIN_SHA --tag new-strict --direct \
  --modules LocalQuantitativeKernel BundleKernelEstimates BundleKernelConorm
lake build CriticalEmbedding.Stress.SecondAll
lake build CriticalEmbedding.Stress.SecondAxiomChecks
python CriticalEmbedding/Stress/Verification/run_checks.py \
  --base-sha ACTUAL_SYNCED_MAIN_SHA --tag new-aggregate-strict --direct \
  --modules SecondAll SecondAxiomChecks
lake build
```

The first packet's `All` and `AxiomChecks` continue to cover its 18 proof modules
and 104 declarations. `SecondAll` and `SecondAxiomChecks` cover exactly the 20
modules and 116 declarations in the second catalogue; their sources and every
direct check are enumerated by the second manifest. Later in-progress modules
are excluded from this packet until they have their own successful checks.
A root build alone still compiles the public target proposition, not a proof
of Theorem 1. The final main-theorem axiom audit remains an obligation.
