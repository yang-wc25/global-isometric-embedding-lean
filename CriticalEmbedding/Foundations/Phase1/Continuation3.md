# Continuation 3: actual stress projections, normal geometry and kernel metrics

This increment continues the published Foundations work without changing the
public entry, Lake configuration or public DAG. The complete fixed-paper
Theorem 1 is still unproved. All results below are actual Lean proofs in the
owned path; none is a replacement for its missing geometric producers.

## Proven interfaces

| Module | Actual result | Fixed TeX |
| --- | --- | --- |
| MetricProjection | The operator `id - H⁻¹ Bᵗ (B H⁻¹ Bᵗ)⁻¹ B`, its true kernel range, metric characterization and arbitrary-coordinate naturality; smoothness with a varying Riesz map; on a kernel vector, the exact derivative is `DP[k]q = -R(DB[k]q)`. The row target needs no inner product. | 25, 1939, 2514–2527 |
| StressProjection | Instantiates that operator on the genuine nontrivial stress core with `stressMetricFlat g` for the same independently supplied g. The complete Hom section is smooth, target-coordinate choices cancel, and the projection is self-adjoint for that same metric. | 25, 29–35, 1939, 2514 |
| KernelSubbundle | The original kernel subtype embeds smoothly into the source bundle, both as a Hom section and as a total-space map. | 29–35, 772–775, 2523–2527 |
| KernelMetric | Restricts an independently supplied ambient smooth metric to the actual kernel prebundle, including boundedness of its unit ball in the original submodule topology and full Hom smoothness. | 25, 2514 |
| KernelLift | A smooth ambient Hom section landing in the true kernel has a smooth codrestriction to that same kernel atlas. This is proved in actual charts, not assumed. | 29–35, 2523–2527 |
| KernelRank | Relates independence of actual dual rows to onto-ness, and proves actual fiber dimensions for the full, held and residual row counts. Every row-rank premise is explicit; the paper's geometric row independence is not produced here. | 29, 35, 772–775, 2523–2527 |
| KernelUniform | Actual transpose injectivity has a uniform lower bound on compact parameters. The canonical metric Gram right inverse is smooth and uniformly bounded on compact parameter sets. Empty sets and zero-dimensional targets are admitted. | 772–775, 2514–2527 |
| KernelReadings | Reads actual fiber covectors in one fixed local kernel frame, with both norm-comparison directions, a compact uniform bound and smooth ambient readings. These are the frame readings, distinct from the projection endomorphism. | 33, 2527–2535 |
| NormalBundle | For the same actual F, the row is `v ↦ (u ↦ ⟨v,dF(u)⟩)`. Its kernel is the literal upstream normalSpace; immersion makes the row onto the true cotangent fiber. The normal prebundle and all transitions are smooth. | 29–35 |
| TrueFormBundle | Bridges the pinned upstream actual trueSecondForm to the original stress core. Its ambient inclusion is a smooth Hom section; its image is normal and inclusion does not change the kernel. | 29–35, 2523–2527 |
| NormalGeometry | The actual normal-valued stressTrueSecondFormNormal itself is smooth in the literal normal-space atlas. Only smoothness and immersion of the same F are used; neither ambient nor normal second-form surjectivity is assumed. | 29–35, 2523–2527 |
| PhysicalReading | The genuine mixed-stress pencil and its null condition give the unique row coefficient and the reading identity for local kernel continuations. | 1575, 1927–1931 |
| CovectorReading | With the original normed source topology, a reading annihilating the true kernel descends through the onto row via the canonical metric right inverse. The coefficient is unique and independent of the auxiliary positive metric. Differentiating the actual local kernel equation yields its material reading; values may be complex as a real normed space. | 1927–1931 |

The stress metric is never obtained by replacing the core topology with a new
norm. Ordinary coordinate changes are not assumed to be isometries. The actual
Riesz map is transported with the chart. No global tangent or normal frame,
orientation, connectedness, or nonempty base is added.

## Actual validation

`ActualGeometryChecks.lean` imports the thirteen modules and explicitly checks
all 83 of their public definitions and theorems using `#print axioms`. Its real
build completed successfully with 3562 jobs. All 83 names were independently
matched to the source declarations and the log; each axiom set is contained in
`{propext, Classical.choice, Quot.sound}`. Four `#check @...` queries also print
the full key signatures to audit their actual hypotheses, not only their
trusted axiom sets. The raw check log has SHA256
`2b65a6bf4b3bb7f654fdd1fb54d0576539195a644f4c53f99fbcd11caebc775b`.

The source and all relevant successful/failed development logs are retained in
`Continuation3Manifest.json` and `Logs/`. A failed compilation record, including
Lean's error-recovery messages, is not a proof certificate. The public sources
contain no sorry/admit/custom axioms/unsafe/native_decide.

The runtime and dependencies remain Lean 4.35.0 (compiler
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` (Apache-2.0), and globalEmbedding
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The existing upstream export
has no root blanket license for its original modules; it is imported as the
already pinned dependency, not copied into this repository. Actual imported
bridges include `upgrade_true_form_fixed_tensor_smooth`,
`free_compact_injective_lower_bound`, and the supported-kernel parametrization
lemmas. Their dependency axioms are included in the checks above.

Reproduce this increment with the pinned toolchain:

```sh
LEAN_NUM_THREADS=1 lake build CriticalEmbedding.Foundations.Phase1.ActualGeometryChecks
LEAN_NUM_THREADS=1 lake env lean -j 1 CriticalEmbedding/Foundations/Phase1/ActualGeometryChecks.lean
LEAN_NUM_THREADS=1 lake build
```

The default public build still only certifies its current imported entry; it
does not prove the unimplemented global theorem. The isolated proof audit is
explicitly requested by the first command above.

## Exact remaining nodes and continuation

The actual normal and held-kernel atlases use `Fin d → ℝ` as their model, with
the ordinary supremum norm. That norm must not be asserted to be Hilbert when
feeding a second kernel construction that requires a Hilbert model. A separate
model-transport construction using the actual continuous linear equivalence
with `EuclideanSpace ℝ (Fin d)` is being proved, together with the true
source/target Hom-coordinate transport. It preserves the original fibers and
their topologies. This is an interface obligation, not an additional hypothesis
on M or g.

Further active proofs address genuine constant-rank kernels without ambient
surjectivity, arbitrary marked parameter manifolds, and pullback of the same
metric along the material projection. A marked stress fiber must be
`Sym²(T_{π_M p}M)`, not the symmetric square of the enlarged marked tangent
space. These are developed separately from this exact 83-declaration packet.

The first global producer is still a common smooth geometric held family with
the stated independent rows and quantitative marked margins for the original
prescribed g. The actual second form above does not manufacture that rank.
Stress/Incidence/Pencil election, installation, finite return and convergence
retain their global dependency obligations. An absolute threshold must still
be chosen before the manifold and g. This checkpoint is not a stopping point
or a claim that Theorem 1 has been proved.
