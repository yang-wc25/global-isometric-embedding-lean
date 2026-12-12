# Independent verification of the two-ended pullback Hom atlas

The sole public theorem is `CriticalEmbedding.NewBatch05.contMDiff_pullback_bundleHom_iff_material_lift`. It accepts any smooth pullback map `p : X → M`, a parameter map `k : Y → X`, and the literal operator `L y : V (p (k y)) →L[ℝ] E (p (k y))`. The smoothness of the map to the Hom of the two pulled bundles over `k` is equivalent to smoothness of `k` together with smoothness of that same operator over `p ∘ k` in the original material Hom. Both directions use the canonical bundle atlases. The complete typed consumer uses the public theorem under precisely the assumptions in the registered type. [Source](PullbackHomAtlas.lean) · [Typed plan](PULLBACK_HOM_ATLAS_PLAN.md) · [Full-head consumer](verification/consumer-sources/PullbackHomAtlasAudit-02.lean)

## Atlas and parameter check

At each parameter center, the native Hom chart is determined by a source chart and a target chart. On their common base-set neighborhood the canonical pulled charts evaluate the same linear maps as the original charts over the projected point. The inverse source chart uses the existing pullback inverse formula. Comparing these two fixed-model operator functions and their base maps gives both implications via `contMDiffAt_hom_bundle`. The forward implication recovers smoothness of `k` by projection. The theorem has no rank, metric, compactness, global-frame or finite-dimensionality premise. [Local coordinate equality and both directions](PullbackHomAtlas.lean#L56)

The independent file tests the full polymorphic statement with anonymous `example` and then proves an unconditional application with `p(x,t) = x` and `L(x,t) = t • ContinuousLinearMap.id ℝ ℝ`. It establishes smoothness in the original Hom of the two pulled real lines and evaluates the operators over the same material point at two different marks: `L(0,0)(1) ≠ L(0,1)(1)`. A section depending only on the material point cannot have these evaluations. The native axiom query in both successful runs reports exactly `propext`, `Classical.choice` and `Quot.sound`. [Concrete parameter proof](verification/consumer-sources/PullbackHomAtlasAudit-02.lean#L88) · [Independent raw output](verification/pullback-hom-atlas-independent-02.log)

## All four executed Lean commands

Each invocation took the single outer host lock `/workspace/shared/critical-lean-build.lock` before entering the existing verification runner. Both producer commands used `lean -j1 -DwarningAsError=true -o .lake/build/lib/lean/CriticalEmbedding/NewBatch05/PullbackHomAtlas.olean CriticalEmbedding/NewBatch05/PullbackHomAtlas.lean`. Each independent command used the same strict options on its own dated input snapshot and imported the built module. The receipts contain exact commands, actual exit codes, elapsed times and pre/post source inventories. SHA-256 comparisons confirm that every raw log matches its own receipt, each producer snapshot matches its in-run source hash and each reader input path matches its executed command. The two failed invocations remain failures even though their Lean output also printed an axiom query.

| Invocation | Exit | Elapsed seconds | Result and evidence |
| --- | ---: | ---: | --- |
| pullback-hom-atlas-01 | 1 | 14.226809852 | The unused-section-variable linter found two target operation hypotheses automatically included in the private coordinate lemma. [Source](verification/attempt-sources/PullbackHomAtlas-01.lean.snapshot) · [Raw](verification/pullback-hom-atlas-01.log) · [Receipt](verification/pullback-hom-atlas-01.json) |
| pullback-hom-atlas-02 | 0 | 14.833505392 | Explicitly omitted those two hypotheses from that private lemma. The proposed public statement and its proof are unchanged. [Source](verification/attempt-sources/PullbackHomAtlas-02.lean.snapshot) · [Raw](verification/pullback-hom-atlas-02.log) · [Receipt](verification/pullback-hom-atlas-02.json) |
| pullback-hom-atlas-independent-01 | 1 | 11.604129034 | The example used dot notation on the local model notation IZ. Lean reported the unknown name «IZ».prod. [Source](verification/consumer-sources/PullbackHomAtlasAudit-01.lean.snapshot) · [Raw](verification/pullback-hom-atlas-independent-01.log) · [Receipt](verification/pullback-hom-atlas-independent-01.json) |
| pullback-hom-atlas-independent-02 | 0 | 6.591073235 | Spelled the model constructor ModelWithCorners.prod explicitly. The complete universal interface and both pieces of the concrete example elaborate. [Source](verification/consumer-sources/PullbackHomAtlasAudit-02.lean) · [Raw](verification/pullback-hom-atlas-independent-02.log) · [Receipt](verification/pullback-hom-atlas-independent-02.json) |

| Invocation | Exact input SHA-256 | Raw output SHA-256 | Receipt SHA-256 |
| --- | --- | --- | --- |
| pullback-hom-atlas-01 | `3a02398444879d5a2469e02c150ce5c49b07bb60edc59316a1fcfaecaf4040bc` | `485022ea8d5f698d4f053024b76d03f73b154d2062e0f964fe9ca6d9f16523ca` | `2e0a8455aa6e21cf4e6d85af425b07dee3320d5e6cae0c58fb76520019bb0f93` |
| pullback-hom-atlas-02 | `eb735d64762a484c8ab0dd39299f799b98ced09ce724ede4d61c62a76112db40` | `44cfaa4a0b20a37b7d3992bf8f19297da59bf72222a65acd4a23486fae915215` | `9eee00b95aa587382ad71d9cfacccef71ed9cbeb851292fb2a739bb9e418fe8d` |
| pullback-hom-atlas-independent-01 | `94a0b1355a8181e31a9463f750cabc370bc9fbd55a0be7efb68234ad68f221e2` | `eb1efe2af8b0556a4ec1dabd75e45deb37c51ea7a22e8fd59ed3f9119ce0d753` | `c82c0bf01587b50484685099ed8cc8112f3c7d194f05fb0608e36ede00e7fcbf` |
| pullback-hom-atlas-independent-02 | `fd7856fe99d9f08ad22412a0ac29504efda397a056ffc260e619f6651c2cf608` | `48b704e2deb77d014b60bf86fd7bb802aba1fc1c5d9fdb2516256546323546d6` | `64b43b424905340d01236d0b337bc383a8a61112fa1df190f88e649c40736b3a` |

## Source and build identities

| Item | SHA-256 |
| --- | --- |
| [Registered plan](PULLBACK_HOM_ATLAS_PLAN.md) | `dd08486b9cfd6488453d464dc2230a6fbdd72b8ac5bbd6c1bd4fde84a4451ed0` |
| [Registration readback](verification/pullback-hom-atlas-registration-01.json) | `de496788530c1ce006950d10556f3cd0814c0dc46f023538aace4f48079f1fec` |
| [Final producer](PullbackHomAtlas.lean) | `eb735d64762a484c8ab0dd39299f799b98ced09ce724ede4d61c62a76112db40` |
| Built PullbackHomAtlas.olean | `e46cc66189bd4b8815ff28560ce0df569034ed2ee5d4151f347b0bfcfe5bef99` |
| [Sole direct import](PullbackKernelAtlas.lean) | `1d2bbded657696edc23f8015b4efb417f670d9c6b7a42c1930a2d3d701085321` |
| Direct import PullbackKernelAtlas.olean at verification | `8b8cca522e19edc7979659f48c35fad1b635d322ce31e0ac57e0448e97b5c336` |
| [Repository manifest](../../lake-manifest.json) | `dae25aa9caafdc207206dcee3451f7f924cf83963b017cfe314d1c1f61e17329` |
| [Repository toolchain declaration](../../lean-toolchain) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |

The recorded pins are Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The top-level producer is byte-for-byte identical to its second attempt snapshot. This verification covers the atlas comparison and its independent parameter example. The election of a physical reference epimorphism, quantitative angular estimates, canonical Lake integration, remote publication and the full manuscript theorem have separate verification boundaries.
