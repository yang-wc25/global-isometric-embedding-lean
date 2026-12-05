# T8 stabilized normal fibers and sections

Round 5 verified all eight registered declarations on 2026-12-05. Both proof modules and the checks module passed Lean with warnings treated as errors. The explicit Lake build of the checks and the public root completed 3,004 jobs. Each of the eight native axiom queries returned exactly `[propext, Classical.choice, Quot.sound]`. The previous B10 releases contain 75 checked items. Publishing this package will bring that count to 83. [Issue registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7443222651) · [Verified receipt](verification/stabilized-normal-2026-12-05/round-5/receipt.json)

## Mathematical scope

Fix a smooth immersion `i : M → E m`. Write `ν x = normalSpace i x` and `b = Reference.graphLeft m 1 ∘ i` for its zero-extension. The fiber map `J x` takes `(u,t) : ν x × ℝ` to `graphConcat m 1 ((u : E m), j t)`, where `j : ℝ ≃ₗᵢ[ℝ] E 1` is the singleton orthonormal coordinate map. The public names below belong to `CriticalEmbedding.NewBatch10`. [Columns source](StabilizedNormalColumns.lean) · [Sections source](StabilizedNormalSections.lean)

| Verified declaration | Result |
| --- | --- |
| `stabilizedNormalFiberMap` | Defines the fiberwise linear map `J x`. |
| `stabilizedNormalFiberMap_apply` | Gives its value in the horizontal and vertical Euclidean coordinates. |
| `mem_normalSpace_graphLeft_iff` | At a differentiability point of `i`, an ambient pair lies in the normal space of `b` exactly when its horizontal component lies in `ν x`. |
| `stabilizedNormalFiberMap_injective` | Each fiber map is injective. |
| `stabilizedNormalFiberMap_range` | Its range at a differentiability point is the entire normal space of `b`. |
| `contMDiff_stabilizedNormalFiberMap_eval` | Evaluation is smooth on the total space of the original normal bundle stabilized by the trivial real line. |
| `continuous_stabilizedNormalColumns` | Two given continuous and pointwise independent sections yield two continuous, independent ambient columns normal to the same `b`. The result also gives smoothness of `b` and injectivity of its differential. |
| `contMDiff_stabilizedNormalSection` | For a smooth total-space section `s`, the same ambient column `x ↦ J x (s x)` is smooth. |

The section hypotheses use the topology, fiber bundle and vector bundle of `Phase1.immersionNormalPrebundle i hi hinj`. The statements apply in arbitrary dimensions `n,m` and allow an empty source. They require neither compactness, connectedness nor orientability. Original Reference retains the Euler modification and existence of the required sections and stable input. B02 retains the HB9 consumer that takes actual continuous normal columns as input. The unconditional prescribed-metric embedding statement of Theorem 1 remains open. [Registered scope and input ownership](StabilizedNormalColumnsPlan.md) · [Independent audit](StabilizedNormalAudit.md)

## Round 5 build record

All times below are UTC on 2026-12-05. The three strict commands used `lake env lean -j 1 -DwarningAsError=true -o …`. The receipt contains the full argument lists and hashes for the 32 inputs, which matched before and after the run. The 29 published inputs were compared to fixed main `f4314ecd4a9bc2d461dcf3fb2d6040f71d27ec9a`. [Round 5 receipt](verification/stabilized-normal-2026-12-05/round-5/receipt.json)

| Command or target | Start | Finish | Seconds | Exit |
| --- | --- | --- | ---: | ---: |
| Lake build of `CriticalEmbedding.Foundations.Phase1.KernelSubbundle` and `CriticalEmbedding.Reference.CriticalSeed` | 19:34:36.023241 | 19:34:42.701202 | 6.677961 | 0 |
| Strict Lean on `StabilizedNormalColumns.lean` | 19:34:42.703341 | 19:34:57.961117 | 15.257776 | 0 |
| Strict Lean on `StabilizedNormalSections.lean` | 19:34:57.962435 | 19:35:06.353828 | 8.391393 | 0 |
| Strict Lean on `StabilizedNormalChecks.lean` | 19:35:06.355183 | 19:35:10.303734 | 3.948551 | 0 |
| `lake build CriticalEmbedding.NewBatch10.StabilizedNormalChecks CriticalEmbedding` | 19:35:10.305340 | 19:35:27.847984 | 17.542644 | 0 |

| Verified source | Git blob |
| --- | --- |
| `StabilizedNormalColumns.lean` | `0bff94717e0bf1612ea565fffd7ca52c27c8edd6` |
| `StabilizedNormalSections.lean` | `bc3a5cb3615437f66cb04cfe91f94ec98710b2ba` |
| `StabilizedNormalChecks.lean` | `b23092ea01735bc183c9f69beb3540402fda9e82` |

The checks module prints the eight axiom closures and checks the complete types of total-space evaluation and both section consumers. The round 5 archive includes a byte-for-byte snapshot of each source at the listed blob. [Native queries](verification/stabilized-normal-2026-12-05/round-5/StabilizedNormalChecks-strict.log) · [Lake build output](verification/stabilized-normal-2026-12-05/round-5/lake-build.log)

## Earlier runs

The initial dependency build completed 2,632 jobs for `Phase1.NormalBundle` and `Reference.GraphSeed`. Round 1 stopped at a renamed inner-product lemma and proof-local instance style errors in Columns. After those corrections, Columns passed in rounds 2–4. The two Sections declarations timed out during weak-head reduction at 200,000 heartbeats in rounds 2 and 3. In round 4, local diagnostics at 600,000 heartbeats recorded repeated expansion of the underlying differential and tangent space. The receipts preserve the failed statuses. [Dependencies](verification/stabilized-normal-2026-12-05/dependencies-1/receipt.json) · [Round 1](verification/stabilized-normal-2026-12-05/round-1/receipt.json) · [Round 2](verification/stabilized-normal-2026-12-05/round-2/receipt.json) · [Round 3](verification/stabilized-normal-2026-12-05/round-3/receipt.json) · [Round 4 diagnostics](verification/stabilized-normal-2026-12-05/round-4/StabilizedNormalSections-strict.log)

Round 5 supplied the actual lifted section explicitly to each composition and kept the normal fiber, differential and evaluation definitions opaque during local elaboration. The original normal atlas and section hypotheses are preserved. Both declarations then passed together in **8.39 seconds** at the default 200,000 heartbeat limit. [Verified Sections output](verification/stabilized-normal-2026-12-05/round-5/StabilizedNormalSections-strict.log)
