# Frozen witness proof package

The four declarations specified in the first proof package are now implemented in FrozenWitness.lean and accepted by the native Lean 4.35.0 kernel. The earlier seven declarations remain unchanged. The unrestricted global prescribed-metric theorem is still open.

## Mathematical result

For the actual row-reading map F and a possibly nonlinear dependence of the weights on the full table F(A), frozenWeightedWitness recomputes those weights at each A. The direction space is the image of the kernel of the resulting weighted operator T on rows in ker F. The increment formula holds along that included kernel, and the entire joint level set of F and the witness through A is exactly A plus the direction space.

When the row index ρ is finite and S is finite-dimensional, the proved equality is

`dim(direction) + dim(range T) + |ρ| * dim(range F) = |ρ| * dim S`.

No finite-dimensional target Y, finite label index J, regularity of the weight function or constant rank across different frozen levels is assumed. The original frame-open restrictions, label choices and incidence dimension charges remain with the SignedPencils producer. In particular restoring the frozen values to a total incidence space must restore their parameter dimensions.

## Actual commands

| Command | Exit and runtime | Raw output |
| --- | --- | --- |
| Strict Lean on FrozenWitness.lean | 0, 8.619 seconds | [producer](verification/attempts/20261206T164530.742663Z-frozen-01.log) |
| lake build CriticalEmbedding.ThirdBatch06.Checks CriticalEmbedding.ThirdBatch06.FrozenChecks | 0, 2,832 jobs, 8.249 seconds | [combined target](verification/attempts/20261206T164834.777367Z-frozen-explicit-01.log) |
| lake env lean -j1 -DwarningAsError=true CriticalEmbedding/ThirdBatch06/FrozenChecks.lean | 0, 7.723 seconds | [fresh types and axioms](verification/attempts/20261206T165200.193768Z-frozen-strict-01.log) |
| lake build | 0, 2,608 jobs, 2.548 seconds | [default target](verification/attempts/20261206T165355.264782Z-default-release-02.log) |
| Rebase build: both Checks targets and CriticalEmbedding | 0, 2,884 jobs, 5.328 seconds | [after the main advance](verification/attempts/20261206T170154.337480Z-frozen-rebase-build-01.log) |
| Second rebase build: both Checks targets and CriticalEmbedding | 0, 2,884 jobs, 5.412 seconds | [after the CAS conflict](verification/attempts/20261206T170736.429641Z-frozen-rebase-build-02.log) |

All commands used the existing shared build lock. The producer and its three independent examples passed on their first native attempts. All five Lean source hashes matched before and after the three combined release gates. The strict output contains the exact four full signatures. Both definitions depend only on propext and Quot.sound; both theorems additionally use Classical.choice. The independent audit checked the preserved original logs without another Lean run. See [frozen-independent-audit.json](verification/frozen-independent-audit.json).

The independent examples use the same F(x,y)=x and witness xy over the rationals. The joint level through (0,3) is the line x=0 and has direction dimension one. The joint level through (2,3) is a single point and has direction dimension zero. A third check proves this witness is not globally additive. These examples separately check the original level equations and the exact rank accounting.

The default root still imports the existing PrescribedMetricTarget proposition definition. Its successful build does not establish the global theorem or compile every unrelated project module. Package source-alias and upstream module-system warnings have the same recorded provenance as the first package; no dependency revision, public definition, root target or other owner's file was changed.

Before creating the release commit, main advanced from 568e179f to f87f0ed4 by adding three other-owner phase-one documents. The obsolete candidate tree was not submitted as a ref update. The checked imports and all five owned Lean sources were unchanged; the combined rebase build above also exited zero. Publication uses the freshly read parent and retains the other owner's additions. The subsequent commit f0645fb29a8f4f9095792bd2f5f66d85a78f0c5d was not published: its expected-parent update returned UNKNOWN, and actual main readback plus comparison showed divergence at parent 7793831c. The exact failed attempt is retained in verification/frozen-publication-attempt-01.json. The second rebase build above passed with all five source hashes unchanged; unrelated advancing commits are preserved when preparing the final fresh-parent retry.

## Next specified dependency

The next interface was separately published in phase-one-only commit c5cfc6dbc5e2a188d21c0bc52abc6ddec7a7ffe9, with successful expected-parent CAS and full readback. CubicTensorBlueprint.md, CubicTensorReview.md and CubicTensorConsumerPlan.md contain the next reviewed two-definition/two-theorem interface, small graph and anonymous integration example. The root and independent phase-one readback receipts are archived in verification/ct-phase1-publication.json and verification/ct-phase1-independent-readback.json. The planned identity uses the same F,q,e,m,A,Λ, a single mask factor and the index order (a,(c,ν)). It is ordinary transpose over real or complex fields. At this publication the CubicTensor production file and its native results are absent. Original geometric selection, multi-point parameter counts and common sphere variations retain their previous ownership.

The first package's actual CAS, full root readback and independent seven-file readback are archived in verification/first-release-publication.json and verification/first-release-independent-readback.json. These receipts were created after 02d8e1bc and are included here without being presented as files in that earlier commit.
