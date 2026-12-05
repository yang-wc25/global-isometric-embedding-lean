# Recenter the original mixed-stress Schur equation

The theorem `exists_mixedStress_recentered_schur_neighborhood` takes the physical shape operator `C`, the symmetric-square identification `j`, the chart `e`, and surjectivity of the full physical normal map at the high center `e (1, 0)`. It returns one open angular neighborhood of zero. For each anchor in this neighborhood the derivative of its own recentered Schur residual is surjective. The residual cuts out the physical points of the anchor’s corank on a neighborhood of that anchor.

| Existing declaration | Use |
| --- | --- |
| `mixedStressRieszPencil`, `mixedStressRieszPencil_ker` | Express the physical pencil in a fixed Hilbert codomain, with the kernel of the original mixed contraction at every covector. |
| `surjective_affine_tangent_of_radial_zero`, `rankQBlockD_self` | Remove the radial line from the full normal map at the high center while keeping its image. |
| `CriticalEmbedding.Stress.isOpen_surjective_finite_target`, `rankQSchur_continuousAt_fderiv`, `rankQBlockA_eventually_isInvertible` | Produce a single open set on which the high pivot stays invertible and the high Schur differential composed with the same angular directions stays onto. |
| `surjective_normalBlock_comp_of_surjective_schur_fderiv_comp`, `rankQSchur_hasFDerivAt_self` | At a subsequently supplied anchor, transfer the high-reference differential to the actual normal block and identify it with the derivative of the recentered equation. |
| `rankQSchur_eq_zero_iff_rank`, rank–nullity | On the new anchor’s own pivot neighborhood, identify its zero set by equality of the original physical kernel dimensions. |

An opening construction can first restrict to the high neighborhood and then supply its elected ordinary angle. A same-host continuation can pull the local equality of coranks back along the reference chart at this angle. The choice of the elected point, its frames and the original chart remain inputs to that application. The [dependency graph](DAG.md) gives the same-chart references for AH13, AH29, AH32 and AH33.
