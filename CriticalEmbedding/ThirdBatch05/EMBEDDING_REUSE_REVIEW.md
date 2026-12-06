# Embedding stability at the critical-dimensional endpoint

**Reuse decision.** The Reference and Endpoint modules already give the separation argument used in lines 3698–3715 of the manuscript. They turn two explicit budgets for a retained Euclidean height into injectivity of the same limiting map. The outstanding mathematical input is a correction history that meets those budgets and realizes the original metric. This review adds zero Lean declarations, runs zero native Lean or Lake commands, and makes no new claim on the embedding-openness node. [Fixed manuscript][paper]

## Height margins on the actual source

The following names belong to the namespace `CriticalEmbedding.Reference`. For the prescribed auxiliary Riemannian metric, write $d$ for the real intrinsic distance on each connected component. The predicate `Draft.heightMargins b d cb db` includes the positivity of both constants and positivity of $d$ on different points in the same component. It bounds the height chord below by $c_b d(x,y)$ within a component and by $d_b$ across components. [Margin definition][definition]

| Declaration | Hypotheses and output |
| --- | --- |
| `exists_heightMargins_of_injective_immersion` | On a compact Hausdorff smooth manifold modeled on Euclidean space, supply the source metric, a Euclidean-valued $C^1$ height $b$, injectivity of $b$, and injectivity of its manifold derivative at every point. The theorem produces $c_b,d_b>0$ for this $b$. Its statement includes empty and disconnected sources. [Source][height] |
| `heightMargins_add_of_mfderiv_bound` | For a $C^1$ error $e$, supply a uniform value bound $\eta$ and a nonnegative bound $C$ for the actual manifold derivative in the same Riemannian metric. If $C<c_b$ and $2\eta<d_b$, the new constants for $b+e$ are $c_b-C$ and $d_b-2\eta$. The derivative bound implies the intrinsic chord error on each component. [Source][perturb] |
| `isClosedEmbedding_of_retained_height` | Let $F$ be continuous on the compact source with Hausdorff target, and give a readout satisfying $\pi(F(x))=b(x)+e(x)$. Reference height margins, the pointwise error bound and the componentwise Lipschitz error bound with those strict budgets imply `IsClosedEmbedding F`. [Source][closed] |
| `retained_height_of_converging_maps_of_mfderiv_bound` | Give the same full maps $P_j$ converging pointwise to a continuous $F$, a continuous readout, margins for the initial readout, and $C^1$ readout increments. Value and Riemannian derivative bounds for the increments must have sums $\eta,L$ with $2\eta<d_b$ and $L<c_b$. The output gives both limiting readout margins and `IsClosedEmbedding F`. [Source][history] |

## What the correction history must produce

The finite installation must leave positive margins for its own initial height. Each subsequent estimate must refer to the same projection and the actual iterate. For example, an upper bound for a derivative measured in a working chart must first yield the bound in the chosen auxiliary Riemannian metric. The value budget preserves separation of different components even when their intrinsic extended distance is infinite. [Source argument][paper]

`CriticalEmbedding.Endpoint.physicalSeries_embedding_of_chart_residuals` starts from actual iterates and increments satisfying $F_{j+1}=F_j+U_j$. In addition to the all-order local series controls and estimates for the original metric residual, it takes the retained height margins, strict value and derivative budgets, and eventual bounds on differences of the projected errors. Its conclusion gives smoothness, topological embedding, injectivity of the derivative, and the original metric identity for the **same** map $x\mapsto F_0(x)+\sum_j U_j(x)$. [Series endpoint][series]

`CriticalEmbedding.Endpoint.exists_embedding_of_small_correction_family` packages this for a continuous linear projection. With fixed positive $c_b,d_b$, its `SmallCorrectionFamily` input supplies, for each $\rho>0$, an actual `PhysicalCorrectionHistory` whose own initial projected map has those same reserves. The history carries the recurrence, all-grade increment estimates, residual estimates for the given $g$, and summable physical value and derivative costs with totals bounded by $\rho$. Different radii may select different histories. The theorem chooses an admissible radius accounting for the norm of the projection, then uses that one history for all conclusions. An unrelated initial embedding or a separately chosen sequence cannot supply these inputs. [Correction family][family]

## Existing finite-chart alternative

`GlobalEmbedding.Offline.exists_uniform_diagonal_separation` applies to a compact, boundaryless smooth source, a finite-dimensional real normed target, and a smooth $f$ with injective manifold derivative at every point. It returns finitely many centered charts, positive radii and derivative tolerances, and a symmetric open neighborhood $V$ of the diagonal, with compact complement. For any smooth $g$, a bound on the derivative difference on the specified closed balls gives injectivity on pairs in $V$. The specialization `GlobalEmbedding.Offline.exists_paperAtlasC1_uniform_diagonal_separation` packages these inequalities into a positive threshold for the paper's finite atlas norm with its specified coordinate models. [Finite-chart producers][diagonal]

For an already injective $f$, compactness gives a positive minimum of $\|f(x)-f(y)\|$ on $V^c$ whenever $V^c$ is nonempty. An error with twice its uniform value norm below this minimum separates all remaining pairs by the triangle inequality. If $V^c$ is empty, the near-diagonal conclusion already covers all pairs. The finite-chart theorem supplies the set and compactness needed for this deduction. A different declaration, `GlobalEmbedding.Offline.exists_paperAtlasC1_sameMetric_embedding_criterion`, chooses a parameter of a same-metric family under additional off-diagonal rank and dimension hypotheses. The height-margin route above applies directly to the prescribed series. [Finite-chart producers][diagonal] · [Family criterion][criterion]

The critical target requests smoothness, `Topology.IsEmbedding`, pointwise injectivity of `mfderiv`, and the metric identity. The pinned Mathlib structure `IsSmoothEmbedding` packages the topological embedding with its chart-based `IsImmersion` predicate. Its immersion module lists the converse from finite-dimensional injective differentials to chart immersions among its future results. The Endpoint conclusions already have the conjunction used by the actual target. [Target][target] · [Mathlib smooth embedding][mathsmooth] · [Mathlib immersion][mathimm]

## Source identities

The manuscript revision is `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The target source files below were matched by path and Git blob against the local inventory for commit `d168aac74c00c613596481203a011b8d9bff09c8`. For the two dependencies, the listed source bytes match the indicated pinned commits. This records a source review. The task did not rerun any historical build.

| Repository and fixed revision | Source file | Git blob |
| --- | --- | --- |
| target, `d168aac74c00c613596481203a011b8d9bff09c8` | `CriticalEmbedding/Reference/InterfaceDraft.lean` | `f87322759b8bb5121523bdc574a8dde7fd214a33` |
| target, same revision | `CriticalEmbedding/Reference/HeightCharts.lean` | `74383e6cbc319d8ccb5ccc81274b66acbae66451` |
| target, same revision | `CriticalEmbedding/Reference/HeightPathControl.lean` | `02f837a2ceb72818ff3dec1d3b9a3833ee3f7e91` |
| target, same revision | `CriticalEmbedding/Reference/HeightStability.lean` | `7f5720a8cd48776cc827ca07e6c99bbc865689a2` |
| target, same revision | `CriticalEmbedding/Endpoint/NativeSeriesEndpoint.lean` | `06cef14677c2d5c757b8a0ac833d7de01b5dad2a` |
| target, same revision | `CriticalEmbedding/Endpoint/SmallCorrectionFamily.lean` | `1dc106761df1c12a13b48f7dd55bd1e11f59380b` |
| target, same revision | `CriticalEmbedding/Foundations/Target.lean` | `ed0881b479ad7be23df395174b1b3fe962363e71` |
| globalEmbedding, `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` | `GlobalEmbedding/Offline/UniformDiagonalSeparation.lean` under `src/Foundations` | `c0e98311821ebd99ad19d8d884f5fa715544c2bb` |
| globalEmbedding, same revision | `GlobalEmbedding/Offline/CoincidenceAvoidanceEmbedding.lean` under `src/Foundations` | `b159660be215b11386a46d847c2be7743f63ed70` |
| Mathlib, `56a005855ea17e0b0958f73ec801ae140b0a1679` | `Mathlib/Geometry/Manifold/SmoothEmbedding.lean` | `1691d51b373d628db4964b06f4421c9ea5f9d316` |
| Mathlib, same revision | `Mathlib/Geometry/Manifold/Immersion.lean` | `535373e822f5049e9bce389afa334629c395d72a` |

[paper]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3698-L3715
[definition]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Reference/InterfaceDraft.lean#L44
[height]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Reference/HeightCharts.lean#L271
[perturb]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Reference/HeightPathControl.lean#L107
[closed]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Reference/HeightStability.lean#L78
[history]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Reference/HeightPathControl.lean#L122
[series]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Endpoint/NativeSeriesEndpoint.lean#L112
[family]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Endpoint/SmallCorrectionFamily.lean#L82-L170
[diagonal]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Offline/UniformDiagonalSeparation.lean#L285-L438
[criterion]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Offline/CoincidenceAvoidanceEmbedding.lean#L241
[target]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Foundations/Target.lean#L24-L36
[mathsmooth]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/SmoothEmbedding.lean#L70
[mathimm]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/Immersion.lean#L88-L101
