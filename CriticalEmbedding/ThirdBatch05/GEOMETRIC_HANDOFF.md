# Applying the covering and marked-zero results to the actual compression

This handoff maps the hypotheses of Q1 and K4 to the original Stress construction at one fixed slow parameter \(y=(x,d)\). It records zero new claims, public Lean declarations or native results. The original Stress owner retains the projective mark, its bundles, its section and identification of the exceptional locus. Q1 and K4 below refer to their published theorem contracts. [papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex][paper] (Git blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`). [CriticalEmbedding/ThirdBatch05/Q1_BLUEPRINT.md][q1] (Git blob `dde7ef810062b45f816dc9bd3f7dc21d8d186f16`). [CriticalEmbedding/ThirdBatch05/K4_BLUEPRINT.md][k4] (Git blob `b181e0d3bb798545488887ce43cc9fbbd5a7e970`).

## The projective mark and its real line

At \(z=(\theta,L)\in B=\mathbb T^p\times\mathbb P(E_x^*)\), the line is the actual subspace \(L\subset E_x^*\). Q1's proposed `CriticalEmbedding.ThirdBatch05.isManifold_and_isLocalDiffeomorph_of_quotientCovering` takes an actual `IsQuotientCoveringMap π G` and smoothness of each deck map. Its output uses the covering-induced charts. An application must identify the chosen quotient presentation and its sign action, verify its covering witness and identify those charts with the ones used on the mark. K4 additionally requires a compact, finite-dimensional, boundaryless `C¹` manifold of marks. The torus factor and its product with the projective factor enter here. [Q1 contract][q1] · [K4 contract][k4]

| Existing source | Input and output for the real line |
|---|---|
| [CriticalEmbedding/SignedPencils/P02/ProjectiveGapCover.lean][p02gap] (Git blob `fa13442940172cbd640a234775e8479f300b0f45`) | `CriticalEmbedding.SignedPencils.P02.ProjectiveTestPlane` uses the quotient of the real unit sphere by equality up to sign. `CriticalEmbedding.SignedPencils.P02.projectiveQuotientOpen` gives an open quotient map. `CriticalEmbedding.SignedPencils.P02.projectiveTestPlaneEquiv` gives an algebraic equivalence with real projectivization. |
| [CriticalEmbedding/SignedPencils/P02/ProjectiveUnitSection.lean][p02unit] (Git blob `3204b3194d5265b387a59b9b38beb9f90792f05c`) | `CriticalEmbedding.SignedPencils.P02.exists_local_projectiveUnitSection` gives an open neighborhood and a continuous unit lift with the correct quotient value. `CriticalEmbedding.SignedPencils.P02.projectiveLineVector` represents \(u\mapsto\langle w,u\rangle u\) independently of sign. |
| [CriticalEmbedding/SignedPencils/P02/TautologicalProjector.lean][p02tensor] (Git blob `3789e5e38d05db68514db71472a66e1af2322c54`) | `CriticalEmbedding.SignedPencils.P02.tensorLineProjector_neg` proves sign invariance. `CriticalEmbedding.SignedPencils.P02.continuous_projectiveTensorProjector` proves joint continuity in the line and the ambient operator. `CriticalEmbedding.SignedPencils.P02.tautologicalTensorEquiv` identifies the algebraic tensor of the chosen real span and the operator range with the image of the tensor projector, fiber by fiber. |
| [CriticalEmbedding/SignedPencils/P02/ProjectorCharts.lean][p02charts] (Git blob `128645edb71f71458cef2585ff68b152edac4d39`) | `CriticalEmbedding.SignedPencils.P02.projector_local_chart` assumes a continuous idempotent family of operators on a complete normed space (automatic for the finite-dimensional real fiber here) and supplies continuous inverse ambient operators identifying nearby images. Its regularity contract is continuity. |
| [CriticalEmbedding/SignedPencils/P02/ComplexTautologicalLine.lean][p02complex] (Git blob `494342430efee8abafc1900dc845784e764d3477`) and [CriticalEmbedding/SignedPencils/P02/FiniteProjectorBundle.lean][p02finite] (Git blob `cceef4ca30b8bba3ff8601808798d4a6bc91b030`) | `CriticalEmbedding.SignedPencils.P02.complexTautologicalProjection` has complex-linear values. `CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle` records a continuous idempotent in a finite-dimensional complex model. These hypotheses and conclusions specify the scalar field and regularity of that construction. |
| [src/Foundations/GlobalEmbedding/Paper/PlanarRealRankOneProjector.lean][yang] (Git blob `e67c95ceb2774eaa4ac32d188d65bbb7efa002fb`) | `GlobalEmbedding.Paper.planarProjectiveProjector_contMDiff` proves smoothness on the native sign quotient of the complex \(C\)-coordinate sphere for \(C>0\), with real ambient dimension \(2C\). `GlobalEmbedding.Paper.planarSphereProjector_range` identifies the real span upstairs. `GlobalEmbedding.Paper.planarProjectiveProjector_idempotent` and `GlobalEmbedding.Paper.planarProjectiveProjector_finrank` give the pointwise idempotence and rank downstairs. |

### Constructing the actual line from a smooth projector

On the actual projective quotient, the original Stress owner supplies the real operator family \(\Pi\), its \(C^\infty\) dependence in the chosen quotient charts, idempotence, rank one and \(\operatorname{range}\Pi(L)=L\) as subspaces of the same covector space. If the Riesz model in \(E_x\) is used, transport that equality to \(E_x^*\) along the specified identification. Q1 gives smooth local inverses after the owner verifies the actual sign covering. Those inverses can test smoothness of a sign-invariant projector formula upstairs. The continuous P02 projector results supply the corresponding continuity and sign identities. Yang's smooth result is available in its specified \(2C\)-dimensional model. [Q1 contract][q1] · [P02 unit section][p02unit] · [P02 projector][p02tensor] · [Yang projector][yang]

With the actual smooth projector in hand, the following construction uses only existing declarations. It applies to a fixed-rank smooth idempotent \(P_b\) on a finite-dimensional real normed space \(E\), with \(d=\dim E\) and \(\dim\operatorname{range}P_b=r\).

1. Set \(A_b=1-P_b\) on the trivial bundle with fiber \(E\). `ContinuousLinearMap.IsIdempotentElem.toLinearMap` gives idempotence of the underlying linear map. `LinearMap.IsIdempotentElem.range_eq_ker_one_sub` then gives \(\operatorname{range}P_b=\ker A_b\) as submodules of \(E\). Applying `LinearMap.finrank_range_add_finrank_ker` to \(A_b\) gives \(\dim\operatorname{range}A_b=d-r\) at each point. This works for nonorthogonal idempotents as well. [Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Idempotent.lean][idemp-clm] (Git blob `55d4d3a8c4985a63d7f1e58cbd6a45499d36ff03`). [Mathlib/LinearAlgebra/Projection.lean][idemp-range] (Git blob `ee8e2da094ad7b150881c52490138a35da4226f2`). [Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean][rank-nullity] (Git blob `df7fee03d9459669352f630d7631741e9f96314c`).
2. Take `V = T = Bundle.Trivial B E`. The input `hA` is smoothness of the **Hom total-space section** \(b\mapsto(b,A_b)\). In the trivial frames, `contMDiffAt_hom_bundle` reduces it to smoothness of the identity base map and the operator map `contMDiff_const.sub hP`, where `hP` proves smoothness of \(P\). With the rank identity `hrA` from step 1, `CriticalEmbedding.Phase1.constantRankBundleKernelPrebundle I E E V T A (d - r) hA hrA` supplies `VectorPrebundle ℝ (Fin (d - (d - r)) → ℝ) (fun b ↦ (A b).ker)`. `CriticalEmbedding.Phase1.constantRankBundleKernelPrebundle_isContMDiff` supplies `IsContMDiff I ∞`. This constant-rank constructor allows a proper image for \(A_b\). [Hom coordinates][hom] · [CriticalEmbedding/Foundations/Phase1/ConstantRankBundleKernel.lean][constant-rank] (Git blob `cb316803388e4aea9936cf393245c6ca21c2d511`).
3. Use `funext` on the pointwise equality from step 1 to obtain equality of the two **submodule families**. Transport the prebundle, its smoothness proof and its subtype inclusion explicitly along that equality. The resulting fibers are the literal `(P b).range` with their inherited fiber topologies. The transported prebundle gives the assembled total-space topology, fiber bundle, vector bundle and smooth bundle structure via `VectorPrebundle.contMDiffVectorBundle`. `CriticalEmbedding.Phase1.constantRankBundleKernelSubtype_contMDiff` and `CriticalEmbedding.Phase1.constantRankBundleKernelTotalInclusion_contMDiff` supply smoothness of the inclusion as a Hom section and as a total-space map. The transport uses propositional equality. Comparing this total space to a separately defined `imageTotal` with an ambient subtype topology would require a further topology comparison and, for a diffeomorphism, compatible smooth atlases. [Mathlib/Geometry/Manifold/VectorBundle/Basic.lean][basic] (Git blob `d92d5ddd8741ccf5cf789d38c5c70db93b435092`). [CriticalEmbedding/Foundations/Phase1/ConstantRankKernelMetric.lean][constant-rank-inclusion] (Git blob `96c3e55c16b4f6e5f347d5e2c37b32f7f5f3bdc6`).

The raw model `Fin (d - (d - r)) → ℝ` suffices for K4. When \(r\le d\), the natural-number expression simplifies to \(r\), and `CriticalEmbedding.Phase1.euclideanModelPrebundle` with `CriticalEmbedding.Phase1.euclideanModelPrebundle_isContMDiff` gives the Euclidean model if desired. On an empty base, a pointwise rank premise is vacuous and cannot by itself give \(r\le d\). The raw model remains available there. The constant-rank theorem requires \(C^\infty\) input and yields a smooth bundle, hence also the \(C^1\) structure K4 requires. A finite-order assumption on \(P\) alone does not establish its \(C^\infty\) premise. [CriticalEmbedding/Foundations/Phase1/ModelTransport.lean][euclid-model] (Git blob `8c514bbaaed0283f7aa5168b61a13a684c306974`).

## The kernel \(W\) and the target \(D\)

- **Actual kernel.** For smooth real source and target vector bundles with real inner-product models and finite-dimensional source model, `CriticalEmbedding.Phase1.bundleKernelPrebundle` takes a smooth Hom section \(H\) with every \(H_\theta\) surjective. `CriticalEmbedding.Phase1.bundleKernelPrebundle_isContMDiff` gives its smooth coordinate changes for the literal fibers \(\ker H_\theta\). `CriticalEmbedding.Phase1.bundleKernelSubtype_contMDiff` and `CriticalEmbedding.Phase1.bundleKernelTotalInclusion_contMDiff` give respectively the smooth Hom section and total-space map for the subtype inclusion. The original application supplies its held row map, smoothness, surjectivity and the identification \(W_{y,\theta}=\ker H_\theta\). For a positive-rank projector \(P_L\), \(1-P_L\) on the entire ambient fiber has proper image. The surjective-row constructor used for the held map therefore does not apply to the complementary operator on the whole ambient space. The constant-rank constructor above handles precisely that case. [CriticalEmbedding/Foundations/Phase1/BundleKernel.lean][kernel] (Git blob `8121bd6efc93bd4792d780f1e83d896056bf4631`). [CriticalEmbedding/Foundations/Phase1/KernelSubbundle.lean][kincl] (Git blob `6bd183c9ef89af9faf3229bb241bce28f9e7902e`).
- **Pullback to the product mark.** `ContMDiffVectorBundle.pullback` transports a smooth bundle along a bundled smooth map. Use the first projection for \(W_{y,\theta}\) and the second for \(L\), after identifying the fixed-\(y\) families. The two criteria in `CriticalEmbedding.NewBatch05.PullbackKernelAtlas` have different targets. For a smooth \(f:B\to A\), smooth source and target bundles with finite-dimensional real inner-product models, and an everywhere-surjective smooth Hom section \(H\) on \(A\), `CriticalEmbedding.NewBatch05.pullbackKernel_param_contMDiff_iff` compares two total spaces **over \(B\)**. One uses the native kernel atlas of the pulled-back row \(H_{f(b)}\). The other pulls back the Euclidean-model kernel atlas of the original row. The parameterized vector on the right retains the base point `(p y).proj : B` and the fiber vector `(p y).snd`. Both sides test \(C^\infty\). For the criterion that actually enters the material total space over \(A\), use `CriticalEmbedding.NewBatch05.contMDiff_into_pullback_iff`. It says \(p:Y\to\operatorname{TotalSpace}(f^*E)\) is smooth iff its base map to \(B\) and its `Bundle.Pullback.lift` to the total space of \(E\) over \(A\) are smooth. [Material lift criterion][klift] · [Mathlib/Geometry/Manifold/VectorBundle/Pullback.lean][pull] (Git blob `d2247ff1dc2d4671f915e4906c03055b82813ea9`). [CriticalEmbedding/NewBatch05/PullbackKernelAtlas.lean][kpull] (Git blob `b8be04693268025ac8bdde2681a8fbc617997c47`).
- **Dual and Hom.** `Bundle.Trivial.contMDiffVectorBundle` supplies the real scalar bundle. `ContMDiffVectorBundle.continuousLinearMap` supplies the bundle of continuous linear maps between two smooth vector bundles over the same base. Apply it first to \(W,\mathbb R\), then to \(L,W^*\), with `W →L[ℝ] ℝ` representing the continuous dual \(W^*\). For a finite projective real line, `dualTensorHomEquiv` has the algebraic type `Module.Dual ℝ L ⊗[ℝ] N ≃ₗ[ℝ] (L →ₗ[ℝ] N)`. At each finite-dimensional Hausdorff real domain, `LinearMap.toContinuousLinearMap` identifies algebraic maps with continuous linear maps as a linear equivalence. Apply it to \(W\to\mathbb R\) to interpret the second dual factor, and to \(L\to N\) for the outer Hom, with \(N\) the continuous dual of \(W\). The same equivalence on \(L\to\mathbb R\) interprets the first algebraic dual as a continuous dual if needed. This supplies the fiber identifications. Using a separately constructed tensor bundle also requires smooth compatibility with its bundle charts. [Trivial bundle][basic] · [Mathlib/Geometry/Manifold/VectorBundle/Hom.lean][hom] (Git blob `2a15891573ff6444260fa093091993fda8995653`). [Mathlib/LinearAlgebra/Contraction.lean][tensor] (Git blob `50fc4a00e3e0b10c13b58f1e8e723b693e986a4a`). [Mathlib/Topology/Algebra/Module/FiniteDimension.lean][linear-continuous] (Git blob `14ed5b52791ce6824bdd67e73021ccabdb947644`).
- **Same section.** With \(w\in W_{y,\theta}\) and \(\lambda\in L\), the map is \(s((A,u),(\theta,L))(\lambda)(w)=\lambda\bigl(\sum_i t_i(y,\theta)(w)\,\boldsymbol{\cdot}\, A_i(r_i(\alpha_i(\theta)))+u(\theta)(w)\bigr)\), where the dot is real scalar multiplication (Lean `•`), using the kernel inclusion for \(u(\theta)(w)\). The angle, the restricted rows and the perturbation must all use this same marked fiber. `contMDiffAt_hom_bundle` tests smoothness in Hom coordinates and `ContMDiffAt.clm_bundle_apply` gives smooth evaluation. For finite-dimensional source model, `CriticalEmbedding.NewBatch05.contMDiff_bundleHom_iff_totalSpace` identifies smoothness of a Hom section with smoothness of its total-space evaluation at the specified order. `CriticalEmbedding.NewBatch05.contMDiff_pullback_bundleHom_iff_material_lift` tests a pulled-back Hom section by the smooth base and material lift at order \(\infty\). For this joint parameter family, `contMDiffAt_hom_bundle` accepts a map from the full parameter-times-mark source into the Hom total space. The global `contMDiff_bundleHom_iff_totalSpace` criterion instead takes a Hom section over the identity of its base. To use it on all parameters, pull the bundles back along `Prod.snd` from the ambient coefficient space times the mark, give the same section over that product, and identify its lift to the original total space. Checking each fixed-parameter slice alone leaves the joint regularity open. These results still require the actual smooth rows, mode evaluations, kernel inclusions and coefficients in the displayed expression. [Hom coordinates and evaluation][hom] · [CriticalEmbedding/NewBatch05/HomEvaluation.lean][homtotal] (Git blob `6f06b3d75952cdd25fdd80d2b8173ce80a1e9768`). [CriticalEmbedding/NewBatch05/PullbackHomAtlas.lean][homlift] (Git blob `85f9b4f1703e22cc8d2526e62d2a9012bfd5b149`).

## Parameters and the exact K4 output

Write \(P_{\rm sph}\) for the paper's product of energy spheres. K4's parameter space `P` can be the finite-dimensional normed space of all coefficient tuples times \(U\). At fixed \(y\), use four columns in \(E_x\) for each label. `PiLp 2 (fun _ : Fin 4 => Eₓ)`, defined by `WithLp 2 (Fin 4 → Eₓ)`, gives \(\|A_i\|^2=\sum_{j=1}^4\|A_i e_j\|^2\) by `PiLp.norm_sq_eq_of_L2`. The ordinary function-space norm on `Fin 4 → Eₓ` is the sup norm, while the default norm on continuous linear maps is the operator norm. The original energy sphere uses the four-column Hilbert norm. In real matrix coordinates use an orthonormal basis of \(E_x\), the prescribed orthonormal energy coordinates for the columns, the `Matrix.Norms.Frobenius` scope and `Matrix.frobenius_norm_def`. An arbitrary basis suffices to compare ranks. K4 only needs continuity of the resulting inclusion into the ambient space. [Energy convention][paper] · [Mathlib/Analysis/Normed/Lp/PiLp.lean][columns] (Git blob `7f5da5784f6f866c9597a76bf2b065ce5313f333`). [Mathlib/Analysis/Matrix/Normed.lean][frobenius] (Git blob `8c650b1f1df281498fe6697e24127ed0d0b74312`).

| Actual parameter space used as K4's `Q` | Continuous map `g` to the coefficient ambient space times \(U\) |
|---|---|
| \(P_{\rm sph}\times U\) | \((A,u)\mapsto((A_i)_i,u)\), with the subspace inclusion on each coefficient sphere |
| \(P_{\rm sph}\) | \(A\mapsto((A_i)_i,0)\), using the paper's small inclusion |

The two choices retain the topology of the actual parameter manifold \(H\). K4 only asks for `Continuous g`, so a global chart on \(H\) is unnecessary. The same finite sum defines an ambient extension in the coefficient variables. Its dependence on \(A,u\) is linear for fixed mark. The remaining analytic input `hs` is joint `ContMDiffAt` of the total-space section on the full ambient parameter space times \(B\) at every \((g(q),z)\). Smoothness after restriction to the coefficient spheres alone gives a weaker input. [K4 complete type][k4] · [Actual compression and perturbation][paper]

At a zero, `CriticalEmbedding.NewBatch10.sectionVerticalDerivativeAtZero_eq` proves the equality of the resulting map \(T_zB\to D_z\) in two valid trivializations. `CriticalEmbedding.NewBatch10.mvfderiv_bundleMap_apply_at_section_zero` computes the derivative after a fiberwise linear map to a fixed normed target when its total-space evaluation and the given section are differentiable at the required points. The original owner identifies the kernel predicate of the actual derivative and compares distinct roots in \(B\), where opposite unit representatives give the same projective mark. [CriticalEmbedding/NewBatch10/SectionZeroDerivative.lean][b10] (Git blob `7fb2a520115f6e639464caeda1707d614b0155ca`). [CriticalEmbedding/NewBatch10/SectionZeroNaturality.lean][b10nat] (Git blob `dc00dfb06226074bd800fb5e0809fce5a28ac2fe`).

With these identifications, the K4 contract gives closedness in \(H\) of the parameters admitting two distinct roots or a root with noninjective mark derivative. For the additional \(D_{\rm low}\) of line 1513, `CriticalEmbedding.NewBatch01.isOpen_matrix_rank_ge h 4 3` already proves that rank at least three is open in the entry coordinates of an \(h\)-by-four real matrix. `isOpen_setOfPred_nat_le_rank` gives the continuous-linear-map version. `CriticalEmbedding.Stress.eventually_finrank_range_ge_of_apply` applies it to actual coefficient paths. For either actual \(H\), identify each original \(A_i\) with its continuous coordinate map, pull this rank-open locus back along each of those maps, take the finite intersection and then the complement. This complement is \(D_{\rm low}\). On \(P_{\rm sph}\times U\) the coefficient maps simply ignore \(u\). Union with the K4 set gives \(T\). Its inverse image in the actual \(J\) is closed once the original incidence projection \(J\to H\) is continuous. [K4 contract][k4] · [Manuscript, line 1513][exception] · [CriticalEmbedding/NewBatch01/RankOpen.lean][rank] (Git blob `867ccb124a3f63cbb2627f5ee26dfddf58b7d407`). [Mathlib/Analysis/Normed/Module/FiniteDimension.lean][clmrank] (Git blob `2621b1116ba3fe77f7c9b9be75282a880e893b87`). [CriticalEmbedding/Stress/SphereRankWindow.lean][ranksphere] (Git blob `7ebbe10e4060284782c5863ada2c1b54a69f809b`).

[paper]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1482
[q1]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d6d8aabc2c9bc7f20580e819d5de348a26b1eccf/CriticalEmbedding/ThirdBatch05/Q1_BLUEPRINT.md#L7
[k4]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/8af627fbbff082f9bf6f72f49736efc8788897ed/CriticalEmbedding/ThirdBatch05/K4_BLUEPRINT.md#L26
[p02gap]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/SignedPencils/P02/ProjectiveGapCover.lean#L19
[p02unit]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/SignedPencils/P02/ProjectiveUnitSection.lean#L22
[p02tensor]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/SignedPencils/P02/TautologicalProjector.lean#L26
[p02charts]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/SignedPencils/P02/ProjectorCharts.lean#L34
[p02complex]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/SignedPencils/P02/ComplexTautologicalLine.lean#L19
[p02finite]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/SignedPencils/P02/FiniteProjectorBundle.lean#L19
[yang]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/PlanarRealRankOneProjector.lean#L51
[basic]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean#L655
[kernel]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Foundations/Phase1/BundleKernel.lean#L250
[kincl]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Foundations/Phase1/KernelSubbundle.lean#L58
[pull]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Pullback.lean#L39
[kpull]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/PullbackKernelAtlas.lean#L118
[hom]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Hom.lean#L125
[tensor]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Contraction.lean#L283
[homtotal]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/HomEvaluation.lean#L33
[homlift]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/PullbackHomAtlas.lean#L77
[b10]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch10/SectionZeroDerivative.lean#L27
[b10nat]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch10/SectionZeroNaturality.lean#L27
[klift]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/PullbackKernelAtlas.lean#L36
[linear-continuous]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/FiniteDimension.lean#L304
[columns]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Lp/PiLp.lean#L792
[frobenius]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Matrix/Normed.lean#L561
[rank]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch01/RankOpen.lean#L23
[clmrank]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Module/FiniteDimension.lean#L331
[ranksphere]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Stress/SphereRankWindow.lean#L18
[exception]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1513
[idemp-clm]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Idempotent.lean#L43
[idemp-range]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Projection.lean#L705
[rank-nullity]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean#L173
[constant-rank]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Foundations/Phase1/ConstantRankBundleKernel.lean#L238
[constant-rank-inclusion]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Foundations/Phase1/ConstantRankKernelMetric.lean#L60
[euclid-model]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Foundations/Phase1/ModelTransport.lean#L369
## Keeping the full first equation in the local exceptional-set chart

The original Stress S02 argument at TeX 1515–1522 needs a chart whose entire parameter domain satisfies the first marked equation. This allows the chart retaining the first mark to take values in the incidence space $J$. The following interface is a reuse proposal for that owner. There is no R1 claim, Lean source, declaration, native result, or change to the ThirdBatch05 release gates. The anonymous examples below are proposed consumer types. [Fixed manuscript, Git blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`][r1-paper]

At main `0d15805485ff565dbad158b764bee1d405d503a8` the scope review covered Issue #1 through comment `7465156052`. The original Stress team retains the actual exceptional locus and both projected dimension estimates. [Original ownership boundary][r1-owner]

### Candidate interface

The three universes `uE uF uG` are independent. The signatures use `open Set` and `open scoped ContDiff`. The consumer below also uses an independent `uY`. The operator $A$ is the derivative of the actual pair of functions.

```lean
theorem exists_regular_containing_graph_preserving_first_zero
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type uG} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} (hU : IsOpen U) {f₁ : E → F} {f₂ : E → G}
    (h₁ : ContDiffOn ℝ ∞ f₁ U) (h₂ : ContDiffOn ℝ ∞ f₂ U)
    {x : E} (hx : x ∈ U) (hz₁ : f₁ x = 0) (hz₂ : f₂ x = 0)
    (hsurj : Function.Surjective (fderiv ℝ f₁ x)) :
    let f := fun y : E => (f₁ y, f₂ y)
    let A := fderiv ℝ f x
    let K := A.ker
    Module.finrank ℝ K + Module.finrank ℝ A.range = Module.finrank ℝ E ∧
      ∃ (V : Set E) (W : Set K) (g : K → E),
        IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsOpen W ∧ (0 : K) ∈ W ∧
          ContDiffOn ℝ ∞ g W ∧ V ∩ f ⁻¹' {0} ⊆ g '' W ∧
            g '' W ⊆ V ∩ f₁ ⁻¹' {0}
```

The displayed Lean header, including its final line feed, is 948 bytes, Git blob `4c2395829f5adfb63e481eed07178d12ec7ccf6e`, SHA-256 `764d5da00741791f1e43b3e11c722817ddd6f3014f588bb591ad282cedb4a0ca`.

### Proof obligations and existing producers

1. Write $P=Df_1(x)$, $Q=Df_2(x)$ and $T=Q|_{\ker P}$. The local differentiability given by the open set and the two smoothness hypotheses yields $A=P\mathbin{\mathrm{prod}}Q$. Give $F$ its finite-dimensional instance using the surjectivity of $P$. The space $K_2=\operatorname{range}T\subset G$ is finite-dimensional as the image of a finite-dimensional source. `Submodule.ClosedComplemented.of_finiteDimensional` on this real normed $G$ supplies a continuous linear `π : G →L[ℝ] K₂` satisfying `∀ k : K₂, π k = k`. Both codomains in the proposed header need only their displayed normed-space instances. [Hahn–Banach, blob `1e27b6fb5ced7c830c15f78e3771775e3ed3ed66`][r1-hb] · [Closed complement contract, blob `f8b9305f1ce1613b4fec4c97ca03ac903c6e7959`][r1-complement]
2. Form the actual smooth map `r y = (f₁ y, π (f₂ y))` on the same $U$. On `P.ker` the second block `π.comp Q` agrees pointwise with `T.rangeRestrict`. The latter is onto by `LinearMap.surjective_rangeRestrict`. With surjectivity of $P$, the backward implication of `CriticalEmbedding.Stress.surjective_prod_iff_held_kernel` gives surjectivity of (Dr(x)). This uses the original Stress theorem directly. [Held-row theorem, blob `c3722abbfa214e303b9342bad9dbd2b2f817078b`][r1-held] · [Range restriction, blob `68da160ea35f390e4fed6b75165cc7cb048f752a`][r1-range]
3. Prove the equality `(fderiv ℝ r x).ker = A.ker` as submodules of $E$. Once $Pz=0$, $Qz$ belongs to $K_2$, so $\pi(Qz)=0$ exactly when $Qz=0$. Ordinary `LinearMap.finrank_range_add_finrank_ker` on the original $A$, with the summands commuted, supplies the requested dimension identity. [Product kernels, blob `f8c185f261b25d8acec08802fbda20b3c4974188`][r1-prod] · [Rank–nullity, blob `df7fee03d9459669352f630d7631741e9f96314c`][r1-rank]
4. Apply `GlobalEmbedding.Paper.regular_level_local_graph` to $r$ on $U$. It gives open $V,W$, $x\in V\subseteq U$, $0\in W$, and the same smooth $g$ with `g '' W = V ∩ r ⁻¹' {0}`. Before taking the existential witnesses apart, rewrite their dependent domain by the kernel equality from step 3. This puts $W$ and $g$ on the literal subtype `A.ker`. An explicit alternative is `ContinuousLinearEquiv.ofEq` from the actual kernel to the reduced kernel, followed by preimage of $W$ and precomposition of $g$. The rewrite avoids that extra import. [Yang regular graph, blob `47549bd8825463e0667aebfefadf76709de97932`][r1-graph] · [Continuous transport, blob `5fa2b2e0e33940015ad684341f6e45a6db3332d0`][r1-transport]
5. If both original equations vanish at $y\in V$, then $r(y)=0$ and $y\in g(W)$. Conversely each $y\in g(W)$ lies in $V$ and the literal first component of $r(y)$ gives $f_1(y)=0$. These two inclusions are the information used by the projections to $H$ and $J$. The owner must still construct the true marked blocks and their ranks for each case, restrict the projection retaining the first mark to the resulting $J$, and establish the required dimension bound before countable extraction. [Fixed manuscript][r1-paper]

### Anonymous consumer types for the original owner

The first consumer uses one chart for the dimension bound, the exceptional subset and the projected image. Smoothness of `σ` is needed only on the first zero set inside $U$. Membership of $R$ in the full zero set replaces any extra regularity hypothesis on $R$.

```lean
example
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type uG} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Y : Type uY} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U R : Set E} (hU : IsOpen U) {f₁ : E → F} {f₂ : E → G}
    (h₁ : ContDiffOn ℝ ∞ f₁ U) (h₂ : ContDiffOn ℝ ∞ f₂ U)
    {x : E} (hx : x ∈ U) (hz₁ : f₁ x = 0) (hz₂ : f₂ x = 0)
    (hsurj : Function.Surjective (fderiv ℝ f₁ x))
    (hR : ∀ y ∈ R, f₁ y = 0 ∧ f₂ y = 0)
    (σ : E → Y) (hσ : ContDiffOn ℝ ∞ σ (U ∩ f₁ ⁻¹' {0}))
    (r : ℕ) (hr : r ≤ Module.finrank ℝ (fderiv ℝ (fun y : E => (f₁ y, f₂ y)) x).range) :
    let K := (fderiv ℝ (fun y : E => (f₁ y, f₂ y)) x).ker
    Module.finrank ℝ K ≤ Module.finrank ℝ E - r ∧
      ∃ (V : Set E) (W : Set K) (g : K → E),
        IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsOpen W ∧ (0 : K) ∈ W ∧
          ContDiffOn ℝ ∞ (σ ∘ g) W ∧ (∀ k ∈ W, f₁ (g k) = 0) ∧
          σ '' (R ∩ V) ⊆ (σ ∘ g) '' W
```

The second consumer allows an infinite-dimensional second target. For $v\ne 0$, the joint zero is the origin and the derivative kernel is the vertical line. The reduced second block vanishes here, so the regular host obtained by steps 1–5 retains the entire first equation on its open kernel parameter domain.

```lean
example {G : Type uG} [NormedAddCommGroup G] [NormedSpace ℝ G] (v : G) :
    let f := fun p : ℝ × ℝ => (p.1, (p.1 + p.2 ^ 2) • v)
    let K := (fderiv ℝ f 0).ker
    ∃ (V : Set (ℝ × ℝ)) (W : Set K) (g : K → ℝ × ℝ),
      IsOpen V ∧ (0 : ℝ × ℝ) ∈ V ∧ IsOpen W ∧ (0 : K) ∈ W ∧
        ContDiffOn ℝ ∞ g W ∧ V ∩ f ⁻¹' {0} ⊆ g '' W ∧
          (∀ k ∈ W, (g k).1 = 0)
```

### Validation boundary at the fixed pins

The direct candidate imports are `CriticalEmbedding.Stress.KernelSurjectivity`, `GlobalEmbedding.Paper.RegularLevelLocalGraph` and `Mathlib.Analysis.LocallyConvex.HahnBanach`. The first two files have ordinary imports and no `module` header. The project pins Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` on Lean 4.35.0. The root default target is the `CriticalEmbedding` library, whose entry imports `CriticalEmbedding.Foundations.Target`. [Project configuration][r1-lake] · [Project release contract][r1-contract]

The original Stress team has two positive, separately scoped precedents. Its isolated checks for the held-row lemma and for the fixed-mark graph using this Yang theorem each exited 0 under `lake env lean -j 1 -DwarningAsError=true`. Its explicit ordinary `lake build` of five named Phase1 Stress targets, including `FiberInterface`, also exited 0 and preserved the import warnings in its raw log. Its ordinary default `lake build` checked the default entry separately. A future original-owner implementation could run strict Lean on the actual producer and readers, query the theorem’s axioms, and run both explicit and default Lake commands with full logs. Each of these checks awaits a real R1 source and a new run. [Strict held-row receipt][r1-heldcheck] · [Strict fixed-mark graph receipt][r1-graphcheck] · [Explicit ordinary Lake receipt][r1-stresslake] · [Explicit raw warning log][r1-stresslog] · [Default Lake receipt][r1-defaultlake]

Lean 4.35 rejects a modern `module` importing a legacy module. With a legacy entry, Lake visits the imports of both legacy dependencies and reports warnings on their direct Mathlib edges, since Mathlib sets `requiresModuleSystem := true`. Reading previously built objects still requires the dependency import information. ThirdBatch05 published separate gates for the unchanged default build and the explicit owned `--wfail` build. Its packet-03 owned build exited 1 on the same warning class. The ordinary Stress route retains its own evidence scope. ThirdBatch05 has made no R1 release, change to its runner, or addition to its modern `All` entry. [Lean loader][r1-loader] · [Lake import traversal][r1-traversal] · [Mathlib configuration][r1-mathlake] · [ThirdBatch05 release gates][r1-release] · [Observed warning failure][r1-warning]

[r1-owner]: https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460570369
[r1-paper]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1515-L1522
[r1-held]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/0d15805485ff565dbad158b764bee1d405d503a8/CriticalEmbedding/Stress/KernelSurjectivity.lean#L25-L46
[r1-graph]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/RegularLevelLocalGraph.lean#L27-L37
[r1-hb]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/LocallyConvex/HahnBanach.lean#L120-L125
[r1-complement]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/Complement.lean#L87-L88
[r1-range]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Module/Submodule/Range.lean#L461-L464
[r1-rank]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean#L170-L180
[r1-prod]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Prod.lean#L449-L454
[r1-transport]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/Equiv/Submodule.lean#L28-L42
[r1-lake]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/0d15805485ff565dbad158b764bee1d405d503a8/lakefile.lean
[r1-contract]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/0d15805485ff565dbad158b764bee1d405d503a8/COORDINATION.md
[r1-heldcheck]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/0d15805485ff565dbad158b764bee1d405d503a8/CriticalEmbedding/Stress/Verification/KernelSurjectivity.published-490bbbf.json
[r1-graphcheck]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/0d15805485ff565dbad158b764bee1d405d503a8/CriticalEmbedding/Stress/Verification/NonpolarIncidenceGraph.strict08.json
[r1-stresslake]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/0d15805485ff565dbad158b764bee1d405d503a8/CriticalEmbedding/Stress/Phase1/Verification/stress-lake-build.json
[r1-stresslog]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/0d15805485ff565dbad158b764bee1d405d503a8/CriticalEmbedding/Stress/Phase1/Verification/stress-lake-build.log
[r1-defaultlake]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/0d15805485ff565dbad158b764bee1d405d503a8/CriticalEmbedding/Stress/Phase1/Verification/lake-build-with-runtime.json
[r1-loader]: https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Environment.lean#L2116-L2120
[r1-traversal]: https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/lake/Lake/Build/Module.lean#L403-L431
[r1-mathlake]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/lakefile.lean#L66-L70
[r1-release]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/0d15805485ff565dbad158b764bee1d405d503a8/CriticalEmbedding/ThirdBatch05/RELEASE.md#L39-L52
[r1-warning]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/0d15805485ff565dbad158b764bee1d405d503a8/CriticalEmbedding/ThirdBatch05/verification/packet-03/lake-owned.json

## The surviving marked incidence projects properly (TeX 1513–1531)

Fix the slow parameter and take either of the paper's spaces `H`. Write `B` for the compact mark space, `D_z` for the actual equation fiber, and `s(a,z)` for the same equation used to define the incidence and the exceptional parameters. Put `H' = H ∖ T` with its subspace topology. The argument uses the relation `R = {(a,z) : H' × B | s(a.val,z) = 0}` and the first projection `p : R → H'`. The original Stress owner supplies the section, the topology and smooth atlas of the actual incidence, and the identification of its given projection with this one. [Fixed paper](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1497-L1531)

**Identify the entire zero set.** Membership in `J' = J|H'` gives a root and nonpolarity. Conversely a point of `R` has a parameter outside `D_low ⊆ T`, so each actual coefficient has rank at least three. At a pole its four energy columns are a scalar multiple of the single height Riesz tensor for the nominated mark. Specialize `CriticalEmbedding.Stress.rank_le_of_mem_heightRiesz_span` to `Fin 1` with that one tensor. Its span contains these columns, so the coefficient's rank is at most one. This proves nonpolarity once the owner identifies the pole formula for the actual four columns. Thus both directions use the same equation, and `J'` contains every root over `H'`. Identify the nested subtypes on their existing topologies. If the implementation gives a homeomorphism `e : J' ≃ₜ R`, also give the commuting equation `π = p ∘ e`. The closedness used below is relative to the full product `H' × B`; simply restricting a proper map to an open nonpolar source would not supply it. [Original rank estimate, blob `2ee73fdbce1045ec63a8539f1fcfdc49575bc3d9`](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2afb6a4ed3c42133a1a2fb1052fd686b87d38b0b/CriticalEmbedding/Stress/TwoHeightTangents.lean#L49-L72)

**Prove relative closedness and mark uniqueness separately.** In a fixed bundle chart the fiber coordinate of the continuous section is continuous on that open chart. Fiberwise linear equivalence detects the zero vector. Its zero set is the inverse image of the closed singleton in the normed model fiber. Glue these relative statements with `TopologicalSpace.IsOpenCover.isClosed_iff_coe_preimage`. This uses the T1 property of the model fiber. It adds no separation assumption on the entire total space, `B`, or `H'`. Alternatively, a direct equality-of-two-continuous-maps proof using `isClosed_eq` requires a T2 target. The K4 contract `CriticalEmbedding.ThirdBatch05.isClosed_two_or_singular_section_zero_preimage` concerns the set of *parameters* with a double or singular root. With the original bundle data, the parameter pullback and the separate closedness of `D_low`, it gives closedness of `T` in `H`. Its double-root disjunct excluded at `a : H'` gives at most one marked root. This is uniqueness conditional on existence; parameters in the good locus can have none. Its singular-root disjunct excluded at an actual root gives injectivity of the mark derivative there. [K4 contract](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/8af627fbbff082f9bf6f72f49736efc8788897ed/CriticalEmbedding/ThirdBatch05/K4_BLUEPRINT.md#L30-L53) · [Relative closedness, blob `91b48d8ac7a0f9e352619fdcaa561a7ec0082c7f`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/LocalAtTarget.lean#L99-L122)

**Apply the existing topological APIs.** For any topological `H'` and `B` with `[CompactSpace B]`, a proof `hR : IsClosed R` and pointwise uniqueness give the following call site. To obtain `hinj`, take two members of `R` with the same first coordinate, apply uniqueness in that fiber, then use `Prod.ext` and `Subtype.ext`.

~~~lean
have hp : IsProperMap (fun x : R ↦ x.val.1) :=
  isProperMap_fst_of_compactSpace.restrict hR
have he : Topology.IsClosedEmbedding (fun x : R ↦ x.val.1) :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hp.continuous hinj hp.isClosedMap
have hΔ : IsClosed (Set.range (fun x : R ↦ x.val.1)) := hp.isClosed_range
~~~

If a homeomorphism is used, `hp.comp e.isProperMap` supplies properness for `p ∘ e`. Transport it along the given equality for `π`, and apply the same criterion with its injectivity. The properness and closed-range lines work before uniqueness. No T1/T2 hypothesis on the source or base, compactness of `H'` or `J'`, or nonemptiness of either `B` or `J'` appears. For compact `C ⊆ H'`, `hp.isCompact_preimage hC` gives compactness of its entire marked preimage. The original `CriticalEmbedding.Stress.Phase1.compactMarkedProjectionClosed {P : Type u} {K : Type v} [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K] {C : Set (P × K)} (hC : IsClosed C)` concludes `IsClosed {p : P | ∃ k : K, (p,k) ∈ C}`. Its proof uses the closedness of `Prod.fst '' C`. The original isolated `lean -j 1` receipt reports exit 0 in 2.213 s for source blob `7f95a54d77b5ffcca499d926bcbb31920327236e`, at source base `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed` and Lean `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. It certifies that file only. [Proper maps, blob `2eb4065081b2e32d0aeb7708b7af3a81234fba0f`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Maps/Proper/Basic.lean#L251-L335) · [Closed embedding criterion, blob `33da0803bf54c6f12a4c6157cbe55c0d95f17219`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Maps/Basic.lean#L843-L857) · [Original projection fragment](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2afb6a4ed3c42133a1a2fb1052fd686b87d38b0b/CriticalEmbedding/Stress/Phase1/TopologyChecks.lean#L20-L29) · [Original receipt, blob `7c8e7855dd334205af320544916fa43803698ea1`](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2afb6a4ed3c42133a1a2fb1052fd686b87d38b0b/CriticalEmbedding/Stress/Phase1/Verification/TopologyChecks.json)

**Assemble a smooth embedding for that same map.** Use the given smooth inclusion `j : J' → H' × B`. At an actual root, if `Dπ v = 0`, write `Dj v = (0,w)` in product tangent coordinates. Differentiating the same zero equation in a fixed target frame yields `d_zs(w) = 0`. Simplicity gives `w = 0`, and injectivity of `Dj` gives `v = 0`. This implication suffices for injectivity of `Dπ`. Identifying its *whole kernel* with the vertical kernel, or deriving the normal quotient, additionally needs the actual incidence tangent-space identification and chart transport. The zero-set consumer Z1T concerns an equation into a fixed normed space; application to the nontrivial equation bundle requires this original geometric work.

With boundaryless real self-models on the given domain and finite-dimensional target, apply the I2 contract `CriticalEmbedding.ThirdBatch05.isImmersionAtOfComplement_of_injective_mfderiv` pointwise using joint local smoothness of `π` on a common neighborhood, at every point. A globally smooth `π` gives that neighborhood premise immediately. Its complement `Fin (dim H' - dim J') → ℝ` uses the fixed model dimensions. Assemble `Manifold.IsImmersionOfComplement` with this one complement and then use `.isImmersion`. For the topology of this same `π`, the native final structure is `⟨hImmersion, he.isEmbedding⟩ : Manifold.IsSmoothEmbedding I J ∞ π`. Record closedness of `Δ = Set.range π` separately. The paper's codimension, complement identity with `G`, induced normal bundle, and small-slice identifications remain with the original S03 owner. The existing DAG records K4 and I2 as source candidates; Z1T also awaits native validation. This note adds no declaration or native result. [I2 contract](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2c2993bf15ec85ebd665717c88641f42cec2521b/CriticalEmbedding/ThirdBatch05/I2_BLUEPRINT.md#L9-L23) · [Native smooth embedding](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/SmoothEmbedding.lean#L67-L73) · [Original S03 obligations, blob `09df8aff933d0c8a5cd1846f8e47f6e5d65483aa`](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2afb6a4ed3c42133a1a2fb1052fd686b87d38b0b/CriticalEmbedding/Stress/Phase1/Nodes.json#L381-L404)

### Coordinate transport for the whole projection kernel

The preceding injectivity argument needs only the smooth inclusion and the differentiated zero equation. The stronger statement in TeX 1531 identifies two different tangent kernels by a linear equivalence. It is not definitional equality of the underlying Lean types.

Choose actual product charts for `H × B`, with normed models `P × N`, and a target-bundle frame with model `V`. Let `σ : P × N → V` be the coordinate expression of the original section on an open domain `U`. At its actual zero `r = (p,n)`, define
\[
L=D\sigma_r,\qquad C\xi=L(\xi,0),\qquad V_0\eta=L(0,\eta).
\]
Thus \(L(\xi,\eta)=C\xi+V_0\eta\). The symbol \(V_0\) is a continuous linear map; it is not an independently chosen substitute for the mark derivative.

For the zero subtype `Z = {x // x ∈ U ∧ σ x = 0}` equipped with the atlas returned by Z1, put `i = Subtype.val` and `t = mvfderiv I_Z i j`. The Z1T proof pattern gives
\[
\operatorname{range}t=\ker L,
\]
and the same Z1 embedding gives injectivity of `t`. In these product coordinates `π₀ = Prod.fst ∘ i`, so the actual chain rule and the derivative of the first projection give
\[
d\pi_0=\mathrm{pr}_1\circ t.
\]
For \(u\in\ker(d\pi_0)\), write \(tu=(0,\eta)\); then \(V_0\eta=L(tu)=0\). Conversely, \(V_0\eta=0\) puts \((0,\eta)\) in \(\ker L=\operatorname{range}t\); there is a unique \(u\) with \(tu=(0,\eta)\), and it lies in the projection kernel. These two assignments are inverse and linear. The actual tangent model and the mark model are finite dimensional, so the resulting linear equivalence and its inverse are continuous. This gives \(\ker(d\pi_0)\simeq_L\ker V_0\) at this point. It makes no assertion that kernels of varying rank already form a bundle.

To state the intrinsic result, the original geometric implementation must supply an actual identification `α` from its incidence patch to `Z`, with both directions smooth in the fixed atlases. Write `χ_H, χ_B` for the chosen product charts and `e_z : D_z ≃L[ℝ] V` for the chosen target frame at the mark. The required commuting derivative formulas are
\[
d\chi_H(a)\circ d\pi_j
 =\mathrm{pr}_1\circ t_{\alpha(j)}\circ d\alpha_j,
\qquad
d_zs(a,\cdot)
 =e_z^{-1}\circ V_0\circ d\chi_B(z).
\]
Consequently the intrinsic kernel equivalence sends
\[
u\longmapsto
 (d\chi_B(z))^{-1}\bigl(\mathrm{pr}_2(t_{\alpha(j)}(d\alpha_j u))\bigr).
\]
Every derivative here belongs to the displayed original map. Chart derivatives and frame changes are the particular continuous linear equivalences obtained from the actual chart domains and their membership proofs. They cannot be replaced by unconnected dimension-counting equivalences.

On an overlap of product charts let `κ = (κ_H,κ_B)` and let `G` be the actual change of target frame. The function identity is `σ' ∘ κ = G · σ`. At the common zero it differentiates to
\[
L'\circ(D\kappa_H\oplus D\kappa_B)=G(r)\circ L,
\qquad V'_0\circ D\kappa_B=G(r)\circ V_0.
\]
The product-rule term \(DG[\cdot]\sigma(r)\) vanishes because this is the same actual zero. This is the frame-independent reason for the intrinsic mark derivative. The existing B10 `sectionVerticalDerivativeAtZero_eq` supplies a native equality for two valid bundle trivializations of a differentiable actual section. The owner must instantiate its real section and chart guards; the result alone does not construct `H,B,D,s,J` or an incidence atlas. [B10 fixed source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/66946b1e200430e6e62fca66f76831aebafd5aab/CriticalEmbedding/NewBatch10/SectionZeroDerivative.lean#L28-L39)

Each invocation of Z1 chooses an atlas on one local fixed-target zero subtype. These separate existential choices do not provide a global atlas for the physical nontrivial bundle. Overlap identifications must preserve the actual ambient coordinates and topology. One available compatibility route is the existing smoothness-reflection API for an immersion, after restriction to the valid open overlaps: continuity of the subtype map, smoothness of its composite with the same inclusion, and the corresponding reverse conditions establish the two smooth transition directions. These hypotheses and all source/target guards remain explicit obligations of the original incidence construction.

**Status of the reuse interface.** Z1T is one anonymous source consumer, not a public theorem name to be imported and called by Stress. Its body demonstrates the range/kernel derivation from the named Z1 producer and pinned Mathlib APIs. A later owner can adapt those established API calls to its actual maps after their native validation; this document does not invent an exported Z1T lemma or promote the anonymous declaration. Z1, K4 and I2 are still source candidates. The two pointwise arguments above are mathematical handoff instructions, not new compiled Lean declarations.

### What remains with the original incidence owner

| Obligation for the actual data | Consequence once paid | Existing reuse route |
| --- | --- | --- |
| Actual `H,B,D,s`, product charts, target frames and joint smoothness; the full differential onto at nonpolar roots | The local zero-subtype model has dimension `v + m - w = v - c` at every actual root | Z1 candidate and the original nonpolar height/row-span results |
| Both directions of the physical incidence/zero-subtype chart identifications, the overlap guards and their smooth compatibility | A single physical atlas and the same smooth inclusion, with the pointwise tangent-kernel relation | Z1 embedding and existing immersion smoothness reflection; Z1T proof pattern |
| Exclusion of the actual singular-root event, at the current root | Injective actual mark derivative, then injective actual `mfderiv π` | K4 candidate, B10 zero-section derivative comparison and the kernel calculation above |
| Smoothness of the same `π` on a neighborhood of every point, in real self-models with a finite-dimensional target model | Native immersion with one fixed finite complement | I2 candidate; no isolated infinite-smoothness germ is used to create a common neighborhood |
| Exclusion of the actual two-root event | Point-set injectivity of `π`, with no assertion of surjectivity onto `H'` | The actual double-root clause in K4 |
| Actual pole formula, original rank condition, relative closedness of the complete zero relation and `CompactSpace B` | The same `π` is proper and closed; its injectivity then gives a closed embedding | Existing Stress rank-span theorem and Mathlib compact projection/restriction APIs |
| Smooth normal quotient, its chart/frame compatibility, slice transversality and orientation local systems | The normal-bundle and Thom comparison required later in the paper | Original S03 and later Stress nodes; not discharged by a pointwise kernel calculation |

Closedness of `Δ` in this paragraph is relative to `H'`; it need not be closed in all of `H`. Neither `H'` nor `J'` is assumed compact. Empty mark and incidence spaces remain allowed, and no point is selected globally merely to prove a dimension inequality. The absolute tail in the main theorem, the actual small/large constructions, the prescribed metric and final global embedding remain separate obligations in the shared DAG.

The original 39,627-byte handoff prefix (Git `9b135507db806d99a5330d380f7e79fb88b25037`, SHA-256 `42b96aae0520510f100d49f9e5c30cd27ba1d1f3483063c9527c7c77c6df4d9d`) is unchanged. The preceding 8,574-byte proper-projection note was supplied in full by the original reuse role, Git `7170588a07655aff4d9120f1acf96385d4e710ec`, SHA-256 `5e0d163ae88abdb54524ba8bb0c7e12c582c2c6f363f1ad676a98df4113e9512`. Root rehashed it and independently retrieved the cited project source, original receipt and pinned topology APIs. This coordinate supplement is based on the original proof and audit roles' independent mathematical review. The complete appended document will receive fixed-commit review before publication. No new claim, public declaration or native result is created by this handoff.
