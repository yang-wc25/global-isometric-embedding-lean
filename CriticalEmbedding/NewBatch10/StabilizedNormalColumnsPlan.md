# Intrinsic stabilized normal sections as columns of the zero-extended immersion

Registered before implementation in [Issue comment 7443222651](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7443222651). The two modules below are candidates and have no compiler success claim at registration.

Manuscript lines 95–161 use the normal bundle of one immersion `i : M → E (2*n)`. They produce two independent sections of its sum with one trivial line. B02 HB9 accepts two independent continuous maps into `E (2*n+1)` with membership in the normal space of a supplied immersion. T8 connects these representations for the zero-extension of the same `i`. It takes the sections as inputs and refers to their actual total-space regularity.

## Fixed spaces and maps

Work with `I = 𝓘(ℝ, E n)`, any ambient index `m`, and a smooth immersion `i : M → E m`. Write `ν x = GlobalEmbedding.Paper.normalSpace (I := I) i x`. The published `Phase1.immersionNormalPrebundle i hi hinj` supplies the topology, fiber bundle and real vector bundle on the literal normal subspaces, with model `K = Phase1.KernelAtlasModel (E m) (StrongDual ℝ (E n))`. Use its `totalSpaceTopology`, `toFiberBundle` and `toVectorBundle`. For the stabilized source use the existing fiberwise product `ν ×ᵇ Bundle.Trivial M ℝ` and model `K × ℝ`.

Take `b = Reference.graphLeft m 1 ∘ i`. The scalar identification is the existing

```lean
(OrthonormalBasis.singleton (Fin 1) ℝ).repr : ℝ ≃ₗᵢ[ℝ] E 1
```

Mathlib defines `OrthonormalBasis.repr` as a linear isometry equivalence and proves `OrthonormalBasis.singleton_repr`, so the unique coordinate of the image of `t` is exactly `t`. Write this isometry as `j`. Fix one family throughout,

```lean
J x : ν x × ℝ →ₗ[ℝ] E (m+1)
J x (u,t) = Reference.graphConcat m 1 ((u : E m), j t)
```

The ordinary product topology is used for the source. The inner-product identity in the target comes from `Reference.graphConcat_inner` and `j`. No inner product on the maximum-norm product is required.

## Dependency order and typed outputs

| Node | Input and output | Reuse |
| --- | --- | --- |
| T8a, pointwise normal criterion | For `x : M`, `v : E m` and `w : E 1`, prove `graphConcat m 1 (v,w) ∈ normalSpace (I := I) b x ↔ v ∈ normalSpace (I := I) i x`. Define the displayed `J x` on intrinsic fibers and prove `Function.Injective (J x)` and `(J x).range = normalSpace (I := I) b x`. | `Reference.mvfderiv_linear_postcomp` applied to `graphLeft` gives the differential on every tangent vector. `normalSpace` is definitionally the orthogonal complement of the range of this ambient-valued derivative. Use `graphLeft_apply`, `graphConcat_inner` and the inverse of `graphConcat` for surjectivity onto the normal. |
| T8b, total-space evaluation | For the above original normal atlas and the same `J`, prove `ContMDiff (I.prod 𝓘(ℝ, K × ℝ)) 𝓘(ℝ, E (m+1)) ∞ (fun z : TotalSpace (K × ℝ) (ν ×ᵇ Bundle.Trivial M ℝ) ↦ J z.proj z.2)`. | `Phase1.immersionNormalPrebundle_induction` transfers the smoothness of the actual normal inclusion from `Phase1.bundleKernelTotalInclusion_contMDiff`. `Bundle.contMDiffAt_totalSpace` and the product chart extract the normal and real coordinates. Apply the two fixed maps `j` and `graphConcat`. |
| T8c, given sections | Supply `s₁ s₂ : (x : M) → ν x × ℝ`. Each section is continuous as `x ↦ TotalSpace.mk' (K × ℝ) x (sⱼ x)`. Assume `∀ x, LinearIndependent ℝ ![s₁ x,s₂ x]`. Put `kⱼ x = J x (sⱼ x)`. Return continuity of each `kⱼ`, `∀ x, LinearIndependent ℝ ![k₁ x,k₂ x]`, and `∀ x, k₁ x ∈ normalSpace (I := I) b x ∧ k₂ x ∈ normalSpace (I := I) b x`. For smooth sections return `ContMDiff I 𝓘(ℝ, E (m+1)) ∞ kⱼ` for these very maps. | Compose T8b or its continuity with the supplied sections. Map the original linear independence through the injective `J x` and use T8a. Smoothness of `b` and injectivity of its differential follow from the fixed linear isometric inclusion and `mvfderiv_linear_postcomp`. |

The pointwise criterion can use differentiability at the stated point alone. The evaluation theorem uses the smooth immersion hypothesis needed for the actual normal prebundle. The bridges require no compactness, global frame, source orientability, nonemptiness, or dimension threshold. For HB9 specialize to `m = 2*n`; its own 2 and 7 dimension bounds belong to its immersion and seed outputs.

## Public interfaces and file ownership

All names below are in `CriticalEmbedding.NewBatch10`. Write `Iₘ = 𝓘(ℝ, E m)` and pass `(n := n)` when the source dimension cannot be inferred from the ambient map. The definitions bridge agent owns `StabilizedNormalColumns.lean` with T8a/b. The theorem agent owns `StabilizedNormalSections.lean` with T8c and imports the first module. This split leaves one definition of `J` and one proof of its smooth total evaluation.

| Module and public name | Explicit arguments and output |
| --- | --- |
| Columns · `stabilizedNormalFiberMap` | `(n := n) i x : (ν x × ℝ) →ₗ[ℝ] E (m+1)`, the displayed `J x`. |
| Columns · `stabilizedNormalFiberMap_apply` | `(n := n) i x p` gives `J x p = graphConcat m 1 ((p.1 : E m), j p.2)`. |
| Columns · `mem_normalSpace_graphLeft_iff` | `(n := n) i x hiAt v w`, where `hiAt : MDifferentiableAt I Iₘ i x`, `v : E m`, and `w : E 1`. The result is the T8a membership equivalence. |
| Columns · `stabilizedNormalFiberMap_injective` | `(n := n) i x : Function.Injective (stabilizedNormalFiberMap (n := n) i x)`. |
| Columns · `stabilizedNormalFiberMap_range` | `(n := n) i x hiAt : (stabilizedNormalFiberMap (n := n) i x).range = normalSpace (I := I) b x`. Membership of any `J x p` follows by rewriting this equality and using `LinearMap.mem_range_self`. |
| Columns · `contMDiff_stabilizedNormalFiberMap_eval` | `(n := n) i hi hinj`, where `hi : ContMDiff I Iₘ ∞ i` and `hinj : ∀ x, Function.Injective (mfderiv I Iₘ i x)`. The result is T8b's `ContMDiff` on the actual product-bundle total space. |
| Sections · `continuous_stabilizedNormalColumns` | `(n := n) i hi hinj s₁ s₂` with continuity of the two total sections and their pointwise linear independence. In HB9 argument order, the six conjuncts are smoothness of the actual zero-extension `b`, injectivity of `mfderiv I 𝓘(ℝ, E (m+1)) b x` for every `x`, continuity of `k₁`, continuity of `k₂`, independence of `![k₁ x,k₂ x]` for every `x`, and membership of both columns in `normalSpace b x` for every `x`. The already published `Reference.injective_mfderiv_linear_isometry` in `Reference/CriticalSeed.lean` supplies the actual derivative injectivity for `graphLeft m 1`; no new derivative adapter is needed. |
| Sections · `contMDiff_stabilizedNormalSection` | `(n := n) i hi hinj s` with smoothness of the total section, for `s : (x : M) → ν x × ℝ`. The output is smoothness of `fun x ↦ stabilizedNormalFiberMap (n := n) i x (s x)`; applying this to each of the same two sections gives the smooth specialization. |

The first five names use only the indicated intrinsic fibers. They do not install a bundle topology. T8b and both T8c statements use the following identical binder block before any premise or conclusion that mentions the topology of the total space:

```lean
let p := Phase1.immersionNormalPrebundle (I := I) i hi hinj
letI := p.totalSpaceTopology
letI := p.toFiberBundle
letI := p.toVectorBundle
```

In T8b this block precedes the `ContMDiff` conclusion. In T8c, bind `s₁,s₂` or `s` first as dependent functions with their indicated value types. Put the regularity of each `fun x ↦ TotalSpace.mk' (K × ℝ) x (s x)` as an implication *inside* the block, so every such hypothesis uses the same atlas as T8b. The product instances are inherited from `ν ×ᵇ Bundle.Trivial M ℝ`. Within proofs the corresponding `p.IsContMDiff I ∞` is available from `Phase1.immersionNormalPrebundle_isContMDiff`. When transferring the kernel proof, `Phase1.normalCotangentModelInner` supplies the Riesz-transferred inner product on the strong-dual model used by that atlas. These are internal proof instances.

## Scope and ownership

The graph-plane theorem `Reference.normal_orthogonal_to_vertical_iff` and the tangent-range identity `Reference.graphTangentPlane_referenceGraph` apply pointwise. T8b supplies the passage from sections in the original normal atlas to ambient maps of the required regularity. For the published comparison snapshot `2a5ffede6cbd84f8ec5c9e2e9f3b40401895845a`, HB9 was registered for `NewBatch02/ContinuousNormalInput.lean` and `ContinuousNormalImmersionAdapter.lean`; the fixed-commit paths returned 404. The standalone T8 source can produce their inputs using published dependencies. [B02 HB9 claim](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7443029171)

Reference retains construction of the sections by relative Euler index and local modification, and construction of the smooth stable splitting in L28. B02 owns the joint injection and downstream HB9 consumption, and B05 owns its bundle approximation and cancellation results. A merely continuous original column supplies a continuous reading through `J`. Producing a full smooth `e` with that exact column would additionally imply smoothness of the column. This document records the design of both T8 modules.

## Round 5 verification on 2026-12-05

All five commands exited successfully. Lake built the published dependencies, the Columns, Sections and Checks modules each passed strict Lean checking with warnings treated as errors, and the final joint Lake build completed 3,004 jobs at 19:35:27 UTC. The eight registered declarations each reported exactly `propext`, `Classical.choice` and `Quot.sound`. The receipt records matching hashes before and after the run for all 32 inputs. The verified Git blobs are `0bff94717e0bf1612ea565fffd7ca52c27c8edd6` for Columns, `bc3a5cb3615437f66cb04cfe91f94ec98710b2ba` for Sections and `b23092ea01735bc183c9f69beb3540402fda9e82` for Checks. [Round 5 receipt](verification/stabilized-normal-2026-12-05/round-5/receipt.json) · [Final Lake log](verification/stabilized-normal-2026-12-05/round-5/lake-build.log) · [Independent audit](StabilizedNormalAudit.md)

The verified section theorems take the intrinsic sections as inputs. For two given independent continuous sections they supply the six HB9 premises for the same zero-extended immersion. A given smooth section yields a smooth ambient column. The existence of the independent sections in the manuscript remains an original Reference obligation, and Theorem 1 remains open. [Columns](StabilizedNormalColumns.lean) · [Sections](StabilizedNormalSections.lean) · [Eight axiom checks](StabilizedNormalChecks.lean)
