# T15. Ambient derivative of a section at a zero

For Reference L19, the perturbed immersion contains the actual ambient vector $s(y)$ obtained by including a normal vector in Euclidean space. At a zero $x$, its derivative is the inclusion of the intrinsic vertical derivative of the same section. The generic input below is differentiability of the actual total evaluation at the single zero vector. Its conclusion keeps the given bundle chart, section, base point and fiber map. [Fixed manuscript, lines 111–120](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L111-L120) · [Reference L19](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b6e73956045684e95eb39f74583c9d17338d6565/CriticalEmbedding/Reference/LEAF_OBLIGATIONS.md#L52)

## Proposed public header

The proposed producer `CriticalEmbedding/NewBatch10/SectionZeroNaturality.lean` has one public declaration in namespace `CriticalEmbedding.NewBatch10` and one direct public import, `Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable`.

~~~lean
open Bundle Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*}
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle 1 F E I]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

theorem mvfderiv_bundleMap_apply_at_section_zero
    (e : Trivialization F (TotalSpace.proj : TotalSpace F E → B))
    [MemTrivializationAtlas e]
    (J : (b : B) → E b →L[𝕜] Z) (s : (b : B) → E b) {x : B}
    (he : x ∈ e.baseSet) (h0 : s x = 0)
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun b ↦ TotalSpace.mk' F b (s b)) x)
    (hJ : MDifferentiableAt (I.prod 𝓘(𝕜, F)) 𝓘(𝕜, Z)
      (fun z : TotalSpace F E ↦ J z.proj z.2) (TotalSpace.mk' F x (0 : E x))) :
    mvfderiv I (fun b ↦ J b (s b)) x =
      (J x).comp ((e.symmL 𝕜 x).comp
        (mvfderiv I (fun b ↦ (e (TotalSpace.mk' F b (s b))).2) x))
~~~

Both sides have type `TangentSpace I x →L[𝕜] Z`. The actual fibers have their given topology, additive commutative monoid and module instances. The proof uses a C¹ vector-bundle atlas and a charted base with its given model with corners. It works in arbitrary dimension, with boundaries, and without a complete scalar field, a norm on every actual fiber, or a connection.

## Proof graph in the given chart

Set `K (b,w) = TotalSpace.mk' F b (e.symmL 𝕜 b w)` and `H(b,w) = J b (e.symmL 𝕜 b w)`, the composite of the actual total evaluation with `K`. Both maps are defined on all of `B × F`. Set `p b = (e (TotalSpace.mk' F b (s b))).2`. The differentiability of `K` at `(x,0)` comes from its agreement with the inverse chart on the open target. This leaves the two coordinate slices of `H` as global identities.

| Step | Pinned input and its use |
| --- | --- |
| 1. Recover the inverse-chart germ | On `e.target`, `e.mem_target.mp` supplies the base membership `hb`. Use `e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := 𝕜) b hb w` and `e.symm_continuousLinearEquivAt_eq (R := 𝕜) hb` to identify `K (b,w)` with `e.toOpenPartialHomeomorph.symm (b,w)`. The open target is a neighborhood of `(x,0)` by `e.mem_target.mpr he`. |
| 2. Get the joint differential | `e.contMDiffOn_symm` gives C¹ on that target. Use `one_ne_zero`, openness, and `MDifferentiableAt.congr_of_eventuallyEq` for the preceding germ to get differentiability of `K` at `(x,0)`. Since `K (x,0) = TotalSpace.mk' F x 0` by linearity, `MDifferentiableAt.comp_of_eq` with `hJ` gives `MDifferentiableAt (I.prod 𝓘(𝕜,F)) 𝓘(𝕜,Z) H (x,0)`. |
| 3. Identify the two partials | For every `b : B`, both linear maps preserve zero, so the horizontal slice `H(b,0)` is identically zero. For every `w : F`, the vertical slice `H(x,w)` equals `(J x).comp (e.symmL 𝕜 x) w`. Use `hasMFDerivAt_const` and `ContinuousLinearMap.mfderiv_eq`. Apply `mfderiv_prod_eq_add_apply` with the joint differentiability from step 2 to these two partials. |
| 4. Differentiate the actual section | `(e.mdifferentiableAt_section_iff I s he).mp hs` gives differentiability of `p` at `x`. The value `p x = 0` follows from `h0` and `e.zeroSection 𝕜 he`. First fix the differential of `H` at `(x,0)`, then transfer to `(x,p x)` using the point equality. Use `MDifferentiableAt.prodMk` and `mfderiv_prodMk` on `b ↦ (b,p b)`, then `mvfderiv_comp_of_eq`. |
| 5. Return the prescribed map | For `b ∈ e.baseSet`, the inverse-chart equality in step 1 and `e.symm_apply_mk_proj (e.mem_source.mpr hb)` give `K (b,p b) = TotalSpace.mk' F b (s b)`. Thus `H(b,p b)=J b (s b)` near `x`. Transfer the composite differential across this germ. At each tangent vector, step 3 kills the horizontal component and returns `J x (e.symmL 𝕜 x (mvfderiv I p x v))` on the vertical component. Extensionality gives the displayed equality of continuous linear maps. |

The pinned `mfderiv_prod_eq_add_apply` at line 620 takes one pointwise joint differentiability hypothesis. Its map-valued version is `mfderiv_prod_eq_add_comp` at line 596. The paired-input formula at line 227 takes just the differentiability of the two components. It uses `uniqueMDiffWithinAt_univ I` internally. The raw chain rule `mfderiv_comp_of_eq` and its vector-target form `mvfderiv_comp_of_eq` use the outer derivative, inner derivative and equality of evaluation points. For germ congruence, `HasMFDerivAt.congr_of_eventuallyEq_abuse` at line 966 retains the same derivative in the definitionally identified tangent model, or `Filter.EventuallyEq.mfderiv_eq` at line 1096 displays the tangent-space cast. These at-point lemmas require neither `IsManifold` nor `Boundaryless`. [Product differentials](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/MFDeriv/SpecificFunctions.lean#L578-L625) · [Germ congruence and chain rule](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/MFDeriv/Basic.lean#L958-L969) · [Vector-valued chain rule](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/MFDeriv/NormedSpace.lean#L828-L841)

The single entry imports `MFDeriv.NormedSpace`. Its public import chain through `Algebra.SMul`, `Diffeomorph`, `MFDeriv.UniqueDifferential` and `MFDeriv.Atlas` reaches `MFDeriv.SpecificFunctions`. The atlas also imports `VectorBundle.Tangent`, which reaches `VectorBundle.Basic` and the topological vector-bundle chart lemmas. T14 separately identifies the intrinsic factor for different charts. The direct proof above needs only the chart supplied as `e`. [Section criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/MDifferentiable.lean#L298-L305) · [Inverse-chart smoothness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean#L524-L529) · [Inverse fiber chart](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Basic.lean#L519-L522) · [T14](SectionZeroDerivative.lean)

## Regularity and the actual normal inclusion

A differentiable section of the actual Hom bundle into the trivial bundle with fiber `Z` supplies `hJ` when the Hom bundle instances are available. Pull it back along `Bundle.mdifferentiableAt_proj E`, use `MDifferentiableAt.clm_bundle_apply` on the identity map of the source total space, then take the trivial target's fiber coordinate using `mdifferentiableAt_totalSpace`. This direction is optional at the caller. On the trivial real line, `J_t(v)=(1+|t|)v` has a total map differentiable at `(0,0)` with differential `(h,w) ↦ w`, since the remainder is `|h|w`. Its coefficient function has unequal one-sided derivatives at zero. Finite dimension therefore cannot turn this pointwise total-evaluation hypothesis into differentiability of the Hom section. [Hom evaluation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Hom.lean#L358-L370)

Joint differentiability also matters. On the same trivial line put `J₀=id` and `J_t=2 id` for `t≠0`. The total map is continuous at `(0,0)` and both coordinate slices through that point are differentiable. For `s(t)=t`, the ambient derivative at zero is multiplication by 2 while `J₀ Ds(0)=id`. This example tests the proposed weakening mathematically. It contributes no further Lean declaration.

For the same smooth immersion `i` and its literal normal prebundle, take `J b = (normalSpace (I := I) i b).subtypeL`. Apply `Phase1.bundleKernelTotalInclusion_contMDiff` to `Phase1.immersionNormalRow i` with `Phase1.contMDiff_immersionNormalRow i hi` and the same immersion's `immersionNormalRow_surjective`. Transport this total-space property to `normalSpace i` using `Phase1.immersionNormalPrebundle_induction`, with topology and bundle instances induced by that prebundle. The second component of `Bundle.contMDiffAt_totalSpace.mp` for the trivial Euclidean target gives the ambient inclusion's differentiability at the zero vector. T8 already uses this exact atlas transport in a **private** proof. The generic producer does not import the finite-dimensional immersion data. Original Reference L15 still owns the construction of a transverse section, and L19 still owns the common tubular neighborhood and simple-intersection proof. This plan supplies the ambient derivative identity conditional on their inputs. [Kernel total inclusion](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b6e73956045684e95eb39f74583c9d17338d6565/CriticalEmbedding/Foundations/Phase1/KernelSubbundle.lean#L80-L88) · [Literal normal atlas](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b6e73956045684e95eb39f74583c9d17338d6565/CriticalEmbedding/Foundations/Phase1/NormalBundle.lean#L170-L181) · [Checked T8 transport](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b6e73956045684e95eb39f74583c9d17338d6565/CriticalEmbedding/NewBatch10/StabilizedNormalColumns.lean#L91-L112)

## Ownership and verification

At the T14 publication `b6e73956045684e95eb39f74583c9d17338d6565` (parent `983d15ea009d299b36681396c7c952d5fdad224f`), the published directory and the local checkout contained neither proposed Lean source. A review of the five Issue #1 comment pages found 467 comments through `7447007607`. The T14 registration `7446739119` covers chart independence. Original Reference owns the normal-section geometry and intersection theory. The project and pinned Mathlib review found the total-space regularity and partial-derivative inputs above and no public derivative identity with this actual evaluation hypothesis. The pinned GlobalEmbedding result `mvfderiv_slice_apply_zero_parameter` differentiates a fixed parameter slice and sets the parameter tangent component to zero. Its map and hypotheses differ from this section and fiber map. The parent will refresh the inventory before deciding on registration. [Issue #1](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7447007607) · [T14 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7446739119) · [GlobalEmbedding parameter slice](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Offline/ParametricMetricLimit.lean#L61-L74)

The proposed independent observer `SectionZeroNaturalityChecks.lean` prints the full type and native axiom closure of the one public theorem. Its one anonymous consumer takes the same hypotheses plus `Function.Injective (J x)` and derives

~~~lean
Function.Injective (mvfderiv I (fun b ↦ J b (s b)) x) ↔
  Function.Injective (mvfderiv I (fun b ↦ (e (TotalSpace.mk' F b (s b))).2) x)
~~~

Here `e.symmL 𝕜 x` is injective by `e.symm_continuousLinearEquivAt_eq (R := 𝕜) he` and injectivity of the inverse continuous linear equivalence. After substitution of T15, reflection of injectivity follows by applying the composite to two equal coordinate images. Preservation follows by composing three injective maps. For L19, the literal subtype inclusion supplies the extra injectivity.

The proposed four gates are the pinned prerequisite build, strict producer elaboration, strict observer elaboration, and an explicit Lake build of the observer with the unchanged `CriticalEmbedding` root. Preserve the actual exits, input hashes, full type, native axiom list and anonymous test from the root's single compiler queue. This is a pre-registration plan. T15 has no build result or counted declaration. The unrestricted Theorem 1 remains open.

## Registration checkpoint

Registered before production in Issue comment [7447131745](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7447131745), with complete comment readback. The registered plan prefix is exactly the preceding 13351 bytes, Git blob `6951388d89efc3181a9b1a7edd6c0efeaa52e5fe`, SHA-256 `a9ac9c6d485bbedf6b661c13bd83d1d7979e8acd573da05ea566eb41103490ab`. Root refreshed main `6c92a8c6bca8fa898948870f2af19b1ed4dad5ed`, tree `aed7c57a382b6dd0514f68c977fd210dcef9e575`, and all 469 prior Issue comments through `7447087529`. All 1929 selected published foreign source/control files matched their immutable Git blobs; the 113 changes since T14 were foreign-only with no existing Lean, owned, root or pin conflicts. Both planned Lean sources remained absent at registration.
