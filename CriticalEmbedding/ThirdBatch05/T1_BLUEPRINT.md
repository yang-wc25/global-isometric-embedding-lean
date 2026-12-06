# T05-T1 — actual regular-fiber tangent cone

## Status, ownership, and existing graph

Stage one only. No producer or reader body has been written and no native verification has started for T1. Accepted declarations remain 18. Theorem 1 and its end-to-end proof remain open.

Claim: https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464765042

This is a leaf of the existing IncidenceNormal / EmbeddedDiscriminant chain in CriticalEmbedding/Stress/Phase1/Nodes.json. It adds one public theorem under CriticalEmbedding.ThirdBatch05; it does not establish a second global ledger or claim the actual Stress incidence, moving-mark atlas, projection, normal bundle, orientation local system, or Thom comparison. The original proof/reuse_bridge/audit direct team remains the whole team.

Owned module boundaries:

- RegularFiberTangentCone.lean: one generic theorem about the actual fiber of the same differentiable map.
- T1Checks.lean: two anonymous downstream consumers and actual complete-type/public-axiom commands.
- T1_BLUEPRINT.md and t1-declaration.txt: this stage-one plan and the exact public head.
- dag.json and verification/: append the existing local dependency extension and actual evidence.

Both canonical Lean paths must be absent until the complete phase-one packet is published to latest main with expected_sha and force=false, and root plus the independent original audit agent have each fully read back its exact fixed-commit content. After both gates, proof alone may write the producer and reuse_bridge alone the reader. Root alone runs native commands and publishes. No other window's path is modified.

## Exact frozen public head

Context is `module`, the three public imports listed below, `public section`, namespace `CriticalEmbedding.ThirdBatch05`, `open Filter Set`, `open scoped Topology`, and `universe u𝕜 uE uF`. Every mathematical argument is in the following head. Its frozen text contains one trailing LF.

```lean
theorem tangentConeAt_fiber_eq_ker
    {𝕜 : Type u𝕜} [NontriviallyNormedField 𝕜]
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {f : E → F} {x : E} {A : E →L[𝕜] F}
    (hf : HasStrictFDerivAt f A x) (hA : A.range = ⊤)
    (hK : A.ker.ClosedComplemented) :
    tangentConeAt 𝕜 (f ⁻¹' {f x}) x = (A.ker : Set E)
```

Frozen head: 451 UTF-8 bytes; Git blob 7747e50d9c4386b9e644d0c4e75d60ad6662101b; SHA-256 150a32f736cbe2ec7a6fad61da69b7f1b59f14037c60da359cf935c3eaa0e4ff.

The field, source, and target have independent universes. CompleteSpace is required on E and F by the reused complemented-kernel implicit-function API; no CompleteSpace instance for the scalar field is added. There is no finite-dimensional, positive-dimensional, global continuity, global C1, compactness, nonempty, connectedness, orientability, or supplied-parametrization assumption. The derivative A is tied to this same f and this same x by HasStrictFDerivAt. The fiber is literally f ⁻¹' {f x}; no replacement equation or unrelated level set is used.

The closed-complemented kernel and onto derivative are explicit sufficient hypotheses of the reused API. This plan does not claim that each is logically necessary in every possible generalization. In the real finite-dimensional-target consumer, Mathlib provides the closed complement and codomain completeness, so they do not become new downstream hypotheses.

## Reuse and no-duplication audit

The fixed Mathlib pin is 56a005855ea17e0b0958f73ec801ae140b0a1679; the existing Yang dependency is 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b. Existing lakefile/manifest/toolchain pins are sufficient and remain unchanged.

Read-only inventory covered the 13 Mathlib source files using tangentConeAt, all 1663 target Lean sources, all fixed Yang src including its vendored dependencies, and 845 Issue #1 comments, followed by the claim increment through 7464748541. No actual regular-fiber tangent-cone/kernel equality or overlapping claim was found. The later claim 7464765042 records this node before implementation.

Already existing results retain their existing ownership and are directly reused where appropriate:

- GlobalEmbedding.Paper.regular_level_local_graph and CriticalEmbedding.Stress.fixedMarkIncidence_regular_level give a smooth parametrization and actual local zero-fiber image. Their public contracts do not expose that parametrization's center and kernel-inclusion derivative. T1 does not copy their proof or replace their witness; it uses the public Mathlib implicit slice of the actual same equation.
- CriticalEmbedding.Stress.Phase1.unique_mark_tangent_iff and incidence_normal_quotient already supply the pointwise linear lifting and normal quotient. T1 is not another first-isomorphism or quotient wrapper.
- ConstantRankBundleKernel, its smooth subtype/inclusion/projection results, and the Euclidean immersionNormalPrebundle already construct relevant smooth bundles under their own actual hypotheses. A new tangent-cone equality does not establish a moving smooth quotient bundle.
- The closed/proper projection of a closed relation over compact marks is already available by restricting isProperMap_fst_of_compactSpace; unique fibers give a topological closed embedding. Actual zero-relation identification and manifold smoothness remain separate.
- I1/I2 construct native immersion charts from actual injective derivatives. T1 supplies a different statement, namely the ambient directions of a nonlinear regular fiber. It neither depends on nor reimplements I1/I2.

Primary source: the prescribed-metric paper at 60a95780c6dbbfca98a43b67b6837965cf17ff1d, papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex, especially line 1531 (projection kernel, actual normal quotient). The geometric owner still must identify its actual moving J′ with the appropriate coordinate zero fiber and transfer the ambient direction calculation to its manifold tangent map.

## Direct imports and source identities

```lean
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Const
```

The public import closure of the first two does not expose FDeriv.Const. Const is therefore a genuine explicit dependency, not an assumed transitive import. The reader imports only the new producer.

| Fixed Mathlib file | Git blob | SHA-256 |
| --- | --- | --- |
| Mathlib/Analysis/Calculus/Implicit.lean | 6c2c4a59ebd7f881cda286d6ee9091e25811c678 | 48af4b857719364e1475aca041a9c0f0e807837ecde78017f6886020d51d371a |
| Mathlib/Analysis/Calculus/FDeriv/Basic.lean | 751d5886dd05b2b4fec8c64bf87f1bbd1859c7b5 | ec95a9dadc68ab0164909db152763d4581c73cb36282914bcc195acb85a7a690 |
| Mathlib/Analysis/Calculus/FDeriv/Equiv.lean | 46dd86ed5908d0c14572cb0a0075e09dd7301cf0 | f8fe4f2fa0e3777a32d738bde8724547b93378067c4ba3efe026a6381dd270ac |
| Mathlib/Analysis/Calculus/FDeriv/Const.lean | bbc46df1781f43948ed54510fd8fcd90f0bc414c | d3ebef4ea4b94f62a7478af8f0d24c345a71982e5b767514b93ac7b411838f0d |
| Mathlib/Analysis/Calculus/FDeriv/Congr.lean | c12096bdcf965e1e87796b566289cc6447cf8927 | 7dfbf7697655649ad619e8a37a807bbd8bf23ee19669a8e29e640da99df05db6 |
| Mathlib/Analysis/Calculus/TangentCone/Basic.lean | 64497b3bf459deb708d61729090dfe9788334828 | 90bd2402c035a486eaa19ba8ff930e97bc5d0daec7132f7e62eda1bbb9e52920 |
| Mathlib/Analysis/Normed/Field/Basic.lean | b6352ad10ddbbf4b3b3d4e49e2024113dfe4aab1 | 8550877b092c0cab7c8f61e9ab473b3be79f9eea755910c51d4aee53a8dd159f |

Additional checked API source: Mathlib/Topology/Algebra/Module/FiniteDimension.lean, Git 14ed5b52791ce6824bdd67e73021ccabdb947644, SHA-256 4c37eb90287932214ecf2a1efe28f1ddb8943147e071ceeb1490334b18bf367b. Its FiniteDimensional.complete and ContinuousLinearMap.ker_closedComplemented_of_finiteDimensional_range pay the finite-target consumer's instances. SumProd.lean gives Continuous.prodMk_right; Set/Image.lean gives image_preimage_subset.

## Fine dependency graph and proof obligations

### T1.1 — upper inclusion from the actual fiber

Set S := f ⁻¹' {f x}. The same f has derivative A within S by hf.hasFDerivAt.hasFDerivWithinAt. The constant map with value f x has zero derivative within S. Use HasFDerivWithinAt.congr with EqOn f (fun _ => f x) S and rfl at x to obtain a second derivative of that same f. The EqOn direction is new function equals old constant function; singleton membership yields f y = f x. HasFDerivWithinAt.unique_on then gives A v = 0 for every v in tangentConeAt 𝕜 S x. This direction needs no fictitious global equality and no unique-differentiability assumption on S.

### T1.2 — actual implicit slice and its derivative

Define g : A.ker → E using hf.implicitFunctionOfComplemented f A hA hK (f x). Use implicitFunctionOfComplemented_apply_image for the exact center g 0 = x. Use to_implicitFunctionOfComplemented for HasStrictFDerivAt g A.ker.subtypeL 0. Thus the derivative is the literal inclusion of the same kernel into E. No chart or derivative is inferred from an opaque existential graph theorem.

### T1.3 — one actual neighborhood mapped to the same fiber

map_implicitFunctionOfComplemented_eq is an event near (f x, 0) in F × A.ker. Pull it back along k ↦ (f x, k), whose continuity follows from Continuous.prodMk_right. The result is ∀ᶠ k in 𝓝 0, f (g k) = f x. Equivalently W := g ⁻¹' S belongs to 𝓝 (0 : A.ker). The global total extension of the implicit function is not asserted to be an inverse away from that neighborhood.

### T1.4 — lower inclusion and equality

tangentConeAt_of_mem_nhds gives tangentConeAt 𝕜 W 0 = Set.univ. For v ∈ A.ker, use the actual subtype element k := ⟨v, hv⟩. The derivative of g within W maps its tangent cone into tangentConeAt 𝕜 (g '' W) (g 0), by HasFDerivWithinAt.mapsTo_tangent_cone. The set inclusion g '' (g ⁻¹' S) ⊆ S and tangentConeAt_mono transfer this to the actual original fiber. Rewrite g 0 = x and the kernel subtype inclusion to obtain v in its tangent cone. Combine with T1.1 by set extensionality/antisymmetry.

### T1.5 — actual consumers and validation

Consumer A applies T1 to the actual fderiv, supplying the codomain completeness and closed-complemented kernel from finite-dimensionality. Consumer B uses the real product source and a derivative L.coprod V tied to the same s. L onto implies L.coprod V onto by taking the mark vector zero. A single T1 invocation yields the whole zero-fiber tangent-cone equation; hx changes the actual level value to zero. If two vectors in this set have the same first component, their equations give equal V-images of the second components and hV gives equality. No final desired conclusion is supplied as an assumption.

## Frozen anonymous consumer heads

Reader context: `module`, `import CriticalEmbedding.ThirdBatch05.RegularFiberTangentCone`, `open Filter Set`, `open scoped Topology`, namespace CriticalEmbedding.ThirdBatch05, and independent `universe uE uF uP uZ uD`. These are declaration heads only; there are no proof bodies in stage one.

### Consumer A — literal fderiv and finite target

```lean
example
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (x : E) (hf : HasStrictFDerivAt f (fderiv ℝ f x) x)
    (hsurj : Function.Surjective (fderiv ℝ f x)) :
    tangentConeAt ℝ (f ⁻¹' {f x}) x = ((fderiv ℝ f x).ker : Set E)
```

### Consumer B — actual parameter/mark equation and projection

```lean
example
    {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {Z : Type uZ} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {D : Type uD} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (s : P × Z → D) (x : P × Z) (L : P →L[ℝ] D) (V : Z →L[ℝ] D)
    (hs : HasStrictFDerivAt s (L.coprod V) x) (hx : s x = 0)
    (hL : Function.Surjective L) (hV : Function.Injective V) :
    tangentConeAt ℝ (s ⁻¹' ({0} : Set D)) x = {v : P × Z | L v.1 + V v.2 = 0} ∧
      Set.InjOn (Prod.fst : P × Z → P) (tangentConeAt ℝ (s ⁻¹' ({0} : Set D)) x)
```

Both readers may locally install the existing FiniteDimensional.complete instance. They do not add CompleteSpace F/D or ClosedComplemented to their public hypotheses. P and Z need not be finite-dimensional.

The reader must print the complete public type using #check @CriticalEmbedding.ThirdBatch05.tangentConeAt_fiber_eq_ker with pp.universes, pp.fullNames and pp.deepTerms true and format.width 160, then actually execute #print axioms for that public name. Anonymous examples have no persistent public names and are not assigned invented individual axiom receipts.

## Semantic boundary and edge cases

Mathlib tangentConeAt 𝕜 uses all scalar factors in 𝕜. For the real field this includes both positive and negative factors; posTangentConeAt is a different definition using nonnegative factors. T1 states exactly the former. It does not equate those two objects for arbitrary sets. At this regular fiber its stated cone is the linear kernel.

NontriviallyNormedField supplies the required NeBot punctured neighborhood of scalar zero. No nonzero tangent vector or positive dimension is chosen. Zero kernel, zero codomain, and the zero source/target space are permitted. The fiber contains x automatically. Non-Archimedean fields remain under the exact assumptions of the existing Mathlib implicit-function and tangent-cone APIs.

For a general nonregular map, the equation may fail: over ℝ, f(t)=t² at zero has zero fiber {0} and derivative kernel ℝ. This is a counterexample only to removing regularity from the proposed generic interface. It is not a counterexample to the paper, and it is not claimed as a new formal Lean result.

Ambient tangent-cone equality alone does not construct IsManifold on the fiber, identify the previously selected manifold structure, produce a smooth projection, or construct a normal bundle/Thom isomorphism. Those are explicit unpaid geometric obligations of the original owners. The proof may not replace them by new hypotheses in the final prescribed-metric theorem.

## Native, publication, and continuation gates

1. Publish the exact plan/head and one node appended to the existing DAG from latest main using expected_sha and force=false. Root and original audit each read all changed files in full at the returned fixed commit, recompute byte/Git/SHA identities and the complete affected tree chain, and verify all other paths remain unchanged.
2. Only after both full readbacks, authorize the existing proof/reuse agents to write their distinct producer/reader paths; independent audit reviews both sources. No extra team or descendant agent is started.
3. Preserve session 34458/fresh20-01's fifteen frozen files and 7530-byte runner until it actually exits. T1 creates no second native request. The separately archived future helper remains uninstalled/unexecuted at this plan stage.
4. For T1's later finite native batch, freeze actual inputs and source pins, build any genuinely missing Mathlib dependencies under the same original shared lock, compile producer and reader strictly into a fresh prefix excluding authored project output, execute complete type and public axiom queries, and explicitly lake build the reader/producer under that same lock. Record actual stdout, commands, exits, hashes and any failure without inference from another window.
5. Only actual successful verification and standard Lean axiom output permit a proved canonical source release or accepted-count increase. No sorry, admit, new axiom, conditional stand-in, unchecked older object, or strengthened target hypothesis is allowed.
6. Integrate with the existing global graph and actual Stress consumers. The exact Theorem 1 still requires its full dependency chain and full actual lake build; a plan, snapshot, candidate, or single native lemma is not a stopping condition.

Prepared after the pending-candidate snapshot release 370099103b6161810073936d43088248d60fd0d3 and its dual full readback. This plan adds no new runtime result and leaves the existing accepted eighteen declarations unchanged.
