# B10 T20 — actual parameter derivative of a finite vector-family first jet

**Stage one: frozen contracts and reuse plan, prepared before shared-Issue registration.** At this plan's preparation there are no T20 candidate proof texts, canonical Lean files, compiler commands or axiom-query results. Registration of these exact contracts and independent review precede any candidate implementation. The original executor is unavailable. Theorem 1 remains OPEN.

Prepared at 2026-12-06 02:51:18 UTC. The inspected project source baseline is `ba67e4b9a90c647852772ae372deaee24ad698a7`; source identities below also match the earlier `4422eefa1bb3904b7253f0e0b2dfbf4a517075ea` inventory. The companion registration record will carry the actual fresh main, complete Issue ledger, claim ID and immutable plan hash.

## Scope and ownership

The proposed leaf turns a given finite family of actual vector-valued functions into the actual derivative, with respect to its coefficients, of its value-and-material-derivative map. The manuscript's normal-section perturbation uses finite supported local families in [lines 100–107](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L100-L107). The original Reference owner's [L15 and L16 obligations](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ba67e4b9a90c647852772ae372deaee24ad698a7/CriticalEmbedding/Reference/LEAF_OBLIGATIONS.md) still require the actual global family, local bundle readout, joint smoothness, bad-stratum geometry and cover.

| Item | Exclusive proposed path or declaration |
|---|---|
| Producer | `CriticalEmbedding/NewBatch10/FirstJetParameter.lean` |
| Anonymous affine check | `CriticalEmbedding/NewBatch10/FirstJetParameterChecks.lean` |
| Sole new public name | `CriticalEmbedding.NewBatch10.hasFDerivAt_firstJet_sum_smul` |
| Phase-one plan | `CriticalEmbedding/NewBatch10/FirstJetParameterPlan.md` |
| Records | `CriticalEmbedding/NewBatch10/verification/first-jet-parameter-*.json` and the explicitly labelled `first-jet-parameter-offline-draft-01/` archive |

This is a proposed B10 complementary leaf. Original Incidence and Coefficients scalar-atlas interfaces remain their owners' work and are used directly for that family. The existing three direct agents retain definitions/reuse, proof, and independent-audit roles. The root remains the sole Git writer and actual compiler. There are no additional agents, descendants, branches or automated tasks.

## Exact producer contract

`module`, the two public imports below, and `@[expose] public section` precede the namespace `CriticalEmbedding.NewBatch10`. Use `open scoped BigOperators`. No global `variable` or section class premise is added.

```lean
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Topology.Algebra.Module.FiniteDimension
```

The full header is 521 UTF-8 bytes without a terminal LF, SHA-256 `a6ad5be9fffeb6597bc62b6c5b074fdf61ad631bb09218be807af9a9b131a524`:

```lean
theorem hasFDerivAt_firstJet_sum_smul {X F ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (g : ι → X → F) (x : X) (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (c₀ : ι → ℝ) :
    HasFDerivAt
      (fun c : ι → ℝ ↦
        ((∑ i, c i • g i x), fderiv ℝ (fun y ↦ ∑ i, c i • g i y) x))
      (LinearMap.toContinuousLinearMap
        (Fintype.linearCombination ℝ (fun i ↦ (g i x, fderiv ℝ (g i) x))))
      c₀
```

There are precisely four normed-space class inputs and one `Fintype` input. X and F are arbitrary real normed spaces. Each g_i is assumed differentiable only at the specified material point x. The coefficient point c₀ is arbitrary. No span, finite-dimensional X/F, completeness, nontriviality, compactness, smoothness away from x, or geometric frame is a premise.

## Exact anonymous affine consumer

The check file uses only the ordinary import `CriticalEmbedding.NewBatch10.FirstJetParameter`; it introduces no named declaration. It prints the full producer type with `set_option pp.deepTerms true` and `#check @CriticalEmbedding.NewBatch10.hasFDerivAt_firstJet_sum_smul`, then the same name's native `#print axioms`. These are planned commands.

Its full header is 572 UTF-8 bytes without a terminal LF, SHA-256 `883867709388922d2807c496260fc7d85979b02f4fc5ecd0ef5e87e8c8f0499c`:

```lean
example {X F ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (g : ι → X → F) (u₀ : X → F) (x : X)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hu₀ : DifferentiableAt ℝ u₀ x)
    (hspan : Submodule.span ℝ
      (Set.range fun i ↦ (g i x, fderiv ℝ (g i) x)) = ⊤)
    (c₀ : ι → ℝ) :
    Function.Surjective
      (fderiv ℝ (fun c : ι → ℝ ↦
        (u₀ x + (∑ i, c i • g i x),
          fderiv ℝ (fun y ↦ u₀ y + ∑ i, c i • g i y) x)) c₀)
```

The background u₀ is differentiated in the material variable first. Its fixed jet `(u₀ x, fderiv ℝ u₀ x)` is then constant with respect to the coefficient variable. The same finite coefficient array and the same actual affine function occur in both components. The consumer proves surjectivity of the actual parameter derivative at the supplied c₀.

## Fine dependency graph

| Node | Required result | Dependencies | Assigned work |
|---|---|---|---|
| PJD0 | Freeze these heads, exact imports, source inventory, ownership and claim. | Existing fixed sources and complete ledger | Root with all three roles |
| PJD1 | For every c, compute the material derivative of the actual sum using each `(hg i).const_smul (c i)`. | PJD0; finite-sum and constant-smul derivative rules | Proof role |
| PJD2 | Identify the entire coefficient-to-jet function with the one continuous linear synthesis Q, using the same c in both coordinates. | PJD1; pair-sum identity; finite linear combination | Proof role |
| PJD3 | Apply `Q.hasFDerivAt` after the whole-function identity. | PJD2; finite-dimensional coefficient domain | Proof role |
| PJD4 | Split the actual material derivative of u₀+sum, remove its fixed background jet only in the parameter derivative, then use the joint span to prove that exact derivative onto. | PJD3; hu₀; finite-synthesis range theorem | Definitions/reuse role |
| PJD5 | Execute strict producer/consumer, full type and native axiom queries, canonical Lake gates, and independent review with full source provenance. | PJD3–PJD4; original executor recovery | Root compiler; independent audit |

PJD0 → PJD1 → PJD2 → PJD3 → PJD4 → PJD5. Whole-function equality J_x=Q is an internal proof step. No new jet structure, named synthesis definition, general CLM derivative wrapper or public surjectivity wrapper is proposed.

## Reuse and deduplication

The reuse role read 33 distinct related project source modules at the fixed 4422 head, 189987 UTF-8 bytes, and supplied their complete blob/size inventory. The root separately read the seven core modules and checked every inventory entry against the complete ba67 tree. The two later commits only added archival texts. This is a targeted source inventory, not a claim to have semantically searched every declaration in every dependency.

| Existing interface | Applicable scope and decision |
|---|---|
| [finiteFirstJetCLM_apply, finiteFirstJet_hasFDerivAt, finiteFirstJet_vertical_surjective](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ba67e4b9a90c647852772ae372deaee24ad698a7/CriticalEmbedding/Incidence/JointJetFamily.lean) | Directly reusable for the original bump-built scalar family `finiteJetField A` on `FiniteJetAtlas A`. Keep those calls for that family. Their source/domain/data are not an arbitrary given finite vector family g. |
| [surjective_fderiv_namedAffineJetAt](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ba67e4b9a90c647852772ae372deaee24ad698a7/CriticalEmbedding/Coefficients/Continuation/ScalarJetParameter.lean) | A specific named scalar affine readout from a smooth map with injective differential. Its additional geometric input is absent from the present general contract. |
| [exists_linear_globalAtlasJetAt and surjective_fderiv_globalAtlasJetAt](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ba67e4b9a90c647852772ae372deaee24ad698a7/CriticalEmbedding/Coefficients/Continuation/GlobalJetAtlasParameter.lean) | Same original scalar-atlas family, with its finite parameter structure. Direct reuse there. |
| [affineGlobalChartJets_eq_add and surjective_fderiv_affineGlobalChartJets](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ba67e4b9a90c647852772ae372deaee24ad698a7/CriticalEmbedding/Coefficients/Continuation/AffineGlobalJetFamily.lean) | Already preserve the actual scalar background and fixed chart. They provide the same separation of material and parameter variables as a reference pattern. |
| [fixedMarkJetIncidenceProjectionNull](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ba67e4b9a90c647852772ae372deaee24ad698a7/CriticalEmbedding/Coefficients/Continuation/ActualJetIncidence.lean) | Consumes actual fixed-mark parameter-derivative surjectivity. It separately needs one actual joint-smooth jet map, a NormalJetChart, rank bounds and geometric incidence data. T20 supplies only its possible generic calculus input. |

The proposed general interface is useful for the vector-product family of T19 and for actual finite section/homotopy families once their owners supply them. It adds the literal finite material-sum identification needed before taking a coefficient derivative. Neither source nor anonymous consumer imports T19. The T19 candidate can later supply the consumer's hspan after its own true native gates pass; it remains uncompiled now.

| Pinned Mathlib declaration | Exact use |
|---|---|
| [fderiv_fun_sum and fderiv_fun_const_smul](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Add.lean) | Compute the derivative of the actual material sum, with `(u := Finset.univ)` and the same coefficient c in each summand. |
| [prod_mk_sum](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/BigOperators/Pi.lean) | The root additive theorem is generated by `to_additive`; explicit arguments are the finite set and two functions. It identifies pair-of-sums with sum-of-pairs. |
| [Fintype.linearCombination_apply and span_range_eq_top_iff_surjective_fintypeLinearCombination](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean) | Identify the exact same synthesis and turn joint span into its surjectivity. |
| [LinearMap.toContinuousLinearMap](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/FiniteDimension.lean) | The domain `ι → ℝ` is finite dimensional; no target finite-dimensional assumption is needed. Both coercions preserve the original linear map by definition. |
| [ContinuousLinearMap.hasFDerivAt and fderiv](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Linear.lean) | Apply only after J_x=Q as whole functions. HasFDerivAt directly supplies the exact derivative and its differentiability. |
| [fderiv_fun_add and fderiv_const_add](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Add.lean) | First split the actual material derivative using hu₀ and differentiability of the sum; then remove the fixed jet in the outer parameter variable. |

FDeriv.Add publicly imports FDeriv.Linear. The existing public path from FiniteDimension through Module.Simple and Module.Basic exposes Finsupp.LinearCombination. Its LinearAlgebra.Pi → BigOperators.GroupWithZero.Action → BigOperators.Finprod → BigOperators.Pi chain exposes the pair-sum theorem. The current producer therefore needs only the two stated imports.

The [shared foundations asset inventory](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ba67e4b9a90c647852772ae372deaee24ad698a7/CriticalEmbedding/Foundations/Phase1/ReuseInventory.md) remains the source for local JanetCartan, the Yang parallelizable/global export and SphereEversion boundaries. Those endpoints respectively give local witnesses, require a global frame and one extra target dimension, or address the open immersion relation; they do not replace this literal vector-family derivative calculation or Theorem 1. The existing lakefile already pins Mathlib and globalEmbedding. T20 adds no dependency and copies no third-party implementation. Mathlib's fixed LICENSE was read and is Apache-2.0 (blob 8dada3edaf50dbc082c9a125058f25def75e625a). The parallelizable export's missing root license remains the previously recorded file fact; no new licensing assertion is made.

Four nearby pinned upstream sources were also read: ParameterJetIdentities concerns weighted/pulled-back spatial derivatives; SmoothParameterDerivative proves joint smoothness from a supplied joint-smooth family; SmoothLocalParameterMap builds a local retraction into a Euclidean open set; SupportedRadicalEvaluationLift concerns original tensor evaluation. None directly matches the frozen arbitrary finite-family statement. These files are context, not new imports. Empty code-search results were not treated as proof of absence.

## Mathematical boundary checks

| Case | Required interpretation |
|---|---|
| Empty ι | The producer is the zero map on the zero-dimensional coefficient space. In the consumer, hspan forces the jet target to be trivial, so the zero derivative is onto. No Nonempty assumption is added. |
| X trivial | The material derivative coordinate is zero; the formulas retain actual value synthesis. |
| F trivial | Both target coordinates are trivial. The conclusion allows arbitrary X. |
| X or F infinite dimensional | The producer remains valid because only the coefficient space needs finite dimension. The consumer retains its full finite-generation premise; no conclusion that an arbitrary finite dictionary spans an infinite-dimensional jet target is asserted. |
| Nonzero c₀ | The producer and affine consumer retain the same derivative at every coefficient point; the point is never replaced by zero. |

The differentiability assumptions have actual mathematical content. If hg is removed, on the real line at zero take g₁(y)=|y| and g₂(y)=y−|y|. The individual totalized fderiv values are zero, but at c=(1,1) the actual sum is y and has derivative one. At nearby off-diagonal coefficients the material sum is not differentiable and its totalized fderiv is zero, so the coefficient-to-jet map is discontinuous at c=(1,1). If hu₀ is removed, take g₁=1, g₂(y)=y, which have jointly spanning jets, and u₀(y)=|y|. Every perturbed material function remains nondifferentiable at zero; the actual parameter readout is (c₁,0), whose derivative is not onto. These are mathematical checks of leaf assumptions, not claimed Lean theorems or counterexamples to the paper.

## Registration, offline preparation and actual gates

After independent approval, the root registers this exact leaf and these heads against a newly read main/tree and full shared Issue ledger. Only then may the same proof and definitions agents prepare the two complete proof texts, with root integration and independent static review. While the original executor is unavailable, any archive uses `.lean.txt` and the first line `-- UNCOMPILED OFFLINE DRAFT`; canonical `.lean` files, actual build claims and new proved-name counts remain pending. This preparation policy is explicit from the beginning of this proposed leaf.

The latest light original-executor probe at 2026-12-06 02:45 UTC failed before process creation with HTTP 502. No replacement Lean environment was created. T18 postpublication round 3 remains UNKNOWN. First inspect its original receipt, raw logs and process/object state on recovery. Then synchronize current immutable source/control files, preserving previous attempts and their exact bytes.

Under `/workspace/shared/critical-lean-build.lock`, root runs these actual gates with one Lean thread and saves every source, argv, timestamp, exit and raw output:

```text
lake build Mathlib.Analysis.Calculus.FDeriv.Add Mathlib.Topology.Algebra.Module.FiniteDimension
lake env lean -j 1 -DwarningAsError=true -o .lake/build/lib/lean/CriticalEmbedding/NewBatch10/FirstJetParameter.olean CriticalEmbedding/NewBatch10/FirstJetParameter.lean
lake env lean -j 1 -DwarningAsError=true -o .lake/build/lib/lean/CriticalEmbedding/NewBatch10/FirstJetParameterChecks.olean CriticalEmbedding/NewBatch10/FirstJetParameterChecks.lean
lake build CriticalEmbedding.NewBatch10.FirstJetParameterChecks CriticalEmbedding
```

The producer and consumer each print the same public theorem's axioms. Read the full native type to verify the five class inputs, every displayed g/x/hg/c₀ premise, both actual derivatives and the continuous synthesis map; the observer additionally checks hu₀ and hspan through its actual elaboration. Native output and exact source-header hashes are separate checks. Reject any sorryAx or custom axiom. Static lexical review never replaces actual Lean execution.

At this stage: T20 candidate texts 0, canonical files 0, Lean/type/axiom commands 0. T19 has two uncompiled texts and no canonical files or native results. Published completed B10 names remain 98 and the latest joint native scope remains 96. The full unconditional target, same-map metric equality, absolute dimension threshold and remaining geometric/analytic assembly stay OPEN.
