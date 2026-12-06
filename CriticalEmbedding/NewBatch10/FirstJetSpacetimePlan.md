# T21 — one anonymous spacetime first-jet integration check

## Status, purpose and ownership

Stage one only: freeze the complete anonymous statement, reuse evidence, dependency graph and future native gates before preparing any proof body. The proposed canonical path is `CriticalEmbedding/NewBatch10/FirstJetSpacetimeChecks.lean`. It contains one anonymous example, no new public declaration and no named private helper.

This check connects the already registered T19 product-first-jet span with T20's actual coefficient derivative. It starts from an arbitrary supplied finite spatial scalar dictionary, adjoins one actual time coordinate, uses the same moving vector dictionary, and obtains surjectivity of the actual coefficient derivative of one affine spacetime function's value and full material derivative. The two existing individual checks do not yet exercise that entire path.

The original Reference R02.b / L15–L16 owner keeps the actual normal bundle, global family construction, common material/bundle chart domain, joint smoothness, relative collars, incidence strata, null projection and one final regular parameter. This conditional check does not produce those geometric inputs. It adds no global frame, Sard statement or replacement proof of the manuscript's theorem.

Latest preparation observation: main `81f112550c8141bf488ce4e7302f4ea574e45aff`, complete Issue ledger 546 comments through 7450985398, at 2026-12-06 03:48:06 UTC. Root read the complete intervening B01 eleven-file documentary change from d08aeb3b: 9 added, 2 B01 documents modified, 109639 bytes, no Lean/B10/shared-control change. The proposed path and both predecessor canonical producer paths are absent in the complete 10867-blob tree. The tree has no AGENTS.md or claims/ directory; COORDINATION.md, DEPENDENCY_GRAPH.md and Issue #1 remain the applicable coordination records. This is remote inspection; the latest tree is not materialized in the unavailable original executor.

T19 and T20 each have two complete explicitly uncompiled archival texts. They have no canonical source or native results yet. T21 currently has a header and plan, zero complete proof candidates, zero canonical files and zero Lean/type/axiom commands. Completed published B10 names remain 98; the most recent joint native scope remains 96. **Theorem 1 remains OPEN.**

## The one complete frozen header

The following exact text is 994 UTF-8 bytes, 20 lines and has no terminal LF when extracted. Git blob `b82f39672d0860c5fb3e80937b83527660eaa60c`; SHA-256 `983509ff54f6676afd95156f6dd82dd4c3d556242565d82d5f9ffcf31126b0a2`. It is the sole proposed contract. The proof role's earlier 1032-byte proposal was superseded before registration or any implementation.

```lean
example {X F ι κ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [Fintype κ]
    (s : ι → X → ℝ) (t : κ → X → F) (x : X) (τ : ℝ)
    (hs : ∀ i, DifferentiableAt ℝ (s i) x)
    (ht : ∀ k, DifferentiableAt ℝ (t k) x)
    (hscalar : Submodule.span ℝ
      (Set.range fun i ↦ (s i x, fderiv ℝ (s i) x)) = ⊤)
    (hvector : Submodule.span ℝ (Set.range fun k ↦ t k x) = ⊤)
    (u₀ : X × ℝ → F) (hu₀ : DifferentiableAt ℝ u₀ (x, τ))
    (c₀ : Option ι × κ → ℝ) :
    let r : Option ι → X × ℝ → ℝ := fun j z ↦
      match j with
      | none => z.2
      | some i => s i z.1
    let g : Option ι × κ → X × ℝ → F := fun p z ↦ r p.1 z • t p.2 z.1
    Function.Surjective
      (fderiv ℝ (fun c : Option ι × κ → ℝ ↦
        let u : X × ℝ → F := fun z ↦ u₀ z + ∑ p, c p • g p z
        (u (x, τ), fderiv ℝ u (x, τ))) c₀)
```

All six caller class binders are inside this header: four normed additive/real-space classes and two Fintype instances. No section variable, finite-dimensionality instance, completeness instance, nonempty assumption, `τ = 0` premise or restricted `c₀` is added. The declared `r` and `g` are the actual functions used in the conclusion. Inside the coefficient lambda, one `u` supplies both its value and its entire material `fderiv` at `(x, τ)`.

The supplied finite-span assumptions are substantive. This statement does not claim every infinite-dimensional space admits such finite dictionaries. If the scalar index is empty, `hscalar` is impossible even when X is trivial, because the scalar-value component is ℝ. If the vector index is empty, `hvector` forces F to be trivial, and the zero target case remains covered. X or F may be trivial without adding a nontriviality assumption.

## Exact reuse and imports

The planned check has only two ordinary imports:

```lean
import CriticalEmbedding.NewBatch10.FirstJetProducts
import CriticalEmbedding.NewBatch10.FirstJetParameter
```

Use `module`, `open scoped BigOperators` and explicit fully qualified names for the two predecessor calls. The existing Checks modules each contain anonymous examples and ordinary imports; they do not export a theorem that can be called to bypass the actual composition.

| Predecessor | Actual present artifact | Frozen role |
|---|---|---|
| T19 `span_firstJets_of_smul` | [4320-byte producer text](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/ba67e4b9a90c647852772ae372deaee24ad698a7/CriticalEmbedding/NewBatch10/verification/first-jet-products-offline-draft-01/FirstJetProducts.lean.txt), blob `8ad659478fee48bbcd0eefeaf09621420906044e` | Scalar value/derivative joint span plus finite moving-vector value span yields the actual product jets' joint span. The vector derivatives remain in the product rule. |
| T20 `hasFDerivAt_firstJet_sum_smul` | [2046-byte producer text](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/a9c53cc219e56cebbb87f84850ff4e60dc6b23f0/CriticalEmbedding/NewBatch10/verification/first-jet-parameter-offline-draft-01/FirstJetParameter.lean.txt), blob `4818833abfad6aec7f81196f8d8c56f83a492c82` | The actual value-and-material-derivative function of the finite coefficient array has derivative equal to its one continuous linear synthesis at every coefficient. |
| Existing anonymous checks | T19 2274B / `04f537aebacd8d001b1ae05b144bbf4793ef6d55`; T20 2114B / `243d6ae7c5a38936c08a8afe1c08076dd494bea5` | T19 realizes a prescribed spatial jet by one finite sum. T20 assumes the given vector family already spans and handles a fixed background. Neither constructs the temporal row from the original spatial hypotheses. |

Every artifact in that table is uncompiled. Source/API inspection does not make either producer an accepted Lean theorem.

Mathlib stays pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`, Lean at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and globalEmbedding at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. No package or Lake change is needed for the proposed imports. The original local critical-dimension, parallelization/globalEmbedding and SphereEversion comparison is retained from the published [Foundations reuse inventory](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Foundations/Phase1/ReuseInventory.md) and [T20 inventory](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/NewBatch10/verification/first-jet-parameter-reuse-inventory.json). Those geometric embedding results supply no replacement for this actual conditional coefficient computation, and none is imported or copied here. Mathlib's existing Apache-2.0 package remains the only source of the generic calculus APIs used by the new check.

The source inventory accompanies this plan. Root has complete immutable texts for 40 distinct Mathlib files and 7 neighboring project files, 982513 bytes, plus the four predecessor drafts, 10754 bytes. These are 51 distinct selected inputs, 993267 bytes, not an enumeration of the whole Mathlib dependency closure. The 20-file proof-role audit and 14-file instance-path audit overlap in two files; their counts are not simply added. The seven project neighbors cover existing affine/scalar atlas interfaces, compact first-jet bounds, periodic derivative bounds and Koszul homotopy weights. None is this anonymous spacetime composition.

Selected public-import paths were checked at every source edge. They expose Option/product Fintype instances, FDeriv.Prod, the product CLM decomposition, fixed precomposition, span mapping and finite synthesis through the two proposed producer imports. These are source-level reachability checks; the native elaborator still has to accept the actual consumer.

## Small dependency graph

| Node | Inputs | Output or verification | Responsibility |
|---|---|---|---|
| ST0 | Fresh complete main tree/Issue, both predecessor artifacts, exact header, imports | Freeze and register this single anonymous path; then publish/read back phase one | Root with the existing three roles |
| ST1 | `hs`, fst/snd derivatives and chain rule | Each some branch has jet `(s i x, Ds_i.comp fst)`; none has jet `(τ, snd)`; every r is differentiable at the same point | Local facts inside the one example |
| ST2 | ST1, hscalar, span mapping and CLM product decomposition | The complete r family spans scalar value plus every covector on X × ℝ | Local fact; no new public time-extension theorem |
| ST3 | ht composed with fst, hvector, ST2 | One T19 call for r and `fun k z => t k z.1` gives the actual g jet span at (x, τ) | Existing T19 input/output is preserved |
| ST4 | Actual differentiability of the same g, arbitrary c₀ | One T20 call gives HasFDerivAt of the same finite perturbation jet with synthesis Q | Existing T20 input/output is preserved |
| ST5 | hu₀, finite-sum material differentiability, ST3–ST4 | Split actual background material derivative, remove its fixed jet in coefficient space, identify actual outer fderiv and prove Q onto | Local affine consumption |
| ST6 | Exact sources, restored original executor, strict native type/axiom checks | Accept or reject the entire example and predecessor chain with actual retained logs | Root compiler, independent audit |

Edges: ST0→ST1→ST2→ST3; ST1 and ht→ST4; ST3+ST4+hu₀→ST5→ST6. ST4 uses T20 and the same differentiable g; it does not assume ST3's surjectivity. The later conclusion combines them.

### ST1–ST2: spatial span plus one time row

Let J_X = ℝ × (X →L[ℝ] ℝ), J_T = ℝ × ((X × ℝ) →L[ℝ] ℝ), and let U be the span of the actual r jets at (x, τ). Define locally the linear map
B(a,ℓ) = (a, ℓ.comp (ContinuousLinearMap.fst ℝ X ℝ)).
Use existing `ContinuousLinearMap.precomp`, the linear product projections and `Submodule.map_span_le`; no named helper is needed. ST1 identifies B applied to an old generator with the actual some-branch jet. Then hscalar puts B(a,ℓ) in U for every pair.

The none branch supplies (τ,snd). For any target (v,Λ), set b = Λ(0,1) and ℓ = Λ.comp inl. The sum
B(v−τb,ℓ) + b • (τ,snd)
has value v. At (h,a), its derivative component is ℓ(h)+ab=Λ(h,a), by `ContinuousLinearMap.comp_inl_add_comp_inr` and linearity on the real time axis. Hence U=⊤. The original dictionary need not contain a literal constant function; joint spatial span already supplies the value adjustment.

Relevant pinned APIs: [product derivatives](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Prod.lean), [span image criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Span/Basic.lean#L79-L81), [fixed precomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/Spaces/ContinuousLinearMap.lean#L211-L220), [two-slot decomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/PiProd.lean#L129-L130).

### ST3–ST5: use the original moving family and coefficient array

At the mark, the pulled-back vector values are exactly t k x, so hvector is unchanged. Their material derivative is Dt_k(x).comp fst. T19 takes material space X × ℝ, scalar family r and this moving vector family. Its result must identify the exact g from the statement, including every derivative of t. For a none branch, the material derivative contains both τ Dt_k(x)h and a t_k(x).

T20 is then applied to that same g, the same point and the arbitrary original c₀. Define Q only locally as the continuous linear finite synthesis of (g p (x,τ), fderiv ℝ (g p) (x,τ)). For every c, first use hu₀ and the finite sum's differentiability to compute the material derivative of the actual u. This identifies the entire coefficient function as a constant background jet plus the perturbation jet. Only then use the outer parameter derivative, T20's .fderiv, and
`span_range_eq_top_iff_surjective_fintypeLinearCombination`
with ST3 to conclude surjectivity. No exchange of mixed derivatives or C² premise is used.

Relevant pinned APIs: [actual material sum and background rules](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Add.lean), [moving scalar product rule](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Mul.lean#L108-L110), [joint finite synthesis criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean#L347-L350).

## Checks that distinguish this contract

A paper calculation, not a second Lean example, uses X=F=ℝ, x=0, spatial functions (1,y), and one moving vector function t(y)=1+y. In the order none, some constant, some coordinate, the actual jets (value, spatial derivative, time derivative) are
(τ,τ,1), (1,1,0), (0,1,0).
The same coefficients (b,v−τb,d−v) give (v,d,b). This checks the added time direction, the nonzero-time correction to the value, and the moving-vector correction to the spatial derivative together.

Removing none makes every temporal derivative of the perturbation zero. Omitting the value correction adds τb to the desired value. Freezing t drops actual product-rule terms. These are guards on the one proposed contract; they add no new public theorem or extra example.

The original material differentiability assumptions are essential to identify actual fderiv values. The background premise applies to the full X × ℝ function. Its jet is constant only with respect to coefficients; its material derivative is retained.

## Stage-two preparation boundary

After the root registers the exact scope in the shared Issue and publishes the complete stage-one package with both readbacks, the same proof role may prepare one complete candidate. The same definition/reuse and independent roles inspect that exact text. Root remains the sole publisher. No new agent or descendant is started.

If the original executor is unavailable, candidate text can only be archived as an explicit `UNCOMPILED OFFLINE DRAFT` in a verification `.lean.txt` path, after full review. It cannot be installed as the canonical `.lean` file, treated as a proved example, added to completed exports, or counted as a native type/axiom result. Existing T19/T20 candidate bytes and their frozen headers remain unchanged unless an actual identified issue is separately recorded and reviewed.

The latest manual original-executor pwd observation is 2026-12-06 03:33:20–03:33:25 UTC, HTTP 502 before process creation. Empty polling of original T18 session 84598 at 03:27:57 returned Unknown process id; that yields no Lean exit or log. T18 postpublication round 3 remains UNKNOWN. Current remote sources are not locally synchronized. No replacement executor, branch, automation or wake-up was created.

## Future actual native gates

On recovery first inspect the original T18 round-3 receipt, logs, processes and objects. Preserve all evidence before any retry. Verify the same toolchain/pins and synchronize the actual latest source/control blobs. The last complete observed local foreign synchronization remains f0c850cff2b84692d17d762f44a7e0209e06e466, 2151 files; that historical event does not certify current disk state.

Use the existing root compiler under `/workspace/shared/critical-lean-build.lock`, one Lean thread. Execute the full previously frozen T19 and T20 dependency/strict producer/check gates first, preserving every failed source version and raw output. Then the new consumer requires at least:

```text
lake env lean -j 1 -DwarningAsError=true -o .lake/build/lib/lean/CriticalEmbedding/NewBatch10/FirstJetSpacetimeChecks.olean CriticalEmbedding/NewBatch10/FirstJetSpacetimeChecks.lean
lake build CriticalEmbedding.NewBatch10.FirstJetProductsChecks CriticalEmbedding.NewBatch10.FirstJetParameterChecks CriticalEmbedding.NewBatch10.FirstJetSpacetimeChecks CriticalEmbedding
lake build
```

The check contains fresh full-name `#check @CriticalEmbedding.NewBatch10.span_firstJets_of_smul` and `#check @CriticalEmbedding.NewBatch10.hasFDerivAt_firstJet_sum_smul`, plus actual `#print axioms` for both names. Inspect the complete printed predecessor types, including every class and premise, and the exact single anonymous header in the source that elaborated. The anonymous example is not assigned a new public name just for a query. Full source review excludes placeholders, custom axioms, hidden section assumptions and unchecked premises; actual axiom outputs must contain only permitted standard Lean axioms.

Retain command text, start/end timestamps, exit status, source/pin digests and full raw logs. Independent review must inspect the actual accepted source and native outputs. Only then consider canonical integration or completed-verification counts. A proposition definition, source-level hash match or static mathematical review never substitutes for these gates.

Publication uses the then-current complete main tree and Issue ledger, expected_sha, force=false and full root/independent immutable readback. On a moved head, inspect the complete intervening paths before rebuilding the candidate. Only this group's owned paths may change.

## Current unresolved work

ST1–ST5 are design and source-level mathematical arguments, not accepted Lean declarations. T19/T20 remain uncompiled prerequisites. This check supplies no smooth global family or common regular parameter by itself; the [published geometry handoff](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d08aeb3b65645f8958f517dc7a2d6e3637fcb8d1/CriticalEmbedding/NewBatch10/FirstJetGeometryHandoff.md) lists the original Reference obligations. The complete main theorem and its end-to-end build/axiom gate remain open.
