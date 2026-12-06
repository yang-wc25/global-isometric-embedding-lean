# T23 — first jets under a variable linear fiber coordinate change

**Phase one only.** This plan freezes a complementary leaf for new batch #10/10. It contains a statement and proof DAG, not a complete proof candidate. Theorem 1 remains OPEN.

## 1. Purpose and ownership

The fixed manuscript at [60a95780c6dbbfca98a43b67b6837965cf17ff1d](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L95-L107) uses generic sections of the fixed normal bundle and endpoint-relative homotopies produced from finitely many supported local frames. The actual vector fields may be read in more than one fiber trivialization. Their generating columns generally have nonzero values even when the section eventually chosen is tested at a zero.

This leaf transports the full value-and-derivative span of the **same family** through a differentiable, variable linear change of fiber coordinates, at one material point and in one fixed material coordinate system. It retains the term in which the derivative of the coordinate change acts on the original function value.

Original Reference R02.b / L15–L16, claim [7415607827](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7415607827), retains the actual normal bundle, finite global supported vector family, common material overlap, joint regularity, collars, compact uniform coefficient buffer, incidence and Sard selection, orientations and common regular parameter. Original Coefficients, Incidence, Stress, Installation, Correction, B01 and B05 paths remain untouched.

This is one useful chart-transport leaf. The original owner may instead establish full span separately in each chart using existing product-family results; this plan does not claim its route is uniquely necessary. It supplies no new proof of the global normal family or Theorem 1.

Only these B10 paths are reserved by the proposed claim:

- `CriticalEmbedding/NewBatch10/FirstJetCoordinateChange.lean` — one eventual producer.
- `CriticalEmbedding/NewBatch10/FirstJetCoordinateChangePlan.md` — this plan.
- `CriticalEmbedding/NewBatch10/verification/first-jet-coordinate-change-*` — source audit, registration, later complete draft or native evidence.
- Historical T22 actual publication receipts carried under the already owned B10 verification prefix.

No Checks module, anonymous example, public structure, separate equivalence API, or named private helper is planned. Root is the sole Git ref/Issue writer and compiler; the three existing direct agents retain definitions/reuse, proof and independent-review roles. No new agents, descendants, branches, scheduled reports or automatic wakeups.

## 2. Exact proposed public contract

One public theorem in `CriticalEmbedding.NewBatch10`:

```lean
theorem span_firstJets_clm_apply_eq_top_iff {X F G ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : X → F →L[ℝ] G) (g : ι → X → F) (x : X)
    (hA : DifferentiableAt ℝ A x)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hAx : (A x).IsInvertible) :
    Submodule.span ℝ (Set.range fun i ↦
      (A x (g i x), fderiv ℝ (fun y ↦ A y (g i y)) x)) = ⊤ ↔
    Submodule.span ℝ (Set.range fun i ↦ (g i x, fderiv ℝ (g i) x)) = ⊤
```

This header is exactly **566 UTF-8 bytes, 10 lines, no terminal LF**. Git blob: `0d60f89f75598df62f5de7656e73644b48290d38`. SHA-256: `6299877bb99211a8940b361fa0a92654ad07cd1eb69e4168aea7b0af4cd4e61b`.

The only proposed public import is `Mathlib.Analysis.Calculus.FDeriv.CompCLM`. The intended source uses `module`, `@[expose] public section`, the B10 namespace and a textual `#print axioms` directive. There is no complete candidate source yet.

The six caller classes are the normed additive group and real normed-space structures for X, F and G. The index type ι is arbitrary, including empty. No finite-dimensionality, completeness, nontriviality, finite index, positivity, isometry, orientation, connectedness, neighborhood invertibility or differentiability of an inverse is assumed.

`(A x).IsInvertible` is the **existing explicit Mathlib proposition**, not a new typeclass. At the fixed pin it is defined by the existence of a continuous linear equivalence e whose forward continuous linear map equals A x. Thus it includes continuity of the inverse at this one fiber, without claiming a chosen inverse field on a neighborhood. An earlier explicit-e/equality version and a differently line-broken version were unregistered design variants only. This 566-byte version is the sole proposed frozen header.

## 3. Reuse before implementation

The current reference snapshot is main `4c8d66c363acdd5bfb06424c4fd661c4126811a3`, tree `9769617b1b54ba97a44dbf869f059ae6111a3b23`. The actual 05:04:54 UTC read found a complete 10894-blob tree and 556 complete Issue comments through B10 archive notice 7451883569. No AGENTS.md or claims/ path exists in that tree; coordination remains COORDINATION.md, DEPENDENCY_GRAPH.md and Issue #1. The proposed canonical path is absent; no comment contains this exact module or public name. Fresh full checks are required again at registration and publication.

[The reuse inventory](verification/first-jet-coordinate-change-reuse-inventory.json) contains all source identities and exact public-import edges. Root has 51 selected complete source inputs / 978613 UTF-8 bytes:

| Selected source group | Distinct files | Bytes | Evidence boundary |
| --- | ---: | ---: | --- |
| Mathlib public-import witnesses | 21 | 479676 | 20 exact public edges; selected witness DAG, not full closure |
| Nearby project sources and archives | 25 | 139497 | 21 canonical files including one aggregate; four B01 uncompiled texts |
| Fixed parallelizable dependency GaugeProduct | 1 | 6224 | Contract comparison only; no new import in T23 |
| Foundations F01–F05 reuse inventory | 1 | 31323 | Full current read; its native receipts remain historical attributed evidence |
| Fixed complete paper source | 1 | 262476 | Git blob c823daa54a9eac94ac2c2fc5926082c84ab415ab |
| Total-fderiv and set-witness definitions | 2 | 59417 | Earlier complete fixed-pin reads reused |

Of these 51 identities, 32 / 496648 bytes were fully fetched during this phase and 19 / 481965 bytes reuse preserved complete bodies. Counts are distinct inputs, not API request counts, not independent roles added together, and not accepted Lean declarations.

Definitions previously inspected 297 broader source bodies in Reference, Coefficients, Incidence, Stress, B04, B08 and B10. Root verified that all 297 current path/size/Git identities remain unchanged; their tree-only manifest remains SHA-256 `c7f41b7baad2c79346c56fba6f957f58fb4b815ba5f82c3867e88a8a45dfd1e8`. Root does not claim a fresh complete reread of all 297. The 25-object targeted extension includes B05, actual chart-transport sources and the four B01 drafts.

### Existing scalar producers remain in use

`surjective_fderiv_chartNamedScalarJets_fixed` already handles the actual chart jet of independent affine scalar parameters at every parameter, with pointwise differentiability and injective derivative of the underlying finite-dimensional ambient map. `surjective_fderiv_namedAffineJetAt` is the manifold version; `surjective_fderiv_affineGlobalChartJets` uses the same fixed finite global atlas and actual background.

`finiteFirstJetCLM_apply` identifies actual linear parameter readings. `finiteFirstJet_hasFDerivAt` identifies their actual parameter derivative, and `finiteFirstJet_vertical_surjective` proves that derivative surjective. The same derivative equality then gives the full range of the linear reading. One finite parameter basis, fixed once, gives a finite generating dictionary via existing basis/span/image facts. A background shift must first be separated from the linear columns. There is no new scalar affine-jet producer or repeated Option-time consumer in this plan.

### Why inspected neighboring work does not already give this contract

| Existing work | Exact distinction |
| --- | --- |
| B10 T14 SectionZeroDerivative and T15 SectionZeroNaturality | Their displayed contracts require the section value to be zero. The coordinate-derivative term then vanishes. Arbitrary dictionary columns need not vanish. |
| B10 T18 OperatorEvaluationRange | Range/comap identity for actual evaluation derivatives under an annihilator and kernel-image assumption; no arbitrary family full value/derivative span iff. |
| Parallelizable export Round2.GaugeProduct | Differentiated annihilation, gauge cancellation and an incidence derivative bound; no arbitrary full-jet family transport. |
| B05 HomEvaluation and pullback atlas/transport | Actual bundle Hom regularity and transport; no full-span iff for arbitrary nonzero-valued local columns. |
| B01 AH39 four archived sources | Uncompiled stress-row data transported through source-side frames; no identical vector-family contract and no importable result asserted here. |
| B10 T22 scalar-weight candidate | One scalar acts on both diagonal blocks. A general variable fiber map can mix different value coordinates in the derivative term. T22 remains uncompiled. |

The existing [Foundations reuse inventory](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/Foundations/Phase1/ReuseInventory.md) keeps the other required assets aligned. JanetCartan's local theorem has a shrinkable neighborhood and does not supply a global compatible witness. The parallelizable endpoint needs a full tangent frame and uses one extra target coordinate. SphereEversion's immersion relation does not identify a prescribed metric. Their narrower useful APIs remain available under the existing project interfaces. T23 adopts no second copy or new source from these endpoints.

The lakefile already pins Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`; the current Lean commit is `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. No lakefile, manifest or toolchain change is needed. Compatibility is the existing pin/interface alignment, not a newly successful build.

## 4. Small proof DAG

Let L = fderiv ℝ A x. From hAx choose one continuous linear equivalence e and the exact equality (e : F →L[ℝ] G) = A x. Set

- P = (ContinuousLinearEquiv.refl ℝ X).arrowCongr e;
- T = L.flip;
- E = e.skewProd P T.

These are local terms made from existing definitions. No named construction is added.

| Node | Obligation | Direct inputs | Verification limit |
| --- | --- | --- | --- |
| CC0 | Freeze this exact header, source inventory and ownership; publish and perform dual actual readback before body authorization | Current main and full claim ledger | Phase-one documentation only |
| CC1 | Extract e and the forward-map equality from existing IsInvertible | hAx, Mathlib definition | No inverse field, no new axiom |
| CC2 | Identify P(D)(h) = e(Dh) | Existing arrowCongr/refl | No finite-dimensional or complete-space theorem |
| CC3 | Identify E(v,D) = (ev, e∘D + [h ↦ L(h)(v)]) | Existing skewProd and flip | Lower term acts on original v |
| CC4 | For each i identify E(original jet i) with the actual jet of y ↦ A y (g i y) | CC1–CC3, hA, hg, fderiv_clm_apply | Same original A in L; point equality never replaces the function A by a constant |
| CC5 | Identify transformed range as E.toLinearEquiv image of original range | CC4 | Same index witness both ways; empty index allowed |
| CC6 | Transport span and apply linear-equivalence map_eq_top_iff | CC5, existing span/map API | Exact frozen iff, no changed generating family |
| CC7 | Strict producer, fresh-import full type and axioms, applicable Lake gates | Complete candidate and recovered original executor | Entirely pending; static review cannot close it |

The inverse already encoded in the chosen skew product is
`(w,B) ↦ (e.symm w, e.symm ∘ (B - L.flip (e.symm w)))`.
It is recorded to audit the formula, not reimplemented.

The proof author must use the equality e = A x only in the value component and diagonal postcomposition. The term `fderiv ℝ A x` remains the derivative of the original variable function. Replacing A everywhere by a constant e would discard the very term this node is meant to preserve.

## 5. Exact upstream API route

All paths in this table refer to Mathlib at the fixed pin. The inventory gives complete file hashes and 20 line-exact public imports connecting the 21 Mathlib witness files to the sole public import. The set-witness definitions are an additional fixed-pin source read.

| API | Source lines | Supplied fact |
| --- | --- | --- |
| ContinuousLinearMap.IsInvertible | Topology/Algebra/Module/ContinuousLinearMap/Invertible:34–35 | Explicit witness of a continuous linear inverse |
| ContinuousLinearEquiv.arrowCongr / arrowCongr_apply | Topology/Algebra/Module/Spaces/ContinuousLinearMap:533–537 | Postcomposition equivalence on continuous linear maps |
| ContinuousLinearMap.flip / flip_apply | Analysis/Normed/Operator/Bilinear:188–198 | L.flip v h = L h v |
| ContinuousLinearEquiv.skewProd / apply / inverse | Topology/Algebra/Module/Equiv/Basic:683–694 | Existing lower triangular equivalence |
| fderiv_clm_apply | Analysis/Calculus/FDeriv/CompCLM:143–145 | Actual operator-application product derivative |
| Submodule.span_image_linearEquiv | LinearAlgebra/Span/Basic:259–261 | Span of image equals image of span |
| Submodule.map_eq_top_iff | Algebra/Module/Submodule/Map:437–444 | Full-span iff for the same linear equivalence |
| Set.mem_image / range / mem_range | Data/Set/Operations:146–174 | Required equality direction for same-index witnesses |

The witness subgraph follows CompCLM → FDeriv.Bilinear → Prod → Linear → BoundedLinearMaps. One branch reaches Invertible → Equiv.Basic → the existing span route. The other reaches Operator.Bilinear → NNNorm → Operator.Basic → Spaces.ContinuousLinearMap. These are actual public imports, not a guessed transitive availability assertion.

## 6. Mathematical boundary tests

The examples below are independent paper calculations, not new Lean results. They test proposed weakenings and application mistakes; none is a counterexample to the manuscript's Theorem 1.

**Non-scalar derivative term.** Let X = ℝ, F = G = ℝ² and A(y)(v₁,v₂) = (v₁ + yv₂,v₂), with x = 0. Then A(0) is the identity, but for the constant column g = e₂ the transformed derivative is h ↦ h e₁. The additional derivative term lies in the e₁ direction, transverse to the unchanged value e₂. A common scalar weight with value one at zero would instead add a derivative in the e₂ direction. The four columns e₁, e₂, y e₁, y e₂ span the full four-dimensional value/derivative space before and after this same shear.

**Continuity of the inverse has mathematical content.** Give c₀₀ the ℓ¹ norm as F and the ℓ² norm as G. The identity C : F → G is a bounded linear bijection, but its inverse is unbounded: the first-n-ones vectors have inverse norm ratio √n. Take X = G, x = 0, A constant C, and index all pairs (v,D) with D : G →L[ℝ] F by the affine columns y ↦ v + D(y). Their original jets fill F × L(G,F). Their transformed jets form the linear image (Cv,C∘D). The target jet (0,id_G) cannot lie in its span, because a finite sum would give one continuous D with C∘D = id_G, forcing the discontinuous inverse. Thus replacing hAx merely by algebraic bijectivity would make the stated general iff false. The actual continuous-inverse proposition is appropriate.

**Invertibility cannot simply be omitted.** For X = F = G = ℝ, x = 0, columns 1 and y have full first-jet span. A identically zero sends every transformed jet to zero.

**Differentiability cannot simply be omitted.** In the same one-dimensional setting use A(y) as multiplication by 1+|y| and columns (1,1+y). A(0) is invertible and the old jets span all of ℝ², but both products are nondifferentiable at zero and total fderiv is zero there. Conversely, with A(y) multiplication by 1+y and columns (1−y,1+|y|), the old total jets (1,−1) and (1,0) span, whereas both transformed derivatives at zero are zero. These use the fixed total-fderiv convention and show failure of the corresponding universally weakened statements, not necessity of each hypothesis for each individual family.

**One common coordinate change is essential.** With columns (1,1+y), use separate scalar maps A₁=1 and A₂(y)=1−y. Both are invertible at zero, but the two transformed jets coincide. The planned theorem uses one A for the whole family; it cannot be applied with an unrelated change for each column.

**Degenerate types.** An empty ι gives zero spans on both sides, transported by the equivalence. Trivial target spaces are allowed; hAx then transports that triviality. No hidden Nonempty or Nontrivial input is needed.

## 7. Actual bundle application still belongs to the owner

On an actual common material open set W, the original owner must supply local readouts gᵢ and gᵢ′ of the same supported sections and a single transition A with gᵢ′(y) = A(y)(gᵢ(y)) for y in W. Equality at x alone does not identify derivatives. A shared neighborhood or the corresponding germ equality is needed; then the existing eventual-equality derivative API identifies the actual readouts.

T14 already uses `mdifferentiableAt_coordChangeL` and `coordChangeL_apply` for genuine trivializations, but its conclusion is restricted to zeros. T23 only supplies the normed-space algebra/calculus part for all generator values. Converting manifold chart regularity to the displayed ordinary fderiv assumptions, respecting the same bundle and chart instances, remains an explicit application obligation.

If the material coordinate changes too, the source derivative must be precomposed with the actual invertible derivative of the base transition. That chain-rule step is separate. T23 does not introduce extra target coordinates, assume a global frame, or assume the manifold is orientable or connected.

This pointwise result proves no uniform operator bound, isometry, determinant sign, measure preservation, smooth inverse field or common coefficient ball. Joint dependence on additional parameters and compact C¹ bounds require their own actual hypotheses. At a vanishing scalar cutoff, invertibility can fail; the relative endpoint collar still relies on the unchanged background and the original geometric construction.

## 8. Runtime facts and pending native acceptance

The latest manual probe of the original executor ran `pwd` from 05:04:49 to 05:04:54 UTC on 2026-12-06 and failed with HTTP 502 before process creation. No Lean command ran. The retained diagnostic is 348 bytes with SHA-256 `8ad8daf1a14adbc483a754d4e18771b85a4051bf9b67a88bf4cf6290863c04b7`; its internal endpoint is omitted from published material.

T18 round 2 is an actual successful historical native run. Its later postpublication round 3 is still UNKNOWN. The failed recovery response for session 84598 did not recover an exit code or logs. On execution recovery, inspect the original round-3 state before retrying or overwriting artifacts, then synchronize the actual latest main.

The compiler remains root under `/workspace/shared/critical-lean-build.lock`; each strict Lean invocation uses `-j 1 -DwarningAsError=true`. Preserve input hashes, exact commands, raw logs and exit status for every attempt. No hidden placeholder or custom axiom is permitted.

A fresh source importing only `CriticalEmbedding.NewBatch10.FirstJetCoordinateChange` must query the complete type with `#check @CriticalEmbedding.NewBatch10.span_firstJets_clm_apply_eq_top_iff`, including implicit parameters and typeclass arguments, and actually execute its `#print axioms`. Also inspect the existing IsInvertible definition if needed to confirm the explicit continuous inverse meaning. Only standard Lean axioms are accepted.

At the current tree there are 42 existing B10 canonical modules. A future 44-target set consists of those 42, this eventual producer and CriticalEmbedding; refresh it if canonical source state changes before execution. T19–T22 draft text files are not canonical imports. A multiple-target build is not the same as a fresh joint import and complete axiom query over every published name. PublishedAll still explicitly covers 91 legacy declarations. The completed published B10 count remains 98; the latest fresh joint native scope remains 96.

Default `lake build`, actual entry-point verification, the complete exact Theorem 1 signature and its own actual axiom report are still required for final closure. A build of a proposition definition, a source audit, this phase-one plan or one local lemma cannot satisfy that release gate.

## 9. Publication and continued execution

Before registration, root and the independent reviewer use the full current main tree and full Issue bodies to exclude conflicting claims. Freeze this exact plan, selected-source inventory and minimal header before body work. Register only the scoped leaf. Publish phase-one documentation on current main with its exact expected SHA and force=false, preserve every existing path/mode/size/hash, and perform actual root plus independent postpublication full-text readback. Only after both readbacks may the proof author produce a complete candidate.

On a moved main, inspect the complete foreign delta and retry from the new parent without modifying other owners' paths. Preserve historical preflight and postpublication receipts as historical records; do not rewrite them to reflect later candidate counts.

Current T23 counts are zero complete candidates, zero canonical sources, zero Lean/Lake/type/axiom commands and zero accepted public declarations, with one planned public theorem. T19/T20 each retain two uncompiled candidate files; T21/T22 each retain one. No fatal mathematical defect in Theorem 1 is claimed.

After documentation, candidate archival, local compilation or a source-review milestone, continue the same authorized task. Recover and complete native gates when the original executor becomes available; otherwise record the concrete block and advance the next useful, nonoverlapping obligation. Keep the existing three direct agents and active manual coordination. Do not create another team or any automatic wakeup.
