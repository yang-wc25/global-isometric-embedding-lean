# T19 remote phase-one plan: scalar products and actual first jets

## Decision and execution boundary

This document fixes a source-level phase-one contract for new batch #10/10 under `CriticalEmbedding/NewBatch10/`. The original three direct agents retain their definitions/reuse, proof, and independent-review roles. No other team or descendant is started.

The execution environment is offline. Root has recovered the exact previously observed reuse inventory and has independently downloaded the relevant immutable source texts, checked their Git objects, and reviewed the current main tree and shared claim ledger. This permits a remote phase-one registration under the actual coordination rules. It does not constitute local synchronization or Lean validation.

Earlier B10 statements, including Issue comment 7448733036 and the initial geometric handoff, deferred registration as well as implementation until recovery. The present coordination decision changes only that self-imposed registration schedule. Source creation or proof integration, local synchronization and all compiler gates continue to await recovery of the same execution environment. The next registration must state this change explicitly rather than silently treating it as earlier authorization or citing another window's practice as permission.

Current reviewed main is `56cac98b25024e6971166a75148baad6f2f57331`, tree `cf6035d6f62afdc68abd3fcaac5214d99f64b37a`. The last complete local foreign-source synchronization remains `f0c850cff2b84692d17d762f44a7e0209e06e466`, 2,151 files. Later remote changes have been checked as immutable objects but have not been materialized locally. No new Lean candidate or compile result is asserted.

## Scope, owner boundary, and manuscript locations

Only two future source paths are proposed:

- `CriticalEmbedding/NewBatch10/FirstJetProducts.lean`, with the single public name `CriticalEmbedding.NewBatch10.span_firstJets_of_smul`.
- `CriticalEmbedding/NewBatch10/FirstJetProductsChecks.lean`, with one anonymous common-coefficient application, one complete-type query and one native axiom query for that same public name.

Associated plans, source inventories, attempts and audits stay under the same owned prefix. No shared definition, Lake setting, another owner's source path or original global theorem signature is changed.

This pointwise calculus/linear-algebra leaf can supply an input to original Reference L15, manuscript lines 100–107, and L16, lines 102–107 and 122–124. Reference retains the actual normal bundle, global perturbations, bad-rank strata, all-point parameter election, relative collars and Sard assembly. Coefficients and Incidence retain the actual scalar families and simultaneous scalar realizations. Stress retains the actual global supported spanning sections. No replacement proof of the manuscript or reassignment of those leaves is proposed.

## Complete producer contract

The following is a theorem header awaiting a proof, with no extra section variables or typeclass premises. Its namespace will be `CriticalEmbedding.NewBatch10`.

```lean
theorem span_firstJets_of_smul {X F ι κ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Finite κ] (s : ι → X → ℝ) (t : κ → X → F) (x : X)
    (hs : ∀ i, DifferentiableAt ℝ (s i) x) (ht : ∀ j, DifferentiableAt ℝ (t j) x)
    (hscalar : Submodule.span ℝ (Set.range fun i ↦ (s i x, fderiv ℝ (s i) x)) = ⊤)
    (hvector : Submodule.span ℝ (Set.range fun j ↦ t j x) = ⊤) :
    Submodule.span ℝ (Set.range fun p : ι × κ ↦
      (s p.1 x • t p.2 x, fderiv ℝ (fun y ↦ s p.1 y • t p.2 y) x)) = ⊤
```

There are four real normed-space typeclass assumptions and one `Finite κ` assumption. The scalar index ι is arbitrary. Finite vector-value spanning derives finite dimensionality of F inside the proof; it is not an added caller premise. X need not be finite dimensional, and no inner product, completeness, global frame, independence of either family, or nontriviality premise is added. Algebraic spans, not closures, appear in the contract.

## Complete anonymous application

The BigOperators scope supplies the finite-sum notation. One coefficient array must realize both outputs of the same actual synthesized function.

```lean
example {X F ι κ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype ι] [Fintype κ] (s : ι → X → ℝ) (t : κ → X → F) (x : X)
    (hs : ∀ i, DifferentiableAt ℝ (s i) x) (ht : ∀ j, DifferentiableAt ℝ (t j) x)
    (hscalar : Submodule.span ℝ (Set.range fun i ↦ (s i x, fderiv ℝ (s i) x)) = ⊤)
    (hvector : Submodule.span ℝ (Set.range fun j ↦ t j x) = ⊤) :
    ∀ (v : F) (D : X →L[ℝ] F), ∃ c : ι × κ → ℝ,
      let u : X → F := fun y ↦ ∑ p : ι × κ, c p • (s p.1 y • t p.2 y)
      u x = v ∧ fderiv ℝ u x = D
```

The finite scalar index is needed here to express the whole coefficient family by a finite Fintype sum. It is not moved into the producer's assumptions. The observer introduces no new public theorem or definition.

## Fine dependency graph

| Node | Inputs | Output and reason |
|---|---|---|
| FJP0 | Pinned source inventory, actual claim registry and the two full headers | Freeze the contract and reject duplicate ownership before any source is created. |
| FJP1 | Differentiability of s_i and t_j; Mathlib product rule | For each j, the linear map Φ_j(a,ℓ) = (a t_j(x), a Dt_j(x) + ℓ.smulRight(t_j(x))) takes each scalar generator jet to the actual product jet. The scalar joint span puts its whole range inside the product-jet span. |
| FJP2 | Finite κ and the vector-value span | Finite synthesis T : (κ → ℝ) →ₗ F is onto. Derive finite dimensionality of F and obtain a continuous linear right inverse R of T. |
| FJP3 | Φ_j, T and the same R | For arbitrary (v,D), take a = R(v), D₀ = D − Σ_j a_j Dt_j(x), and ℓ_j = pr_j ∘ R ∘ D₀. The sum of Φ_j(a_j,ℓ_j) equals (v,D). This yields the single public span theorem. |
| FJP4 | The public span theorem and finite ι × κ | Finite linear synthesis selects one c. Actual finite-sum and constant-scalar derivative rules identify its two coordinates with u(x) and fderiv u(x), proving the anonymous application. |

The movement term a_j Dt_j(x) is retained. No step replaces the product's actual derivative with a prescribed formal jet. For the concrete real family s₀=1, s₁(y)=y, t(y)=1+y at zero, the required coefficients are (v,d−v). Separate spanning of the two scalar projections is insufficient: the single scalar jet (1,1) spans only a line. Without finiteness controls, constant vector fields times affine scalar functions in an infinite-dimensional Hilbert space only synthesize finite-rank derivatives and miss the identity. These are mathematical boundary checks, not additional Lean test declarations or counterexamples to the manuscript.

## Reuse, fixed revisions and interfaces

The producer is planned as a module with exactly these two public imports:

```text
Mathlib.Analysis.Calculus.FDeriv.Mul
Mathlib.Topology.Algebra.Module.FiniteDimension
```

The observer ordinarily imports only the producer. The new module can use the existing library APIs through their actual public-import paths; it has no globalEmbedding or original-project theorem dependency. The prior-art and geometric input modules below are handoffs, not extra assumptions or imported axioms.

Mathlib is fixed at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Reuse includes `fderiv_fun_smul`, `DifferentiableAt.smul`, `ContinuousLinearMap.smulRightL`, `Submodule.map_span_le`, `Fintype.linearCombination`, `span_range_eq_top_iff_surjective_fintypeLinearCombination`, `FiniteDimensional.of_surjective`, `LinearMap.toContinuousLinearMap`, `ContinuousLinearMap.exists_rightInverse_of_surjective`, `ContinuousLinearMap.proj`, `fderiv_fun_sum` and `fderiv_fun_const_smul`. The inventory records 12 API-bearing source files, 22 referenced declarations and 31 distinct witnessed public-import edges. Root's wider snapshot reads all 33 files on those import paths.

The existing Coefficients and Incidence scalar-jet declarations, Stress's finite supported spanning sections, and Reference's height interface provide the original input-side comparison. The pinned GlobalEmbedding SphereEversion one-jet bundle file supplies prior art about jet extensions, without claiming this product-jet span. Its revision remains `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The current Lake configuration and manifest already connect the fixed dependencies; no setting or revision is changed.

The source snapshot contains 84 complete immutable source/control/coordination texts, totaling 1,048,027 UTF-8 bytes. It includes 25 newly published foreign Lean files since the last local baseline, including historical attempts inspected only for inventory and duplication, not treated as accepted dependency proofs. The 47 initial project objects remain identical in the newer main tree; three newly published B01 coordination/contract files were read separately. Mathlib's LICENSE was separately read at the same pin: Apache License 2.0, Git blob `8dada3edaf50dbc082c9a125058f25def75e625a`. The upstream SphereEversion file itself retains an Apache 2.0 copyright header. No new upstream code is copied into a producer.

## What was recovered and what is directly readable

The corrected reuse inventory is exactly 41,685 bytes, Git blob `a485b1a08176a3f917714ec44ed0186a1c166f8c`, SHA-256 `b675377d928a922d51785626f88b06d27e0bf467b8c7d8d7664a75b4bc200786`. Root reconstructed it from the actually retained complete initial JSON and the two actually recorded repaired header fields. Its full bytes matched all previously recorded checksums, and its immutable Git blob was reread literally. This is recovery of a known record, not a new disk observation.

The old 14,825-byte plan, blob `0cf3758d19c43ddeacc748b58033a9fd10ce5393`, was actually reviewed before the outage but is not claimed to have been newly reread from the offline filesystem or retrieved from GitHub. The directly readable contract source is the two complete headers in published `FirstJetProductsGeometricHandoff.md`, blob `94c17fca3011fac3400a27e5d05966e3e551a938`, at `65c851d461d8ae3329d489758d94cd5953f97e90`. This document repeats those headers exactly. Their hashes without a final newline are:

- Producer: 596 UTF-8 bytes; SHA-256 `3528928818e045af4fd32dff5eb32a0719d1f155bdffb0a7bd0a9dd7630d2441`.
- Anonymous application: 634 UTF-8 bytes; SHA-256 `edbc7d9804fd429bc2cf0550c60d249f718401975fb463a99fbfee4487f116a1`.

The recovered cache inventory reported 12/12 Mathlib, 2/9 project and 0/1 upstream objects present before the outage. These are historical observations. Current object availability and validity are unknown.

## Required recovery and actual verification

Before source creation or proof integration, recover the same executor, inspect the old queued T18 post-publication attempt without replacing it, synchronize the actual latest published sources and controls, preserve local unpublished work, and check that the frozen interfaces and claims remain applicable. Do not restart an unknown old attempt or create another team.

Root remains the only compiler and Git writer. Use the existing shared build lock and one Lean thread. Every attempt retains its candidate sources, runner, raw outputs, actual exit statuses and before/after input hashes. Stop an attempt at its first failed gate and preserve that failure. The intended minimum commands, after the files genuinely exist, are:

```text
lake build Mathlib.Analysis.Calculus.FDeriv.Mul Mathlib.Topology.Algebra.Module.FiniteDimension
lake env lean -j 1 -DwarningAsError=true -o .lake/build/lib/lean/CriticalEmbedding/NewBatch10/FirstJetProducts.olean CriticalEmbedding/NewBatch10/FirstJetProducts.lean
lake env lean -j 1 -DwarningAsError=true -o .lake/build/lib/lean/CriticalEmbedding/NewBatch10/FirstJetProductsChecks.olean CriticalEmbedding/NewBatch10/FirstJetProductsChecks.lean
lake build CriticalEmbedding.NewBatch10.FirstJetProductsChecks CriticalEmbedding
```

The producer prints axioms for its single public theorem. The observer uses `#check @CriticalEmbedding.NewBatch10.span_firstJets_of_smul` with complete printing and `#print axioms` for the same name. No successful result may contain `sorryAx`, a custom axiom, an unchecked assumption substituted for a proof, or a weakened header. Only actual standard Lean axiom dependencies are accepted. The anonymous application must elaborate under its exact full contract. Any later publication requires current-main expected-SHA non-force update, complete immutable readback and actual post-download verification.

A successful local gate would still not prove the manuscript's unconditional Theorem 1. The current public name count remains 98, and the latest historical joint native audit covers 96 names. The global theorem, actual geometric specialization and all T19 compiler gates remain open.
