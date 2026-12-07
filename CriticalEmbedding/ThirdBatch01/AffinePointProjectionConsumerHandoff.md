# A1 at the fixed nonzero cubic incidence

At the observed main `4b9c42699ed2865d54b6d3bda33b28c3c757e3df`, ThirdBatch06 has published the exact NI1 contract. Its DAG marks NI1 and its companion CT2, CT3 and CP2 contracts as `specified-uncompiled`. The pinned directory contains `CubicWitness.lean` and `FrozenWitness.lean`. Its 71 entries do not include the proposed canonical `CubicNonzeroIncidence.lean`, its reader `CubicNonzeroIncidenceChecks.lean`, `CubicTensor.lean` or `CubicPolynomial.lean`. Candidate snapshots in its verification directory have separate provenance. Issue #1 had 956 comments at this check, including NI1 registration 7464723785, its phase-one readback 7464821985 and the subsequent A1 registration 7467433583. A1 has a 4,160-byte local candidate. The A1 lock attempt ended busy with zero native commands. The following substitution describes the frozen contracts. [NI1 blueprint, Git blob afeeabd3](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b9c42699ed2865d54b6d3bda33b28c3c757e3df/CriticalEmbedding/ThirdBatch06/CubicNonzeroIncidenceBlueprint.md#L16-L29) · [ThirdBatch06 DAG](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b9c42699ed2865d54b6d3bda33b28c3c757e3df/CriticalEmbedding/ThirdBatch06/dag.json) · [NI1 ownership](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464723785) · [A1 phase one](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7467515795)

## Binder-by-binder substitution

Fix the NI1 basis `b : Module.Basis β ℂ S`, observation `F : S →ₗ[ℂ] Y`, scores `q : Jlab → Module.Dual ℂ S`, readings `e : Jlab → ν → Module.Dual ℂ Y`, mask `m : Jlab → ℂ`, and finite types `ρ, β, ν, Jlab`. Here `Jlab` denotes the label type called `J` in NI1. Write `U = ρ × β`, `V = ρ × (ρ × ν)`. In TeX 1605–1616, `ρ = Fin r` and `ν = Fin 2`. The coefficient field is ℂ, and the manuscript also uses the letter K for an elected subspace. [Fixed physical-data interpretation](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b9c42699ed2865d54b6d3bda33b28c3c757e3df/CriticalEmbedding/ThirdBatch06/CubicConsumerBoundaryAudit.md)

| A1 binder | Value from NI1 |
|---|---|
| `I`, `J`, `K` | `U`, `V`, `ℂ`. Product finiteness supplies both `[Finite]` instances. |
| `S : Set (PrimeSpectrum (MvPolynomial (I ⊕ J) K))` | `Z := PrimeSpectrum.zeroLocus (Set.range P) ∖ PrimeSpectrum.zeroLocus (Set.range Vvar)`, where `P := cubicWitnessPolynomial ρ b F q e m`, `Vvar i := MvPolynomial.X (Sum.inr i)`. |
| `hS : Topology.IsConstructible S` | First conjunct of `CriticalEmbedding.ThirdBatch06.cubicWitness_nonzero_incidence (ρ := ρ) b F q e m` with its displayed lets reduced. |
| `x : I → K` | For the supplied rows `A : ρ → S`, take `xA (a,k) := b.repr (A a) k`. For an arbitrary base tuple `x`, choose `A a := b.equivFun.symm (fun k => x (a,k))`. The equations `b.equivFun_apply` and `b.equivFun.apply_symm_apply` recover every coordinate. |
| `y : J → K` | `y : V → ℂ` gives `Λ : Matrix ρ (ρ × ν) ℂ := Function.curry y`. In the opposite direction use `Function.uncurry Λ`. `Function.uncurry_curry` and `Function.curry_uncurry` give the same ordered coordinates. |

Put `π := PrimeSpectrum.comap (MvPolynomial.rename (R := ℂ) (Sum.inl : U → U ⊕ V)).toRingHom`. A1 gives membership of `pointToPoint xA` in `π '' Z` iff some `y` occurs over exactly `xA`. With `Λ := Function.curry y`, the NI1 second conjunct can now be applied to the **same** `A, Λ`. The conclusion is

```text
pointToPoint xA ∈ π '' Z
  ↔ ∃ Λ : Matrix ρ (ρ × ν) ℂ, Λ ≠ 0 ∧
      ∀ j, frozenWeightedWitness F q (cubicWitnessWeights e m Λ) A j = 0.
```

By function extensionality, the last equations say that the complete output function is zero. The second conjunct of the published CT3 contract `CriticalEmbedding.ThirdBatch06.cubicWitness_kernel_finrank_and_span_iff F q e m A` then identifies this with `Submodule.span ℂ (Set.range (cubicOuterColumns F q e m A).col) ≠ ⊤` by classical negation. CT2 records ordinary transpose and the same row-first flattening; it is optional for this equivalence. Fixed-data NI1 does not require a chosen nonzero pivot. With empty witness index the off-zero incidence and the existential are both empty. [CT3 contract](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b9c42699ed2865d54b6d3bda33b28c3c757e3df/CriticalEmbedding/ThirdBatch06/CubicTensorBlueprint.md#L39-L56) · [Original incidence handoff, Git blob 96545015](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b9c42699ed2865d54b6d3bda33b28c3c757e3df/CriticalEmbedding/ThirdBatch06/CubicIncidencePivotHandoff.md) · [Mathlib basis coordinates](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Basis/Defs.lean#L222-L246) · [Lean curry/uncurry](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Init/Data/Function.lean#L30-L41)

## First remaining moving-data equality

At a given admissible numerical base `u` (including the mark's numerical entries, elected subspace, exact-corank direction and left-frame chart), let a chart of ordered independent right pairs parametrize pairs in the **actual** right kernel. Let `G` consist of the chart tuples `(u,pair)` for which the **same** masked physical column matrix has full span. Taking all charts, the geometric all-pairs-failure set at that base is the complement, relative to the admissible base, of the union of their images:

```text
BadAll = Base ∖ ⋃χ projectBase '' Goodχ.
```

Equivalently, for every admissible pair there exists a nonzero matrix Λ for that pair such that **every** label equation vanishes. The matrix may vary with the pair. Within each pair a single matrix serves every label. In the physical specialization with $Q_a=H(A_a)$ and right pair $(b_1,b_2)$, the equation at label $j$ is

$
\Psi_j=m_j\sum_{a,c,t}\Lambda_{a,(c,t)}\,Q_a(\beta_j,\beta_j)\,Q_c(b_t,\beta_j)=0.
$

These are ordinary complex bilinear readings. The mask factor makes the condition equivalent to vanishing of the unmasked expression for each label with $m_j\ne 0$.

This is an identity of numerical point sets once the charts cover every admissible pair and each `Goodχ` tests the actual matrix. To use it for algebraic projection, supply finite coordinate index types for the base and pair charts, polynomial equations and nonvanishing pivots for their domains, and an evaluation identity on each chart giving the actual square and linear readings with the same rows, independent right pair, labels and mask. In those entries the full-span condition is a finite union of nonvanishing maximal-minor tests. The consequent fixed-data NI1 instance permits an existential **failure** witness at a given pair. That witness quantifier ranges over Λ. The good-pair projection ranges over the pair itself. All-pairs failure implies failure of the pair selected by a frame pivot, enough for the stated upper-bound containment. Failure at that one pair does not imply all-pairs failure. The manuscript puts the closure of the direction locus in the elected fiber. [Manuscript, lines 1605–1617](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1605-L1617)

`PrimeSpectrum.isConstructible_comap_image` applies after a finite-presentation coordinate map and constructible chart set have been supplied. `Topology.IsConstructible.sdiff` handles the relative complement. These operations do not construct the finite-frame equations, prove the four-direction fiber bound, or establish real descent. Original SignedPencils P01.04.c owns the moving-pair projection and dimension count; P01.05.a owns specialization to qualifying numerical base data and real-defined descent after eliminating the complex witnesses. Original Coefficients C04.2 uses its **own** actual held form `Q ∈ Wc z` and restricted-image rank condition. Its `T.complexDim`, `T.fiber` and `T.realLocus` are recorded geometric requirements. The cubic fixed-pair Λ and the C04 held Q occupy different incidence spaces. Reusable named APIs and the absence of NI1's canonical producer leave no additional TB01 node to claim at this interface. [SignedPencils original leaves, lines 274–279](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b9c42699ed2865d54b6d3bda33b28c3c757e3df/CriticalEmbedding/SignedPencils/PROOF_BLUEPRINT.md#L274-L279) · [C04.2 and dimension tools](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b9c42699ed2865d54b6d3bda33b28c3c757e3df/CriticalEmbedding/Coefficients/BLUEPRINT.md#L122-L132) · [Geometric tool contracts](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b9c42699ed2865d54b6d3bda33b28c3c757e3df/CriticalEmbedding/Coefficients/BLUEPRINT.md#L188-L196) · [Pinned Chevalley theorem](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Spectrum/Prime/Chevalley.lean#L39-L42)

This handoff records a source-level composition and ownership review. No proof, declaration, import, claim, or native command was added.
