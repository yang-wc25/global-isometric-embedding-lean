# The fixed-data cubic equations and their nonzero-witness incidence

The common zero set alone needs no project declaration. Fix the basis `b`, the observation `F`, the score `q`, the right readings `e`, and the mask `m`. Write `P := cubicWitnessPolynomial ρ b F q e m`. For the pair `(A, Λ)` put `x := Sum.elim (fun ak : ρ × β => b.repr (A ak.1) ak.2) (Function.uncurry Λ)`. Then `x ∈ MvPolynomial.zeroLocus K (Ideal.span (Set.range P))` is equivalent to `∀ j, frozenWeightedWitness F q (cubicWitnessWeights e m Λ) A j = 0`. Use `MvPolynomial.zeroLocus_span`, reduce membership in `Set.range P`, change `aeval` to `eval` by `MvPolynomial.aeval_eq_eval`, and apply `eval_cubicWitnessPolynomial` at each label. This equivalence works with arbitrary `J`. Conversely every coordinate tuple `x` gives rows `fun a => b.equivFun.symm (fun s => x (Sum.inl (a, s)))` and witness `fun a k => x (Sum.inr (a, k))`. `Module.Basis.equivFun_apply` recovers the original tuple. [Nullstellensatz.lean, lines 95–102](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Nullstellensatz.lean#L95-L102) · [Eval.lean, line 587](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/MvPolynomial/Eval.lean#L587) · [Basis/Defs.lean, line 245](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Basis/Defs.lean#L245)

## Optional anonymous consumer

The additional consumer identifies a specific constructible subset of the prime spectrum whose field-valued points are precisely the actual pairs with a nonzero witness and all label readings zero. Its second zero locus removes every pair with zero witness. This yields a candidate for the fixed-right-pair incidence before projectivization in the four-direction argument. The finite label family in the header pays for the direct constructibility argument. The closed-cone equivalence above requires no finite label enumeration. [Fixed source, lines 1605–1617](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1605-L1617)

```lean
import CriticalEmbedding.ThirdBatch06.CubicPolynomial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet

namespace CriticalEmbedding.ThirdBatch06

example {K S Y ρ β ν J : Type*} [Field K]
    [AddCommGroup S] [Module K S] [AddCommGroup Y] [Module K Y]
    [Fintype ρ] [Fintype β] [Fintype ν] [Fintype J]
    (b : Module.Basis β K S) (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (e : J → ν → Module.Dual K Y) (m : J → K) :
    let P := cubicWitnessPolynomial ρ b F q e m
    let V : (ρ × (ρ × ν)) → MvPolynomial ((ρ × β) ⊕ (ρ × (ρ × ν))) K :=
      fun i => MvPolynomial.X (Sum.inr i)
    let Z := PrimeSpectrum.zeroLocus (Set.range P) \ PrimeSpectrum.zeroLocus (Set.range V)
    Topology.IsConstructible Z ∧
      ∀ (A : ρ → S) (Λ : Matrix ρ (ρ × ν) K),
        MvPolynomial.pointToPoint (k := K)
          (Sum.elim (fun ak : ρ × β => b.repr (A ak.1) ak.2) (Function.uncurry Λ)) ∈ Z ↔
          Λ ≠ 0 ∧ ∀ j, frozenWeightedWitness F q (cubicWitnessWeights e m Λ) A j = 0
```

## Source-level implementation route

1. Each of `Set.range P` and `Set.range V` is finite by `Set.finite_range`. For either family `s`, `PrimeSpectrum.isClosed_zeroLocus s` gives its closed spectral locus. `PrimeSpectrum.isRetrocompact_zeroLocus_compl` gives retrocompactness of the open complement. Combine these as in `PrimeSpectrum.ConstructibleSetData.isConstructible_toSet`, then use `Topology.isConstructible_compl` and `Topology.IsConstructible.sdiff`. The result is `Topology.IsConstructible Z` for the Zariski topology of `PrimeSpectrum (MvPolynomial _ K)`. [Prime/Topology.lean, lines 1126–1143](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L1126-L1143) · [ConstructibleSet.lean, lines 105–114](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Spectrum/Prime/ConstructibleSet.lean#L105-L114) · [Topology/Constructible.lean, lines 190–196](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Constructible.lean#L190-L196)
2. At `MvPolynomial.pointToPoint (k := K) x` the prime ideal is definitionally `MvPolynomial.vanishingIdeal K {x}`. `PrimeSpectrum.mem_zeroLocus` followed by `MvPolynomial.mem_vanishingIdeal_singleton_iff` identifies each generator condition with `aeval x p = 0`. For `P j` use the same CP evaluation above. For `V i` use `MvPolynomial.aeval_X` to get `Function.uncurry Λ i = 0`. These vanish for all `i` iff `Λ = 0` by matrix extensionality. This calculation yields both directions of membership. `pointToPoint_zeroLocus_le` by itself supplies only an inclusion. The construction allows empty index types, zero mask entries and zero polynomials. [Prime/Basic.lean, lines 137–146](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Spectrum/Prime/Basic.lean#L137-L146) · [Nullstellensatz.lean, lines 99–146](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Nullstellensatz.lean#L99-L146)
3. For a fixed `A`, the second conjunct of `cubicWitness_kernel_finrank_and_span_iff` identifies failure of the actual columns to span with existence of such a nonzero `Λ`, using function extensionality for the labelwise zeros. `cubicWitness_eq_transpose_mulVec` uses the ordinary transpose and `Function.uncurry Λ` throughout. Both results refer to the same data for every label. A spectral Chevalley application would additionally require a specified finite-presentation ring map and a comparison of its spectral image with field-valued witnesses in the intended parameter space. [Prime/Chevalley.lean, lines 37–43](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Spectrum/Prime/Chevalley.lean#L37-L43)

## Scope and prior work

The pointwise bridge works over a field, in particular over the source's complex scalars. The hypothesis on `b` supplies the chosen finite coordinates on `S`. `Y` has only its algebraic module structure. Original P01.04.c and P01.05 retain the moving right pairs and frames, projective parameter charge, projections, fiber strata, dimension and application to simultaneous real choices. Existing PJ handles normalization of a single nonzero witness. The spectral difference uses all nonzero witnesses before normalization.

The local three-batch source inventory (1,561 project Lean files) and the 21 local project source files available for this window have no matching `zeroLocus`, `vanishingIdeal`, `IsConstructible` or `pointToPoint` consumer. The locally reconciled 819 issue comments and the four full additions in the 833-comment recovery receipt contain no same-contract claim. Issue comments 7451611221 and 7461680243 reserve the moving incidence and record the fixed cubic-polynomial scope respectively. This is an unclaimed proposal based on pinned sources. Native runs for this note: 0.


## Registered successor

The preceding 7,466 bytes preserve the historical proposal verbatim. Its prior unclaimed status ended with Issue #1 comment 7464723785. The registered choice is the public NI1 theorem and independent reader in CubicNonzeroIncidenceBlueprint.md, with the same mathematical statement. No proof body or native result is added by this registration.
