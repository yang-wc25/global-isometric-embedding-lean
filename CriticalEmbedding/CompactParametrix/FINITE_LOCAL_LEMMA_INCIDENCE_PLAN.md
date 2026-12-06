# CP27 plan: local avoidance from independent coordinates and incidence counts

This plan precedes registration and implementation. The proposed producer is `CriticalEmbedding/CompactParametrix/FiniteLocalLemmaIncidence.lean`, with an independent reader at `CriticalEmbedding/CompactParametrix/FiniteLocalLemmaIncidenceChecks.lean`. The proposed public scope is one theorem and zero definitions.

The corollary derives **both** the dependency degree and the joint nonneighbor identity from the same family of finite supports. CP25 takes these two facts as inputs. For the manuscript each actual bad event uses at most four raw coordinates, and pinning any one coordinate limits the number of events that could contain it. This gives a concrete reason to combine these operations. The corollary would use CP25's proved bound. The project can also use the following construction directly if the original owner already has an explicit dependency graph. [Paper lines 2910–2927](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2910-L2927) · [CP25 source at 840273db](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/840273db0a38a5a8555462d01ed97ef893b70495/CriticalEmbedding/CompactParametrix/FiniteLocalLemmaExp.lean#L15)

## Proposed data and result

Work on one probability space `(Ω,mΩ,μ)`. A family `m : λ → MeasurableSpace Ω` of independent coordinate σ-algebras satisfies `∀ a, m a ≤ mΩ` and `ProbabilityTheory.iIndep m μ`. Let `S : Finset ι` be the measured events, `A : ι → Set Ω` their underlying sets, `L : ι → Finset λ` their raw supports and `H : λ → Finset ι` incidence lists. For naturals `k,c` and a real `p`, require the following.

- For each `i ∈ S`, the event `A i` is measurable in `⨆ a ∈ (L i : Set λ), m a`, with `μ.real (A i) ≤ p` and `(L i).card ≤ k`.
- Whenever `i ∈ S` and `a ∈ L i`, require `i ∈ H a` and `(H a).card ≤ c+1`. The lists may conservatively include events outside `S`.
- The numeric condition is `Real.exp 1 * p * (((k*c : ℕ) : ℝ) + 1) < 1`.

The conclusion is `Real.exp (-(S.card : ℝ) / (((k*c : ℕ) : ℝ) + 1)) ≤ μ.real (⋂ i ∈ S, (A i)ᶜ)`. No graph, separate nonneighbor probability test, preselected successful tuple, finite global coordinate type or independence between nonneighbors is an input. The case of empty supports is covered; an event measurable in the empty supremum lives in the trivial σ-algebra. If every used atom lies in only its own event, `c=0` is allowed.

Proposed public header in `CriticalEmbedding.CompactParametrix`, with `open MeasureTheory`. The two proposed source paths are specified above. This is the complete public type contract to freeze before registration.

~~~lean
theorem finite_local_lemma_avoidance_of_coordinate_incidence
    {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : κ → MeasurableSpace Ω) (hm : ∀ a, m a ≤ mΩ)
    (hind : ProbabilityTheory.iIndep m μ)
    (S : Finset ι) (A : ι → Set Ω) (L : ι → Finset κ) (H : κ → Finset ι)
    (k c : ℕ) (p : ℝ)
    (hA : ∀ i ∈ S, MeasurableSet[⨆ a ∈ (L i : Set κ), m a] (A i))
    (hL : ∀ i ∈ S, (L i).card ≤ k)
    (hH : ∀ i ∈ S, ∀ a ∈ L i, i ∈ H a ∧ (H a).card ≤ c + 1)
    (hsmall : ∀ i ∈ S, μ.real (A i) ≤ p)
    (hp : Real.exp 1 * p * (((k * c : ℕ) : ℝ) + 1) < 1) :
    Real.exp (-(S.card : ℝ) / (((k * c : ℕ) : ℝ) + 1)) ≤
      μ.real (⋂ i ∈ S, (A i)ᶜ)
~~~

## Exactly which proofs remain

1. Locally choose decidable equality and set `Γ i := (L i).biUnion (fun a => (H a).erase i)`. For every active atom, `i ∈ H a` gives the one-unit saving via `Finset.card_erase_of_mem`. Apply `Finset.card_biUnion_le_card_mul` to get `(Γ i).card ≤ (L i).card * c ≤ k*c`. This permits a conservative incidence list and counts an event sharing several coordinates only once. [Existing union bound](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Order/BigOperators/Group/Finset.lean#L303)
2. For `T ⊆ S` containing neither `i` nor any member of `Γ i`, set `U := T.biUnion L`. If an atom were in both `L i` and `U`, some `j ∈ T` would contain it, hence belong to the corresponding `H a`. Since `j ≠ i`, this would give `j ∈ Γ i`. This proof allows multiple events in `T` to share raw coordinates with one another.
3. In the block σ-algebra `⨆ a ∈ (U : Set λ), m a`, each complement for `j ∈ T` is measurable by support inclusion. `Finset.measurableSet_biInter` makes the single common avoidance set measurable there. Mathlib's `ProbabilityTheory.indep_iSup_of_disjoint` already supplies independence of the two block σ-algebras. Its `Indep.indepSet_of_measurableSet` and `IndepSet.measure_inter_eq_mul` give the joint probability identity. Apply `ENNReal.toReal` and use `ENNReal.toReal_mul`. The two CP25 inputs now hold for the very same `Γ`. [Independent joined σ-algebras](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Probability/Independence/Basic.lean#L510) · [Set form](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Probability/Independence/Basic.lean#L583)

The product-measure specialization is available directly. On heterogeneous `Measure.pi ν`, take each `m a` to be the comap along coordinate evaluation. `iIndepFun_pi` on the identity maps and `iIndepFun.iIndep` give the required family independence. The supported σ-algebra is definitionally `MeasureTheory.cylinderEvents`. If a probability bound was proved on a small coordinate tuple, `Measure.infinitePi_cylinder` and `Measure.infinitePi_eq_pi` identify it with that of the very same cylinder in the full finite product. No new lemma for a single disjoint pair of coordinate blocks, for product marginals, or for finite-union cardinalities is warranted. [Product coordinate independence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Probability/Independence/Basic.lean#L895) · [Cylinder-event definition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Constructions/Cylinders.lean#L404) · [Exact cylinder mass](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Probability/ProductMeasure.lean#L506)

## Consumer and boundary checks

Use two independent uniform `Fin 8` coordinates on the actual product law. Index three events by `Fin 3`, with `A₀ = {x | x₁ = 0}` and `A₁ = A₂ = {x | x₂ = 0}`. Each event has one coordinate as its support. Take `H₁ = {0}` and `H₂ = {1,2}`. Each event has mass 1/8, so k = c = 1 gives the strict numerical premise exp(1)/4 < 1. The derived graph has `Γ₀ = ∅`, `Γ₁ = {2}` and `Γ₂ = {1}`. For event zero, the two nonneighbors are identical events of mass 1/8, so they are correlated. The actual simultaneous avoidance probability is (7/8)² = 49/64, and the proposed theorem gives exp(−3/2) ≤ 49/64. The consumer should use this product law for both sides of the comparison.

If S is empty, both sides equal one under the law, including for negative p satisfying the displayed numeric premise. If k = 0, all active supports are empty and all constructed neighbor sets are empty. If c = 0, each incidence list for an active atom must contain its own event and have cardinality at most one. Erasing that event again gives empty neighbor sets. A check should retain an extra out-of-family label in an incidence list when c > 0, to exercise the permitted overestimate. The finite-union construction, measured block construction, application of CP25, and these independent consumers are the complete proposed dependency order.

## Duplication and ownership

The source survey covered pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` and the synchronized project. GlobalEmbedding's `Targets/FiniteParameterAvoidance.lean` proves geometric avoidance from smooth incidence rank and dimension. CP24/25 prove abstract avoidance once a dependency graph and the joint identity are given. None of these inspected public statements takes a two-sided support/incidence description to the quantitative joint avoidance estimate. Issue 1 had 506 comments at the refresh, through `7448117500`. The two additions after comment 504 cover B01's analytic Schur inverse and B05's Hom pullback coordinates. Original #8 retains the actual labels, measured events, local grid and tree counts including canceled labels, event probabilities, numerical exponents and one election for both widths. A specific Q02.05 application still needs those proofs. [Original Q02.05](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/840273db0a38a5a8555462d01ed97ef893b70495/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L73) · [Ownership baseline and joint-independence handoff](RAW_LABEL_LOCAL_LEMMA_AUDIT.md)

On the original operator branch, B03 already has one-sided range and kernel estimates, actual exterior parity projections, finite Euclidean tensor compactness and square-zero energy. Original #6 already provides complex Hilbert finite-rank approximation, the compact-parametrix Fredholm criterion, and compact perturbation/index composition; B04 provides the actual Hardy–Koszul and Toeplitz operators and their comparison data. The general compact-adjoint or positive-square compactness criterion could be mathematically interesting, but this audit found no remaining manuscript consumer for which it would replace an unpaid step. The four-corner index comparison still needs its actual actions and identifications, under the original owners. This candidate review creates no Lean source or registration. [Operator handoff and original owners](TOEPLITZ_INDEX_REUSE_HANDOFF.md)

## Implementation and verification boundary

Use the already published CP25 producer and pinned Mathlib Independence.Basic, including the independent-joined-sigma-algebra and finite-union cardinality interfaces. The production proof will not reproduce those theorems. The reader can use a two-coordinate finite product under the existing Basic and Measure.Pi imports; the optional infinite-product marginal discussion above is not a required import and must not trigger a new cold dependency merely for this finite example. The raw one-label Diophantine event groups countably many inequalities but still uses one coordinate; each separate preassigned nominal mixed-tree event uses at most four. Original #8 retains this physical event decomposition and its actual incidence estimates.

The original three direct agents retain proof, consumer/reuse, and independent-audit roles. Root alone compiles under the existing bounded shared lease. Archive every actual attempted source, command, exit and raw output, and print the exact public type and transitive axioms. Build the actual producer and reader with the ordinary project root; then publish only this node and its records under the existing CompactParametrix ownership, using the fresh main expected SHA with force false and full immutable readback. Both downloaded sources require an actual postpublication rebuild. No new agent, descendant, timer, branch, custom axiom, placeholder or public wrapper is authorized.
