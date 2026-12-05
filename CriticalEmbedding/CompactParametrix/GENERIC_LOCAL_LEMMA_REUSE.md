# Finite local lemma on a probability measure

The pinned Mathlib sources at `56a005855ea17e0b0958f73ec801ae140b0a1679`, the Lean sources of globalEmbedding at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` and the synchronized project sources yielded no declaration taking joint nonneighbor independence and a degree bound to positive simultaneous avoidance. The search included the probability/independence modules, finite combinatorics and variants of “Lovász”, “local lemma” and “dependency graph”. Mathlib's `kruskal_katona_lovasz_form` is a shadow bound for a set family. The project's geometric avoidance and donor-allocation lemmas have different hypotheses. This source map proposes an interface for the missing finite induction. Original #8 retains the physical raw labels, measurements of the bad events, graph degree and application at both widths. [Original Q02.05](../Correction/Phase1/PROOF_BLUEPRINT.md) · [Manuscript-specific audit](RAW_LABEL_LOCAL_LEMMA_AUDIT.md)

## Proposed statement

The following is a proposed proposition with `open MeasureTheory`. Each event has its actual measurable carrier in one probability space. Giving the bound for every finite `S` also covers finite univ when the caller has `[Fintype ι]`.

```lean
∀ {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  (E : ι → Set Ω) (Γ : ι → Finset ι) (D : ℕ) (p x : ℝ),
  (∀ i, MeasurableSet (E i)) →
  (∀ i, (Γ i).card ≤ D) →
  (∀ i, μ.real (E i) ≤ p) →
  0 ≤ x → x < 1 → p ≤ x * (1 - x) ^ D →
  let H := fun S : Finset ι => ⋂ j ∈ S, (E j)ᶜ
  (∀ (i : ι) (S : Finset ι), i ∉ S → Disjoint S (Γ i) →
    μ.real (E i ∩ H S) = μ.real (E i) * μ.real (H S)) →
  ∀ S : Finset ι, (1 - x) ^ S.card ≤ μ.real (H S)
```

For finite univ, `pow_pos (sub_pos.mpr hx) _` with `hx : x < 1` gives a positive lower bound. `MeasureTheory.measureReal_ne_zero_iff` and `MeasureTheory.nonempty_of_measure_ne_zero` turn positive mass into a point. The empty family has mass one. The displayed hypothesis handles \(D=0\) directly. For \(D\ge1\) the paper chooses \(x=1/(D+1)\). The real inequality `Real.add_one_le_exp (1 / D)` and `Real.exp_nat_mul` imply \((1+1/D)^D\le\exp(1)\) after casting \(D\) to \(\mathbb R\). Thus \(\exp(1)p(D+1)<1\) gives the displayed scalar hypothesis. No sample-space topology, uniform law or adjacency symmetry enters this abstraction.

## The probability and finset interfaces

| Use | Pinned declaration and actual input |
|---|---|
| Measure the common avoidance event | `Finset.measurableSet_biInter (S : Finset ι) (h : ∀ j ∈ S, MeasurableSet (f j)) : MeasurableSet (⋂ j ∈ S, f j)`. Use `f j = (E j)ᶜ` and `(hE j).compl`. Membership in `H S` is `∀ j ∈ S, ω ∉ E j` by `Set.mem_iInter₂`. |
| Remove one measurable event | `MeasureTheory.measureReal_inter_add_sdiff (ht : MeasurableSet t) (h : μ s ≠ ∞ := by finiteness) : μ.real (s ∩ t) + μ.real (s \ t) = μ.real s`. Apply with `s = H S` and `t = E j`. The set `H (insert j S)` equals `H S \ E j` by membership. When taking a direct difference of measures, `measureReal_sdiff` additionally needs `s₂ ⊆ s₁` and `MeasurableSet s₂`. |
| Monotonicity and normalization | `MeasureTheory.measureReal_mono (h : s₁ ⊆ s₂) (h₂ : μ s₂ ≠ ∞ := by finiteness)` gives the real inequality in the same direction. `measureReal_nonneg` gives nonnegativity and `probReal_univ` gives `μ.real Set.univ = 1`. A probability measure supplies the finiteness premises. |
| Recurse over strict conditioning subsets | `Finset.strongInductionOn (S : Finset ι) : (∀ S, (∀ T ⊂ S, P T) → P S) → P S`. `Finset.erase_ssubset hj` gives `S.erase j ⊂ S` for `hj : j ∈ S`. `Finset.sdiff_union_inter S G` and `Finset.disjoint_sdiff_inter S G` give the disjoint partition `S \ G`, `S ∩ G`. |
| Multiply successive lower bounds | Over the reals `Finset.prod_le_prod₀` takes `∀ j ∈ S, 0 ≤ f j` and `∀ j ∈ S, f j ≤ g j`. `Finset.prod_insert` peels a fresh index, `Finset.prod_const` gives the power with exponent `S.card`, and `Finset.prod_pos` takes strict positivity on `S`. For constant factors `pow_le_pow_of_le_one ha₀ ha₁ hmn` reads `a ^ n ≤ a ^ m` for `0 ≤ a`, `a ≤ 1`, `m ≤ n`. |

[Measurable finite intersections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean#L149) · [Real measures](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/Real.lean#L237) · [Strong induction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Finset/Card.lean#L869) · [Products of nonnegative reals](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Order/BigOperators/GroupWithZero/Finset.lean#L38)

## Supplying joint independence from coordinate supports

For a finite type of coordinate labels \(\lambda\), give each component its own measurable space and probability law \(\nu_k\). `ProbabilityTheory.iIndepFun_pi` takes `∀ k, AEMeasurable (X k) (ν k)` and gives independence of `fun k ω ↦ X k (ω k)` under `Measure.pi ν`. Taking identity maps produces the full raw coordinate family. With measurable coordinate maps, `iIndepFun.indepFun_finset S T hST hind hmeas` gives `IndepFun` of the two restricted tuple maps for `Disjoint S T`.

Suppose \(E_i\) is the preimage of a measurable test on the tuple restricted to \(L_i\). For a finite set \(R\) of nonneighbors put \(T=R.\mathrm{biUnion}(L)\). `Finset.disjoint_biUnion_right` proves \(L_i\) disjoint from \(T\) given disjointness with every \(L_j\), \(j\in R\). Pull each complement test back along the coordinate restriction from \(T\) to \(L_j\) and take the finite intersection on the common \(T\)-space. These restrictions are measurable by `measurable_pi_iff.2` and `measurable_pi_apply`. `IndepFun.measure_inter_preimage_eq_mul` applies to the test on \(L_i\) and this single measurable test on \(T\). Apply `congrArg ENNReal.toReal` and simplify by `MeasureTheory.measureReal_def` and `ENNReal.toReal_mul` to obtain the proposed real equality. If the consumer already has `IndepSet (E i) (H R) μ`, `ProbabilityTheory.indepSet_iff_measure_inter_eq_mul` takes measurability of those two sets and gives the same extended-real equality under `[IsZeroOrProbabilityMeasure μ]`. Nonneighbors may share coordinates with one another. Pairwise independence tests between their individual events and \(E_i\) do not imply this joint identity. [Independent blocks and product laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Probability/Independence/Basic.lean#L794) · [Measurability of coordinate tuples](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean#L579)

## Suggested induction

Maintain \(\mu_{\mathbb R}(E_i\cap H_S)\le x\,\mu_{\mathbb R}(H_S)\) for every \(i\notin S\). For \(G=\Gamma_i\), put \(R=S\setminus G\) and \(N=S\cap G\). Induct over \(U\subseteq N\) to compare \(H_{R\cup U}\) to \(H_R\). When adding a fresh \(j\in N\), the preceding \(R\cup U\) is a strict subset of \(S\), because it omits \(j\). The outer induction hypothesis and `measureReal_inter_add_sdiff` give one factor of \(1-x\). Therefore the comparison needed at \(U=N\) is \((1-x)^{|N|}\mu_{\mathbb R}(H_R)\le\mu_{\mathbb R}(H_S)\). An empty \(N\) uses only the base case. In the numerator use \(H_S\subseteq H_R\) and the whole-block equality, followed by \(\mu_{\mathbb R}(E_i)\le p\) and \(|N|\le D\). This closes the proposed invariant by multiplication of nonnegative real quantities. A final finset induction adds one excluded event at a time to obtain the stated lower bound from \(\mu_{\mathbb R}(H_\varnothing)=1\). None of these steps requires division by the probability of a conditioning event. The generic induction described here has not been compiled or established as a Lean theorem.
