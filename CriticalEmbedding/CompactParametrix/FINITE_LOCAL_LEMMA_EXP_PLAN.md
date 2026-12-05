# CP25 plan for the strict exponential local-lemma criterion

The intended producer `CriticalEmbedding/CompactParametrix/FiniteLocalLemmaExp.lean` consumes the actual CP24 theorem on the original probability measure, with its tested producer SHA-256 `2c7de669fa62655fd1646cd25916c3643e1bf3413a5a8a287c20daa1ea450c85`. An independent reader is planned at `CriticalEmbedding/CompactParametrix/FiniteLocalLemmaExpChecks.lean`. This design specifies one public theorem and zero public definitions. Both planned sources were absent at preparation time. Registration and implementation are separate subsequent steps. [CP24 producer](FiniteLocalLemma.lean) · [CP24 mathematical review](FINITE_LOCAL_LEMMA_PROOF_REVIEW.md) · [Concrete manuscript criterion](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2916-L2927)

## Complete proposed public header

The sole public name is `CriticalEmbedding.CompactParametrix.finite_local_lemma_avoidance_of_exp_mul_lt_one`. With `open MeasureTheory` and namespace `CriticalEmbedding.CompactParametrix`, the proposed interface is

~~~lean
theorem finite_local_lemma_avoidance_of_exp_mul_lt_one
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset ι) (A : ι → Set Ω) (Γ : ι → Finset ι) (D : ℕ) (p : ℝ)
    (hA : ∀ i ∈ S, MeasurableSet (A i))
    (hdeg : ∀ i ∈ S, (Γ i).card ≤ D)
    (hsmall : ∀ i ∈ S, μ.real (A i) ≤ p)
    (hp : Real.exp 1 * p * ((D : ℝ) + 1) < 1)
    (hjoint : ∀ i ∈ S, ∀ T : Finset ι, T ⊆ S → i ∉ T →
      Disjoint (T : Set ι) (Γ i : Set ι) →
      μ.real (A i ∩ (⋂ j ∈ T, (A j)ᶜ)) =
        μ.real (A i) * μ.real (⋂ j ∈ T, (A j)ᶜ)) :
    Real.exp (-(S.card : ℝ) / ((D : ℝ) + 1)) ≤ μ.real (⋂ j ∈ S, (A j)ᶜ)
~~~

The scalar \(p\) is an upper bound on the actual marginals inside \(S\). Writing the assumption this way avoids choosing a largest member of an empty family. There is no premise on the sign of \(p\), no inhabitant of \(S\) and no global finiteness requirement on the index type. The independence equality is exactly the one required by CP24. The caller supplies it on the same \(\mu,A,\Gamma,S\) as the avoidance conclusion.

## Local calculations and one use of CP24

1. **Elect \(x\).** Write \(d=(D:\mathbb R)+1\), \(r=1/d\), \(x=1-\exp(-r)\). Since \(d\ge1\), \(r>0\), \(dr=1\), and \(0<\exp(-r)\le1\). Thus \(0\le x<1\). These inequalities and identities hold also at \(D=0\).
2. **Convert the strict bound on \(p\).** Rearranging \(e p d<1\) gives \(p<\exp(-1)\,r\), using only \(e=\exp(1)>0\) and \(d>0\). In particular, the rearrangement does not multiply or divide by \(p\).
3. **Pay the CP24 marginal threshold.** For every natural \(D\),
   \[
   \begin{aligned}
   x(1-x)^D
    &=\exp(-D r)-\exp(-(D+1)r)\\
    &=\exp(-1)\bigl(\exp(r)-1\bigr)\\
    &\ge \exp(-1)\,r .
   \end{aligned}
   \]
   Here \(-Dr=-1+r\). The power conversion is `Real.exp_nat_mul` and the final inequality is `Real.add_one_le_exp r` multiplied by the positive \(\exp(-1)\). Combine steps 2 and 3 with each `hsmall i hi`.
4. **Transfer the actual mass.** Apply `finite_local_lemma_avoidance` once with this \(x\) on the very same arguments, preserving `hA`, `hdeg` and `hjoint` verbatim. Its lower bound is
   \[
   (1-x)^{|S|}=\exp(-|S|r)=\exp(-|S|/d).
   \]
   This gives the displayed conclusion. The private work is scalar arithmetic and algebra of the real exponential. CP24 supplies the entire finite-event induction.

The intended new analytic dependency is `Mathlib.Analysis.Complex.Exponential` at Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. In that file `Real.exp_add`, `Real.exp_nat_mul` and `Real.exp_neg` give the identities. `Real.exp_pos` and `Real.exp_le_one_iff` give the required signs, while `Real.add_one_le_exp` supplies the single comparison. No numerical approximation to \(e\) enters the producer. [Exponential identities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Complex/Exponential.lean#L211-L244) · [Scalar comparison](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Complex/Exponential.lean#L633)

## Independent consumption and scope

With \(S=\varnothing\), both the mass of the avoidance event and its lower bound are one. Even \(p<0\) is admissible in this example, since the marginal hypothesis is vacuous. Taking \(D=0\) gives \(x=1-e^{-1}\), inside the CP24 interval. For a finite nonempty test with an actual dependency, take a uniform eight-point probability space, two identical singleton bad events, and let each vertex designate the other as its only neighbor. With \(D=1,\ p=1/8\), the criterion is \(e/4<1\). The genuine avoidance event has mass \(7/8\), while the claimed lower bound is \(e^{-1}\). A reader can establish the strict numerical premise using `Real.exp_one_lt_three`. This optional numerical import is confined to the reader.

To test point extraction, let \(H=\bigcap_{j\in S}A_j^c\) and apply CP25 to the actual measure and events. `Real.exp_pos` and transitivity yield \(0<\mu_{\mathbb R}(H)\). The existing `MeasureTheory.nonempty_of_measureReal_ne_zero` gives a point in \(H\), whose memberships imply that it avoids every \(A_j\) for \(j\in S\). A witness, a prior lower bound on \(H\), or a separate existence oracle is never an input. The reader must use the same joint-event premise as the producer. [From real mass to a point](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/Real.lean#L64-L71)

This is an abstract sufficient-condition estimate for a single finite family. Original #8 Q02.05 retains the actual bad events, labels, dependence count, parameter limit, support transfer and the two-width election. B07 retains the mixed-event probability bound. The proof does not require a success probability uniform in the small parameter. CP24's source, public header and previous release receipts are fixed dependencies. [Original Q02.05 boundary](../Correction/Phase1/PROOF_BLUEPRINT.md#L73)
