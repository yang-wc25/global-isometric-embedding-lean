# CP24 finite local lemma plan

The proposed producer is `CriticalEmbedding/CompactParametrix/FiniteLocalLemma.lean`. The proposed independent reader is `CriticalEmbedding/CompactParametrix/FiniteLocalLemmaChecks.lean`. This plan fixes one public theorem and zero public definitions. Its scope was checked against project `746db21536118418e2227da96600942a32145377`, the 482 Issue 1 comments through `7447392471`, and the pinned Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. At preparation time neither planned Lean file existed. The scope review, the original application, and the previously published import ledger retain their existing meaning. [Scope and issue evidence](GENERIC_LOCAL_LEMMA_SCOPE.md) · [Original Q02.05 interface](../Correction/Phase1/PROOF_BLUEPRINT.md#L73)

## Complete public header

The sole public name is `CriticalEmbedding.CompactParametrix.finite_local_lemma_avoidance`. The source uses `open MeasureTheory` and namespace `CriticalEmbedding.CompactParametrix`. The header is

~~~lean
theorem finite_local_lemma_avoidance
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset ι) (A : ι → Set Ω) (Γ : ι → Finset ι) (D : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (hx1 : x < 1)
    (hA : ∀ i ∈ S, MeasurableSet (A i))
    (hdeg : ∀ i ∈ S, (Γ i).card ≤ D)
    (hsmall : ∀ i ∈ S, μ.real (A i) ≤ x * (1 - x) ^ D)
    (hjoint : ∀ i ∈ S, ∀ T : Finset ι, T ⊆ S → i ∉ T →
      Disjoint (T : Set ι) (Γ i : Set ι) →
      μ.real (A i ∩ (⋂ j ∈ T, (A j)ᶜ)) =
        μ.real (A i) * μ.real (⋂ j ∈ T, (A j)ᶜ)) :
    (1 - x) ^ S.card ≤ μ.real (⋂ j ∈ S, (A j)ᶜ)
~~~

The index type may be infinite. All hypotheses that quantify over individual bad events are restricted to the displayed \(S\). The classical decisions needed to split finite sets reside inside the proof. The same probability measure \(\mu\) appears in each marginal, the joint-event identity and the output. Edges may be designated using the actual joint support graph, with no extra public graph structure. Joint factorization must hold for every permitted \(T\), including one containing several mutually dependent nonneighbors. The conclusion then yields an actual avoiding sample: its real measure lower bound is strictly positive because \(1-x>0\), and the empty subset of \(\Omega\) has measure zero.

## Dependency order inside the proof

Write \(H(T)=\bigcap_{j\in T} A_j^c\), \(q(T)=\mu_{\mathbb R}(H(T))\), and \(a=1-x\). These are local notations or private helpers. We have \(0<a\le1\).

1. **Set and measure identities.** \(H(\varnothing)=\Omega\), \(R\subseteq T\Rightarrow H(T)\subseteq H(R)\), and \(H(T\cup\{i\})=H(T)\setminus A_i\). For \(i\in S\), measurable \(A_i\) gives
   \[
   \mu_{\mathbb R}(H(T)\cap A_i)+q(T\cup\{i\})=q(T).
   \]
   Use `measureReal_inter_add_sdiff₀` and `measureReal_mono` under the supplied probability instance. Measurability of a finite avoidance set, when needed, follows from `Finset.measurableSet_biInter`. Also \(q(\varnothing)=1\) and \(0\le q(T)\).
2. **Finite multiplication of insertion bounds.** For \(R\subseteq T\), inserting the elements of \(T\setminus R\) into \(R\) gives \(a^{|T\setminus R|}q(R)\le q(T)\) if each required intermediate insertion has the bound \(a q(U)\le q(U\cup\{j\})\). This implication is proved by finite induction on the increment, using `pow_succ` and monotonicity of multiplication by \(a\). For nonempty increments every \(U\) used is a proper subset of \(T\), since at least its next \(j\in T\) is missing. The empty increment needs only \(a^0=1\). This implication may be implemented privately and reused in the next two steps. It is an internal consequence of the one-step bounds, never a public premise.
3. **Strong induction for one insertion.** For all \(T\subseteq S\) prove \(a q(T)\le q(T\cup\{i\})\) for every \(i\in S\setminus T\), by strong induction on \(T\). Put \(N=T\cap\Gamma(i)\), \(R=T\setminus\Gamma(i)\), \(b=|N|\). Then \(T\setminus R=N\), \(R\subseteq S\), \(i\notin R\), \(R\cap\Gamma(i)=\varnothing\), and \(b\le|\Gamma(i)|\le D\). Applying step 2 to the induction hypotheses on proper subsets of \(T\) gives \(a^b q(R)\le q(T)\). If \(N\) is empty this is simply equality with \(q(R)\). Monotonicity and `hjoint` at \(R\) give
   \[
     \mu_{\mathbb R}(A_i\cap H(T))
       \le \mu_{\mathbb R}(A_i)\,q(R)
       \le x\,a^D q(R)
       \le x\,a^b q(R)
       \le x\,q(T).
   \]
   The power comparison uses \(0\le a\le1\), \(b\le D\), for example `pow_le_pow_of_le_one`. The last multiplication only needs \(x\ge0\). Substitution in the additive identity of step 1 proves the insertion bound for \(T\). Every invocation of strong induction in this chain is on a smaller finite set.
4. **Terminal bound.** Apply the completed insertion bounds to \(R=\varnothing,T=S\), giving \(a^{|S|}q(\varnothing)\le q(S)\). Use the actual probability normalization from step 1. The proof uses finite products and additive splitting of real measures. It never divides by \(x\), \(q(R)\) or any avoidance probability.

The intended Mathlib imports are `Mathlib.MeasureTheory.Measure.Real` and the finite-set cardinal induction API as needed. The proof uses local classical reasoning, finite induction, and ordered-ring arithmetic. It needs no new independence axiom or probability model. [Finite-set strong induction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Finset/Card.lean#L852-L883) · [Measure decomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/Real.lean#L183-L190)

## Checks and application boundary

The independent reader belongs to the existing audit agent. It should query the single exact public name and its transitive axioms, and test actual measures and measurable events. With \(S=\varnothing\) the theorem gives \(1\le1\) for an arbitrary ambient label type. For \(D=0\) every designated neighborhood on \(S\) is empty and the smallness hypothesis reduces to \(\mu_{\mathbb R}(A_i)\le x\). At \(x=0\) all these events have mass zero and the bound gives full avoidance mass \(1\). A concrete neighbor test may use the uniform law on four points, two events equal to one singleton, each vertex designating the other as its only neighbor, \(D=1\) and \(x=1/2\). The marginal bound is then exact, joint factorization for permissible nonneighbor sets reduces to the empty set, and the actual avoidance mass is \(3/4\). For a multi-event nonneighbor test, verify `hjoint` from the actual product or direct finite counts. The reader must not assume the output inequality or an avoidance oracle.

For the paper's strict \(ep(D+1)<1\) with \(D\ge1\), the established scalar bound permits \(x=1/(D+1)\). Responsibility for the actual sample space, law, countable Diophantine exclusions, joint raw-label independence, geometric degree and probability bounds, exponent limit, and one common selected tuple at both widths stays with original #8 Q02.05. B07 retains its mixed-event bound. No change is proposed to `PublishedChecks.lean` or earlier release receipts. The planned module requires its own native strict check, independent consumer check and axiom inspection after registration and implementation. [Concrete Q02.05 handoff](RAW_LABEL_LOCAL_LEMMA_AUDIT.md)
