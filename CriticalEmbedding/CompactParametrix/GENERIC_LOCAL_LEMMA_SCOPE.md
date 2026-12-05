# Proposed scope for a general finite local lemma

**Scope review only.** At the checked issue checkpoint, original Correction #8 owns the concrete election of one good tuple at both widths. I found no separate registration of the abstract probability inequality below. It can therefore be proposed as one incoming mathematical dependency. This document records a candidate signature and proof design. It makes no claim, freezes no public source, and adds no Lean production file.

## Records checked

The shared coordination file assigns the Correction path and TeX 2508–3291 to window 8 at lines 12 and 16. The main graph assigns Q02, primary waves and simultaneous sites, to that window at line 39. Original #8's first Issue 1 claim expressly covers finite primary transport, positive cubature and simultaneous two-width site selection in its own path. The Q02.05 row at line 73 of its detailed blueprint gives the planned conclusion `one_sample_both_widths` and instructs its producer to apply the finite local lemma. The corresponding record at lines 875–897 of `dependencies.json` includes the paper-specific laws, tree count and exponent conditions and marks the interface `proposed_not_integrated`. These records identify an actual consumer and distinguish its geometric output from a theorem about arbitrary events. [Coordination](../../COORDINATION.md) · [Shared graph](../../DEPENDENCY_GRAPH.md) · [Original #8 claim](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7415639454) · [Q02.05 row](../Correction/Phase1/PROOF_BLUEPRINT.md#L73) · [Detailed dependency](../Correction/Phase1/dependencies.json#L875)

I checked the complete 482-comment Issue 1 response through comment `7447392471` for local-lemma names, Q02.05, nonneighbor/joint-event formulations and the relevant Corrections and B07 claims. B07's mixed-power plan explicitly places the local lemma and full sample independence outside its scope at lines 76–80. B03's earlier Issue entry `7447222371` describes read-only local-lemma review. The repository search found the existing raw-label audit and independent review. A name/text search of the pinned Mathlib and old export found block-independence inputs and no matching general LLL implementation. This is evidence for the stated checkpoint, subject to a fresh ownership check before any future registration. I compared the local coordination, root graph, #8 blueprint, #8 dependency record and B07 plan against the full file blobs at `746db21536118418e2227da96600942a32145377`. [B07 scope](../NewBatch07/Sublevel/MIXED_POWER_BLUEPRINT.md#L76) · [Earlier B03 scope](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7447222371) · [Last issue record checked](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7447392471) · [Raw-label audit](RAW_LABEL_LOCAL_LEMMA_AUDIT.md)

## One proposed public inequality

Let \(S\) be a finite set in an arbitrary index type \(\iota\). On a probability space \((\Omega,\mu)\), let \(A_i\) be actual measurable events for \(i\in S\), with finite designated neighborhoods \(\Gamma(i)\). Define \(H_T=\bigcap_{j\in T}A_j^c\) for notation only, including \(H_\varnothing=\Omega\). A candidate public statement in Lean notation is

~~~lean
theorem finite_local_lemma_avoidance
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset ι) (A : ι → Set Ω) (Γ : ι → Finset ι) (D : ℕ) (x : ℝ)
    (hx : 0 < x) (hx1 : x < 1)
    (hA : ∀ i ∈ S, MeasurableSet (A i))
    (hdeg : ∀ i ∈ S, (Γ i).card ≤ D)
    (hsmall : ∀ i ∈ S, μ.real (A i) ≤ x * (1 - x) ^ D)
    (hjoint : ∀ i ∈ S, ∀ T : Finset ι, T ⊆ S → i ∉ T →
      Disjoint (T : Set ι) (Γ i : Set ι) →
      μ.real (A i ∩ (⋂ j ∈ T, (A j)ᶜ)) =
        μ.real (A i) * μ.real (⋂ j ∈ T, (A j)ᶜ)) :
    (1 - x) ^ S.card ≤ μ.real (⋂ j ∈ S, (A j)ᶜ)
~~~

The disjointness test uses the underlying sets of the two finsets. The statement needs neither a finite type of all possible labels nor a global decidable-equality assumption. Restrict neighborhoods to \(S\) when counting the actual graph. Symmetry and irreflexivity need no separate hypotheses. The only dependency premise is the measurable-event factorization requested for each particular nonneighbor block. The caller can establish it from the independence of actual raw coordinates. It cannot substitute pairwise independence between bad events. Positivity of \(1-x\) makes the conclusion strictly positive, so \(H_S\) is nonempty and any of its points avoids every \(A_i\) in \(S\). One public inequality therefore suffices for the consumer.

## A proof without division by a possibly zero probability

Write \(q(T)=\mu_{\mathbb R}(H_T)\), where \(\mu_{\mathbb R}=\texttt{μ.real}\). Use strong induction on \(|T|\), for \(T\subseteq S,\ i\in S\setminus T\), to prove the insertion inequality
\[
 q(T\cup\{i\})\ \ge\ (1-x)q(T).
\]
Decompose \(T=R\sqcup N\), where \(N=T\cap\Gamma(i)\) and \(R=T\setminus\Gamma(i)\), and put \(b=|N|\le D\). Since \(H_T\subseteq H_R\), monotonicity and the actual factorization give
\[
 \mu_{\mathbb R}(A_i\cap H_T)\le\mu_{\mathbb R}(A_i)q(R)
 \le x(1-x)^D q(R).
\]
Enumerate \(N\). Append its elements to \(R\) one at a time, invoking the insertion inequality only on prefixes with strictly fewer than \(|T|\) elements. This gives \(q(T)\ge(1-x)^bq(R)\). For \(N=\varnothing\) this is the identity \(q(T)=q(R)\) and uses no induction step. The same observation handles the initial size zero. Since \(0<1-x<1\) and \(b\le D\), the previous display is at most \(xq(T)\). Finally, \(H_T\) is the disjoint union of \(A_i\cap H_T\) and \(H_{T\cup\{i\}}\). Finite additivity of the probability measure proves the insertion inequality. Starting at \(q(\varnothing)=1\) and inserting the elements of \(S\) proves the claimed bound.

The direct measure inputs are `Finset.measurableSet_biInter`, `measureReal_mono` and `measureReal_inter_add_sdiff₀`, with the measurable event supplying its null-measurability premise and probability supplying finiteness. The existing product-law/block-independence API used to discharge `hjoint` in the manuscript is listed in the earlier audit. It belongs on the consumer side of this candidate theorem. [Measurable intersections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean#L148-L150) · [Real measure decomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/Real.lean#L183-L190)

For \(S=\varnothing\) the bound is \(1\le1\). For \(D=0\), \(h_{\rm small}\) becomes \(\mu_{\mathbb R}(A_i)\le x\) and every designation on \(S\) is empty. For a nonempty finite family of probabilities all strictly below one, choose any \(x\) strictly between their maximum and one, including when all are zero. For \(D\ge1\), the manuscript's scalar condition \(ep(D+1)<1\) specializes the public inequality with \(x=1/(D+1)\), since \((1+1/D)^D\le e\). No output lower bound uniform in \(h\) is needed. Original #8 retains construction of the two-width sample space and events, proof of the joint factorization from raw labels, exponent and degree estimates, transfer to the actual guards, and the full `one_sample_both_widths` conclusion. [Manuscript application, lines 2910–2927](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2910-L2927)
