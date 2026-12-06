# CP26 plan for finite positive readings of a centered law

The intended producer is `CriticalEmbedding/CompactParametrix/PositiveMeanFiniteSupport.lean`, with an independent reader at `CriticalEmbedding/CompactParametrix/PositiveMeanFiniteSupportChecks.lean`. The proposed scope is one public theorem and zero public definitions. This plan precedes any registration or implementation. Its proof uses Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Its consumer is the existing finite positive spanning theorem at globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. [Ownership, integrability and previous work](POSITIVE_MEAN_FINITE_SUPPORT_SCOPE.md) · [Existing stability and weight solver](NORMALIZED_CUBATURE_REUSE_HANDOFF.md)

## Complete proposed public header

The proposed name is `CriticalEmbedding.CompactParametrix.exists_finset_positive_inner_of_integral_eq_zero`. In that namespace, with `open MeasureTheory`, the complete header is

~~~lean
theorem exists_finset_positive_inner_of_integral_eq_zero
    {Ω E : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    (b : Ω → E) (hb : Continuous b) (hint : Integrable b μ)
    (hmean : (∫ ω, b ω ∂μ) = 0)
    (hspan : Submodule.span ℝ (Set.range b) = ⊤) :
    ∃ s : Finset Ω, s.Nonempty ∧
      ∀ ξ : E, ξ ≠ 0 → ∃ ω ∈ s, 0 < inner ℝ ξ (b ω)
~~~

The returned indices are actual members of \(\Omega\), and the same finite set works for all directions. `Measure.IsOpenPosMeasure μ` means that each nonempty open subset has nonzero \(\mu\)-mass. The chosen positivity lemma accepts the topology and measurable space on \(\Omega\) independently, because continuity and integrability of the function are separate hypotheses. There is no source `BorelSpace`, `OpensMeasurableSpace` or compactness premise. Target completeness and properness follow by instance search from finite real dimension. Nonemptiness of \(\Omega\) follows from the probability law. These facts also apply when \(E\) has dimension zero. [Positive mass on open sets](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/OpenPos.lean#L35-L43) · [Finite-dimensional properness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Module/FiniteDimension.lean#L550-L560)

## Proof dependency order

1. **Get an actual nonzero scalar reading.** For \(\xi\ne0\), set \(L=\texttt{innerSL}\ \mathbb R\ \xi\). If \(L(b(\omega))=0\) for every \(\omega\), the range of \(b\) is contained in the kernel of the underlying linear map. `Submodule.span_le` and `hspan` imply \(\top\le\ker L\). Evaluating at \(\xi\) gives \(L(\xi)=\langle\xi,\xi\rangle=0\), contradicting `inner_self_eq_zero`. Hence \(L(b(\omega))\ne0\) at some actual point.
2. **Choose a positive reading.** If \(L(b(\omega))\le0\) everywhere, \(f(\omega)=-L(b(\omega))\) is a continuous, integrable, pointwise nonnegative real function that is nonzero at the point found above. `MeasureTheory.integral_pos_of_integrable_nonneg_nonzero` gives \(0<\int f\,d\mu\) under the supplied open-positive law. On the other hand `ContinuousLinearMap.integral_comp_comm` and `integral_neg` give \(\int f\,d\mu=-L(\int b\,d\mu)=0\). Apply `ContinuousLinearMap.integrable_comp` to `hint` for scalar integrability. All integrals use the original \(\mu\). [Scalar positivity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1269-L1276) · [Commutation with the Bochner integral](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean#L70-L72)
3. **Choose one finite sample set.** For each \(\omega\in\Omega\), \(U_\omega=\{\xi:0<\langle\xi,b(\omega)\rangle\}\) is open in \(E\). These sets cover the unit sphere by step 2. Apply `IsCompact.elim_finite_subcover` to `isCompact_sphere (0 : E) 1` and the cover indexed directly by \(\Omega\). The result is a finset \(s_0\) of points of \(\Omega\). For arbitrary \(\xi\ne0\), \(\|\xi\|^{-1}\xi\) has norm one. A positive reading for this vector yields a positive reading for \(\xi\) by `real_inner_smul_left` and positivity of the normalizing inverse. [Finite subcover on the original index type](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Compactness/Compact.lean#L208-L211)
4. **Ensure nonemptiness in every dimension.** Choose \(\omega_0\) using `MeasureTheory.nonempty_of_isProbabilityMeasure μ` and return \(s=\operatorname{insert}(\omega_0,s_0)\). All established strict readings persist under insertion. This also gives a genuine singleton if the sphere is empty and the subcover returns the empty finset. No `DecidableEq Ω` is exposed in the public header.

The intended direct Mathlib inputs are `Mathlib.Analysis.InnerProductSpace.Dual` and `Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap`. Private proof steps may use the existing scalar-sign and finite-cover APIs. Neither becomes a second public theorem.

## Independent consumption

The reader should query the exact public type and native axiom closure. A zero-dimensional target permits the constant-zero map and should produce a nonempty finset in the original sample space. A nontrivial test can use the two-point discrete probability space with equal masses and real outputs \(-1,1\). It has true open-positive mass, integrability, mean zero and full span. The conclusion tested at \(\xi=1,-1\) forces both signs to occur among the actual selected points. No strict positive reading or preselected finite family is an input to the producer.

For a direct downstream test, use the returned \(s\) as the index subtype, install its `Fintype` and use `s.Nonempty` for its `Nonempty` instance. Take \(v(i)=b(i)\). The final directional conclusion gives the exact hypothesis `∀ ξ ≠ 0, ∃ i, 0 < inner ℝ ξ (v i)` of `GlobalEmbedding.Paper.finite_positive_span_stable`. This theorem already pays for a common stability tolerance and the ball in the perturbed convex hull. Original #8's finite-dimensional polynomial model, genuine law, mass normalization, full row rank, smooth positive weights on strata and later sampling election remain its distinct concrete obligations. [Original Q02.02 scope](../Correction/Phase1/PROOF_BLUEPRINT.md#L70)
