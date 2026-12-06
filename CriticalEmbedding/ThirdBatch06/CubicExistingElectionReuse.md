# Actual survivor selection at TeX 1573 and 1610–1615

Review at target `808c645bc5e823720b2b890875630906ad3ab32d`, original SignedPencils tree `c7409a9de20a28eec5d719b98cccf977a4469588`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The eight target coefficient sources used below were read at the explicit commit and compared against their local Git-blob identities. No Lean command or remote write was made. The named published coefficient results belong to `CriticalEmbedding.Coefficients.Continuation`; they are inputs from an earlier stage, not new SignedPencils results.

## What already exists

There is a **field-polymorphic strict zero-label bound** for a full-spark coefficient matrix and a nonzero scalar test vector: `fewZeroRowsOfFullSpark`. Its counterpart `fullSparkVaryingRows` gives the complement count directly. This includes ℂ, regardless of the fact that the lemma's comment also mentions real applications. There is separately a selector for enough real nonzero mask values on a prescribed list, and existing real Gram-floor and real kernel-dual span producers. Finally Mathlib already selects an independent generating subfamily *among the nominated indices*.

What I did not find in the inspected implementations is an end-to-end producer taking the actual elected complex plane P, surjective restricted Schur map and nonzero projective witness Λ and returning the two inputs needed by `weightedReadings_rank_fibers`: an embedding of dim V₀ selected labels with independent restricted scores and nonzero **actual** witness weights. These flags should be produced at the same fixed mark, right pair, frozen row table and Λ. Its selection and chart geometry remain original P01.04.a/b duties. [Fixed paper](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1567-L1617) · [Original owner and substeps](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/808c645bc5e823720b2b890875630906ad3ab32d/CriticalEmbedding/SignedPencils/PROOF_BLUEPRINT.md#L274-L278)

## Calls and input matching

1. Write L(p)=(Q꜀(bₜ,p))꜀,ₜ, so vⱼ=L(βⱼ). From onto L and nonzero Λ choose one **nonzero scalar row functional** φ of Λ∘L. A vector zero Λvⱼ=0 forces φ(βⱼ)=0. Where the actual character representation βⱼ=Σₖ Tⱼₖ dₖ in P has been identified, with T the original full-spark p-column coefficient matrix over ℂ and dₖ spanning P, put zₖ=φ(dₖ). Then z≠0 and φ(βⱼ)=dotProduct(Tⱼ,z). Call `fewZeroRowsOfFullSpark T hT z hz`. Its zero-count bound carries over to the smaller set of vector zeros. The same argument with `fullSparkVaryingRows` gives a lower bound on the survivor count. This call does not require dim P=p: the dₖ are allowed to be dependent. A minor condition on raw T must not be asserted for a square minor made out of coordinates of the already projected βⱼ in a p−1 dimensional P. The fixed nonzero scaling of character covectors, if present, must be included in the coefficient/data comparison. `spanRowsOfDetNeZero` is field-polymorphic for a supplied matrix and family; `materialCharacterSpan` and `materialCharacterDualImage` identify actual differential rows over ℝ. Transport to the complex numerical data still has to be checked.
2. There is a shorter route when consuming precisely the paper's any-p-span premise at 1573. If at least p labels have Λvⱼ=0, `Function.Embedding.exists_of_card_le_finset` selects p actual labels among them. Their span is P but is contained in ker φ, contrary to φ≠0. This uses no matrix re-identification. In either route one must first derive L onto by restricting the actual Schur surjection to the two chosen independent right vectors. Neither the full-spark theorem nor the two physical CT examples prove this.
3. In that survivor list s use the original **real** mask function at the fixed real mark with `enoughNonzeroMasks s mask k d hbudget hloss`. The global loss bounds the mask-zero filter within s. Nonzero real mask is equivalent to nonzero after the scalar inclusion into ℂ. With k=⌈3.1n⌉ and the threshold arithmetic verified, use `Finset.exists_subset_card_eq` to choose exactly k survivors. For arbitrary field-valued masks, `Finset.card_filter_add_card_filter_not` gives the same count at the elementary combinatorial level. The actual mask budget and scalar versus vector zero-set comparison are real inputs, not consequences of a rank theorem.
4. The appropriate real source for **any nominated** size-k list is `compactAllMaskedListFloors`, then `maskedScoresSpanKernelDual` on that exact list. These require actual kernel detection, numerical loss/budget, positivity and, for the uniform version, continuity and compactness. `physicalActiveMaskedScoreFloor` instead selects labels by a nonzero material tangent derivative of the character at a particular tangent w. Its `activeLiftedLabels` is not the set simultaneously satisfying mask≠0 and Λvⱼ≠0; in particular it cannot replace step 3. `completedListFloorOfNamedGram`/`compactCompletedMaskedScores` complete a short list by extra rows and find the subspace where the extra rows vanish. This subspace is not, in general, the V₀ prescribed by the actual b, u and P.
5. Starting with the 1573 erasure span on the true held W, extend the real spanning functionals to the matching complexified W and identify their evaluations on its actual forms. Then restrict them to the actual complex V₀≤W using `V₀.dualRestrict_surjective` and `Submodule.map_span`; active masks are nonzero units and may be removed individually (the scalar must not reappear twice in the actual witness). V₀ may arise from complex u,b without itself descending from a real V₀. In this case the order is essential: complexify the *fixed real held W and its real scores* first, then restrict to this complex V₀. A real sum of squares lower bound is not a complex bilinear sum-of-squares lower bound.
6. To keep the **labels**, not just their values as dual vectors, take the surviving labels as a set t, v(j)=qⱼ restricted to V₀, and s=∅ in Mathlib `exists_linearIndepOn_extension` below. It gives b⊆t, independent v on b, with all surviving scores in span(v '' b). Hence this span is V₀*. The inclusion b↪J and `linearIndependent_iff_card_eq_finrank_span` give |b|=dim(V₀*)=dim V₀. This works with repeated score values and has no need for a new basis-extraction wrapper. Alternatively `Submodule.exists_finset_span_eq_linearIndepOn` selects a finite basis of *values* in a range; a preimage label must then be chosen for each such value. For the active i∈b, (Λvᵢ) has a nonzero coordinate (coordinate may vary with i), and mᵢ≠0. This supplies the two premises of the already published weighted-reading theorem on precisely those labels.

## Exact coefficient source headers

The first three are direct reusable numerical/selection APIs under their displayed input data. The last two show the real fixed-list floor-to-span route. In the final signature V is a finite-dimensional real inner-product space, F a real normed space; source-level context is reproduced where binders come from its section.


[PrimeMinorDetection.lean, line 17](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/808c645bc5e823720b2b890875630906ad3ab32d/CriticalEmbedding/Coefficients/Continuation/PrimeMinorDetection.lean#L17)

```lean
variable {J K : Type*} [Fintype J] {p : ℕ}
theorem fewZeroRowsOfFullSpark [Field K] [DecidableEq K] (A : Matrix J (Fin p) K)
    (hA : ∀ e : Fin p ↪ J, (A.submatrix e id).det ≠ 0)
    (v : Fin p → K) (hv : v ≠ 0) :
    (Finset.univ.filter fun i => dotProduct (A i) v = 0).card < p
```


[StrongPhysicalDetection.lean, line 17](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/808c645bc5e823720b2b890875630906ad3ab32d/CriticalEmbedding/Coefficients/Continuation/StrongPhysicalDetection.lean#L17)

```lean
theorem fullSparkVaryingRows {J K : Type*} [Fintype J] [Field K] [DecidableEq K] {p : ℕ}
    (A : Matrix J (Fin p) K) (hA : ∀ e : Fin p ↪ J, (A.submatrix e id).det ≠ 0)
    (v : Fin p → K) (hv : v ≠ 0) :
    Fintype.card J + 1 - p ≤ (Finset.univ.filter fun i => dotProduct (A i) v ≠ 0).card
```


[MaskedKernelFloor.lean, line 16](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/808c645bc5e823720b2b890875630906ad3ab32d/CriticalEmbedding/Coefficients/Continuation/MaskedKernelFloor.lean#L16)

```lean
theorem enoughNonzeroMasks {I : Type*} (s : Finset I) (mask : I → ℝ) (k d : ℕ)
    (hbudget : k + d ≤ s.card)
    (hloss : (s.filter fun i => mask i = 0).card ≤ d) :
    k ≤ (s.filter fun i => mask i ≠ 0).card
```


[AllMaskedListFloors.lean, line 34](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/808c645bc5e823720b2b890875630906ad3ab32d/CriticalEmbedding/Coefficients/Continuation/AllMaskedListFloors.lean#L34)

```lean
theorem compactAllMaskedListFloors {P E F I : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I] [DecidableEq I]
    (K : Set P) (hK : IsCompact K) (B : P → E →L[ℝ] F)
    (row : P → I → E →L[ℝ] ℝ) (mask : P → I → ℝ)
    (hB : ContinuousOn B K) (hrow : ∀ i, ContinuousOn (fun x => row x i) K)
    (hmask : ∀ i, ContinuousOn (fun x => mask x i) K)
    (k d m : ℕ) (hbudget : k + d ≤ m)
    (hloss : ∀ x ∈ K, (Finset.univ.filter fun i => mask x i = 0).card ≤ d)
    (hdetect : ∀ x ∈ K, ∀ v : E, B x v = 0 → v ≠ 0 →
      ∀ t : Finset I, t.card = k → ∃ i ∈ t, row x i v ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s : Finset I, s.card = m → ∀ x ∈ K,
      ∀ v : E, B x v = 0 →
        κ * ‖v‖ ^ 2 ≤ ∑ i ∈ s, (mask x i * row x i v) ^ 2
```


[PhysicalMaskedScores.lean, line 17](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/808c645bc5e823720b2b890875630906ad3ab32d/CriticalEmbedding/Coefficients/Continuation/PhysicalMaskedScores.lean#L17)

```lean
variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem maskedScoresSpanKernelDual {J : Type*} (B : V →L[ℝ] F) (row : J → V →L[ℝ] ℝ)
    (mask : J → ℝ) (active : Finset J) (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ v : V, B v = 0 → κ * ‖v‖ ^ 2 ≤ ∑ i ∈ active, (mask i * row i v) ^ 2) :
    Submodule.span ℝ (Set.range fun i : active =>
      ((mask i.val • row i.val).toLinearMap.domRestrict B.toLinearMap.ker)) = ⊤
```


## Pinned Mathlib extraction and concrete return path

For `v : ι → V` in a vector space over a division ring K, the exact indexed choice at the pin is:

```lean
theorem exists_linearIndepOn_extension {s t : Set ι} (hs : LinearIndepOn K v s) (hst : s ⊆ t) :
    ∃ b ⊆ t, s ⊆ b ∧ v '' t ⊆ span K (v '' b) ∧ LinearIndepOn K v b
```

See [indexed extraction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/LinearIndependent/Lemmas.lean#L775), [value extraction with exact cardinality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dimension/StrongRankCondition.lean#L625), [dual restriction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dual/Lemmas.lean#L500), [named real complete-list source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/808c645bc5e823720b2b890875630906ad3ab32d/CriticalEmbedding/Coefficients/Continuation/CompletedMaskedScores.lean#L16), and [different physical active-label definition](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/808c645bc5e823720b2b890875630906ad3ab32d/CriticalEmbedding/Coefficients/Continuation/PhysicalMaskedScores.lean#L46-L84).

The CT transpose criterion tests a given table and witness. The physical consumers compute F and its whole-P kernel, the correct weighted columns, and their active span. The CW theorem consumes `sel`, `hq`, `hw`. The missing integration step takes actual restricted Schur onto and nonzero Λ, identifies the scalar detector and the erasure input on the same complex held space, then selects labels from that witness's survivor set with the exact rank above. The earlier numerical, real detection and basis-selection theorems should each be called at their indicated types. No independent reimplementation or new public reservation is suggested.
