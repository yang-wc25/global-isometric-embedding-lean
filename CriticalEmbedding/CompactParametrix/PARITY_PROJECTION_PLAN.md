# Parity projection identification: CP19 frozen leaf

Frozen before implementation on 2026-12-05 at 18:43:43 UTC, against main `99ded0ab9d605ecec736ac23e5939aa28d580608`. The 281-file comparison since the previous own source commit was complete, and all 71 nonhistorical source/document changes were copied only after exact Git-blob checks. All 273 Issue 1 comments then available were read, including B04's explicit preservation of CP14e–CP18 ownership. Claim: [Issue 1 comment 7443389655](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7443389655), verified by complete exact readback.

## Exact missing edge and reuse

CP18 identifies the original `P02.parityExteriorSpace` with a Euclidean blade-parity space and includes it in the actual full exterior Hilbert space. CP17 gives genuine orthogonal projections onto each original exterior degree. This leaf identifies the sum of those already defined degree projections with the actual orthogonal projection onto CP18's range.

Only one operator equality is new. Mathlib `Submodule.range_starProjection` and `Submodule.starProjection_eq_self_iff` already give the range and fixed-vector consequences, so they remain direct consumers rather than new duplicate theorems. No additional projection, norm, representation, trace, or Fredholm object is defined. Original window 6 retains the algebraic grading, parity/sign/trace and index calculations; B04 retains Hardy/total-degree projections and the completed Koszul harmonic argument.

## Frozen single public signature

Producer: `ExteriorParityProjection.lean`, owner reuse_bridge. It uses ordinary Lean module format to consume the unchanged original-window-6 legacy interface through CP18. Namespace: `CriticalEmbedding.CompactParametrix`.

```lean
theorem sum_exteriorHilbertDegreeProjection_parity_eq_starProjection
    (m : ℕ) (b : Bool) :
  let U := (exteriorParityInclusion m b).toLinearMap.range
  letI : CompleteSpace U := FiniteDimensional.complete ℂ U
  (∑ q ∈ ExteriorParityDegrees m b, exteriorHilbertDegreeProjection m q) =
    U.starProjection
```

The local completeness proof is derived from the actual finite-dimensional ambient space. It is part of the conclusion's construction, not a premise. The sum uses the same original filtered degree menu. Both Boolean parities and dimension zero are included.

The proof may use actual Euclidean basis vectors: CP17's coordinate law computes the finite sum, while extension by zero places a correct-parity basis vector in the actual range and makes the opposite-parity vector orthogonal to it. Reuse `Submodule.eq_starProjection_of_mem_orthogonal`, `starProjection_eq_self_iff`, or the corresponding zero criterion. Do not supply projection commutation, closedness, range equality or tensor completeness as an extra input.

## Dependencies and independent consumers

The sole node CP19 depends on CP17's degree-mask law, CP18's actual isometric inclusion and original degree filter, Mathlib extension-by-zero lemmas, and native orthogonal-projection characterization. At this freeze CP17 is awaiting the strict recheck after deprecation repairs, and CP18 is awaiting the real check after legacy-format alignment. No CP19 implementation or success is claimed.

Independent_audit owns `ExteriorParityProjectionChecks.lean`. It queries exactly the one public declaration, and consumes the existing Mathlib APIs to identify the actual range and fix vectors from the original parity representation via CP18. Include the dimension-zero odd-space boundary. These checks do not repackage generic projection consequences as new public declarations. Proof agent reviews the operator identity and same-object condition without editing another owner's file.

