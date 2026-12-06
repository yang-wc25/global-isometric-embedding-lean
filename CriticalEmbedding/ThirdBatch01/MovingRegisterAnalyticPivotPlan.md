# Moving-register fixed-pivot analytic chart

Frozen stage-one plan for TeX 1322–1335, registered in Issue #1 comment 7461458261. The header below has no proof body and has not been run through Lean. Its mathematics is unchanged from the independently reviewed 9263-byte intake draft (SHA-256 cb7282ca534e37764cf6ecd7f0f4f4f7c701d6dbb8d27c2bae55e7efe3b5d09a). The production path is CriticalEmbedding/ThirdBatch01/MovingRegisterAnalyticPivot.lean; independent consumers use AnalyticPivotChecks.lean in this same directory. Implementation begins after immutable publication readback.

## Ownership and checked inputs

At main `7793831c64ea1a9e96f47eb5c00ccff357395841`, tree `42667ee2abf3439ffb554c9891d4f6a3f758baf7` returned 12,558 entries with `truncated=false`. All 660 Issue #1 comments through `7461272086` were read. The 1,392-path original source inventory is now complete. The previous 1,331 verified source paths are supplemented by 61 formerly unavailable exact blobs, individually fetched at this immutable commit and independently verified from their raw UTF-8 bytes against their Git blob SHA-1. The new tree preserves all 1,392 paths and adds 61 Lean-file paths under the same filter. Of these, 21 are canonical modules and 40 are capitalized Verification snapshots. All 21 canonical blobs were read and independently verified. The only two additional distinct archive revisions were also read and verified. No matching joint symmetric-register change of variables appeared in the inspected sources or ledger.

The subsequent main `2079beb53a14c2823de97c61bfa8e3a45544fe77` has full tree `7cdcabad69406f02601be2187eda6d60000e2b7b` with 12,625 entries and `truncated=false`. Its delta has 67 changed leaves and 12 canonical Lean files. All 12 UTF-8 bodies agree with the pinned Git blob IDs. The two newly published H1/H2 declarations on Gram normals at a fixed form are in HomogeneousFrame.lean (`4d008e159d8d62c6d36d33a61efbe97fb890c7a1`), and the other production declarations concern mixed-row Gram jets. The six intervening Issue entries through `7461383125` leave the proposed register change of variables unclaimed.

The original Coefficients owner reserved C04.2.raw, T.rankCharts, T.fiber and T.realLocus. See Coefficients/dependencies.json, blob `739f96ce96a7678fe37e931b88f0dfaca5ebc1f1`, nodes C04.2.raw and C04.2.actual. ThirdBatch04.H3, Issue `7461192653`, differentiates a real Gram equation in a moving sample frame with the underlying form fixed. The present proposal is fiberwise linear in the variable symmetric form and allows the basic register itself to move. All rank-stratum construction and dimension accounting remain with the existing owners.

## Single proposed public statement in `MovingRegisterAnalyticPivot.lean`

The following fixes M, N and the index embeddings for an entire pivot chart. The forward map and its readouts are defined and analytic for every jointly varying pair (A,Q). The displayed source and target delimit the two inverse laws. The inverse formula and its analyticity hold on V. The first coordinate of the form is fixed throughout the chart. The rank test uses the original matrix.

```lean
open Matrix Set
open scoped Matrix.Norms.Frobenius

theorem registerRestrictionAnalyticPivotChart {𝕜 M N : Type*} [RCLike 𝕜]
    [Fintype M] [Fintype N] [DecidableEq M] {r : ℕ}
    (i : Fin r ↪ M) (j : Fin r ↪ N) :
    let Aspace := Matrix M N 𝕜
    let S := selfAdjointMatricesSubmodule (1 : Matrix M M 𝕜)
    let T := selfAdjointMatricesSubmodule (1 : Matrix (Fin r) (Fin r) 𝕜)
    let E := (1 : Matrix M M 𝕜).submatrix (Equiv.refl M) i
    let Z := LinearMap.ker ((registerFormPullback E).domRestrict S)
    let C := fun A : Aspace => A.submatrix id j
    let L := fun A : Aspace => (A.submatrix i j)⁻¹ * E.transpose
    let U := {x : Aspace × S | (x.1.submatrix i j).det ≠ 0}
    let V := {w : Aspace × Z × T | (w.1.submatrix i j).det ≠ 0}
    ∃ e : OpenPartialHomeomorph (Aspace × S) (Aspace × Z × T),
      e.source = U ∧ e.target = V ∧
      AnalyticOnNhd 𝕜 e Set.univ ∧ AnalyticOnNhd 𝕜 e.symm V ∧
      (∀ x : Aspace × S,
        (e x).1 = x.1 ∧
        ((e x).2.1.val : Matrix M M 𝕜) =
          x.2.val - registerFormPullback E.transpose (registerFormPullback E x.2.val) ∧
        (e x).2.2.val = registerFormPullback (C x.1) x.2.val) ∧
      (∀ w ∈ V,
        (e.symm w).1 = w.1 ∧
        (e.symm w).2.val = w.2.1.val.val +
          registerFormPullback (L w.1)
            (w.2.2.val - registerFormPullback (C w.1) w.2.1.val.val)) ∧
      ∀ k : ℕ, e '' {x : Aspace × S | x ∈ U ∧ x.1.rank = r ∧
        (registerFormPullback x.1 x.2.val).rank ≤ k} =
        {w : Aspace × Z × T | w ∈ V ∧ w.1.rank = r ∧ w.2.2.val.rank ≤ k}
```

The chosen `OpenPartialHomeomorph` type includes both inverse laws for these same maps over exactly U and V, via `e.left_inv` and `e.right_inv`. The forward formula fixes the actual A on all inputs, including singular pivots. Both inverse laws and the displayed inverse formula apply on the pivot chart. Only the rank-test identity requires rank A=r. At r=0 both the selected form and its pivot are empty, Z is the whole form space, and the rank-equivalence condition restricts the original A to zero. Full row-rank pivots make Z trivial if r=card M. The expressions use ordinary transpose over ℂ.

## Proof graph and exact existing interfaces

1. With E the standard named inclusion and P=EᵀC, let p_U(Q)=UᵀQU and J(D)=EDEᵀ. `Matrix.one_submatrix_mul`, `Matrix.mul_submatrix_one` and `Matrix.submatrix_one_embedding` give EᵀE=1 and EᵀC=A[i,j]. Use `Matrix.nonsing_inv_mul` and `Matrix.mul_nonsing_inv` for L=P⁻¹Eᵀ. The fixed old P04 `leftInverse_on_pivot` (SymmetricInterpolation.lean:60, blob `0a824b4e9bfa6044887cf92cf278cd562acdf861`) is exactly LC=1 in the specialization 𝕜=ℂ. Its general one-line Mathlib proof works for either scalar field.
2. On the pivot open, p_C ∘ p_L=id and p_L(D)=J((P⁻¹)ᵀDP⁻¹). With ρQ=Q−J(p_E Q) we have ρJ=0, ρQ∈Z and ρz=z for z∈Z. Finally p_C(JD)=PᵀDP, hence p_L(p_C(JD))=JD. These identities prove both inverse laws for Φ(A,Q)=(A,ρQ,p_C Q) and Ψ(A,z,D)=(A,z+p_L(D−p_C z)). They hold over every field. The analytic header specializes to ℝ/ℂ.
3. Old `NewBatch01.Continuation.analyticAt_pivotGraph` (RankStratumChart.lean:69–83) already uses `Matrix.nonsing_inv_eq_ringInverse`, `analyticOnNhd_inverse`, Frobenius matrix norm and `ContinuousLinearMap.analyticAt_bilinear` on `Matrix.mulLinearMap`. Its public statement specializes to ℝ and old rectangular Schur chart. For fixed symmetric subspaces use `S.subtypeL`, `ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional`, its `leftInverse` and `leftInverse_leftInverse` to pass ambient analyticity into S/T/Z. No varying basis of ker(p_A) is needed. The open sets follow from matrix-det continuity and continuous fixed submatrix projection. Original `isOpen_rectangularPivot` and `contDiffOn_rectangularNormal` are for a regrouped real block tuple and cannot be applied directly to this complex domain. `Matrix.add_mul_mul_inv_eq_sub` and `Matrix.det_one_add_mul_comm` already supply the optional conjugation/Woodbury alternative. This candidate does not need a public Woodbury lemma.
4. On rank A=r take `registerRestrictionAtPivot A i j hpiv hRank.le`; its R2 rank identity computes the last conjunct after applying the two exhibited inverse formulas. The old R4 gives product coordinates with Z_A for each A; its fiber equivalence lacks the joint regularity needed for this family. Since the explicit maps use polynomial entries and only powers of det(P) in denominators, a later algebraic consumer can clear the given denominator. `AnalyticOnNhd` alone is not a theorem about constructible dimension or real descent.
5. On the original real basic-array branch, `CriticalEmbedding.ThirdBatch03.rectangularLossTwo_projection_null` (RectangularLossTwo.lean:60, blob `ef9c6038307c5734a49997c9518f43359d863a0b`) already covers every named pivot and every rank at least two below the column count. For the map read from the genuine raw jets, the remaining premises are smoothness on the host, surjectivity in the true parameter directions at bad points, and hostDim<(n−r)(p−r) on all admissible r. The worst r=p−2 yields 2(n−p+2). This supplies the first rank claim in TeX 1322–1325 once the actual spray is connected.
6. `nullOfCountableLowerDimensionalChartCover` (Coefficients/Continuation/NullChartProjection.lean:34) consumes actual real differentiable parameter charts covering the projected bad set with dimension < the parameter dimension. `ancillaryIncidenceProjectionNull` (AncillaryIncidenceNull.lean:18) separately needs a genuine smooth real defining equation, exact derivative kernel, vertical codimension and a parameter lift keeping ancillary data fixed. `compactPrincipalMinorMargin` (CompactPrincipalMinorMargin.lean:16) is downstream of a uniform fixed-order rank hypothesis across both possible ranks. Applying these consumers from this local analytic chart by itself would omit the symmetric low-rank stratification, projective witness, independent ordinary-square costs for every deletion, host/mark costs and complex projection/real-locus descent. The original C04 owner should supply those geometry and incidence steps. Independent elections for individual A are insufficient.

The most direct handoff is a single fixed-pivot geometric theorem appended to the R1–R5 chain if the parent elects to register it. A dimension-subtraction restatement of R5 supplies none of these missing data.
