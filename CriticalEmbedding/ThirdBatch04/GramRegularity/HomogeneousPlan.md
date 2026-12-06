# Homogeneous Gram equations on an independent frame

Phase-one extension of the existing coefficient graph, using only the already owned ThirdBatch04/GramRegularity path. These are proposed signatures and a proof graph; there are no proof bodies in this plan. Pinned manuscript lines 946–955, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The original coefficient blueprint labels lines 946–966 as C01.4, “Gram fiber and fees”. This independent-frame calculation is a sublemma of C01.4 used by the bounded-rank raw sampling in C02.1 at lines 970–1009. The two declarations below supply the differential on the independent rows and the isotropic dimension bound on the nondegenerate quotient.

Proposed isolated file `CriticalEmbedding/ThirdBatch04/GramRegularity/HomogeneousFrame.lean`, namespace `CriticalEmbedding.ThirdBatch04.GramRegularity`. Use `open scoped Matrix.Norms.Elementwise`. The field `K` can be `ℝ` or `ℂ`. For complex samples the derivative and all dimensions are taken over `ℂ`; all transposes are ordinary matrix transposes.

```lean
theorem gramFDeriv_range_of_fullRowRank {K : Type*} [RCLike K] {c r : ℕ}
    (Y : Matrix (Fin c) (Fin r) K) (D : Matrix (Fin r) (Fin r) K)
    (hD : D.IsSymm) (hfull : (Y * D).rank = c) :
    LinearMap.range (fderiv K (fun W : Matrix (Fin c) (Fin r) K =>
      W * D * W.transpose) Y).toLinearMap =
      selfAdjointMatricesSubmodule (1 : Matrix (Fin c) (Fin c) K)

theorem isotropicFrame_rank_and_normalRank {K : Type*} [RCLike K] {c r : ℕ}
    (Y : Matrix (Fin c) (Fin r) K) (D : Matrix (Fin r) (Fin r) K)
    (hD : D.IsSymm) (hdet : D.det ≠ 0) (hframe : Y.rank = c)
    (hzero : Y * D * Y.transpose = 0) :
    2 * c ≤ r ∧
      Module.finrank K (LinearMap.range (fderiv K
        (fun W : Matrix (Fin c) (Fin r) K => W * D * W.transpose)
        Y).toLinearMap) = c * (c + 1) / 2
```

| Node | Reused inputs | New conclusion |
|---|---|---|
| H1 | `Phase1Check.gramDifferential`, matrix right-inverse and full-rank lemmas, the diagonal calculus for a continuous bilinear map | Equality of the actual `K`-Fréchet derivative's image with the identity-form self-adjoint matrix submodule. The level value is unrestricted, so zero is allowed. |
| H2 | H1, `symmetricMatrix_finrank` (G4), `Matrix.rank_add_rank_le_card_of_mul_eq_zero`, invariance of rank under transpose and invertible right multiplication | The joint rank bound and exact normal rank at the same independent isotropic frame on the `r`-dimensional nondegenerate quotient. |

H1 uses `(Y * D).mulVec` surjective, read from `Matrix.mulVec_surjective_iff_rank_eq_card` followed by `Fintype.card_fin`. `Matrix.mulVec_surjective_iff_exists_right_inverse` supplies `R` satisfying `(Y * D) * R = 1`. The previously checked `gramDifferential (Y*D) R H …` lifts each symmetric target `H`. A private calculation over `K` differentiates the diagonal of the continuous `K`-bilinear map `(X,Z) ↦ X * D * Z.transpose`. `RCLike` provides the complete nontrivially normed field and `CharZero` used by finite-dimensional continuity and the factor one half.

H2 uses the exact orientation `Matrix.rank_mul_eq_left_of_det_ne_zero D Y hdet : (Y * D).rank = Y.rank`. Apply `Matrix.rank_add_rank_le_card_of_mul_eq_zero` to `(Y*D) * Y.transpose = 0`, yielding `(Y*D).rank + Y.transpose.rank ≤ Fintype.card (Fin r)`. With `Matrix.rank_transpose`, `Fintype.card_fin` and `hframe` this is `2*c ≤ r`. The normal rank uses H1 and G4 on the identical matrix `Y`. This approach includes empty dimensions and does not use a positive or Hermitian form.

Fixed Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`: `Mathlib/LinearAlgebra/Matrix/Rank.lean` lines 260–262, 567–570, 590–594, 618–625; `Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean` lines 329–337; `Mathlib/Analysis/RCLike/Basic.lean` lines 61–63 and 262–263; `Mathlib/Analysis/Calculus/FDeriv/Bilinear.lean` lines 120–125. The existing `symmetricMatrix_finrank` is over every field. The seven registered G1–G7 signatures remain valid independently. The separate G9 ancestor supplies a real marked projection for a nondegenerate affine level.

To combine the two terms at line 958, a subsequent producer must pass from the original rank-`r` formal matrix to its nondegenerate quotient in varying charts; select the independent rows of the rank-`c` sample and build the corresponding rank stratum; and verify the Gram normals on that stratum's tangent. The formal witness count, projection over planes, and transfer to fixed numerical fibers then need their own proofs. H2 alone does not assert the total codimension or a specialized exceptional-set estimate.

## Registration snapshot and ownership

Main `49a027ffa94a282ffe89fb7d72fb12d05785ea1e`, complete nontruncated tree `53cc5dee608c7cd3dc7dfd0c8e06f02ae67c40af` (12228 entries), and all 635 Issue 1 comments were rechecked before registration. No exact declaration or new path was found. The original C01.4 and C02.1 owners retain their modules and the rank-stratum/fee producers. This leaf only supplies the independent-frame differential and isotropic rank bound. The original seven affine signatures and G9 remain unchanged.

The proposed source `HomogeneousFrame.lean` imports the existing `Algebra.lean` and `Dimension.lean` and the pinned Mathlib bilinear/RCLike calculus. It has exactly the two public declarations above. The generic matrix bilinear calculation is private; H2 directly reuses H1 and G4. No package, public root, dependency version or other owner path changes are proposed.

The original three direct agents have independently inspected these assumptions and the reuse APIs. Their role reviews identify the required simultaneous Gram/Schur normal calculation for a later rank-stratum consumer; this plan does not assert that later calculation. After the plan is registered, published and read back, implementation must preserve these exact headers, pass strict native Lean, print both complete types and axioms, and pass an independent source rebuild plus explicit/default Lake gates.
