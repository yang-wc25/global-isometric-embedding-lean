# Independent phase-one review of T8-E.J

Claim 7466433828 registers one scalar theorem, `CriticalEmbedding.ThirdBatch08.column_jet_numerator_eq_det_cube_mul`, and one anonymous consumer of the existing physical Gram theorem. This review concerns their frozen statements. [Issue registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7466433828)

| Bodyless file | UTF-8 bytes | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| ColumnJetNumerator.lean.txt | 567 | 7865c01ea498bf68c1dab63f37f4133de7fab419 | 3b4b21555ff7481f3bd1438756385012900f500bc17ccf00065730176a5ea87b |
| ColumnJetNumeratorChecks.lean.txt | 1118 | 6bbb5e06eed771dcb1cb17ae1377a27c407c49fe | f003b997b01c70510b3873c5b7752c7a91936910fbe1520abab014291a1c564d |

## Scalar proof and boundary cases

Write `c = δ(t)`, `b0 = b(t)` and `d0 = d(t)`. The joint ambient germ gives `B(t) = c*b0` and `D(t) = c^2*d0`. For s in that same germ set `a = δ(s)` and write Δ for the increment from t to s. Direct expansion gives

    d0*(a+c)*ΔB - b0*ΔD = d0*a*(a+c)*Δb - b0*a^2*Δd.

Divide by s−t on the punctured neighborhood. The four derivative assumptions give four real slope limits, and continuity gives a → c. The limit is `2*c*d0*B' - b0*D' = c^2*(2*d0*b' - b0*d')`. Multiplying by c and using the center identities gives the registered formula. This proof works for either sign of d0 and at d0 = 0. At c = 0 both transformed center values vanish. It requires no derivative of δ.

Continuity matters for the stated generality. At t = 0 take b(s) = s, B(s) = −s and d = D = 1. Set δ(0) = 1 and δ(s) = −1 elsewhere. Both frame identities hold everywhere and all four ordinary derivatives exist. The transformed numerator is −2, while the proposed right side is +2. At an endpoint of a sampling interval the registered `𝓝 t` and `HasDerivAt` still refer to the ambient real line.

## Physical consumer

1. Use the same matrix A(s) on X(s) and F(s). The germ in the head supplies invertibility of A(s) and positivity of the original real Gram determinant. Its value at t also gives det A(t) ≠ 0.
2. Apply `phaseRowGram_real_change_signed_ratio` at each point of that germ. Its first two equalities give precisely B(s) = δ(s)b(s) and D(s) = δ(s)²d(s) for the displayed matrix readings. Combine them on one neighborhood.
3. Apply the registered scalar theorem to that germ, continuity of det A at t, and the four given derivatives of those actual readings. Its conclusion is K = det(A(t))³ J.
4. Since det(A(t))³ is nonzero, the displayed identity yields K ≠ 0 exactly when J ≠ 0. The resulting consumer remains anonymous.

## Ownership and verification

The E head is a pointwise matrix identity. TB10.N01.C3 computes a spectral-ratio derivative from one physical table. TB10.N01.C2 bounds a pushforward law. The present scalar theorem relates two raw numerators, including at degenerate centers. Curves, phase matching, sampling laws and uniform lower bounds remain with their existing owners. [Fixed E head](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/85ba525578e17e87303da246165ca0b163053815/CriticalEmbedding/ThirdBatch08/Specifications/OrientedPhysicalGram.lean.txt) · [Fixed C3 head](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/85ba525578e17e87303da246165ca0b163053815/CriticalEmbedding/ThirdBatch10/interfaces/N01ColumnJet.lean.txt)

The target environment is Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Acceptance requires actual elaboration of the scalar theorem and its anonymous E consumer, the named theorem's real type and axiom output, and the planned explicit Lake targets. Phase one supplies statements and a mathematical review. The exact main theorem remains open.
