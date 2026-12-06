# Moving-frame column jets and the existing sampling interface

This is a source-level mathematical handoff to the existing TB10.N01.C3 owner. It introduces no Lean declaration, claim or native acceptance. The two interfaces below remain at their recorded proof/validation stages.

The fixed C3 anonymous head is 1,171 UTF-8 bytes, Git blob baef2f72ed9e0bf61c02b2f45846cf02fe38ccab. It differentiates the same physical weighted-column ratio using actual ambient derivatives of X and F, with the phase identities on a neighborhood. Its derivative is allowed to vanish. [C3 specification](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/85ba525578e17e87303da246165ca0b163053815/CriticalEmbedding/ThirdBatch10/interfaces/N01ColumnJet.lean.txt)

The fixed T8-E specification is 728 bytes, Git blob 388dce8f6364c4873dbf15b9006107ccc42ccac0. For the same real invertible two-column change A, it states the pointwise laws for the imaginary cross entry, real Gram determinant and signed ratio. Its candidate proof has not received a native or Lake acceptance. [E specification](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/85ba525578e17e87303da246165ca0b163053815/CriticalEmbedding/ThirdBatch08/Specifications/OrientedPhysicalGram.lean.txt)

## The same ambient parameter and the cubic law

Fix the transverse parameter and a point t in the ambient real line. Put b = Im(T01), d = Re(det T) > 0, and delta = det A != 0. Assume the two actual column families satisfy the same change of frame on a neighborhood of t. Consequently, on that neighborhood,

    b_tilde = delta * b,       d_tilde = delta^2 * d.

Primes in the following calculation are actual two-sided derivatives with respect to this same real parameter. When delta, b and d have these derivatives, the product rule gives

    b_tilde' = delta' * b + delta * b',
    d_tilde' = 2 * delta * delta' * d + delta^2 * d'.

Thus, for J = 2*d*b' - b*d',

    J_tilde
      = 2*delta^2*d*(delta'*b + delta*b')
          - delta*b*(2*delta*delta'*d + delta^2*d')
      = delta^3 * J.

The two terms involving delta' cancel exactly. The raw magnitude |J| is not invariant. Its nonvanishing is preserved at a nondegenerate change of frame.

There is a weaker sufficient route when both actual frames already supply the column derivatives required by C3. Their four scalar quantities b, d, b_tilde and d_tilde then have ambient derivatives. If delta is merely continuous and nonzero at t, it has a constant sign on some neighborhood of t. Positivity of d also persists there. With u = 2*b/sqrt(d), the same pointwise identities give

    u_tilde = sign(delta(t)) * u
    u' = J / (d*sqrt(d))
    d_tilde*sqrt(d_tilde) = |delta|^3 * d*sqrt(d).

Differentiating the neighborhood identity yields the same cubic law without a separate differentiability hypothesis on A or delta. Continuity of A alone does not produce the second frame's column derivatives: those derivatives must already be given in this route. To construct them from the first frame, ambient differentiability of the real matrix entries is a sufficient product-rule hypothesis.

Both frames must use the same H and the same actual column matching on the neighborhood. The identity H*(X*P) = (H*X)*P = F*P transports the matching algebraically; no derivative of H is needed for this step. Pointwise agreement only at t, agreement only on a closed interval, or agreement only almost everywhere cannot replace the ambient neighborhood used to transfer a derivative at a boundary point of the sampling interval.

## Quantitative input and orientation

The identity relevant to the normalized sampling variable is

    |J_tilde| / (d_tilde*sqrt(d_tilde)) = |J| / (d*sqrt(d)) = |u'|.

Choose constants 0 < d0 <= D, B0 >= 0 and gamma > 0 independently of whether the box is empty. Suppose on the same whole sampling box that d0 <= d <= D, |b| <= B0, and |J| >= gamma. Then the existing C2 interface can take

    U = 2*B0/sqrt(d0),       alpha = gamma/(D*sqrt(D)).

For every frame with the stated ambient comparisons and derivative data, |u_tilde| <= U and |u_tilde'| >= alpha. No global orientation choice or global lower bound on |det A| is needed for these normalized bounds. A lower bound on the unnormalized |J_tilde| itself would need the corresponding determinant control.

Write L = 1+U. The existing handoff gives both R(u) and its orientation-reversed value in [L^(-2), L^2], and the actual ratio slope floor alpha/L^3. On a negative-determinant neighborhood the final ratio is the reciprocal: its derivative is -R'/R^2, so its absolute derivative is generally not equal to that of R. The common lower bound follows through the normalized variable, rather than such an equality. [Existing range, derivative and cutoff derivation](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/85ba525578e17e87303da246165ca0b163053815/CriticalEmbedding/ThirdBatch08/N01_C2_QUANTITATIVE_REUSE.md)

For B and J1 the original physical caller still supplies the same dominated law Q, a jointly measurable representative, the whole-box ambient derivative hypothesis and the signs and quotient identity for the very same branches Q-almost everywhere. The sufficient cutoff 0 <= epsilon <= L^(-2) supplies J1's lower guard. These computations do not identify the two orientations' Diophantine failure events pointwise. A box-level almost-everywhere identity can transport the restricted pushforward law only after its actual model is fixed.

The original C3/physical owners retain the actual curves, selected longitudinal direction, nonzero numerator, persistence on a common box, finite-menu uniform constants and source law. C3's formula by itself supplies none of those positivity or selection inputs.
