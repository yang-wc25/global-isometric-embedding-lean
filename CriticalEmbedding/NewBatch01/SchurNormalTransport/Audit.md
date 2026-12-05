# Transport of legal normal directions to a new operator

The theorem compares two operators B and C with an invertible B-pivot at C. It uses the same permitted variations D in its hypothesis and conclusion. Its hypothesis concerns the derivative at C of the residual constructed with B as reference. Its conclusion concerns the true normal block for C, with source ker C and target orthogonal to the range of C. The two operators may be rectangular and have different ranks.

For a vector x in ker C, fix its projection to ker B. The B-coordinate graph applied to that fixed vector recovers x at C. Near C the image of the graph under the varying operator has zero B-range component and its remaining component is exactly the fixed-reference Schur residual applied to the projected vector. Differentiating this identity gives a term in the range of C, which disappears upon projection onto its orthogonal complement. Hence ambient variations with equal fixed-reference Schur derivatives at C have equal true C-normal values on every x. The unrestricted normal map supplies an ambient preimage of the requested value, and the stated surjectivity hypothesis supplies a permitted variation with the same fixed-reference derivative. This proves the claim for the original D.

The implication uses no zero-residual premise and allows a trivial kernel or cokernel. For example, when B is zero, C is the identity on the real line and D is zero, the C-normal target is trivial while the derivative of the B-residual along D misses nonzero scalars. Thus the reverse implication is unavailable in this generality. For the physical application, the high reference's actual legal transversality and a physically selected ordinary point in its persistence neighborhood remain separate requirements. This theorem alone supplies neither point nor legal transversality at the reference.

## Independent verification

The complete public header of 510 bytes matches the registered DAG. The exact source has SHA-256 `1e3f4ef82110e4211ee413cb29f09e6ad14b5b5276b0c04feed7b8f2ae890f2f`. The fresh prefix contained the four previously verified Upgrade artifacts, each with its pinned source Git blob, and started without the target object. The independent graph has five source entries including this target. The project theorem imports `Upgrade.RankQLegalSchurDerivative` directly and has no dependency on another B01 production module.

Lean 4.35.0 compiled the exact source in 5.000 seconds with warnings promoted to errors and produced an empty source log. The subsequent expanded exact-name query completed in 1.985 seconds. Both commands returned 0. The native type retained the finite dimension assumptions on S and W, the unrestricted normed parameter space X, the same D, the pivot condition and the fixed-reference derivative hypothesis. Its complete axiom list consists of `Classical.choice`, `Quot.sound` and `propext`.

The fresh object `be488d0126839f12b891f580b7f49cb840ad031b1f88468d280a66c40fd8142a` agrees with the first successful author build. The five original independent artifacts are in `Logs/independent/`. Their receipt has SHA-256 `1687c888c858eaf4c536044ba7d4954642d8edcc5bd50e50e045f89c33386d94` and the native query output has SHA-256 `8439d8a03c7895fcf1832d03d446d394f6ab5cc3639b79c15971481286c706c8`.



## Aggregate verification

The explicit Lake build completed 2,501 jobs in 17.118 seconds,
and the default build completed 2,608 jobs in 5.468 seconds.
The standalone strict query completed in 2.656 seconds and its raw
output has SHA-256 `8439d8a03c7895fcf1832d03d446d394f6ab5cc3639b79c15971481286c706c8`. All three commands returned exit code 0.
Every one of the 1 requested names appears once with the three standard
axioms in the standalone query. All 8 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
