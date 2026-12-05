# Independent review of the 37 bridge declarations

BridgeAll.lean publicly imports six producer modules. I enumerated the
public declarations in each source and compared their fully qualified names,
in source order, with both the 37 native queries in BridgeAxioms.lean and
the 37 entries in BRIDGE_AXIOM_TARGETS.json. All three lists agree exactly.
No name is duplicated. Every producer's current bytes agree with the
before-and-after SHA-256 values of its successful strict compilation.

| Producer | Public declarations | Successful strict receipt | Source SHA-256 |
|---|---:|---|---|
| HardyNormalization | 5 | n1-normalization-02 | d51bae77a631917c3cbb429e057134b169b075591f47a430c80fb2d48675bc26 |
| PolynomialHardy | 12 | n2-polynomial-02 | 45eec5b1c157f9cb1db3c5a94903ca22d499023ef5c7ccd80beca89e7d51af19 |
| PolynomialHardyTensor | 6 | n3-tensor-01 | 3918f1b466aaaf43a2fe51c471dbbf0bb62965bb443e6ddd1e32b324a873f27b |
| HomogeneousKoszul | 6 | k2b-homogeneous03 | 674f707eed9cbe3f958f41f722788ed7207c92d955a73361d0deb79458ab8da4 |
| DegreeCompletion | 6 | k3b-completion03 | a7a27dca047de0e8e6716154e5a2842f0f290c2996b1dfc0b8ab274a3a266e5e |
| SphereGaussianMoments | 2 | m1-gaussian-02 | 0f5a4add876e277b8276f7d25fec9e8c5d507f83ee65e55cd0e309451eace88d |

I parsed the native outputs in normalization-axioms01 (23 declarations),
k2b-axioms01 (6), k3b-axioms01 (6) and m1-axioms-01 (2), including
multi-line axiom lists. Each raw log matches its recorded SHA-256 and
each receipt records exit code zero. The resulting declarations are exactly
the 37 source names above. Each closure contains precisely
\(\texttt{propext}\), \(\texttt{Classical.choice}\) and
\(\texttt{Quot.sound}\). The six producer sources contain no admitted
proofs or new axioms. The normalization aggregate separately completed a
2571-job Lake build. The release coordinator records the combined
BridgeAll/BridgeAxioms build and exact-parent checks in their own receipts.

## Mathematical scope and boundaries

- **N1.** The factorial quotient has a strictly positive square root.
  On increasing one coordinate its multiplier is the actual positive
  \(\texttt{shiftWeight}\). At \(m=0\) the unique exponent has weight
  one and there is no coordinate to raise. At \(m=1\) every monomial
  normalization equals one.
- **N2.** The polynomial map sends coefficient \(c_a\) to \(d_a c_a\)
  in the full complex Hardy coefficient space. Nonzero weights preserve
  the support exactly. The exponent equivalence and degree formula agree
  with the finite coefficient indices. Each coordinate single has a
  monomial preimage with coefficient \(z/d_a\). Finite sums of these
  singles converge in \(\ell^2\) to every vector, giving dense range.
  The map is injective and it intertwines multiplication by \(X_j\) with
  the specified bounded shift \(S_j\). These statements allow zero
  variables and zero coefficients.
- **N3.** Tensoring this same map on the right by the actual exterior
  algebra preserves injectivity by flatness over \(\mathbb C\).
  \(\texttt{polynomialHardyTensor_delta}\) is an equality of linear maps
  on the entire algebraic polynomial tensor. Its target differential
  is the actual finite sum of \(S_j\) tensored with coordinate
  contraction. At \(m=0\) both differential sums are empty. Further
  analytic constructions are needed for a Hilbert differential and its
  adjoint.
- **K2b.** The homogeneous submodule is the span of actual
  monomial–blade tensors of total degree \(d\). Repeated exterior
  coordinates give zero. The polynomial homotopy preserves the span
  because differentiation removes one holomorphic degree when its term
  survives and creation adds one exterior degree. For every closed
  vector in that span with \(d>0\) the primitive is explicitly
  \(d^{-1}s x\), and belongs to the same span. Its construction uses
  the proved homotopy identity. For \(m=0\) every positive-degree span
  is zero. Degree zero never requires division by \(d\).
- **K3b.** The actual cutoff retains exactly the coefficients with
  \(|a|\le K\). It equals their finite sum of singles and equals the
  sum of the degree projections \(P_0,\ldots,P_K\) applied to the same
  vector. The cutoff sequence converges in norm on **each fixed vector**
  of the complete Hardy coefficient space. For \(m>0\) a unit single
  of degree \(K+1\) shows that the operator-norm distance to the
  identity is at least one at every \(K\). At \(m=0\) every cutoff is the
  identity. Total holomorphic-plus-exterior degree is a later step.
- **M1.** The two integrals use complex Lebesgue measure and its actual
  finite product. The product Gaussian uses \(\sum_i |x_i|^2\).
  Its value \(\pi^m\prod_i a_i!\) is strictly positive, which also gives
  integrability via \(\texttt{Integrable.of_integral_ne_zero}\).
  At \(m=0\) the empty product has integral one on the one-point product
  space. Normalization on the unit sphere requires positive dimension
  and belongs to M2.

These six modules establish the stated intermediate results of the fixed
manuscript. Sphere rotation invariance, the unitary to the sphere Hardy
space, the full Koszul harmonic kernel, its equivariant index and the
final embedding theorem remain further obligations.

## Independent readback of the combined gates

The exact parent \(\texttt{a2126358e256146e65a78694361cb055e4707511}\)
and continuation commit
\(\texttt{503412ca3a8185d22246ae2d2cffee9ab0a7abe5}\) differ by one
commit and 77 paths. An independent GitHub comparison returned exactly the
77 paths of continuation_publication_payload.json, all under
\(\texttt{CriticalEmbedding/NewBatch04/}\). Each payload file matches the
isolated snapshot byte for byte. Its Git blob hash matches the expected
entry. Across all 983 files listed by READBACK_CONTINUATION.json, I
recomputed SHA-256 and the Git blob hash with its length header. Every file
matches both recorded digests and the separate expected snapshot.
The additional PostContinuationAxioms.lean validation input is recorded
separately from those 983 published files.

I rehashed each raw log and all tracked source inputs for the following
four receipts. Each command exited zero. All before-and-after source hashes
match one another and the corresponding files in the recorded working
directory.

| Command receipt | Independently verified output |
|---|---|
| post-continuation-build | Exact isolated continuation snapshot, Lake build successful, 2685 jobs |
| post-continuation-axioms | 154 native queries in target order with no duplicates. HardyIndex has empty axiom closure. Every other closure is a subset of the three standard axioms. |
| bridge-build01 | Explicit Lake build of BridgeAll successful, 2937 jobs |
| bridge-axioms01 | Native output exactly matches all 37 target names in order. Every closure is exactly the three standard axioms. |

The four checks finished on 2026-12-05 between 18:31:28 and 18:31:44 UTC.
The post-publication checks concern the 154 declarations of the preceding
continuation snapshot. The 37-declaration combined gates concern the
third packet's local source. A subsequent publication requires its own
commit and readback evidence.
