# T28.S1 mathematical and audit review

**Decision.** Approve the phase-one contract and plan as read. This review adds no Lean source or acceptance evidence.

| Frozen input | UTF-8 bytes | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| `schwartz-check-declaration.txt` | 648 | `50a43e0b569efae59f1736f55b26808f9bca95f1` | `c217ef1db180f5eb51883c40b83961c443422ebe18fe11c38524991cd162448b` |
| `MvPolynomialSchwartzCheckPlan.md` | 6454 | `804343eec58efe86413dc7e879c2ae5460268b38` | `1ca9e7052d41e391c1f81847f91650427bdd07fd0ef863e2059f0f15c8d314d5` |

## The function and both derivative terms

For the given fixed polynomial and coordinate maps, write $h(x)=P((z_i(x))_i)$. The existential quantifier selects one `SchwartzMap X ℂ` before both universal point quantifiers. Its pointwise identity at **every** point gives an equality of underlying functions by extensionality. This transports of the derivative of $hψ$ to the returned function at every $x$. Equality at a single point alone would not determine its derivative.

Each coordinate is a continuous real-linear map and has both temperate growth and real Fréchet derivative $z_i$ at every point. Constants, addition, and multiplication by a coordinate suffice for the growth certificate by `MvPolynomial.induction_on`. The existing `SchwartzMap.smulLeftCLM ℂ h ψ` yields the witness. Its `smulLeftCLM_apply_apply` theorem consumes that certificate and identifies the underlying scalar action with complex multiplication. The certificate matters because the definition uses a zero fallback. See pinned Mathlib `Analysis/Distribution/TemperateGrowth.lean:114,193,277,291`, `Algebra/MvPolynomial/Basic.lean:384`, and `Analysis/Distribution/SchwartzSpace/Basic.lean:729–741`.

With the polynomial factor first and the Schwartz function second, `HasFDerivAt.mul` returns $h(x)\,Dψ(x)+ψ(x)\,Dh(x)$ in that order. The source of each derivative is real. Its complex scalar acts on the value. The T28 header supplies $Dh(x)=\sum_i (\partial_i P)(z(x))\,z_i$, and `SchwartzMap.differentiableAt` gives the derivative of the same $ψ$ appearing in the value equation. No complex differentiability of the coordinate maps is needed. For example, complex conjugation is a permitted real-linear coordinate when $X=ℂ$. See `Analysis/Calculus/FDeriv/Linear.lean:57`, `Analysis/Calculus/FDeriv/Mul.lean:206–208`, and `Analysis/Distribution/SchwartzSpace/Basic.lean:123–126`.

The two stated instances on $X$ suffice for `SchwartzMap`, the multiplier, and both real derivatives. An empty finite index leaves a constant polynomial evaluation and the identically zero polynomial derivative sum. The derivative of the returned function is then the constant times $Dψ$. Temperate-growth certificates allow the polynomial bound and its exponent to depend on the derivative order and the data. For a fixed finite order cutoff one may take common bounds up to that cutoff. Uniform bounds across polynomials, coordinate scales, or the entire sequence of derivative orders are additional estimates. The given $ψ$ can be a previously constructed vacuum. Establishing its Schwartz membership or identifying physical row operators remains with its owner.

## Reproducible private audit

1. After body authorization, freeze the exact canonical consumer bytes and imported producer identity. Record byte counts and both hashes. The 648-byte header has one standalone declaration token `example` and ends with two LF bytes. Use its zero-based byte offset 145 and check the expected token and the complete unchanged header. Preserve the actual canonical source bytes following that token, including its full proof.
2. In a separate staging module, replace exactly those seven ASCII bytes with `private theorem t28S1SchwartzAudit`. Preserve all bytes before and after that one token. Append separate queries for the complete type and `#print axioms t28S1SchwartzAudit` in the same file and declaration scope, so private-name resolution uses the staged proof. Record the exact replacement offset, the before/after lengths and hashes, all query bytes and the proof suffix hash. Undo the one replacement and remove only the appended query bytes and require equality with the frozen canonical file byte for byte.
3. Keep the original anonymous source and staged audit source as independent strict inputs. Each must elaborate against the same pinned imports and accepted producer. Capture the actual declaration type with all implicit binders, both derivative terms and the single shared existential witness. Retain the raw axiom output and require only the allowed standard axioms. A query naming the imported T28 producer checks a different proof. Any proof-recovery output following a failed elaboration is excluded from acceptance. Retain the explicit canonical Lake consumer target result separately.
4. The staged private name stays outside the canonical declaration inventory. This phase-one review executed no native commands and changed no frozen input.
