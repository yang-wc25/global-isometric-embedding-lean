# AH41 reference consumer, implementation candidate 01

The complete anonymous example in `ReferenceConsumer.lean` implements supplemental claim 7462560929. The registered statement was published in commit `53776d536f3f47b5194761ee45647e5593457ac9`. This candidate has not been compiled. Its only proposed canonical module is `CriticalEmbedding.NewBatch01.OpenFamilySublevel.ReferenceConsumer`.

## Source identity

| Text | UTF-8 bytes | Git blob | SHA-256 |
|---|---:|---|---|
| Published header file, including context and namespace end | 4994 | `7d5be49c9d39933809400f9c24bcc8c5f9823b94` | `0a9f0146b445a0ab389bff71da00fb5592f7fc1ba342b89998813972dfe20e11` |
| Anonymous declaration head, including terminal LF | 4031 | `2fe815f8f3d5b87d4d71e53d9f0a76b1d0e0c22a` | `c6643ec4c01ebd636a83f7e3624551452a02ba0b524ae5001aa172390fc75c29` |
| Complete candidate, 130 LF | 7452 | `13369d1756cb87ecb47b072999d15916028fb7c3` | `fa024218423b0691fd59328457871c588d9936b49b66ff932697fa57fe42d0bd` |

Removal of the one inserted proof block reproduces all 4994 original header-file bytes. The 4031-byte head occurs exactly once in the candidate. A literal source check found one anonymous example, one occurrence of each of the three producer call names, no additional declarations and no placeholder proofs or custom axioms.

## Proof and evidence boundary

1. A single call to AH19 supplies the original residual and readout identities plus the family, its radius, its material guard, the Gram-unit and true kernel relations, and the original estimate for every compact subfamily. The proof forwards these witnesses and that estimate directly. Its local `K`, `ξ` and `ν` use the defining expressions of the frozen statement.
2. On `O′=V₀×W`, the singleton guard follows from `p₀∈V₀` and `K⊆W`. The two components of `V₀⊆U∩P` give the required restrictions of `ψ` and of the Gram data, respectively. The compact ball uses AH19's reference-slice analyticity and the nonzero germ of the same physical readout.
3. With the chosen Haar measure now fixed, one call to AH41 produces `V′,C₀,ε,N`. The returned material neighborhood is `Vμ=V′∩V₀`. The inclusion in `V′` restricts the unit estimate to `Vμ`, and the inclusion in `V₀` retains all original chart, unit and kernel identities. With `b,M>0` supplied afterward, one call to AH40 takes exactly `e,ν,μ,Vμ,K,C₀,ε,N` and that restricted unit estimate.

Native verification must determine whether Lean elaborates the AH19 nested existential and let-valued result, the product-set coercions in the restricted regularity proofs, the definitionally identical Gram normalization in the typed AH41 result, and the inferred type of the restricted unit bound. No compiler, Lake or remote operations were run as part of this implementation. No existing AH40/AH41 source or validation gate was edited. Publication or native acceptance of this new example requires subsequent coordinator verification.
