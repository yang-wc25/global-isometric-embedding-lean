# Independent audit of multivariate polynomial substitution

The registered name is `CriticalEmbedding.NewBatch10.pderiv_bind₁`. For a commutative semiring $R$, finite source variable type $\sigma$, arbitrary target variable type $\tau$, substitution $f:\sigma\to R[\tau]$, target coordinate $k:\tau$, and $P\in R[\sigma]$, its conclusion is

$$
\partial_k(\operatorname{bind}_1(f,P))
=\sum_{j:\sigma} \partial_k(f_j)\,
             \operatorname{bind}_1(f,\partial_j P).
$$

Both uses of substitution act by the same algebra homomorphism. The derivative outside the left side and the first factor in each summand use a target index. The source partial derivative uses a source index before substitution. The initial registered plan has Git blob `ca072773ffe0b7c385d856738ff1744801f34550`. [Issue registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7444361655) · [Plan](PolynomialSubstitutionDerivativePlan.md)

## Boundary cases

For an empty source variable type, every source polynomial is constant and the sum is empty, giving zero on both sides. For an empty target there is no coordinate $k$ to choose. Every derivative is defined algebraically over a commutative semiring. Positive characteristic, a zero semiring, and an infinite target variable type all satisfy the hypotheses.

Take distinct source and target types, $\sigma=\mathrm{Fin}\,2$ and $\tau=\mathbb N$. In target coordinates $x_0,x_1$ set $f_0=x_0x_1$ and $f_1=x_1^2$. For the formal source polynomial $P=z_0z_1$, the two contributions to $\partial_1 P(f)$ are $x_0x_1^2$ and $(2x_1)(x_0x_1)$. Both occur over $\mathbb N$. Their sum vanishes over $\mathbb Z/3\mathbb Z$ because the common coefficient becomes three. These two computations and the empty-source case are the three anonymous checks. [Check source](PolynomialSubstitutionDerivativeChecks.lean)

## Source and ownership review

The first producer source has Git blob `23ed53006b6862bef48bf9543b2ab370098530ec`. Its only public declaration has the registered signature. The proof uses polynomial induction on constants, sums, and multiplication by a variable. In the last case the derivative of a source generator contributes at exactly its own index. The remaining terms are the previous derivative multiplied by that generator's substituted value. Its use of classical decidable equality stays inside the proof. The check source, Git blob `ecfd5961d7025201ee9f287efac21f5cd06592ba`, queries that one axiom closure and its complete type; its examples add no public names. These are source-level findings before a verified run.

The fixed Mathlib provides univariate composition, partial differentiation under special variable renames and block evaluations, and an abstract characterization of derivations by their generators. None of the reviewed statements directly gives this arbitrary multivariate target-value formula over a commutative semiring. The independent search of issue #1 covered 341 comments through 7444341971 before registration, with no earlier claim found for this general identity. Original Correction group #8 retains the unitary specialization, rotation of the Gaussian occupation representation, and its physical inverse. The registered identity has no matrix or analytic premise. [Original Correction blueprint](../Correction/Phase1/PROOF_BLUEPRINT.md)

## First compiler round

The prerequisite build and the strict producer command exited 0. The producer reported exactly `propext`, `Classical.choice`, and `Quot.sound` for its single public theorem. The checks module printed the same axiom list and the registered type, then exited 1. Lean reported that the simplifier already had the needed product and power rules in the two nonlinear examples. The four unused arguments failed the warnings-as-errors check. All seven input hashes were unchanged, and the runner stopped before the final Lake build. The second checks candidate, Git blob `5daca116bcfd487e8e64014fdb199192578d63fc`, removes precisely those four redundant arguments. The three example statements and the producer bytes are unchanged. [Round 1 receipt](verification/substitution-derivative-2026-12-05/round-1/receipt.json) · [Strict check diagnostics](verification/substitution-derivative-2026-12-05/round-1/PolynomialSubstitutionDerivativeChecks-strict.log)

## Verified second round

The prerequisite build, strict producer check, strict query and examples check, and final build of the checks with the public project root all exited 0. The prerequisite build completed 1,501 jobs and the final build completed 2,622. The native query reported precisely `propext`, `Classical.choice`, and `Quot.sound` for `CriticalEmbedding.NewBatch10.pderiv_bind₁`. The explicit type retained arbitrary coefficient, source, and target types, with a commutative semiring on the coefficients and a finite type instance only on the source. All three anonymous examples were checked in that strict run. They add no further public declarations. [Round 2 receipt](verification/substitution-derivative-2026-12-05/round-2/receipt.json) · [Axiom and type queries](verification/substitution-derivative-2026-12-05/round-2/PolynomialSubstitutionDerivativeChecks-strict.log)

Independent recomputation matched all seven frozen input hashes, both source archives, and the two separately recorded runner hashes. All five previously published project and control files matched the complete bytes read back from GitHub at `f955d3cdaa5814fb0934e9c317f795b9ea9327d6`. This establishes one general polynomial identity. The original analytic and numerical constructions, including the unitary representation and the manuscript's global embedding theorem, retain their earlier status. [Independent verification record](verification/substitution-derivative-audit.json)
