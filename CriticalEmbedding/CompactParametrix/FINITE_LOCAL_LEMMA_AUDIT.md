# Independent audit of the finite local lemma

The production theorem proves a lower bound on the actual probability of simultaneous avoidance. Its header matches the frozen CP24 plan byte for byte. The index type can be infinite. Only events indexed by the finite set $S$ need be measurable or obey the marginal and degree bounds. The neighborhoods require neither symmetry nor a separate graph instance. The premise for each event is factorization against the **joint** avoidance of every eligible set of nonneighbors. One public theorem and zero public definitions implement the result. Its producer is 4,862 bytes, SHA-256 `2c7de669fa62655fd1646cd25916c3643e1bf3413a5a8a287c20daa1ea450c85`. [Frozen statement](FINITE_LOCAL_LEMMA_PLAN.md) · [Production proof](FiniteLocalLemma.lean)

## Proof and the condition on nonneighbors

Let $q(T)$ be the real measure of avoiding $T$, and $a=1-x$. The source first proves an insertion bound $a q(T)\le q(T\cup\{i\})$ for $i\in S\setminus T$. It splits $T$ into its neighbors $N$ of $i$ and its other vertices $R$. Induction on proper subsets gives $a^{|N|}q(R)\le q(T)$. Each intermediate set misses the next vertex to be inserted, so each invocation is on a strict subset even when the neighborhoods are directed. With $N=\varnothing$ the finite multiplication step is the identity. The joint factorization on $R$ bounds the measure of $A_i$ intersected with the avoidance of $T$ by $x a^D q(R)$. Since $|N|\le D$, $0<a\le1$ and $x\ge0$, this is at most $x q(T)$. Splitting $q(T)$ over $A_i$ and its complement proves the insertion bound. Starting at $q(\varnothing)=1$ gives $a^{|S|}\le q(S)$. No division by an avoidance probability occurs. The allowed endpoint $x=0$ also satisfies each step.

## Checks in a probability space with repeated events

The final reader is 3,456 bytes, SHA-256 `4bcafd476a34fee19c29dc660fbe216c79308685cee91c5ac582e41fd59f972d`. Its first example applies the theorem to the empty set with $D=x=0$ for arbitrary ambient labels and an arbitrary probability law. Its second uses the uniform law on sixteen squares. The first event selects the four squares with first coordinate zero. The other two events both select the four squares with second coordinate zero and designate each other as neighbors. Each marginal is $1/4=x(1-x)^D$ for $x=1/2$, $D=1$. I enumerated all eight permitted pairs $(i,T)$ independently. For the first label and $T=\{1,2\}$, joint avoidance has twelve squares, including three in the first event. Thus $3/16=(4/16)(12/16)$ even though the two nonneighbors' events coincide. The check derives all factorizations from actual finite cardinalities and applies the producer to obtain $1/8$. It independently computes the true avoidance probability $9/16$. [Consumer plan](FINITE_LOCAL_LEMMA_CONSUMER_PLAN.md) · [Compiled examples](FiniteLocalLemmaChecks.lean)

## Five observed checks

I verified the raw SHA-256 for each log and compared every tracked hash before queueing, before execution and after execution. Each row has exit code zero. The fifth check builds the corrected reader and the ordinary root target. The two Lake runs each report 2,712 jobs.

| Attempt | Actual check | Seconds | Stable inputs | Warnings |
| --- | --- | ---: | ---: | --- |
| 01 | Strict direct producer compilation. Its output is empty and contains no axiom query. | 2.840 | 59 | 0 |
| 02 | Lake built both original modules. The reader printed the header and axiom report. | 9.816 | 70 | 1 reader lint and 7 existing module-format warnings |
| 03 | Fresh strict native query of the producer's full header and transitive axioms. | 1.619 | 59 | 0 |
| 04 | Strict direct compilation of the corrected reader, including both examples. | 2.322 | 70 | 0 |
| 05 | Final Lake build with the corrected reader. | 8.566 | 70 | 7 existing module-format warnings |

The second attempt used the default Lake warning policy. Its reader lint concerned a redundant `simpa` in the empty-set example. Only the line consuming the theorem's result changed. Attempts 03 and 04 ran directly with `-j1 -DwarningAsError=true`. In each raw output bearing a query, the exact name was `CriticalEmbedding.CompactParametrix.finite_local_lemma_avoidance` and the axiom list was precisely `propext`, `Classical.choice`, `Quot.sound`. The final Lake log has SHA-256 `6fa0cd07a5701dde1611f86dfa3888e1f3f6360e5d088e70206d90bc793cbdc6`. Root compilation checks the existing prescribed-metric target as a proposition. Original window 8 still owns the physical two-width event family, verification of its raw-label independence and quantitative bounds, and the application yielding one successful tuple. [First reader build](Logs/LocalLemma/attempt02/lean.log) · [Fresh native query](Logs/LocalLemma/attempt03/lean.log) · [Corrected strict reader](Logs/LocalLemma/attempt04/lean.log) · [Final Lake build](Logs/LocalLemma/attempt05/lean.log)
