# Independent audit of the exponential avoidance bound

For the same finite set of events and the same probability law as CP24, CP25 proves that $ep(D+1)<1$ implies avoidance probability at least $\exp(-|S|/(D+1))$. The public header matches the frozen plan byte for byte. Its probability premise bounds each actual marginal on $S$. No sign assumption on the common upper bound $p$, no globally finite label type and no preselected avoiding point are required. The producer is 2,757 bytes, SHA-256 `d4bdbb51d780db7a2c926130c9aea15bcaf3a18dfc10e7ab436b2baf0140f0f2`. [Frozen statement](FINITE_LOCAL_LEMMA_EXP_PLAN.md) · [Producer](FiniteLocalLemmaExp.lean)

With $r=1/(D+1)$ and $x=1-e^{-r}$, the threshold in CP24 satisfies $e\,x(1-x)^D=e^r-1\ge r$. The strict criterion gives $ep<r$ since $D+1>0$, including $D=0$. Division by the positive constant $e$ then yields the required marginal bound. The producer invokes CP24 exactly once with these same events, neighborhoods, finite set and measure. The result follows from $(1-x)^{|S|}=\exp(-|S|r)$. Numerical bounds for $e$ are unnecessary in this proof.

## What the three consumers establish

The corrected 3,678-byte reader has SHA-256 `162ffa59640b2d2894ac31c5ecd3bb0bdceda6d0730b241c7260adf56424e2dd`. Its first example uses strict positivity of the exponential and the producer's bound to deduce nonzero real measure. Mathlib then supplies a single $\omega$ from the full intersection. Its membership yields $\omega\notin A_i$ for **every** $i\in S$ simultaneously. The second example takes $S=\varnothing$, $p=-1$, $D=0$. All marginal checks are vacuous and the theorem gives a lower bound of one.

The third example uses the uniform law on eight points, two distinct labels and the same singleton bad event for both. Each label designates the other as its only neighbor. Its marginal is exactly $1/8$. In this two-label example the only eligible set of nonneighbors is empty, so joint factorization follows for every permitted set. The exponential remainder bound at one gives $e\le3$, proving $e(1/8)(1+1)<1$. The producer supplies the lower bound $e^{-1}$. Separately, the probability of the complement of the one bad point is $7/8$. CP24's sixteen-point example tests joint independence from *multiple*, mutually dependent nonneighbors. [Consumer plan](FINITE_LOCAL_LEMMA_EXP_CONSUMER_PLAN.md) · [Corrected reader](FiniteLocalLemmaExpChecks.lean) · [CP24 checks](FINITE_LOCAL_LEMMA_AUDIT.md)

## Five observed stages

I matched the producer snapshots to the same frozen bytes at all five stages and independently recomputed each raw log's SHA-256. Every stage's queued, pre-execution and post-execution input hashes agree within that stage. The second stage failed. Its full log and original reader are preserved.

| Attempt | Actual result | Seconds | Stable inputs |
| --- | --- | ---: | ---: |
| 01 | Direct strict producer check exited 0 with no warnings. The empty output contains no axiom query. | 6.031 | 64 |
| 02 | Lake exited 1. It built the producer and reported two errors in the reader, plus bad-import diagnostics involving the target and root. | 8.755 | 75 |
| 03 | Fresh strict native query exited 0 with the complete public type, the transitive axiom list and no warnings. | 2.329 | 64 |
| 04 | Direct strict check of the corrected reader and its three examples exited 0 with no warnings. | 2.133 | 75 |
| 05 | Lake built the corrected reader and completed the full requested targets in 2,713 jobs, exit 0. Seven existing module-format warnings remained. | 9.715 | 75 |

The reader fixes addressed the cast of the natural degree one and a constant intersection indexed by the two Boolean labels. Its example statements, probability law, bad events, estimates and point-extraction step stayed the same. At attempt 02 the axiom list was already printed, but that stage did not validate the reader. The successful direct query and corrected reader list exactly `propext`, `Classical.choice`, `Quot.sound` for `CriticalEmbedding.CompactParametrix.finite_local_lemma_avoidance_of_exp_mul_lt_one`. The final Lake raw log is SHA-256 `442c0efa848352eaee54db3c1928875167f61475f871e31840064e34645d74e9`. The root target and its source dependencies were preserved. CP25 adds one public theorem and zero public definitions. Original Correction window 8 retains the physical event predicates, the joint probability and degree estimates, and application on the actual sampled sites before the old quartic demand is computed. [Failed first Lake build](Logs/LocalLemmaExp/attempt02/lean.log) · [Fresh native type and axioms](Logs/LocalLemmaExp/attempt03/lean.log) · [Final Lake build](Logs/LocalLemmaExp/attempt05/lean.log)
