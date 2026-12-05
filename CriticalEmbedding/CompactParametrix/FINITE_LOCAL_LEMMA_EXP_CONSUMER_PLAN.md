# CP25 independent consumer plan

The production header in the frozen plan has SHA-256 `0b8fbb6bf455baa16f2c119b16402b1ebbbdce173baaf4f098e39cf6edea3a92`. Issue 1 comment `7447630298` registers one public theorem and zero public definitions. This plan precedes creation of the consumer source. [Production statement](FINITE_LOCAL_LEMMA_EXP_PLAN.md)

1. For the original measure, events, neighborhoods and finite label set of CP25, take the positive exponential lower bound and deduce positive real measure of the entire avoidance event. Use Mathlib's `nonempty_of_measureReal_ne_zero` to extract one $\omega$ whose membership avoids every event in that same set. No avoiding point or prior bound on the output is supplied.
2. Use $S=\varnothing$, $D=0$ and $p=-1$ on an arbitrary probability space and label type. The marginal requirements are vacuous. Applying CP25 yields $1\le\mu_{\mathbb R}(\Omega)$, exercising the absence of a sign requirement on $p$.
3. On $\mathrm{Fin}(8)$ with its uniform measure, take two distinct labels with the same bad singleton $\{0\}$. Each label designates the other as its only neighbor. The actual marginal is $1/8$ and the physical avoidance set is the complement of the same singleton. Verify all the dependency hypotheses and $e(1/8)(1+1)<1$. Apply CP25 to obtain its lower bound $e^{-1}$, then independently compute the actual avoidance mass $7/8$.

The independent module will contain three anonymous examples with private helpers as needed. It will issue a full `#check @finite_local_lemma_avoidance_of_exp_mul_lt_one` and one `#print axioms` for that exact name. Original window 8 retains the paper's physical two-width application.
