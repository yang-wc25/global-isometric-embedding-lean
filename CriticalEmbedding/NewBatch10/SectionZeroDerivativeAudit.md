# The derivative of a section at a zero

Round 2 verified `CriticalEmbedding.NewBatch10.sectionVerticalDerivativeAtZero_eq`. For a section differentiable at a zero $x$, each of two atlas trivializations gives a coordinate derivative with values in the model fiber. Applying the inverse trivialization at $x$ gives exactly the same continuous linear map from `TangentSpace I x` to the actual fiber `E x`. The anonymous consumer uses this equality and bijectivity of both inverse fiber maps to identify the two coordinate tests for a nondegenerate zero. [Producer](SectionZeroDerivative.lean) · [Consumer](SectionZeroDerivativeChecks.lean)

## Hypotheses and calculation

The recorded native type spans lines 2–15 of the successful observer log. Its 17 instance binders include a nontrivially normed scalar field, the charted base, the two normed model spaces, the topological vector-bundle data, its $C^1$ structure, and both atlas memberships. It retains membership of $x$ in each base set, the equality `s x = 0`, and differentiability of the same total-space section at $x$. The actual fibers carry additive module and topological structure. The proof works in the range of the extended chart, including at a boundary point. [Complete native type and axiom report](verification/section-zero-derivative-2026-12-05/round-2/SectionZeroDerivativeChecks-strict.log)

On the open overlap, let $p,p'$ be the two coordinates of the section and let $A$ take the first coordinate to the second. Then $p'=Ap$ as germs. In the fixed source chart, differentiating evaluation gives $D p'_x(w)=A(x)D p_x(w)+(D A_x(w))p(x)$. The last term vanishes at the prescribed zero. Composing with the inverse of the second trivialization sends $A(x)D p_x(w)$ back to the same fiber vector as the inverse of the first. This construction uses only the given section and charts. Reference retains existence of transverse sections, finiteness of their zero sets, relative orientation and the index calculation. The unrestricted prescribed-metric theorem remains open. [Registered contract](SectionZeroDerivativePlan.md) · [Reference responsibilities](../Reference/LEAF_OBLIGATIONS.md)

## Actual verification

| Gate | Round 1 | Round 2 |
| --- | --- | --- |
| Lake build of the Mathlib prerequisite | Exit 0, 2504 jobs | Exit 0, 2504 jobs |
| Strict elaboration of the producer | Exit 1, rewrite at 71:42 | Exit 0, no warnings |
| Strict elaboration of the observer | Did not run | Exit 0, no warnings |
| Lake build of the observer and public root | Did not run | Exit 0, 2610 jobs, seven warnings |

The first attempt rewrote a composition after its target had already expanded the composition to a lambda. Its error-recovery axiom report included `sorryAx`. Round 2 first rewrote the germ equality, then applied the same `fderivWithin_clm_apply` equality with `simpa only`. A bytewise comparison with the Round 1 producer snapshot recovers exactly this change to the proof. The sole observer, all hypotheses, and the mathematical statement were identical in both runs. The final producer and observer each printed the theorem's dependencies as exactly `propext`, `Classical.choice`, and `Quot.sound`. The observer printed the one complete native type with `pp.deepTerms true` and elaborated its one anonymous example. [Round 1 error](verification/section-zero-derivative-2026-12-05/round-1/SectionZeroDerivative-strict.log) · [Round 2 receipt](verification/section-zero-derivative-2026-12-05/round-2/receipt.json)

Round 2 acquired the shared compiler lock at 22:33:23.268716 UTC and finalized at 22:33:53.182865 UTC on 5 December 2026. Both strict commands used `-j 1 -DwarningAsError=true`. Lake used the existing build cache. The 2504 and 2610 figures are the job counts Lake reported. The raw logs and receipts identify all six commands across both attempts. [Prerequisite log](verification/section-zero-derivative-2026-12-05/round-2/published-dependencies.log) · [Final Lake log](verification/section-zero-derivative-2026-12-05/round-2/lake-build.log)

For each round the audit recomputed seven source and control hashes, three verification-file hashes and the separately pinned Mathlib entry. Both producer snapshots, both observer snapshots and both runner snapshots match their recorded bytes. The five previously published source and control inputs also matched their complete remote blobs at the registration commit `228db5b7bac1a11cc653fa677eb3756f5f41fd6e`. The run used the registered plan with its original 9960-byte pre-registration prefix. The successful producer's Git blob is `7fb2a520115f6e639464caeda1707d614b0155ca`. The observer's Git blob is `2f60717ed122fc122f8ee0038968694e21e47a9c`. [Machine-readable audit with hashes, full native type and proof diff](verification/section-zero-derivative-audit.json)

At this prepublication checkpoint B10 has 93 published declarations. Publishing the verified theorem would take that count to 94, comprising 77 theorems, including four named checks, and 17 definitions. I1 continues to certify its historical joint import of 91 declarations.
