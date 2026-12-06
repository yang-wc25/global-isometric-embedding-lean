# Independent audit of the first six public declarations

The local native checks accepted four theorems and two definitions in `CriticalEmbedding.ThirdBatch01`. The matrix results concern the fixed register at manuscript lines 1322–1335. The two analytic theorems supply the local coordinate estimate at line 1513. Theorem 1 remains open.

## Sources and scope

| Checked file | Bytes | Git blob |
| --- | ---: | --- |
| MovingRegisterRestriction.lean | 5538 | `573a8312ae4ce00840679d101b34030ea4ed12a8` |
| ParametricRootSeparation.lean | 3239 | `3947d5d401d1d04e8c8f9e4a543e4fadcf697b52` |
| All.lean | 149 | `464ce1687d13a33a6d600394a93f351760777b7e` |
| MatrixChecks.lean | 1296 | `d78b952795401adc526b4cb60d4f11a71d8953d2` |
| Checks.lean | 1329 | `5ebea4026908af48d632ccf484c628ed29d418c1` |

For the actual matrix A, the same selected columns C appear in the factorization, the principal submatrix identity and the equality of the two pullback ranks. For every k, the image of the symmetric ambient Q satisfying rank(AᵀQA) ≤ k equals the set of symmetric D of rank at most k. The reverse inclusion constructs an ambient preimage LᵀDL. The assertion permits nonzero Q with zero restriction. The anonymous matrix consumer applies the existence theorem to an actual rectangular zero matrix over the field of two elements, transporting its dependent pivot indices to Fin 0.

For a jointly C¹ family at the center, the partial derivative in the finite-dimensional mark variable has a positive lower bound if it is injective. The implementation identifies it with the full derivative on (0,v), then calls the strict-derivative estimate provided by window 05. The positive constant and the two neighborhoods precede every nearby common parameter and both marks. The collision theorem uses the nontrivial filter to derive a contradiction from eventual falsity. The two anonymous projection checks exhibit a positive lower chord bound with a noninjective total derivative.

## Native checks and axiom output

The root ran the locked commands. The independent reviewer read the recorded commands, exit codes and raw stdout, recomputed the log SHA-256 digests and compared the fifteen recorded source hashes at entry and exit with the checked files. First packet 05 ran on 2026-12-06 from 16:46:12 to 16:46:46 UTC with Lean 4.35.0 and lock inode 934756. All fifteen hashes agreed. The six child commands and their enclosing runner exited zero.

| Receipt | Native result |
| --- | --- |
| joint-build-05 | Explicit Lake build of All, MatrixChecks and Checks completed 2506 jobs. |
| default-build-05 | Default Lake build completed 2608 jobs. Five existing module-system warnings came from GlobalEmbedding/Paper/InducedMetric.lean and two from Foundations/Target.lean. |
| chord-strict-05 | Direct warning-as-error elaboration of ParametricRootSeparation.lean had empty output. |
| matrix-query-05 | Direct warning-as-error elaboration of MatrixChecks.lean printed four explicit types and four axiom lists. Raw output SHA-256 `3669e9311d1f41bb87b8f8fb545284985a9d2e081d51f534c8d3eafb91f93fc3`. |
| chord-query-05 | Direct warning-as-error elaboration of Checks.lean printed two explicit types and two axiom lists. Raw output SHA-256 `351ea187c87fe0084c7c7d239f4a5c259c2cc4f9b4a13e84075e8ad3b0085ca1`. |
| entry-check-05 | Direct warning-as-error elaboration of CriticalEmbedding.lean had empty output. |

The separate matrix-strict-01 receipt records exit zero and empty output for the final matrix source. Both query logs were free of warnings and errors. Each declaration below printed exactly `[propext, Classical.choice, Quot.sound]`.

| Query file | Public declaration | Kind |
| --- | --- | --- |
| MatrixChecks | registerFormPullback | definition |
| MatrixChecks | RegisterRestrictionAt | definition |
| MatrixChecks | registerRestrictionAtPivot | theorem |
| MatrixChecks | existsRegisterRestriction | theorem |
| Checks | exists_uniform_vertical_chord_lower | theorem |
| Checks | not_injective_vertical_fderiv_of_coalescing_collisions | theorem |

The two production files contain no sorry, admit, custom axiom or opaque proof body. The query sources use display options to expose implicit arguments and universes.

## Earlier attempts and remaining gates

The first production matrix build exited zero with two lint warnings. Its successor removed an unused section instance on a private lemma and an ineffective tactic. Four subsequent joint check attempts exited one. Attempt 01 lacked the field instance import for ZMod 2. Attempt 02 failed to transport the observed rank through dependent pivot indices. Attempt 03 used unavailable projection names and an unsimplified identity derivative in the analytic examples. Attempt 04 still lacked the explicit smooth product-calculus import. The checks in attempt 05 contain the field import, the equality transport on the full dependent proposition, the identity derivative calculation and the explicit product-calculus import. The earlier failures retain their original status.

At the time of this local audit the run consumed a snapshot of window 05's UniformMarkSeparation.lean, SHA-256 `35e646adcea0fae6ea714948d827be9053dbb6cff9763589f75f853bbced656e`. The copy in the tested checkout matched the owner's file byte for byte. Publication of that source on main and verification of its import from the published checkout are separate gates. The public entry imports the target proposition. The proofs audited here establish neither the actual raw-family rank election nor closedness of the manifold bundle discriminant. The constructed global embedding for the arbitrary prescribed metric and an axiom check on that final theorem remain outstanding.
