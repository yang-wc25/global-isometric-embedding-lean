# Finite obligations for actual Lean verification

Status: SOURCE ONLY. The records below report source matching, not parser, elaborator, kernel, strict-warning or axiom acceptance. The old proof bodies are unchanged.

## Seven-declaration scalar composite

Use the already prepared `ScalarCriticalAudit.lean` source, with its own exact source and dependency identities. The private declarations are resolved within the declaring file. Do not invent the compiler-generated private kernel names or fill in expected type/axiom output before execution.

| Source position | Source evidence already checked | Actual Lean obligation |
|---|---|---|
| flat02 lines 36-48; combined02 offset +9 | TaylorAlongLine takes the remainder B * norm(v-u)^(n+1) / n!. At n=1 this is epsilon times the square, and the scalar-line target is complete. | Elaborate the degree coercions, Taylor polynomial simplification and ENNReal conversion. |
| flat02 lines 53-68 | A and M are finite; epsilon=A.toReal/(2*(M.toReal+1)) stays positive when M=0. The displayed identities yield a contradiction if A>0. | Check positivity, subtype division, toReal normalization and nlinarith. |
| flat02 lines 79-127 | Only disjoint Borel pieces D_n inside K enter the additive union formula. The arbitrary set s and its images need no measurability premise. | Resolve the countable subtype/intersection instances, local let D, Holder exponent and measure_iUnion arguments. |
| flat02 lines 138-150 | Top-dimensional Hausdorff measure is finite on compact sets, then finrank E=2 rewrites the exponent. Closed balls exhaust the source. | Resolve the Hausdorff instance, image_iUnion and closedBall exhaustion rewrites and final outer-measure union. |
| combined02 lines 191-213 | The same implicit-function data supplies the equivalence, inverse and curried chart; inverse hypotheses lie at e.symm(e x)=x. | Elaborate the finite-dimensional kernel instances, continuous-linear-equivalence coercions and curried inverse definitional equalities. |
| combined02 lines 216-230 | Finite C1 gives a neighborhood W; the relative filter formula is applied to g-preimage(s) intersect W. | Check the local-let substitutions and filter rewrites, without adding an openness hypothesis on W. |
| combined02 lines 238-250 | q is an endomorphism of the original scalar line. Its chosen derivative is zero on b-preimage(A), so the equal-dimension Jacobian interface applies there. | Check chain-rule coercions, zero composition, determinant and Haar instances. |
| combined02 lines 277-306 | Constant slot a1 followed by the outer derivative direction a0 agrees with the fixed second-derivative convention. | Elaborate the DFunLike witnesses, finite order simplifications and flip conversion. |

Obtain all seven complete signatures and all seven individual actual axiom records from the same-file audit. Each record must have no custom axiom or sorryAx; an empty list or a subset of the standard Lean axioms propext, Classical.choice and Quot.sound is permitted. The first complete type output requires independent content review for hypotheses, quantifier order, codomain, actual same map and derivative definitions.

A successful source or object lookup is not a successful Lean check. Current physical artifacts for the additional four source modules have not been observed during the outage. The earlier inventory described 2,813 old source modules plus four further source modules. Of the four modules' 20 parsed header edges, 18 point into the old inventory and two into the increment. It did not show that a current compiler could load all of them.

## Consumption fragments

The general dimension examples are a separate same-file check copy of the unchanged proposed T29 producer. At k=1 the smoothness order is 2; the flat-jet argument leaves only j=1; the dimension inequality uses 2<=m. Lean must verify the exact coercions, norm_iteratedFDeriv_one use and omega arithmetic.

For Fin 0 -> Real, Lean must synthesize the nonempty domain from the zero vector, the empty-Pi subsingleton target and the continuous-linear-map coercion into Function.surjective_to_subsingleton. This fragment concerns the nonsurjective derivative locus. It does not assert that a nonempty image has zero volume.

The open-domain nonflat fragment retains the original three-conjunct hR. Check ContDiffOn.contDiffAt at U in nhds x and the same-file private name. The full-endpoint RHS retains that head while ignoring the nonzero-Hessian conjunct. A different two-conjunct hypothesis would use .2 for the first derivative instead of .2.1; that is a separate possible contract, not a silent alteration of this one.

None of these fragments modifies a canonical module or discharges the original owners' positive-rank or final-assembly obligations. Existing T29, T28F and S1 native protocols and status labels are unchanged.
