# Phase-one review: actual cubic witness polynomial

The root coordinator and the same three direct roles reviewed the exact 6572-byte blueprint with SHA256 `6db43c28256541bc733144b538c5bf51349514d70e5a9898fe2c77c7405a2bc2`. The review approves one definition and two theorem headers, with no production body or native result at this phase. Issue #1 registration: [7461680243](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7461680243). The newest ledger read before registration contained 684 comments, through 7461656685; its main was d0ec2707e700a314bcbb668288c7f52f08c3329d.

## Exact inputs and reuse

All of F, q, e, m and the chosen finite basis b remain fixed. Only the row table A and the witness matrix Λ are polynomial variables. Both row-linear factors use that same b. Source-space coordinates and witness coordinates are the two branches of a sum type; the witness branch retains (a,(c,ν)). The mask m occurs once. The resulting equation is the ordinary matrix transpose over any field, including complex fields.

The chosen basis of S is explicit. A basis of Y, finite-dimensional Y, and finite J are unnecessary. Finite row, right, and basis indices may be empty. Repeated row variables may give squares; the total degree bound is still at most three. Zero coefficients can reduce degree. Finite fields cause no issue because the proof evaluates a constructed polynomial and does not infer polynomial equality from equality of the represented functions.

The reuse role checked the actual Coeff, Stress, SignedPencils, B01 and B10 producers. B01's sparse evaluation theorem takes a supplied polynomial; B10's substitution-degree and partial-derivative theorems also consume a supplied polynomial. B10 T28 owns the derivative of a given complex polynomial. These APIs will be used where needed. This package only supplies the actual scalar polynomial for the fixed witness expression. Mathlib basis expansion, evaluation homomorphisms and total-degree sum/product bounds are reused directly.

## Dependency graph and owners

CP1 constructs the displayed polynomial. CP2 expands the same basis twice, then consumes CT2 to identify its evaluation with the public frozen witness. CP3 proves the degree bound from the literal construction. The independent check file will query all three exact types and their actual axioms and include a concrete coordinate example with a repeated row variable and a zero-mask degeneration.

The CubicTensor interface was published before its candidate source was written. Its producer is still under native verification at this phase. CP cannot be accepted or presented as compiled until that dependency and its own native gates pass. The FrozenWitness dependency has actually been published as d0ec2707e700a314bcbb668288c7f52f08c3329d and independently read back.

The original P01.04/P01.05 owners retain right-pair selection, physical label production, projective witness elimination, stratification, parameter restoration and incidence dimension charges. Varying F, q, e, m or the right pair is outside this degree-three statement. The unrestricted prescribed-metric theorem remains open.

## Publication and implementation boundary

This phase publishes only the blueprint, this review, the three-name list, and appended local DAG nodes, together with receipts formed after the preceding FrozenWitness release. Existing production files and prior DAG nodes remain unchanged. The root coordinator will read every changed file back from the immutable commit before either producer or check bodies are written. No branch, forced ref update, new team or automatic wakeup is involved.
