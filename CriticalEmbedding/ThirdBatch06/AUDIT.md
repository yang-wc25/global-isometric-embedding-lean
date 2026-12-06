# Independent review

The independent audit role checked the complete proposed signatures and fixed upstream definitions before implementation.

1. The weighted-reading result works over an arbitrary field. Finite labels, independent score functionals and a separate nonzero weight for each label give interpolation. No common vector avoiding all weight kernels is required; that stronger shortcut is false over small finite fields. The first theorem does not require finite-dimensional input or a finite row type.
2. For a larger full label set, only the selected-coordinate projection is asserted onto. The full map gets a rank lower bound and a kernel bound. Every displayed nonempty fiber is a translate of that same map's actual kernel. Empty index types remain covered.
3. Application to the complex difference space V0 is a separate original-owner obligation. A real masked-score theorem is not silently treated as complex spanning. P01.04.b retains zero-label removal and score selection; P01.04.c retains the four-direction and projected-witness dimension charges.
4. The contraction formulas use position as the first index. B06 defines Omega = X^T F - F^T X and T = (2i)^(-1)(X^H F - F^H X). For prescribed Omega=A+iB and T=S+iJ the four real tables are A/4-J/2, B/4+S/2, B/4-S/2, -A/4-J/2. The conjugation and signs were checked independently.
5. The physical equality evaluates the four raw tables of the given same X,F. It does not assert that arbitrary fixed X admits any desired F, nor that the residual coefficient spheres produce arbitrary tables. Original P04.01.c/d keep those geometric obligations.

The two reviewed intake proposal SHA256 values were 6067d12f6fb92042a9d83e77ae6ebfe70eba5d7cf423acb467b95a0244655fc4 and 7b604338d5dc3acbe692e7a54c569ef89f1ed24bce711761371875707f2e7104. The public CubicWitness blueprint includes the reviewed editorial correction assigning the four-direction charges to P01.04.c.

This is a mathematical and source-level review, not Lean elaboration. No fatal main-theorem counterexample was found in the inspected P02–P04 source. There is no claim that the global theorem or the public DAG is closed.

The section above records the review before implementation. The native first-package audit follows below and has its own actual command records.

## Native review of the first seven declarations

The native checks accepted three definitions and four theorems in `CubicWitness.lean` and `ContractionCoordinates.lean`. The explicit target built 2,830 jobs in 9.918 seconds. The fresh strict Lean invocation finished in 6.734 seconds, and the subsequent default target built 2,608 jobs in 6.146 seconds. All three commands exited zero. The source hashes before and after each command matched the three files reviewed, including `Checks.lean`. The independent review used the preserved original logs.

The seven signatures and seven transitive axiom reports in the strict output matched `declarations.txt` in order. The `weightedReadings` definition used `propext` and `Quot.sound`. Each of the other six declarations used those two and `Classical.choice`. The three sources contain no proof placeholder, custom axiom or unsafe declaration.

Three anonymous examples were checked. Over the field with two elements, the three weights x, y and x+y have no common vector on which they are all nonzero, yet the weighted readings interpolate every triple. A selected zero weight prevents surjectivity. Four explicit integer tables produced the off-diagonal complex compatibility value 4+8i and the conjugate Hermitian entries −2+4i and −2−4i.

The rank theorem assumes the designated score functionals on the true difference space are independent and their individual weights are nonzero. The physical theorem identifies the two contractions of the same given position and covector columns. Selecting labels in the geometric chart and realizing the four tables by one admissible coefficient variation belong to the original producers. The default project entry imports the proposition definition `CriticalEmbedding.PrescribedMetricTarget`. The global embedding theorem remains open.

The commands, source and log hashes, exact names and per-name axioms are in `verification/independent-audit.json`. This review covers the prepublication sources. Its job counts and times refer only to those executions.

## Frozen witness native review

The four exact FrozenWitness declarations and three independent xy examples passed the combined target, fresh strict check and default target with unchanged hashes of all five Lean files. The two definitions use propext and Quot.sound; the two theorems additionally use Classical.choice. The original native logs were independently checked without recompilation; their record and log hashes, complete names and per-name axioms are in [frozen-independent-audit.json](verification/frozen-independent-audit.json).

The next CubicTensor four-header interface is still at phase one; its independent mathematical and reuse review is in [CubicTensorReview.md](CubicTensorReview.md). It does not add to the accepted Lean inventory.
