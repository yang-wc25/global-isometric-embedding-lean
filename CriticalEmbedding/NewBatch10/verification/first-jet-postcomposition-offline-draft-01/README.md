# T27 uncompiled first-jet postcomposition draft

These two source texts implement the exact contract registered in Issue #1 comment 7456453136 and frozen by main commit bc85feb0239914b3483960303a4454b9bf51e96d. They are **UNCOMPILED**. No canonical Lean file, new accepted name, actual type output or actual axiom output is added here.

## What the candidate proves if accepted by Lean

For real normed spaces X,Y,Z, a pointwise C2 map rho and a supplied continuous linear right inverse of d(rho) at y, the actual derivative of
`(y',D') -> (rho(y'), d(rho)(y').comp D')`
at (y,D) is surjective. The six caller instances, three independent type binders and 534-byte frozen header are unchanged.

The producer uses the actual derivatives of rho and d(rho), then the product and variable-operator composition rules. Its derivative on (u,L) has second component `A.comp L + (B u).comp D`. For target (v,K), the chosen pair is `(R v, R.comp (K - (B (R v)).comp D))`. The same supplied right-inverse equation cancels both components. The mixed second-derivative term is retained.

The observer contains four anonymous examples and no new named declaration. They repeat the complete contract, use the existing rectangularNormal on every actual pivot-open point, instantiate all spaces at Fin 0 -> real, and check rho(t)=t+t^2. The quadratic example both invokes the public theorem for surjectivity and computes the same actual jet derivative: direction (1,0), second component, evaluated at 1, equals 2. Its clm_apply proof uses the frozen public imports.

## Completed checks and pending gates

Root, author, reuse and independent reviews refer to these exact immutable source identities. All four reviews are source-level only. The producer is 2,313 bytes and the observer 5,206 bytes; both have the 28-byte offline marker and a single terminal LF. Full texts and original review receipts are preserved.

Still pending are native elaboration, definitional reduction through continuous-linear-map products, composition, smulRight and flip, strict warnings, the complete public type, actual axiom output and joint builds. The two source files contain print commands; those commands have not run. No standard-axiom result is asserted for T27.

The two sibling phase1-publication JSON files are actual readbacks of the earlier six-document phase-one publication: root at 11:20:52 UTC and independent at 11:20:55 UTC. Root authorized body implementation only afterward, at 11:21:58 UTC. They are not postpublication receipts for this draft archive.

## Recovery inputs

mathlib-frontier-120.txt adds four exact Mathlib roots to the historical 116-item list. The new project intermediates are only RectangularSchurNormal and RectangularPivot; the supplied metadata preserves both identities. Root independently reconstructed the sorted 120-line text and read both project sources. No historical 113-, 116- or 129-source record is modified. No cache command ran, and a cache exit is not a Lean validation.

The original selected execution entry last failed before process creation with HTTP 502 during a read-only pwd request at 11:21:01-11:21:06 UTC. R3 and R4 remain UNKNOWN; no old path is overwritten or old result inferred. Use the original lock and a unique new round after recovery. The future canonical texts are obtained by removing only the first 28 status-marker bytes; exact planned identities are in root-static-review.json. No such canonical write has occurred.

The actual-family germ, ambient parameter-first-jet surjectivity and T25 smoothness conditions remain independent downstream obligations. This model supplies no Reference geometry or endpoint argument. B10 published names remain 98, the latest completed joint axiom audit 96, and Theorem 1 remains OPEN.
