# TB01.SR1.R exact four-column rotation consumer — UNCOMPILED

This package contains a complete proof candidate for the anonymous interface registered in Issue 1 comment 7471539713. Phase one reached main at aea7238dc1ad7075f2c32add5896b768a9a4d423. Root's actual full POST finished at 2026-12-07 04:22:41 UTC and the original independent reviewer's at 04:23:30 UTC. Only after both, at 04:24:44 UTC, was implementation authorized. Publication comment 7471743585 contains the complete original receipts.

## Exact source and same-body query

`Consumer.lean.txt` has 2989 UTF-8 bytes: the unchanged 735-byte head followed by the 2254-byte body. Git `217d5c2865e12969855d3eba0ac60f59451bc17e`; SHA-256 `8eb279346341caea82c251cf5d0f62a379a225544136ba4b628455c704e75815`. The planned canonical path is `CriticalEmbedding/ThirdBatch01/NormalSprayRotationChecks.lean`. It has not been materialized by this archive.

The proof uses the actual four columns of the same A and H. Their PiLp 2 norm agrees with the physical sum of squared column norms, using the explicit family argument of `PiLp.norm_sq_eq_of_L2`. The radial equation is the same ordered real inner-product sum. For each real t the literal path point P is identified coordinatewise with `hemispherePoint R a (t • v)`. The existing hemisphere theorem gives norm P = R and positive inner a P. Positive R makes a/R and P/R unit vectors with nonzero rotation denominator. The existing `rotation_sends_held` and linearity then give rotation(a/R,P/R)(a)=P. All times and the zero tangent are included.

`SignatureQuery.lean.txt` has 3338 bytes, Git `64f0d95efccb52b87de879f950b4873e8a5a47a6`, SHA-256 `6334cd829c3fc41e90b671426cff0509a46e5be1d2a9e6b0ac2aee5f0eed3447`. It prepends exactly one 64-byte consumer import, replaces the single anonymous token with `private theorem normalSprayRotationAudit`, retains the exact remaining head and body, and appends a 252-byte printing suffix. The whole transformation is reversible. The unchanged binder/type suffix is 473 bytes and the query head before its body is 832 bytes. The planned query path is `CriticalEmbedding/ThirdBatch01/verification/NormalSprayRotationSignatureQuery.lean`.

The query enables explicit arguments, universes, proof terms and deep terms for `#check @normalSprayRotationAudit` and requests `#print axioms normalSprayRotationAudit`. These are instructions awaiting execution. No actual kernel name, printed type, axiom list, exit status or loaded-artifact provenance is supplied for this candidate. An anonymous example leaves no public declaration; any eventual query result belongs to its same-body retained private clone, and the original source still requires its own actual compilation.

## Reuse and mathematical scope

The three original imports and the 13-module project source closure are unchanged from phase one. Its 11 internal edges, 3 consumer edges and 36 direct Mathlib edges to 34 distinct roots are source facts. A recursive Mathlib closure and current runtime artifacts were not verified.

The original reuse and independent review roles checked the exact complete candidate and query without finding a definite static mismatch. The independent original 2661-byte review is included. This is not a Lean elaboration or a native acceptance.

The interface is valid for arbitrary real inner-product E and explicitly uses R>0, physical energy(A)=R² and coefficientRadial(A,H)=0. It adds no finite-dimensional, completeness, rank, orientation or frame premise. In the intended application E is the actual normal fiber. Matching its point to the reference spray still requires the same normal-valued A/H and the actual energy/radius hypotheses; the earlier SR1.L source remains an anonymous uncompiled candidate, not a public theorem callable by name.

The accompanying `ActualCoefficientRankNeighborhoodReuse.md` reuses the already proved scalar rank intervals and Mathlib's open rank locus and compact-neighborhood theorem. The existing rank result preserves a lower bound, not the exact rank value. Fixed anchors may choose different triples of physical column indices; a selected triple is kept fixed on its neighborhood while its values vary with the same raw parameter. The full common family must satisfy joint continuity on all compact marks and the actual surjectivity hypotheses before the rank and surjectivity neighborhoods are intersected.

A direct exact-integer check with A=(e1,e2,e3,0), H=(2e1,-e2,-e3,0) and R=sqrt(3) shows the normalized t=1 value has rank one and energy three. This tests an all-time rank interpretation and is consistent with a small parameter neighborhood. The historical SphereRankWindow record and raw log match the current source and show the original owner's isolated strict exit 0 and seven standard-only axiom outputs. That historical run contributes no new native result to this package. The handoff source check is not an extension of the consumer's import closure.

## Current native and environment status

The archive includes four complete phase-one receipts, with their original timestamps and then-current AWAITED fields unchanged. It also includes the root and independent observations after the later environment increment, announced in Issue comment 7471943091.

The executor can currently run a read-only command from /. The original task directory, repository, shared lock path, fixed compiler path and private runtime were absent in that visible mount. The independent probe's exit 0 belongs only to that probe. Root's original-session poll again returned Unknown process id 90272. No old A1 receipt or lock inode was recovered; its dependency and controller exits remain null/UNKNOWN and lock release was not observed. A new lock or controller was not substituted. No Lean or Lake command was launched. Availability of the original environment or its matching snapshot has been requested while source work continues.

This package adds zero canonical Lean files, aggregate imports, Lake changes, public names or native acceptances. Source/query scans found no sorry, admit, custom axiom declaration or unsafe escape. Future acceptance still requires actual source compilation, an independent fresh import, the same-body full-type/axiom query and loaded-artifact identity checks under the repository's execution protocol. Exact Theorem 1 and its complete build remain OPEN. All original owner boundaries and the original three-agent team remain in force.
