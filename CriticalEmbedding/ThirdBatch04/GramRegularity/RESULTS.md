# Real affine Gram regularity and parameter incidence

This leaf implements the matrix step at manuscript lines 1038–1049 and one explicit consumer of the existing parameter-avoidance machinery. It belongs to the original C02.3 subgraph. It does not prove the numerical-specialization producer C02.4 or Theorem 1.

## Registration and fixed inputs

The initial seven statement headers and their dependency plan were published in `24609a3d7ce70f92c946130ae7989a41a3e6feb6`, after [Issue 1 registration 7460530060](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460530060). The affine-incidence statement G9 was separately registered in [comment 7460670282](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460670282), then published as text and dependency plan in `49a027ffa94a282ffe89fb7d72fb12d05785ea1e`. Each plan was read back in full before implementation.

The paper is fixed at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The complete source was locally checked against that Git blob. The existing project configuration is unchanged: Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. Formal Lake receipts record all ten manifest pins and their observed Git heads.

Only `CriticalEmbedding/ThirdBatch04/GramRegularity/` is owned by this window. The public root, shared graph, package configuration and every other owner's path are unchanged.

## What the statements establish

All public names are in `CriticalEmbedding.ThirdBatch04.GramRegularity`. The complete headers are in [declarations.txt](declarations.txt) and [incidence-declaration.txt](incidence-declaration.txt).

| Node | Declaration | Actual output |
|---|---|---|
| G1 | `gramRightInverse` | The same affine equation `Y D Yᵀ = G`, with invertible `G`, gives the explicit right inverse `Yᵀ G⁻¹` of `Y D`. |
| G2 | `gramTangentLift` | For symmetric `D`, each symmetric `H` is attained by the same explicit variation `Z = H (Yᵀ G⁻¹)ᵀ / 2`. This directly consumes the original `Phase1Check.gramDifferential`. |
| G3 | `gramRankObstruction` | The affine equation with invertible `G` forces the row count `a` to satisfy `a ≤ rank D`. |
| G4 | `symmetricMatrix_finrank` | Mathlib's identity-form self-adjoint matrix submodule has dimension `a*(a+1)/2` over every field. |
| G5 | `gramFDeriv_apply` | The actual real Fréchet derivative of `W ↦ W D Wᵀ` at `Y`, on `Z`, is `Z D Yᵀ + Y D Zᵀ`. The formula requires no symmetry of `D`. |
| G6 | `gramFDeriv_range` | At the same nondegenerate affine level and with symmetric `D`, that actual derivative has range exactly the symmetric submodule. |
| G7 | `gramFDeriv_finrank` | The range of that actual derivative has real dimension `a*(a+1)/2`. |
| G9 | `gramAffineBadProjectionNull` | On the stated real parameter chart, the actual affine Gram bad set has null parameter projection if each matrix variation has an ancillary-preserving parameter lift and the marked dimension is less than `a*(a+1)/2`. |

G8 is the registered import/verification node, not a ninth theorem. `All.lean` imports the full eight-declaration chain. `Checks.lean` prints all eight complete types and their axioms.

The algebraic right-inverse and tangent-lift statements use a characteristic-zero field. G4 works in characteristic two as well. The present differential and incidence declarations use real scalars. Transpose always means ordinary transpose. In particular the derivative's target is the symmetric submodule, whose dimension is `a*(a+1)/2`; it is not all `a*a` matrix coordinates. Empty matrix sizes are included, and `D` may be singular.

## How the incidence consumer uses the existing graph

For the actual smooth maps `anc = (D,G)` and `Y` on an open set of `P × X`, the equation is the polynomial matrix map

`E((D,G),Y) = Y D Yᵀ - G`.

Its derivative restricted to the `Y` variable is the fixed-`D` Gram derivative. G7 and rank–nullity give the codimension of its vertical kernel. The proof then applies the original `CriticalEmbedding.Coefficients.Continuation.ancillaryIncidenceProjectionNull` to this actual equation and actual bad set.

The lift input requires one and the same parameter direction to make `d(anc)` zero and to produce the requested value of `dY`. Both `D` and `G` may otherwise vary with parameters; the open set can couple the parameters and marks. The conclusion uses outer volume and does not assume the projected set is measurable. Every marked coordinate must be paid for by `finrank ℝ X`.

This conditional application supplies no numerical election. Surjectivity in joint numerical/raw coordinates does not itself establish surjectivity at a fixed numerical tuple. The original producer must still supply the allowed named-template family, its common numerical open set, and the specialized raw-fiber estimates at lines 1051–1085. A geometric consumer must prove the displayed lifts for its own family. Homogeneous levels `G=0` with positive row count are outside G1–G7's nondegenerate-level hypothesis.

## Verification and remaining work

The seven-declaration author run, independent source rebuild and actual explicit/default Lake runs have complete receipts under [verification/](verification/). The independently compiled consumer also checks the empty target dimension over an arbitrary field, the impossibility when `v<a`, and the actual derivative rank when `a=0`; see [Audit.md](Audit.md). All seven original declarations report exactly `propext`, `Classical.choice`, and `Quot.sound`.

G9's author `lake build CriticalEmbedding.ThirdBatch04.GramRegularity.Incidence` exited zero. The updated eight-declaration `All`/`Checks` Lake build then exited zero with 2722 jobs; the default `lake build` exited zero with 2608 jobs. A fresh `lake env lean -j1 -DwarningAsError=true CriticalEmbedding/ThirdBatch04/GramRegularity/Checks.lean` exited zero and printed all eight complete signatures and exactly the standard three axioms for every declaration. See `verification/lake-coefficients-02`, `lake-default-02`, and `author-checks-02` JSON/log pairs. All 22 recorded source/configuration inputs remained unchanged. The independent G9 rebuild also passed: 14 native source commands, an initially empty object prefix, the canonical project object path excluded, all source copies unchanged, eight aggregate type/axiom queries and one separate frozen-type consumer. Each queried theorem has exactly the standard three axioms. See [G9Audit.md](G9Audit.md) and [the full independent receipt](verification/independent-g9-native.json).

Historical failed elaboration logs are retained as failed attempts. An axiom name printed while an attempted proof was in error is not a successful axiom check. Accepted sources contain no `sorry`, `admit`, or custom `axiom`; the meaningful axiom gates are the zero-exit strict query processes on the accepted source hashes.

A successful default `lake build` here compiles the existing `CriticalEmbedding` root and `PrescribedMetricTarget` proposition. That root still does not import a proved Theorem 1. The existence of the final embedding, its exact target dimension, and all geometric, election, transport, correction and convergence producers remain governed by the original shared dependency graph.

## Next registered leaf

The separate [homogeneous-frame plan](HomogeneousPlan.md) and [two full headers](homogeneous-declarations.txt) were registered in Issue comment `7460936603`, published in `dbfdf3531fce194793aaf7dc8081da27004fa187`, and read back before starting their implementation. They extend C01.4 for the C02.1 consumer. These two statements are not counted among the eight verified affine declarations in this report.
