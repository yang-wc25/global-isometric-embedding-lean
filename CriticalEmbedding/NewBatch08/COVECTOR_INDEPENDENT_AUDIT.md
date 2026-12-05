# Independent verification of the tangential cutoff and projected normal coefficient

The fixed reference is manuscript revision `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX 2575–2589 and 2722–2729. With `P` of class C² at the point and injective first derivative, the existing tangential coefficient $J_P c$ pairs with the old tangent to give $c$. The new strain $L_P(c)$ descends the two ordered pairings of $DP$ with $D(J_P c)$, averaged once, to a functional on all symmetric stresses.

For the original forcing $T$, put $l=L_P(c)-T/2$. Both reconstructions use the same operator $R$ from `metricRowRightInverse H B`, stress metric $H$, and row $B$. The differential product rule sends $L_P(\chi c)-\chi L_P(c)$ to $d\chi\odot c$. The projected coefficient difference therefore includes $d\chi\odot c+(\chi-1)T/2$ composed with $R$. Arbitrary $T$ is allowed. The pointwise row-coefficient identities impose no finite-dimensionality assumption on the row target. With $P_K=1-RB$, the reconstructed component is $l-l\circ P_K$ and the unmatched reading is $l\circ P_K$. Evaluated on a true kernel vector, the unmatched reading agrees with $l$. The original row theorem recovers $l$ when it annihilates that kernel. For a finite-dimensional row target, the original positivity and surjectivity hypotheses make $R$ a genuine right inverse and $P_K$ the weighted kernel projection. The usual orthogonal projection interpretation uses the corresponding Riesz metric.

The first consumer evaluates the normalized mixed stress on the two coordinate axes. For the identity plane immersion, cutoff $x$, and constant covector $dy$, the differentiated strain at the origin evaluates to $1/2$ on that ordered pair of axes. The second uses zero cutoff with arbitrary original forcing, retaining its negative half through the concrete row coefficient. The third uses the Euclidean Riesz metric on the actual plane, row $B(x,y)=x$, and reading $l(x,y)=y$. It proves the entire reconstructed coefficient is zero and its unmatched residual reads one on the second unit vector.

The written circle calculation in `COVECTOR_CUTOFF_REUSE.md` gives a physical local illustration with a nonnegative smooth transition and coincident choices of frame, strength and scale. The Lean declaration list below covers the real pointwise chart bridge. Applying it to the global paper requires the actual normalized row and normal Riesz identification, the same physical $EA$, chart transport and quantitative estimates for the varying data. Theorem 1 remains open.

## Checked statements and raw strict receipts

Every source below was compiled with Lean 4.35.0, `-j1` and `-DwarningAsError=true`. The independently rehashed source equals both hashes recorded at the beginning and end of that strict run. The independently rehashed output has actual process exit zero. Each producer's printed names match its public declarations. Their transitive axiom union, as well as the union in each consumer output, is `propext`, `Classical.choice`, and `Quot.sound`.

| Source | Exact public declarations or consumer queries | Actual output |
| --- | --- | --- |
| [TangentCovectorCutoff.lean](TangentCovectorCutoff.lean) | 3 declarations. `tangentCovectorStrain`, `tangentCovectorStrain_product`, `tangentCovectorStrain_cutoff` | [20261205T190832.949453Z](Validation/attempts/20261205T190832.949453Z-TangentCovectorCutoff.log) · 6.312 s |
| [ProjectedCovectorCutoff.lean](ProjectedCovectorCutoff.lean) | 4 declarations. `metricRowCoefficient_comp_eq_sub_kernelProjection`, `metricRowCoefficient_residual_eq_kernelProjection`, `projectedCovectorCoefficient`, `projectedCovectorCoefficient_cutoff` | [20261205T192329.453423Z](Validation/attempts/20261205T192329.453423Z-ProjectedCovectorCutoff.log) · 3.549 s |
| [CovectorCutoffChecks.lean](CovectorCutoffChecks.lean) | 7 queries. `tangentCovectorStrain`, `tangentCovectorStrain_product`, `tangentCovectorStrain_cutoff`, `projectedCovectorCoefficient`, `projectedCovectorCoefficient_cutoff`, `metricRowCoefficient_comp_eq_sub_kernelProjection`, `metricRowCoefficient_residual_eq_kernelProjection` | [20261205T194030.157966Z](Validation/attempts/20261205T194030.157966Z-CovectorCutoffChecks.log) · 5.383 s |

## SHA-256 fingerprints

| Source | Source at start, end and audit | Raw process log |
| --- | --- | --- |
| TangentCovectorCutoff | `e88238588f6216cceb32ed00ecbf185ddf4aca6a152337bdb944c8e1a0fd603b` | `ab48d6da8f62821b976ef2edc497e63492bb950b03c39e6e3e753a50dacaea21` |
| ProjectedCovectorCutoff | `12bf104db9d6aefa317600d50b45bd5f65589a5eab075bebc3c7b4921238e910` | `b1e2617cdf6b2dafcc6bfbc92dfaab109b526ad89ddd4fc8bea7465f16400945` |
| CovectorCutoffChecks | `4757acc4b181c27f889a69a2a1c4f4134d85f2e8669dfe97d23f42e0748b3b53` | `02d2707886029d1fd685ae3a3dca9f6e3f8cff4dea681f35ded4bf696fab4d5d` |

## Consumer coverage and earlier attempts

- `CovectorCutoffChecks` typechecked 3 Lean proof examples and issued 5 explicit `#check @` signature queries in source order. The axiom output contains precisely its 7 names, each once.

The earlier attempts below are excluded from the successful evidence. The timestamps identify their retained JSON receipts in `Validation/attempts/`. An incomplete receipt supplies no process result.

- TangentCovectorCutoff retained `20261205T190104.447298Z` (exit 1), `20261205T190526.989241Z` (exit 1).
- ProjectedCovectorCutoff retained `20261205T191137.634429Z` (exit 1).
- CovectorCutoffChecks retained `20261205T193507.108042Z` (exit 1).
