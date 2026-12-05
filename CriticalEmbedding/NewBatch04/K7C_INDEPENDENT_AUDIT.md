# Independent audit of the Hardy–Koszul vacuum

The vacuum is the degree-zero Hardy coefficient vector with entry one, tensored with the original exterior algebra unit in the same Hilbert blade coordinates as K5. The six public declarations give its single-blade representation, its norm one, and annihilation by the differential, its genuine Hilbert adjoint, and their Dirac sum. All six cover every natural dimension.

## Source and scope

The production source HilbertVacuum.lean has SHA-256 `afd248859d2033c2c2c78de475bb8d7ab55d3afe006c7dd5903cab0e7bc1b5d6`. In namespace CriticalEmbedding.NewBatch04 its six public names in source order are `hardyKoszulVacuum`, `hardyKoszulVacuum_eq_tmul_single`, `norm_hardyKoszulVacuum`, `hilbertKoszulDelta_hardyKoszulVacuum`, `hilbertKoszulDelta_adjoint_hardyKoszulVacuum`, `hilbertKoszulDirac_hardyKoszulVacuum`.

The zero-fold exterior product identifies the empty blade with the original unit. The CP14 basis formula turns it into the Euclidean single at the empty set. Norm multiplicativity of a simple tensor and the unit norms of both singles yield norm one. Each summand of the differential kills the vector because contraction kills the exterior unit. Each summand of the adjoint kills it because a backward shift kills the constant coefficient single. Thus the actual Dirac operator kills every multiple of this vector. The reverse kernel inclusion requires a separate positive-degree computation.

At dimension zero, the exterior coordinate set is the singleton containing the empty blade. The vacuum vector remains nonzero and both finite differential sums are empty. The statement supplies the same positive norm and annihilation formulas in that case.

## Compiler and native evidence

| Receipt | Exit | Time | Tracked source files | Raw log SHA-256 |
|---|---:|---:|---:|---|
| `k7c-vacuum-01` | 0 | 3.679 s | 14 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `k7c-vacuum-build01` | 0 | 4.503 s | 14 | `40c672b1dc27e9a5b0a87b00cf7571119a7ce109146c7505235656d569737cda` |
| `k7c-vacuum-axioms01` | 0 | 2.288 s | 15 | `c1f1dffceec40a12b1c2f66f2e7b7ccd71dd39d0981593330fe1c2e818611d03` |

The explicit Lake build completed 2878 jobs. I recomputed all source hashes in the three before-and-after lists and the three raw log hashes. The six actual source names, the target manifest, the native query file and its six outputs agree in order. Each native closure uses precisely propext, Classical.choice and Quot.sound. K7c production and its checks remain outside the fifth packet.
