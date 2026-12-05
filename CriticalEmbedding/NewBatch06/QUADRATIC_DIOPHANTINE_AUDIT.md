# Independent review of the quadratic Diophantine estimate

For each rational q the target α=q+√2 is irrational. If q=m/d in lowest terms with d>0, it satisfies the integer polynomial (dX−m)²−2d², whose leading coefficient d² is positive. The proof uses the established irrationality and integral-equation declarations and applies Mathlib's `Liouville.exists_pos_real_of_irrational_root` to a nonzero polynomial of degree exactly two.

Mathlib gives K>0 with 1≤j²|α−i/j|K for all integers i and every positive natural denominator j. Its parameter b ranges over all natural numbers, and j=b+1 covers j=1 as well. Multiplication by j gives |jα−i|≥(1/K)/j. Since j≥1 this implies the advertised ε/j² bound with ε=1/K. The same ε works for every numerator and denominator at the fixed q. The theorem permits dependence on q and the target may have either sign.

For the shifted-occupation theorem, S is any subset of any type P, including the empty subset. On S the hypotheses require m(p)<0, c≤|m(p)| with c>0, and an exact ratio λ₊(p)/|m(p)|=α. The proof takes ε from the preceding theorem before specializing p or either natural occupation. The existing `shiftedCurlFloor_of_diophantine` applies with j=a+1 and i=b+1. Multiplying the bound by |m(p)| and then using c gives the common positive lower bound cε/(a+1)² for the magnitude of (a+1)λ₊(p)+(b+1)m(p). The same positive numerator works on the entire stated locus; the lower bound decreases with occupation a. No regularity or compactness assumption on P or S is needed.

## Individual compilation

Both declaration headers matched the pre-implementation plan byte for byte. The source `QuadraticDiophantine.lean` had SHA-256 `12a3d667b63f70eb2b448f7bb3d90d7ca2afe6ca55b7ca5f16a16ab1f28b3fb1` before and after its first run. The explicit Lake build exited 0 in 5.286 seconds, and the separate Lean invocation with warnings treated as errors exited 0 in 2.071 seconds. The individual report SHA-256 is `420e5b65d41ee50177fe6b500724689080b1f79af1e6c486132cf31ffd694aa0`. [Production build and strict compile](logs/attempts/20261205T200948.470667Z-QuadraticDiophantine-lake-strict/result.json)

## Full verification

The version check, explicit Lake build, default Lake build and fresh strict Lean check all exited 0. The respective elapsed times were 0.065, 4.109, 1.926 and 2.026 seconds. The independent readback reproduced every source digest before and after verification.

| Source | SHA-256 |
|---|---|
| QuadraticDiophantine.lean | `12a3d667b63f70eb2b448f7bb3d90d7ca2afe6ca55b7ca5f16a16ab1f28b3fb1` |
| QuadraticDiophantineChecks.lean | `383ec923ee7c4cece3d66f9980fc2f35dd24431e07171b95ca4ff32ad675be14` |

The fresh log printed exactly two signatures and two axiom reports. Each declaration used exactly `propext`, `Classical.choice` and `Quot.sound`.

- `CriticalEmbedding.NewBatch06.exists_quadraticSurd_diophantine_bound`
- `CriticalEmbedding.NewBatch06.exists_uniform_quadratic_shifted_floor`

The report SHA-256 is `cb996f4173fe0d37610e39f1619e4910e119549e168b3825ae22900c8f61f00a`. The fresh strict log SHA-256 is `075a6159076a1f9a3d5c50658b534a4679f29a3b042af483d26b4405087580c0`. [Verification report](logs/20261205T202918.579154Z-quadratic-diophantine-prepublication/result.json) · [Fresh signatures and axioms](logs/20261205T202918.579154Z-quadratic-diophantine-prepublication/strict-axioms.log)
