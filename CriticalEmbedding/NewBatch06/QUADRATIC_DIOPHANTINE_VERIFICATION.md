# Quadratic target and common shifted occupation floor

For each fixed rational q, H22 uses the existing irrationality and integer quadratic equation for q+sqrt2, then calls Mathlib Liouville once. Its positive epsilon depends on q and precedes every positive natural denominator and integer numerator. H23 calls H22 once and the original shiftedCurlFloor_of_diophantine to obtain c*epsilon/(a+1)^2 as the common lower bound for the same signed values on their exact ratio locus. Parameters and both occupation indices are universally quantified after epsilon. The statement allows an empty locus and does not assert a single arithmetic constant for all q, or arithmetic nonresonance at every time in a continuous spectral interval.

## Actual exact-name verification

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.065 s |
| lake-explicit | 0 | 4.109 s |
| lake-default | 0 | 1.926 s |
| strict-axioms | 0 | 2.026 s |

All commands used the pinned Lean4.35.0 and the original shared compiler lock. The explicit target and the default Lake build actually ran. The strict check was a fresh -j1 -DwarningAsError=true Lean process. Existing upstream Lake advice stays in the complete raw output. The default root only defines the unrestricted main theorem proposition; it does not prove Theorem1.

## Immutable checked sources

| Source | SHA-256 before and after |
|---|---|
| QuadraticDiophantine.lean | `12a3d667b63f70eb2b448f7bb3d90d7ca2afe6ca55b7ca5f16a16ab1f28b3fb1` |
| QuadraticDiophantineChecks.lean | `383ec923ee7c4cece3d66f9980fc2f35dd24431e07171b95ca4ff32ad675be14` |

Exactly 2 full signatures and 2 transitive axiom queries matched the required declarations. The union is propext, Classical.choice and Quot.sound, with no missing or extra names.

Raw output: logs/20261205T202918.579154Z-quadratic-diophantine-prepublication/.
Result SHA-256: `cb996f4173fe0d37610e39f1619e4910e119549e168b3825ae22900c8f61f00a`.
Strict log SHA-256: `075a6159076a1f9a3d5c50658b534a4679f29a3b042af483d26b4405087580c0`.
Independent review: QUADRATIC_DIOPHANTINE_AUDIT.md, SHA-256 `8ebae0bd0bad257a57c88a514301892e544c19668ffdd2fc8fa41f96d1e81343`.

Publication and downloaded rebuilding are recorded only after they actually occur. These exact-name scopes stay separate from H25/H26/H27 and from the unrestricted main theorem.


## Twelfth downloaded combined recheck

The same published declarations were included in the ten-name downloaded
combined recheck at commit 7170a6bf73ce656de91a95354f95de7cc25feb16.
See PHYSICAL_CLOSURE_VERIFICATION.md and the preserved first ENOSPC attempt.
The second attempt used a new empty build target; all four commands exit 0
(0.114 / 149.256 / 6.198 / 2.327 seconds), with only standard axioms.
