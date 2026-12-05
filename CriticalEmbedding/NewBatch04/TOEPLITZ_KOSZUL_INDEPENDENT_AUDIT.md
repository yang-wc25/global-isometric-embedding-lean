# Independent audit of the fifth Toeplitz and Koszul packet

Eight production sources contribute 30 distinct public declarations. The combined Lake build passed all 3244 jobs. The fresh 30-name native query matched the public declarations exactly, in source order. Every axiom closure consists of propext, Classical.choice and Quot.sound.

## Source and target coverage

| Production source | Public names | SHA-256 |
|---|---:|---|
| `PolynomialSphereEvaluation.lean` | 7 | `ae57343aefe3e990d1c7473446526a355aa7e3d7d5e5a389d9067d426dfbd429` |
| `PolynomialSphereGram.lean` | 3 | `9320a185ce2e6871f2bfbaa41c6cd4a0727d69fe4ffba3a371583eab6fde9a2e` |
| `SphereHardyUnitary.lean` | 7 | `16b068f7fd540104b3ba839133f7d742cc0410f05d001bf477ce2252f71b93ee` |
| `SphereMultipliers.lean` | 3 | `22c82acf41374e8b1a90eb0b7ee0e419a7914ab4404a3754e98726f1d1b45e78` |
| `SphereToeplitz.lean` | 4 | `4ddf0f304736056499d2fcef87bd1fa984d8e0e7d9b95a457aa035bad4742270` |
| `SphereCoordinateShift.lean` | 3 | `d7d4caec568d7f4feb5a207a219856dc9df07b29ddf51b274bfefc33b8fe33ef` |
| `KoszulSquare.lean` | 2 | `c91a1a3473238698356552d5871587b19f9f3ffea0d51b320faaa9c61ff25cf3` |
| `KoszulCompact.lean` | 1 | `f1fb36ea22ff7041853e7ad243a463e08e5e392f4a3bd8bb119477d4760bb86b` |

I enumerated the public declarations from the eight source files and recomputed each source digest. The names agree with the combined target manifest, all 30 query lines and the actual native output. Concatenating the independently reviewed M4, M5, K6a and K6b target lists also gives those same 30 names in order. The individual counts are 17, 10, 2 and 1. The prior four packages account for 239 unique declarations, bringing the cumulative count to 269 upon publication of these 30.

## Mathematical scope

M4 identifies the actual holomorphic polynomial closure in the normalized positive-dimensional sphere L² with the normalized coefficient Hilbert space. M5 compresses actual continuous-symbol multiplication to this very closure, proves the supremum-norm bound and identifies every coordinate compression with its actual weighted shift on the full space. M4 and M5 use the same sphere probability and the same coefficient unitary.

K6a expands the square of the self-adjoint K5 Dirac operator on its full Hardy–exterior tensor Hilbert space. The commutator indices are j,i and the exterior factor is contraction by i after creation by j. Subtracting the identity in positive dimension gives the negative finite error sum. K6b invokes B03 CP16 on these precise summands, then uses closure of compact maps under finite sums and negation. The sole K6b declaration has no compactness hypothesis. Its local maxRecDepth 2048 setting is scoped to that theorem.

The raw K6a square formula includes zero variables. K6a identity subtraction, K6b and the sphere Hilbert results assume positive dimension. In dimension one the square error is minus the projection onto the constant empty-blade vector. Neither the completed harmonic kernel nor the Fredholm index is established by these 30 declarations.

## Combined verification

| Receipt | Exit | Time | Tracked source files | Raw log SHA-256 |
|---|---:|---:|---:|---|
| `toeplitz-koszul-build01` | 0 | 4.094 s | 39 | `46aceed1722a71902bcc3b4082b773272ffe4f78156dcf2fde3f4a2833ab6fd6` |
| `toeplitz-koszul-axioms01` | 0 | 2.399 s | 38 | `0eb8793880f4c732a27bdf603b1ae247e6b829a41fcd023e6a7a543f25f6d4af` |

I recomputed both raw log hashes and every input hash recorded by the combined receipts. Before, after and current bytes agree in both source closures. The detailed supporting audits are M4_INDEPENDENT_AUDIT.md, M5_INDEPENDENT_AUDIT.md, K6_INDEPENDENT_AUDIT.md and K6B_INDEPENDENT_AUDIT.md. This document records the combined build and native verification. Publication and subsequent isolated checks use separate evidence.
