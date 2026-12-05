# Independent audit of the exterior Hilbert model and finite tensor factor

CP14 identifies the complex exterior algebra with the Euclidean space on its actual ordered blades. The basis is `(Pi.basisFun ℂ (Fin m)).ExteriorAlgebra`. Under this identification, the Hilbert adjoint of left multiplication by $e_j$ is Mathlib's existing coordinate contraction `CliffordAlgebra.contractLeft (Q := 0) (LinearMap.proj j)`. The proof compares both operators on the actual basis, where insertion and deletion have the same real sign. The statements allow dimension zero.

CP15 sends $x\otimes v$ to the finite Hilbert family $(v_j x)_j$, proves that this is an onto linear isometry, and computes its inverse on a family supported at one coordinate. A complete first factor therefore makes its tensor product with the finite Euclidean factor complete. The exact assumptions allow an arbitrary first-factor dimension and an empty finite coordinate set.

| Public mathematical content | Files | Named declarations | Independent examples |
| --- | --- | ---: | ---: |
| CP14 coordinates, matrices and Hilbert adjoint | `ExteriorHilbert`, `ExteriorMatrix`, `ExteriorAdjoint`, `ExteriorHilbertChecks` | 7 theorems, 3 definitions and 1 abbreviation | 8 |
| CP15 finite right tensor factor | `TensorEuclidean`, `TensorEuclideanChecks` | 3 theorems and 1 definition | 5 |

The eight CP14 consumers check the empty blade in dimension zero, creation on the vacuum, repeated creation in dimension one, vanishing on the full top blade, contraction of the vacuum, the minus sign when deleting the second generator of a two-blade, the adjoint of contraction in the direction used by the manuscript, and complex conjugation of a scalar coefficient. The five CP15 consumers check the entire zero tensor space for an empty finite factor, the coordinate of a scaled pure tensor, inverse coordinates on a sum with possibly coincident indices, completeness with arbitrary first-factor dimension, and a literal application of `TensorProduct.adjoint_mapL` with different source and target Hilbert spaces and finite index sets. The two tensor completeness instances for that application come from CP15.

## Strict source records

The following source and raw-log SHA-256 hashes were checked against Lean 4.35.0 receipts at Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Each listed command exited zero with warnings treated as errors.

| Source | Source SHA-256 | Raw log under `Logs/` | Log SHA-256 |
| --- | --- | --- | --- |
| `ExteriorHilbert.lean` | `ed558c75faeb010069d8f859780737f872e6eec0f0537d492b3ad51a90a0a83c` | `ExteriorHilbert-ext_all01.log` | `8914fbea61b88190f7eaf80e7b731c3b318e848d8d59d3acdac8aeacccdcf9dd` |
| `ExteriorMatrix.lean` | `d514e078f669782c18746c7c5aecde6d55b40b0afa711878297e444e8f9ed246` | `ExteriorMatrix-ext_lake03.log` | `4c71594d535c106cee5952034e8ce16d69fd5d247913aae6501229f1cc7239e4` |
| `ExteriorAdjoint.lean` | `f69aec3f749d1af7b557378bab9877142b3b4c4291c5c05ea2b55d89e3bfec71` | `ExteriorAdjoint-hilbert04.log` | `b7bf169724f4656bfab84ac19ab8a31ce3bb263653950bfadd5faec00a394616` |
| `ExteriorHilbertChecks.lean` | `9425dab206a741d25a6c22dd74f391cf899418363fdca91456ae33028e5392d7` | `ExteriorHilbertChecks-hilbert05.log` | `b074e5e7d491452872660d7a82537d6c4db96439160a787283bb8fd373dc6b05` |
| `TensorEuclidean.lean` | `6ce77aaa60cd422f602eae9f58ba8abad64568c39ad9c3e58409f0de5fa4f4f3` | `TensorEuclidean-ext_post13.log` | `26d25f73187fd911901d63356386126d52a614a85ab425228acacb41c0a9ab08` |
| `TensorEuclideanChecks.lean` | `819fb5b3ad87199807217c37911873c2be5bc6d483cdbf5fd9c92ff8df84151c` | `TensorEuclideanChecks-hilbert04.log` | `df73b7a69901afd99438d5fd23316adcc5891ffeb570f87a9437dc7e702febff` |

The corrected CP14 consumer exited zero in 3.334 seconds. Its 11 axiom queries and the 4 queries in CP15's successful strict consumer each printed exactly `propext`, `Classical.choice` and `Quot.sound`. Independent inspection matched every printed name to its source query. The earlier CP14 consumer attempt reported one unused simplifier argument in the two-blade example and exited one.

## Combined prepublication Lake build

At 18:24:45 UTC on 2026-12-05, Lake started the two consumer targets and the default `CriticalEmbedding` target in one command. The raw output reports separate builds of all six modules listed above, followed by a successful build with 2,901 jobs in 17.615 seconds. The independent audit matched the hashes before and after the command for the six packet sources, the project entry point and `CriticalEmbedding.Foundations.Target`. The 15 declared names appeared exactly once each in the consumer axiom output. All 15 lists contained the same three standard axioms. Five warnings were replayed from `GlobalEmbedding.Paper.InducedMetric` and two from `CriticalEmbedding.Foundations.Target`. The packet sources produced zero warnings.

The raw log `Logs/selected-lake-hilbert_lake01.log` has SHA-256 `65c0ffa5d8a075aaab832119aad4a160d9963de939de91f2611744c60f9e2e3f`. The paired JSON records the exact command, source hashes, toolchain and timestamps. Its SHA-256 is `3e4fa011bc562969642de2d2993f1332ef451d8a00968aff01c8bcbfdae6b64a`. These results establish the prepublication state of the six sources.

The public content counted here ends at the two finite Hilbert-factor interfaces. The Hardy–sphere realization, harmonic space of the completed Koszul differential, equivariant index calculation and global embedding theorem retain their own proof obligations.
