# Finite Hilbert tensor factor

The four CP15 declarations concern Mathlib's algebraic tensor product equipped with its inner-product norm. Each uses `[RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype J]`. The finite index set belongs to the right factor `EuclideanSpace 𝕜 J`. The dimension of `H` is unrestricted.

| Declaration | Additional hypothesis | Verified conclusion |
| --- | --- | --- |
| `tensorEuclideanEquivPiLp` | None | A surjective linear isometry from the tensor product to `PiLp 2 (fun _ : J ↦ H)`. |
| `tensorEuclideanEquivPiLp_tmul_apply` | None | The coordinate at `j` of `x ⊗ₜ v` is `v j • x`. |
| `tensorEuclideanEquivPiLp_symm_single` | `[DecidableEq J]` | The inverse sends the vector supported at `j` with value `x` to `x ⊗ₜ EuclideanSpace.single j 1`. |
| `completeSpace_tensorEuclidean` | `[CompleteSpace H]` | The tensor product itself is complete. |

The isometry uses `TensorProduct.piScalarRight` to obtain both directions of the underlying linear equivalence. The proof preserves the inner product first on pure tensors and then on arbitrary pairs by tensor induction. Completeness follows in the direction from target to source. Mathlib's `PiLp.completeSpace` obtains completeness of the target from its factors, and `IsometryEquiv.completeSpace` transports that proof to the tensor product. The result is a named theorem for consumers to install locally. The construction also covers an empty index set. [Producer](TensorEuclidean.lean)

Lean 4.35.0 with warnings treated as errors returned exit 0 in 3.390 seconds at Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The before and after source SHA-256 was `6ce77aaa60cd422f602eae9f58ba8abad64568c39ad9c3e58409f0de5fa4f4f3`. [Producer receipt](Logs/TensorEuclidean-ext_post13.json)

The independent consumer passed all five examples under the same strict settings in 2.775 seconds. It checked the empty finite factor, a scaled coordinate vector, an inverse on two supported coordinates, completeness for arbitrary complete `H`, and the adjoint formula for maps between separate tensor products. The adjoint example obtains both tensor completeness instances from CP15. All four axiom queries reported exactly `propext`, `Classical.choice`, and `Quot.sound`. The verified consumer source SHA-256 was `819fb5b3ad87199807217c37911873c2be5bc6d483cdbf5fd9c92ff8df84151c`. [Consumer](TensorEuclideanChecks.lean) · [Receipt](Logs/TensorEuclideanChecks-hilbert04.json) · [Axiom output](Logs/TensorEuclideanChecks-hilbert04.log)

The selected Lake build rebuilt both CP15 modules together with the four basic CP14 modules and completed 2,901 jobs in 17.615 seconds with exit 0. Its transcript records the CP15 producer and consumer as built and repeats all four CP15 axiom queries. [Lake receipt](Logs/selected-lake-hilbert_lake01.json) · [Build transcript](Logs/selected-lake-hilbert_lake01.log)
