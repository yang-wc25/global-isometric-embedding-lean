# Independent audit of the compact Hardy–Koszul square error

The sole public declaration in `KoszulCompact.lean` is `CriticalEmbedding.NewBatch04.isCompactOperator_hilbertKoszulDirac_square_sub_id`. Its hypothesis is positive complex dimension. Its conclusion gives compactness of the square of the actual K5 Dirac operator minus the identity on `HardyKoszulSpace m`. Its full source SHA-256 is `f1fb36ea22ff7041853e7ad243a463e08e5e392f4a3bd8bb119477d4760bb86b`.

The proof rewrites by the K6a square identity. Each of the finitely many tensor terms has the actual Hardy commutator `[S_j*, S_i]` on the left and exterior contraction by i after creation by j on the right. Compactness of the left factor is supplied by B04's proved Hardy commutator theorem. The CP16 theorem `isCompactOperator_mapL_euclidean` applies to the right source `EuclideanSpace ℂ (Finset (Fin m))`. It needs only boundedness of the exterior factor. The two finite sums lie in the submodule of compact operators, and the outer negation preserves compactness. The public declaration adds no compactness premise. Positive dimension enters the invoked K6a identity subtraction. In zero dimension the vacuum space itself is finite dimensional, but this declaration only treats positive dimension.

I independently read the six fixed CP14e, CP16 and CP17 source/check files at commit `221eb7596850b2416b6cf672b6581335b1846b23` and compared their complete bytes and Git blobs locally. CP16's actual `TensorCompact.lean` has Git blob `5e4f8ba97ba1a73b2a246783726a80b1dd09dafa`. The detailed byte and API inventory is in `CP16_CP17_REUSE.json`.

| Successful receipt | Result | Tracked source files | Raw log SHA-256 |
|---|---|---:|---|
| `k6b-compact-05` | Strict production compile, exit 0 | 22 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `k6b-build-05` | Explicit Lake build, 2886 jobs, exit 0 | 22 | `9f93ea2f862778c7c235e280462772fc7e05c7c87aaf61c3d9e573d1a7ac7f6e` |
| `k6b-axioms-05` | Fresh native query, one result, exit 0 | 24 | `8e4298eb5c1112e990df6f3c55ee7f17ac7147c42e6b5f6c63aa8e44bdb09880` |

The two strict kernel invocations used `-DwarningAsError=true`. I checked the before-and-after digest of every tracked source against the current files and recomputed each raw log hash. The one source declaration, query and native result have the same name. The native closure is exactly `propext`, `Classical.choice` and `Quot.sound`.

The failed Lake attempt `k6b-build01` and strict attempts `k6b-compact-02`, `k6b-compact-03`, and `k6b-compact-04` remain recorded, each with exit 1. The early proof encountered a type mismatch in submodule negation, then recursion-depth errors during elaboration of the actual tensor term. The successful proof makes the term families and row sums explicit and uses `set_option maxRecDepth 2048 in` only for this theorem. This elaborator option leaves the kernel-checked statement and its axiom closure intact. K6b belongs to work subsequent to the fourth packet.
