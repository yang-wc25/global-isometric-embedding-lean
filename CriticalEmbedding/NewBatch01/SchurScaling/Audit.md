# Scaling the nearby operator in a fixed Schur chart

The theorem keeps the reference operator B₀, its range section and the codomain of its residual fixed. A nonzero real scalar acts invertibly on that fixed range. The two blocks entering the middle product in the Schur formula are both composed on the left by this range equivalence. The inverse-composition formula for the totalized continuous-linear-map inverse cancels it. This calculation also covers singular pivots. The outer blocks scale by the same scalar, yielding the stated exact residual equation. The same range equivalence preserves pivot invertibility in both directions.

The source space is finite-dimensional. The ambient real inner-product target needs no finite-dimensionality or completeness assumption. A zero-dimensional range is allowed. For a general reference one must retain the nonzero scalar premise to recover pivot equivalence. For example, for the identity reference and nearby operator on the real line the original pivot is invertible, while multiplying the nearby operator by zero makes its pivot singular. This example concerns the scope of the first conjunct. The theorem can be applied pointwise when the scalar depends on a parameter. A derivative calculation or a reselected reference operator requires separate reasoning.

## Independent verification

The public header of 381 bytes agrees literally with the registered DAG. The source SHA-256 is `7411c3488abe9331205abad25ebd3d3c580d1c39e3f4f7b08031c2b65b9d3848`. Its only direct dependency is `Upgrade.RankQSchur`, whose source Git blob at the recorded package pin is `e391ae109b2133f9e20354cb6991393d1b5a10a9`. The fresh independent prefix used the previously verified PC1 object with SHA-256 `b661ec9ddfb366331cbdae76ab215d133d0c546b5bdf96d77b93093f01f58f8c`. The author's distinct canonical object and its pinned source are recorded in `Logs/production/second-input-intake.json`. Both builds produced the same target object, `dc49c51c674d79e905217f07431e0dfc68c1bf416d17f10b2dd4bd9903d6f5b5`.

Lean 4.35.0 checked the source in 2.828 seconds with an empty source log. The standalone expanded query ran in 2.013 seconds, returned the complete public type and reported only `Classical.choice`, `Quot.sound` and `propext`. Both commands promoted warnings to errors and exited 0. The author's first source attempt had an unclosed pointwise identity. Its raw error and the successful second attempt are retained. The five original independent files are in `Logs/independent/`, with receipt SHA-256 `1a48fee348b433883add04a0196f679677d66d0f5909195e2b07bc47679d5f80` and native query-output SHA-256 `6542a6d2551b064c34fe876803d212c523fc79e9a97e9cf879d115b9a86a44b2`.



## Aggregate verification

The explicit Lake build completed 2,498 jobs in 22.747 seconds,
and the default build completed 2,608 jobs in 5.694 seconds.
The standalone strict query completed in 2.975 seconds and its raw
output has SHA-256 `6542a6d2551b064c34fe876803d212c523fc79e9a97e9cf879d115b9a86a44b2`. All three commands returned exit code 0.
Every one of the 1 requested names appears once with the three standard
axioms in the standalone query. All 8 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
