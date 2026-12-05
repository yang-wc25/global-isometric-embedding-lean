# B01 reuse and dependency boundary

The existing root REUSE.md, full source tree, previous ten-window claim history and new batch were inspected before implementation. No shared dependency or configuration is changed.

| Asset | Revision and actual decision |
|---|---|
| Lean | Existing leanprover/lean4:v4.35.0, compiler commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc. Exact commands and output belong to the receipts. |
| Mathlib | Existing lake dependency 56a005855ea17e0b0958f73ec801ae140b0a1679. Directly reuse genuine quadratic forms, bases, rank/decomposition, splitting, polynomials, Fréchet calculus, analytic identity and inverse function theorems. |
| Parallelizable export | Existing yang-wc25/global-embedding-lean@3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b. The previous endpoint assumes parallelizability and targets s_n+1. It is not Theorem 1. Actual Upgrade.RankQSchurRank, RankQSchurDifferential and RankQLegalSchurDerivative are reuse inputs for the subsequent pencil bridge. |
| Development archive | Existing inventory pins global-embedding@e81c8183cb1d6c7ccd6ef7643fa292ec31afe991. No private archive is mirrored or added as an overlapping package. |
| Local critical-dimension proof | ivwumupy/JanetCartan@bfbed1e1b5b191c0932f05b597406dc6e9374db1, actual local embedding declarations. Its local dimension-at-least-five result does not construct the global physical reference. Existing licensing/full-endpoint audit limitations remain; no source is vendored. This local PDE result is not needed by B01's algebraic/analytic leaf. |
| Sphere eversion | Upstream 33ab3d626854a0f0f04ed5772e3102d652e96475; adapted namespaced source already occurs in the old export. No duplicate dependency is introduced and no missing K-theory result is attributed to it. |
| Original window 4 | Published Coefficients.Continuation.RectangularPivot gives actual Schur/rank equations. RectangularSchurNormal gives the actual normal differential and vertical surjectivity. Their files remain untouched and their results are not counted as B01-created proofs. |
| New batch B07 | Its general nonzero-analytic-germ and compact finite-menu producers are reused by later jet adapters. Duplicate B01 exploratory proofs are excluded. Exact published revisions must be verified before releasing that dependent packet. |

The first isolated packet directly needs only the pinned Mathlib interfaces. The unchanged lakefile and manifest still include the old export for the surrounding project. Restored generated dependency caches use the same revisions; cache restoration is distinct from proof compilation.
