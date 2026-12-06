# Independent review of the nondegenerate affine Gram level

## Pinned sources and ownership

At commit `24609a3d7ce70f92c946130ae7989a41a3e6feb6`, I read back all three published files. The returned contents agree byte for byte with the plan reviewed before publication. The initial claim search covered 601 comments in Issue 1 and the complete recursive target tree at `22fcd03a065211a384c9747eb23875d787b5e384`. The original C02.3 blueprint, its dependency record and the existing Gram check place the supplied-right-inverse identity with the original coefficient team. The new leaf adds the construction of that inverse and the rank of the actual derivative. [Claim](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460530060) · [Original C02.3 interface](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Coefficients/BLUEPRINT.md#L84-L94)

| Phase-one file | Git blob | Bytes |
|---|---|---:|
| BLUEPRINT.md | `c384ec692be4f1c257a9b4c1826fd7c84c8d77a0` | 6742 |
| declarations.txt | `2632b1404402f29f3d182304df0a3b3cc58a2e24` | 2485 |
| subgraph.json | `cf57a7693d9a6f1d6b7abce2e781cea3efcab843` | 1325 |

The manuscript commit is `60a95780c6dbbfca98a43b67b6837965cf17ff1d`. The TeX blob is `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. Lines 1038–1047 fix a real positive metric and project to an actual test plane with injective inclusion. The restricted negative metric is nondegenerate. The condition used by this matrix argument is exactly the invertibility of the prescribed right side. [Manuscript](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1038-L1047)

## Seven statement checks

| Declaration | Independent reasoning |
|---|---|
| `gramRightInverse` | Set $C=YD$ and $R=Y^{\mathsf T}G^{-1}$. Associativity and the actual equation give $CR=GG^{-1}=I$. This calculation works for singular $D$. |
| `gramTangentLift` | For symmetric $D$ and $H$, take $Z=HR^{\mathsf T}/2$. Then $ZC^{\mathsf T}=H/2$ and $CZ^{\mathsf T}=H/2$. The first term in the derivative is $ZDY^{\mathsf T}=ZC^{\mathsf T}$. The imported `Phase1Check.gramDifferential` supplies the two halves once $CR=I$ has been proved. |
| `gramRankObstruction` | Multiplication on either side cannot increase rank, so $a=\operatorname{rank}G\leq\operatorname{rank}D\leq v$. |
| `symmetricMatrix_finrank` | Self-adjointness for the identity bilinear form means $H^{\mathsf T}=H$. Unordered index pairs give one independent coordinate each, including the diagonal, for $\binom{a+1}{2}=a(a+1)/2$. This count also works in characteristic two. |
| `gramFDeriv_apply` | Differentiating $Y\mapsto YDY^{\mathsf T}$ in $Z$ gives $ZDY^{\mathsf T}+YDZ^{\mathsf T}$. The quadratic remainder is $ZDZ^{\mathsf T}$. The formula itself allows arbitrary fixed $D$. |
| `gramFDeriv_range` | For symmetric $D$, transposition interchanges the two summands. Every derivative value is symmetric. At the prescribed nondegenerate level the explicit lift attains each symmetric value. |
| `gramFDeriv_finrank` | Substituting the range identity into the symmetric-submodule dimension gives the rank of the same derivative at the same $Y$. |

The algebra uses ordinary transpose, including over complex scalars. The three calculus signatures take real scalars. When $a=0$ the empty determinant is one and the symmetric target has dimension zero. When $v=0<a$, the zero Gram matrix cannot equal a nondegenerate $G$. The signatures allow both cases. [Seven frozen declarations](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/24609a3d7ce70f92c946130ae7989a41a3e6feb6/CriticalEmbedding/ThirdBatch04/GramRegularity/declarations.txt) · [Published algebraic identity](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Coefficients/Checks/GramDifferential.lean#L8-L23)

## Physical parameters and prior counterexample

A geometric application must show which variations of the genuine numerical and raw parameters attain the required variations of $Y$, with $D$ and the ancillary data fixed. Onto projected variation in the joint parameter space is the premise at lines 1018–1031. The open numerical class with the specialized raw-fiber bounds on the actual named template is a separate required output at lines 1051–1085. [Projected variation](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1018-L1031) · [Specialization](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1051-L1085)

The earlier moving-image example addresses a different implication at lines 1322–1335 and 1465–1471. At baseline the restriction has rank 19 on a 20-dimensional image for $s>0$, and rank 18 on a 19-dimensional image at $s=0$. For arbitrarily small $t>0$, evaluating the perturbed family at $s=t$ gives rank 18 on a 20-dimensional image. This disproves persistence of the strict ninety-percent condition from those hypotheses. The padded example has ambient rank at least 398 in dimension 400. A repair requiring uniform persistence can use a fixed absolute compression-rank threshold, provided the genuine lower-rank branches pay for that stronger election. These examples supply no counterexample to Theorem 1. [Padded counterexample](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Coefficients/Continuation/PaddedMovingRatio.lean#L90-L103) · [Fixed threshold and remaining producer](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Coefficients/Continuation/ThirdAudit.md#L21-L29)

## Independent native verification

On 2026-12-06 I copied the six source files into a separate source tree and compiled them from the original `GramDifferential.lean` through `Checks.lean`. The search path contained an initially empty output directory and the pinned external dependency directories. The project build directory was excluded. Lean 4.35.0 ran each source in its own process with one thread and warnings treated as errors under the shared build lock. The source copies still matched the project files after the run.

All seven commands exited zero. The seventh compiled an independent consumer containing the seven named signature and axiom queries. It also checked the dimension of the empty symmetric target over an arbitrary field, the impossibility of a nondegenerate level when $v<a$, and rank zero for the actual derivative when $a=0$. Every public declaration header matched the frozen text byte for byte. Both query modules reported exactly `propext`, `Classical.choice` and `Quot.sound` for each of the seven theorems. [Commands, hashes, full output and independent consumer](verification/independent-native.json)
