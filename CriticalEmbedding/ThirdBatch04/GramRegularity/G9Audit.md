# Independent review of the conditional real affine Gram incidence

The sole new theorem `gramAffineBadProjectionNull` has exactly the public header frozen in commit `49a027ffa94a282ffe89fb7d72fb12d05785ea1e`. I compared the source header byte for byte with the frozen text. The theorem applies on any open subset of the product of the parameter space and the space of marked variables. At every violating level point, its lift hypothesis requires a single parameter direction that fixes both ancillary matrices to first order and realizes the prescribed rectangular variation. The conclusion gives zero outer volume for the parameter projection of the actual bad set. [Frozen header](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/49a027ffa94a282ffe89fb7d72fb12d05785ea1e/CriticalEmbedding/ThirdBatch04/GramRegularity/incidence-declaration.txt)

The normal equation is $E((D,G),Y)=YDY^{\mathsf T}-G$. Its polynomial entries give smoothness. At a level point with $D$ symmetric and $G$ invertible, the derivative along $(0,Z)$ is the derivative of the fixed-$D$ Gram map at $Y$. Thus the inverse image of $\ker dE$ under the right inclusion equals that derivative's kernel. The previously proved rank $a(a+1)/2$ and rank–nullity give the vertical codimension required by the original ancillary incidence theorem. The original theorem consumes the same lift and the strict inequality between the dimension of the marked variables and the vertical codimension. This application does not require measurability of the projected set. [Vertical kernel and application](Incidence.lean) · [Original avoidance theorem](../../Coefficients/Continuation/AncillaryIncidenceNull.lean)

When $a=0$, the strict dimension hypothesis is impossible. When $v<a$, the level set is empty by the rank obstruction. An application to an actual family must establish the common-direction lift and count every marked variable. Specialization to a common numerical open set on the permitted template graph remains a separate mathematical step. [Numerical specialization in the manuscript](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1051-L1085)

## Native verification

The independent run started with an empty object directory and excluded the canonical target project's object path. It compiled four modules from the pinned globalEmbedding source, the two original ancillary modules, the original Gram check, the three Gram regularity proof modules, the new incidence proof, the updated import and query modules, and a separate consumer. All 14 native commands ran one at a time under the shared lock with warnings treated as errors and exited zero. The first driver was stopped while it waited for the lock. The remaining commands then ran as one serial batch on the same prefix. The source copies still matched their originals at completion.

| Source | Verified Git blob |
|---|---|
| Incidence.lean | `1f24ac061a21b149d8b9ed8f4bd1a52665b19c65` |
| All.lean with the incidence import | `ced089c72e856f78fd901d97b7efb71f7a2baf54` |
| Checks.lean with eight queries | `6edc6c32d22e8904e14404124b04b145fd0cbaf4` |

The updated query module printed the types and axiom dependencies of all eight declarations. Each returned exactly `propext`, `Classical.choice` and `Quot.sound`. The separate consumer applied the new theorem at its complete frozen type and independently obtained the same three axioms. The earlier seven-theorem run records its own entry-point hashes. [Full native commands, input hashes, output and consumer](verification/independent-g9-native.json) · [Earlier seven-theorem verification](Audit.md)
