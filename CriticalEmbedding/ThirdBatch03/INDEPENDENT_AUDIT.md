# Independent review of the short-support rank tests

The five public declarations were checked in Lean 4.35.0. The declaration text agrees with each header at phase-one commit `32d12f687fa5d20aa58f3775a057953751a44e15`. A fresh Lean process imported the new aggregate and printed the fully expanded signatures and transitive axiom lists for all five declarations. Each has declaration kind `theorem`. The arithmetic bound uses `propext` and `Quot.sound`. The other four also use `Classical.choice`.

## Mathematical review

The rectangular proof fixes one family of matrices and uses its actual rank at each bad mark. Its ordered row and column pivots extend to separate permutations. Regrouping and these permutations preserve rank and give a surjective linear readout. On each single-pivot bad set, its rank bound and the index inequality imply that this mark satisfies the original deficient-rank hypothesis. The differentiability argument therefore uses parameter surjectivity only where the caller supplied it. The union of all such projected incidences is null, and it contains the projection of every deficient mark. The empty rank-zero pivot is among the choices.

The kernel proof restricts a supported vector to its actual column set. Its coordinates outside that set vanish, so the restriction is an injective linear map into the kernel of the column submatrix. Rank-nullity bounds the dimension of this supported kernel. For two short nonzero null vectors the proof uses the union of their supports, whose cardinality is at most twice the budget. It invokes the submatrix hypothesis only when this union has at least two elements. The published proportionality theorem then supplies a nonzero scalar taking the first vector to the second.

The strict arithmetic threshold pays for every permitted rank. For a 1-by-2 matrix the bad rank-zero stratum has codimension two in matrix space, which exceeds the one-dimensional host. If the strict threshold were relaxed at material dimension four, two supports of size two could instead give four columns and rank two, whose codimension four equals the host dimension.

## Native evidence

`Checks.lean` has five independent consumers of the complete published types and six additional boundary checks. They cover zero or one column on hosts of arbitrary dimension, the rank-zero pivot in width two, the strict threshold, one supported column for arbitrary row type, zero support budget, and the direction and nonvanishing of the proportionality scalar.

| Command or input | Result |
|---|---|
| `lake env lean -j1 -DwarningAsError=true CriticalEmbedding/ThirdBatch03/Checks.lean` | Exit 0 after making the one-column example’s finset-to-set conversion explicit |
| `lake build CriticalEmbedding.ThirdBatch03.Checks` | Exit 0, 3128 jobs reported |
| Fresh import with `#print sig` and `#print axioms` | Exit 0, five theorem signatures and five axiom lists |
| Earlier strict attempts 01 and 02 | Exit 1 in the one-column example, with the original errors preserved |

The source and log SHA-256 values, actual commands and UTC times are recorded with the raw output. [Independent receipt](Logs/Independent/receipt.json) · [Fresh query](Logs/Independent/FreshAudit.lean.txt) · [Fully expanded output](Logs/Independent/audit-fresh-sigs-axioms.log)

This verifies the local matrix and sparse-kernel bridges. Applying them to the manuscript still requires selecting the shared numerical and smooth data and establishing submersion for every permitted actual short list. The prescribed-metric endpoint remains open.
