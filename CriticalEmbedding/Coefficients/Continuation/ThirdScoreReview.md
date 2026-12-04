# Fixed score lists, moving directions and rank thresholds

The reference is the critical-dimension manuscript at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`. Lines 1395 and 1436–1463 use the original masked scores on the held kernel, with each score evaluated at the same mark as that kernel.

## One floor through the label choices

On a compact set of marks, first bound the zero masks and prove that every baseline sublist of size $k_0$ detects a nonzero vector in the actual held kernel. For continuous held operators, rows and masks in a finite-dimensional ambient chart, `compactAllMaskedListFloors` obtains a positive floor for each completed list of size $k_1$ and takes a common positive lower bound over these finitely many lists. The resulting $κ$ works for every such list, every mark and every vector in the corresponding kernel. No selected list has to vary continuously. [All fixed lists](AllMaskedListFloors.lean)

For the two integer batches, full spark gives at least $4n-p+1$ nonzero material derivatives of the actual lifted characters whenever the material direction has nonzero image under the slow derivative. Every such direction has a subset of exactly $k_1$ active labels. Applying the preceding floor to this subset and including the other nonnegative squares proves the same $κ$ bound on the entire active set. These masked rows, restricted to the held kernel at the mark, span its dual. The bound is uniform over positive physical scales and eligible directions. [Varying labels](StrongPhysicalDetection.lean) · [Actual masked scores](PhysicalMaskedScores.lean)

For a smaller fixed list $s$, `compactCompletedMaskedScores` chooses a genuine $k_1$-label completion $t$. Inside the current kernel of dimension $w$, take the joint kernel of the added rows $t∖s$. Its dimension is at least $(w+|s|)-k_1$, with natural subtraction after the addition. On that subspace the two sums of squares are equal term by term after deleting the zero contributions. The smaller list retains the original $κ$ there. Its row-span bound uses the stress module's `second_mark_rank_of_named_gram`. This batch proves the large-subspace quadratic inequality. The count of eigenvalues above the threshold requires a spectral argument. At two approaching angles there is no claim here about a positive distance between distinct scalar Riesz representatives. [Completed lists](CompletedMaskedScores.lean) · [Second-mark rank](../../Stress/SecondMarkRowRank.lean)

## Exact budgets

Natural division gives $p=⌊n/20⌋$, $L=⌊7n/5⌋$, $k_0=(123n+39)/40$ and $k_1=(31n+9)/10$. Given an absolute $C$ and the geometric loss bound $D^2≤Cn$, `absoluteScoreBudgetTail` takes $n_0(C)=\max(100,6400(C+1))$. Its first conclusion is exactly $k_0+D≤k_1$, the budget consumed by the masked floor. Its other conclusions give $2p+8<(2n-1+L)-k_1$ and $k_1<4n-p+1$. The geometric proof of the absolute $C$, the baseline exclusion and its realization on the held bundle are inputs. [Absolute score budgets](AbsoluteScoreBudgets.lean)

## Scope of the rank obstruction

Lines 1322–1335 test the restriction rank against the dimension of the current image on each rank chart. Lines 1465–1471 invoke persistence under a particular coupling. A continuous matrix family shows that the chartwise relative test alone can fail to persist on any parameter neighborhood over compact marks. In dimension 400, the register has 20 columns. The image dimensions on $s=0$ and $s>0$ are 19 and 20, and the baseline ranks of the actual bilinear pullback are 18 and 19. Adding the 380-dimensional identity keeps the ambient form rank at least 398, above the required 388. For the translated form indexed by $s-t$, every neighborhood of $t=0$ contains a positive $t≤1$. At the mark $s=t$, the pullback has rank 18 on a 20-dimensional image and the strict ninety-percent inequality fails. This example implements these rank hypotheses. It does not model the dimension and geometry of the manuscript's stress bundle, the elected measurements or their actual coupling. The inference at issue is uniform persistence from the cited relative rank conditions. [Bilinear compression](MovingBilinearCompression.lean) · [Compact-interval perturbation](MovingRatioNonopen.lean) · [High ambient rank](PaddedMovingRatio.lean)

A different sufficient hypothesis has a checked compactness argument. If all symmetric baseline matrices on a compact marked set have rank at least one fixed integer $k$, then a single parameter radius preserves a positive margin on some principal minor of order at least $k$ at every mark. The minor and its order may change with the mark. The geometric election of this fixed threshold for the actual matrices remains open. [Principal-minor margin](CompactPrincipalMinorMargin.lean)

## Build evidence

| Target | Final build | Earlier attempt |
| --- | --- | --- |
| Fixed lists, tail budgets and fixed-rank compact margin | [All lists](Logs/third01-AllMaskedListFloors.log), [budgets](Logs/third01-AbsoluteScoreBudgets.log), [margin](Logs/third01-CompactPrincipalMinorMargin.log) | Each passed its recorded first build. |
| Strong physical counts and masked kernel scores | [Physical scores](Logs/third02-PhysicalMaskedScores.log) | [First attempt](Logs/third01-PhysicalMaskedScores.log) compiled the counting dependency and reported an elaboration error in the span proof. |
| Actual compressions and relative-rank instability | [High-rank example](Logs/third05-PaddedMovingRatio.log) | [First interval attempt](Logs/third01-MovingRatioNonopen.log), [second interval attempt](Logs/third02-MovingRatioNonopen.log), [first padded attempt](Logs/third03-PaddedMovingRatio.log). The interval result passed in the third run. |
| Completed small-list kernel and rank | [Completed scores](Logs/third06-CompletedMaskedScores.log) | The direct target passed its first recorded build with 2510 jobs. |

The successful declarations in these logs use only `propext`, `Classical.choice` and `Quot.sound`.
