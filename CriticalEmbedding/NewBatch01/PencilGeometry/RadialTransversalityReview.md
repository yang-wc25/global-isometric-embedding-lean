# Radial vectors and the actual normal-surjectivity hypothesis

This is a bounded mathematical review, not an additional Lean theorem or a
counterexample to the manuscript. The pinned manuscript is
60a95780c6dbbfca98a43b67b6837965cf17ff1d, blob
c823daa54a9eac94ac2c2fc5926082c84ab415ab.

The actual mixed-stress pencil has the symmetric reading
M(u)b evaluated on Q equal to Q(u,b). If the nonzero radial vector u were also
in the right kernel of M(u), then every angular variation of the pencil would
give zero normal reading on that particular right-kernel vector. Indeed, for
a left-kernel stress Q, the defining equation is Q(u,v)=0 for every v. Its
normal reading on the right-kernel vector u in angular direction eta is
Q(eta,u)=Q(u,eta)=0. If the cokernel is nonzero, the whole normal map therefore
cannot be onto Hom(right kernel,cokernel): that Hom space contains a map with
nonzero value on u.

This obstruction is not an omitted premise in the paper's selected good
locus. Around manuscript lines 1586-1596, outside exceptional set A it
explicitly requires u not in R_u on the nonzero-kernel strata, as well as
surjectivity of the angular Schur derivatives. Line 1590 separately bounds the
bad locus where the square reading [u squared] vanishes on all of K; line 1592
then begins the normal-map failure count after these exclusions. Line 1921
selects the real projective test plane to miss A before obtaining the signed
high node and performing the ordinary opening.

The B01 actual-pencil consumers retain the true onto normal differential as
an explicit upstream hypothesis. At their square high-corank mark the
nonzero cokernel is guaranteed by the stated rank budget. Consequently they
do not silently assert normal surjectivity at a radial-right-kernel point.
Producing the elected good high node remains the original geometric owner's
task. This review adds no hypothesis to a Lean theorem and establishes no
fatal flaw or full-paper correctness claim.

An independent review confirmed the argument and these precise source
locations. It distinguishes this obstruction from the usual radial parameter
direction: here every angular variation has zero normal value on one fixed
nonzero right-kernel vector. Evaluation on that vector maps
Hom(right kernel,cokernel) onto the cokernel, explaining the strict failure
of normal surjectivity when that cokernel is nonzero.
