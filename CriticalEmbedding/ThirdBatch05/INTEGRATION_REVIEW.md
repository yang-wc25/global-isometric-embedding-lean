# Integration review of the marked exceptional set and equatorial deformation

The local separation estimate, compact-mark closedness criterion, and single-sphere deformation address three steps of the fixed-energy argument. Constructing the section on the moving stress bundle and comparing the two good spaces still require geometric and homological input. This review found no irreparable contradiction in the checked passage.

The source is `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex` at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, Git blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The original Stress owners retain the `BadCover`, `Equator`, `Deletion`, and discriminant obligations. [Fixed manuscript][source] · [Stress node inventory](../Stress/Phase1/Nodes.json)

## Line 1513. Closedness across the diagonal

Fix the same slow parameter throughout. At either endpoint of the pulse interval, the mark still ranges over the boundaryless compact manifold $B=\mathbb T^p\times\mathbb P(E_x^*)$. The two ambient parameter manifolds are the coefficient-sphere product and its product with the auxiliary polynomial vector space. The latter can be noncompact. Only the mark space needs to be compact in the closed-projection argument. [Lines 1481–1504][marks]

Let $R$ be the zero relation in $H\times B$, and $S$ its subset of roots with noninjective mark derivative. Continuity of the section gives closedness of $R$. In a bundle chart, changing the target frame replaces a representative $s$ by $g s$, with $g$ invertible. Its mark derivative at a zero is $g\,d_zs$, since the other term is $(d_zg)s=0$. Changing mark coordinates also composes with an isomorphism. Thus the rank test on $R$ is intrinsic. The local derivative varies continuously and injectivity is open for a finite-dimensional mark domain. This proves closedness of $S$ relative to $R$, and hence in the product.

At each root of $R\setminus S$, apply the joint strict derivative estimate in a common source chart and target frame. The finite-dimensional injective mark derivative has a positive lower bound. U1 yields a common parameter window and mark window with a positive lower bound on all same-parameter chords. After shrinking to open windows, two zeros in the window must coincide. This verifies the local uniqueness premise of K1. Apply K1 once on the whole compact $B$. A finite union of exceptional sets computed within separate coordinate patches could miss roots in different patches. The low-rank set is closed independently by the vanishing of the relevant minors. Taking its union with the K1 exceptional set gives $T$, and continuity of the incidence projection gives relative closedness of its preimage in $J$. [Line 1513][closed]

For a simple test of the diagonal, take $f(p,z)=z^2-p$ on a compact mark interval $[-1,1]$. For $p_j=(j+1)^{-2}$, the two roots $\pm(j+1)^{-1}$ merge at zero. At $p=0$ there is a single root and its derivative vanishes. The example explains the singular-root clause in the source's definition of $T$.

## Lines 1515–1522. Dimension estimates and deletion

At each nominated witness choose locally independent components before projecting. For different left lines the ambient codimension estimate is $2w-2m=2c$. For a shared left line it is $w+r_0-(2p+h-1)=n+1+r_0-2p$, using the rows at the **second** mark. For a nonzero torus component of a projective tangent direction it is $2w-(2m-1)=2c+1$. A pure left direction leads to two distinct left lines. The estimate for the preimage in $J$ retains the nominated first root, and the codimension for these three counts drops by $c$. The low-rank case in $J$ separately uses submersivity onto any fixed coefficient sphere. This requires enough named rows after omitting that coefficient, which follows from $4n-1\ge k$ on the prescribed tail. [Lines 1504–1520][counts]

The distinct-mark domain loses compactness near its diagonal. A nonzero minor in the needed rank test persists locally, and second countability gives a countable subcover of witness neighborhoods. Distinct-angle estimates need no single minor bounded below throughout that domain. The source explicitly allows Riesz readings to approach each other at coalescing angles. The implicit-function theorem supplies containing manifolds using the chosen independent equations. Their images may include points outside the exceptional set. [Lines 1452–1463][gram] · [Lines 1515–1522][counts]

To obtain homology isomorphisms in degree $j$, deletion requires $j+1<b$, where $b$ is the codimension measured on the domains of the smooth covering maps. The additional degree handles a bounding chain. A fixed boundary in the good set has a protected collar because the actual deleted set is closed. The free strata can then be perturbed transversely to the countable family of containing images. Identified simplex faces must use compatible perturbations, and local coefficients must be transported along those same homotopies. This is the separate general-position argument used on both $J$ and $H$. [Line 1522][deletion]

## Lines 1525–1533. Retraction before deletion and the proper projection

For fixed $z=(\theta,L)$, normalize the nonzero Riesz tensor to a unit axis $u_i$. E1 keeps the radius of each coefficient and multiplies its signed height by $\tau$. The unnormalized evaluation against the original Riesz tensor therefore also scales by $\tau$. The actual rows $t_i$ and fiber $W_z$ are fixed at this same mark, and the auxiliary polynomial scales by $\tau$ in the same vector space. Together these identities scale the full incidence equation by $\tau$. Changing a local unit lift of $L$ reverses the axis and its height together. E1's axis-sign identity makes the resulting coefficient independent of that choice. The deformation fixes each equatorial coefficient, and at time zero the polynomial vanishes. This gives the proposed common equator once the finite product and moving charts have been assembled. Since the homotopy fixes the mark, the orientation system pulled back from $B$ is preserved. [Lines 1525–1529][equator]

Rank can fall during the deformation. In a coefficient space of matrices with at least three rows and four columns, take $A$ with unit entries at $(1,1),(2,2),(3,3)$ and all other entries zero. With unit axis $e_1\otimes e_1$, $A$ is nonpolar of rank three. Its time-zero coefficient has just the entries at $(2,2),(3,3)$, each scaled by $\sqrt{3/2}$ to retain radius $\sqrt3$. Its rank is two. This illustrates the manuscript's order of operations on the nonpolar $J$ before deletion. Both this example and the merging roots above are consistent with the manuscript's assertions.

After removing $T$, every remaining zero lies in the nonpolar incidence because all coefficients have rank at least three. Thus $J'$ is the **full closed zero relation** over $H'\times B$. Its projection to $H'$ is proper by compactness of $B$. The unique simple mark and the incidence tangent calculation then give the proper injective immersion and its normal quotient $D_z/d_zs(T_zB)$. The analogous assertion on the undeleted open nonpolar incidence would need additional hypotheses. Thom naturality requires the transverse slice map, its normal isomorphism, and the orientation system on that quotient. [Lines 1531–1533][normal]

## Line 1535. Required degrees

| Comparison | Required inequality | Consequence |
| --- | --- | --- |
| Delete the exceptional preimage from $J$ | $n+3-c<\min(b_0,e-c)$ | Twisted homology through $n+2-c$ |
| Apply the Thom shift | Normal rank $c$ | Relative pair comparison through $n+2$ |
| Delete $T$ from $H$ | $n+3<e$ | Ambient homology through $n+2$ |
| Apply the pair exact sequences | Reduced ambient groups vanish through $n+2$ | Reduced good-space homology comparison through $n+1$ |
| Delete the remaining simple discriminant from $H'$ | $e>2$ and $c>2$ | Path and disk general position gives simple connectivity |

Here $n+3-c=p+2$ and $e>n+5$ on the source's absolute tail. Nonemptiness of the good spaces follows by point avoidance in the nonempty ambient space. One can delete $T$ first, then the discriminant which is closed in $H'$. The relative Hurewicz induction additionally uses simple connectivity and CW type. These conclusions require the smooth-image and normal-bundle calculations described above. [Line 1535][degree]

## Current Lean interfaces

| Checked declaration in `CriticalEmbedding.ThirdBatch05` | Input for the original Stress owner to supply |
| --- | --- |
| `exists_uniform_mark_chord_lower_of_bound` | One local joint strict derivative and a positive lower bound for its mark part in the chosen charts. The theorem yields the explicit half-bound with no dimension assumptions. |
| `isClosed_root_exception_parameters` | A compact mark type, closed root and singular-root relations, and local root uniqueness on a common open rectangle around every regular root. |
| `equatorialRetraction` and its height, radius, nonpolarity, sign, endpoint and continuity lemmas | Isometric coefficient and axis identifications, the finite product, scaling of the auxiliary polynomial, and descent to the incidence over the moving mark. |

The native strict checks for these declarations and their aggregated axiom queries are recorded in the first verification batch. The queried axioms are subsets of `propext`, `Classical.choice`, and `Quot.sound`. The smooth-image covers, relative Thom comparison, and main embedding theorem remain open obligations. [Native export checks](verification/exports-01/Checks.log)

[source]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex
[marks]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1481-L1504
[closed]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1513
[counts]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1504-L1522
[gram]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1452-L1463
[deletion]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1522
[equator]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1525-L1529
[normal]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1531-L1533
[degree]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1535
