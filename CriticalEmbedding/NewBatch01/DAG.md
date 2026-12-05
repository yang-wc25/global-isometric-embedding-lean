# B01: quadratic detection on actual ordinary Schur patches

This is the isolated new-batch window B01 graph, refined from its initial QD1–QD4 interfaces before each extension. It does not freeze or replace the public project DAG. Original window 6 retains SignedPencils and its P03/P04 geometry and subsequent blueprint consumers.

## Source and claim

Source: global-isometric-embedding commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 1959–1965. Current mathematical main had the identical blob at intake. Target baseline: `a862fc21c96dc7041e485a5c4f620df6d0a19391`.

Only `CriticalEmbedding/NewBatch01/` is owned here. [Initial claim](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7440928113); [actual-scope and B07 reuse update](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7441262309).

## Implemented nodes

Each row denotes genuine Lean declarations. Exact build status and hashes are recorded in receipts, not inferred from this table.

| Node | Input and output | Immediate dependencies | File |
|---|---|---|---|
| QD1 | A real quadratic vanishing on basis axes and pairwise sums is zero, including the empty basis. | Mathlib quadratic polarization and bases | QuadraticDetection.lean |
| QD2 | Every two-coordinate plane of the actual matrix/free-coordinate product has matrix rank at most two, hence belongs to rank at most r−2 for 4≤r. | Actual Matrix.rank and product standard basis | LowRankCone.lean |
| QD3a | Separate constant, linear and quadratic parts of a vanishing affine quadratic; specialize to the actual cone. | QD1, QD2 | AffineQuadratic.lean |
| QD3b | A true MvPolynomial of total degree at most r−2 vanishing on the cone is zero, via a general sparse-evaluation detector. | QD2, polynomial coefficient restriction | PolynomialDetection.lean |
| QD4a | Transport the same basis tests by a linear equivalence. | QD1 | CoordinateDetection.lean |
| QD4b | For a coordinate germ fixing zero with invertible derivative, vanishing of c+L(φ(tv))+Q(φ(tv)) along actual rays implies c=L=Q=0. Only differentiability at zero is used. | QD1, actual punctured ray limits, quadratic continuity | CoordinateGerm.lean |
| QD4c | Apply QD4b to the actual Schur cone on an actual open neighborhood of zero. | QD2, QD4b | SchurCoordinateGerm.lean |
| QD4d | Expand the original homogeneous Q(t,x); recover the entire Q, including the hyperplane t=0, from projective parts. | QD4c | ProjectiveQuadratic.lean |
| RC | Every rank≤k matrix is in the closure of the exact-rank-k stratum within any given open neighborhood, keeping the free coordinate fixed; construct a continuous rank-raising path. | Matrix transvection/diagonal decomposition | RankClosure.lean |
| RF | A finite rectangular matrix of rank≤k factors as UV through k coordinates, over any field. | Range dimension and finite-dimensional splitting | RankFactorization.lean |
| AC | An analytic function zero on a nonempty ordinary open patch vanishes on the whole rank cone in the same centered Frobenius-ball product. | RC, RF, analytic factor map and identity theorem | AnalyticRankCone.lean |
| OQ | A homogeneous quadratic on the same original projective coordinates vanishing on that ordinary patch is zero. | AC, QD4d, actual analyticity of finite-dimensional quadratics | OrdinaryQuadratic.lean |
| AS | An actual analytic submersion at zero produces an analytic inverse after linear coordinate completion, with both inverse identities and the exact derivative. | Mathlib splitting and analytic inverse function theorem | AnalyticSubmersion.lean |
| SO | Given the actual analytic matrix map S, S(0)=0 and an onto derivative, choose one open U before the test patch and quadratic. Every nonempty ordinary open patch in U detects every nonzero Q(1,x) in original coordinates. | AS, OQ | SubmersiveOrdinary.lean |
| OH | The exact ordinary stratum accumulates at the actual high node. Every genuine OpenPartialHomeomorph chart of that same stratum has nonzero germ for each nonzero original quadratic at the tested point. | AS, RC, SO, actual relative topology | OrdinaryHost.lean |
| RO | Rank≥k is open; full-rank factors give rank k; the corresponding factor locus is open. Independent stability leaf, not a required input of AC. | Rank openness and Sylvester inequality | RankOpen.lean |
| A | All exported-declaration axiom closures, exact signatures, and the genuine nonzero rank-one minor counterexample. | All included files | Checks.lean, Audit.md |

The main dependency chain is QD1/QD2 → QD4b/QD4c/QD4d → OQ, with RC/RF → AC → OQ and AS → SO → OH. All.lean imports the isolated results without changing the public theorem entry.

## Exact analytic argument and norms

The actual factor map is (U,V,y)↦(UV,y). The inverse image of the centered Frobenius matrix ball times the free-coordinate ball is open and star-convex: scaling factors by t scales their product by t². RC extends ordinary vanishing to lower ranks within the original open patch, and RF supplies a factor preimage of every low-rank matrix. The identity theorem on this single connected factor domain gives the entire cone. No unproved real Stiefel connectedness hypothesis is assumed.

Concrete Schur-coordinate consumers all use the same Matrix.Norms.Frobenius scope. CoordinateGerm remains a theorem on general finite-dimensional normed real spaces. A nonlinear pullback is never declared polynomial: zero, first and second terms are extracted by actual scaled ray limits.

## Subsequent bridges and explicit gaps

The first packet excludes exploratory FiniteJet.lean, QuadraticUnitSphere.lean and HostJetFloor.lean until their exact B07 dependencies are published and verified. B07 owns the generic analytic nonzero-germ and finite-open-cover producers; B01 reuses AngularWitness and CompactWitnessCover rather than publishing duplicate proofs. B01's distinct subsequent work is the canonical symmetric coefficient map of a genuine quadratic, its injectivity, the compact unit sphere of all such quadratics, joint continuity and the same ordinary-host family.

Current conditional statements do not produce the original final coefficient pencil, its onto Schur derivative, signed ordinary opening or an analytic ordinary-host parametrization. A genuine OpenPartialHomeomorph is chart data, not proof that the needed chart has been elected. Subsequent pencil adapters must reuse the published Coefficients.Continuation.RectangularPivot/RectangularSchurNormal and pinned export Upgrade.RankQSchurRank/derivative results.

The derivative order on an ordinary host is not at most two just because the ambient polynomial has degree two: an analytic nonlinear restriction can have arbitrarily high vanishing order. These files do not establish sublevel measure bounds, Gaussian/sign election, P02 topology, physical correction or Theorem 1.

For r=3, a nonzero two-by-two minor vanishes on the entire rank-one cone. This justifies retaining 4≤r; it is not a counterexample to the paper's large-corank construction. No parallelizability, orientation or connectedness hypothesis is added to the project target, and its target dimension is unchanged.
