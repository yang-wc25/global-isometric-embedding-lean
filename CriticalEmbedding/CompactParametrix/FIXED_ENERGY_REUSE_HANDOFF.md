# Electing smooth coefficients at fixed energy

Original Stress owns the election in manuscript lines 1479–1562. Its phase-one graph separates the fixed-parameter comparison, enlarged endpoint, lifted paths, open-section theorem and final smooth section. The published fragments already handle compact marks and persistence of a supplied surjection. An elected section can then be uniformly approximated by smooth sections in its original bundle. Constructing the continuous section still requires the comparison and the dimension-sensitive selection argument. This handoff adds no Lean declarations.

## The section required by the manuscript

Let $Y=M\times[0,1]$, $d=n+1$ and $Z=Y\times\mathbb T^p$, with $p=\lfloor n/20\rfloor$. At every slow parameter $y=(x,s)$ the same coefficient $A_i(y)\colon\mathbb R^4\to E_x$ must work at every angle. Its four-column Frobenius norm in the energy coordinates equals the prescribed smooth positive radius $R_i(y)$. The conclusion requires rank at least three at every label and surjectivity of the actual map

$$
C_A(y,\theta)=\sum_i A_i(y)r_i(\alpha_i(\theta))\otimes t_i(y,\theta)\colon
W_{y,\theta}\longrightarrow E_x.
$$

Here $W$ is the kernel of the named held quotient. Its rank is $2n-1$, and the rank of $E$ is $n-1$. The positive lower bound is for the adjoint of this compression, using the induced inner product on the actual held kernel $W$ and unit vectors in the target fiber. The compression itself has a nontrivial kernel and is not bounded below on all of $W$. Its domain and rows can vary with the mark. The radius is a norm on all four energy columns, and the stability of the compression uses the operator norm on its displayed domain and codomain. The source includes the whole closed pulse interval and allows disconnected, nonorientable $M$. [Manuscript at the pinned revision, lines 1479–1562](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1479)

## The continuous election

1. At fixed $y$ write $i\colon G_{\rm small}(y)\to G_{\rm large}(y)$ for inclusion with zero auxiliary polynomial. For the chosen enlarged endpoint $e_y$, the required space consists of pairs $(a,\gamma)$ with $a\in G_{\rm small}(y)$, $\gamma(0)=i(a)$ and $\gamma(1)=e_y$. This is the homotopy fiber over $e_y$. The initial point varies, and extracting it provides the unknown coefficients. The simple discriminant has codimension $c=n+1-p$, which is below $\dim Y$ when $p>0$. The manuscript derives the required relative connectivity from deletion of exceptional strata, a Thom comparison with the orientation local systems, and relative Hurewicz. These steps concern the inclusion. A dimension count for one good set supplies neither the pair comparison nor its path-fiber conclusion. The enlarged endpoint also uses cancellation of the held trivial factors, a reference epimorphism, a finite Fourier approximation on the actual moving kernel and domination by a scaled polynomial.

2. The path lift imposes $h_i(1)=0$ and $h_U(0)=h_U(1)=0$. It forms $v_i=A_i^e+\Pi_i h_i$, $A_i=R_i v_i/\|v_i\|$ and $u(t)=tu^e+\Pi_U h_U(t)$. With the chosen isometric embeddings understood, interpolation to the canonical lifts $A_i-A_i^e$ and $u-tu^e$ keeps the projected coefficient on its positive ray and keeps the polynomial fixed. This gives the proposed retraction once the continuous finite-dimensional realizations, projections and path maps are supplied. At $t=0$ the auxiliary polynomial vanishes. For openness the existing `Stress.Phase1.compactMarkedEvaluationOpen` accepts an actual continuous evaluation and a compact mark space. The related `compactMarkedConditionOpen` handles a condition already expressed in the product. Mathlib supplies continuous evaluation on continuous maps under `LocallyCompactPair`, applicable to the time interval. These results remove a compact universal quantifier after the path formulas have been shown continuous.

3. The base has dimension $d=n+1$, hence the lifted fibers must be nonempty and $n$-connected. The manuscript uses $d+1$ colors, closed cores with interiors covering, and face-compatible extensions over cones in each fixed good fiber. Compactness of each cone image preserves its condition nearby. The fine triangulation and the distinct colors of barycentric vertices then assemble the section. A triangulation of this base of the required dimension, compatible extensions and their assembly remain inputs to formalize. `Stress/Phase1/Nodes.json` records `OpenSection` with an empty verified-fragment list. The checked dependencies contained no ready theorem for this open relation with nonconvex fibers. Mathlib's `HasOpenLowerSections.exists_continuous_selection` and `LowerHemicontinuous.exists_continuous_selection` require convex values. The Sphere Eversion adaptations `inductive_construction` and `relative_inductive_construction_of_loc` require a local improvement operation, so applying them would still require constructing the extensions. [Mathlib selection hypotheses, lines 67 and 108](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Semicontinuity/Michael.lean#L67)

The paper realizes the coefficient bundles isometrically in finite trivial real bundles using orthonormal frames and squared smooth partition weights. Original #6's published `bundleEmbedding`, `bundleRetraction` and `splittingProjector` provide continuously varying **complex-linear** splittings and an idempotent. Their stated data provide no real smooth isometry or orthogonality for the prescribed metric. Stress's real supported spanning sections provide a different input to a finite-dimensional realization. Identifying the metric projection and tracking normalization in the original fiber remain the owner's construction.

## Smoothing after a continuous election

The successive operations below all take place in the same actual coefficient bundle over $Y$. The bundle model must carry the four-column energy metric, and the base must supply the finite-dimensional Hausdorff, sigma-compact manifold-with-corners instances needed by the partition theorem. The compact case includes the endpoints in the approximation.

1. Fix a continuous elected section $A_i$ from the initial path and a positive uniform tolerance $\varepsilon$. Use the convex targets $t_i(y)=\{v\mid\|v-A_i(y)\|<\varepsilon\}$ in each fiber. Original Stress's `exists_finite_supported_spanning_sections` supplies smooth fiberwise spanning fields. At one anchor $y_0$, express $A_i(y_0)$ by their linear combination, then use those fixed coefficients nearby. The resulting smooth section agrees at the anchor. Continuity of subtraction and the given fiber metric puts it in the ball on a neighborhood. B05's published `exists_smooth_section_positive_pairing` implements exactly this anchored spanning-field construction for half-space targets. Instantiating Mathlib's `exists_contMDiffSection_forall_mem_convex_of_local` with the balls instead gives a smooth $B_i(y)$ in the correct fiber within the chosen tolerance. The public B05 conclusion of positive pairing by itself supplies no quantitative approximation. Mathlib's `Continuous.exists_contMDiff_approx` acts on a map with fixed vector codomain. [Mathlib's bundle-valued convex selection, lines 593–604](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/PartitionOfUnity.lean#L593)

2. Choose the tolerance below every positive radius on the compact base for the finitely many labels, handling the empty base separately. Then $B_i$ is nonzero. Set $A'_i=(R_i/\|B_i\|)B_i$. This is smooth by the fiberwise inner product, smooth square root off zero, reciprocal and scalar multiplication, exactly the operations used by B05's `exists_smooth_unit_section_in_same_hemisphere`. Its Frobenius norm equals $R_i$, and in each fiber

   $$
   \|A'_i-A_i\|\le |R_i-\|B_i\||+\|B_i-A_i\|
                   \le 2\|B_i-A_i\|.
   $$

3. Make this tolerance small enough for both open conditions. Rank at least three can be witnessed by three independent columns locally. In Mathlib `isOpen_setOfPred_linearIndependent` applies to such a finite tuple in fiber coordinates. Compactness then yields a common neighborhood, or one can carry the positive third-singular-value margin explicitly. For the sum use the joint bound on the actual marked map. Each error term is bounded by the coefficient error times the norms of the evaluation column and the restricted row. Finite summation and compactness make the bound uniform. Positive label-dependent rescaling preserves each coefficient rank but alone yields no surjectivity estimate for their sum. Stress's `exists_uniform_bundle_kernel_adjoint_floor` takes actual bundle-map continuity and surjectivity of both the held quotient and the compression restricted to its kernel, over compact marks. It returns a positive lower bound for that same restricted adjoint near the reference parameter. This is the persistence step once the hypotheses are supplied. `compactPositiveFloor` likewise consumes positivity of a continuous scalar already established. Original `exists_fixedEnergy_compression_path` and `coefficientSpherePath_rank_interval` give one-parameter local variation of supplied data. [Mathlib finite-independence openness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Module/FiniteDimension.lean#L324)

## Published and working sources

The repository reference is `7feced08c68e50c63f8d924df8c46480442fe0b4`. The following paths under `CriticalEmbedding/` were checked against their Git blobs at that revision. The manuscript blob is `c823daa54a9eac94ac2c2fc5926082c84ab415ab` at its separate source commit. Mathlib is pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`. The Sphere Eversion adaptations used for comparison are in `src/Foundations/GlobalEmbedding/External/SphereEversion/InductiveConstructions.lean`, lines 70 and 202, of globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The SphereEversion asset pin is `33ab3d626854a0f0f04ed5772e3102d652e96475`.

| Published path | Git blob |
| --- | --- |
| `Stress/Phase1/Nodes.json` | `09df8aff933d0c8a5cd1846f8e47f6e5d65483aa` |
| `Stress/Phase1/Proofs.md` | `774b5b020a0dc5447ac80ddbcde883258722814b` |
| `Stress/Phase1/TopologyChecks.lean` | `7f95a54d77b5ffcca499d926bcbb31920327236e` |
| `Stress/BundleSupportedVariations.lean` | `567e1c4a603ed944e47a091c55a3c175354405c1` |
| `Stress/BundleKernelConorm.lean` | `39f81304a53bf8f48cf528e35bca8dff714cc8a3` |
| `Stress/KernelSurjectivityPersistence.lean` | `e5e1f814fedc447814ceffac47632d0bdd76d91a` |
| `Stress/SphereCompressionPath.lean` | `e185d6c7f8699e73b80dab79fafe4a41220bcfda` |
| `Stress/SphereRankWindow.lean` | `7ebbe10e4060284782c5863ada2c1b54a69f809b` |
| `NewBatch05/HemisphereApproximation.lean` | `3be137abb09c67c737819b630628a77b58025fcb` |
| `NewBatch05/SmoothBundleIsomorphism.lean` | `8b417e4f9edb2ec45e20c4f393e15af6f772c687` |
| `SignedPencils/P02/BundleSplitting.lean` | `395a7a7d27b4e77c61812f3e50ed4d0eb630b072` |
| `SignedPencils/P02/BundleComplement.lean` | `5cefab01f343cea835056ea01ff6f1fada63f12c` |

The B05 worktree contained `NewBatch05/CompactMetricFloor.lean` (SHA-256 `6fc72d3b399e1f6431d41bb52a19b786c38bccc219cad97455239499176c7148`) and `NewBatch05/PrescribedMetricFloor.lean` (SHA-256 `4dac8743af7a9c2255874ef74a8586781745cc4293885534129a8aed25e7be79`). Both paths were absent at the fixed public revision. The former consumes surjectivity on the actual held kernel at every mark. This review records the source shape only. Original Stress retains the comparison, open section and final election. B05 retains its prescribed-metric floor work.
