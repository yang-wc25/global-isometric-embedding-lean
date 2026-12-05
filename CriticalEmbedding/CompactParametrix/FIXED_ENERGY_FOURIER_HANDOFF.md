# One Fourier degree for the marked epimorphism

Manuscript line 1548 asks for a finite real trigonometric polynomial in the torus variables, with smooth coefficients on the entire slow base and a uniform lower bound on the actual moving kernels. Finite sampling in the angular variables gives such a polynomial without differentiating an integral. This implements the approximation for which line 1548 suggests Fejér convolution. Original Stress retains S04. This handoff adds zero Lean declarations and zero nodes. Manuscript commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. [Manuscript 1537–1555](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1537-L1555) · [Original S04 interface](../Stress/Phase1/Interfaces.lean.md)

## Sample the extended Hom section

Put \(Y=M\times[0,1]\), \(K=\mathbb T^p\) and \(y=(x,d)\). The earlier steps produce a smooth epimorphism from each \(W_{y,\theta}\) to \(E_x\). Extend it by the orthogonal projection of \(V_x\) onto this actual subspace to obtain \(F(y,\theta)\in\operatorname{Hom}(V_x,E_x)\). For fixed \(y\), all angles now give elements of **one vector space**, even though the subspace \(W_{y,\theta}\subset V_x\) varies with \(\theta\). The unextended maps have varying domains. The slow coefficient sections \(y\mapsto F(y,\theta_j)\) are smooth up to the pulse boundary by composition with the fixed-angle slice. No values of these sections at the pulse endpoints are prescribed.

For an error tolerance \(\varepsilon>0\), set \(B=\sup_{y,\theta}\|F(y,\theta)\|\). It is finite by compactness. The function

\[
(y,\theta,\theta')\longmapsto\|F(y,\theta)-F(y,\theta')\|
\]

is continuous for the actual continuous Euclidean bundle metrics. In local orthonormal frames it is the operator norm of a continuous matrix. With general frames, Mathlib’s `eventually_norm_trivializationAt_lt` and `eventually_norm_symmL_trivializationAt_lt` bound the coordinate changes in both directions near the anchor. Arbitrary unrelated fiber norms would not justify this estimate. It vanishes on the angular diagonal. Apply `Stress.Phase1.compactMarkedEvaluationOpen` with compact mark space \(Y\) and parameter the angular pair. For each angular anchor \(\theta'\), compactness of \(Y\) gives an open angular neighborhood on which this difference is less than \(\varepsilon/2\) for **every** \(y\). Use `IsCompact.elim_finite_subcover` for a finite cover with centers \(\theta_j\), \(1\le j\le J\), and `PartitionOfUnity.exists_isSubordinate`, `nonneg`, `sum_eq_one` for a partition \(\phi_j\) on \(K\). Then \(\sum_j\phi_j(\theta)F(y,\theta_j)\) approximates \(F(y,\theta)\) uniformly to within \(\varepsilon/2\). The empty slow base is vacuous. [Compact-mark openness](../Stress/Phase1/TopologyChecks.lean#L44) · [Trivialization norm bounds](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Riemannian.lean#L223) · [Mathlib finite-cover partition interface](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/PartitionOfUnity.lean#L626)

## Approximate only the scalar weights

Use the period-one torus \((\mathbb R/\mathbb Z)^p\) for Mathlib’s `UnitAddTorus`. By `AddCircle.homeomorphAddCircle_apply_mk`, divide each paper angle by \(2\pi\). Pulling back the unit-torus character indexed by \(a\in\mathbb Z^p\) gives \(e^{i a\cdot\theta}\) in the paper's angle coordinates. Regard \(\phi_j\) as complex valued and use `UnitAddTorus.span_mFourier_closure_eq_top` and `Metric.mem_closure_iff` to approximate it in sup norm by a finite complex linear combination of these characters. By `Complex.abs_re_le_norm`, taking real parts gives a trigonometric polynomial \(P_j\) with \(\|P_j-\phi_j\|_\infty<\eta\). Real parts of \((a+ib)e^{it}\) are \(a\cos t-b\sin t\), so the entries of the Hom bundle remain real. Membership in the span gives finite frequency support by `Finsupp.mem_span_range_iff_exists_finsupp`. Take the union of those supports over the finite set of \(j\) and bound their coordinate magnitudes by one integer \(N\). This fixes a single frequency box before any use of the small-to-large comparison. [Period rescaling](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Instances/AddCircle/Defs.lean#L532) · [Multidimensional Fourier span density](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L135) · [Finite coefficients](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean#L180)

Define

\[
Q(y,\theta)=\sum_{j=1}^J P_j(\theta)F(y,\theta_j).
\]

Each coefficient of \(Q\) is a finite real linear combination of smooth sections of the original Hom bundle over \(Y\). The bound on the entire compact product is

\[
\|Q-F\|_\infty\le\varepsilon/2+J\eta B<\varepsilon
\]

upon choosing \(0<\eta<\varepsilon/[2J\max(1,B)]\). The resulting finite coefficient bundle uses a fixed real trigonometric space tensored with \(\operatorname{Hom}(V_x,E_x)\). Mathlib’s `denseRange_tensorHom` requires a totally disconnected factor. The export’s `planar_orbit_uniform_fourier_approximation` treats one period-one action on a compact parameter space. Its `contMDiff_compact_parameter_integral` assumes a fixed Banach target and a boundaryless slow manifold. [Existing orbit approximation](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/PlanarOrbitFourier.lean#L110) · [Existing smooth parameter integral](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/MatrixManifoldCompactParameterIntegral.lean#L29)

## Preserve the lower bound on the same marked subspace

Write \(i_{y,\theta}:W_{y,\theta}\hookrightarrow V_x\) for the isometric inclusion. Its operator norm is at most one. Let \(\alpha>0\) be the common lower bound for \(\|(F i_{y,\theta})^*\lambda\|\) on all unit target covectors and marks. Since \(\|((Q-F)i_{y,\theta})^*\|\le\|Q-F\|_\infty\), taking \(\varepsilon<\alpha/2\) preserves the lower bound \(\alpha/2\) on this very subspace. If \(D=\sup_{y,\theta}\|C_{A^e}(y,\theta)\|\) for the independently chosen smooth endpoint matrices, choose a positive constant \(L>D/(\alpha/2)\). Then the adjoint of \(C_{A^e}+LQ i_{y,\theta}\) has lower bound \(L\alpha/2-D>0\), giving the enlarged good endpoint. The auxiliary polynomial can be scaled without changing the prescribed Frobenius radii of those matrices.  [Adjoint lower-bound interface](../Stress/MovingKernelAdjointFloor.lean#L45) · [B05 reference-epimorphism scope](../NewBatch05/REFERENCE_EPI_REUSE_REVIEW.md)

## Optional positive finite grid

An explicit version uses \(N\ge1\) equally spaced nodes per circle and \(K_N(t)=N^{-1}|\sum_{a=0}^{N-1}e^{iat}|^2\). For \(\nu\in\{0,\dots,N-1\}^p\), take \(w_\nu(\theta)=\prod_{l=1}^p [K_N(\theta_l-2\pi\nu_l/N)/N]\). These are nonnegative real trigonometric polynomials in the box \([-(N-1),N-1]^p\). They sum to one exactly: the grid average kills every nonconstant frequency of \(K_N\) and its constant coefficient is one. For \(0<\delta\le\pi\), the combined weight of grid points at circular distance at least \(\delta\) in at least one coordinate is bounded by \(p/[N\sin^2(\delta/2)]\), by the geometric-series bound and a union bound. Writing \(\omega(\delta)\) for the common angular modulus of continuity gives uniform error at most \(\omega(\delta)+2Bp/[N\sin^2(\delta/2)]\). Choose \(\delta\) first, then \(N\). For \(p=0\) there is one angular point with weight one, so the polynomial equals the input. These are mathematical constructions. Neither was compiled in this review.
