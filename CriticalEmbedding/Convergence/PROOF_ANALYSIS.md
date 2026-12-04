# Proof obligations for the actual sequence

**Scalar-kernel update.** The quantitative same-kernel existence statement at
3424–3440 is now proved and independently rebuilt in `Checks/UniformMomentKernel.lean`.
See [KERNEL_PROOF.md](KERNEL_PROOF.md). The Gram-correction route discussed
below is an alternative analysis; it is not a remaining dependency of that
proved scalar leaf. Material-chart smoothing and the actual block construction
remain open.


All line numbers below refer to the [fixed manuscript](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex). The [node table](BLUEPRINT.md) gives the proposed dependency order.

## First outstanding implication and coordinate repair

Lines 3333–3351 use the installed map at a prespecified first grade for the **original** metric. The installation's symbol \(g_*\) at 2298 needs an explicit coordinate identification to instantiate 3337. At 2291–2296 the deficit is expanded using the original slow tensor and all installed metric errors. At 2355 the native coefficient is identified as \(g(x_c+sy)\).

In a fixed physical chart let \(\sigma(y)=x_c+sy\), composed with the inverse chart on the manifold. Set \(g_{\rm nat}=s^{-2}\sigma^*g_{\rm ph}\) and \(F_{\rm nat}(y)=(F_{\rm ph}(\sigma(y))-F_{\rm ph}(\sigma(0)))/s\) for the reference. The chain rule gives \(\gamma(F_{\rm nat})=s^{-2}\sigma^*\gamma(F_{\rm ph})\). For every actual iterate retain the reference's original subtracted center and add \(\mu W_j\circ\sigma\) to that local expression. The global physical position is \(F_j^{\rm ph}=F_*^{\rm ph}+s\mu W_j\), with \(W_j\) one ambient-vector-valued function on the manifold. The preceding identity holds for every such iterate.

Set \(D_j^{\rm ph}=(g_{\rm ph}-\gamma(F_j^{\rm ph}))/(\mu^2h_j)\). Its native tensor is \(s^{-2}\sigma^*D_j^{\rm ph}\). Each of the two tangent slots contributes \(s\), canceling \(s^{-2}\) in physical coordinate components. The zeroth native bound therefore bounds \(|D_j^{\rm ph}(x)(v,w)|\) by a fixed chart constant times the physical coordinate norms of \(v,w\), uniformly in \(j\) at each fixed \(x,v,w\). For the reused limit theorem take \(\delta_j=\mu\sqrt{h_j}\), \(H_{\rm seq}(j)=D_j^{\rm ph}\), and increments \(s\mu V_j\). This gives the exact physical identity \(\delta_j^2 D_j^{\rm ph}=g_{\rm ph}-\gamma(F_j^{\rm ph})\). Compiling this bridge on the concrete F04/I02 atlas and supplying the actual installed-map witness remain open. The undefined notation alone is repairable, with no evidence here of a mathematical counterexample.

## Order of choices

1. I03/I04 provide the compact low class, absolute native jets through order three, strict angular margins, and R01/R03's remaining height reserves. The polar integral at 3392–3409 cancels \(1/\mu\). A spatial derivative hits the transported frame, the baseline jet, the multiplier and the perturbation. The estimate needs the absolute raw second and third derivatives at 2320–2379. Finite angular differentiation at fixed material record retains the low class by 2382–2441.
2. For a given moment order, let \(I=\{\alpha:1\le|\alpha|\le M+2\}\). With \(\psi_\alpha\) dual to the monomials and \(m_\alpha=\int z^\alpha\phi\), put \(a_\alpha=m_\alpha\psi_\alpha\), \(A=\sum_{\alpha\in I}\|a_\alpha\|_1\). For \(0<t\le1\), the correction has norm at most \(tA\), since \(t^{|\alpha|}\le t\). Taking \(t=\min(1,2^{-M}/(1+A))\) gives the claimed bound \(1+2^{-M}\). The base bump dilation preserves mass and \(L^1\) norm, and its \(\alpha\)-moment is \(t^{|\alpha|}m_\alpha\). For \(\beta=0\) all correcting pairings vanish. For \(1\le|\beta|\le M+2\) the single diagonal term cancels the base moment. The dual family can be built by weighting monomials with a nonnegative smooth bump positive on an open ball. Nonzero polynomials cannot vanish identically there. Integrating their squared absolute values gives a positive definite finite Gram matrix. Inverting this matrix defines the required smooth compactly supported dual functions. These separate facts account for support, mass, cancellation, and a common \(C^3\) bound independent of \(M,s\). High constants retain their dependence on \(M,k\). 
3. Fix \(\rho>0\) small enough for both the actual and smoothed maps and both height reserves. From \(M_0,M_1,a_0\) and \(g_0=.0032a_0\), price the finite receiver's depths and positive small exponents including one \(\beta_0\) valid for every operation of the block. Then choose the late moment, cutoff, support, quadrature and finite coefficient orders (3195–3201, 3222–3249). Q04 at 2597–2614, 3252–3276 must give uniform constants on this **class** with the same real global displacement satisfying both inequalities.
4. Derive the single-step bounds and movement quota conditionally on this standardized class. Choose the dominating constant first, then shrink the first threshold to satisfy all inequalities and the atlas buffer condition. Choose \(0<h_0<\min(t_0,1/2)\) and realize those finite data on the actual reference, in the order at 2218–2249 and 2278–2306. The initial displacement W₀ is zero. This pricing order avoids a cycle between \(h_0\) and the actual reference's later physical high derivatives.
5. For each subsequent block the same reference, \(s,\mu\), and all of its smooth derivatives are fixed. For every elected baseline order \(j\ge2\), shrink \(t_r\) until \((h^{\epsilon_r})^{j-1}\|D^j T_*\|\le1\), using \(b_s\le h^{\epsilon_r}\). Choose the finitely many constants on the resulting standardized class. In particular fix \(t_{r+1}>0\) **before** testing exits from block \(r\). The unknown future endpoint does not enter \(C_{r+1}\) or \(t_{r+1}\). The attained block start may enter the distinct \(C_{\rm start}\) in the termination proof.

## Scales and one-step estimates

Within a block \(B=A_r/q\) after its first operation. At a switch \(B=A_{r-1}/q\) and \(a_{r-1}/a_r=130/129\). Initially \(B=0\). The resulting \(B/a\le4097/8256\) gives the following rational certificates.

| Quantity | Bound | Explanation |
|---|---:|---|
| \((a/2-B-\epsilon)/a\) | \(\ge863/264192>32/10000\) | Subtract \(4097/8256\) and \(1/2048\) from \(1/2\). |
| \(\epsilon M\) | \(\ge625/128>488/100\) | \(M\ge10000/a\). |
| \((A-B-\epsilon)M\) | \(\ge83099375/16512>5000\) | \(A\ge a\) and the coefficient of \(M\) is positive. |
| \(AK_r\) | \(\le4097/16777216<1/4000\) | \(1/(4096a_r)\ge8\), so \(K_r=\lfloor1/(4096a_r)\rfloor\). |

The rational comparisons are kernel checked in [BlockControl.lean](Checks/BlockControl.lean). [ScaleMargins.lean](Checks/ScaleMargins.lean) proves the four actual real inequalities with the natural ceiling/floor grades, assuming the stated bounds on a, B and β. The recurrence, the predecessor-block bound on B, and cofinality remain separate. In particular \(3\le K_r\le M_r\le m=M_{r+1}\). This makes \(C^{K_r}\) available from the elected output order, and \(a_r\downarrow0\) implies that \(K_r\) eventually exceeds each fixed grade.

For the unsmoothed transfer apply GlobalEmbedding.Offline.inducedMetric_actual_update from the pinned parallelizable export to the actual map, comparison map and **same** displacement. Divide the resulting identity by \(\mu^2\) in native units. Moving the induced metric to the defect side gives \(-2G(d(W-SW),dV)\). The full quadratic term occurs in the comparison residual. This adapter neither chooses new displacements nor uses the old endpoint. The supplementary identity at 3530–3540 follows by differentiating \(\langle d\bar F,N\rangle=0\) in the two tangent slots and symmetrizing.

For \(i<M\), the tensor discrepancy costs \(b_s^{M-i}u^{-M}\). At \(i=M\) bound both terms directly. For the differentiated displacement use \(D^{M+3}W\), giving \(b_s^{M+2-i}u^{-M}\). Multiply by \(v^i\), then substitute \(b_s=uh^\epsilon\). Subtract the partition reconstruction of the original input first. Each differentiated partition or chart transition leaves an error at a lower differentiation order and yields extra powers of \(b_s\le1\). This gives both explicit moment bounds at 3542–3561 once the tensor-coordinate smoothing has been established.

Using \(v/u\le h^\epsilon\) in each Leibniz term, the two smoothing errors carry powers \(1+\epsilon M\) and \(2/5+\epsilon(M+2)\), and the comparison error carries \(2+1/8\). Each strictly exceeds \(q+1/64\). Divide by \(h^q\) after estimating the full \(H_+\). In the position estimate the two unweighted velocity derivatives cost \(v^{-2}\), producing the new term \(C_r h^{2/5-2A}\) for \(i\ge1\). The \(C^{K_r}\) placement, including the zeroth derivative, costs \(C_r h^{1/3}\). This gives 3563–3587 from the concrete finite return, the moment bounds and the product estimate.

## Finite termination with variable grade

Fix a legal start \(x=h_{j_0}\) of block \(r\). Every finite continuing prefix has \(h_{j_0+\ell}=x^{q^\ell}\) and the same elected \(A\). By Bernoulli, \(q^\ell\ge1+\ell(q-1)\). Since \(0<x<1\), every finite prefix satisfies
\[
  \sum_{\ell<L}h_{j_0+\ell}^p\le
  \frac{x^p}{1-x^{p(q-1)}}\qquad(p>0).
\]
At \(p=1/3\) the threshold at 3636–3641 bounds the whole block movement by \(2^{-r-3}\rho\). Across blocks every finite prefix costs at most \(\rho/4\). Thus the same-grade update is legal for each failed test before termination has been shown.

Write the true \(W_j\) as the smooth start plus its actual finite list of increments. For any nonempty prefix \(u_j=v_{j-1}\le v_\ell\) for \(j_0\le\ell<j\). At \(i=0\) the sum in 3598–3601 is bounded with \(p=2/5-2A>0\). At \(i\ge1\), \((u_j/v_\ell)^i\le u_j/v_\ell\), so the sum is bounded by a constant times \(u_j\sum h_\ell^{2/5-3A}\). The start has finite derivatives through order \(m+3\), and \(u_j\le1\). Enlarge the resulting constant to include the zero-length prefix. This one constant bounds the scaled high jets through \(m\) on **every** admissible finite prolongation of this fixed start. Equation 3610 and the product rule then bound \(|H_j|_{u_j,m}\) for the **unnormalized** divided error. This constant may use \(1/\mu\) and fixed starting jets.

For \(M<k\le m\), charge the \(k\)-th derivative of \(H_j-h\bar D\) at outgoing scale by \(C_{\rm start}(v/u)^k+C_r h(v/b_s)^k\). In the bilinear transfer use the position moment bound for \(i\le M\) derivatives on the displacement difference. For \(i>M\) that factor costs \(C_{\rm start}((v/u)^i+(v/b_s)^i)\), paired with the weighted velocity estimate. Since \(v/b_s=h^{A-B-\epsilon}\) and \((A-B-\epsilon)M>5000\), these contributions fit inside the residual margin. The outgoing position estimate for \(i\ge1\) uses \((v/u)^i\le h^{\epsilon_r}\). Together with the low-order estimates this gives 3628–3630 for all grades through \(m\).

All three exit tests follow once
\[
 C_{\rm start}h^{1/64}\le1,\quad
 C_{\rm start}h^{\epsilon_r}+C_r h^{2/5-2A}\le1,\quad
 h^q\le t_{r+1}.
\]
Their positive exponents and pre-elected next threshold give a common positive cutoff. Pick a finite \(N\) such that the explicit amplitude at the length-\(N\) prefix is below this cutoff. The choice is uniform over all continuing length-\(N\) prefixes from the given start. The proof may use the start's high norms to choose \(N\). Every such prefix admits a legal next operation and every such operation passes.

The two premises of finiteFirstExit in [BlockControl.lean](Checks/BlockControl.lean) correspond to legal extension and this uniform bound. The state consists of the actual smooth position, amplitude and incoming scale, with the reference and block fixed. A step witnesses the finite solver's one \(V\) and the three actual updates \(W_+=W+V,\ h_+=h^q,\ u_+=v\). The test reads the new residual table, new position table and amplitude from the same state. Keep the previously spent budget as part of the starting data and derive movement along each prefix by induction. Each successive Continuing constructor requires failure at its new endpoint. The selected successful step thus ends the **first** passing block on that path, after \(n+1\) operations, \(n\le N\). No infinite sequence is a premise. Recursing on attained starts concatenates these nonempty finite histories. The successive end indices grow at least as fast as \(r\), so this defines all natural indices. Each switch retains the entire actual endpoint.

## Single control sequence and the limit

Let \(B_r=[e_r,e_{r+1})\), where \(e_0=0\) and \(e_{r+1}\) is the attained end index. These finite sets partition all operation indices. For \(j\in B_r\) use **one** control \(t_j=C_r h_j^{1/3}\) independent of the target derivative order. The conditional prefix bound applies to the numerical controls themselves, giving \(\sum_{j\in B_r}t_j\le2^{-r-3}\rho\). Thus the controls are summable by finite-fiber grouping of nonnegative terms. For each \(k\), eventually \(K_r\ge k\), and each fixed early block is finite. For all later operation indices the physical derivatives of \(s\mu V_j\) through order \(k\) are bounded by \(C_{k,s,\mu}t_j\), uniformly in each chosen physical chart. Here \(C_{k,s,\mu}\) incorporates the chart transitions and the factors \(\mu s^{1-i}\) for \(0\le i\le k\). Bounding only each block's sum of *actual* positions would not, on its own, imply summability of this particular numerical majorant. The bound on its defining scalar series at 3636–3643 supplies precisely this fact.

Pass the physical increments and this common control to the chart-series limit declaration in the pinned export, after checking its single chart neighborhood works at every order and its derivative bounds are on that chart. This constructs \(F_\infty=F_*^{\rm ph}+\sum_j s\mu V_j\) and identifies the limits of its first differentials. At fixed \(x,v,w\), the discrepancy of the original metric is at most \(C_{x,v,w}\mu^2 h_j\to0\) as \(h_j=h_0^{q^j}\). Continuity of the inner product gives equality of the pointwise bilinear forms. Positive definiteness forces vectors in the differential's kernel to vanish. The optional quadratic double series at 3678–3686 converges absolutely from the product of two derivative seminorm sums.

For the fixed height projection use R01/R03's remaining same-component chord constant \(c>0\) and, when two or more components occur, the remaining intercomponent separation. On one component integrate the *limiting* height difference along piecewise smooth paths with length approaching the intrinsic distance. This gives a lower chord slope \(c-C\mu\rho>0\). Across different components subtract \(2Cs\mu\rho\) from the remaining separation. The two cases imply injectivity for this same map. Compactness and the Hausdorff target give a topological embedding. The empty domain and the one-component case require no minimum over an empty collection. These geometric and analytic instantiations, and the checked proof of Theorem 1, remain open.

## Additional check interfaces

The two interfaces below have proved, kernel-checked counterparts in [BlockBudget.lean](Checks/BlockBudget.lean). The same file proves the real-power finite-prefix estimate for all q>1 and the norm estimate for arbitrary prescribed positive degrees. The [compiler transcript](Checks/block-budget.log) records all four axiom reports and exit zero. The kernel interface ranges over the finite index set of positive-order monomials. In an eventual integral implementation take E to be the L¹ space for the norm estimate, and take E to be the vector space of compactly supported smooth kernels on the fixed ball for the moment functionals. Equivalently, use L¹ functions on the ball, where the monomial moments define bounded functionals. Monomial moments on all of unweighted L¹(ℝⁿ) need a support restriction. The bump/Gram construction must supply the dual pairings, support and dilation identities.

~~~lean
-- Finite linear-algebra obligations for the signed kernel.
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [AddCommGroup E] [Module ℝ E]
def CorrectedMomentClaim (mass : E →ₗ[ℝ] ℝ) (moment : ι → E →ₗ[ℝ] ℝ)
    (base : E) (dual : ι → E) : Prop :=
  mass base = 1 → (∀ i, mass (dual i) = 0) →
  (∀ a b, moment a (dual b) = if a = b then 1 else 0) →
  let K := base - ∑ i, (moment i base) • dual i
  mass K = 1 ∧ ∀ a, moment a K = 0

-- The infinite sum is on the original operation indices. Each block is finite.
def CommonControlClaim (t quota : ℕ → ℝ) (B : ℕ → Finset ℕ) : Prop :=
  (0 ≤ t) → Summable quota →
  (∀ j, ∃! r, j ∈ B r) →
  (∀ r, ∑ j ∈ B r, t j ≤ quota r) → Summable t
~~~

For the second signature, summable_partition rewrites the global objective as summability in each finite fiber and summability of the sums of the fibers. The finite-fiber sums are nonnegative and bounded by the summable quota. For the first, apply linearity of each functional to the finite sum and use the Kronecker delta. The integral kernel is now constructed by the independent Lagrange-dilation route. Finite block realization and conversion of the actual atlas seminorms remain separate obligations.
