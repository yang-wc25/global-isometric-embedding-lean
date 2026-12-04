# Convergence interface candidates

Window 9 • phase 1 • source revision `60a95780c6dbbfca98a43b67b6837965cf17ff1d` • coordination baseline `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed`. These are proposed uses of existing declarations and mathematical obligations for the fixed paper. Their types do not add assumptions to Theorem 1. Proposed snippets are type expressions for review. Compiler evidence is recorded separately.

## L01. Fixed reference, actual incoming data and smoothing

**Dependencies.** F02–F04 (tangent metric, chart components and norm), R01/R03 (both height margins), I02–I04 (one attained physical reference and low class), Q04 (one realized correction, velocity, full tensor residual and constants). Source 3300–3376, 3378–3470, 3499–3516.

Use the original `inducedMetric` of the physical reference. Write the global actual map and displacement as `Fph j = F0 + (s * μ) • W j` and `Uph j = (s * μ) • V j`. The maps `W j, V j : M → E N` are in the fixed ambient space. A chart's centered expression of the physical reference is used only to compute native components and derivatives. Comparison iterates can be smoothed while actual iterates accumulate unfiltered global displacements. Fix the reference, `0 < s ≤ 1` and `0 < μ ≤ 1`, smooth positive input metric `g`, atlas, strength endomorphism, low class and height reserves for the entire sequence. For all choices of two finite grades ordered before the reference, establishment of the incoming tables and constants is an I/Q obligation.

The first low radius, first entry threshold and priced correction constants are uniform over the preselected coefficient class. Their proof must exclude dependence on the late choices `μ⁻¹`, `s⁻¹`, `‖A⁻¹‖` and total number of material charts. Fixed-order buffered derivative and overlap bounds may enter. This order of choices is central to 3323–3331, 3333–3351 and 3457–3470. After the reference and scales have been attained, the constant `C_start` bounding a fixed-block prolongation at 3607–3615 may depend on the already fixed `μ⁻¹` and the high jets of that starting position.

Q04 takes a **symmetric** prescribed forcing. The original Riemannian metric and each true induced Gram are symmetric, so the normalized difference `D = (g - γ(F))/(μ²h)` is symmetric. Prove that the actual tensor smoothing preserves symmetry. In each chart the same scalar convolution acts on both transposed entries, scalar cutoff multiplication and partition summation commute with transposition, and every change of covariant tensor coordinates acts by matrix congruence and preserves symmetry. This derives symmetry of `h • S_b D` from the actual construction. The symmetry proof must be exported to the finite solver together with the bounds. The I/Q return must establish symmetry and uniform pricing for the supplied data.

The following is the additional scalar conclusion required of the finite-moment kernel at order `M+2`. Here `E n = EuclideanSpace ℝ (Fin n)`, `coordinateMonomial` is the export definition, and integration is Lebesgue volume. All estimates refer to the same function `K`.

```lean
∀ M : ℕ, ∃ K : E n → ℝ,
  ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
  tsupport K ⊆ Metric.ball 0 1 ∧
  (∫ x, K x) = 1 ∧
  (∀ α : Fin n → ℕ, 0 < ∑ i, α i → (∑ i, α i) ≤ M + 2 →
    (∫ x, GlobalEmbedding.Offline.coordinateMonomial α x * K x) = 0) ∧
  (∫ x, |K x|) ≤ 1 + ((1 : ℝ) / 2) ^ M
```

The source declaration `GlobalEmbedding.Offline.exists_smooth_finite_moment_kernel` gives the moment equations in this signature with finite integrability, at each fixed order. The displayed uniform bound is now proved by `CriticalEmbedding.Convergence.Checks.exists_uniform_moment_kernel`, using the same actual finite weighted kernel. Its construction, exact hypotheses and independent compilation are in [KERNEL_PROOF.md](KERNEL_PROOF.md). To pass from the scalar kernel to the manifold operator, use the outer cutoffs on buffers, inner partition, tensor-coordinate transition rule and derivative costs at 3440–3455. The $C^3$ bound has one operator constant independent of $M$ and $s$. Higher derivative constants may depend on $M$ and $k$. The estimates must hold for the operator produced from these cutoffs and kernels.

## L02. One nonempty finite block and its boundary

**Dependencies.** L01, the width range and uniform Q04 bounds after chosen orders, and the transfer estimates L03 for the same correction. Source 3472–3516, 3563–3587, 3589–3660. Split schedule arithmetic, propagation, finite exit and infinite concatenation to avoid a dependency cycle.

During a fixed-block prolongation beginning at `j₀`, define the exit predicate by evaluating all three tests 3646–3652 on the actual outgoing state: the supremum norm of `H₊ / h^q` in grade `M_(r+1)` ≤ 1, the maximum of the weighted higher derivatives of actual `W₊` ≤ 1, and `h^q ≤ t_(r+1)`. For the obtained predicate `P : ℕ → Prop` the exact reusable query is

```lean
GlobalEmbedding.Offline.leastLegalExit_spec
  (P : ℕ → Prop) (start : ℕ) (hP : ∀ᶠ j in atTop, P j) :
  P (GlobalEmbedding.Offline.leastLegalExit P start hP) ∧
    start < GlobalEmbedding.Offline.leastLegalExit P start hP
```

The application owes `hP` on that very prolongation. Bound the initial higher derivatives of its attained start, the sum over actual velocities ("start" constant), and the complete unnormalized residual before division. Prove $K_r\to\infty$, strict positivity of all exponent slacks, uniformity in incoming $B$, and bounded total low displacement throughout every legal prefix. Calling the least exit at each attained state allows different waiting times and state-dependent constants. `leastWaitEntries_succ_spec` instead requires `∀ k start, ∀ᶠ j in atTop, P k start j` for its total natural-number predicate. Use it only after supplying that totalization and identifying its iterates. Do not impose stage tests on unreachable geometric states.

## L03. Transfer of the complete strain

**Dependencies.** F03/F04, one actual displacement at the comparison from Q04, L01 with stable windows, moment and chart estimates, L02 numeric scales. Source 3518–3587, 3616–3634.

Given smooth maps `G,S,U : M → E N` to the same target, the exported `GlobalEmbedding.Offline.inducedMetric_actual_update` has the following conclusion at any `x`, writing `γ = GlobalEmbedding.Paper.inducedMetric (I := I)`:

```lean
γ (G + U) x - γ G x - (γ (S + U) x - γ S x)
  = GlobalEmbedding.Offline.metricCrossTerm (I := I) (G - S) U x
```

Apply the global identity to physical `G = F0 + (s*μ) • W`, `S = F0 + (s*μ) • S_b W`, `U = (s*μ) • V`. In a material chart, first transport the tensor on both sides by the coordinate formula below. The native maps then have the increments `μ • W`, `μ • S_b W`, `μ • V`. Each term in `metricCrossTerm` has one derivative from each argument. Dividing the original-metric residual by `μ²` therefore produces exactly the negative discrepancy `-2 G(d(W−S_bW),dV)` in 3521–3528. The simple ring identity supplies no estimate on the chart derivatives. Prove 3544–3549 on actual tensor and placement components, 3566–3580 at the incoming grade and 3627–3631 at the next grade. Include inner partition and transition derivatives, unfiltered previous updates, and the fixed derivative price of the retained reference. Propagation at a given grade and advancement to a larger one are different obligations.

## L04. One smooth sum of all actual physical increments

**Dependencies.** L02 yields finite nonempty blocks and cofinal $K_r$. L03 supplies actual increments and their quota. F04 and I03 compare to fixed physical chart domains as in 3662–3675. For each operation `j` in block `r`, take `t j = C_r * (h j)^(1/3 : ℝ)` with the block constant in 3580 and 3639. This choice has nonnegative terms. Summing the terms inside the actual finite block and then over `r` is bounded by the summable quotas $2^{-r-3}\rho$. A per-block cost used independently for every operation would multiply the quota by the uncontrolled block length.

The key input type for `GlobalEmbedding.Offline.smooth_base_add_tsum_and_tendsto_mvfderiv` is the following, given `Uph : ℕ → M → E N`, `t : ℕ → ℝ`, `Summable t`, and the smooth physical base `F0`. Here `X` is the real source model vector space, `I` its model with corners.

```lean
∀ x : M, ∃ O : Set X, IsOpen O ∧ extChartAt I x x ∈ O ∧
  (∀ j, ContDiffOn ℝ ∞ (Uph j ∘ (extChartAt I x).symm) O) ∧
  (∀ k : ℕ, ∃ C : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ y ∈ O,
    ‖iteratedFDerivWithin ℝ k (Uph j ∘ (extChartAt I x).symm) O y‖
      ≤ C * t j)
```

Prove this with buffered physical charts, bounded transition derivatives, fixed `s,μ`, the factor `μ*s^(1-i)` at order `i`, and finitely many discarded initial operations for each $k$. The sum is globally defined before differentiating. Smoothness and convergence of the differential then refer to the same `fun x ↦ F0 x + ∑' j, Uph j x`. This source applies to disconnected coordinate domains. For separately needed uniform estimates of finite partial sums on a buffer, the export's `smooth_series_on_of_eventually` gives them for every actual iterated derivative.

## L05. Exact metric, immersion and same-map height

**Dependencies.** L04, actual normalized residual from Q04/L03, F02/F03 and the retained R01/R03 height estimates. Source 3672–3715. Choose `N = criticalDim n`. Preserve the quantifier for a supplied original smooth metric.

Use `GlobalEmbedding.Offline.smooth_repair_series_metric_limit` with this concrete substitution:

| Parameter | Physical object and proof needed |
|---|---|
| `F0, f, t` | Same reference, actual physical increment functions and summable majorant as in L04. At each `j`, the actual map equals `fun x ↦ F0 x + ∑ i ∈ Finset.range j, f i x` by its recursive definition. |
| `g` | `fun x ↦ (gGiven.inner x).toLinearMap₁₂`, with the actual `ContMDiffRiemannianMetric` provided to the endpoint. |
| `delta j` | `μ * Real.sqrt (h j)`. Positivity of `h j` gives `delta j ^ 2 = μ^2 * h j`. From `h j → 0` and fixed `μ` one gets `delta → 0`. |
| `Hseq j` | The normalized full physical bilinear tensor. Prove `∀ j x, g x - inducedMetric (F0 + partial j) x = delta j ^ 2 • Hseq j x` and `∀ x v w, ∃ C : ℝ, ∀ᶠ j in atTop, ‖Hseq j x v w‖ ≤ C`. The latter follows only after transferring the native zeroth-order bound through actual physical coordinates and evaluating the true tangent vectors. |

For the coordinate check, take a physical chart inverse $p$ and the material map $c_s(y)=p(x_c+s y)$. Represent a physical covariant 2-tensor $T$ by $s^{-2}c_s^*T$. The derivative of the centered chart map $s^{-1}(F^{ph}\circ c_s-\mathrm{const})$ gives the Gram $s^{-2}c_s^*\gamma(F^{ph})$. Thus both the prescribed metric and the complete residual use exactly the same normalization. Set $D^{ph}_j=(g^{ph}-\gamma(F^{ph}_j))/(\mu^2h_j)$ in the global tangent bundle. The native tensor in the iteration is $s^{-2}c_s^*D^{ph}_j$. Evaluating $D^{ph}_j(x)$ on fixed tangent vectors $v,w$ amounts to evaluating that bounded native tensor on the two fixed physical-coordinate vectors $s(Dc_s)^{-1}v$ and $s(Dc_s)^{-1}w$. The factor $s^2$ cancels the two inverse dilations. This supplies a bound that may depend on $x,v,w$ but is independent of $j$. Local center constants disappear under differentiation. Every global partial sum in the theorem is a sum of the physical maps.

With these inputs the existing theorem returns these three claims about one function, where `F∞ x = F0 x + ∑' j, Uph j x`:

```lean
(∀ x, Summable (fun j ↦ Uph j x)) ∧
  ContMDiff I 𝓘(ℝ, E N) ∞ F∞ ∧
  GlobalEmbedding.Paper.inducedMetric (I := I) F∞ =
    (fun x ↦ (gGiven.inner x).toLinearMap₁₂)
```

For differential injectivity use window 1's `CriticalEmbedding.Phase1.mfderiv_injective_of_prescribed_metric` in `Foundations/Phase1/Interfaces.lean` when the coordinator freezes the shared interface. Its premises are exactly the prescribed smooth positive metric and the original global Gram equality on `F∞`. It evaluates that equality on `v-w` and applies `gGiven.pos`. The companion `embedding_and_injective_mfderiv_of_prescribed_metric` packages compactness, smoothness, injectivity and this same equality. The local JanetCartan theorem constructs a map on a chosen neighborhood. Its separate finite-dimensional smooth-embedding criterion can package the stronger bundled predicate after the same global map has been obtained. Neither call adds a convergence input or requires another dependency here. [Fixed local declarations and scopes](REUSE_AUDIT.md)

For value injectivity, write `b` for the fixed reference height, `p` for the retained ambient coordinate projection, and `e x = p (F∞ x) - b x`. On each component obtain a derivative-discrepancy Lipschitz bound `L` on `e`, measured against intrinsic distance there, strictly below the retained chord constant `c`. For distinct points in that component, `‖p (F∞ x)-p (F∞ y)‖ ≥ (c-L) * distComp x y > 0`. On different components use a value bound `‖e x‖ ≤ η` with `2η < separation`, hence image differences are again nonzero. Preserve all prior finite height expenditures in these inequalities as in 3702–3707. Across zero or one component no minimum over an empty set of pairs is needed. For an empty source the pointwise assertions are vacuous. The endpoint owns that case. Compactness and Hausdorffness then give

```lean
(hsmooth.continuous.isClosedEmbedding hinj).isEmbedding
```

where `hsmooth` and `hinj` concern exactly `F∞`. The all-order series product in 3678–3686 provides an additional account of cross terms. Metric equality follows from the full residual and first-derivative convergence. No finite-parameter perturbation or larger target is involved in this assembly.

## Minimal compile query for coordinator review

From the target's locked Lake workspace, preload the listed modules with `lake build +GlobalEmbedding.Offline.ChartSeriesLimit +GlobalEmbedding.Offline.RepairMetricIdentity +GlobalEmbedding.Offline.LeastFiniteBlockSchedule +GlobalEmbedding.Offline.MomentKernelExistence`. Then pass this snippet on standard input to `lake env lean --stdin`. Each axiom query addresses an existing upstream theorem only. Archive the exact exit status and output separately. The final theorem will need a new audit on its proved declaration.

```lean
import GlobalEmbedding.Offline.ChartSeriesLimit
import GlobalEmbedding.Offline.RepairMetricIdentity
import GlobalEmbedding.Offline.LeastFiniteBlockSchedule
import GlobalEmbedding.Offline.MomentKernelExistence
import Mathlib.Topology.Separation.Hausdorff

#check GlobalEmbedding.Offline.smooth_series_on_of_eventually
#check GlobalEmbedding.Offline.smooth_base_add_tsum_and_tendsto_mvfderiv
#check GlobalEmbedding.Offline.smooth_repair_series_metric_limit
#check GlobalEmbedding.Offline.inducedMetric_actual_update
#check GlobalEmbedding.Offline.leastLegalExit_spec
#check GlobalEmbedding.Offline.exists_smooth_finite_moment_kernel
#check Continuous.isClosedEmbedding
#print axioms GlobalEmbedding.Offline.smooth_repair_series_metric_limit
#print axioms GlobalEmbedding.Offline.inducedMetric_actual_update
#print axioms GlobalEmbedding.Offline.leastLegalExit_spec
#print axioms GlobalEmbedding.Offline.exists_smooth_finite_moment_kernel
```
