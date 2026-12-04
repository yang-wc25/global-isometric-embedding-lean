# Convergence on the actual maps

Window 9 covers lines 3292–3718 of the [fixed manuscript](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex). The TeX blob is `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The scope is a fixed manifold, original smooth positive metric, dimension and Euclidean target. The outer absolute dimension quantifier belongs to window 10.

## Dependency graph

Rows are topologically ordered. An identifier following a slash refines the corresponding draft node. In particular, one has to split L02 before ordering it with L03. “Open” means that the geometric or analytic theorem has no checked proof in this packet. Checks use [BlockControl.lean](Checks/BlockControl.lean) for arithmetic and control and [BlockBudget.lean](Checks/BlockBudget.lean) for finite prefix bounds, summability across blocks and signed moment correction.

| Node | TeX lines | Predecessors | Output and status |
|---|---:|---|---|
| L01/native | 3302–3331, 2291–2306 | F03, F04, I02, I03 | Identify the reference Gram and original physical metric in each native chart. Transport tensor components and compare the weighted norms. Open. |
| L01/polar | 3378–3422, 2351–2425, 2443–2477 | I03, I04, F04 | Uniform, frame-equivariant low neighborhood for both true and smoothed maps from absolute raw jets, shape margins and the anchored polar. Open. |
| L01/kernel | 3424–3455 | F04, I03 | One actual smooth compact kernel with mass one, all moments through M+2 zero, absolute integral ≤1+2⁻ᴹ and fixed-order derivative integrability is proved in Checks/UniformMomentKernel.lean. Material-atlas assembly, symmetry, uniform low operator bounds and high derivative estimates remain open. |
| L02/scales | 3474–3497, 3195–3201, 3222–3249 | elementary arithmetic, Q04's order of parameter election | Width gap, contraction, positive exponents, increasing grades and grade domination for the placement estimate. Four numerical comparisons checked. General real-power, ceiling, and floor arguments open. |
| L01/return | 3353–3375, 3499–3516 | L01/polar, L02/scales, L01/kernel, I04, Q04 | Uniformly over candidate references in the prescribed class and standardized tables, get one smooth global displacement with simultaneous velocity and complete tensor residual bounds at output order M(r+1). Open. |
| L03/identity | 3520–3540, 2575–2586, 3278–3288 | F03, F04, L01/native | Reuse GlobalEmbedding.Offline.inducedMetric_actual_update on the actual, comparison, and increment maps. Recover the normalized defect using F04 coordinate transport and the definitions. The normalization adapter remains open. |
| L03/moments | 3542–3561 | L01/kernel, L02/scales, F04, I03 | Weighted localized Taylor estimates for the tensor and differentiated displacement, including the case i=M and partition derivatives. Open. |
| L03/propagate | 3563–3587 | L03/identity, L03/moments, L01/return, L02/scales | Propagate the same grade and bound the actual placement at grade K(r). Exclude the cumulative low budget from this single-step conclusion. Open. |
| L02/quota | 3636–3646 | L02/scales, L03/propagate | Sum the placement bounds over any finite prefix of a block. Across blocks the total from zero is at most ρ/4. The finite-prefix inequality for every q>1 is checked. Choosing the actual threshold, instantiating movement, and proving low-radius legality remain open. |
| L01/entry | 3333–3351, 3457–3470, 3499–3516 | L01/native, L01/polar, L03/propagate, L02/quota, I02–I04, R01/R03 | Price the first threshold on the admissible coefficient class, then obtain the first actual reference with its original defect and height reserves. Price each later block on that fixed reference. Open. |
| L02/prolong | 3591–3614 | L01/entry, L03/propagate, L02/quota, L01/return | On every legal finite prolongation from one smooth start, bound through grade m the scaled high derivatives of W and the *unnormalized* error H. Uniform over path length and admissible choices. Open. |
| L02/boost | 3616–3634 | L02/prolong, L03/identity, L03/moments, L01/return, L02/scales | Grade m outgoing error bound with exponent q+1/64 and high position estimate. The constant may use this block's fixed starting jets. Open. |
| L02/exit | 3646–3660 | L02/boost, L02/quota, L01/entry, L03/propagate | Reach the first successful triple test after at least one actual operation. Preserve the entire endpoint as the next start. Finite control checked. Instantiating its two premises with physical states remains open. |
| L04/blocks | 3653–3670 | L02/exit, L02/quota, L02/scales, L01/native | Concatenate the nonempty finite blocks. Common control summability from finite blocks and summable quotas is checked. Instantiating the actual blocks and bounding the physical chart derivatives remain open. |
| L04/limit | 3670–3673 | L04/blocks, F02, I03 | Sum the physical increments at each point. On each smaller chart identify the derivatives of this same map at all finite orders. Open. |
| L05/metric | 3673–3686 | L04/limit, L03/propagate, F02, F03 | Original metric residual tends to zero. Limits of paired differentials yield equality of the global bilinear forms. Positivity gives injectivity of each differential. The optional double-series identity is a consequence, not an extra premise. Open. |
| L05/embedding | 3688–3715 | L04/limit, L05/metric, L02/quota, R01, R03, I02, F03 | Use the originally reserved height projection, both chord and intercomponent bounds, and compact-to-Hausdorff topology to prove embedding of the same limit. Differential injectivity comes from L05/metric. The empty domain is immediate. Open. |

The first shared inputs needing coordinator review are the native tensor transport at the installed reference and the uniform finite return at the comparison. In the order of the convergence text, the first unavailable upstream certificate is the reference at 3333–3351. The notation and exact repair at 2298, the order of constants, and the proof of uniform finite control appear in [PROOF_ANALYSIS.md](PROOF_ANALYSIS.md). Neither missing certificate demonstrates a counterexample to the mathematical estimates.

## Candidate local Lean types

The following declarations are proposed *types* in a design document. `def` entries give the intended formulas. Other entries are Lean propositions in the indicated context. Real exponents use real powers, and outer integer derivative orders use natural powers. The Mathlib-dependent types below have not been compiled. The two Std declarations are in [BlockControl.lean](Checks/BlockControl.lean). The full checked generalization of PrefixQuota and the finite-block and signed moment lemmas are in [BlockBudget.lean](Checks/BlockBudget.lean).

```lean
-- import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
-- import Mathlib.Analysis.SpecificLimits.Basic
-- import Mathlib.Algebra.Order.Floor.Ring
-- open Filter Topology
noncomputable def q : ℝ := 65 / 32
noncomputable def a (r : ℕ) : ℝ := (1 / 32768 : ℝ) * (129 / 130 : ℝ) ^ r
noncomputable def eps (r : ℕ) : ℝ := a r / 2048
noncomputable def M (r : ℕ) : ℕ := ⌈10000 / a r⌉₊ + 3
noncomputable def K (r : ℕ) : ℕ := max 3 ⌊1 / (4096 * a r)⌋₊

-- L02/scales
def WidthClaim (r : ℕ) (B β : ℝ) : Prop :=
  0 ≤ B → B ≤ a r * ((64 / 129) * (1 + 1 / 4096)) →
  0 < β → 2 * β ≤ a r / 4096 →
    (32 / 10000) * a r < a r / 2 - B - eps r ∧
    (488 / 100 : ℝ) < eps r * M r ∧
    (5000 : ℝ) < (a r + 2 * β - B - eps r) * M r ∧
    (a r + 2 * β) * K r < (1 / 4000 : ℝ)

-- L02/quota. Partial sums directly handle finite terminated prefixes.
def PrefixQuota (x p C : ℝ) : Prop :=
  0 < x → x < 1 → 0 < p → 0 ≤ C → ∀ N : ℕ,
    (∑ l ∈ Finset.range N, C * x ^ (p * q ^ l))
      ≤ C * x ^ p / (1 - x ^ (p * (q - 1)))

-- Expected pointwise specialization of GlobalEmbedding.Offline.inducedMetric_actual_update.
-- This compatibility check uses its actual-map identity as the proof. T, P, S, Z are the
-- reference, accumulated, smoothed accumulated, and new first arrays.
-- Gram denotes the full symmetric pairing of the same two tangent vectors.
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def G (T Z : X →L[ℝ] E) (v w : X) : ℝ :=
  (inner ℝ (T v) (Z w) + inner ℝ (Z v) (T w)) / 2
def ActualTransfer (T P S Z : X →L[ℝ] E) (v w : X)
    (metric h μ D Dbar : ℝ) : Prop :=
  let F := T + μ • P
  let Fbar := T + μ • S
  0 < μ → h * D = (metric - G F F v w) / μ^2 →
    (metric - G (F + μ • Z) (F + μ • Z) v w) / μ^2 =
      h * (D - Dbar) +
        (h * Dbar - (2/μ) * G Fbar Z v w - G Z Z v w) -
        2 * G (P - S) Z v w

-- L02/boost-to-exit. The quantities R and P are the actual normalized
-- residual at grade m and the maximum over 1 ≤ i ≤ m of v^i‖D^(3+i)W₊‖.
-- This scalar bridge can then be applied uniformly to realized prefixes.
def ExitBounds (C₀ C₁ e d t : ℝ) : Prop :=
  0 ≤ C₀ → 0 ≤ C₁ → 0 < e → 0 < d → 0 < t →
  ∃ z : ℝ, 0 < z ∧ ∀ h R P : ℝ, 0 < h → h ≤ z →
    R ≤ C₀ * h ^ (1/64 : ℝ) →
    P ≤ C₀ * h ^ e + C₁ * h ^ d →
    R ≤ 1 ∧ P ≤ 1 ∧ h ^ q ≤ t
```

For L05/metric, fix the target and charts of `CriticalEmbedding/Foundations/Target.lean`. The pointwise conclusion is `GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F = (fun x => (g.inner x).toLinearMap₁₂)`. The other conclusions on this **same** F are its `ContMDiff` property, `IsEmbedding F`, and injectivity of every `mfderiv`. The proof builds F as the sum of actual physical increments added to the reference. All L01–L04 predicates must use computed seminorms of these data. Taking arbitrary independent numeric tables or postulating a smooth limit as an instance cannot implement this interface.

## Verification

The whole-repository release gate is maintained by the coordinator. The arithmetic and finite-exit check uses Std. The four block-budget and signed-moment checks use pinned Mathlib.

```sh
lean --version
lean CriticalEmbedding/Convergence/Checks/BlockControl.lean
```

The two Std declarations have axiom output in [the Std compiler transcript](Checks/block-control.log). The four Mathlib declarations passed with warnings promoted to errors and their axiom output in [the Mathlib compiler transcript](Checks/block-budget.log). When analytic interfaces and dependencies are frozen, the separate intended checks are `lake build`, `lake env lean CriticalEmbedding/Convergence/Checks/BlockControl.lean`, and an independent elaboration and axiom audit of the eventual proved public theorem. These isolated checks do not cover the release conditions.
