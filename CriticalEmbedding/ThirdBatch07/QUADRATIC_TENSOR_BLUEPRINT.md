# C07.H7Cross.Q3: the actual terminal quadratic tensor with separated donor price

This phase-one refinement belongs to the existing C07.H7Cross subgraph of I02c/H7. It freezes a complete form-valued interface before writing its proof. Q1 and Q2 are still frozen in their first native queues. Q1 supplies the preceding scalar mathematical decomposition; this new producer imports the existing T4 full tensor, Q2 full donor operator and original tangent Gram operator directly. It does not consume Q1 as a proved premise.

Use exactly the same local maps, amplitudes, scales, finite families and two arbitrary fixed unit slots as Q1. Write M,D for the unscaled main and donor packets. Keep N=μM, Sg=(μ/(2C))D, X=M+D/(2C), Z=N+Sg+μ²W. At y in the open buffer the actual identity is

```text
  (γ(old+Z)-γ(old)-B(old,Z)-γ(N))/μ²
  = (γ(N+Sg)-γ(N)-γ(Sg))/μ²
    +γ(Sg)/μ² +(γ(μX+μ²W)-γ(μX))/μ².
```

Here B(old,Z) is the sum of the two true ordered pairings of d(old) and dZ. This identity uses differentiability of old and the actual three positions. The frozen Q1 scalar interface includes C^J regularity of the left side once its raw factor hypotheses are supplied. Its native acceptance is pending. Even after acceptance its original larger scalar upper bound by itself cannot imply the improved bound.

## Passing Q2 to the actual scalar donor term

Let `ev := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ D w)`. The already established `DonorGramJets.gramOperator_pair` gives the exact equality of scalar fields

```text
  γ(Sg)(v,w)/μ² = ev((μ²)^{-1} • gramOperator(Sg)).
```

The weight of ev is at most one on the two unit slots, including n=0. This is checked explicitly in DonorGramJets.lean 217–227 (or TangentGramJets.lean 176–185). Its `iteratedFDeriv_comp_left` and `norm_compContinuousMultilinearMap_le` recover a scalar JetBudget at exactly Q2's operator price from the Q2 regularity, just as in those recorded donor lines 229–243. The support and observation sets remain unchanged. This conversion consumes Q2 directly without treating the old bulk donor budget as sharp or assuming disjoint donor supports.

## Putting the three prices on a common constant

Retain the original main column prices Pᵢ, main amplitude bounds Aᵢ, and let Aₘ=ΣAᵢPᵢ. Assume the original Q2 raw donor bounds, Bⱼ on the amplitudes, ‖Vdⱼ‖≤1 on the observation set, and the positive spatial jets ≤tQⱼ with Qⱼ≥0. Set

```text
 B₀=ΣBⱼ,   B₁=ΣBⱼQⱼ,   D_* = B₀+B₁,   H=2^J,   H₁=2^{J+1}.
```

Use **1+Qⱼ** as the old Q1 scalar cross lemma's full column price. Its order 0 estimate is ≤1 and positive orders are ≤tQⱼ≤Qⱼ, so the lower-grade WeightedJetBound is available. Its required positiveJets ≤t(1+Qⱼ) follows by monotonicity from the same tQⱼ. This produces the exact cross cost H³AₘD_*(2t+t²)/C without introducing a Qⱼ contribution to the C⁻² coefficient. The unscaled X has the Q1 componentwise budget H₁(Aₘ+D_*/(2C)). Both the mixed lemma and this tangent price use the one true Sg, independently of the choice of upper bounds for its columns.

Apply the three component results to the displayed equality on the common open O, use the derivative identity for eventually equal functions at every point of the observation set, and add the three upper bounds. For C≥1 and 0≤t≤1 the coefficient bound is

```text
 H³ B₀²/C²
 + tH³(3AₘD_*+2B₀B₁+B₁²)
 + μH(2H₁(Aₘ+D_*/2)L_t+L_t²).
```

All constants are nonnegative, including for empty packets. With the family and B₀ uniformly chosen before C, this gives the exact separated C⁻² price for the quadratic part; B₁, Aₘ and L_t can remain in the later t and μ prices. No raw old error enters these quadratic terms. Bounds for the visible B(old,Z), the main fast/self-Gram and its canceled nonzero modes, and the second fundamental array still come from the geometric owners.

For an operator-valued continuation one may choose the original genuine bilinear form for each Gram via `nativeChartGramForm`, use the bilinear form of d(old),dZ for the two old-ordered products, prove operator-valued C^J locally from that same identity and three genuinely smooth remaining forms, and apply `NativeCircleTensor.norm_jet_of_unit_slots` only after obtaining the bound for all unit slots. This needs no dimension factor. A single scalar estimate at prescribed v,w would leave that full-form step open.

## Complete frozen interface for the actual full bilinear form

A direct norm-level route uses the existing tensor cross from T4 and the original tangent operator `TangentGramJets.dividedChange_native_jets` (rather than the scalar-slot endpoint with a similar name). For the other two summands, the fixed linear map
`ContinuousLinearMap.toSesqForm : (D →L[ℝ] D) →L[ℝ] D →L[ℝ] D →L[ℝ] ℝ`
takes the Q2/tangent Riesz operators to actual bilinear forms. It sends A,v,w to inner ℝ v (A w). Its norm is at most one, by applying `ContinuousLinearMap.opNorm_le_bound` twice to the pinned `ContinuousLinearMap.toSesqForm_apply_norm_le` (Mathlib/Analysis/InnerProductSpace/LinearMap.lean 201–216). Its spatial derivatives on a smooth operator field are the composition with that fixed map via `iteratedFDeriv_comp_left`. This avoids a basis, a dimension loss or the conversion of a single slot bound into a tensor estimate.

The frozen head uses the same private local Form norm/space instances as the already elaborated MixedGramTensor.lean. The three imported modules below supply the actual main–strong tensor theorem, actual operator donor theorem and the original tangent operator theorem. Q1 is the scalar predecessor with a frozen interface and its first native check pending. Its one-sided scalar conclusion is not an input to the improved donor price.

```lean
import CriticalEmbedding.ThirdBatch07.MixedGramTensor
import CriticalEmbedding.ThirdBatch07.StrongDonorGram
import CriticalEmbedding.Installation.TangentGramJets

noncomputable section
open Filter
open scoped ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
namespace CriticalEmbedding.ThirdBatch07.TerminalQuadraticTensor
variable {n N : ℕ} {ι κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance
```

```lean
theorem terminal_quadratic_divided_tensor_jets
    (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (I : Finset ι) (L : Finset κ)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (Vd : κ → D → V)
    (A P : ι → ℝ) (B Q : κ → ℝ) (old tangent : D → V)
    (μ C t Lt : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hC : 1 ≤ C)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hold : DifferentiableOn ℝ old O)
    (htangent : JetBudget (J+1) nativeScale O S tangent Lt)
    (ha : ∀ i ∈ I, JetBudget (J+1) nativeScale O S (a i) (A i))
    (hU : ∀ i ∈ I, ContDiffOn ℝ (J+1 : ℕ) (U i) O)
    (bU : ∀ i ∈ I, WeightedJetBound J nativeScale S (U i) (P i))
    (dU : ∀ i ∈ I, positiveJets J S (U i) (t * P i))
    (hb : ∀ j ∈ L, JetBudget (J+1) nativeScale O S (b j) (B j))
    (hV : ∀ j ∈ L, ContDiffOn ℝ (J+1 : ℕ) (Vd j) O)
    (bV : ∀ j ∈ L, ∀ x ∈ S, ‖Vd j x‖ ≤ 1)
    (hQ : ∀ j ∈ L, 0 ≤ Q j)
    (dV : ∀ j ∈ L, positiveJets J S (Vd j) (t * Q j))
    (horth : ∀ x ∈ O, ∀ i ∈ I, ∀ j ∈ L,
      x ∈ tsupport (a i) → x ∈ tsupport (b j) → inner ℝ (U i x) (Vd j x) = 0) :
    let main := μ • packetPosition I a U
    let strong := (μ/(2*C)) • packetPosition L b Vd
    let Z := main + strong + μ^2 • tangent
    let G := fun (Y : D → V) (x : D) => nativeChartGramForm (fderiv ℝ Y x)
    let oldMixed := fun (x : D) =>
      (ContinuousLinearMap.toSesqForm (fderiv ℝ Z x)).comp (fderiv ℝ old x) +
      (ContinuousLinearMap.toSesqForm (fderiv ℝ old x)).comp (fderiv ℝ Z x)
    let H := (2:ℝ)^J
    let H₁ := (2:ℝ)^(J+1)
    let Am := ∑ i ∈ I, A i * P i
    let B₀ := ∑ j ∈ L, B j
    let B₁ := ∑ j ∈ L, B j * Q j
    let Dp := B₀+B₁
    JetBudget J nativeScale O S
      (fun x => (μ^2)⁻¹ • (G (old+Z) x - G old x - oldMixed x - G main x))
      (H^3*B₀^2/C^2 + t*H^3*(3*Am*Dp + 2*B₀*B₁ + B₁^2) +
        μ*H*(2*(H₁*(Am+Dp/2))*Lt + Lt^2))
```

At a common y∈O, oldMixed evaluates first to ⟨d(old)v,dZ w⟩ and then to ⟨dZv,d(old)w⟩; both follow by definition of `toSesqForm`. Apply extensionality in the two slots and `fderiv_add` to obtain the equality of forms on O with the three smooth components. The target form's C^J regularity therefore comes from equality on O, even though old was only assumed differentiable there. The tangent operator output itself has a `WeightedJetBound`; its missing C^J follows from the true X,tangent position regularity exactly as in the older TangentGramJets.lean 166–175. The Q2 output already is a `JetBudget`. Norm bounds on the spatial jets transfer at each x∈S by eventual equality. No smoothness or price is assumed for oldMixed by itself.


## Frozen-candidate signature identity and eight obligations for review

The extracted public declaration has 2008 UTF-8 bytes including final LF, Git blob `077e9e409921e4815cef3c194dd31ce2ad8cf41c`, SHA256 `9b67e44205eeb73efa47d0492c1170cde47bdd5cc29337b71d559378b3ad65ed`.

The three direct production inputs are T4, `MixedGramTensor.packet_gram_cross_divided_tensor_jets` (source 97a5f8f96c7d1540747499afc57002b7049fa6fd, previously native/strict checked); Q2, `StrongDonorGram.strong_gramOperator_divided_slow_column_jets` (frozen header 012abf6d410cba5c659d03afb5171dc0a8db821f, initial producer 3be570080a8af343ecdbcc0c3272c567b11cb544, queued for native acceptance); and `TangentGramJets.dividedChange_native_jets` (0b53b4d01287aa2f1bde45799a3d97511addf4a3, the original full operator result). The existing Q1 frozen scalar header 461e3b3eaee6ac28684b7b265a1d204bbc8e8d24 names the same three maps and preserves the same two mixed terms. Q1's first native run is pending and the candidate does not import a Q1 acceptance assumption.

1. Upgrade each main column to its full J+1 native price Pᵢ from its separately bought zeroth and positive jets. For donor j, ‖Vdⱼ‖≤1 at zeroth order and all positive orders through J+1 are ≤tQⱼ. Hence 1+Qⱼ is a full J+1 allowance, also a grade J allowance. Positive jet prices may be enlarged from tQⱼ to t(1+Qⱼ) because t≥0. This step needs no unit frame or observation point to exist.
2. Use those full raw column prices and the actual amplitudes to price M by H₁Am and the unscaled donor D by H₁Dp, since Σ Bⱼ(1+Qⱼ)=B₀+B₁. The true X=M+(1/(2C))D has a J+1 budget at H₁(Am+Dp/(2C)), hence at H₁(Am+Dp/2) for C≥1. Its actual rescaling μX equals main+strong, before taking derivatives.
3. Apply T4 with exactly the main prices Pᵢ and the donor prices 1+Qⱼ built in step 1. The support-intersection orthogonality is the stated horth and belongs only to main versus donor. The actual cross bilinear form costs H³AmDp(2t+t²)/C.
4. Apply Q2 to the same strong position and true unit/positive inputs without enlarging its leading allowance. Apply the fixed norm-at-most-one `toSesqForm` to its full normalized Riesz operator and transport all its jet estimates by composition with a constant continuous linear map. By `gramOperator_pair`, this form is exactly (μ²)⁻¹G(strong) at all points. The cost is H³B₀²/C²+tH³(2B₀B₁+B₁²).
5. Apply `dividedChange_native_jets` on X and the true unscaled tangent map using the actual budgets of step 2. On O the smoothness of the Gram operator uses the J+1 regularity of both positions, `fderiv_of_isOpen`, adjoint and continuous composition. Apply the same norm-at-most-one `toSesqForm`. Its evaluation by `dividedChange_pair` yields the normalized form of G(μX+μ²W)−G(μX), with price μH(2H₁(Am+Dp/2)Lt+Lt²).
6. On all of O, expand d(old+Z)=d(old)+dZ via the actual differentiability of old and Z. Evaluate the two `toSesqForm` compositions in oldMixed on arbitrary slots, in their displayed orders. Bilinear extensionality and μX=main+strong give the actual three-piece identity. Regularity of the combined left-hand field follows from its equality on O with the three smooth forms; no price or high-order regularity of old itself is imposed.
7. Add the three form-valued budgets from steps 3–5 in that same norm. At every x∈S the identity in step 6 holds in a neighborhood since S⊆O and O is open. It transports all J-jet estimates. The inequalities 2t+t²≤3t and C≥1 and the nonnegativity of every price give exactly the public price, with H³B₀² as its only C⁻² coefficient. No unit-slot sampling, loss of tensor slots, repeated-donor orthogonality, or dimension factor is used.
8. Verify the absolute syntax of the complete header, the production imports, strict native producer and independent consumer, and actual printed axioms. Until the local and remote checks are performed, this remains a candidate. The scalar amplitude family and B₀ must be uniformly chosen before C for this coefficient to be C-independent in a family. The old-background linear strain, physical Fourier payment of all nonzero modes, comparison of the actual main self-Gram to its fast profile and slow H5 mean, and the independent terminal second-array estimate remain outstanding geometric obligations.

## Exact source, reuse boundary and assignment

The fixed paper is global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d, papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex, blob c823daa54a9eac94ac2c2fc5926082c84ab415ab. TeX 2130–2141 explicitly retains overlapping strong corrections, their complete mutual Gram and the tangent quadratic cost; 2188–2207 combines the full normalized Gram beyond its slow means into H7. This interface proves only the displayed quadratic remainder, leaving both actual old-background pairings and the actual main self-Gram visible for their separate geometric and Fourier producers. In a family application the finite donor family and B0 must be chosen uniformly before C; all subsequent physical prices must precede the terminal quantities they are to control. The exact stronger isolated donor C^-2 selection rule is already recorded in H7_DONOR_PRICE_NOTE.md, published at 4cf05a90b5303225678aab59af1731264893980e.

The endpoint is neither a pointwise Gram identity nor a scalar-slot assumption. It derives C^J regularity and the full continuous bilinear-form jet norm for the actual one chart. Original Installation/PulseMetric.lean (a6d5c23e6fa4aaaab3b7f42bb3180ad12883a54b) is the exact one-pulse metric identity and leaves finite jets to other producers. NativeMetricBounds.lean (f0d8cc24c358341583f28ab52aa6965e2243ab0c) supplies reference-metric comparison in inverse charts. MetricDebit.lean (241666df7ef2c01ec4cadd3d155e206ac304348a) constructs a metric after a given debit. ActualMetricHistory.lean (5574632c331f76a01febb447eae7cb8ef551b2dc) transports already paid stage errors across one history. Their responsibilities and files remain unchanged. The original three components, arbitrary-width JetBudget product tools, continuous-linear norm transfer and eventual-equality jet transfer are reused; no replacement Gram, differential, manifold or norm theory is introduced.

The sole producer is CriticalEmbedding/ThirdBatch07/TerminalQuadraticTensor.lean, with only the public theorem CriticalEmbedding.ThirdBatch07.TerminalQuadraticTensor.terminal_quadratic_divided_tensor_jets. The independent complete-type consumer is CriticalEmbedding/ThirdBatch07/TerminalQuadraticTensorIndependentChecks.lean. This blueprint and own-prefix verification records are the rest of the scope. The existing proof agent owns the producer, the reuse agent checks the actual pinned APIs, the independent auditor writes the unchanged anonymous consumer, and root remains the only remote writer. No new team, descendant, timer or automatic wake-up is used. Other owners, the root controls, Lake files and package pins are untouched.

Before registration root has read the original 601 Issue entries plus all consecutive increments through comment7462301333, and the current main is 4cf05a90b5303225678aab59af1731264893980e. The recent ThirdBatch01 kernel-axis handoff, ThirdBatch09 global smoothing comparison, ThirdBatch08 Gaussian witness and B01/AH41 finite-family sublevel continuation are different producers. This is a complementary refinement of the same H7 quadratic assembly, not a second master ledger or dependency graph.

At this freeze Q3 has no Lean body, native exit or axiom output. T4 is already published and verified in the first nine-theorem packet; Q2 is still a real pending dependency, not an axiom. Q3 acceptance/publication requires Q2's accepted source and actual main provenance. Root will publish the phase-one blueprint from actual latest main with expected_sha and force=false, then root and the same independent auditor will read back its entire content and exact Git blob before implementation. Actual strict producer, unchanged full-signature consumer, explicit Lake targets and actual #print axioms remain acceptance gates; the full Theorem 1, elected geometry, physical installation, correction and convergence remain open.

The reuse agent independently checked the proposed head and existing APIs before publication. There is no exported packetPosition JetBudget-sum wrapper in the inspected old tree; Q1's packet_budget is private. A single local finite-sum induction can combine the existing JetBudget.smul and JetBudget.add, with the zero function as the empty family. This private finite-sum proof serves both actual packets. For the Gram-to-form identity, nativeChartGramForm is already `(toSesqForm A).comp A`; bilinear extensionality and adjoint_inner_right identify the true gramOperator with it. The continuous linear transfer uses iteratedFDeriv_comp_left followed by norm_compContinuousMultilinearMap_le, and does not assume that toSesqForm is a norm isometry. The same fixed bridge serves both donor and tangent terms.
