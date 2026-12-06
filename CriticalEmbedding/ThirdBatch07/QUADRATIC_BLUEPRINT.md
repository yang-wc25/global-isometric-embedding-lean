# C07.H7Cross.Q1: the actual terminal quadratic Gram assembly

Status: one complete public interface, reviewed by the existing proof, reuse and independent-audit agents before any proof body. This refines the existing I02c/H7 node and the ThirdBatch07 claim; it does not claim the unresolved geometric H7 cancellation or create a replacement coordination graph.

The previously published input is the first nine-theorem packet at `5879de3d8708276d4784e2b01da7ad072e67594d`. Root checked its full 38-file readback, and the independent reviewer checked all nine canonical Lean sources and four core records. The latest ownership read includes the initial 601 Issue comments, the complete later deltas, and the additional comments through 7461507196 on 2026-12-06. No same actual three-piece terminal quadratic consumer was claimed. Main `2079beb53a14c2823de97c61bfa8e3a45544fe77` differed from that proof packet only in ThirdBatch02's metric-dictionary plan and graph. The later publication uses the actual latest main with `expected_sha` and `force=false`, preserving all other owners' paths.

Only `CriticalEmbedding/ThirdBatch07/TerminalQuadraticGram.lean`, its independent check file, this blueprint and the existing own-prefix validation records are in this refinement. The unique planned public declaration is `CriticalEmbedding.ThirdBatch07.TerminalQuadraticGram.terminal_quadratic_remainder_jets`. Root remains the sole remote writer; the existing proof agent writes the producer, the existing reuse agent verifies the old APIs, and the existing audit agent writes the independent complete-signature consumer. No additional agent, branch, timer or automatic wake-up is involved.

## Fixed module context

```lean
import CriticalEmbedding.ThirdBatch07.MixedGramJets
import CriticalEmbedding.Installation.TangentGramJets

noncomputable section
open Filter
open scoped ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open CriticalEmbedding.ThirdBatch07.MixedGramJets

namespace CriticalEmbedding.ThirdBatch07.TerminalQuadraticGram
variable {n N : ℕ} {ι κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
```

## Exact residual on the actual old chart

Write γ(A)(v,w) for `NormalStrain.coordinateGram A x v w`. Let P be the old terminal native graph, M=packetPosition I a U and D=packetPosition L b V the two unscaled packets. Set N=μM, S=(μ/(2C))D, X=M+D/(2C), T=μ²W, Z=N+S+T. Multiplication denotes pointwise scalar multiplication. Let B(P,Z)(v,w)=⟨dP(v),dZ(w)⟩+⟨dZ(v),dP(w)⟩.

For the same P, x, v and w the exact identity is

    [γ(P+Z) − γ(P) − B(P,Z) − γ(N)]/μ²
      = [γ(N+S) − γ(N) − γ(S)]/μ²
        + γ(S)/μ²
        + [γ(μX+μ²W) − γ(μX)]/μ².

This follows from d(P+Z)=dP+dZ and the function identity N+S=μX. No geometric linear strain is discarded: B(P,Z) remains explicit with both actual ordered pairings on the left. Differentiability of P on the open buffer suffices for this equality there, even if P has no uniform high-jet budget, since P cancels out of the displayed residual. The resulting scalar field has C^J regularity by equality on the open buffer. No double counting of S self or either order against W occurs.

## A concrete budget from component inputs

Use the parameter and factor assumptions of `packet_gram_cross_divided_jets`, additionally 0<μ≤1, C>0 and 0≤t≤1. Use a budget `JetBudget (J+1) nativeScale O S₀ W Lₜ` for the actual unscaled tangent primitive, with the same S₀⊆O and open O. Let Aₘ=ΣᵢAᵢPᵢ, A_d=ΣⱼBⱼQⱼ, H=2^J, H₁=2^(J+1). Each frame has true full order J+1 price Pᵢ or Qⱼ, derived from its zero-order bound and its existing positive-jet bound tPᵢ or tQⱼ because t≤1. Products and finite sums give a price H₁Aₘ for M and H₁A_d for D. Thus X has price Aₓ=H₁(Aₘ+A_d/(2C)) before application of the tangent estimate. It is unnecessary to assume a new total position, velocity or Gram budget for X.

The frozen theorem `terminal_quadratic_remainder_jets` takes those component inputs, P with `DifferentiableOn ℝ P O`, W with the displayed true position price, and arbitrary fixed slots ‖v‖,‖w‖≤1. Its conclusion is a JetBudget for the exact left-hand field above at the following cost:

    H³ Aₘ A_d (2t+t²)/C  +  (H/4)(H₁ A_d)²/C²  +  μ H(2 Aₓ Lₜ+Lₜ²).

* The first term is C07's proved `MixedGramJets.packet_gram_cross_divided_jets` on the original two packets.
* The second uses `DonorGramJets.total_metric_and_ordered_jets`, directly downstream of `total_gram_jets`. Its `totalPosition L b V μ C` is identically (μ/(2C))D by finite-sum scalar distributivity. Division by μ² removes exactly its μ² factor. No pointwise switch assumptions about two different donors are justified.
* The third uses `TangentGramJets.dividedMetric_native_jets` with X and W above. All donor–tangent and main–tangent pairs, their reversed slot orders, and the tangent self-Gram are present. The actual signed geometric primitive prices can be supplied from `TangentProfileBudget.exists_uniform_sine_position_budget` then summed.
* To state a full tensor result, use the established `nativeChartGramForm`, its induced-metric evaluation, and the actual mixed bilinear form of dP,dZ. The supremum over all unit slots can be lifted by `NativeCircleTensor.norm_jet_of_unit_slots` after proving the combined field is C^J via the cancellation identity. A bound for a fixed pair alone has smaller scope.

For C≥1,t≤1, this has the numerical form K₁/C² + K₂(t+μ), with K₁=H(H₁A_d)²/4, and K₂ bounded using Aₓ≤H₁(Aₘ+A_d/2). The multiplicative donor constant has the paper's C-independent status only when its actual unscaled profile budgets were fixed uniformly in C. Bounds selected independently for each C cannot establish the order of choices in H7.

## Exact unclosed geometric terms

1. `TerminalFourierData.physical_master_gram` (FourPartMean.lean 162ff.) and `physical_residual_gram` (283ff.) identify the physical torus realization of the frozen coefficient polynomial with the product of the *fast* velocities. The latter is the sum of masked angular derivatives of the two-mode primitives against the actual residual phase covectors. The full derivative of M also differentiates masks, the actual slow four-vector coefficients, the old-pulse parameter and all transported columns. A uniform finite-J comparison of the two true velocities/Grams, across actual charts with the correct old width losses, is required. The Haar and formal zero-mode calculations, including genuine same-axis site interference, do not prove this comparison. The statement about R3 controls the true primitive's size; by itself it does not show its slow derivative is small.
2. The old mixed form B(P,Z) consists of main/old, donor/old and tangent/old. `DonorJets.physicalCharge_weightedJets` prices donor/old *after* adding the correct modeled signed row and requires that the preceding actual second array supply its divided row errors. For main/old the residual E component of the model is unused but the selected master can be a receiving held row, so its old contraction generally has a leading oscillatory term. `TangentPrimitive.sinePosition_mixed_strain` gives one actual tangent strain and its slow remainder. The owner must prove that the sum of these leading old strains and all nonzero Fourier modes of γ(N) cancels for the same actual equated H3/H4 selectors, good-copy partitions, old true columns and tangent lifts. In particular a tangent displacement has an O(μ²) old linear strain before dividing, which is normally order one after dividing.
3. Only the zero characters of the leading main Gram are the terminal H5 debits. The ordinary/pulse debits belong to the preceding stages. The produced finite bounds for raw data must come from the one actual map in H2 and the elected pre-priced class with the permitted dependence on ε,C,J. The H7 second-array assertion needs actual displacement Hessians, normal projector tilt, the strong donor's second factor 1/C on the supported row and the old raw tangential leakage. None follows from a bound on a metric coefficient. Same-chart signed-window persistence, height and global assembly are later stages.

This formulation targets an additional positive statement about an actually specified map. Replacing the left side with γ(P+Z)−γ(P)−the H5 means and assuming a single bound on the remainder of γ(N)+B(P,Z) would hide the preceding unresolved geometric/Fourier cancellation behind an input.

## Frozen complete Lean header

The integration module below has no proof body at this freeze. Here D and V are the native Euclidean spaces already used, and the imported names are the same as in MixedGramJets. The scale condition C>0 suffices for the displayed exact constant. The specialization C≥1 only enters the later uniform simplification.

```lean
theorem terminal_quadratic_remainder_jets
    (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (I : Finset ι) (L : Finset κ)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (Vd : κ → D → V)
    (A P : ι → ℝ) (B Q : κ → ℝ) (old tangent : D → V)
    (μ C t Lt : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hC : 0 < C)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hold : DifferentiableOn ℝ old O)
    (htangent : JetBudget (J+1) nativeScale O S tangent Lt)
    (ha : ∀ i ∈ I, JetBudget (J+1) nativeScale O S (a i) (A i))
    (hU : ∀ i ∈ I, ContDiffOn ℝ (J+1 : ℕ) (U i) O)
    (bU : ∀ i ∈ I, WeightedJetBound J nativeScale S (U i) (P i))
    (dU : ∀ i ∈ I, positiveJets J S (U i) (t * P i))
    (hb : ∀ j ∈ L, JetBudget (J+1) nativeScale O S (b j) (B j))
    (hV : ∀ j ∈ L, ContDiffOn ℝ (J+1 : ℕ) (Vd j) O)
    (bV : ∀ j ∈ L, WeightedJetBound J nativeScale S (Vd j) (Q j))
    (dV : ∀ j ∈ L, positiveJets J S (Vd j) (t * Q j))
    (horth : ∀ x ∈ O, ∀ i ∈ I, ∀ j ∈ L,
      x ∈ tsupport (a i) → x ∈ tsupport (b j) → inner ℝ (U i x) (Vd j x) = 0) :
    let main := μ • packetPosition I a U
    let strong := (μ / (2*C)) • packetPosition L b Vd
    let Z := main + strong + μ^2 • tangent
    let oldMixed := fun x =>
      inner ℝ (fderiv ℝ old x v) (fderiv ℝ Z x w) +
      inner ℝ (fderiv ℝ Z x v) (fderiv ℝ old x w)
    let H := (2:ℝ)^J
    let H₁ := (2:ℝ)^(J+1)
    let Am := ∑ i ∈ I, A i * P i
    let Ad := ∑ j ∈ L, B j * Q j
    let Ax := H₁ * (Am + Ad / (2*C))
    JetBudget J nativeScale O S
      (fun x => (coordinateGram (old+Z) x v w - coordinateGram old x v w -
        oldMixed x - coordinateGram main x v w) / μ^2)
      (H^3 * Am * Ad * (2*t+t^2) / C + (H/4) * (H₁*Ad)^2 / C^2 +
        μ * (H * (2*Ax*Lt + Lt^2)))
```

## Dependency refinement and actual reuse

The theorem header above is exactly 1930 UTF-8 bytes including its final LF, Git blob `461e3b3eaee6ac28684b7b265a1d204bbc8e8d24`, SHA256 `890266ab2724ceaad89605b995e0b4a1326955fb9689e2f484f321c7cbfdeee3`. There is one public theorem; all algebra and budget helpers stay private.

| Node | Inputs | Output and verification obligation |
| --- | --- | --- |
| Q1.1 | Existing C07 factor inputs, `0 ≤ t ≤ 1` | Upgrade each old column to its true order `J+1` bound from zero-order and positive derivatives; retain its given regularity. |
| Q1.2 | Q1.1, each actual scalar amplitude | Product and finite-sum budgets for the same M, D and X, with prices H₁Aₘ, H₁A_d and Aₓ. No aggregate remainder-budget hypothesis. |
| Q1.3 | Published `MixedGramJets.packet_gram_cross_divided_jets` | Actual main–strong cross term at the exact first displayed cost. |
| Q1.4 | Existing `DonorGramJets.total_metric_and_ordered_jets` | Actual strong self-Gram divided by μ², using `totalPosition = (μ/(2C))D` and the second displayed cost. |
| Q1.5 | Q1.2 and the given tangent primitive budget | Existing `TangentGramJets.dividedMetric_native_jets` on exactly X and tangent, including both cross orders and the tangent self-term. |
| Q1.6 | Actual differentiability of old and all three true displacements | Pointwise Gram identity on open O; keep both old mixed products explicit. This cancels old algebraically without imposing a high-jet old budget. |
| Q1.7 | Q1.3–Q1.6 and regularity of the actual positions | Sum the three bounds, prove C^J on O by local equality, and transport to the exact frozen left-hand field. |
| Q1.8 | Full frozen type and source identity | Independent anonymous consumer of the complete head, strict author/consumer Lean, explicit module Lake build and actual `#print axioms`. |
| Q1.9 | Latest ownership/main read and complete validation record | Root-only non-forced main CAS, complete byte/blob readback and independent core readback. |

Direct prior APIs are `MixedGramJets.lean` blob `85b32e0a9a040af9128de9704b616c77552513f4`, `DonorGramJets.lean` blob `97dee1bec7480f333c73b917f69c924e166e820c`, and `TangentGramJets.lean` blob `0b53b4d01287aa2f1bde45799a3d97511addf4a3`. The latter two old theorems return `WeightedJetBound`, not `JetBudget`; Q1.6–Q1.7 must genuinely establish the missing regularity. Their exact constants were checked from their actual bodies. No new Mathlib dependency, Lake option, package pin or imported owner's source is required.

The paper reference remains the fixed repository commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, file `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex` (blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`), especially lines 2099–2141 and 2183–2207. The interpretation is an explicit partial estimate in that dependency graph. The frozen result concerns arbitrary fixed unit slots v,w and is not yet a full tensor-operator budget. It allows empty finite packets, n=0, N=0 and J=0; it adds no nonemptiness, orientation or connectedness restriction. `C>0` is sufficient in this head. Only the later numerical simplification uses `C≥1` and independently selected component prices.

At freeze there is no Q1 Lean proof body, native exit code or axiom result. These are required after this blueprint's publication and full readback. Full H7, the actual signed old-background/Fourier cancellation, the main fast/self-Gram comparison, the second fundamental array, the elected geometric data, global installation/correction/convergence, and the exact Theorem 1 remain open. The oldMixed expression is a visible unpaid geometric term, not a premise asserting the target estimate.
