# C07.H7Cross.Q2: the full strong-donor Gram with a separated leading price

This freezes one complete interface within the existing terminal quadratic part of I02c/H7. It has no Lean proof body or native result at this freeze. The fixed paper is global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d, papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex, Git blob c823daa54a9eac94ac2c2fc5926082c84ab415ab, especially lines 2122–2141 and 2188–2206. Its donor buffers allow overlapping columns and repeated axes.

## Frozen context and one public interface

```lean
import CriticalEmbedding.ThirdBatch07.TerminalMixedGram
import CriticalEmbedding.Installation.NativeAccelerationJets

noncomputable section
open Filter
open scoped ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.ThirdBatch07.TerminalMixedGram

namespace CriticalEmbedding.ThirdBatch07.StrongDonorGram
variable {n N : ℕ} {κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
```

```lean
theorem strong_gramOperator_divided_slow_column_jets
    (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (L : Finset κ) (b : κ → D → ℝ) (Vd : κ → D → V) (B Q : κ → ℝ)
    (μ C t : ℝ) (hμ : 0 < μ) (hC : 1 ≤ C) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hb : ∀ j ∈ L, JetBudget (J+1) nativeScale O S (b j) (B j))
    (hV : ∀ j ∈ L, ContDiffOn ℝ (J+1 : ℕ) (Vd j) O)
    (bV : ∀ j ∈ L, ∀ x ∈ S, ‖Vd j x‖ ≤ 1)
    (hQ : ∀ j ∈ L, 0 ≤ Q j)
    (dV : ∀ j ∈ L, positiveJets J S (Vd j) (t * Q j)) :
    let strong := (μ / (2*C)) • packetPosition L b Vd
    let H := (2 : ℝ)^J
    let B₀ := ∑ j ∈ L, B j
    let B₁ := ∑ j ∈ L, B j * Q j
    JetBudget J nativeScale O S (fun x => (μ^2)⁻¹ • gramOperator strong x)
      (H^3 * B₀^2 / C^2 + t * H^3 * (2*B₀*B₁ + B₁^2))
```

## Dependency refinement

1. Keep the given column regularity. A zeroth derivative costs at most 1 on S, by `norm_iteratedFDeriv_zero`. From `positiveJets J S (Vd j) (t*Q j)` every order 1 through J+1 costs at most tQⱼ. Thus the actual full column has a `WeightedJetBound (J+1) nativeScale S` at price 1+tQⱼ. This also works for J=0. S can be empty. The scalar price Bⱼ is nonnegative from hb even in that case.
2. Reuse the existing published `DonorGramJets.total_gram_jets` (DonorGramJets.lean 134–141) directly: its output is the full `WeightedJetBound J nativeScale S (gramOperator (totalPosition L b Vd μ C))` on D →L[ℝ] D. `totalPosition L b Vd μ C` is the same function as strong by `Finset.smul_sum` and `smul_smul`. All ordered cross terms are already in that operator. Smoothness follows from the genuine C^(J+1) rows by `ContDiffOn.sum`, constant scalar multiplication and `hstrong.fderiv_of_isOpen hO (by simp)`. If `hd : ContDiffOn ℝ J (fderiv ℝ strong) O`, use `let adj := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := D) (F := V)` and `(adj.contDiff.comp_contDiffOn hd).clm_comp hd` for the C^J of `gramOperator strong`. This exact composition is already used in DonorGramJets.lean 213–216 and TangentGramJets.lean 167–170. `JetBudget.const_smul` at (μ²)⁻¹ gives the displayed actual operator and cancels the μ² from the old bound. There is no need for the Q1 private scalar lemma, evaluation on slots, dimensional conversion factor, or another duality theorem. The existing public `gramOperator_pair` enables later extraction of actual scalar entries.
3. Put H=2^J, B₀=ΣBⱼ, B₁=ΣBⱼQⱼ. The actual old price is
   `(H/4)[2^(J+1) Σ Bⱼ(1+tQⱼ)]²/C² = H³(B₀+tB₁)²/C²`.
   Here `Σ Bⱼ(1+tQⱼ)=B₀+tB₁` exactly. Extract the pure B₀² term. As 0≤t≤1≤C and B₀,B₁≥0, the remaining term
   `H³(2tB₀B₁+t²B₁²)/C² ≤ tH³(2B₀B₁+B₁²)`. No factor of C or Q enters the displayed C⁻² coefficient. The required strong prefactor 1/2 cancels precisely the derivative-cost 2 between grades J and J+1. Bounds at t=0, L empty, n=0 and N=0 remain valid.
4. The component inputs are the true unscaled bⱼ and unit-bounded Vdⱼ. If the Bⱼ are fixed uniformly before C, its leading term has exactly the paper's order of choices while Qⱼ may depend on C and on the previous geometric data. A bound merely chosen anew for every C does not establish uniformity of B₀. This result supplies a refined self-Gram for the three-piece equation of Q1. The frozen scalar *inequality* of Q1 cannot simply have its middle summand replaced by a smaller number without returning to that three-piece equation.

## Existing interfaces and ownership coverage

The actual `DonorGramJets.lean` at 97dee1bec7480f333c73b917f69c924e166e820c, lines 134–207, prices the full donor sum and its ordered pair expansion through the generic full column budget Qⱼ. It has no separate bound for the zero- versus positive-order column jets and no separation of the Qⱼ into the t-priced part. `TangentGramJets` prices different increments. The C07 packet and Q1 have separate positive-order information on columns but only the main–strong cross term presently exploits it. Q1's self-term still uses a full column allowance Qⱼ at leading order. No matching declaration was found in the local registry, the old Installation sources, C07 frozen interfaces, or the original and continuously updated Issue claims. Root additionally read the complete consecutive increments through 7461819038. Main c281e23db6acb0985268a3250a8a39ba2f5d9d44 differs from the R4 blueprint publication f14d0776 by four commits and 34 paths belonging only to ThirdBatch04, ThirdBatch05, ThirdBatch09 and ThirdBatch10. No C07 source, original imported source, root coordination/control or dependency pin changed. The actual next publication still rechecks current main and uses expected_sha with force=false. The proposed output controls all derivatives of the full normalized Riesz Gram operator in operator norm, including source dimension zero. Producing the chosen geometric donor buffer and the uniform scalar amplitude family, and obtaining the other H7 terms, remain upstream / downstream obligations.

## Frozen identity, finer DAG and execution boundary

The complete theorem header has 854 UTF-8 bytes including its final LF, Git blob `012abf6d410cba5c659d03afb5171dc0a8db821f`, SHA256 `4043f4b7ec93c01697fe80cb78a5f2461fd1b9819bd3b001fe429c6f9c18c43a`. The sole producer is `CriticalEmbedding/ThirdBatch07/StrongDonorGram.lean`, sole new public name `CriticalEmbedding.ThirdBatch07.StrongDonorGram.strong_gramOperator_divided_slow_column_jets`; its independent full-signature consumer is `CriticalEmbedding/ThirdBatch07/StrongDonorIndependentChecks.lean`. All other helpers are private. No package, public definition, root entry, lakefile or owner-external source is modified.

| Node | Exact obligation | Reuse or successor |
| --- | --- | --- |
| Q2.1 | Combine true zero-order unit bound with the paid positive derivatives, through J+1 | Existing WeightedJetBound and positiveJets; private assembly only. |
| Q2.2 | Prove actual strong position regularity and its identity with the old totalPosition | Original scalar/vector product, finite sum and scalar multiplication. |
| Q2.3 | Apply the old full Gram operator theorem to exactly that totalPosition | `DonorGramJets.total_gram_jets`, with column price 1+tQ. |
| Q2.4 | Supply C^J for the actual adjoint-composition operator and divide by μ² | Existing fderiv regularity, continuous-linear adjoint/composition and JetBudget.const_smul. |
| Q2.5 | Rewrite the genuine sum of prices to H³(B₀+tB₁)²/C² | Finite distributivity and the exact grade identity 2^(J+1)=2H. |
| Q2.6 | Keep the leading term and bound only the two remaining terms using C≥1, t≤1 | H³B₀²/C² + tH³(2B₀B₁+B₁²), all prices explicitly nonnegative. |
| Q2.7 | Consume the unchanged complete operator head and inspect its actual axioms | Strict producer, strict anonymous consumer, explicit Lake build, only standard Lean axioms. |
| Q2.8 | Publish verified sources and exact outcomes without touching others' paths | Latest main CAS, full byte/blob readback and independent core readback. |

The finite donor family L and its aggregate amplitude ceiling B₀ must be selected uniformly before C to obtain the paper's C-independent leading constant. The old-column derivative prices Q may then depend on C: their contribution is multiplied by the later small ratio t. This is a refinement of the current partial estimate, not a claimed counterexample to the paper. It does not produce the actual common donor family, good-copy partitions, unit normal columns or raw physical budgets. It assumes no final metric, Gram or remainder estimate.

Q1's native acceptance is still pending at this freeze. Q2 does not import that candidate and does not replace the right side of an accepted inequality by a smaller quantity without a proof. A later joint estimate must use the actual three-piece identity afresh, keeping the old-background linear strain and the main self-Gram visible. The normalized full operator here pairs to the same geometric coordinateGram by the existing gramOperator_pair; no fixed-slot or dimension-dependent shortcut is used.

The original three direct agents continue. The proof agent implements this one producer after the blueprint is published and fully read back; the reuse agent checks existing dependency APIs; the independent reviewer prepares the complete consumer. Root alone manages publication and the current shared native queue. There are no descendants, replacement teams, branches, automatic reports or wake-ups. All early failures and source versions are retained. Full H7, second-array normalization, same-map Fourier cancellation, installation/correction/convergence and the exact global Theorem 1 remain open.
