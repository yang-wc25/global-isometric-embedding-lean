import CriticalEmbedding.ThirdBatch07.MixedGramTensor
import CriticalEmbedding.ThirdBatch07.PhysicalMixedGram

/-! Each anonymous consumer has the full type from the reviewed blueprint.
The two imports expose all producers to the same kernel environment. -/

noncomputable section

open scoped ContDiff
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.NativeCircleJets
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.Reference
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram

namespace CriticalEmbedding.ThirdBatch07.IndependentChecks

variable {n N : ℕ} {ι κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

#check @CriticalEmbedding.ThirdBatch07.TerminalMixedGram.row_derivative
#print axioms CriticalEmbedding.ThirdBatch07.TerminalMixedGram.row_derivative

set_option synthInstance.maxHeartbeats 100000 in
example (a : D → ℝ) (U : D → V) (v x : D)
    (ha : DifferentiableAt ℝ a x) (hU : DifferentiableAt ℝ U x) :
    fderiv ℝ (rowPosition a U) x v = leadingVelocity a U v x + slowVelocity a U v x :=
  CriticalEmbedding.ThirdBatch07.TerminalMixedGram.row_derivative
    a U v x ha hU

#check @CriticalEmbedding.ThirdBatch07.TerminalMixedGram.row_ordered_cross
#print axioms CriticalEmbedding.ThirdBatch07.TerminalMixedGram.row_ordered_cross

set_option synthInstance.maxHeartbeats 100000 in
example (a : D → ℝ) (U : D → V) (b : D → ℝ) (W : D → V)
    (v w x : D) (ha : DifferentiableAt ℝ a x) (hU : DifferentiableAt ℝ U x)
    (hb : DifferentiableAt ℝ b x) (hW : DifferentiableAt ℝ W x)
    (horth : x ∈ tsupport a → x ∈ tsupport b → inner ℝ (U x) (W x) = 0) :
    inner ℝ (fderiv ℝ (rowPosition a U) x v) (fderiv ℝ (rowPosition b W) x w) =
      mixedRowRemainder a U b W v w x :=
  CriticalEmbedding.ThirdBatch07.TerminalMixedGram.row_ordered_cross
    a U b W v w x ha hU hb hW horth

#check @CriticalEmbedding.ThirdBatch07.TerminalMixedGram.packet_gram_cross
#print axioms CriticalEmbedding.ThirdBatch07.TerminalMixedGram.packet_gram_cross

set_option synthInstance.maxHeartbeats 100000 in
example (s : Finset ι) (z : Finset κ)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (W : κ → D → V)
    (μ C : ℝ) (v w x : D)
    (ha : ∀ i ∈ s, DifferentiableAt ℝ (a i) x) (hU : ∀ i ∈ s, DifferentiableAt ℝ (U i) x)
    (hb : ∀ j ∈ z, DifferentiableAt ℝ (b j) x) (hW : ∀ j ∈ z, DifferentiableAt ℝ (W j) x)
    (horth : ∀ i ∈ s, ∀ j ∈ z, x ∈ tsupport (a i) → x ∈ tsupport (b j) →
      inner ℝ (U i x) (W j x) = 0) :
    let P := μ • packetPosition s a U
    let Q := (μ / (2*C)) • packetPosition z b W
    coordinateGram (P+Q) x v w - coordinateGram P x v w - coordinateGram Q x v w =
      μ^2/(2*C) * ∑ i ∈ s, ∑ j ∈ z,
        (mixedRowRemainder (a i) (U i) (b j) (W j) v w x +
         mixedRowRemainder (a i) (U i) (b j) (W j) w v x) :=
  CriticalEmbedding.ThirdBatch07.TerminalMixedGram.packet_gram_cross
    s z a U b W μ C v w x ha hU hb hW horth

#check @CriticalEmbedding.ThirdBatch07.MixedGramJets.mixedRowRemainder_jets
#print axioms CriticalEmbedding.ThirdBatch07.MixedGramJets.mixedRowRemainder_jets

set_option synthInstance.maxHeartbeats 100000 in
example (J : ℕ) (O S : Set D)
    (hO : IsOpen O) (hSO : S ⊆ O)
    (a : D → ℝ) (U : D → V) (b : D → ℝ) (W : D → V)
    (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (A P B Q t : ℝ) (ht : 0 ≤ t)
    (ha : JetBudget (J + 1) nativeScale O S a A)
    (hU : ContDiffOn ℝ (J + 1 : ℕ) U O)
    (bU : WeightedJetBound J nativeScale S U P)
    (hdU : positiveJets J S U (t * P))
    (hb : JetBudget (J + 1) nativeScale O S b B)
    (hW : ContDiffOn ℝ (J + 1 : ℕ) W O)
    (bW : WeightedJetBound J nativeScale S W Q)
    (hdW : positiveJets J S W (t * Q)) :
    JetBudget J nativeScale O S (mixedRowRemainder a U b W v w)
      (((2 : ℝ) ^ J) ^ 3 * (A * P) * (B * Q) * (2 * t + t ^ 2)) :=
  CriticalEmbedding.ThirdBatch07.MixedGramJets.mixedRowRemainder_jets
    J O S hO hSO a U b W v w hv hw A P B Q t ht ha hU bU hdU hb hW bW hdW

#check @CriticalEmbedding.ThirdBatch07.MixedGramJets.packet_gram_cross_divided_jets
#print axioms CriticalEmbedding.ThirdBatch07.MixedGramJets.packet_gram_cross_divided_jets

set_option synthInstance.maxHeartbeats 100000 in
example (J : ℕ) (O S : Set D)
    (hO : IsOpen O) (hSO : S ⊆ O) (s : Finset ι) (z : Finset κ)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (W : κ → D → V)
    (A P : ι → ℝ) (B Q : κ → ℝ)
    (μ C t : ℝ) (hμ : μ ≠ 0) (hC : 0 < C) (ht : 0 ≤ t)
    (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (ha : ∀ i ∈ s, JetBudget (J + 1) nativeScale O S (a i) (A i))
    (hU : ∀ i ∈ s, ContDiffOn ℝ (J + 1 : ℕ) (U i) O)
    (bU : ∀ i ∈ s, WeightedJetBound J nativeScale S (U i) (P i))
    (hdU : ∀ i ∈ s, positiveJets J S (U i) (t * P i))
    (hb : ∀ j ∈ z, JetBudget (J + 1) nativeScale O S (b j) (B j))
    (hW : ∀ j ∈ z, ContDiffOn ℝ (J + 1 : ℕ) (W j) O)
    (bW : ∀ j ∈ z, WeightedJetBound J nativeScale S (W j) (Q j))
    (hdW : ∀ j ∈ z, positiveJets J S (W j) (t * Q j))
    (horth : ∀ x ∈ O, ∀ i ∈ s, ∀ j ∈ z,
      x ∈ tsupport (a i) → x ∈ tsupport (b j) → inner ℝ (U i x) (W j x) = 0) :
    let main := μ • packetPosition s a U
    let donor := (μ / (2 * C)) • packetPosition z b W
    JetBudget J nativeScale O S
      (fun x => (coordinateGram (main + donor) x v w - coordinateGram main x v w -
        coordinateGram donor x v w) / μ ^ 2)
      ((((2 : ℝ) ^ J) ^ 3 * (∑ i ∈ s, A i * P i) * (∑ j ∈ z, B j * Q j) *
        (2 * t + t ^ 2)) / C) :=
  CriticalEmbedding.ThirdBatch07.MixedGramJets.packet_gram_cross_divided_jets
    J O S hO hSO s z a U b W A P B Q μ C t hμ hC ht v w hv hw ha hU bU hdU hb hW bW hdW
    horth

#check @CriticalEmbedding.ThirdBatch07.MixedGramTensor.packet_gram_cross_divided_tensor_jets
#print axioms CriticalEmbedding.ThirdBatch07.MixedGramTensor.packet_gram_cross_divided_tensor_jets

set_option synthInstance.maxHeartbeats 100000 in
example (J : ℕ) (O S : Set D)
    (hO : IsOpen O) (hSO : S ⊆ O) (s : Finset ι) (z : Finset κ)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (W : κ → D → V)
    (A P : ι → ℝ) (B Q : κ → ℝ)
    (μ C t : ℝ) (hμ : μ ≠ 0) (hC : 0 < C) (ht : 0 ≤ t)
    (ha : ∀ i ∈ s, JetBudget (J + 1) nativeScale O S (a i) (A i))
    (hU : ∀ i ∈ s, ContDiffOn ℝ (J + 1 : ℕ) (U i) O)
    (bU : ∀ i ∈ s, WeightedJetBound J nativeScale S (U i) (P i))
    (hdU : ∀ i ∈ s, positiveJets J S (U i) (t * P i))
    (hb : ∀ j ∈ z, JetBudget (J + 1) nativeScale O S (b j) (B j))
    (hW : ∀ j ∈ z, ContDiffOn ℝ (J + 1 : ℕ) (W j) O)
    (bW : ∀ j ∈ z, WeightedJetBound J nativeScale S (W j) (Q j))
    (hdW : ∀ j ∈ z, positiveJets J S (W j) (t * Q j))
    (horth : ∀ x ∈ O, ∀ i ∈ s, ∀ j ∈ z,
      x ∈ tsupport (a i) → x ∈ tsupport (b j) → inner ℝ (U i x) (W j x) = 0) :
    let main := μ • packetPosition s a U
    let donor := (μ / (2 * C)) • packetPosition z b W
    JetBudget J nativeScale O S
      (fun x => (μ ^ 2)⁻¹ •
        (nativeChartGramForm (fderiv ℝ (main + donor) x) -
         nativeChartGramForm (fderiv ℝ main x) -
         nativeChartGramForm (fderiv ℝ donor x)))
      ((((2 : ℝ) ^ J) ^ 3 * (∑ i ∈ s, A i * P i) * (∑ j ∈ z, B j * Q j) *
        (2 * t + t ^ 2)) / C) :=
  CriticalEmbedding.ThirdBatch07.MixedGramTensor.packet_gram_cross_divided_tensor_jets
    J O S hO hSO s z a U b W A P B Q μ C t hμ hC ht ha hU bU hdU hb hW bW hdW horth

#check @CriticalEmbedding.ThirdBatch07.PhysicalMixedGram.packet_gram_cross_divided_jets_of_physical_frames
#print axioms CriticalEmbedding.ThirdBatch07.PhysicalMixedGram.packet_gram_cross_divided_jets_of_physical_frames

set_option synthInstance.maxHeartbeats 100000 in
example (J : ℕ) (O S Ω : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (c : D) (s : {r : ℝ // 0 < r})
    (hmap : Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω)
    (I : Finset ι) (L : Finset κ)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (W : κ → D → V)
    (r : ι → {u : ℝ // 0 < u}) (r' : κ → {u : ℝ // 0 < u})
    (A P : ι → ℝ) (B Q : κ → ℝ)
    (μ C t : ℝ) (hμ : μ ≠ 0) (hC : 0 < C) (ht : 0 ≤ t)
    (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (ha : ∀ i ∈ I, JetBudget (J + 1) nativeScale O S (a i) (A i))
    (hb : ∀ j ∈ L, JetBudget (J + 1) nativeScale O S (b j) (B j))
    (hU : ∀ i ∈ I, JetBudget (J + 1) (r i) Ω
      ((fun y : D => c + (s : ℝ) • y) '' S) (U i) (P i))
    (hW : ∀ j ∈ L, JetBudget (J + 1) (r' j) Ω
      ((fun y : D => c + (s : ℝ) • y) '' S) (W j) (Q j))
    (hsU : ∀ i ∈ I, (s : ℝ) ≤ (r i : ℝ))
    (hsW : ∀ j ∈ L, (s : ℝ) ≤ (r' j : ℝ))
    (htU : ∀ i ∈ I, (s : ℝ) / (r i : ℝ) ≤ t)
    (htW : ∀ j ∈ L, (s : ℝ) / (r' j : ℝ) ≤ t)
    (horth : ∀ p ∈ (fun y : D => c + (s : ℝ) • y) '' O, ∀ i ∈ I, ∀ j ∈ L,
      p ∈ tsupport (fun q => a i ((s : ℝ)⁻¹ • (q - c))) →
      p ∈ tsupport (fun q => b j ((s : ℝ)⁻¹ • (q - c))) →
      inner ℝ (U i p) (W j p) = 0) :
    let main := μ • packetPosition I a (fun i y => U i (c + (s : ℝ) • y))
    let donor := (μ / (2 * C)) • packetPosition L b (fun j y => W j (c + (s : ℝ) • y))
    JetBudget J nativeScale O S
      (fun x => (coordinateGram (main + donor) x v w - coordinateGram main x v w -
        coordinateGram donor x v w) / μ ^ 2)
      ((((2 : ℝ) ^ J) ^ 3 * (∑ i ∈ I, A i * P i) * (∑ j ∈ L, B j * Q j) *
        (2 * t + t ^ 2)) / C) :=
  CriticalEmbedding.ThirdBatch07.PhysicalMixedGram.packet_gram_cross_divided_jets_of_physical_frames
    J O S Ω hO hSO c s hmap I L a U b W r r' A P B Q μ C t hμ hC ht v w hv hw ha hb hU hW
    hsU hsW htU htW horth

end CriticalEmbedding.ThirdBatch07.IndependentChecks
