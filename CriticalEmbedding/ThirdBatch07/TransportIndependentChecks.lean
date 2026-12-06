import CriticalEmbedding.ThirdBatch07.TransportedResidualGram

/-! Independent consumers of both frozen vector residual interfaces. -/

noncomputable section

open scoped ContDiff
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.NativeCircleJets
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.Reference
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram

namespace CriticalEmbedding.ThirdBatch07.TransportIndependentChecks

variable {n N d : ℕ} {ι κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "F" => EuclideanSpace ℝ (Fin d)

#check @CriticalEmbedding.ThirdBatch07.TransportedResidualGram.masked_transport_packet_eq
#print axioms CriticalEmbedding.ThirdBatch07.TransportedResidualGram.masked_transport_packet_eq

set_option synthInstance.maxHeartbeats 100000 in
example (s : Finset ι) (e : OrthonormalBasis (Fin d) ℝ F) (T : D → F →L[ℝ] V)
    (m : ι → D → ℝ) (R : ι → D → F) :
    (fun x => ∑ i ∈ s, m i x • T x (R i x)) =
      packetPosition (s ×ˢ (Finset.univ : Finset (Fin d)))
        (fun ik x => m ik.1 x * inner ℝ (e ik.2) (R ik.1 x))
        (fun ik x => T x (e ik.2)) :=
  CriticalEmbedding.ThirdBatch07.TransportedResidualGram.masked_transport_packet_eq
    s e T m R

#check @CriticalEmbedding.ThirdBatch07.TransportedResidualGram.masked_transport_cross_divided_tensor_jets
#print axioms CriticalEmbedding.ThirdBatch07.TransportedResidualGram.masked_transport_cross_divided_tensor_jets

set_option synthInstance.maxHeartbeats 100000 in
example (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (s : Finset ι) (z : Finset κ) (e : OrthonormalBasis (Fin d) ℝ F)
    (T : D → F →L[ℝ] V) (m : ι → D → ℝ) (R : ι → D → F)
    (b : κ → D → ℝ) (W : κ → D → V) (M H : ι → ℝ) (B Q : κ → ℝ)
    (P μ C t : ℝ) (hμ : μ ≠ 0) (hC : 0 < C) (ht : 0 ≤ t)
    (hm : ∀ i ∈ s, JetBudget (J+1) nativeScale O S (m i) (M i))
    (hR : ∀ i ∈ s, JetBudget (J+1) nativeScale O S (R i) (H i))
    (hT : ContDiffOn ℝ (J+1 : ℕ) T O) (bT : WeightedJetBound J nativeScale S T P)
    (dT : positiveJets J S T (t*P))
    (hb : ∀ j ∈ z, JetBudget (J+1) nativeScale O S (b j) (B j))
    (hW : ∀ j ∈ z, ContDiffOn ℝ (J+1 : ℕ) (W j) O)
    (bW : ∀ j ∈ z, WeightedJetBound J nativeScale S (W j) (Q j))
    (dW : ∀ j ∈ z, positiveJets J S (W j) (t*Q j))
    (horth : ∀ x ∈ O, ∀ i ∈ s, ∀ j ∈ z,
      x ∈ tsupport (m i) → x ∈ tsupport (b j) →
      ∀ u : F, inner ℝ (T x u) (W j x) = 0) :
    let main := μ • (fun x => ∑ i ∈ s, m i x • T x (R i x))
    let donor := (μ / (2*C)) • packetPosition z b W
    JetBudget J nativeScale O S
      (fun x => (μ^2)⁻¹ •
        (nativeChartGramForm (fderiv ℝ (main + donor) x) -
         nativeChartGramForm (fderiv ℝ main x) -
         nativeChartGramForm (fderiv ℝ donor x)))
      ((((2 : ℝ)^J)^3 * (d : ℝ) *
        (∑ i ∈ s, ((2 : ℝ)^(J+1) * M i * H i) * P) *
        (∑ j ∈ z, B j * Q j) * (2*t + t^2)) / C) :=
  CriticalEmbedding.ThirdBatch07.TransportedResidualGram.masked_transport_cross_divided_tensor_jets
    J O S hO hSO s z e T m R b W M H B Q P μ C t hμ hC ht hm hR hT bT dT hb hW bW dW horth

end CriticalEmbedding.ThirdBatch07.TransportIndependentChecks
