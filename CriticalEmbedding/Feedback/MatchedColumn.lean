import CriticalEmbedding.Feedback.RefinementGate
import CriticalEmbedding.Feedback.SlotPayments

/-! The nominal and installed columns can have different slow
representatives from the very first visit. Their common phase converts
one value estimate and two separate budgets into a tensor estimate. -/

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000


namespace PhysicalBand
variable {m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
local notation "Site" => MixedPhysicalSite Key idx n M


local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096


variable [T2Space M] [CompactSpace M]
local notation "Raw" => TensorSection (I:=IM) (M:=M)


open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers
variable [BoundarylessManifold 𝓘(ℝ,E n) M] {stage : ℕ}


def matchedVelocityPrice (J : ℕ) (K E₀ freq : ℝ) :=
  max 1 (max ((4+4*freq)*K)
    (max (8*K+2*freq*E₀) ((1+(2:ℝ)^J*(2*freq))*K)))

theorem matched_velocity_prices {J : ℕ} {K E₀ freq t g : ℝ}
    (d : Pos) (small : (d:ℝ) ≤ 1) (kn : 0 ≤ K) (tn : 0 ≤ t) (gn : 0 ≤ g)
    (guard : (d:ℝ)*t ≤ 2*g) :
    let P := matchedVelocityPrice J K E₀ freq
    0 < P ∧
    4*((d:ℝ)*(K*t)) + 2*freq*(2*(K*t)) ≤ P*t ∧
    4*((d:ℝ)*(K*t)) + 2*freq*(E₀*g) ≤ P*g ∧
    (1+(2:ℝ)^J*(2*freq))*(K*t) ≤ P*t := by
  intro P
  have a : (4+4*freq)*K ≤ P := le_trans (le_max_left ..) (le_max_right ..)
  have b : 8*K+2*freq*E₀ ≤ P :=
    le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))
  have c : (1+(2:ℝ)^J*(2*freq))*K ≤ P :=
    le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))
  refine ⟨zero_lt_one.trans_le (le_max_left ..),?_,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right a tn)
    linarith only [mul_le_of_le_one_left (mul_nonneg kn tn) small]
  · apply le_trans _ (mul_le_mul_of_nonneg_right b gn)
    linarith only [mul_le_mul_of_nonneg_left guard kn]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right c tn

#print axioms matched_velocity_prices


theorem matched_column (par : PhysicalFeedbackParameters n stage) (J : ℕ)
    {K E₀ freq h : ℝ} (kn : 0 ≤ K) (en : 0 ≤ E₀) (hp : 0 < h) (unit : h ≤ 1)
    (d : Pos) (small : (d:ℝ) ≤ 1) (guard : (d:ℝ)*h^(-par.η) ≤ 2*h^(blockExponent stage/1024))
    (c : X) (ξ : StrongDual ℝ X) (hf : ‖ξ‖ ≤ freq)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    {W U : QuarticWeight n M} (j : Fin W.count) (l : Fin U.count)
    (sw : ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField j)) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField l))
    (S : Set M) (closed : IsClosed S) (owned : S ⊆ e.source)
    (old : tsupport (W.realField j) ⊆ S ∧ tsupport (W.imagField j) ⊆ S)
    (live : tsupport (U.realField l) ⊆ S ∧ tsupport (U.imagField l) ⊆ S)
    (O : Set X) (op : IsOpen O) (inside : e '' S ⊆ O) (target : O ⊆ e.target)
    (earlier : SlowSlot (8*(J+1)) d c ξ e O W j (K*h^(-par.η)))
    (later : SlowSlot (8*(J+1)) d c ξ e O U l (K*h^(-par.η)))
    (gap : ∀ x ∈ e '' S,
      ‖U.realField l (e.symm x)-W.realField j (e.symm x)‖ ≤ (d:ℝ)^2*(E₀*h^(blockExponent stage/1024)) ∧
      ‖U.imagField l (e.symm x)-W.imagField j (e.symm x)‖ ≤ (d:ℝ)^2*(E₀*h^(blockExponent stage/1024))) :
    let P := matchedVelocityPrice (8*(J+1)) K E₀ freq
    ForcingJet J d e.target (e '' S) (chartTensorField e (gramChange (W:=W) (U:=U) j l))
      (visitOrderMass J P * h^incomingExponent par) := by
  intro P
  have tn := Real.rpow_nonneg hp.le (-par.η)
  have gn := Real.rpow_nonneg hp.le (blockExponent stage/1024)
  obtain ⟨p,base,diff,high⟩ := matched_velocity_prices (J:=8*(J+1)) (E₀:=E₀) (freq:=freq)
    d small kn tn gn guard
  have speed := mul_nonneg kn tn
  apply owner_gram_change_on_support par J p hp unit d e he (ownerTable W d c ξ)
    (ownerTable U d c ξ) j l sw su S closed owned old live O op inside target
  · intro x hx
    have seen := slot_payments d c ξ hf speed (mul_nonneg en gn) e he op target j l sw su
      earlier later x (inside hx) (gap x hx)
    exact ⟨seen.1.trans base,seen.2.trans diff⟩
  · have early := slot_clock d small c ξ hf speed e he op target j earlier
    exact ⟨early.1.increase high,early.2.increase high⟩
  · have late := slot_clock d small c ξ hf speed e he op target l later
    exact ⟨late.1.increase high,late.2.increase high⟩

#print axioms matched_column

end PhysicalBand
end CriticalEmbedding.Feedback
