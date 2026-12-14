import CriticalEmbedding.Feedback.MatchedVisits
import CriticalEmbedding.Feedback.NominalPair

/-! Uniform entrance for the first Hermite profile invoice and the
nominal slow bound on the common physical chart. -/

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




theorem first_profile_entry (par : PhysicalFeedbackParameters n stage)
    (angle : par.η < blockExponent stage/400000)
    (C : ℝ) (cn : 0 ≤ C) :
    ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
    ∀ w : Pos, (w:ℝ) ≤ Real.sqrt (h^blockExponent stage) →
    let d := registeredPrimaryWidth w
    ∀ q : ℝ, q ≤ C*h^(-par.η)*(d:ℝ)^3 →
      (d:ℝ)*q ≤ (d:ℝ)^3*h^(blockExponent stage/1024) := by
  let e := blockExponent stage
  let gap := e/2-par.η-e/1024
  have positive : 0 < gap := by
    unfold gap e
    linarith only [angle,blockExponent_pos stage]
  have tends : Tendsto (fun h : ℝ => h^gap) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt,Real.zero_rpow positive.ne'] using
      (Real.continuous_rpow_const positive.le).continuousAt.continuousWithinAt
        (x:=(0:ℝ)) (s:=Ioi 0)
  have lim : Tendsto (fun h : ℝ => (2*C)*h^gap) (𝓝[>] 0) (𝓝 0) := by
    simpa using tends.const_mul (2*C)
  obtain ⟨c,hc,ready⟩ := Metric.mem_nhdsWithin_iff.mp
    (lim.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨⟨c/2,half_pos hc⟩,?_⟩
  intro h hp small w width d q quote
  have fit : (2*C)*h^gap ≤ 1 := ready (show h ∈ Metric.ball (0:ℝ) c ∩ Ioi 0 from by
    refine ⟨?_,hp⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact small.trans_lt (half_lt_self hc))
  have short : (d:ℝ) ≤ 2*h^(e/2) := by
    have half : Real.sqrt (h^e) = h^(e/2) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,show e*(1/2:ℝ) = e/2 by ring]
    have path : (d:ℝ) ≤ 2*(w:ℝ) := by
      nlinarith only [show (d:ℝ)^2 = 2*(w:ℝ)^2 from registeredPrimaryWidth_sq w,
        w.property,sq_nonneg (w:ℝ)]
    exact path.trans (mul_le_mul_of_nonneg_left (width.trans_eq half) (by norm_num))
  have dp := d.property
  have bound : (d:ℝ)*(C*h^(-par.η)) ≤ h^(e/1024) := by
    calc
      _ ≤ 2*h^(e/2)*(C*h^(-par.η)) := mul_le_mul_of_nonneg_right short (by positivity)
      _ = 2*C*h^gap*h^(e/1024) := by
        rw [mul_mul_mul_comm,← Real.rpow_add hp,mul_assoc (2*C) (h^gap),← Real.rpow_add hp]
        unfold gap
        congr 2
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) fit
  refine (mul_le_mul_of_nonneg_left quote dp.le).trans ?_
  rw [mul_comm (C*_ ) ((d:ℝ)^3),mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

#print axioms first_profile_entry

theorem nominal_slot (par : PhysicalFeedbackParameters n stage)
    {h : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    (J : ℕ) (w : Pos) (z : X) (ξ : StrongDual ℝ X)
    (A B : X → Y) (O : Set X) {C : ℝ}
    (e : OpenPartialHomeomorph M X) {W : QuarticWeight n M} (j : Fin W.count)
    (re : ForcingJet (J+1) (⟨1,one_pos⟩:Pos) univ univ (fun y => GaussianPrimary.envelope y • A y) C)
    (im : ForcingJet (J+1) (⟨1,one_pos⟩:Pos) univ univ (fun y => GaussianPrimary.envelope y • B y) C)
    (fr : EqOn (W.realField j ∘ (e.symm : X → M)) (GaussianPrimary.realPosition ξ A B z w) O)
    (hi : EqOn (W.imagField j ∘ (e.symm : X → M)) (GaussianPrimary.imagPosition ξ A B z w) O) :
    SlowSlot J (registeredPrimaryWidth w) z ξ e O W j (nominalSlowPrice J C*h^(-par.η)) := by
  have nn := re.budget.2.1
  apply (nominal_pair J w z ξ A B _ _ O re im fr hi).increase
  have p := Real.rpow_le_rpow_of_exponent_ge hp unit (neg_nonpos.mpr par.eta_pos.le)
  rw [Real.rpow_zero] at p
  exact le_mul_of_one_le_right (by unfold nominalSlowPrice; positivity) p

#print axioms nominal_slot

end PhysicalBand
end CriticalEmbedding.Feedback
