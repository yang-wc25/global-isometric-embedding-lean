import CriticalEmbedding.Feedback.MatchedColumn
import CriticalEmbedding.Feedback.SlowVisits
import CriticalEmbedding.Feedback.ReachedInitialMatch

/-! Replace the nominal slot by all the visits of the same label.
The actual squared clock is twice the squared sampling width. -/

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



theorem matched_width {h : ℝ} (par : PhysicalFeedbackParameters n stage)
    (smallAngle : par.η < blockExponent stage/400000)
    (hp : 0 < h) (unit : h ≤ 1)
    (w : Pos) (small : (w:ℝ) ≤ Real.sqrt (h^blockExponent stage)) :
    (registeredPrimaryWidth w:ℝ)*h^(-par.η) ≤ 2*h^(blockExponent stage/1024) := by
  let e := blockExponent stage
  have ep : 0 < e := blockExponent_pos _
  have half : Real.sqrt (h^e) = h^(e/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,show e*(1/2:ℝ) = e/2 by ring]
  have path : (registeredPrimaryWidth w:ℝ) ≤ 2*(w:ℝ) := by
    nlinarith only [registeredPrimaryWidth_sq w, w.property, sq_nonneg (w:ℝ)]
  calc
    _ ≤ 2*h^(e/2)*h^(-par.η) :=
      mul_le_mul_of_nonneg_right (path.trans (mul_le_mul_of_nonneg_left (small.trans_eq half)
        (by norm_num))) (Real.rpow_nonneg hp.le _)
    _ ≤ _ := by
      rw [mul_assoc,← Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp unit
        (by unfold e; linarith only [smallAngle,blockExponent_pos stage])) (by norm_num)

#print axioms matched_width

theorem match_revisit_gap {Z : Type*} [NormedAddCommGroup Z]
    {a b c : Z} (w : Pos) {E₀ K g : ℝ} (en : 0 ≤ E₀) (gn : 0 ≤ g)
    (paid : ‖a-b‖ ≤ (registeredPrimaryWidth w:ℝ)^2 * (2*K*g))
    (first : ‖b-c‖ ≤ E₀*(w:ℝ)^2*g) :
    ‖a-c‖ ≤ (registeredPrimaryWidth w:ℝ)^2 * ((2*K+E₀)*g) := by
  refine (norm_sub_le_norm_sub_add_norm_sub a b c).trans ((add_le_add paid first).trans ?_)
  rw [registeredPrimaryWidth_sq w]
  linarith only [mul_nonneg (mul_nonneg en (sq_nonneg (w:ℝ))) gn]

#print axioms match_revisit_gap


theorem matched_visits {ℓ : ℕ} (par : PhysicalFeedbackParameters n stage)
    (smallAngle : par.η < blockExponent stage/400000)
    (J : ℕ) (fee solution : Fin (ℓ+1) → ℝ) (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial P nominal E₀ : ℝ) (start : 0 ≤ initial) (np : 0 ≤ P) (en : 0 ≤ E₀)
    {h : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    (w : Pos) (width : (w:ℝ) ≤ Real.sqrt (h^blockExponent stage))
    (short : (registeredPrimaryWidth w:ℝ) ≤ 1)
    (z : X) (ξ : StrongDual ℝ X) {freq : ℝ} (hf : ‖ξ‖ ≤ freq)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    {W U : QuarticWeight n M} (j : Fin W.count) (l : Fin U.count)
    (sw : ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField j)) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField l))
    (S : Set M) (closed : IsClosed S) (owned : S ⊆ e.source)
    (old : tsupport (W.realField j) ⊆ S ∧ tsupport (W.imagField j) ⊆ S)
    (live : tsupport (U.realField l) ⊆ S ∧ tsupport (U.imagField l) ⊆ S)
    (O : Set X) (op : IsOpen O) (inside : e '' S ⊆ O) (target : O ⊆ e.target)
    (F H : ℕ → M → Y) (real : U.realField l = ∑ i ∈ Finset.range (ℓ+1), F i)
    (imag : U.imagField l = ∑ i ∈ Finset.range (ℓ+1), H i) :
    let g := h^(blockExponent stage/1024)
    let d := registeredPrimaryWidth w
    let bill := revisitBill par fee solution h initial
    let base := revisitBase par fee solution initial P
    let K := max nominal base
    let order := 8*(J+1)
    let price := matchedVelocityPrice order K (2*base+E₀) freq
    SlowSlot order d z ξ e O W j (nominal*h^(-par.η)) →
    (∀ i : Fin (ℓ+1), SlowPair order d z ξ O (F i.val ∘ (e.symm : X → M))
      (H i.val ∘ (e.symm : X → M)) (P*bill i)) →
    (∀ x ∈ e '' S,
      ‖F 0 (e.symm x)-W.realField j (e.symm x)‖ ≤ E₀*(w:ℝ)^2*g ∧
      ‖H 0 (e.symm x)-W.imagField j (e.symm x)‖ ≤ E₀*(w:ℝ)^2*g) →
    ForcingJet J d e.target (e '' S) (chartTensorField e (gramChange (W:=W) (U:=U) j l))
      (visitOrderMass J price * h^incomingExponent par) := by
  intro g d bill base K order price before charges first
  obtain ⟨bn,total,tail⟩ := slow_visits par smallAngle fee solution nf ns initial P start np
    hp unit e F H d z ξ op charges
  have guard := matched_width par smallAngle hp unit w width
  have kn : 0 ≤ K := bn.trans (le_max_right ..)
  have pn : 0 ≤ 2*base+E₀ := add_nonneg (mul_nonneg (by norm_num) bn) en
  have tn := Real.rpow_nonneg hp.le (-par.η)
  have gn : 0 ≤ g := Real.rpow_nonneg hp.le _
  apply matched_column par J kn pn hp unit d short guard z ξ hf e he j l sw su S closed
    owned old live O op inside target
  · unfold SlowSlot at before ⊢
    exact before.increase (mul_le_mul_of_nonneg_right (le_max_left ..) tn)
  · unfold SlowSlot
    rw [real,imag]
    exact total.increase (mul_le_mul_of_nonneg_right (le_max_right ..) tn)
  · intro x hx
    have q := tail x (inside hx)
    have a := first x hx
    rw [real,imag]
    exact ⟨match_revisit_gap w en gn q.1 a.1, match_revisit_gap w en gn q.2 a.2⟩

#print axioms matched_visits

end PhysicalBand
end CriticalEmbedding.Feedback
