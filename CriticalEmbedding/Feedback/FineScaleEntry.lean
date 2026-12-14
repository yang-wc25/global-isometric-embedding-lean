import CriticalEmbedding.Feedback.ScaledFreezing

/-! The shrinking field room on the fine physical mesh. The entry
threshold is fixed before selecting the cutoff and the source kernel. -/

noncomputable section
namespace CriticalEmbedding.Feedback
open Convergence Endpoint Installation Set MeasureTheory
open scoped ContDiff Topology
universe uGain
variable {n stage : ℕ}
local notation "X" => E n
local notation "Pos" => {r : ℝ // 0 < r}
set_option maxHeartbeats 2000000

/-- The width used for the fine grid has a spare power of h, even after
paying a fixed coefficient. This also puts the signed return radius
strictly inside the positive band. -/
theorem fine_scale_entry (stage : ℕ) (K : ℝ) :
    let e := blockExponent stage
    let gain := e/640
    ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
      let v := Real.sqrt (h^e)
      let w := 33 * h^(e/2-e/640) / 128
      h ≤ 1 ∧ 0 < w ∧ w ≤ 1 ∧ v ≤ w ∧ h^gain ≤ 1/4 ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ v → (t/w)^2 * K ≤ h^gain := by
  intro e gain
  have ep : 0 < e := blockExponent_pos _
  have gp : 0 < gain := by unfold gain; positivity
  let a := (128/33:ℝ)
  let amount := max 1 (max a (a^2 * |K|))
  have big : 1 ≤ amount := le_max_left _ _
  have paid := fixedSourceThreshold_spec (zero_le_one.trans big) gp (by norm_num : (0:ℝ)<1/4)
  refine ⟨⟨_,paid.1⟩,?_⟩
  intro h hp entered v w
  have small : h ≤ 1 := entered.trans paid.2.1.le
  have weight : 0 < h^gain := Real.rpow_pos_of_pos hp _
  have buy (z : ℝ) (nz : 0 ≤ z) (maxz : z ≤ amount) : h^gain * z ≤ 1/4 := by
    simpa only [one_mul,pow_one] using paid.2.2 h 1 hp entered one_pos le_rfl 1 le_rfl z nz maxz
  have unit : h^gain ≤ 1/4 := by simpa using buy 1 zero_le_one big
  have wp : 0 < w := by unfold w; positivity
  have ws : w ≤ 1 := by
    have power := Real.rpow_le_one hp.le small (show 0 ≤ e/2-e/640 by linarith)
    unfold w
    linarith
  have exactScale : v / w = h^gain * a := by
    apply (div_eq_iff wp.ne').mpr
    unfold v w gain a
    rw [Real.sqrt_eq_rpow]
    have ex : h^(e/640) * h^(e/2-e/640) = h^(e * (1/2:ℝ)) := by
      rw [← Real.rpow_add hp]
      congr 1
      ring
    rw [← Real.rpow_mul hp.le, ← ex]
    ring
  have fit : v ≤ w := by
    have nearBound := buy a (by unfold a; norm_num)
      ((le_max_left _ _).trans (le_max_right ..))
    apply (div_le_one wp).mp
    rw [exactScale]
    exact nearBound.trans (by norm_num)
  refine ⟨small,wp,ws,fit,unit,?_⟩
  intro t nt tv
  have fee := buy (a^2*|K|) (by positivity) ((le_max_right _ _).trans (le_max_right ..))
  calc
    _ ≤ (v/w)^2 * |K| := by
      apply (mul_le_mul_of_nonneg_left (le_abs_self K) (sq_nonneg (t/w))).trans
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg nt wp.le)
        (div_le_div_of_nonneg_right tv wp.le) 2) (abs_nonneg _)
    _ = h^gain * (h^gain * (a^2*|K|)) := by rw [exactScale]; ring
    _ ≤ _ := mul_le_of_le_one_right weight.le (fee.trans (by norm_num))

#print axioms fine_scale_entry

/-- On the actual shrinking room the even principal coefficient pays
a full power of the ratio. For every higher term the prefactor supplies
the additional width. One entry works for every retained order. -/
theorem prepaid_freezing_entry (par : PhysicalFeedbackParameters n stage)
    (J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1)) (P : ℝ)
    (g : X → ℝ) (hg : Integrable g)
    (first : Integrable fun y => g y * ‖y‖)
    (second : Integrable fun y => g y * ‖y‖^2) :
    let e := blockExponent stage
    let m := J+(J+q+1)+n+2
    ∃ cap : Pos, ∀ a : ℝ, 0 < a → a ≤ (cap:ℝ) →
      a ≤ 1 ∧ a^(e/640) ≤ 1/4 ∧
      ∀ r d v w : Pos, (r:ℝ) = (d:ℝ)*a^par.β →
        (d:ℝ) = Real.sqrt (a^(e + 2*par.β)) →
        (v:ℝ) = Real.sqrt (a^e) → (w:ℝ) = 33*a^(e/2-e/640)/128 →
      ∀ (K : Set X) (compact : IsCompact K),
      let S := physicalLatticeSites K compact r
      ∀ (V : Type uGain) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        (H : X × X → V), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
        (∀ z y, ∀ k ≤ m,
          ‖iteratedFDeriv ℝ k (fun p : X × X => H ((w:ℝ) • p.1,p.2)) (z,y)‖ ≤ g y) →
      ∀ A : X → ℝ, ContDiff ℝ ∞ A → WeightedJetBound m w univ A P →
      ∀ j : ℕ, (j = 0 → ∀ z y, H (z,-y) = H (z,y)) →
        ForcingJet J v univ univ ((d:ℝ)^j • freezeDifference S r d A H) (a^(e/640)) := by
  intro e m
  let N := J+q+1
  let g' := fun y => (2:ℝ)^m * P * g y
  obtain ⟨C₀,_,pay₀⟩ := scaled_even_packet.{uGain} par J q high
  obtain ⟨C₁,_,pay₁⟩ := scaled_first_packet.{uGain} par J q high
  let c₀ := (2:ℝ)^J * P * normalizedPacketPrice n N C₀ g + normalizedPacketPrice n N C₀ g'
  let c₁ := (2:ℝ)^J * P * firstPacketPrice n N C₁ g + firstPacketPrice n N C₁ g'
  let price := max |c₀| |c₁|
  obtain ⟨cap,scale⟩ := fine_scale_entry stage price
  refine ⟨cap,?_⟩
  intro a ha entered
  obtain ⟨small,_,ws,wide,arrival,buy⟩ := scale a ha entered
  refine ⟨small,arrival,?_⟩
  intro r d v w mesh fd fv fw K compact S V instN instS instC H sm off bound A sa paid j parity
  have vw : (v:ℝ) ≤ w := by rw [fv,fw]; exact wide
  have unit : (w:ℝ) ≤ 1 := fw.trans_le ws
  have dv : (d:ℝ) ≤ v := by
    rw [fd,fv]
    exact (freezing_mesh_reserve par J q high ha small).2.2.1
  have dp : 0 < (d:ℝ) := d.property
  have wp : 0 < (w:ℝ) := w.property
  have charge : ((d:ℝ)/w)^2 * price ≤ a^(e/640) := by
    rw [fw]
    exact buy _ dp.le (dv.trans_eq fv)
  cases j with
  | zero =>
    rw [pow_zero,one_smul]
    have original := pay₀ g hg second P a ha small r d v w mesh fd fv vw unit
      K compact V H sm off (parity rfl) bound A sa paid
    apply original.increase
    exact (mul_le_mul_of_nonneg_left
      ((le_abs_self c₀).trans (le_max_left ..)) (sq_nonneg _)).trans charge
  | succ k =>
    have raw := pay₁ g hg first P a ha small r d v w mesh fd fv vw unit
      K compact V H sm off bound A sa paid
    have scaled := ForcingJet.scale isOpen_univ (subset_univ _) ((d:ℝ)^(k+1)) raw
    apply scaled.increase
    have nn := div_nonneg dp.le wp.le
    have le : (d:ℝ)^(k+1) ≤ (d:ℝ)/w :=
      (pow_le_of_le_one dp.le (dv.trans (vw.trans unit)) (by omega)).trans
        ((le_div_iff₀ wp).mpr (mul_le_of_le_one_right dp.le unit))
    rw [abs_of_pos (pow_pos dp _), ← mul_assoc]
    apply le_trans _ charge
    rw [sq]
    exact (mul_le_mul_of_nonneg_left
      ((le_abs_self c₁).trans (le_max_right ..)) (mul_nonneg (pow_nonneg dp.le _) nn)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le nn)
        ((abs_nonneg c₁).trans (le_max_right ..)))

#print axioms prepaid_freezing_entry

end CriticalEmbedding.Feedback
