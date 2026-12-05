import CriticalEmbedding.NewBatch08.ObservationMultiplierJets

/-!
# Exterior decay of an auxiliary cutoff-position difference

The cutoff multiplies the supplied position at the observation point. Where
it equals one on an open ball, the difference from the uncut position has
zero germ. On the exterior, the profile's additional Schwartz decay gives
any prescribed power of the width divided by the fixed radius. Applying the
result to a reconstructed field requires an identity with these positions.
-/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology SchwartzMap ContDiff

namespace CriticalEmbedding.NewBatch08

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Multiplication by the defect scalar equals the difference of the cutoff
and uncut positions, before any derivative is taken. -/
theorem observationPosition_sub_one (d : ℝ) (p : E) (a : E → ℝ) (f : 𝓢(E,V)) :
    observationPosition d p (fun y => a y - 1) f =
      observationPosition d p a f - observationPosition d p (fun _ => 1) f := by
  funext y
  exact sub_smul (a y) (1 : ℝ) (centeredPosition d p f y)

/-- An arbitrary exterior decay gain for the actual velocity of the position
difference. The scalar derivative table is needed only outside the plateau
ball. The same order-`k+1` profile price pays every velocity grade through `k`. -/
theorem observationCutoff_velocity_tail_le {O : Set E} (hO : IsOpen O)
    {x : E} (hx : x ∈ O) {d ell R A : ℝ} (hd : 0 < d) (hdell : d ≤ ell)
    (hR : 0 < R) (hA₀ : 0 ≤ A) (p : E) (a : E → ℝ) (f : 𝓢(E,V))
    (K N k : ℕ) (ha : ContDiffOn ℝ (k+1 : ℕ) a O)
    (hone : Set.EqOn a (fun _ => 1) (O ∩ Metric.ball p R))
    (hA : x ∉ Metric.ball p R → ∀ i ≤ k+1,
      ell^i * ‖iteratedFDeriv ℝ i (fun y => a y - 1) x‖ ≤ A)
    (j : ℕ) (hj : j ≤ k) :
    packetWeight d x p ^ K *
      (d^j * ‖iteratedFDeriv ℝ j (fderiv ℝ
        (observationPosition d p a f - observationPosition d p (fun _ => 1) f)) x‖) ≤
      (d/R)^N * (2^(k+1) * A * schwartzPacketPrice (K+N) (k+1) f) := by
  let D := observationPosition d p a f - observationPosition d p (fun _ => 1) f
  let W := packetWeight d x p
  have hW : 0 < W := packetWeight_pos hd x p
  change W^K * (d^j * ‖iteratedFDeriv ℝ j (fderiv ℝ D) x‖) ≤ _
  by_cases hball : x ∈ Metric.ball p R
  · have hzero : D =ᶠ[𝓝 x] (fun _ => (0 : V)) := by
      filter_upwards [(hO.inter Metric.isOpen_ball).mem_nhds ⟨hx,hball⟩] with y hy
      change a y • centeredPosition d p f y - (1 : ℝ) • centeredPosition d p f y = 0
      rw [hone hy, sub_self]
    have hjzero := (hzero.iteratedFDeriv ℝ (j+1)).eq_of_nhds
    have hB₀ : 0 ≤ schwartzPacketPrice (K+N) (k+1) f :=
      (mul_nonneg (pow_nonneg hW.le _) (mul_nonneg (pow_nonneg hd.le 0) (norm_nonneg _))).trans
        (centeredProfile_jet_le hd p x f (K+N) (k+1) 0 (Nat.zero_le _))
    rw [norm_iteratedFDeriv_fderiv, hjzero, iteratedFDeriv_succ_const]
    simpa using (mul_nonneg (pow_nonneg (div_nonneg hd.le hR.le) N)
      (mul_nonneg (mul_nonneg (by positivity : 0 ≤ (2 : ℝ)^(k+1)) hA₀) hB₀))
  · have hcut := observationMultiplier_velocity_jet_le hO hx hd hdell p
      (fun y => a y - 1) f (K+N) k (ha.sub contDiffOn_const) (hA hball) j hj
    rw [observationPosition_sub_one] at hcut
    let Y := d^j * ‖iteratedFDeriv ℝ j (fderiv ℝ D) x‖
    have hY : 0 ≤ Y := mul_nonneg (pow_nonneg hd.le _) (norm_nonneg _)
    change W^(K+N) * Y ≤ _ at hcut
    have hfar : R ≤ ‖x-p‖ := by
      simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hball
    have hratio : R/d ≤ W := by
      calc
        R/d ≤ ‖x-p‖/d := div_le_div_of_nonneg_right hfar hd.le
        _ ≤ 1 + ‖x-p‖/d := le_add_of_nonneg_left zero_le_one
    have hweight := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hR.le hd.le) hratio N) (pow_nonneg hW.le K)
    have hscaled : (R/d)^N * (W^K * Y) ≤ W^(K+N) * Y := by
      calc
        _ = (W^K * (R/d)^N) * Y := by ring
        _ ≤ (W^K * W^N) * Y := mul_le_mul_of_nonneg_right hweight hY
        _ = _ := by rw [pow_add]
    have hcancel : (d/R)^N * (R/d)^N = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ hR.ne', div_self hd.ne', one_pow]
    change W^K * Y ≤ _
    calc
      W^K * Y = (d/R)^N * ((R/d)^N * (W^K * Y)) := by
        rw [← mul_assoc ((d/R)^N) ((R/d)^N) (W^K * Y), hcancel, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hscaled.trans hcut) (pow_nonneg (div_nonneg hd.le hR.le) N)

#print axioms observationPosition_sub_one
#print axioms observationCutoff_velocity_tail_le

end CriticalEmbedding.NewBatch08
