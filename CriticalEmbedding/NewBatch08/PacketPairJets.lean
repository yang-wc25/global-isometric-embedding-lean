import CriticalEmbedding.NewBatch08.PacketWeights
import CriticalEmbedding.Correction.Phase1.NativeDerivativeBounds

/-!
# Separation decay for differentiated packet pairings

At equal width, TeX 3129–3153 reserves powers of the distance between two
centers by spending polynomial decay at both centers. The weights below are
evaluated at the observation point *after* differentiating the actual
profiles. No derivative of the norm defining a weight is taken.
-/

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace ContDiff

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Correction.Phase1

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem remove_weight {w t a : ℝ} (hw : 0 < w) (ht : w * t ≤ a) :
    t ≤ a / w :=
  (le_div_iff₀ hw).mpr ((mul_comm t w).le.trans ht)

omit [NormedSpace ℝ E] in
private theorem reserve_product {d : ℝ} (hd : 0 < d) (x p q : E) (K L : ℕ)
    {A B C t : ℝ} (ht : 0 ≤ t)
    (h : t ≤ C * ((A / packetWeight d x p ^ (K+L)) * (B / packetWeight d x q ^ L))) :
    (packetWeight d p q ^ L * packetWeight d x p ^ K) * t ≤ C * (A * B) := by
  have hp := pow_pos (packetWeight_pos hd x p) (K+L)
  have hq := pow_pos (packetWeight_pos hd x q) L
  calc
    _ ≤ (packetWeight d x p ^ (K+L) * packetWeight d x q ^ L) * t :=
      mul_le_mul_of_nonneg_right (packetWeight_reserve hd x p q K L) ht
    _ ≤ _ := mul_le_mul_of_nonneg_left h (mul_nonneg hp.le hq.le)
    _ = C * ((A / packetWeight d x p ^ (K+L)) * packetWeight d x p ^ (K+L)) *
        ((B / packetWeight d x q ^ L) * packetWeight d x q ^ L) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hq.ne', mul_assoc]

/-- Every derivative of the actual inner product reserves a center separation
power while retaining an arbitrary localization power at the first center. -/
theorem separated_inner_jet_le {k : ℕ} {s : Set E} {x : E} {f g : E → V}
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    {d δ A B : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ) (p q : E) (K L : ℕ)
    (hA : ∀ i ≤ k, packetWeight d x p ^ (K+L) *
      (δ^i * ‖iteratedFDerivWithin ℝ i f s x‖) ≤ A)
    (hB : ∀ i ≤ k, packetWeight d x q ^ L *
      (δ^i * ‖iteratedFDerivWithin ℝ i g s x‖) ≤ B) :
    (packetWeight d p q ^ L * packetWeight d x p ^ K) *
      (δ^k * ‖iteratedFDerivWithin ℝ k (fun y => ⟪f y, g y⟫) s x‖) ≤ 2^k * (A*B) := by
  apply reserve_product hd x p q K L (mul_nonneg (pow_nonneg hδ k) (norm_nonneg _))
  exact weighted_inner_jet_le hf hg hs hx hδ
    (fun i hi => remove_weight (pow_pos (packetWeight_pos hd x p) _) (hA i hi))
    (fun i hi => remove_weight (pow_pos (packetWeight_pos hd x q) _) (hB i hi))

/-- The packet pairing of two genuine position derivatives inherits the
separation reserve from their operator-valued derivative tables. -/
theorem separated_nativeMetricPairOn_jet_le {k : ℕ} {s : Set E}
    (hs : IsOpen s) {x : E} (hx : x ∈ s) {F G : E → V}
    (hF : ContDiffOn ℝ ((k : ℕ∞ω)+1) F s) (hG : ContDiffOn ℝ ((k : ℕ∞ω)+1) G s)
    (u v : E) {d δ A B : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ) (p q : E) (K L : ℕ)
    (hA : ∀ i ≤ k, packetWeight d x p ^ (K+L) *
      (δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ F s) s x‖) ≤ A)
    (hB : ∀ i ≤ k, packetWeight d x q ^ L *
      (δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ G s) s x‖) ≤ B) :
    (packetWeight d p q ^ L * packetWeight d x p ^ K) *
      (δ^k * ‖iteratedFDerivWithin ℝ k (nativeMetricPairOn s F G u v) s x‖) ≤
      2^k * (A*B) * (‖u‖*‖v‖) := by
  have h := weighted_nativeMetricPairOn_jet_le hs hx hF hG u v hδ
    (fun i hi => remove_weight (pow_pos (packetWeight_pos hd x p) _) (hA i hi))
    (fun i hi => remove_weight (pow_pos (packetWeight_pos hd x q) _) (hB i hi))
  have h' := reserve_product (A := A) (B := B) (C := 2^k * (‖u‖*‖v‖))
    hd x p q K L (mul_nonneg (pow_nonneg hδ k) (norm_nonneg _))
    (h.trans_eq (by ring))
  exact h'.trans_eq (by ring)

/-- The symmetric cross includes both orders of the genuine derivatives.
Both reserve the same separation and leave localization at the same center. -/
theorem separated_nativeMetricCrossOn_jet_le {k : ℕ} {s : Set E}
    (hs : IsOpen s) {x : E} (hx : x ∈ s) {F G : E → V}
    (hF : ContDiffOn ℝ ((k : ℕ∞ω)+1) F s) (hG : ContDiffOn ℝ ((k : ℕ∞ω)+1) G s)
    (u v : E) {d δ A B : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ) (p q : E) (K L : ℕ)
    (hA : ∀ i ≤ k, packetWeight d x p ^ (K+L) *
      (δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ F s) s x‖) ≤ A)
    (hB : ∀ i ≤ k, packetWeight d x q ^ L *
      (δ^i * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ G s) s x‖) ≤ B) :
    (packetWeight d p q ^ L * packetWeight d x p ^ K) *
      (δ^k * ‖iteratedFDerivWithin ℝ k
        (nativeMetricPairOn s F G u v + nativeMetricPairOn s G F u v) s x‖) ≤
      2 * 2^k * (A*B) * (‖u‖*‖v‖) := by
  have h := weighted_nativeMetricCrossOn_jet_le hs hx hF hG u v hδ
    (fun i hi => remove_weight (pow_pos (packetWeight_pos hd x p) _) (hA i hi))
    (fun i hi => remove_weight (pow_pos (packetWeight_pos hd x q) _) (hB i hi))
  have h' := reserve_product (A := A) (B := B) (C := 2 * 2^k * (‖u‖*‖v‖))
    hd x p q K L (mul_nonneg (pow_nonneg hδ k) (norm_nonneg _))
    (h.trans_eq (by ring))
  exact h'.trans_eq (by ring)

#print axioms separated_inner_jet_le
#print axioms separated_nativeMetricPairOn_jet_le
#print axioms separated_nativeMetricCrossOn_jet_le

end CriticalEmbedding.NewBatch08
