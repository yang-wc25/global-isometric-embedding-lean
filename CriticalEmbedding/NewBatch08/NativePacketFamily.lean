import CriticalEmbedding.NewBatch08.PacketFamilyJets

/-! # Complete native metric of an actual finite sum of positions

The two position families are differentiated before being paired. Every
ordered interaction is retained, with its own geometric separation weight.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators ContDiff RealInnerProductSpace

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Correction.Phase1

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The weighted jet of the full actual metric pairing. The input prices
concern individual position velocities, never the desired output metric. -/
theorem separated_nativeMetric_sums_jet_le {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s) {k : ℕ}
    (F : ι → E → V) (G : κ → E → V)
    (hF : ∀ i ∈ S, ContDiffOn ℝ ((k : ℕ∞ω)+1) (F i) s)
    (hG : ∀ j ∈ T, ContDiffOn ℝ ((k : ℕ∞ω)+1) (G j) s)
    (u v : E) {d δ : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ)
    (p : ι → E) (q : κ → E) (K L : ℕ) (A : ι → ℝ) (B : κ → ℝ)
    (ha : ∀ i ∈ S, ∀ r ≤ k,
      packetWeight d x (p i) ^ (K+L) *
        (δ^r * ‖iteratedFDerivWithin ℝ r (fderivWithin ℝ (F i) s) s x‖) ≤ A i)
    (hb : ∀ j ∈ T, ∀ r ≤ k,
      packetWeight d x (q j) ^ L *
        (δ^r * ‖iteratedFDerivWithin ℝ r (fderivWithin ℝ (G j) s) s x‖) ≤ B j) :
    δ^k * ‖iteratedFDerivWithin ℝ k
      (nativeMetricPairOn s (fun y => ∑ i ∈ S, F i y) (fun y => ∑ j ∈ T, G j y) u v) s x‖ ≤
      ∑ i ∈ S, ∑ j ∈ T,
        ((2:ℝ)^k * (A i * B j) * (‖u‖ * ‖v‖)) /
          (packetWeight d (p i) (q j)^L * packetWeight d x (p i)^K) := by
  have hident : Set.EqOn
      (nativeMetricPairOn s (fun y => ∑ i ∈ S, F i y) (fun y => ∑ j ∈ T, G j y) u v)
      (fun y => ∑ ij ∈ S.product T, nativeMetricPairOn s (F ij.1) (G ij.2) u v y) s := by
    intro y hy
    simpa only [Finset.product_eq_sprod, Finset.sum_product] using nativeMetricPairOn_finset_sums S T hs hy F G
      (fun i hi => (hF i hi y hy).differentiableWithinAt (by simp))
      (fun j hj => (hG j hj y hy).differentiableWithinAt (by simp)) u v
  rw [iteratedFDerivWithin_congr hident hx k, ← Finset.sum_product' S T,
    ← Finset.product_eq_sprod]
  have hcont : ∀ ij ∈ S.product T,
      ContDiffWithinAt ℝ k (nativeMetricPairOn s (F ij.1) (G ij.2) u v) s x := by
    intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    have hDF : ContDiffOn ℝ k (fderivWithin ℝ (F ij.1) s) s :=
      (hF ij.1 hi).fderivWithin hs.uniqueDiffOn le_rfl
    have hDG : ContDiffOn ℝ k (fderivWithin ℝ (G ij.2) s) s :=
      (hG ij.2 hj).fderivWithin hs.uniqueDiffOn le_rfl
    exact ((hDF.clm_apply (contDiffOn_const (c := u))).inner ℝ
      (hDG.clm_apply (contDiffOn_const (c := v)))) x hx
  apply weighted_finset_sum_jet_le (S.product T) hs.uniqueDiffOn hx
    (fun ij => nativeMetricPairOn s (F ij.1) (G ij.2) u v) hcont hδ
  intro ij hij
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  have hw : 0 < packetWeight d (p ij.1) (q ij.2)^L * packetWeight d x (p ij.1)^K :=
    mul_pos (pow_pos (packetWeight_pos hd _ _) _) (pow_pos (packetWeight_pos hd _ _) _)
  have h := separated_nativeMetricPairOn_jet_le hs hx (hF ij.1 hi) (hG ij.2 hj)
    u v hd hδ (p ij.1) (q ij.2) K L (ha ij.1 hi) (hb ij.2 hj)
  apply (le_div_iff₀ hw).mpr
  rw [mul_comm (δ^k * ‖iteratedFDerivWithin ℝ k
    (nativeMetricPairOn s (F ij.1) (G ij.2) u v) s x‖) _]
  exact h

#print axioms separated_nativeMetric_sums_jet_le

end CriticalEmbedding.NewBatch08
