import CriticalEmbedding.NewBatch08.PacketPairJets

/-! # Actual finite packet families with retained separation budgets

All derivatives below are derivatives of the actual displayed finite sums.
The pairwise decay denominator is retained in the numerical overlap sum;
there is no replacement by the number of packets or a cutoff radius.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators ContDiff RealInnerProductSpace

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Correction.Phase1

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A scaled derivative of an actual finite sum. The prices may depend on
the individual member and on the observation point. -/
theorem weighted_finset_sum_jet_le {ι G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (S : Finset ι) {s : Set E} {x : E} {k : ℕ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (f : ι → E → G)
    (hf : ∀ i ∈ S, ContDiffWithinAt ℝ k (f i) s x)
    {δ : ℝ} (hδ : 0 ≤ δ) (a : ι → ℝ)
    (ha : ∀ i ∈ S, δ^k * ‖iteratedFDerivWithin ℝ k (f i) s x‖ ≤ a i) :
    δ^k * ‖iteratedFDerivWithin ℝ k (fun y => ∑ i ∈ S, f i y) s x‖ ≤
      ∑ i ∈ S, a i := by
  rw [iteratedFDerivWithin_fun_sum_apply hs hx hf]
  calc
    _ ≤ δ^k * ∑ i ∈ S, ‖iteratedFDerivWithin ℝ k (f i) s x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hδ k)
    _ = ∑ i ∈ S, δ^k * ‖iteratedFDerivWithin ℝ k (f i) s x‖ := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum ha

/-- Pairing two actual finite sums includes every ordered pair. -/
theorem inner_finset_sums_eq {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (f : ι → V) (g : κ → V) :
    ⟪∑ i ∈ S, f i, ∑ j ∈ T, g j⟫ =
      ∑ i ∈ S, ∑ j ∈ T, ⟪f i, g j⟫ := by
  rw [sum_inner]
  simp only [inner_sum]

/-- A finite collection of actual pairs with arbitrary pair-specific centers.
The output is the derivative of their sum, with the separation and residual
anchor weights retained in the numerical denominator. -/
theorem separated_pair_family_jet_le {ι : Type*} (S : Finset ι)
    {s : Set E} {x : E} {k : ℕ} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (f g : ι → E → V)
    (hf : ∀ i ∈ S, ContDiffOn ℝ k (f i) s)
    (hg : ∀ i ∈ S, ContDiffOn ℝ k (g i) s)
    {d δ : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ)
    (p q : ι → E) (K L : ℕ) (A B : ι → ℝ)
    (ha : ∀ i ∈ S, ∀ r ≤ k,
      packetWeight d x (p i) ^ (K+L) *
        (δ^r * ‖iteratedFDerivWithin ℝ r (f i) s x‖) ≤ A i)
    (hb : ∀ i ∈ S, ∀ r ≤ k,
      packetWeight d x (q i) ^ L *
        (δ^r * ‖iteratedFDerivWithin ℝ r (g i) s x‖) ≤ B i) :
    δ^k * ‖iteratedFDerivWithin ℝ k (fun y => ∑ i ∈ S, ⟪f i y, g i y⟫) s x‖ ≤
      (2:ℝ)^k * ∑ i ∈ S,
        (A i * B i) / (packetWeight d (p i) (q i)^L * packetWeight d x (p i)^K) := by
  calc
    _ ≤ ∑ i ∈ S, (2:ℝ)^k *
        ((A i * B i) / (packetWeight d (p i) (q i)^L * packetWeight d x (p i)^K)) := by
      apply weighted_finset_sum_jet_le S hs hx (fun i y => ⟪f i y, g i y⟫)
        (fun i hi => ((hf i hi).inner ℝ (hg i hi)) x hx) hδ
      intro i hi
      have hw : 0 < packetWeight d (p i) (q i)^L * packetWeight d x (p i)^K :=
        mul_pos (pow_pos (packetWeight_pos hd _ _) _) (pow_pos (packetWeight_pos hd _ _) _)
      have h := separated_inner_jet_le (hf i hi) (hg i hi) hs hx hd hδ
        (p i) (q i) K L (ha i hi) (hb i hi)
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hw).mpr
      rw [mul_comm (δ^k * ‖iteratedFDerivWithin ℝ k (fun y => ⟪f i y, g i y⟫) s x‖) _]
      exact h
    _ = _ := (Finset.mul_sum ..).symm

/-- Complete interaction of two finite actual packet families. In particular
there is no orthogonality assumption and no omission of distinct labels. -/
theorem separated_inner_sums_jet_le {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    {s : Set E} {x : E} {k : ℕ} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (f : ι → E → V) (g : κ → E → V)
    (hf : ∀ i ∈ S, ContDiffOn ℝ k (f i) s)
    (hg : ∀ j ∈ T, ContDiffOn ℝ k (g j) s)
    {d δ : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ)
    (p : ι → E) (q : κ → E) (K L : ℕ) (A : ι → ℝ) (B : κ → ℝ)
    (ha : ∀ i ∈ S, ∀ r ≤ k,
      packetWeight d x (p i) ^ (K+L) *
        (δ^r * ‖iteratedFDerivWithin ℝ r (f i) s x‖) ≤ A i)
    (hb : ∀ j ∈ T, ∀ r ≤ k,
      packetWeight d x (q j) ^ L *
        (δ^r * ‖iteratedFDerivWithin ℝ r (g j) s x‖) ≤ B j) :
    δ^k * ‖iteratedFDerivWithin ℝ k
      (fun y => ⟪∑ i ∈ S, f i y, ∑ j ∈ T, g j y⟫) s x‖ ≤
      (2:ℝ)^k * ∑ i ∈ S, ∑ j ∈ T,
        (A i * B j) / (packetWeight d (p i) (q j)^L * packetWeight d x (p i)^K) := by
  have h := separated_pair_family_jet_le (S.product T) hs hx
    (fun ij => f ij.1) (fun ij => g ij.2)
    (fun ij hij => hf ij.1 (Finset.mem_product.mp hij).1)
    (fun ij hij => hg ij.2 (Finset.mem_product.mp hij).2)
    hd hδ (fun ij => p ij.1) (fun ij => q ij.2) K L
    (fun ij => A ij.1) (fun ij => B ij.2)
    (fun ij hij => ha ij.1 (Finset.mem_product.mp hij).1)
    (fun ij hij => hb ij.2 (Finset.mem_product.mp hij).2)
  have hfun : (fun y => ∑ ij ∈ S.product T, ⟪f ij.1 y, g ij.2 y⟫) =
      fun y => ⟪∑ i ∈ S, f i y, ∑ j ∈ T, g j y⟫ := by
    funext y
    rw [Finset.product_eq_sprod, Finset.sum_product, inner_finset_sums_eq]
  rw [hfun] at h
  simpa only [Finset.product_eq_sprod, Finset.sum_product] using h

/-- The true directional derivative of a finite sum of positions is the sum
of their true directional derivatives on the same open buffer. -/
theorem nativeVelocityOn_finset_sum {ι : Type*} (S : Finset ι)
    {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    (A : ι → E → V) (hA : ∀ i ∈ S, DifferentiableWithinAt ℝ (A i) s x) (u : E) :
    nativeVelocityOn s (fun y => ∑ i ∈ S, A i y) u x =
      ∑ i ∈ S, nativeVelocityOn s (A i) u x := by
  simp only [nativeVelocityOn, fderivWithin_fun_sum (hs.uniqueDiffOn x hx) hA,
    sum_apply]

/-- The full native metric pairing of finite positions, on the actual open
buffer. All ordered cross terms remain. -/
theorem nativeMetricPairOn_finset_sums {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    (A : ι → E → V) (B : κ → E → V)
    (hA : ∀ i ∈ S, DifferentiableWithinAt ℝ (A i) s x)
    (hB : ∀ j ∈ T, DifferentiableWithinAt ℝ (B j) s x) (u v : E) :
    nativeMetricPairOn s (fun y => ∑ i ∈ S, A i y) (fun y => ∑ j ∈ T, B j y) u v x =
      ∑ i ∈ S, ∑ j ∈ T, nativeMetricPairOn s (A i) (B j) u v x := by
  simp only [nativeMetricPairOn, nativeVelocityOn_finset_sum S hs hx A hA u,
    nativeVelocityOn_finset_sum T hs hx B hB v, inner_finset_sums_eq]

end CriticalEmbedding.NewBatch08
