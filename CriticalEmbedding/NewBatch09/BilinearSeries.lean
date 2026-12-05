import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Ordered products of two absolutely summable series, for the Gram expansion
in TeX 3678–3686. The rectangle may have different finite index sets in its two
factors. -/

noncomputable section

open scoped BigOperators
open Finset

namespace CriticalEmbedding.NewBatch09

variable {ι κ E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Absolute convergence of every ordered pair, including both off-diagonal orders. -/
theorem bilinear_norm_summable (B : E →L[ℝ] F →L[ℝ] G) (a : ι → E) (b : κ → F)
    (ha : Summable fun i => ‖a i‖) (hb : Summable fun j => ‖b j‖) :
    Summable fun p : ι × κ => ‖B (a p.1) (b p.2)‖ := by
  have hprod := ha.mul_of_nonneg hb (fun i => norm_nonneg (a i)) (fun j => norm_nonneg (b j))
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hprod.mul_left ‖B‖)
  intro p
  simpa only [mul_assoc] using B.le_opNorm₂ (a p.1) (b p.2)

/-- The rectangular finite sum is exactly the form of the two finite sums. -/
theorem bilinear_rectangle (B : E →L[ℝ] F →L[ℝ] G) (a : ι → E) (b : κ → F)
    (s : Finset ι) (t : Finset κ) :
    ∑ p ∈ s ×ˢ t, B (a p.1) (b p.2) = B (∑ i ∈ s, a i) (∑ j ∈ t, b j) := by
  classical
  simp only [Finset.sum_product, map_sum, _root_.sum_apply]
  exact Finset.sum_comm

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

/-- The unconditional sum on the product index gives the actual bilinear value. -/
theorem bilinear_tsum (B : E →L[ℝ] F →L[ℝ] G) (a : ι → E) (b : κ → F)
    (ha : Summable fun i => ‖a i‖) (hb : Summable fun j => ‖b j‖) :
    (∑' p : ι × κ, B (a p.1) (b p.2)) = B (∑' i, a i) (∑' j, b j) := by
  rw [(bilinear_norm_summable B a b ha hb).of_norm.tsum_prod]
  calc
    (∑' i, ∑' j, B (a i) (b j)) = ∑' i, B (a i) (∑' j, b j) := by
      exact tsum_congr fun i => ((B (a i)).map_tsum hb.of_norm).symm
    _ = B (∑' i, a i) (∑' j, b j) :=
      ((B.flip (∑' j, b j)).map_tsum ha.of_norm).symm

private theorem norm_remainder_le {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (f : ι → V) (hf : Summable fun i => ‖f i‖) (s : Finset ι) :
    ‖(∑' i, f i) - ∑ i ∈ s, f i‖ ≤ ∑' i : {i // i ∉ s}, ‖f i‖ := by
  have h := hf.of_norm.sum_add_tsum_subtype_compl s
  rw [← h, add_sub_cancel_left]
  exact norm_tsum_le_tsum_norm (hf.subtype _)

/-- The omitted part of a rectangle costs one tail in one slot and one
whole series in the other. In particular this still controls the two
infinite strips outside a square prefix. -/
theorem bilinear_rectangle_tail (B : E →L[ℝ] F →L[ℝ] G) (a : ι → E) (b : κ → F)
    (ha : Summable fun i => ‖a i‖) (hb : Summable fun j => ‖b j‖)
    (s : Finset ι) (t : Finset κ) :
    ‖(∑' p : ι × κ, B (a p.1) (b p.2)) - ∑ p ∈ s ×ˢ t, B (a p.1) (b p.2)‖ ≤
      ‖B‖ * (∑' i : {i // i ∉ s}, ‖a i‖) * (∑' j, ‖b j‖) +
      ‖B‖ * (∑ i ∈ s, ‖a i‖) * (∑' j : {j // j ∉ t}, ‖b j‖) := by
  classical
  rw [bilinear_tsum B a b ha hb, bilinear_rectangle]
  let A := ∑' i, a i
  let C := ∑' j, b j
  let P := ∑ i ∈ s, a i
  let Q := ∑ j ∈ t, b j
  have hsplit : B A C - B P Q = B (A - P) C + B P (C - Q) := by
    simp only [map_sub, _root_.sub_apply, sub_add_sub_cancel]
  change ‖B A C - B P Q‖ ≤ _
  rw [hsplit]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact B.le_of_opNorm₂_le_of_le le_rfl (norm_remainder_le a ha s) (norm_tsum_le_tsum_norm hb)
  · exact B.le_of_opNorm₂_le_of_le le_rfl (norm_sum_le _ _) (norm_remainder_le b hb t)

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] in
/-- Counterpart at the level of absolute mass: every omitted ordered pair
is charged, even when its value cancels another pair in the tensor sum. -/
theorem bilinear_omitted_norms (B : E →L[ℝ] F →L[ℝ] G) (a : ι → E) (b : κ → F)
    (ha : Summable fun i => ‖a i‖) (hb : Summable fun j => ‖b j‖)
    (s : Finset ι) (t : Finset κ) :
    (∑' p : {p : ι × κ // p ∉ s ×ˢ t}, ‖B (a p.val.1) (b p.val.2)‖) ≤
      ‖B‖ * ((∑' i : {i // i ∉ s}, ‖a i‖) * (∑' j, ‖b j‖) +
        (∑ i ∈ s, ‖a i‖) * (∑' j : {j // j ∉ t}, ‖b j‖)) := by
  classical
  let w : ι × κ → ℝ := fun p => ‖a p.1‖ * ‖b p.2‖
  have hw : Summable w := ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hwhole : (∑' p, w p) = (∑' i, ‖a i‖) * (∑' j, ‖b j‖) := (ha.tsum_mul_tsum hb hw).symm
  have hrect : ∑ p ∈ s ×ˢ t, w p = (∑ i ∈ s, ‖a i‖) * (∑ j ∈ t, ‖b j‖) := by
    simp only [w, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hmass := hw.sum_add_tsum_subtype_compl (s ×ˢ t)
  rw [hrect, hwhole] at hmass
  have houtside : (∑' p : {p : ι × κ // p ∉ s ×ˢ t}, w p) =
        (∑' i : {i // i ∉ s}, ‖a i‖) * (∑' j, ‖b j‖) +
        (∑ i ∈ s, ‖a i‖) * (∑' j : {j // j ∉ t}, ‖b j‖) := by
    rw [← ha.sum_add_tsum_subtype_compl s, ← hb.sum_add_tsum_subtype_compl t] at hmass
    rw [← hb.sum_add_tsum_subtype_compl t]
    linarith only [hmass]
  calc
    _ ≤ ∑' p : {p : ι × κ // p ∉ s ×ˢ t}, ‖B‖ * w p :=
      ((bilinear_norm_summable B a b ha hb).subtype _).tsum_le_tsum
        (fun p => by simpa only [Function.comp_apply, w, mul_assoc] using B.le_opNorm₂ (a p.val.1) (b p.val.2))
        ((hw.subtype _).mul_left ‖B‖)
    _ = _ := by
      have hs : Summable fun p : {p : ι × κ // p ∉ s ×ˢ t} => w p := hw.subtype _
      rw [hs.tsum_mul_left, houtside]

end CriticalEmbedding.NewBatch09
