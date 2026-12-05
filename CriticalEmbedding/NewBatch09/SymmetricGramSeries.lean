import CriticalEmbedding.NewBatch09.GramOperators
import CriticalEmbedding.NewBatch09.ChartGramSeries

/-! The paper's symmetric pairing G and the residual of an arbitrary prescribed
form against a single series of derivative operators (TeX 3678–3686). -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ContDiff
open Finset

namespace CriticalEmbedding.NewBatch09

variable {ι X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "Map" => X →L[ℝ] H
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ

private local instance mapNorm : NormedAddCommGroup Map := inferInstance
private local instance mapSpace : NormedSpace ℝ Map := inferInstance
private local instance dualNorm : NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance
private local instance pullNorm : NormedAddCommGroup (Map →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pullSpace : NormedSpace ℝ (Map →L[ℝ] Form) := inferInstance
private local instance doubleNorm : NormedAddCommGroup (Map →L[ℝ] Map →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance dualComplete : CompleteSpace (X →L[ℝ] ℝ) := inferInstance
private local instance formComplete : CompleteSpace Form := inferInstance

/-- G(P,Q) = (PᵗQ + QᵗP)/2, as a continuous bilinear form on tangent
vectors. Neither P nor Q is required to be an isometry. -/
def symmetricGram (P Q : Map) : Form :=
  (1 / 2 : ℝ) • (orderedGram P Q + orderedGram Q P)

theorem symmetricGram_apply (P Q : Map) (v w : X) :
    symmetricGram P Q v w = (inner ℝ (P v) (Q w) + inner ℝ (Q v) (P w)) / 2 := by
  change (1 / 2 : ℝ) * (inner ℝ (P v) (Q w) + inner ℝ (Q v) (P w)) = _
  ring

theorem symmetricGram_swap_slots (P Q : Map) (v w : X) :
    symmetricGram P Q v w = symmetricGram P Q w v := by
  simp only [symmetricGram_apply]
  rw [real_inner_comm (P w), real_inner_comm (Q w), add_comm]

theorem symmetricGram_self (P : Map) : symmetricGram P P = orderedGram P P := by
  unfold symmetricGram
  rw [← two_smul ℝ, smul_smul]
  norm_num

private theorem twice_symmetricGram (P Q : Map) :
    (2 : ℝ) • symmetricGram P Q = orderedGram P Q + orderedGram Q P := by
  unfold symmetricGram
  rw [smul_smul]
  norm_num

private theorem finite_swap {V : Type*} [AddCommMonoid V] (s : Finset ι) (f : ι × ι → V) :
    ∑ p ∈ s ×ˢ s, f (p.2, p.1) = ∑ p ∈ s ×ˢ s, f p := by
  simp only [Finset.sum_product]
  exact Finset.sum_comm

/-- The two triangles in a finite square exchange under (i,j) ↦ (j,i).
Their diagonal is included exactly once after averaging. -/
theorem symmetricGram_square (D : ι → Map) (s : Finset ι) :
    ∑ p ∈ s ×ˢ s, symmetricGram (D p.1) (D p.2) =
      ∑ p ∈ s ×ˢ s, orderedGram (D p.1) (D p.2) := by
  let f (p : ι × ι) := orderedGram (D p.1) (D p.2)
  change (∑ p ∈ s ×ˢ s, (1 / 2 : ℝ) • (f p + f (p.2, p.1))) = _
  rw [← Finset.smul_sum, Finset.sum_add_distrib, finite_swap s f, ← two_smul ℝ, smul_smul]
  norm_num [f]

/-- The paper's exact finite formula, with one symmetric reference series and
the ordered two-index sum of the symmetric interactions. -/
theorem symmetricGram_prefix_expansion (A : Map) (D : ι → Map) (s : Finset ι) :
    symmetricGram (A + ∑ i ∈ s, D i) (A + ∑ i ∈ s, D i) =
      symmetricGram A A + (2 : ℝ) • (∑ i ∈ s, symmetricGram A (D i)) +
        ∑ p ∈ s ×ˢ s, symmetricGram (D p.1) (D p.2) := by
  rw [symmetricGram_self, symmetricGram_self, symmetricGram_square, Finset.smul_sum]
  simp only [twice_symmetricGram]
  exact gram_prefix_expansion A D s

private theorem average_swap_tsum {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (f : ι × ι → Z) (hf : Summable f) :
    (∑' p, (1 / 2 : ℝ) • (f p + f (p.2, p.1))) = ∑' p, f p := by
  let e := Equiv.prodComm ι ι
  have hr : Summable (fun p => f (e p)) := e.summable_iff.mpr hf
  have he : (∑' p, f (e p)) = ∑' p, f p := e.tsum_eq f
  change (∑' p, (1 / 2 : ℝ) • (f p + f (e p))) = ∑' p, f p
  rw [(hf.add hr).tsum_const_smul, hf.tsum_add hr, he, ← two_smul ℝ, smul_smul]
  norm_num

/-- Swap the infinite indices of an unconditionally convergent series, and
then average the two sums in the Banach space of actual bilinear forms. -/
theorem symmetricGram_tsum (D : ι → Map) (hD : Summable fun i => ‖D i‖) :
    (∑' p : ι × ι, symmetricGram (D p.1) (D p.2)) =
      ∑' p : ι × ι, orderedGram (D p.1) (D p.2) :=
  average_swap_tsum (fun p => orderedGram (D p.1) (D p.2))
    (bilinear_norm_summable orderedGram D D hD hD).of_norm

variable [CompleteSpace H]
private local instance mapComplete : CompleteSpace Map := inferInstance

/-- Limit formula with the same initial derivative and the same increments in
each occurrence of G. -/
theorem symmetricGram_series_expansion (A : Map) (D : ι → Map)
    (hD : Summable fun i => ‖D i‖) :
    symmetricGram (A + ∑' i, D i) (A + ∑' i, D i) =
      symmetricGram A A + (2 : ℝ) • (∑' i, symmetricGram A (D i)) +
        ∑' p : ι × ι, symmetricGram (D p.1) (D p.2) := by
  rw [symmetricGram_self, symmetricGram_self, symmetricGram_tsum D hD, gram_series_expansion A D hD]
  have hm := (gram_mixed_norm_summable A D hD).of_norm
  have hs : Summable (fun i => symmetricGram A (D i)) := hm.const_smul (1 / 2 : ℝ)
  rw [← hs.tsum_const_smul]
  simp only [twice_symmetricGram]

private theorem affine_bilinear_residual_tail {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (B : Y →L[ℝ] Y →L[ℝ] Z) (hB : ‖B‖ ≤ 1) (g : Z) (A : Y) (D : ι → Y)
    (hD : Summable fun i => ‖D i‖) (s : Finset ι) :
    ‖(g - B (A + ∑' i, D i) (A + ∑' i, D i)) -
      (g - B (A + ∑ i ∈ s, D i) (A + ∑ i ∈ s, D i))‖ ≤
      (2 * ‖A‖ + (∑' i, ‖D i‖) + (∑ i ∈ s, ‖D i‖)) *
        (∑' i : {i // i ∉ s}, ‖D i‖) := by
  let U := ∑' i, D i
  let P := ∑ i ∈ s, D i
  let total := ∑' i, ‖D i‖
  let price := ∑ i ∈ s, ‖D i‖
  let tail := ∑' i : {i // i ∉ s}, ‖D i‖
  have htail : ‖U - P‖ ≤ tail := by
    change ‖(∑' i, D i) - ∑ i ∈ s, D i‖ ≤ _
    rw [← hD.of_norm.sum_add_tsum_subtype_compl s, add_sub_cancel_left]
    exact norm_tsum_le_tsum_norm (hD.subtype _)
  have hl : ‖B A (U - P)‖ ≤ ‖A‖ * tail := by
    simpa only [one_mul] using B.le_of_opNorm₂_le_of_le hB (le_refl ‖A‖) htail
  have hr : ‖B (U - P) A‖ ≤ tail * ‖A‖ := by
    simpa only [one_mul] using B.le_of_opNorm₂_le_of_le hB htail (le_refl ‖A‖)
  have hq := bilinear_rectangle_tail B D D hD hD s s
  rw [bilinear_tsum B D D hD hD, bilinear_rectangle] at hq
  change ‖B U U - B P P‖ ≤ ‖B‖ * tail * total + ‖B‖ * price * tail at hq
  have ht : 0 ≤ tail := tsum_nonneg fun _ => norm_nonneg _
  have hp : 0 ≤ price := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have htotal : 0 ≤ total := tsum_nonneg fun _ => norm_nonneg _
  have hq' : ‖B U U - B P P‖ ≤ tail * total + price * tail := by
    apply hq.trans
    calc
      _ ≤ 1 * tail * total + 1 * price * tail :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB ht) htotal)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hp) ht)
      _ = _ := by simp only [one_mul]
  have he : B (A+U) (A+U) - B (A+P) (A+P) =
      (B A (U-P) + B (U-P) A) + (B U U - B P P) := by
    simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply]
    abel
  change ‖(g - B (A+U) (A+U)) - (g - B (A+P) (A+P))‖ ≤ _
  rw [sub_sub_sub_cancel_left, norm_sub_rev, he]
  calc
    _ ≤ (‖B A (U-P)‖ + ‖B (U-P) A‖) + ‖B U U - B P P‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖A‖ * tail + tail * ‖A‖) + (tail * total + price * tail) :=
      add_le_add (add_le_add hl hr) hq'
    _ = (2 * ‖A‖ + total + price) * tail := by ring

/-- In the full bilinear operator norm, the difference of residuals against
the same prescribed tensor tends to zero with the absolute derivative tail.
This applies to an arbitrary finite prefix and retains the initial derivative. -/
theorem prescribedGram_residual_tail (g : Form) (A : Map) (D : ι → Map)
    (hD : Summable fun i => ‖D i‖) (s : Finset ι) :
    ‖(g - symmetricGram (A + ∑' i, D i) (A + ∑' i, D i)) -
      (g - symmetricGram (A + ∑ i ∈ s, D i) (A + ∑ i ∈ s, D i))‖ ≤
      (2 * ‖A‖ + (∑' i, ‖D i‖) + (∑ i ∈ s, ‖D i‖)) *
        (∑' i : {i // i ∉ s}, ‖D i‖) := by
  simp only [symmetricGram_self]
  exact affine_bilinear_residual_tail (Y := Map) (Z := Form)
    (orderedGram (X := X) (H := H)) (norm_orderedGram_le_one (X := X) (H := H)) g A D hD s

/-- On an open physical chart this estimates the two actual pullback residuals
at the same point. The derivative of the limiting series and its absolute
summability are derived from the eventual chart bounds. -/
theorem chart_prescribedGram_residual_tail {O : Set X} (hO : IsOpen O)
    (g : X → Form) (F : X → H) (hF : ContDiffOn ℝ ∞ F O)
    (u : ℕ → X → H) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O)
    (t : ℕ → ℝ) (ht : Summable t)
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ y ∈ O,
      ‖iteratedFDerivWithin ℝ k (u j) O y‖ ≤ C * t j) {x : X} (hx : x ∈ O)
    (s : Finset ℕ) :
    let L := fderiv ℝ (fun y => F y + ∑' i, u i y) x
    let P := fderiv ℝ (fun y => F y + ∑ i ∈ s, u i y) x
    let D i := fderiv ℝ (u i) x
    ‖(g x - symmetricGram L L) - (g x - symmetricGram P P)‖ ≤
      (2 * ‖fderiv ℝ F x‖ + (∑' i, ‖D i‖) + (∑ i ∈ s, ‖D i‖)) *
        (∑' i : {i // i ∉ s}, ‖D i‖) := by
  obtain ⟨hD, hsum⟩ := chartDerivativeSeries hO u hu t ht hb hx
  have hΔ := (GlobalEmbedding.Offline.smooth_series_on_of_eventual_scaled_bound hO u t hu ht hb).1
  have hf := (hF.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hδ := (hΔ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hi (i : ℕ) := ((hu i).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hL : fderiv ℝ (fun y => F y + ∑' i, u i y) x =
      fderiv ℝ F x + fderiv ℝ (fun y => ∑' i, u i y) x :=
    (hf.hasFDerivAt.add hδ.hasFDerivAt).fderiv
  have hP : fderiv ℝ (fun y => F y + ∑ i ∈ s, u i y) x =
      fderiv ℝ F x + ∑ i ∈ s, fderiv ℝ (u i) x :=
    (hf.hasFDerivAt.add (HasFDerivAt.fun_sum (u := s) (fun i _ => (hi i).hasFDerivAt))).fderiv
  dsimp only
  rw [hL, hsum, hP]
  exact prescribedGram_residual_tail (g x) (fderiv ℝ F x) (fun i => fderiv ℝ (u i) x) hD s

end CriticalEmbedding.NewBatch09
