import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.DenselyOrdered

/-! # A smaller closed bracket around a fixed center

A property valid near the given spectral center can be imposed on a closed
subinterval while retaining that center and its actual function value.
-/

open Set Filter Topology

namespace CriticalEmbedding.NewBatch06

/-- Shrink the bracket inside a prescribed neighborhood of the same center.
Both strict endpoint margins follow from the lower bound for the derivative. -/
theorem exists_inner_closed_bracket_at_same_center {f : ℝ → ℝ} {P : ℝ → Prop}
    {l t r μ : ℝ} (hlt : l < t) (htr : t < r) (hμ : 0 < μ)
    (hf : ∀ s ∈ Icc l r, μ ≤ deriv f s) (hp : ∀ᶠ s in 𝓝 t, P s) :
    ∃ L R η : ℝ, l < L ∧ L < t ∧ t < R ∧ R < r ∧ 0 < η ∧
      f L + η < f t ∧ f t + η < f R ∧ ∀ s ∈ Icc L R, P s := by
  have hn : {s | P s} ∩ Ioo l r ∈ 𝓝 t := inter_mem hp (Ioo_mem_nhds hlt htr)
  obtain ⟨L, R, _, hnb, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hn
  obtain ⟨hLt, htR⟩ := Icc_mem_nhds_iff.mp hnb
  have hLR : L ≤ R := (hLt.trans htR).le
  have hL := (hsub (left_mem_Icc.mpr hLR)).2
  have hR := (hsub (right_mem_Icc.mpr hLR)).2
  have hd (s : ℝ) (hs : s ∈ Icc l r) : DifferentiableAt ℝ f s :=
    differentiableAt_of_deriv_ne_zero (hμ.trans_le (hf s hs)).ne'
  have hc : ContinuousOn f (Icc l r) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hg := (convex_Icc l r).mul_sub_le_image_sub_of_le_deriv hc
    (fun s hs => (hd s (interior_subset hs)).differentiableWithinAt)
    (fun s hs => hf s (interior_subset hs))
  have ht : t ∈ Icc l r := ⟨hlt.le, htr.le⟩
  have hgl := hg L (Ioo_subset_Icc_self hL) t ht hLt.le
  have hgr := hg t ht R (Ioo_subset_Icc_self hR) htR.le
  let δ := min (t - L) (R - t)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hLt) (sub_pos.mpr htR)
  have hη := half_lt_self (mul_pos hμ hδ)
  have hηl := hη.trans_le (mul_le_mul_of_nonneg_left (min_le_left (t - L) (R - t)) hμ.le)
  have hηr := hη.trans_le (mul_le_mul_of_nonneg_left (min_le_right (t - L) (R - t)) hμ.le)
  refine ⟨L, R, μ * δ / 2, hL.1, hLt, htR, hR.2, half_pos (mul_pos hμ hδ), ?_, ?_,
    fun s hs => (hsub hs).1⟩
  · linarith only [hηl, hgl]
  · linarith only [hηr, hgr]

end CriticalEmbedding.NewBatch06
