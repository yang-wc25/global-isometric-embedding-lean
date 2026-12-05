module

public import CriticalEmbedding.NewBatch06.SpectralRatio
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smoothness and persistence of the actual spectral ratio. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch06

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffAt_spectralRatio {a d : E → ℝ} {x : E} {n : ℕ∞ω}
    (ha : ContDiffAt ℝ n a x) (hd : ContDiffAt ℝ n d x) (hd0 : 0 < d x) :
    ContDiffAt ℝ n (fun y => spectralRatio (a y) (d y)) x := by
  have harg : a x ^ 2 + d x ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hd0)
  have hsd : Real.sqrt (d x) ≠ 0 := (Real.sqrt_pos.mpr hd0).ne'
  have h := ((ha.add (((ha.pow 2).add hd).sqrt harg)).div (hd.sqrt hd0.ne') hsd).pow 2
  apply h.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hd0)] with y hy
  exact spectralRatio_eq_square hy

theorem contDiffOn_spectralRatio {a d : E → ℝ} {s : Set E} {n : ℕ∞ω}
    (ha : ContDiffOn ℝ n a s) (hd : ContDiffOn ℝ n d s)
    (hd0 : ∀ x ∈ s, 0 < d x) :
    ContDiffOn ℝ n (fun y => spectralRatio (a y) (d y)) s := by
  have harg : ∀ x ∈ s, a x ^ 2 + d x ≠ 0 := fun x hx =>
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (hd0 x hx))
  have hsd : ∀ x ∈ s, Real.sqrt (d x) ≠ 0 := fun x hx =>
    (Real.sqrt_pos.mpr (hd0 x hx)).ne'
  have h := ((ha.add (((ha.pow 2).add hd).sqrt harg)).div
    (hd.sqrt (fun x hx => (hd0 x hx).ne')) hsd).pow 2
  apply h.congr
  intro x hx
  exact spectralRatio_eq_square (hd0 x hx)

/-- C1 regularity supplies the missing persistence from a derivative at one point
to a derivative of the same ratio which stays positive nearby. -/
theorem eventually_deriv_spectralRatio_pos
    {a d : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ 1 a t) (hd : ContDiffAt ℝ 1 d t)
    (ha0 : a t = 0) (hd0 : 0 < d t) (ha' : 0 < deriv a t) :
    ∀ᶠ s : ℝ in 𝓝 t, 0 < deriv (fun u => spectralRatio (a u) (d u)) s := by
  have hR := contDiffAt_spectralRatio ha hd hd0
  have hc : ContinuousAt (deriv (fun u => spectralRatio (a u) (d u))) t :=
    (hR.derivWithin (m := 0) (by norm_num)).continuousAt
  have hp : 0 < deriv (fun u => spectralRatio (a u) (d u)) t := by
    rw [(hasDerivAt_spectralRatio_at_zero_cross
      (ha.differentiableAt (by norm_num)).hasDerivAt
      (hd.differentiableAt (by norm_num)).hasDerivAt ha0 hd0).deriv]
    exact div_pos (mul_pos (by norm_num) ha') (Real.sqrt_pos.mpr hd0)
  exact continuousAt_const.eventually_lt hc hp

/-- For the actual affine crossing, every sufficiently small nonzero parameter
is regular for the ratio and has a positive Gram determinant. -/
theorem spectralRatio_affine_crossing_window {d : ℝ → ℝ}
    (hd : ContDiffAt ℝ 1 d 0) (hd0 : 0 < d 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      0 < d t ∧ 0 < deriv (fun s => spectralRatio s (d s)) t := by
  have he : ∀ᶠ t : ℝ in 𝓝 0,
      0 < d t ∧ 0 < deriv (fun s => spectralRatio s (d s)) t := by
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hd0),
      eventually_deriv_spectralRatio_pos contDiffAt_id hd rfl hd0
        (by simp)] with t ht hder
    exact ⟨ht, hder⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨ε, hε, fun t ht => hball ?_⟩
  simpa [Real.dist_eq] using ht

end CriticalEmbedding.NewBatch06
