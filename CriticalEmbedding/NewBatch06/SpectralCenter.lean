import CriticalEmbedding.NewBatch06.QuadraticRatioBracket
import Mathlib.Topology.Order.IntermediateValue

/-! # A unique interior center for the bracketed spectral ratio

The inverse estimate uses the derivative floor on the same closed interval as
the endpoint bracket. Its specialization keeps the actual affine plane,
the rational translate of √2 and the Hermitian tests from the bracket.
-/

noncomputable section
open Set
open scoped ComplexOrder

namespace CriticalEmbedding.NewBatch06

/-- A uniform positive derivative gives an interior solution to a strict
endpoint bracket, unique even among the points of the closed interval.
The residual bounds the distance to that solution at every point. -/
theorem exists_unique_interior_center_of_deriv_floor {f : ℝ → ℝ} {l r μ α : ℝ}
    (hlr : l < r) (hμ : 0 < μ) (hfloor : ∀ x ∈ Icc l r, μ ≤ deriv f x)
    (hl : f l < α) (hr : α < f r) :
    ∃ t ∈ Ioo l r, f t = α ∧
      (∀ s ∈ Icc l r, f s = α ↔ s = t) ∧
      ∀ s ∈ Icc l r, |s - t| ≤ |f s - α| / μ := by
  have hd (x : ℝ) (hx : x ∈ Icc l r) : DifferentiableAt ℝ f x :=
    differentiableAt_of_deriv_ne_zero (hμ.trans_le (hfloor x hx)).ne'
  have hc : ContinuousOn f (Icc l r) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hα⟩ := intermediate_value_Ioo hlr.le hc ⟨hl, hr⟩
  have ht' : t ∈ Icc l r := Ioo_subset_Icc_self ht
  have hg := (convex_Icc l r).mul_sub_le_image_sub_of_le_deriv hc
    (fun x hx => (hd x (interior_subset hx)).differentiableWithinAt)
    (fun x hx => hfloor x (interior_subset hx))
  have hbound (s : ℝ) (hs : s ∈ Icc l r) : |s - t| ≤ |f s - α| / μ := by
    rw [← hα, le_div_iff₀ hμ]
    rcases le_total t s with hts | hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts), mul_comm _ μ]
      exact (hg t ht' s hs hts).trans (le_abs_self _)
    · rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst), mul_comm _ μ,
        abs_sub_comm (f s) (f t)]
      exact (hg s hs t ht' hst).trans (le_abs_self _)
  refine ⟨t, ht, hα, ?_, hbound⟩
  intro s hs
  refine ⟨fun he => ?_, fun he => he ▸ hα⟩
  have h := hbound s hs
  rw [he, sub_self, abs_zero, zero_div] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

/-- The center and its inverse estimate for the same genuine Gram plane and
the same quadratic irrational chosen by the bracket theorem. -/
theorem planeSpectralRatio_quadratic_center
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (A B J S : LinearMap.BilinForm ℝ X) (hA : A.IsAlt) (hB : B.IsAlt)
    (hJ : J.IsAlt) (hS : S.IsSymm) {a c₀ c₁ : X}
    (ha : 0 < S a a) (hc : 0 < S c₀ c₀) (hS₀ : S a c₀ = 0)
    (hread : ∀ t : ℝ, A a (c₀ + t • c₁) = 0 ∧ B a (c₀ + t • c₁) = 0 ∧
      J a (c₀ + t • c₁) = t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l r : ℝ, ∃ q : ℚ, ∃ η t : ℝ,
      0 < l ∧ l < r ∧ r < δ ∧ 0 < η ∧ 0 < quadraticSurd q ∧
      planeSpectralRatio S J a c₀ c₁ l + η < quadraticSurd q ∧
      quadraticSurd q + η < planeSpectralRatio S J a c₀ c₁ r ∧
      t ∈ Ioo l r ∧ planeSpectralRatio S J a c₀ c₁ t = quadraticSurd q ∧
      (∀ s ∈ Icc l r, planeSpectralRatio S J a c₀ c₁ s = quadraticSurd q ↔ s = t) ∧
      (∀ s ∈ Icc l r, |s - t| ≤ |planeSpectralRatio S J a c₀ c₁ s - quadraticSurd q| /
        (1 / Real.sqrt (planeDiscriminant S J a c₀))) ∧
      ∀ s ∈ Icc l r,
        let c := c₀ + s • c₁
        let P := orderedPairPlane a c
        LinearIndependent ℝ ![a,c] ∧ A.domRestrict₁₂ P P = 0 ∧
          B.domRestrict₁₂ P P = 0 ∧ (restrictedHermitianBlock S J a c).PosDef ∧
          ((restrictedHermitianBlock S J a c) 0 1).im = s ∧
          1 / Real.sqrt (planeDiscriminant S J a c₀) <
            deriv (planeSpectralRatio S J a c₀ c₁) s := by
  obtain ⟨l, r, q, η, hl, hlr, hr, hη, hq, hlo, hhi, hw⟩ :=
    planeSpectralRatio_quadratic_bracket A B J S hA hB hJ hS ha hc hS₀ hread hδ
  have hline : ∀ t : ℝ, J a (c₀ + t • c₁) = t := fun t => (hread t).2.2
  have hd := (planeDiscriminant_window_of_readings S J ha hc hS₀ hline).1
  have hμ : 0 < 1 / Real.sqrt (planeDiscriminant S J a c₀) :=
    div_pos zero_lt_one (Real.sqrt_pos.mpr hd)
  obtain ⟨t, ht, he, huniq, hbound⟩ := exists_unique_interior_center_of_deriv_floor
    hlr hμ (fun s hs => (hw s hs).2.2.2.2.2.le) (lt_trans (lt_add_of_pos_right _ hη) hlo)
    (lt_trans (lt_add_of_pos_right _ hη) hhi)
  exact ⟨l, r, q, η, t, hl, hlr, hr, hη, hq, hlo, hhi, ht, he, huniq, hbound, hw⟩

end CriticalEmbedding.NewBatch06
