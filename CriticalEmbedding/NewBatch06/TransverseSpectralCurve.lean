import CriticalEmbedding.NewBatch06.TransversePlaneRestriction
import CriticalEmbedding.NewBatch06.SpectralRatioSmooth

/-! The same elected frame gives a positive compatible plane and a regular
spectral ratio on one common interval. The witnesses are never reselected. -/

noncomputable section
open Filter
open scoped Topology ContDiff ComplexOrder

namespace CriticalEmbedding.NewBatch06

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The ratio is computed from the entries and determinant of the actual
Hermitian restriction on the moving ordered pair. -/
def planeSpectralRatio (S J : LinearMap.BilinForm ℝ X) (a c₀ c₁ : X) (t : ℝ) : ℝ :=
  let T := restrictedHermitianBlock S J a (c₀ + t • c₁)
  spectralRatio (T 0 1).im T.det.re

theorem planeSpectralRatio_eq (S J : LinearMap.BilinForm ℝ X)
    (hS : S.IsSymm) (hJ : J.IsAlt) {a c₀ c₁ : X}
    (hline : ∀ t : ℝ, J a (c₀ + t • c₁) = t) (t : ℝ) :
    planeSpectralRatio S J a c₀ c₁ t =
      spectralRatio t (planeDiscriminant S J a (c₀ + t • c₁)) := by
  change spectralRatio (J a (c₀ + t • c₁))
    ((restrictedHermitianBlock S J a (c₀ + t • c₁)).det.re) = _
  rw [restrictedHermitianBlock_det S J hS hJ]
  rw [hline t]
  rfl

/-- One common interval supports the complete real-plane compatibility,
genuine Hermitian positivity, and a strictly positive derivative of R itself. -/
theorem transverse_spectral_window_of_readings
    (A B J S : LinearMap.BilinForm ℝ X) (hA : A.IsAlt) (hB : B.IsAlt)
    (hJ : J.IsAlt) (hS : S.IsSymm) {a c₀ c₁ : X}
    (ha : 0 < S a a) (hc : 0 < S c₀ c₀) (hS₀ : S a c₀ = 0)
    (hread : ∀ t : ℝ, A a (c₀ + t • c₁) = 0 ∧ B a (c₀ + t • c₁) = 0 ∧
      J a (c₀ + t • c₁) = t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      let c := c₀ + t • c₁
      let P := orderedPairPlane a c
      LinearIndependent ℝ ![a,c] ∧ A.domRestrict₁₂ P P = 0 ∧
        B.domRestrict₁₂ P P = 0 ∧ (restrictedHermitianBlock S J a c).PosDef ∧
        ((restrictedHermitianBlock S J a c) 0 1).im = t ∧
        0 < deriv (planeSpectralRatio S J a c₀ c₁) t := by
  have hline : ∀ t : ℝ, J a (c₀ + t • c₁) = t := fun t => (hread t).2.2
  have hplanes := (compatible_plane_restrictions_of_readings
    A B J S hA hB hJ hS ha hc hS₀ hread).1
  have hd0 : 0 < planeDiscriminant S J a (c₀ + (0 : ℝ) • c₁) := by
    simpa using (planeDiscriminant_window_of_readings S J ha hc hS₀ hline).1
  obtain ⟨ε, hε, hεall⟩ := spectralRatio_affine_crossing_window
    (contDiff_planeDiscriminant_line (n := 1) S J a c₀ c₁).contDiffAt hd0
  have heq : planeSpectralRatio S J a c₀ c₁ =
      fun t : ℝ => spectralRatio t (planeDiscriminant S J a (c₀ + t • c₁)) :=
    funext (planeSpectralRatio_eq S J hS hJ hline)
  refine ⟨ε, hε, fun t ht => ?_⟩
  obtain ⟨hd, hder⟩ := hεall t ht
  obtain ⟨hind, hleft, hright, him⟩ := hplanes t
  exact ⟨hind, hleft, hright, restrictedHermitianBlock_posDef S J hS hJ ha hd,
    him, heq ▸ hder⟩

/-- Arbitrarily close noncentral parameters preserve all window properties
and have a nonzero imaginary cross entry. -/
theorem exists_small_regular_transverse_parameter
    (A B J S : LinearMap.BilinForm ℝ X) (hA : A.IsAlt) (hB : B.IsAlt)
    (hJ : J.IsAlt) (hS : S.IsSymm) {a c₀ c₁ : X}
    (ha : 0 < S a a) (hc : 0 < S c₀ c₀) (hS₀ : S a c₀ = 0)
    (hread : ∀ t : ℝ, A a (c₀ + t • c₁) = 0 ∧ B a (c₀ + t • c₁) = 0 ∧
      J a (c₀ + t • c₁) = t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧
      (restrictedHermitianBlock S J a (c₀ + t • c₁)).PosDef ∧
      ((restrictedHermitianBlock S J a (c₀ + t • c₁)) 0 1).im ≠ 0 ∧
      deriv (planeSpectralRatio S J a c₀ c₁) t ≠ 0 := by
  obtain ⟨ε, hε, hwin⟩ := transverse_spectral_window_of_readings
    A B J S hA hB hJ hS ha hc hS₀ hread
  let t := min ε δ / 2
  have ht : 0 < t := half_pos (lt_min hε hδ)
  have htε : t < ε := lt_of_lt_of_le (half_lt_self (lt_min hε hδ)) (min_le_left _ _)
  have htδ : t < δ := lt_of_lt_of_le (half_lt_self (lt_min hε hδ)) (min_le_right _ _)
  obtain ⟨_, _, _, hpos, him, hder⟩ := hwin t (by simpa [abs_of_pos ht] using htε)
  exact ⟨t, ht, htδ, hpos, by simpa [him] using ht.ne', hder.ne'⟩

end CriticalEmbedding.NewBatch06
