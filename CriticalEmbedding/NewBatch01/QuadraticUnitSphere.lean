import CriticalEmbedding.NewBatch01.FiniteJet
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform directional detection on the unit sphere of genuine quadratics

The image of the associated symmetric coefficients is a linear subspace of
a finite-dimensional normed dual. Its unit sphere is compact. This realizes
the full normalized family without introducing antisymmetric coefficient vectors.
-/

noncomputable section

namespace CriticalEmbedding.NewBatch01

open Set Filter
open scoped Topology

local instance : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

/-- The canonical coefficient functional depends linearly on the quadratic. -/
def quadraticCoefficientLinearMap (m : ℕ) :
    QuadraticForm ℝ (Fin m → ℝ) →ₗ[ℝ] (((Fin m × Fin m) → ℝ) →L[ℝ] ℝ) where
  toFun := quadraticCoefficientFunctional
  map_add' Q R := by
    simp [quadraticCoefficientFunctional, QuadraticForm.toMatrix', add_smul, Finset.sum_add_distrib]
  map_smul' a Q := by
    simp [quadraticCoefficientFunctional, QuadraticForm.toMatrix'_smul, Finset.smul_sum, smul_smul]

/-- The unit sphere in the image of all real quadratic forms. The norm is
that of the canonical coefficient functional, one fixed norm for the whole family. -/
def quadraticCoefficientSphere (m : ℕ) : Set (((Fin m × Fin m) → ℝ) →L[ℝ] ℝ) :=
  Metric.sphere 0 1 ∩ (quadraticCoefficientLinearMap m).range

theorem isCompact_quadraticCoefficientSphere (m : ℕ) :
    IsCompact (quadraticCoefficientSphere m) := by
  let := FiniteDimensional.proper ℝ (((Fin m × Fin m) → ℝ) →L[ℝ] ℝ)
  exact (isCompact_sphere _ _).inter_right (quadraticCoefficientLinearMap m).range.closed_of_finiteDimensional

/-- One finite set of directional derivatives detects every normalized quadratic
at every point of the same compact host patch, assuming each genuine nonzero
quadratic has nonzero germ there. -/
theorem all_unit_quadratics_directional_jet_floor {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (σ : E → Fin m → ℝ)
    {K : Set E} (hK : IsCompact K) (hσ : ∀ x ∈ K, AnalyticAt ℝ σ x)
    (hne : ∀ (Q : QuadraticForm ℝ (Fin m → ℝ)), Q ≠ 0 → ∀ x ∈ K,
      ¬ (fun y => Q (σ y)) =ᶠ[𝓝 x] 0) :
    ∃ (s : Finset (ℕ × E)) (N : ℕ) (c : ℝ), 0 < c ∧
      ∀ (Q : QuadraticForm ℝ (Fin m → ℝ)), ‖quadraticCoefficientFunctional Q‖ = 1 →
        ∀ x ∈ K, ∃ j ∈ s, j.1 ≤ N ∧
          c < |iteratedFDeriv ℝ j.1 (fun y => Q (σ y)) x (fun _ => j.2)| := by
  let P := (quadraticCoefficientSphere m) ×ˢ K
  have hP : IsCompact P := (isCompact_quadraticCoefficientSphere m).prod hK
  have hnot : ∀ z ∈ P,
      ¬ (fun y => z.1 (fun ij => σ y ij.1 * σ y ij.2)) =ᶠ[𝓝 z.2] 0 := by
    rintro ⟨b, x⟩ ⟨⟨hb, Q, rfl⟩, hx⟩
    have hn : ‖quadraticCoefficientLinearMap m Q‖ = 1 := by simpa using hb
    have hQ : Q ≠ 0 := by
      rintro rfl
      simp at hn
    change ¬ (fun y => quadraticCoefficientFunctional Q (fun ij => σ y ij.1 * σ y ij.2)) =ᶠ[𝓝 x] 0
    simpa only [quadraticCoefficientFunctional_apply_outer] using hne Q hQ x hx
  obtain ⟨s, N, c, hc, h⟩ := compact_host_quadratic_directional_floor σ hP
    (fun z hz => hσ z.2 hz.2) hnot
  refine ⟨s, N, c, hc, ?_⟩
  intro Q hQ x hx
  have hmem : (quadraticCoefficientFunctional Q, x) ∈ P :=
    ⟨⟨by simpa using hQ, ⟨Q, rfl⟩⟩, hx⟩
  simpa only [quadraticCoefficientFunctional_apply_outer] using h _ hmem

end CriticalEmbedding.NewBatch01
