import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# First jets under scalar cutoff rewrites

At a zero of the nonnegative cutoff, the original potential and the rewritten
potential have the same value and cotangent vector. In its positive region,
varying the supplementary field at fixed value realizes any allowed first
variation after division by the cutoff value. These are the pointwise steps
in the flagged-star and fallback rewrites at manuscript lines 390 and 489–511.
-/

set_option autoImplicit false

open scoped Manifold

namespace CriticalEmbedding.Incidence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {φ ρ F δF : M → ℝ} {x : M}

/-- The differential of a nonnegative scalar cutoff vanishes at its zeros
on a manifold without boundary. -/
theorem cutoff_mvfderiv_eq_zero [I.Boundaryless]
    (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x)
    (hnonneg : ∀ y, 0 ≤ ρ y) (hx : ρ x = 0) :
    mvfderiv I ρ x = 0 := by
  have hmin : IsLocalMin (writtenInExtChartAt I 𝓘(ℝ, ℝ) x ρ) (extChartAt I x x) := by
    refine Filter.Eventually.of_forall (fun y => ?_)
    change ρ ((extChartAt I x).symm (extChartAt I x x)) ≤ ρ ((extChartAt I x).symm y)
    rw [extChartAt_to_inv, hx]
    exact hnonneg _
  rw [hρ.mvfderiv, I.range_eq_univ, fderivWithin_univ]
  exact hmin.fderiv_eq_zero

/-- At any zero of the common cutoff, the rewrite agrees to first order with
the original potential, for every supplementary field differentiable there. -/
theorem cutoff_rewrite_first_jet_at_zero [I.Boundaryless]
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ x)
    (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x)
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F x)
    (hnonneg : ∀ y, 0 ≤ ρ y) (hx : ρ x = 0) :
    (φ + ρ * F) x = φ x ∧ mvfderiv I (φ + ρ * F) x = mvfderiv I φ x := by
  constructor
  · simp [Pi.add_apply, Pi.mul_apply, hx]
  · rw [mvfderiv_add hφ (hρ.mul hF), mvfderiv_mul hρ hF,
      cutoff_mvfderiv_eq_zero hρ hnonneg hx, hx]
    simp

/-- A fixed test pattern keeps its designated rewrites and uses the original
potential in every omitted slot. If the omitted cutoffs vanish at the current
point, the test has the actual first jets in every slot there. -/
theorem cutoff_rewrite_first_jet_on_pattern [I.Boundaryless] {ι : Type*}
    (φ ρ F : ι → M → ℝ) (keep : ι → Prop) [DecidablePred keep]
    (hφ : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ i) x)
    (hρ : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ i) x)
    (hF : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (F i) x)
    (hnonneg : ∀ i y, 0 ≤ ρ i y) (homitted : ∀ i, ¬ keep i → ρ i x = 0)
    (i : ι) :
    let actual := φ i + ρ i * F i
    let test := if keep i then actual else φ i
    actual x = test x ∧ mvfderiv I actual x = mvfderiv I test x := by
  by_cases hi : keep i
  · simp [hi]
  · simpa [hi] using
      cutoff_rewrite_first_jet_at_zero (hφ i) (hρ i) (hF i) (hnonneg i) (homitted i hi)

/-- Vary only the supplementary field by a function vanishing at the point.
The common cutoff and the original scalar field remain the same. -/
theorem cutoff_rewrite_first_jet_variation
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ x)
    (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x)
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F x)
    (hδ : MDifferentiableAt I 𝓘(ℝ, ℝ) δF x) (hvalue : δF x = 0) :
    (φ + ρ * (F + δF)) x = (φ + ρ * F) x ∧
      mvfderiv I (φ + ρ * (F + δF)) x =
        mvfderiv I (φ + ρ * F) x + ρ x • mvfderiv I δF x := by
  constructor
  · simp [Pi.add_apply, Pi.mul_apply, hvalue]
  · rw [mul_add, ← add_assoc, mvfderiv_add (hφ.add (hρ.mul hF)) (hρ.mul hδ),
      mvfderiv_mul hρ hδ, hvalue, zero_smul, add_zero]

/-- A family with arbitrary fixed-value first variations retains this freedom
on the positive region of the cutoff, within the very same parameter family. -/
theorem cutoff_rewrite_realizes_first_variation {A : Type*} (variation : A → M → ℝ)
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ x)
    (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x)
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F x) (hpos : 0 < ρ x)
    (hfree : ∀ L : TangentSpace I x →L[ℝ] ℝ, ∃ a,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (variation a) x ∧
      variation a x = 0 ∧ mvfderiv I (variation a) x = L)
    (L : TangentSpace I x →L[ℝ] ℝ) :
    ∃ a, (φ + ρ * (F + variation a)) x = (φ + ρ * F) x ∧
      mvfderiv I (φ + ρ * (F + variation a)) x = mvfderiv I (φ + ρ * F) x + L := by
  obtain ⟨a, ha, ha0, haL⟩ := hfree ((ρ x)⁻¹ • L)
  obtain ⟨hvalue, hfirst⟩ := cutoff_rewrite_first_jet_variation hφ hρ hF ha ha0
  exact ⟨a, hvalue, by simpa [haL, smul_smul, hpos.ne'] using hfirst⟩

end CriticalEmbedding.Incidence
