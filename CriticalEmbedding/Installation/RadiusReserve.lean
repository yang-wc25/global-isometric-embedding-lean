import CriticalEmbedding.Installation.ShapeResponse

/-! A strict common radius for genuine finite rows of the normalized shape,
TeX 2228–2241 and 2443–2453. Bounds on the second and third ordinary
Fréchet derivatives enter through the raw Hessian identity. -/

set_option autoImplicit false

noncomputable section
open Filter Set
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Installation.RadiusReserve

open ShapeResponse PolarGap FirstJetClass

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Only the numerical class, the fixed row length and the desired tolerance
enter the radius. Every later admissible chart, graph, perturbation, local
normal-column family, multiplier row and pair of unit-ball directions
satisfies the same strict C¹ estimate. -/
theorem exists_radius_for_full_row (m : ℕ) (B a R ε : ℝ)
    (ha : 0 < a) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ r > 0, r ≤ 1 ∧ r ≤ a / 6 ∧
    ∀ (f u : E → F) (Ω : Set E), IsOpen Ω →
      ContDiffOn ℝ 3 f Ω → ContDiffOn ℝ 3 u Ω → ∀ x ∈ Ω,
      fderiv ℝ f x ∈ firstJets B a → ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
      ‖iteratedFDeriv ℝ 2 f x‖ ≤ R → ‖iteratedFDeriv ℝ 3 f x‖ ≤ R →
      ‖fderiv ℝ u x‖ ≤ r → ‖iteratedFDeriv ℝ 2 u x‖ ≤ r → ‖iteratedFDeriv ℝ 3 u x‖ ≤ r →
      ∀ (ν : Fin m → E → F) (A : Fin m → E → ℝ),
      (∀ i, DifferentiableAt ℝ (ν i) x ∧ DifferentiableAt ℝ (A i) x ∧
        (∀ᶠ y in 𝓝 x, ν i y ∈ firstJetNormal (fderiv ℝ f y)) ∧
        ‖ν i x‖ ≤ R ∧ ‖fderiv ℝ (ν i) x‖ ≤ R ∧ ‖A i x‖ ≤ R ∧ ‖fderiv ℝ (A i) x‖ ≤ R) →
      ∀ v w : E, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      let row := fun y => ∑ i, A i y * dividedEntry f u μ (ν i) v w y
      DifferentiableAt ℝ row x ∧ firstNorm row x < ε := by
  obtain ⟨K,hK,hrow⟩ := exists_uniform_finite_row_bound (E := E) (F := F) (Finset.univ : Finset (Fin m)) B a R ha hR
  let L := K + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let r := min 1 (min (a / 6) (ε / L))
  have hr : 0 < r := lt_min zero_lt_one (lt_min (by positivity) (div_pos hε hL))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hra : r ≤ a/6 := (min_le_right ..).trans (min_le_left ..)
  have hrε : r ≤ ε/L := (min_le_right ..).trans (min_le_right ..)
  have hrowCost : K * r < ε := by
    have hmul := (le_div_iff₀ hL).mp hrε
    dsimp [L] at hmul
    nlinarith only [hmul, hr]
  refine ⟨r,hr,hr1,hra,?_⟩
  intro f u Ω hΩ hf hu x hx hfx μ hμ hμ1 hf2 hf3 hu1 hu2 hu3 ν A hcol v w hv hw
  obtain ⟨hd,hfirst⟩ := hrow f u Ω hΩ hf hu x hx hfx μ r hμ hμ1 hr.le hr1 hra
    ((raw_jet_norms f x).1.trans_le hf2) ((raw_jet_norms f x).2.trans_le hf3) hu1
    ((raw_jet_norms u x).1.trans_le hu2) ((raw_jet_norms u x).2.trans_le hu3) ν A (fun i _ => hcol i) v w hv hw
  exact ⟨hd,hfirst.trans_lt hrowCost⟩

#print axioms exists_radius_for_full_row

end CriticalEmbedding.Installation.RadiusReserve
