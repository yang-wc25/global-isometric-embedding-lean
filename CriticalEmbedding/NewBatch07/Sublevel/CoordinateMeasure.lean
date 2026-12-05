import CriticalEmbedding.NewBatch07.Sublevel.Boxes
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Haar measure in linear coordinates adapted to a direction

The angular chart and its product coordinates may use different normalizations
of Haar measure. The pushforward along the chosen linear coordinates fixes one
positive, finite conversion factor for all sets and all sublevel thresholds.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open MeasureTheory Measure Set
open scoped NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A linear coordinate equivalence gives a single strictly positive finite
factor for the outer measures of all preimages. Only the target needs an
explicit finite-dimensional instance. -/
theorem exists_coordinate_measure_factor
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ F] (μ : Measure E) (ν : Measure F)
    [IsAddHaarMeasure μ] [IsAddHaarMeasure ν] (e : E ≃L[ℝ] F) :
    ∃ κ : ℝ≥0, 0 < κ ∧ ∀ S : Set F, μ (e ⁻¹' S) = (κ : ℝ≥0∞) * ν S := by
  let κ := addHaarScalarFactor (μ.map e) ν
  have hmap : μ.map e = κ • ν := isAddLeftInvariant_eq_smul _ _
  refine ⟨κ, addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, ?_⟩
  intro S
  calc
    μ (e ⁻¹' S) = (μ.map e) S := (e.toHomeomorph.toMeasurableEquiv.map_apply S).symm
    _ = (κ : ℝ≥0∞) * ν S := by rw [hmap]; rfl

/-- Image version, including nonmeasurable subsets of the source. -/
theorem exists_coordinate_image_measure_factor
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ E] (μ : Measure E) (ν : Measure F)
    [IsAddHaarMeasure μ] [IsAddHaarMeasure ν] (e : E ≃L[ℝ] F) :
    ∃ κ : ℝ≥0, 0 < κ ∧ ∀ S : Set E, ν (e '' S) = (κ : ℝ≥0∞) * μ S := by
  obtain ⟨κ, hκ, h⟩ := exists_coordinate_measure_factor ν μ e.symm
  exact ⟨κ, hκ, fun S => (congrArg ν (e.image_eq_preimage_symm S)).trans (h S)⟩

section AffineLine

omit [MeasurableSpace E] [BorelSpace E]

/-- Shifting the last coordinate of a section moves its base point along
the original vector `e.symm (0, 1)`, with the same real parameter. -/
theorem coordinate_section_shift {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : E ≃L[ℝ] (Y × ℝ)) (y : Y) (z s : ℝ) :
    e.symm (y, z + s) = e.symm (y, z) + s • e.symm (0, 1) := by
  have h : (y, z + s) = (y, z) + s • (0, (1 : ℝ)) := by ext <;> simp
  rw [h, map_add, map_smul]

/-- The ordinary derivative on the coordinate section at `z` is the
directional derivative at the actual point `e.symm (y,z)`, evaluated at
zero on its translated affine line. Translation requires no regularity. -/
theorem coordinate_affine_line_jet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : E ≃L[ℝ] (Y × ℝ)) (f : E → ℝ) (a : ℕ) (y : Y) (z : ℝ) :
    iteratedDeriv a (fun s : ℝ => f (e.symm (y, z) + s • e.symm (0, 1))) 0 =
      iteratedDeriv a (fun u => f (e.symm (y, u))) z := by
  have h : (fun s : ℝ => f (e.symm (y, z) + s • e.symm (0, 1))) =
      fun s => f (e.symm (y, z + s)) := by
    funext s
    rw [coordinate_section_shift]
  rw [h]
  simpa only [add_zero] using
    congrFun (iteratedDeriv_comp_const_add a (fun u => f (e.symm (y, u))) z) 0

end AffineLine

/-- The angular sublevel of the original `f` on a box pulled back by `e`
has exponent `1/a`. The section uses the same `f` in the inverse coordinates.
The coordinate Jacobian and the transverse measure enter the constant once,
before the threshold is chosen. -/
theorem exists_coordinate_box_sublevel_constant
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ Y] (μ : Measure E) (ν : Measure Y)
    [IsAddHaarMeasure μ] [IsAddHaarMeasure ν] (e : E ≃L[ℝ] (Y × ℝ))
    {B : Set Y} (hB : MeasurableSet B) (hfin : ν B ≠ ⊤)
    {lo hi c : ℝ} {f : E → ℝ} (hf : Measurable f) {a : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hsmooth : ∀ y ∈ B, ∀ x ∈ Icc lo hi,
      ContDiffAt ℝ a (fun u => f (e.symm (y, u))) x)
    (hfloor : ∀ y ∈ B, ∀ x ∈ Icc lo hi,
      c ≤ |iteratedDeriv a (fun u => f (e.symm (y, u))) x|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      μ {x ∈ e ⁻¹' (B ×ˢ Icc lo hi) | |f x| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((a : ℝ)⁻¹)) := by
  obtain ⟨κ, _, hκ⟩ := exists_coordinate_measure_factor μ (ν.prod volume) e
  obtain ⟨D, hD, hbox⟩ := exists_box_sublevel_constant ν hB hfin
    (f := fun p => f (e.symm p)) (hf.comp e.symm.continuous.measurable) ha hc hsmooth hfloor
  refine ⟨(κ : ℝ) * D, mul_nonneg κ.2 hD, ?_⟩
  intro t ht
  let T := {p ∈ B ×ˢ Icc lo hi | |f (e.symm p)| ≤ t}
  have hset : {x ∈ e ⁻¹' (B ×ˢ Icc lo hi) | |f x| ≤ t} = e ⁻¹' T := by
    ext x
    simp [T]
  calc
    μ {x ∈ e ⁻¹' (B ×ˢ Icc lo hi) | |f x| ≤ t} = (κ : ℝ≥0∞) * (ν.prod volume) T := by
      rw [hset, hκ]
    _ ≤ (κ : ℝ≥0∞) * ENNReal.ofReal (D * t ^ ((a : ℝ)⁻¹)) := mul_le_mul_right (hbox t ht) _
    _ = ENNReal.ofReal ((κ : ℝ) * D * t ^ ((a : ℝ)⁻¹)) := by
      rw [mul_assoc, ENNReal.ofReal_mul (show 0 ≤ (κ : ℝ) from κ.2),
        ENNReal.ofReal_coe_nnreal]

/-- A floor on the named direction of the original function suffices for
the coordinate-box estimate. Regularity is only required at the points of
the pulled-back box; threshold selection follows the choice of the constant. -/
theorem exists_sublevel_constant_of_directional_floor
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ Y] (μ : Measure E) (ν : Measure Y)
    [IsAddHaarMeasure μ] [IsAddHaarMeasure ν] (e : E ≃L[ℝ] (Y × ℝ))
    {d : E} (hd : e.symm (0, 1) = d) {B : Set Y} (hB : MeasurableSet B) (hfin : ν B ≠ ⊤)
    {lo hi c : ℝ} {f : E → ℝ} (hf : Measurable f) {a : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hsmooth : ∀ p ∈ e ⁻¹' (B ×ˢ Icc lo hi), ContDiffAt ℝ a f p)
    (hfloor : ∀ p ∈ e ⁻¹' (B ×ˢ Icc lo hi), c ≤ |iteratedDeriv a (fun s : ℝ => f (p + s • d)) 0|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      μ {x ∈ e ⁻¹' (B ×ˢ Icc lo hi) | |f x| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((a : ℝ)⁻¹)) := by
  have hpoint (y : Y) (hy : y ∈ B) (z : ℝ) (hz : z ∈ Icc lo hi) :
      e.symm (y, z) ∈ e ⁻¹' (B ×ˢ Icc lo hi) := by simpa using And.intro hy hz
  apply exists_coordinate_box_sublevel_constant μ ν e hB hfin hf ha hc
  · intro y hy z hz
    exact (hsmooth _ (hpoint y hy z hz)).fun_comp z (by fun_prop)
  · intro y hy z hz
    have h := hfloor _ (hpoint y hy z hz)
    rwa [← hd, coordinate_affine_line_jet] at h

end CriticalEmbedding.NewBatch07.Sublevel
