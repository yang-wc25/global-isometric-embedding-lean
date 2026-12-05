import CriticalEmbedding.NewBatch07.Sublevel.AdaptedBoxes

/-!
# One sublevel constant for a family on a parameter rectangle

The coordinate factor, base volume, derivative order and floor determine
the constant before the test function or threshold is chosen. A joint
neighborhood supplies a single angular box for nearby parameters.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open Filter MeasureTheory Measure Set
open scoped Topology ENNReal

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inside a neighborhood of a parameter and an angular mark, choose one
parameter neighborhood and one closed angular box in the given coordinates. -/
theorem exists_parametric_compact_box_in_nhds
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (e : E ≃L[ℝ] (Y × ℝ)) {q : P} {p : E} {U : Set (P × E)} (hU : U ∈ 𝓝 (q, p)) :
    ∃ (V : Set P) (B : Set Y) (lo hi : ℝ), V ∈ 𝓝 q ∧ IsCompact B ∧
      e ⁻¹' (B ×ˢ Icc lo hi) ∈ 𝓝 p ∧ V ×ˢ (e ⁻¹' (B ×ˢ Icc lo hi)) ⊆ U := by
  obtain ⟨V, hV, W, hW, hprod⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨B, lo, hi, hB, hbox, hsub⟩ := exists_compact_box_in_nhds e hW
  exact ⟨V, B, lo, hi, hV, hB, hbox, fun z hz => hprod ⟨hz.1, hsub hz.2⟩⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- The box constant is `κ * (ν B).toReal * sublevelConstant a c`, where
`κ` is the change of Haar measure under `e`. All test functions on this
box share the same constant when the derivative order and floor are fixed. -/
theorem exists_uniform_directional_box_constant
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ Y] (μ : Measure E) (ν : Measure Y)
    [IsAddHaarMeasure μ] [IsAddHaarMeasure ν] (e : E ≃L[ℝ] (Y × ℝ))
    {d : E} (hd : e.symm (0, 1) = d) {B : Set Y} (hB : MeasurableSet B) (hfin : ν B ≠ ⊤)
    (lo hi : ℝ) {a : ℕ} (ha : 0 < a) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → ℝ, Measurable f →
      (∀ p ∈ e ⁻¹' (B ×ˢ Icc lo hi), ContDiffAt ℝ a f p) →
      (∀ p ∈ e ⁻¹' (B ×ˢ Icc lo hi), c ≤ |iteratedDeriv a (fun s : ℝ => f (p + s • d)) 0|) →
      ∀ t : ℝ, 0 ≤ t →
      μ {x ∈ e ⁻¹' (B ×ˢ Icc lo hi) | |f x| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((a : ℝ)⁻¹)) := by
  obtain ⟨κ, _, hκ⟩ := exists_coordinate_measure_factor μ (ν.prod volume) e
  refine ⟨(κ : ℝ) * (ν B).toReal * sublevelConstant a c,
    mul_nonneg (mul_nonneg κ.2 ENNReal.toReal_nonneg) (sublevelConstant_pos ha hc).le, ?_⟩
  intro f hf hsmooth hfloor t ht
  let T := {p ∈ B ×ˢ Icc lo hi | |f (e.symm p)| ≤ t}
  have hset : {x ∈ e ⁻¹' (B ×ˢ Icc lo hi) | |f x| ≤ t} = e ⁻¹' T := by ext x; simp [T]
  have hpoint (y : Y) (hy : y ∈ B) (z : ℝ) (hz : z ∈ Icc lo hi) :
      e.symm (y, z) ∈ e ⁻¹' (B ×ˢ Icc lo hi) := by simpa using And.intro hy hz
  have hbox : (ν.prod volume) T ≤ ν B * ENNReal.ofReal (sublevelConstant a c * t ^ ((a : ℝ)⁻¹)) := by
    apply box_sublevel_volume_le_of_section_le ν hB (f := fun p => f (e.symm p))
      (hf.comp e.symm.continuous.measurable)
    intro y hy
    change volume (intervalSublevel (fun u => f (e.symm (y, u))) lo hi t) ≤ _
    apply volume_intervalSublevel_le_constant_mul_rpow ha hc ht
    · intro z hz
      exact (hsmooth _ (hpoint y hy z hz)).fun_comp z (by fun_prop)
    · intro z hz
      have h := hfloor _ (hpoint y hy z hz)
      rwa [← hd, coordinate_affine_line_jet] at h
  rw [hset, hκ]
  apply (mul_le_mul_right hbox (κ : ℝ≥0∞)).trans_eq
  simp only [mul_assoc, ENNReal.ofReal_mul (show 0 ≤ (κ : ℝ) from κ.2),
    ENNReal.ofReal_mul (show 0 ≤ (ν B).toReal from ENNReal.toReal_nonneg),
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hfin]

variable [FiniteDimensional ℝ E]

/-- A joint floor around one parameter and angular mark gives one angular
neighborhood and one constant for all tested parameters in the chosen
parameter neighborhood. Measurability is needed only for tested slices. -/
theorem exists_parametric_local_sublevel_estimate_on
    (μ : Measure E) [IsAddHaarMeasure μ] (Q : Set P) {f : P → E → ℝ}
    (hf : ∀ q ∈ Q, Measurable (f q)) {d : E} (hd : d ≠ 0) {a : ℕ} (ha : 0 < a)
    {c : ℝ} (hc : 0 < c) {q₀ : P} {x₀ : E}
    (hsmooth : ∀ᶠ w : P × E in 𝓝 (q₀, x₀), ContDiffAt ℝ a (f w.1) w.2)
    (hfloor : ∀ᶠ w : P × E in 𝓝 (q₀, x₀),
      c ≤ |iteratedDeriv a (fun s : ℝ => f w.1 (w.2 + s • d)) 0|) :
    ∃ (V : Set P) (S : Set E) (C : ℝ), V ∈ 𝓝 q₀ ∧ S ∈ 𝓝 x₀ ∧ IsCompact S ∧ 0 ≤ C ∧
      ∀ q ∈ V, q ∈ Q → ∀ t : ℝ, 0 < t →
        μ {x ∈ S | |f q x| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((a : ℝ)⁻¹)) := by
  obtain ⟨Y, e, he, _⟩ := exists_direction_coordinates hd
  obtain ⟨V, B, lo, hi, hV, hB, hnear, hsub⟩ :=
    exists_parametric_compact_box_in_nhds e (hsmooth.and hfloor)
  obtain ⟨C, hC, hbound⟩ := exists_uniform_directional_box_constant μ (addHaar : Measure Y)
    e he hB.measurableSet hB.measure_lt_top.ne lo hi ha hc
  refine ⟨V, e ⁻¹' (B ×ˢ Icc lo hi), C, hV, hnear,
    e.toHomeomorph.isCompact_preimage.mpr (hB.prod isCompact_Icc), hC, ?_⟩
  intro q hq hqQ t ht
  exact hbound (f q) (hf q hqQ) (fun x hx => (hsub (a := (q, x)) ⟨hq, hx⟩).1)
    (fun x hx => (hsub (a := (q, x)) ⟨hq, hx⟩).2) t ht.le

/-- Version for a family all of whose angular slices are measurable. -/
theorem exists_parametric_local_sublevel_estimate
    (μ : Measure E) [IsAddHaarMeasure μ] {f : P → E → ℝ}
    (hf : ∀ q, Measurable (f q)) {d : E} (hd : d ≠ 0) {a : ℕ} (ha : 0 < a)
    {c : ℝ} (hc : 0 < c) {q₀ : P} {x₀ : E}
    (hsmooth : ∀ᶠ w : P × E in 𝓝 (q₀, x₀), ContDiffAt ℝ a (f w.1) w.2)
    (hfloor : ∀ᶠ w : P × E in 𝓝 (q₀, x₀),
      c ≤ |iteratedDeriv a (fun s : ℝ => f w.1 (w.2 + s • d)) 0|) :
    ∃ (V : Set P) (S : Set E) (C : ℝ), V ∈ 𝓝 q₀ ∧ S ∈ 𝓝 x₀ ∧ IsCompact S ∧ 0 ≤ C ∧
      ∀ q ∈ V, ∀ t : ℝ, 0 < t →
        μ {x ∈ S | |f q x| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((a : ℝ)⁻¹)) := by
  simpa only [mem_univ, true_implies] using exists_parametric_local_sublevel_estimate_on
    μ univ (fun q _ => hf q) hd ha hc hsmooth hfloor

end CriticalEmbedding.NewBatch07.Sublevel
