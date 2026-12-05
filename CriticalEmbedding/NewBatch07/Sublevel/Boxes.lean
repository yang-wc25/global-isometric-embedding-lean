import CriticalEmbedding.NewBatch07.Sublevel.Sublevel
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Integrating sectional sublevel estimates

The transverse directions carry a measure `μ`; the distinguished direction
carries Lebesgue measure on the real line. TeX 1963 integrates the bound on
each section over the transverse base of a product box.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open MeasureTheory Set
open scoped ENNReal

/-- Tonelli's theorem turns a uniform bound on measurable-set sections into
a product-measure estimate. The support condition concerns only the first
coordinate, and the base may have infinite measure. -/
theorem prod_measure_le_of_section_le {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (μ : Measure Y) (ν : Measure X) [SFinite ν] {B : Set Y} {S : Set (Y × X)}
    {D : ℝ≥0∞} (hS : MeasurableSet S) (hsupp : ∀ p ∈ S, p.1 ∈ B)
    (hsec : ∀ y ∈ B, ν (Prod.mk y ⁻¹' S) ≤ D) :
    (μ.prod ν) S ≤ μ B * D := by
  classical
  rw [Measure.prod_apply hS]
  calc
    (∫⁻ y, ν (Prod.mk y ⁻¹' S) ∂μ) ≤ ∫⁻ y, B.indicator (fun _ => D) y ∂μ := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ B
      · simpa only [indicator_of_mem hy] using hsec y hy
      · have hempty : Prod.mk y ⁻¹' S = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hy (hsupp (y, x) hx))
        simp [hempty, hy]
    _ ≤ D * μ B := lintegral_indicator_const_le B D
    _ = μ B * D := mul_comm _ _

/-- Integrate a one-dimensional bound for the actual sections of a jointly
measurable function on `B × [lo, hi]`. -/
theorem box_sublevel_volume_le_of_section_le {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) {B : Set Y} (hB : MeasurableSet B) {lo hi t : ℝ}
    {f : Y × ℝ → ℝ} (hf : Measurable f) {D : ℝ≥0∞}
    (hsec : ∀ y ∈ B, volume {x ∈ Icc lo hi | |f (y, x)| ≤ t} ≤ D) :
    (μ.prod volume) {p ∈ B ×ˢ Icc lo hi | |f p| ≤ t} ≤ μ B * D := by
  apply prod_measure_le_of_section_le μ volume
  · exact (hB.prod measurableSet_Icc).inter
      ((continuous_abs.measurable.comp hf) measurableSet_Iic)
  · exact fun _ hp => hp.1.1
  · intro y hy
    have hfiber :
        Prod.mk y ⁻¹' {p ∈ B ×ˢ Icc lo hi | |f p| ≤ t} =
          {x ∈ Icc lo hi | |f (y, x)| ≤ t} := by
      ext x
      simp [hy]
    rw [hfiber]
    exact hsec y hy

/-- Integrating the genuine one-dimensional derivative-floor estimate gives
the same exponent on the product box. Both the values and the derivatives
come from the section `fun x => f (y, x)` at the same transverse coordinate. -/
theorem box_sublevel_volume_le_rpow {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) {B : Set Y} (hB : MeasurableSet B) {lo hi c t : ℝ}
    {f : Y × ℝ → ℝ} (hf : Measurable f) {a : ℕ} (ha : 0 < a)
    (hc : 0 < c) (ht : 0 < t)
    (hsmooth : ∀ y ∈ B, ∀ x ∈ Icc lo hi, ContDiffAt ℝ a (fun u => f (y, u)) x)
    (hfloor : ∀ y ∈ B, ∀ x ∈ Icc lo hi, c ≤ |iteratedDeriv a (fun u => f (y, u)) x|) :
    (μ.prod volume) {p ∈ B ×ˢ Icc lo hi | |f p| ≤ t} ≤ μ B * ENNReal.ofReal
      (2 * (a : ℝ) * (2 * (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) * t / c) ^ ((a : ℝ)⁻¹)) := by
  apply box_sublevel_volume_le_of_section_le μ hB hf
  intro y hy
  exact volume_intervalSublevel_le_rpow ha hc ht (hsmooth y hy) (hfloor y hy)

/-- A box of finite transverse measure has a real constant that works
simultaneously for every positive threshold. This is the form used for
finite collections of boxes of differing orders. -/
theorem exists_box_sublevel_constant {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) {B : Set Y} (hB : MeasurableSet B) (hfin : μ B ≠ ⊤)
    {lo hi c : ℝ} {f : Y × ℝ → ℝ} (hf : Measurable f) {a : ℕ} (ha : 0 < a)
    (hc : 0 < c)
    (hsmooth : ∀ y ∈ B, ∀ x ∈ Icc lo hi, ContDiffAt ℝ a (fun u => f (y, u)) x)
    (hfloor : ∀ y ∈ B, ∀ x ∈ Icc lo hi, c ≤ |iteratedDeriv a (fun u => f (y, u)) x|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      (μ.prod volume) {p ∈ B ×ˢ Icc lo hi | |f p| ≤ t} ≤
        ENNReal.ofReal (C * t ^ ((a : ℝ)⁻¹)) := by
  let k : ℝ := 2 * (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) / c
  have hk : 0 ≤ k := by dsimp [k]; positivity
  refine ⟨(μ B).toReal * (2 * (a : ℝ) * k ^ ((a : ℝ)⁻¹)), by positivity, ?_⟩
  intro t ht
  apply (box_sublevel_volume_le_rpow μ hB hf ha hc ht hsmooth hfloor).trans_eq
  have hscale : 2 * (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) * t / c = k * t := by
    dsimp [k]
    ring
  rw [hscale, Real.mul_rpow hk ht.le, mul_assoc (μ B).toReal,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
  simp only [mul_assoc]

end CriticalEmbedding.NewBatch07.Sublevel
