import CriticalEmbedding.NewBatch07.Sublevel.Boxes
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Density of a scalar image from a nonvanishing slice derivative

A bound for the derivative on a whole real interval controls the multiplicity of
the scalar coordinate. Integrating its one-dimensional change-of-variables
estimate retains the measure of the transverse base.
-/

namespace CriticalEmbedding.ThirdBatch10

open MeasureTheory Set
open scoped ENNReal

private theorem volume_slice_preimage_le
    {lo hi c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (hg : Measurable g)
    (hfloor : ∀ t ∈ Icc lo hi, c ≤ |deriv g t|)
    {T : Set ℝ} (hT : MeasurableSet T) :
    volume (g ⁻¹' T ∩ Icc lo hi) ≤ (ENNReal.ofReal c)⁻¹ * volume T := by
  have hdiff (t : ℝ) (ht : t ∈ Icc lo hi) : DifferentiableAt ℝ g t :=
    differentiableAt_of_deriv_ne_zero fun hz => by
      have := hfloor t ht
      rw [hz, abs_zero] at this
      exact (not_le_of_gt hc) this
  have hne {x y : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) (hxy : x < y) :
      g x ≠ g y := by
    intro heq
    have hsub : Icc x y ⊆ Icc lo hi :=
      fun _ hz => ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    have hcont : ContinuousOn g (Icc x y) :=
      fun z hz => (hdiff z (hsub hz)).continuousAt.continuousWithinAt
    have hd : DifferentiableOn ℝ g (Ioo x y) :=
      fun z hz => (hdiff z (hsub ⟨hz.1.le, hz.2.le⟩)).differentiableWithinAt
    obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope g hxy hcont hd
    have hz' : deriv g z = 0 := by simpa only [heq, sub_self, zero_div] using hslope
    have hle := hfloor z (hsub ⟨hz.1.le, hz.2.le⟩)
    rw [hz', abs_zero] at hle
    exact (not_le_of_gt hc) hle
  have hinj : InjOn g (Icc lo hi) := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with h | h | h
    · exact (hne hx hy h hxy).elim
    · exact h
    · exact (hne hy hx h hxy.symm).elim
  let S := g ⁻¹' T ∩ Icc lo hi
  have hS : MeasurableSet S := (hg hT).inter measurableSet_Icc
  have hSI : S ⊆ Icc lo hi := fun _ hx => hx.2
  have himg : g '' S ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1
  have harea : volume (g '' S) = ∫⁻ x in S, ENNReal.ofReal |deriv g x| := by
    simpa only [setLIntegral_const, one_mul, mul_one] using
      (lintegral_image_eq_lintegral_abs_deriv_mul (f := g) (f' := deriv g) hS
        (fun x hx => (hdiff x (hSI hx)).hasDerivAt.hasDerivWithinAt)
        (hinj.mono hSI) (fun _ => 1))
  have hbound : ENNReal.ofReal c * volume S ≤ volume T := calc
    ENNReal.ofReal c * volume S = ∫⁻ _ in S, ENNReal.ofReal c := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in S, ENNReal.ofReal |deriv g x| :=
      setLIntegral_mono' hS fun x hx => ENNReal.ofReal_le_ofReal (hfloor x (hSI hx))
    _ = volume (g '' S) := harea.symm
    _ ≤ volume T := measure_mono himg
  calc
    volume S = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * volume S) :=
      (ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).symm
    _ ≤ (ENNReal.ofReal c)⁻¹ * volume T := mul_le_mul_of_nonneg_left hbound zero_le

/-- A scalar coordinate with a derivative bounded away from zero along each whole
interval pushes product measure to a measure dominated by the transverse mass
times the reciprocal derivative bound. -/
theorem map_restrict_prod_Icc_le_of_abs_deriv_ge
    {Y : Type*} [MeasurableSpace Y] (μ : MeasureTheory.Measure Y)
    {B : Set Y} (hB : MeasurableSet B) {lo hi c : ℝ} (hc : 0 < c)
    {f : Y × ℝ → ℝ} (hf : Measurable f)
    (hfloor : ∀ y ∈ B, ∀ t ∈ Set.Icc lo hi,
      c ≤ |deriv (fun u : ℝ => f (y, u)) t|) :
    MeasureTheory.Measure.map f
        ((μ.prod MeasureTheory.volume).restrict (B ×ˢ Set.Icc lo hi)) ≤
      (μ B * (ENNReal.ofReal c)⁻¹) • MeasureTheory.volume := by
  apply Measure.le_iff.mpr
  intro T hT
  rw [Measure.map_apply hf hT, Measure.restrict_apply (hf hT), Measure.smul_apply, smul_eq_mul,
    mul_assoc]
  apply CriticalEmbedding.NewBatch07.Sublevel.prod_measure_le_of_section_le μ volume
  · exact (hf hT).inter (hB.prod measurableSet_Icc)
  · exact fun _ hp => hp.2.1
  · intro y hy
    have hsection : Prod.mk y ⁻¹' (f ⁻¹' T ∩ (B ×ˢ Icc lo hi)) =
        (fun u : ℝ => f (y, u)) ⁻¹' T ∩ Icc lo hi := by
      ext u
      simp [hy]
    rw [hsection]
    exact volume_slice_preimage_le hc (hf.comp measurable_prodMk_left) (hfloor y hy) hT

end CriticalEmbedding.ThirdBatch10
