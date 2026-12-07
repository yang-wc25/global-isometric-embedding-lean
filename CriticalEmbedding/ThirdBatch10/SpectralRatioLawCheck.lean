import CriticalEmbedding.NewBatch06.PhysicalGram
import CriticalEmbedding.ThirdBatch10.SubmersionSlicing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

open MeasureTheory Set
open scoped ComplexOrder ENNReal
open CriticalEmbedding.NewBatch06

namespace CriticalEmbedding.ThirdBatch10

theorem map_physical_spectralRatio_restrict_prod_Icc_le {Y : Type*} {ι : Type*} [MeasurableSpace Y] [Fintype ι] [DecidableEq ι]
    (μ : Measure Y) {B : Set Y} (hB : MeasurableSet B) {lo hi c : ℝ} (hc : 0 < c)
    (X F : Y × ℝ → Matrix ι (Fin 2) ℂ) (H : Y × ℝ → Matrix ι ι ℂ)
    (hX : ∀ i j, Measurable (fun z => X z i j))
    (hF : ∀ i j, Measurable (fun z => F z i j))
    (hfloor : ∀ y ∈ B, ∀ t ∈ Icc lo hi, c ≤ |deriv (fun s : ℝ =>
      let T := phaseRowGram (X (y, s)) (F (y, s))
      spectralRatio (T 0 1).im T.det.re) t|) :
    let σ := (μ.prod volume).restrict (B ×ˢ Icc lo hi)
    let Z := fun z => sqrtWeightedColumns (phaseImaginaryWeight (H z)) (X z)
    let r := fun z => spectralRatio (gramCross (Z z)) (gramDet (Z z))
    (∀ᵐ z ∂σ, (H z).transpose = H z ∧ H z * X z = F z ∧
      (phaseImaginaryWeight (H z)).PosSemidef) →
      AEMeasurable r σ ∧ σ.map r ≤ (μ B * (ENNReal.ofReal c)⁻¹) • volume := by
  classical
  intro σ Z r hphase
  let T (z : Y × ℝ) := phaseRowGram (X z) (F z)
  let b (z : Y × ℝ) := (T z 0 1).im
  let d (z : Y × ℝ) := (T z).det.re
  let raw (z : Y × ℝ) := spectralRatio (b z) (d z)
  have hprod (A C : Y × ℝ → Matrix ι (Fin 2) ℂ)
      (hA : ∀ i j, Measurable (fun z => A z i j))
      (hC : ∀ i j, Measurable (fun z => C z i j)) (i j : Fin 2) :
      Measurable (fun z => ((A z).conjTranspose * C z) i j) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    exact Finset.measurable_fun_sum Finset.univ fun k _ =>
      (Complex.continuous_conj.measurable.comp (hA k i)).fun_mul (hC k j)
  have hentry (i j : Fin 2) : Measurable (fun z => T z i j) := by
    simpa only [T, phaseRowGram, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using
      ((hprod X F hX hF i j).fun_sub (hprod F X hF hX i j)).const_mul ((2 * Complex.I)⁻¹)
  have hdet : Measurable (fun z => (T z).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hentry 0 0).fun_mul (hentry 1 1)).fun_sub ((hentry 0 1).fun_mul (hentry 1 0))
  have hb : Measurable b := Complex.continuous_im.measurable.comp (hentry 0 1)
  have hd : Measurable d := Complex.continuous_re.measurable.comp hdet
  have hraw : Measurable raw := by
    have hq : Measurable (fun z => Real.sqrt (b z ^ 2 + d z)) :=
      Real.continuous_sqrt.measurable.comp ((hb.pow_const (2 : ℕ)).fun_add hd)
    have hplus : Measurable (fun z => spectralPlus (b z) (d z)) := (hb.fun_add hq).const_mul 2
    have hminus : Measurable (fun z => spectralMinus (b z) (d z)) := (hb.fun_sub hq).const_mul 2
    have habs : Measurable (fun z => |spectralMinus (b z) (d z)|) := by
      simpa only [Function.comp_def, Real.norm_eq_abs] using
        (continuous_norm : Continuous (fun x : ℝ => ‖x‖)).measurable.comp hminus
    exact hplus.fun_div habs
  have hbound : σ.map raw ≤ (μ B * (ENNReal.ofReal c)⁻¹) • volume :=
    map_restrict_prod_Icc_le_of_abs_deriv_ge μ hB hc hraw hfloor
  have heq : r =ᵐ[σ] raw := by
    apply hphase.mono
    intro z hz
    have hgram : twoColumnGram (Z z) = T z :=
      sqrtWeightedColumns_gram_eq_phaseRowGram (H z) (X z) (F z) hz.1 hz.2.1 hz.2.2
    change spectralRatio (twoColumnGram (Z z) 0 1).im (twoColumnGram (Z z)).det.re =
      spectralRatio (T z 0 1).im (T z).det.re
    rw [hgram]
  exact ⟨hraw.aemeasurable.congr heq.symm, (Measure.map_congr heq).le.trans hbound⟩

end CriticalEmbedding.ThirdBatch10
