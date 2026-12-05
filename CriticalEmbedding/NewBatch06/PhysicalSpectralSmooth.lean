import CriticalEmbedding.NewBatch06.PhysicalGram
import CriticalEmbedding.NewBatch06.SpectralRatioSmooth
import Mathlib.Analysis.Matrix.Normed

/-! Regularity of the actual signed spectral values follows from the
physical Gram germ; no regularity of the matrix square root is assumed. -/

noncomputable section
open Filter
open scoped Topology ContDiff ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem contDiffAt_phaseRowGram
    {X F : E → Matrix ι (Fin 2) ℂ} {x : E} {n : ℕ∞ω}
    (hX : ContDiffAt ℝ n X x) (hF : ContDiffAt ℝ n F x) :
    ContDiffAt ℝ n (fun y => phaseRowGram (X y) (F y)) x := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have hleft : ContDiffAt ℝ n (fun y => ∑ k, conj (X y k i) * F y k j) x := by
    apply ContDiffAt.sum
    intro k _
    exact (Complex.conjCLE.contDiff.contDiffAt.comp x
      (contDiffAt_pi.mp (contDiffAt_pi.mp hX k) i)).mul
      (contDiffAt_pi.mp (contDiffAt_pi.mp hF k) j)
  have hright : ContDiffAt ℝ n (fun y => ∑ k, conj (F y k i) * X y k j) x := by
    apply ContDiffAt.sum
    intro k _
    exact (Complex.conjCLE.contDiff.contDiffAt.comp x
      (contDiffAt_pi.mp (contDiffAt_pi.mp hF k) i)).mul
      (contDiffAt_pi.mp (contDiffAt_pi.mp hX k) j)
  simpa only [phaseRowGram, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, smul_eq_mul] using
    (contDiffAt_const : ContDiffAt ℝ n
      (fun _ : E => ((2 * Complex.I)⁻¹)) x).mul (hleft.sub hright)

/-- The actual positive/negative branch formulas and their ratio inherit
arbitrary real C^n regularity from the same physical columns. H and its CFC
square root are allowed to have no regularity away from the graph equations. -/
theorem contDiffAt_physical_signed_spectrum_and_ratio
    (X F : E → Matrix ι (Fin 2) ℂ) (H : E → Matrix ι ι ℂ) (x : E) {n : ℕ∞ω}
    (hX : ContDiffAt ℝ n X x) (hF : ContDiffAt ℝ n F x)
    (hphase : ∀ᶠ y in 𝓝 x, (H y).transpose = H y ∧ H y * X y = F y ∧
      (phaseImaginaryWeight (H y)).PosSemidef)
    (hdet : 0 < (phaseRowGram (X x) (F x)).det.re) :
    let Z := fun y => sqrtWeightedColumns (phaseImaginaryWeight (H y)) (X y)
    ContDiffAt ℝ n (fun y => spectralPlus (gramCross (Z y)) (gramDet (Z y))) x ∧
      ContDiffAt ℝ n (fun y => spectralMinus (gramCross (Z y)) (gramDet (Z y))) x ∧
      ContDiffAt ℝ n (fun y => spectralPlus (gramCross (Z y)) (gramDet (Z y)) /
        |spectralMinus (gramCross (Z y)) (gramDet (Z y))|) x := by
  let T := fun y => phaseRowGram (X y) (F y)
  let a := fun y => (T y 0 1).im
  let d := fun y => (T y).det.re
  let Z := fun y => sqrtWeightedColumns (phaseImaginaryWeight (H y)) (X y)
  have hT : ContDiffAt ℝ n T x := contDiffAt_phaseRowGram hX hF
  have hij (i j : Fin 2) : ContDiffAt ℝ n (fun y => T y i j) x :=
    contDiffAt_pi.mp (contDiffAt_pi.mp hT i) j
  have ha : ContDiffAt ℝ n a x :=
    Complex.imCLM.contDiff.contDiffAt.comp x (hij 0 1)
  have hdc : ContDiffAt ℝ n (fun y => (T y).det) x := by
    simpa only [Matrix.det_fin_two] using ((hij 0 0).mul (hij 1 1)).sub
      ((hij 0 1).mul (hij 1 0))
  have hd : ContDiffAt ℝ n d x := Complex.reCLM.contDiff.contDiffAt.comp x hdc
  have hd₀ : 0 < d x := hdet
  have hrad : a x ^ 2 + d x ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hd₀)
  have hsq := ((ha.pow 2).add hd).sqrt hrad
  have hp : ContDiffAt ℝ n (fun y => spectralPlus (a y) (d y)) x := by
    simpa only [spectralPlus] using
      (contDiffAt_const : ContDiffAt ℝ n (fun _ : E => (2 : ℝ)) x).mul (ha.add hsq)
  have hm : ContDiffAt ℝ n (fun y => spectralMinus (a y) (d y)) x := by
    simpa only [spectralMinus] using
      (contDiffAt_const : ContDiffAt ℝ n (fun _ : E => (2 : ℝ)) x).mul (ha.sub hsq)
  have hr := contDiffAt_spectralRatio ha hd hd₀
  have hgram : ∀ᶠ y in 𝓝 x, twoColumnGram (Z y) = T y :=
    hphase.mono fun y hy =>
      sqrtWeightedColumns_gram_eq_phaseRowGram (H y) (X y) (F y) hy.1 hy.2.1 hy.2.2
  have hvars : ∀ᶠ y in 𝓝 x, gramCross (Z y) = a y ∧ gramDet (Z y) = d y := by
    filter_upwards [hgram] with y hy
    exact ⟨congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 1).im) hy,
      congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det.re) hy⟩
  have heq (φ : ℝ → ℝ → ℝ) :
      (fun y => φ (gramCross (Z y)) (gramDet (Z y))) =ᶠ[𝓝 x]
        (fun y => φ (a y) (d y)) :=
    hvars.mono fun _ hy => congrArg₂ φ hy.1 hy.2
  exact ⟨hp.congr_of_eventuallyEq (heq spectralPlus),
    hm.congr_of_eventuallyEq (heq spectralMinus), hr.congr_of_eventuallyEq (heq spectralRatio)⟩

end CriticalEmbedding.NewBatch06
