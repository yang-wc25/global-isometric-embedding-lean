import CriticalEmbedding.NewBatch06.PhysicalGram

open Filter
open scoped Topology ComplexOrder
open CriticalEmbedding.NewBatch06

namespace CriticalEmbedding.ThirdBatch10

theorem hasDerivAt_physical_spectralRatio_of_column_jets
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X F : ℝ → Matrix ι (Fin 2) ℂ) (H : ℝ → Matrix ι ι ℂ)
    (t : ℝ) (X' F' : Matrix ι (Fin 2) ℂ)
    (hX : ∀ i j, HasDerivAt (fun s => X s i j) (X' i j) t)
    (hF : ∀ i j, HasDerivAt (fun s => F s i j) (F' i j) t)
    (hphase : ∀ᶠ s in 𝓝 t, (H s).transpose = H s ∧ H s * X s = F s ∧
      (phaseImaginaryWeight (H s)).PosSemidef)
    (hd : 0 < (phaseRowGram (X t) (F t)).det.re) :
    let T := phaseRowGram (X t) (F t)
    let D := phaseRowGram X' (F t) + phaseRowGram (X t) F'
    let b := (T 0 1).im
    let d := T.det.re
    let b' := (D 0 1).im
    let d' := (D 0 0 * T 1 1 + T 0 0 * D 1 1 -
      D 0 1 * T 1 0 - T 0 1 * D 1 0).re
    let Z := fun s => sqrtWeightedColumns (phaseImaginaryWeight (H s)) (X s)
    HasDerivAt (fun s => spectralRatio (gramCross (Z s)) (gramDet (Z s)))
      (spectralRatio b d * (2 * d * b' - b * d') / (d * Real.sqrt (b ^ 2 + d))) t := by
  classical
  intro T D b d b' d' Z
  let gram (s : ℝ) := phaseRowGram (X s) (F s)
  let cross (s : ℝ) := (gram s 0 1).im
  let det (s : ℝ) := (gram s).det.re
  have hstar {z : ℝ → ℂ} {v : ℂ} (hz : HasDerivAt z v t) :
      HasDerivAt (fun s => star (z s)) (star v) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hz
  have hpair (A B : ℝ → Matrix ι (Fin 2) ℂ) (A₁ B₁ : Matrix ι (Fin 2) ℂ)
      (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A₁ i j) t)
      (hB : ∀ i j, HasDerivAt (fun s => B s i j) (B₁ i j) t)
      (i j : Fin 2) :
      HasDerivAt (fun s => ((A s).conjTranspose * B s) i j)
        ((A₁.conjTranspose * B t + (A t).conjTranspose * B₁) i j) t := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      ← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro r _
    exact (hstar (hA r i)).mul (hB r j)
  have hentry (i j : Fin 2) :
      HasDerivAt (fun s => gram s i j) (D i j) t := by
    have hfun (s : ℝ) : gram s i j = ((2 * Complex.I)⁻¹) *
        (((X s).conjTranspose * F s) i j - ((F s).conjTranspose * X s) i j) := by
      simp only [gram, phaseRowGram, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    simp only [hfun]
    have hleft := hpair X F X' F' hX hF i j
    have hright := hpair F X F' X' hF hX i j
    apply (HasDerivAt.const_mul ((2 * Complex.I)⁻¹) (hleft.sub hright)).congr_deriv
    simp only [D, phaseRowGram, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    ring
  have hcross : HasDerivAt cross b' t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hentry 0 1)
  have hdetC : HasDerivAt (fun s => (gram s).det)
      (D 0 0 * T 1 1 + T 0 0 * D 1 1 - (D 0 1 * T 1 0 + T 0 1 * D 1 0)) t := by
    simp only [Matrix.det_fin_two]
    exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  have hdet : HasDerivAt det d' t := by
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdetC).congr_deriv
    change (D 0 0 * T 1 1 + T 0 0 * D 1 1 - (D 0 1 * T 1 0 + T 0 1 * D 1 0)).re =
      (D 0 0 * T 1 1 + T 0 0 * D 1 1 - D 0 1 * T 1 0 - T 0 1 * D 1 0).re
    exact congrArg Complex.re (by ring)
  have hd₀ : 0 < d := hd
  have harg : 0 < b ^ 2 + d := add_pos_of_nonneg_of_pos (sq_nonneg b) hd₀
  let q := Real.sqrt (b ^ 2 + d)
  have hq : 0 < q := Real.sqrt_pos.mpr harg
  have hq_sq : q ^ 2 = b ^ 2 + d := Real.sq_sqrt harg.le
  have hrad : HasDerivAt (fun s => cross s ^ 2 + det s) (2 * b * b' + d') t := by
    apply ((hcross.pow 2).add hdet).congr_deriv
    change (2 : ℝ) * b ^ (2 - 1 : ℕ) * b' + d' = _
    norm_num
  let nval (s : ℝ) := cross s + Real.sqrt (cross s ^ 2 + det s)
  have hnum : HasDerivAt nval (b' + (2 * b * b' + d') / (2 * q)) t :=
    hcross.add (hrad.sqrt harg.ne')
  have hnum_sq : HasDerivAt (fun s => nval s ^ 2)
      (2 * (b + q) * (b' + (2 * b * b' + d') / (2 * q))) t := by
    apply (hnum.pow 2).congr_deriv
    change (2 : ℝ) * (b + q) ^ (2 - 1 : ℕ) * _ = _
    norm_num
  have hsquare {x e : ℝ} (he : 0 < e) :
      spectralRatio x e = (x + Real.sqrt (x ^ 2 + e)) ^ 2 / e := by
    rw [spectralRatio_eq_square he, div_pow, Real.sq_sqrt he.le]
  have hcenter : spectralRatio b d = (b + q) ^ 2 / d := hsquare hd₀
  have hmodel : HasDerivAt (fun s => nval s ^ 2 / det s)
      (spectralRatio b d * (2 * d * b' - b * d') / (d * q)) t := by
    apply (hnum_sq.fun_div hdet hd₀.ne').congr_deriv
    change (2 * (b + q) * (b' + (2 * b * b' + d') / (2 * q)) * d -
        (b + q) ^ 2 * d') / d ^ 2 =
      spectralRatio b d * (2 * d * b' - b * d') / (d * q)
    rw [hcenter]
    field_simp [hd₀.ne', hq.ne']
    rw [show d = q ^ 2 - b ^ 2 by linarith only [hq_sq]]
    ring
  apply hmodel.congr_of_eventuallyEq
  have hdnear : ∀ᶠ s in 𝓝 t, 0 < det s :=
    hdet.continuousAt.eventually (lt_mem_nhds hd₀)
  filter_upwards [hphase, hdnear] with s hs hds
  have hg : twoColumnGram (Z s) = gram s :=
    sqrtWeightedColumns_gram_eq_phaseRowGram (H s) (X s) (F s) hs.1 hs.2.1 hs.2.2
  change spectralRatio ((twoColumnGram (Z s)) 0 1).im (twoColumnGram (Z s)).det.re =
    nval s ^ 2 / det s
  rw [hg]
  exact hsquare hds

end CriticalEmbedding.ThirdBatch10
