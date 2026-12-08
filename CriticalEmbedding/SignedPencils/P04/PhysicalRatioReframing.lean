import CriticalEmbedding.SignedPencils.P04.AmbientOrdinaryPhase

/-! # The intrinsic frequency ratio of a compatible physical two-plane

Changing an oriented real left basis and scaling the complex right root
multiply both signed speeds by one positive scalar. This includes a change
of the positive symmetric Hessian completing the same physical graph.
-/

noncomputable section
open Filter Topology CriticalEmbedding.NewBatch06
open scoped Matrix ComplexOrder ComplexConjugate

namespace CriticalEmbedding.SignedPencils.P04

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two signed speeds have the same weight under a positive rescaling. -/
theorem spectral_branches_pos_scale (k a d : ℝ) (hk : 0 < k) :
    spectralPlus (k*a) (k^2*d) = k*spectralPlus a d ∧
    spectralMinus (k*a) (k^2*d) = k*spectralMinus a d ∧
    spectralRatio (k*a) (k^2*d) = spectralRatio a d := by
  have hs : Real.sqrt ((k*a)^2+k^2*d) = k*Real.sqrt (a^2+d) := by
    rw [show (k*a)^2+k^2*d = k^2*(a^2+d) by ring,Real.sqrt_mul (sq_nonneg k),Real.sqrt_sq hk.le]
  have hp : spectralPlus (k*a) (k^2*d) = k*spectralPlus a d := by unfold spectralPlus; rw [hs]; ring
  have hm : spectralMinus (k*a) (k^2*d) = k*spectralMinus a d := by unfold spectralMinus; rw [hs]; ring
  refine ⟨hp,hm,?_⟩
  rw [spectralRatio,spectralRatio,hp,hm,abs_mul,abs_of_pos hk,mul_div_mul_left _ _ hk.ne']

/-- The physical Hermitian contraction is sesquilinear in the single complex
right root and congruent in the two real left coordinates. -/
theorem phaseRowGram_change_basis (X F : Matrix ι (Fin 2) ℂ) (c : ℂ) (L : Matrix (Fin 2) (Fin 2) ℂ) :
    phaseRowGram ((c • X)*L) ((c • F)*L) =
      (Complex.normSq c : ℂ) • (Lᴴ * phaseRowGram X F * L) := by
  have hc : star c * c = ((Complex.normSq c : ℝ):ℂ) := by
    apply Complex.ext <;> simp [Complex.normSq_apply,Complex.star_def,Complex.mul_re,Complex.mul_im] <;> ring
  have hr (A B : Matrix ι (Fin 2) ℂ) : phaseRowGram (A*L) (B*L) = Lᴴ * phaseRowGram A B * L := by
    simp only [phaseRowGram,Matrix.conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_sub,
      Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  have hs : phaseRowGram (c • X) (c • F) = (Complex.normSq c : ℂ) • phaseRowGram X F := by
    simp only [phaseRowGram,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hc,
      ← smul_sub,smul_smul]
    congr 1
    linear_combination (Complex.I⁻¹ * (1 / 2 : ℂ)) * hc
  rw [hr,hs,Matrix.mul_smul,Matrix.smul_mul]

/-- For a Hermitian two-by-two matrix, its imaginary off-diagonal entry
transforms by the oriented real area of the left coordinate change. -/
theorem imaginary_cross_real_congruence (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian)
    (L : Matrix (Fin 2) (Fin 2) ℝ) :
    (((L.map Complex.ofRealHom)ᴴ * A * L.map Complex.ofRealHom) 0 1).im = L.det * (A 0 1).im := by
  have he (i j : Fin 2) : conj (A j i) = A i j := congrFun (congrFun hA.eq i) j
  have hd (i : Fin 2) : (A i i).im = 0 := by
    have h := congrArg Complex.im (he i i)
    rw [Complex.conj_im] at h
    linarith
  have hoff : (A 1 0).im = -(A 0 1).im := by
    simpa only [Complex.conj_im] using (congrArg Complex.im (he 1 0)).symm
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.map_apply,
    Complex.ofRealHom_eq_coe,Complex.star_def,Complex.conj_ofReal,Complex.add_im,Complex.mul_im,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hd,hoff,Matrix.det_fin_two]
  ring

/-- The physical determinant and the imaginary cross reading have respective
weights two and one. The same formula works before any Hessian is chosen. -/
theorem gram_invariants_real_reframing (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian)
    (L : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    let M := L.map Complex.ofRealHom
    let B := (t:ℂ) • (Mᴴ*A*M)
    (B 0 1).im = (t*L.det)*(A 0 1).im ∧ B.det.re = (t*L.det)^2*A.det.re := by
  let M := L.map Complex.ofRealHom
  have hd : M.det = (L.det:ℂ) := by simp [M,Matrix.det_fin_two]
  have hcon : Mᴴ.det = (L.det:ℂ) := by
    rw [Matrix.det_conjTranspose, hd]
    exact Complex.conj_ofReal _
  constructor
  · change (((t:ℂ) * ((Mᴴ*A*M) 0 1))).im = _
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,imaginary_cross_real_congruence A hA L]
    ring
  · change (((t:ℂ) • (Mᴴ*A*M)).det).re = _
    rw [Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,hd,hcon]
    simp only [Fintype.card_fin,smul_eq_mul,← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,zero_add]
    ring

/-- Two interpolating Hessians on frames of the same cone line have the
same true ratio whenever the real left two-plane keeps its orientation.
The positive and negative speeds each acquire the displayed common weight. -/
theorem weighted_physical_spectrum_reframing (X F : Matrix ι (Fin 2) ℂ) (H H' : Matrix ι ι ℂ)
    (hs : H.transpose = H) (hf : H*X=F) (hp : (phaseImaginaryWeight H).PosDef)
    (c : ℂ) (hc : c ≠ 0) (L : Matrix (Fin 2) (Fin 2) ℝ) (hL : 0 < L.det)
    (hs' : H'.transpose = H')
    (hf' : H' * ((c • X)*L.map Complex.ofRealHom) = (c • F)*L.map Complex.ofRealHom)
    (hp' : (phaseImaginaryWeight H').PosDef) :
    let Z := sqrtWeightedColumns (phaseImaginaryWeight H) X
    let Z' := sqrtWeightedColumns (phaseImaginaryWeight H') ((c • X)*L.map Complex.ofRealHom)
    let k := Complex.normSq c * L.det
    0 < k ∧ spectralPlus (gramCross Z') (gramDet Z') = k*spectralPlus (gramCross Z) (gramDet Z) ∧
      spectralMinus (gramCross Z') (gramDet Z') = k*spectralMinus (gramCross Z) (gramDet Z) ∧
      spectralRatio (gramCross Z') (gramDet Z') = spectralRatio (gramCross Z) (gramDet Z) := by
  let Z := sqrtWeightedColumns (phaseImaginaryWeight H) X
  let Z' := sqrtWeightedColumns (phaseImaginaryWeight H') ((c • X)*L.map Complex.ofRealHom)
  let A := phaseRowGram X F
  let k := Complex.normSq c * L.det
  have hG : twoColumnGram Z = A := sqrtWeightedColumns_gram_eq_phaseRowGram H X F hs hf hp.posSemidef
  have hG' := sqrtWeightedColumns_gram_eq_phaseRowGram H' _ _ hs' hf' hp'.posSemidef
  rw [phaseRowGram_change_basis] at hG'
  have hA : A.IsHermitian := by
    rw [← hG]
    exact Matrix.isHermitian_conjTranspose_mul_self Z
  have hpair := gram_invariants_real_reframing A hA L (Complex.normSq c)
  have hx : gramCross Z' = k * gramCross Z := by
    change ((twoColumnGram Z') 0 1).im = k*((twoColumnGram Z) 0 1).im
    rw [hG',hG]
    exact hpair.1
  have hd : gramDet Z' = k^2 * gramDet Z := by
    change (twoColumnGram Z').det.re = k^2*(twoColumnGram Z).det.re
    rw [hG',hG]
    exact hpair.2
  have hk : 0 < k := mul_pos (Complex.normSq_pos.mpr hc) hL
  refine ⟨hk,?_⟩
  change spectralPlus (gramCross Z') (gramDet Z') = k * spectralPlus (gramCross Z) (gramDet Z) ∧
    spectralMinus (gramCross Z') (gramDet Z') = k * spectralMinus (gramCross Z) (gramDet Z) ∧
    spectralRatio (gramCross Z') (gramDet Z') = spectralRatio (gramCross Z) (gramDet Z)
  rw [hx, hd]
  exact spectral_branches_pos_scale k (gramCross Z) (gramDet Z) hk


private theorem compatibility_real_left_basis (X F : Matrix ι (Fin 2) ℂ) (L : Matrix (Fin 2) (Fin 2) ℂ) :
    phaseCompatibilityMatrix (X*L) (F*L) = L.transpose * phaseCompatibilityMatrix X F * L := by
  simp only [phaseCompatibilityMatrix,Matrix.transpose_mul,Matrix.mul_assoc,Matrix.mul_sub,Matrix.sub_mul]

/-- A second compatible right direction expressed as a complex combination
of the first and its conjugate automatically has zero conjugate
coefficient near the first line. No equality of lines is assumed. -/
theorem simple_physical_root_determines_line (X F : Matrix ι (Fin 2) ℂ)
    (hΩ : phaseCompatibilityMatrix X F = 0) (him : (phaseRowGram X F 0 1).im ≠ 0)
    (a b : ℂ) (ha : a ≠ 0) (L : Matrix (Fin 2) (Fin 2) ℝ) (hL : L.det ≠ 0)
    (hΩ' : phaseCompatibilityMatrix ((a • X + b • X.map conj) * L.map Complex.ofRealHom)
      ((a • F + b • F.map conj) * L.map Complex.ofRealHom) = 0) : b = 0 := by
  let M := L.map Complex.ofRealHom
  let U := a • X + b • X.map conj
  let T := a • F + b • F.map conj
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (by
    have he : M.det = (L.det:ℂ) := by simp [M,Matrix.det_fin_two]
    rw [he]; exact Complex.ofReal_ne_zero.mpr hL)
  have hMt : IsUnit M.transpose.det := by simpa only [Matrix.det_transpose] using hM
  have he : M.transpose * phaseCompatibilityMatrix U T * M = 0 :=
    (compatibility_real_left_basis U T M).symm.trans hΩ'
  have hzero : phaseCompatibilityMatrix U T = 0 := calc
    _ = (M.transpose⁻¹ * M.transpose) * phaseCompatibilityMatrix U T * (M*M⁻¹) := by
      rw [Matrix.nonsing_inv_mul _ hMt,Matrix.mul_nonsing_inv _ hM,Matrix.one_mul,Matrix.mul_one]
    _ = M.transpose⁻¹ * (M.transpose * phaseCompatibilityMatrix U T * M) * M⁻¹ := by simp [Matrix.mul_assoc]
    _ = 0 := by rw [he]; simp
  have hres (A : Matrix ι (Fin 2) ℂ) :
      a • A + b • A.map conj = a • rightChartColumns A (b/a) := by
    rw [rightChartColumns,smul_add,smul_smul,show a*(b/a) = b by field_simp]
  have hscale (A B : Matrix ι (Fin 2) ℂ) : phaseCompatibilityMatrix (a • A) (a • B) =
      (a*a) • phaseCompatibilityMatrix A B := by
    simp only [phaseCompatibilityMatrix,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub]
  change phaseCompatibilityMatrix (a • X + b • X.map conj) (a • F + b • F.map conj) = 0 at hzero
  rw [hres,hres,hscale] at hzero
  have hz := (smul_eq_zero.mp hzero).resolve_left (mul_ne_zero ha ha)
  have hz' : physicalCompatibilityCurve X F (b/a) = 0 := congrFun (congrFun hz 0) 1
  let v : Fin 2 → Fin 2 → ℝ := fun i => Pi.single i 1
  let E := fun A : Matrix ι (Fin 2) ℂ => Fintype.linearCombination ℝ ![A.map Complex.re,A.map Complex.im]
  have hE (A : Matrix ι (Fin 2) ℂ) : physicalRightColumns (E A) v = A := by
    unfold physicalRightColumns
    simp only [E,v,Fintype.linearCombination_apply_single,one_smul] <;> rfl
  have hroot := (physicalCompatibility_simple_root (E X) (E F) v
    (by simpa only [hE, phaseCompatibilityMatrix, Matrix.zero_apply] using congrFun (congrFun hΩ 0) 1) (by simpa only [hE] using him)).2.2
  have hquot : b/a = 0 := (hroot _).mp (by simpa only [hE] using hz')
  exact (div_eq_zero_iff.mp hquot).resolve_right ha

/-- Compare two possibly different smooth completions and frame choices
along a genuine angular curve. The simple-root equation eliminates the
antilinear coefficient, so the positive oriented frame change proves
equality of germs and of time derivatives. -/
theorem physical_ratio_deriv_under_compatible_frames
    (X F X' F' : ℝ → Matrix ι (Fin 2) ℂ) (H H' : ℝ → Matrix ι ι ℂ)
    (a b : ℝ → ℂ) (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t₀ : ℝ)
    (hnear : ∀ᶠ t in 𝓝 t₀, a t ≠ 0 ∧ 0 < (L t).det ∧
      X' t = (a t • X t + b t • (X t).map conj) * (L t).map Complex.ofRealHom ∧
      F' t = (a t • F t + b t • (F t).map conj) * (L t).map Complex.ofRealHom ∧
      phaseCompatibilityMatrix (X t) (F t) = 0 ∧ (phaseRowGram (X t) (F t) 0 1).im ≠ 0 ∧
      phaseCompatibilityMatrix (X' t) (F' t) = 0 ∧
      (H t).transpose = H t ∧ H t * X t = F t ∧ (phaseImaginaryWeight (H t)).PosDef ∧
      (H' t).transpose = H' t ∧ H' t * X' t = F' t ∧ (phaseImaginaryWeight (H' t)).PosDef) :
    let Z := fun t => sqrtWeightedColumns (phaseImaginaryWeight (H t)) (X t)
    let Z' := fun t => sqrtWeightedColumns (phaseImaginaryWeight (H' t)) (X' t)
    let R := fun t => spectralRatio (gramCross (Z t)) (gramDet (Z t))
    let R' := fun t => spectralRatio (gramCross (Z' t)) (gramDet (Z' t))
    R' =ᶠ[𝓝 t₀] R ∧ deriv R' t₀ = deriv R t₀ := by
  intro Z Z' R R'
  suffices he : R' =ᶠ[𝓝 t₀] R from ⟨he,he.deriv_eq⟩
  filter_upwards [hnear] with t ht
  obtain ⟨ha,hL,hX,hF,hΩ,him,hΩ',hs,hf,hp,hs',hf',hp'⟩ := ht
  rw [hX,hF] at hΩ'
  have hb := simple_physical_root_determines_line _ _ hΩ him _ _ ha _ hL.ne' hΩ'
  simp only [hb,zero_smul,add_zero] at hX hF
  rw [hX,hF] at hf'
  change spectralRatio (gramCross (sqrtWeightedColumns _ (X' t))) (gramDet (sqrtWeightedColumns _ (X' t))) = _
  rw [hX]
  exact (weighted_physical_spectrum_reframing _ _ _ _ hs hf hp (a t) ha (L t) hL hs' hf' hp').2.2.2

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.weighted_physical_spectrum_reframing
#print axioms CriticalEmbedding.SignedPencils.P04.simple_physical_root_determines_line
#print axioms CriticalEmbedding.SignedPencils.P04.physical_ratio_deriv_under_compatible_frames

