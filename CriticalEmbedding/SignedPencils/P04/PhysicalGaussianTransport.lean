import CriticalEmbedding.NewBatch06.ElectedPhysicalSpectralChart
import CriticalEmbedding.Correction.Phase1.HermiteFiniteCurlInverse
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.NumberTheory.Real.Irrational

/-!
# The two physical phase columns in the Gaussian polynomial equations

At an ordinary mark the interpolating Hessian gives the whitened columns
of TeX 1956–1957. Changing those very columns to a unitary eigenbasis
puts the Gaussian curl of TeX 2652–2658 in the coordinates used by its
finite Hermite inverse. The irrational elected ratio excludes every
shifted occupation denominator, including in the zero eigenspace.
-/

noncomputable section
open CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open scoped Matrix ComplexOrder BigOperators

namespace CriticalEmbedding.SignedPencils.P04

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficient of the polynomial curl is the signed two-column
operator on the same rows, entry by entry. -/
theorem polynomialCurlMatrix_eq_twoColumnOperator (U : Matrix ι (Fin 2) ℂ) :
    polynomialCurlMatrix (U.col 0) (U.col 1) = twoColumnOperator U := by
  exact Matrix.ext fun i j => (twoColumnOperator_apply U i j).symm

private theorem twoColumnOperator_mul_left (A : Matrix ι ι ℂ) (U : Matrix ι (Fin 2) ℂ) :
    twoColumnOperator (A * U) = A * twoColumnOperator U * Aᴴ := by
  simp only [twoColumnOperator, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Rotate the two input columns themselves to the eigenbasis. This makes
the actual polynomial curl diagonal even when the original rows were coupled. -/
theorem polynomialCurlMatrix_in_eigenframe (U : Matrix ι (Fin 2) ℂ) :
    let hK := twoColumnOperator_isHermitian U
    let V : Matrix ι ι ℂ := hK.eigenvectorUnitary
    let W := Vᴴ * U
    polynomialCurlMatrix (W.col 0) (W.col 1) =
      Matrix.diagonal (fun i => (hK.eigenvalues i : ℂ)) := by
  dsimp only
  rw [polynomialCurlMatrix_eq_twoColumnOperator, twoColumnOperator_mul_left,
    Matrix.conjTranspose_conjTranspose]
  have h := (twoColumnOperator_isHermitian U).conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  exact h

/-- A shifted finite occupation of the physical spectrum cannot resonate
when the ratio of its two signed branches is irrational. -/
theorem physical_shifted_eigenvalue_sum_ne_zero (U : Matrix ι (Fin 2) ℂ)
    (hG : (twoColumnGram U).PosDef)
    (hirr : Irrational (spectralPlus (gramCross U) (gramDet U) /
      |spectralMinus (gramCross U) (gramDet U)|)) (a : ι → ℕ) :
    ∑ i, (((twoColumnOperator_isHermitian U).eigenvalues i : ℝ) : ℂ) *
      ((a i : ℂ) + 1) ≠ 0 := by
  classical
  let p := spectralPlus (gramCross U) (gramDet U)
  let m := spectralMinus (gramCross U) (gramDet U)
  let e := (twoColumnOperator_isHermitian U).eigenvalues
  obtain ⟨hp, hm, hpK, _, _, _⟩ := signed_gram_eigenvalues U hG
  change 0 < p at hp
  change m < 0 at hm
  have hpm : p ≠ m := (hm.trans hp).ne'
  have hspectrum := (twoColumnOperator_isHermitian U).spectrum_eq_image_range
  rw [hspectrum] at hpK
  obtain ⟨_, ⟨ip, rfl⟩, hip⟩ := hpK
  have hep : e ip = p := Complex.ofReal_injective hip
  have hvalues (i : ι) : e i = 0 ∨ e i = p ∨ e i = m := by
    by_cases hz : e i = 0
    · exact Or.inl hz
    have hmem : (e i : ℂ) ∈ spectrum ℂ (twoColumnOperator U) := by
      rw [hspectrum]
      exact ⟨e i, ⟨i, rfl⟩, rfl⟩
    rcases (mem_spectrum_iff_signed_gram_roots U hG (Complex.ofReal_ne_zero.mpr hz)).1 hmem with h | h
    · exact Or.inr (Or.inl (Complex.ofReal_injective h))
    · exact Or.inr (Or.inr (Complex.ofReal_injective h))
  let P : ℕ := ∑ i, if e i = p then a i + 1 else 0
  let N : ℕ := ∑ i, if e i = m then a i + 1 else 0
  have hP : 0 < P := by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨ip, Finset.mem_univ _, by simp [hep]⟩
  have hsplit : (∑ i, e i * ((a i : ℝ) + 1)) = (P : ℝ) * p + (N : ℝ) * m := by
    dsimp only [P, N]
    simp only [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases hvalues i with h | h | h
    · simp [h, hp.ne, hm.ne']
    · simp [h, hpm, mul_comm]
    · simp [h, Ne.symm hpm, mul_comm]
  intro hz
  have hzero : (∑ i, e i * ((a i : ℝ) + 1)) = 0 := by exact_mod_cast hz
  have hcancel := hsplit.symm.trans hzero
  apply hirr
  refine ⟨(N : ℚ) / (P : ℚ), ?_⟩
  change (((N : ℚ) / (P : ℚ) : ℚ) : ℝ) = p / |m|
  push_cast
  apply (div_eq_div_iff (by exact_mod_cast hP.ne') (abs_ne_zero.mpr hm.ne)).2
  rw [abs_of_neg hm]
  linarith

/-- Apply the finite Hermite inverse in the eigenbasis of the two supplied
columns. The proof derives both inputs required by the inverse, namely the
diagonal coefficient formula and nonresonance at every occupied mode. -/
theorem whitened_gaussian_curl_solution (U : Matrix ι (Fin 2) ℂ)
    (hG : (twoColumnGram U).PosDef)
    (hirr : Irrational (spectralPlus (gramCross U) (gramDet U) /
      |spectralMinus (gramCross U) (gramDet U)|)) :
    let hK := twoColumnOperator_isHermitian U
    let V : Matrix ι ι ℂ := hK.eigenvectorUnitary
    let W := Vᴴ * U
    let e := fun i => (hK.eigenvalues i : ℂ)
    ∀ (D : ℕ) (m : ℝ), 0 < m → ∀ (g₁ g₂ : MvPolynomial ι ℂ)
      (hd : gaussianPolynomialDerivative m (W.col 0) g₂ -
        gaussianPolynomialDerivative m (W.col 1) g₁ ∈ MvPolynomial.restrictTotalDegree ι ℂ D),
      let Y := (finiteDiagonalCurlInverse D m e ⟨_, hd⟩).val
      (gaussianPolynomialDerivative m (W.col 1) (gaussianPolynomialAdjoint m (W.col 0) Y) -
        gaussianPolynomialDerivative m (W.col 0) (gaussianPolynomialAdjoint m (W.col 1) Y) =
        gaussianPolynomialDerivative m (W.col 0) g₂ - gaussianPolynomialDerivative m (W.col 1) g₁) ∧
      gaussianPolynomialDerivative m (W.col 0) (g₂ + gaussianPolynomialAdjoint m (W.col 1) Y) =
        gaussianPolynomialDerivative m (W.col 1) (g₁ + gaussianPolynomialAdjoint m (W.col 0) Y) := by
  let hK := twoColumnOperator_isHermitian U
  let V : Matrix ι ι ℂ := hK.eigenvectorUnitary
  let W := Vᴴ * U
  let e := fun i => (hK.eigenvalues i : ℂ)
  have hdg : polynomialCurlMatrix (W.col 0) (W.col 1) = Matrix.diagonal e :=
    polynomialCurlMatrix_in_eigenframe U
  have hrow (i j : ι) :
      polynomialCurlMatrix (W.col 0) (W.col 1) i j = if i = j then e i else 0 := by
    rw [hdg]
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hnr (a : ι → ℕ) : ∑ i, e i * ((a i : ℂ) + 1) ≠ 0 :=
    physical_shifted_eigenvalue_sum_ne_zero U hG hirr a
  intro D m hm g₁ g₂ hd
  exact ⟨physicalCurl_finiteDiagonalCurlInverse D m hm _ _ e hrow (fun a _ => hnr a) ⟨_, hd⟩,
    finiteDiagonalCurlInverse_corrected_rows D m hm _ _ e hrow (fun a _ => hnr a) g₁ g₂ hd⟩

/-- Construct the Hessian from the compatible physical position and
covector columns. At the elected irrational ratio, for every finite degree
and forcing pair the explicit Hermite inverse solves their Gaussian curl
and makes the original two corrected rows compatible in the eigenframe. -/
theorem exists_physical_gaussian_curl_solution
    (X F : Matrix ι (Fin 2) ℂ) (hΩ : phaseCompatibilityMatrix X F = 0)
    (hT : (phaseRowGram X F).PosDef)
    (hirr : Irrational (spectralPlus (phaseRowGram X F 0 1).im (phaseRowGram X F).det.re /
      |spectralMinus (phaseRowGram X F 0 1).im (phaseRowGram X F).det.re|)) :
    ∃ H : Matrix ι ι ℂ, H.transpose = H ∧ H * X = F ∧ (phaseImaginaryWeight H).PosDef ∧
      let U := sqrtWeightedColumns (phaseImaginaryWeight H) X
      let hK := twoColumnOperator_isHermitian U
      let V : Matrix ι ι ℂ := hK.eigenvectorUnitary
      let W := Vᴴ * U
      let e := fun i => (hK.eigenvalues i : ℂ)
      twoColumnGram U = phaseRowGram X F ∧ polynomialCurlMatrix (W.col 0) (W.col 1) =
        Matrix.diagonal e ∧
      ∀ (D : ℕ) (m : ℝ), 0 < m → ∀ (g₁ g₂ : MvPolynomial ι ℂ)
        (hd : gaussianPolynomialDerivative m (W.col 0) g₂ -
          gaussianPolynomialDerivative m (W.col 1) g₁ ∈ MvPolynomial.restrictTotalDegree ι ℂ D),
        let Y := (finiteDiagonalCurlInverse D m e ⟨_, hd⟩).val
        (gaussianPolynomialDerivative m (W.col 1) (gaussianPolynomialAdjoint m (W.col 0) Y) -
          gaussianPolynomialDerivative m (W.col 0) (gaussianPolynomialAdjoint m (W.col 1) Y) =
          gaussianPolynomialDerivative m (W.col 0) g₂ - gaussianPolynomialDerivative m (W.col 1) g₁) ∧
        gaussianPolynomialDerivative m (W.col 0) (g₂ + gaussianPolynomialAdjoint m (W.col 1) Y) =
          gaussianPolynomialDerivative m (W.col 1) (g₁ + gaussianPolynomialAdjoint m (W.col 0) Y) := by
  obtain ⟨H, hsym, hXF, hB⟩ := exists_physical_hessian X F hT hΩ
  let U := sqrtWeightedColumns (phaseImaginaryWeight H) X
  let hK := twoColumnOperator_isHermitian U
  let V : Matrix ι ι ℂ := hK.eigenvectorUnitary
  let W := Vᴴ * U
  let e := fun i => (hK.eigenvalues i : ℂ)
  have hG : twoColumnGram U = phaseRowGram X F :=
    sqrtWeightedColumns_gram_eq_phaseRowGram H X F hsym hXF hB.posSemidef
  have hdg : polynomialCurlMatrix (W.col 0) (W.col 1) = Matrix.diagonal e :=
    polynomialCurlMatrix_in_eigenframe U
  have hIrU : Irrational (spectralPlus (gramCross U) (gramDet U) /
      |spectralMinus (gramCross U) (gramDet U)|) := by
    simpa only [gramCross, gramDet, hG] using hirr
  exact ⟨H, hsym, hXF, hB, hG, hdg, whitened_gaussian_curl_solution U (hG.symm ▸ hT) hIrU⟩

/-- Start before the right sign, the moving left plane, the irrational
frequency ratio and the phase graph have been elected. Use the Hessian at
the hitting time of the spectral bracket for the polynomial correction. -/
theorem exists_elected_physical_gaussian_correction
    {κ B : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup B] [Module ℝ B]
    (X F : B →ₗ[ℝ] Matrix ι κ ℝ) (b₁ b₂ : B)
    (hrank : 9 ≤ ((phaseRowGram (columnsOfRealImag (X b₁) (X b₂))
      (columnsOfRealImag (F b₁) (F b₂))).map Complex.re).rank)
    (hgood : ∃ g : κ → ℝ, LinearIndependent ℝ (fun i =>
      physicalReadingForms (columnsOfRealImag (X b₁) (X b₂))
        (columnsOfRealImag (F b₁) (F b₂)) i g)) :
    ∃ d : B, (d = b₂ ∨ d = -b₂) ∧ LinearIndependent ℝ ![b₁, d] ∧
    ∃ a c : κ → ℝ, ∃ q : ℚ, ∃ H : Matrix ι ι ℂ,
      let U := physicalRightColumns (restrictPhysicalLeftPair X a c) ![b₁, d]
      let T := physicalRightColumns (restrictPhysicalLeftPair F a c) ![b₁, d]
      let Z := sqrtWeightedColumns (phaseImaginaryWeight H) U
      let hK := twoColumnOperator_isHermitian Z
      let V : Matrix ι ι ℂ := hK.eigenvectorUnitary
      let W := Vᴴ * Z
      let e := fun i => (hK.eigenvalues i : ℂ)
      H.transpose = H ∧ H * U = T ∧ (phaseImaginaryWeight H).PosDef ∧
      twoColumnGram Z = phaseRowGram U T ∧ (twoColumnGram Z).PosDef ∧
      spectralPlus (gramCross Z) (gramDet Z) / |spectralMinus (gramCross Z) (gramDet Z)| =
        quadraticSurd q ∧
      ∀ (D : ℕ) (m : ℝ), 0 < m → ∀ (g₁ g₂ : MvPolynomial ι ℂ)
        (hd : gaussianPolynomialDerivative m (W.col 0) g₂ -
          gaussianPolynomialDerivative m (W.col 1) g₁ ∈ MvPolynomial.restrictTotalDegree ι ℂ D),
        let Y := (finiteDiagonalCurlInverse D m e ⟨_, hd⟩).val
        gaussianPolynomialDerivative m (W.col 0) (g₂ + gaussianPolynomialAdjoint m (W.col 1) Y) =
          gaussianPolynomialDerivative m (W.col 1) (g₁ + gaussianPolynomialAdjoint m (W.col 0) Y) := by
  obtain ⟨_, d, hd, hind, a, c₀, c₁, _, _, l, r, q, t, H, L, R, η,
    _, _, hLt, htR, _, _, _, _, hirr, _, _, hhit, _, _, hwindow⟩ :=
      exists_elected_physical_spectral_chart X F b₁ b₂ hrank hgood (δ := 1) zero_lt_one
  let c := c₀ + t • c₁
  let U := physicalRightColumns (restrictPhysicalLeftPair X a c) ![b₁, d]
  let T := physicalRightColumns (restrictPhysicalLeftPair F a c) ![b₁, d]
  let Z := sqrtWeightedColumns (phaseImaginaryWeight (H t)) U
  obtain ⟨_, hT, _, _, _, _, _, _, _, _, hsym, hXF, hB, _, _, _, _⟩ :=
    hwindow t ⟨hLt.le, htR.le⟩
  have hG : twoColumnGram Z = phaseRowGram U T :=
    sqrtWeightedColumns_gram_eq_phaseRowGram (H t) U T hsym hXF hB.posSemidef
  have hpos : (twoColumnGram Z).PosDef := hG.symm ▸ hT
  have hU : U = columnsOfRealImag (X b₁) (X d) * realPairColumns a c :=
    physicalRightColumns_restrictPhysicalLeftPair X ![b₁, d] a c
  have hZ : Z = weightedPhysicalPair (H t) (columnsOfRealImag (X b₁) (X d)) a c := by
    change sqrtWeightedColumns _ U = sqrtWeightedColumns _ _
    rw [hU]
  have hratio : spectralPlus (gramCross Z) (gramDet Z) /
      |spectralMinus (gramCross Z) (gramDet Z)| = quadraticSurd q := by
    rw [hZ]
    exact hhit
  refine ⟨d, hd, hind, a, c, q, H t, hsym, hXF, hB, hG, hpos, hratio, ?_⟩
  intro D m hm g₁ g₂ hdg
  exact (whitened_gaussian_curl_solution Z hpos (hratio.symm ▸ hirr) D m hm g₁ g₂ hdg).2

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.polynomialCurlMatrix_eq_twoColumnOperator
#print axioms CriticalEmbedding.SignedPencils.P04.polynomialCurlMatrix_in_eigenframe
#print axioms CriticalEmbedding.SignedPencils.P04.physical_shifted_eigenvalue_sum_ne_zero
#print axioms CriticalEmbedding.SignedPencils.P04.exists_physical_gaussian_curl_solution

#print axioms CriticalEmbedding.SignedPencils.P04.whitened_gaussian_curl_solution
#print axioms CriticalEmbedding.SignedPencils.P04.exists_elected_physical_gaussian_correction
