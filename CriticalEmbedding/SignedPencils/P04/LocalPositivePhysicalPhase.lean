import CriticalEmbedding.SignedPencils.P04.PhysicalGaussianTransport
import CriticalEmbedding.SignedPencils.P04.QuadraticPhase
import CriticalEmbedding.NewBatch06.PhysicalRootHessian
import CriticalEmbedding.Foundations.Phase1.ComplexPhaseHessian
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The elected graph as a scalar phase in the material coordinates

Both the material two-jet and the complex Gaussian use the matrix that
interpolates the physical rows. In particular the imaginary part that
whitens those rows is the imaginary part of this scalar phase's Hessian.
-/

noncomputable section
open Matrix Filter CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open scoped Topology BigOperators Matrix Matrix.Norms.Elementwise ComplexOrder ContDiff

namespace CriticalEmbedding.SignedPencils.P04

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complex matrix of the elected graph as a real bilinear map on
material coordinate vectors. -/
def materialPhaseBilinear (H : Matrix ι ι ℂ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℂ :=
  ∑ i : ι, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight
    (∑ j : ι, (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).smulRight (H i j))

theorem materialPhaseBilinear_apply (H : Matrix ι ι ℂ) (x y : ι → ℝ) :
    materialPhaseBilinear H x y =
      (fun i => (x i : ℂ)) ⬝ᵥ (H *ᵥ (fun j => (y j : ℂ))) := by
  simp [materialPhaseBilinear, Matrix.mulVec, dotProduct, ContinuousLinearMap.sum_apply,
    Complex.real_smul, Finset.mul_sum, mul_comm]

private theorem matrix_graph_pairing_symmetric (H : Matrix ι ι ℂ) (hs : H.transpose = H)
    (x y : ι → ℂ) : x ⬝ᵥ (H *ᵥ y) = (H *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs]

theorem materialPhaseBilinear_symmetric (H : Matrix ι ι ℂ) (hs : H.transpose = H)
    (x y : ι → ℝ) : materialPhaseBilinear H x y = materialPhaseBilinear H y x := by
  rw [materialPhaseBilinear_apply, materialPhaseBilinear_apply, matrix_graph_pairing_symmetric H hs]
  exact dotProduct_comm _ _

/-- The graph on the entire complex position space is positive and
isotropic, with the signs of the physical phase convention. -/
theorem physical_graph_positive_isotropic (H : Matrix ι ι ℂ) (hs : H.transpose = H)
    (hp : (phaseImaginaryWeight H).PosDef) :
    (∀ x : ι → ℂ, x ≠ 0 → 0 < phaseHermitianValue (x, H *ᵥ x)) ∧
      ∀ x y : ι → ℂ, phaseSymplectic (x, H *ᵥ x) (y, H *ᵥ y) = 0 := by
  let Z := fun i => ((1 : Matrix ι ι ℂ).col i, H.col i)
  have hg : markedPhaseGram Z = phaseImaginaryWeight H := by
    change markedPhaseGram Z = _
    have h : markedPhaseGram Z = phaseRowGram (1 : Matrix ι ι ℂ) H := markedPhaseGram_eq_matrix Z
    rw [h, phaseRowGram_eq_weighted H 1 H hs (Matrix.mul_one H)]
    simp
  constructor
  · intro x hx
    have hsum : (∑ i, x i • Z i) = (x, H *ᵥ x) := by
      apply Prod.ext
      · funext i
        simp [Z, Matrix.col_apply, Matrix.one_apply, Prod.fst_sum, Finset.sum_apply]
      · funext i
        simp [Z, Matrix.col_apply, Prod.snd_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]
    have hc := hp.dotProduct_mulVec_pos hx
    rw [← hg, markedPhaseGram_pairing, hsum] at hc
    exact Complex.zero_lt_real.mp hc
  · intro x y
    exact sub_eq_zero.mpr (matrix_graph_pairing_symmetric H hs x y)

private theorem materialPhaseBilinear_positive (H : Matrix ι ι ℂ) (hs : H.transpose = H)
    (hp : (phaseImaginaryWeight H).PosDef) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < (materialPhaseBilinear H x x).im := by
  let z : ι → ℂ := fun i => (x i : ℂ)
  have hz : z ≠ 0 := by
    intro h
    exact hx (funext fun i => Complex.ofReal_eq_zero.mp (congrFun h i))
  have hstar : star z = z := by funext i; simp [z, Pi.star_apply, Complex.star_def]
  have h := (physical_graph_positive_isotropic H hs hp).1 z hz
  change 0 < (star z ⬝ᵥ (H *ᵥ z)).im at h
  rw [hstar] at h
  rw [materialPhaseBilinear_apply]
  exact h

/-- The scalar material phase and the actual complex Gaussian envelope. -/
def materialScalarPhase (ξ : (ι → ℝ) →L[ℝ] ℝ) (H : Matrix ι ι ℂ) : (ι → ℝ) → ℂ :=
  quadraticPhase ξ (materialPhaseBilinear H)

theorem materialScalarPhase_jet_and_decay (ξ : (ι → ℝ) →L[ℝ] ℝ)
    (H : Matrix ι ι ℂ) (hs : H.transpose = H) (hp : (phaseImaginaryWeight H).PosDef) :
    let φ := materialScalarPhase ξ H
    ContDiff ℝ ∞ φ ∧ fderiv ℝ φ 0 = Complex.ofRealCLM.comp ξ ∧
      (∀ x, fderiv ℝ (fderiv ℝ φ) x = materialPhaseBilinear H) ∧
      (∀ x, x ≠ 0 → 0 < (φ x).im) ∧
      ∀ (m : ℝ) (x : ι → ℝ), ‖Complex.exp (((m : ℂ) * Complex.I) * φ x)‖ =
        Real.exp (-(m * (1 / 2)) * (materialPhaseBilinear H x x).im) := by
  have hsym := materialPhaseBilinear_symmetric H hs
  refine ⟨quadraticPhase_contDiff _ _, quadraticPhase_first_derivative _ _ hsym,
    quadraticPhase_hessian _ _ hsym,
    quadraticPhase_im_pos _ _ (materialPhaseBilinear_positive H hs hp), ?_⟩
  intro m x
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_sub,
    materialScalarPhase, quadraticPhase_im]
  ring

/-- Smooth dependence in the mark and in the material displacement jointly.
The angular parameter is held fixed only when taking the material Hessian. -/
theorem materialScalarPhase_joint_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : E → (ι → ℝ) →L[ℝ] ℝ) (H : E → Matrix ι ι ℂ) (x : E) (v : ι → ℝ)
    (hξ : ContDiffAt ℝ ∞ ξ x) (hH : ContDiffAt ℝ ∞ H x) :
    ContDiffAt ℝ ∞ (fun z : E × (ι → ℝ) => materialScalarPhase (ξ z.1) (H z.1) z.2) (x,v) := by
  have hlin := Complex.ofRealCLM.contDiff.contDiffAt.comp (x,v)
    ((hξ.comp (x,v) contDiffAt_fst).clm_apply contDiffAt_snd)
  have hcoord (i : ι) : ContDiffAt ℝ ∞ (fun z : E × (ι → ℝ) => (z.2 i : ℂ)) (x,v) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (x,v)
      ((ContinuousLinearMap.proj (R := ℝ) i).contDiff.contDiffAt.comp (x,v) contDiffAt_snd)
  have hentry (i j : ι) : ContDiffAt ℝ ∞ (fun y : E => H y i j) x :=
    contDiffAt_pi.mp (contDiffAt_pi.mp hH i) j
  have hprod (i j : ι) : ContDiffAt ℝ ∞ (fun z : E × (ι → ℝ) => H z.1 i j) (x,v) :=
    (hentry i j).comp (x,v) contDiffAt_fst
  have hquad : ContDiffAt ℝ ∞ (fun z : E × (ι → ℝ) =>
      materialPhaseBilinear (H z.1) z.2 z.2) (x,v) := by
    simp only [materialPhaseBilinear_apply, Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun i _ => (hcoord i).mul (ContDiffAt.sum fun j _ =>
      ((hprod i j).mul (hcoord j)))
  exact hlin.add (hquad.const_smul (1 / 2 : ℝ))

/-- The same phase in another (possibly nonlinear) real material chart
includes precisely the chart acceleration paired with its elected covector. -/
theorem materialScalarPhase_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : (ι → ℝ) →L[ℝ] ℝ) (H : Matrix ι ι ℂ) (hs : H.transpose = H)
    (c : E → (ι → ℝ)) (x : E) (hcenter : c x = 0) (hc : ContDiffAt ℝ 2 c x) (a b : E) :
    fderiv ℝ (fderiv ℝ (materialScalarPhase ξ H ∘ c)) x a b =
      materialPhaseBilinear H (fderiv ℝ c x a) (fderiv ℝ c x b) +
        (ξ (fderiv ℝ (fderiv ℝ c) x a b) : ℂ) := by
  have hsym := materialPhaseBilinear_symmetric H hs
  have grad : fderiv ℝ (materialScalarPhase ξ H) (c x) = Complex.ofRealCLM.comp ξ :=
    hcenter.symm ▸ quadraticPhase_first_derivative ξ _ hsym
  have h := CriticalEmbedding.Phase1.complexPhaseHessian_chart (materialScalarPhase ξ H) c x
    ((quadraticPhase_contDiff ξ (materialPhaseBilinear H)).of_le (by simp)).contDiffAt hc ξ grad a b
  simpa only [materialScalarPhase, quadraticPhase_hessian ξ _ hsym] using h

/-- Continue the actual simple physical root and construct one scalar
material phase for the same smoothly continued columns. The conclusion
retains the measured root's local uniqueness. -/
theorem exists_local_physical_scalar_phase
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup W] [Module ℝ W]
    (X F : E → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W) (x₀ : E)
    (ξ : E → (ι → ℝ) →L[ℝ] ℝ) (hξ : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ ξ x)
    (hX : ∀ ν : Fin 2, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => X y (b ν)) x)
    (hF : ∀ ν : Fin 2, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => F y (b ν)) x)
    (hroot : phaseCompatibilityMatrix (physicalRightColumns (X x₀) b) (physicalRightColumns (F x₀) b) 0 1 = 0)
    (him : (phaseRowGram (physicalRightColumns (X x₀) b) (physicalRightColumns (F x₀) b) 0 1).im ≠ 0)
    (hT : (phaseRowGram (physicalRightColumns (X x₀) b) (physicalRightColumns (F x₀) b)).PosDef) :
    ∃ g : E → ℂ, ∃ H : E → Matrix ι ι ℂ, g x₀ = 0 ∧
      (∀ᶠ w : E × ℂ in 𝓝 (x₀, 0), physicalCompatibilityCurve
        (physicalRightColumns (X w.1) b) (physicalRightColumns (F w.1) b) w.2 = 0 ↔ g w.1 = w.2) ∧
      let U := fun x => rightChartColumns (physicalRightColumns (X x) b) (g x)
      let V := fun x => rightChartColumns (physicalRightColumns (F x) b) (g x)
      let φ := fun x => materialScalarPhase (ξ x) (H x)
      ∀ᶠ x in 𝓝 x₀, (∀ v, ContDiffAt ℝ ∞ (fun z : E × (ι → ℝ) => φ z.1 z.2) (x,v)) ∧
        ContDiffAt ℝ ∞ g x ∧ ContDiffAt ℝ ∞ H x ∧ (H x).transpose = H x ∧
        H x * U x = V x ∧ (phaseImaginaryWeight (H x)).PosDef ∧
        (∀ a, H x *ᵥ (U x).col a = (V x).col a) ∧
        (∀ z : ι → ℂ, z ≠ 0 → 0 < phaseHermitianValue (z, H x *ᵥ z)) ∧
        (∀ z w : ι → ℂ, phaseSymplectic (z, H x *ᵥ z) (w, H x *ᵥ w) = 0) ∧
        ContDiff ℝ ∞ (φ x) ∧ fderiv ℝ (φ x) 0 = Complex.ofRealCLM.comp (ξ x) ∧
        (∀ v, fderiv ℝ (fderiv ℝ (φ x)) v = materialPhaseBilinear (H x)) ∧
        (∀ v, v ≠ 0 → 0 < (φ x v).im) ∧
        ∀ (m : ℝ) (v : ι → ℝ), ‖Complex.exp (((m : ℂ) * Complex.I) * φ x v)‖ =
          Real.exp (-(m * (1 / 2)) * (materialPhaseBilinear (H x) v v).im) := by
  obtain ⟨g,H,hg,hnear,huniq⟩ := exists_nearby_smooth_physical_root_and_hessian X F b x₀
    hX hF hroot him hT
  refine ⟨g,H,hg,huniq,?_⟩
  filter_upwards [hnear,hξ] with x hx hξx
  obtain ⟨hgx,_,_,_,_,hHx,hs,hXF,hpos⟩ := hx
  obtain ⟨hp,hi⟩ := physical_graph_positive_isotropic (H x) hs hpos
  refine ⟨fun v => materialScalarPhase_joint_smooth ξ H x v hξx hHx,
    hgx,hHx,hs,hXF,hpos,?_,hp,hi,materialScalarPhase_jet_and_decay (ξ x) (H x) hs hpos⟩
  intro a
  exact congrArg (fun M : Matrix ι (Fin 2) ℂ => M.col a) hXF

/-- At the hitting time chosen by the physical rank and independent-row
tests, the scalar phase, the whitened rows, and the correction use one
Hessian. No eigenbasis, Hessian, irrational ratio, or inverse is supplied. -/
theorem exists_elected_scalar_phase_and_correction
    {κ W : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup W] [Module ℝ W]
    (X F : W →ₗ[ℝ] Matrix ι κ ℝ) (b₁ b₂ : W) (ξ : (ι → ℝ) →L[ℝ] ℝ)
    (hrank : 9 ≤ ((phaseRowGram (columnsOfRealImag (X b₁) (X b₂))
      (columnsOfRealImag (F b₁) (F b₂))).map Complex.re).rank)
    (hgood : ∃ g : κ → ℝ, LinearIndependent ℝ (fun i =>
      physicalReadingForms (columnsOfRealImag (X b₁) (X b₂))
        (columnsOfRealImag (F b₁) (F b₂)) i g)) :
    ∃ d : W, (d = b₂ ∨ d = -b₂) ∧ LinearIndependent ℝ ![b₁,d] ∧
    ∃ a c : κ → ℝ, ∃ q : ℚ, ∃ H : Matrix ι ι ℂ,
      let U := physicalRightColumns (restrictPhysicalLeftPair X a c) ![b₁,d]
      let T := physicalRightColumns (restrictPhysicalLeftPair F a c) ![b₁,d]
      let Z := sqrtWeightedColumns (phaseImaginaryWeight H) U
      let K := twoColumnOperator_isHermitian Z
      let V : Matrix ι ι ℂ := K.eigenvectorUnitary
      let rows := Vᴴ * Z
      let eigen := fun i => (K.eigenvalues i : ℂ)
      let φ := materialScalarPhase ξ H
      H.transpose = H ∧ H * U = T ∧ (phaseImaginaryWeight H).PosDef ∧
      twoColumnGram Z = phaseRowGram U T ∧ (twoColumnGram Z).PosDef ∧
      spectralPlus (gramCross Z) (gramDet Z) / |spectralMinus (gramCross Z) (gramDet Z)| =
        quadraticSurd q ∧
      fderiv ℝ φ 0 = Complex.ofRealCLM.comp ξ ∧
      (∀ v, fderiv ℝ (fderiv ℝ φ) v = materialPhaseBilinear H) ∧ (∀ v, v ≠ 0 → 0 < (φ v).im) ∧
      ∀ (D : ℕ) (m : ℝ), 0 < m → ∀ (g₁ g₂ : MvPolynomial ι ℂ)
        (hd : gaussianPolynomialDerivative m (rows.col 0) g₂ - gaussianPolynomialDerivative m (rows.col 1) g₁ ∈
          MvPolynomial.restrictTotalDegree ι ℂ D),
        let Y := (finiteDiagonalCurlInverse D m eigen ⟨_,hd⟩).val
        gaussianPolynomialDerivative m (rows.col 0) (g₂ + gaussianPolynomialAdjoint m (rows.col 1) Y) =
          gaussianPolynomialDerivative m (rows.col 1) (g₁ + gaussianPolynomialAdjoint m (rows.col 0) Y) := by
  obtain ⟨d,hd,hind,a,c,q,H,hs,hXF,hpos,hG,hGpos,hratio,hcorrect⟩ :=
    exists_elected_physical_gaussian_correction X F b₁ b₂ hrank hgood
  obtain ⟨_,hgrad,hhess,hp,_⟩ := materialScalarPhase_jet_and_decay ξ H hs hpos
  exact ⟨d,hd,hind,a,c,q,H,hs,hXF,hpos,hG,hGpos,hratio,hgrad,hhess,hp,hcorrect⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.physical_graph_positive_isotropic
#print axioms CriticalEmbedding.SignedPencils.P04.materialScalarPhase_jet_and_decay
#print axioms CriticalEmbedding.SignedPencils.P04.materialScalarPhase_chart
#print axioms CriticalEmbedding.SignedPencils.P04.exists_local_physical_scalar_phase

#print axioms CriticalEmbedding.SignedPencils.P04.materialScalarPhase_joint_smooth
#print axioms CriticalEmbedding.SignedPencils.P04.exists_elected_scalar_phase_and_correction
