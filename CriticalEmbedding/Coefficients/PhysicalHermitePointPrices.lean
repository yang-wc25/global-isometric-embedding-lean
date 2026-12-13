import CriticalEmbedding.Coefficients.PhysicalHermiteGram

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter MeasureTheory Module
open scoped Classical BigOperators ContDiff Topology InnerProductSpace NNReal ENNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096

variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n

open CriticalEmbedding.Endpoint.GaussianPrimary

section PhysicalHermitePointPrices

open MeasureTheory Polynomial CriticalEmbedding.Correction.Phase1
open scoped Polynomial

def physicalHermiteFactor (k:ℕ) (x:ℝ) : ℂ :=
  (normalizedHermite k).eval (x:ℂ)*(Real.exp (-x^2/4):ℂ)

private theorem physicalHermiteFactor_product (i j:ℕ) (x:ℝ) :
    physicalHermiteFactor i x*physicalHermiteFactor j x=
      physicalGaussianPolynomial (normalizedHermite i*normalizedHermite j) x := by
  have scales : -(1/2:ℝ)*x^2=(-x^2/4)+(-x^2/4) := by ring
  simp only [physicalHermiteFactor,physicalGaussianPolynomial,Polynomial.eval_mul,
    scales,Real.exp_add,Complex.ofReal_mul]
  ring

private theorem physicalHermiteFactor_square (j:ℕ) (x:ℝ) :
    ((‖physicalHermiteFactor j x‖^2:ℝ):ℂ)=physicalGaussianPolynomial (normalizedHermite j*normalizedHermite j) x := by
  obtain ⟨s,read⟩:=physical_hermite_real_eval j x
  rw [←physicalHermiteFactor_product,physicalHermiteFactor,read,←Complex.ofReal_mul]
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow,sq]

private theorem physicalHermiteFactor_integral (j:ℕ) :
    Integrable (fun x:ℝ↦‖physicalHermiteFactor j x‖^2) ∧
      (∫x:ℝ,‖physicalHermiteFactor j x‖^2)=Real.sqrt (2*Real.pi) := by
  have sq (x:ℝ) : ‖physicalGaussianPolynomial (normalizedHermite j*normalizedHermite j) x‖=
      ‖physicalHermiteFactor j x‖^2 := by
    rw [←physicalHermiteFactor_square,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine ⟨(physicalGaussianPolynomial_integrable _).norm.congr (.of_forall sq),?_⟩
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  simp_rw [physicalHermiteFactor_square]
  simpa only [physicalGaussianPolynomial,Polynomial.eval_mul,ite_true,eq_self_iff_true] using physical_normalized_hermite_gram j j

private theorem physicalHermiteFactor_mixed (i j:ℕ) :
    (∫x:ℝ,‖physicalGaussianPolynomial (normalizedHermite i*normalizedHermite j) x‖)≤Real.sqrt (2*Real.pi) := by
  have point (x:ℝ) : ‖physicalGaussianPolynomial (normalizedHermite i*normalizedHermite j) x‖≤
      (‖physicalHermiteFactor i x‖^2+‖physicalHermiteFactor j x‖^2)/2 := by
    rw [←physicalHermiteFactor_product,norm_mul]
    nlinarith only [sq_nonneg (‖physicalHermiteFactor i x‖-‖physicalHermiteFactor j x‖)]
  have left:=physicalHermiteFactor_integral i
  have right:=physicalHermiteFactor_integral j
  calc
    _≤ ∫x:ℝ,(‖physicalHermiteFactor i x‖^2+‖physicalHermiteFactor j x‖^2)/2 :=
      integral_mono (physicalGaussianPolynomial_integrable _).norm ((left.1.add right.1).div_const _) point
    _=Real.sqrt (2*Real.pi) := by rw [integral_div,integral_add left.1 right.1,left.2,right.2];ring

/-- The supremum of each original one-coordinate oscillator mode grows at most
linearly with its occupation number. The bound uses the physical Gaussian Gram. -/
theorem physical_hermite_coordinate_point_price (j:ℕ) (x:ℝ) :
    ‖(normalizedHermite j).eval (x:ℂ)*(Real.exp (-x^2/4):ℂ)‖ ≤
      2*(1+Real.sqrt (2*Real.pi))*((j:ℝ)+1) := by
  let H:=normalizedHermite j
  let Q:=H*H.derivative-hermiteCreation H*H
  let Z:=Real.sqrt (2*Real.pi)
  have positiveZ:0≤Z:=Real.sqrt_nonneg _
  have hdiff (y:ℝ) : HasDerivAt (physicalGaussianPolynomial (H*H))
      (physicalGaussianPolynomial Q y) y := by
    have gauss : HasDerivAt (fun z:ℝ↦Real.exp (-(1/2:ℝ)*z^2)) ((-y)*Real.exp (-(1/2:ℝ)*y^2)) y := by
      convert (((hasDerivAt_id y).pow 2).const_mul (-(1/2:ℝ))).exp using 1
      · rfl
      simp only [Pi.pow_apply,id_eq]
      ring
    convert ((H*H).hasDerivAt (y:ℂ)).comp_ofReal.mul gauss.ofReal_comp using 1
    · rfl
    simp only [physicalGaussianPolynomial,Q,hermiteCreation,Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.derivative_mul,Polynomial.eval_add,Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  have boundD : (∫y:ℝ,‖physicalGaussianPolynomial Q y‖)≤
      (2*((j:ℝ)+1))*Z := by
    have normStep (k:ℕ) : ‖hermiteStepCoeff k‖≤(k:ℝ)+1 := by
      change ‖((Real.sqrt ((k:ℝ)+1):ℝ):ℂ)‖≤_
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      have sq := Real.sq_sqrt (by positivity : 0≤(k:ℝ)+1)
      by_contra! h
      have big:1<Real.sqrt ((k:ℝ)+1):=lt_of_le_of_lt (le_add_of_nonneg_left (Nat.cast_nonneg k)) h
      nlinarith only [sq,mul_pos (sub_pos.mpr big) (Real.sqrt_pos.mpr (by positivity : 0<(k:ℝ)+1)),h]
    have price (k a b:ℕ) : (∫y:ℝ,‖physicalGaussianPolynomial
        (C (hermiteStepCoeff k)*(normalizedHermite a*normalizedHermite b)) y‖) ≤ ((k:ℝ)+1)*Z := by
      have factor (y:ℝ):physicalGaussianPolynomial (C (hermiteStepCoeff k)*(normalizedHermite a*normalizedHermite b)) y=
          hermiteStepCoeff k*physicalGaussianPolynomial (normalizedHermite a*normalizedHermite b) y := by
        simp [physicalGaussianPolynomial,mul_assoc]
      simp_rw [factor,norm_mul]
      rw [integral_const_mul]
      exact mul_le_mul (normStep k) (physicalHermiteFactor_mixed a b) (integral_nonneg fun _↦norm_nonneg _) (by positivity)
    let U:=hermiteCreation H*H
    let Dn:=H*H.derivative
    have up : (∫y:ℝ,‖physicalGaussianPolynomial U y‖)≤((j:ℝ)+1)*Z := by
      dsimp only [U,H];rw [(normalizedHermite_ladders j).1,mul_assoc];exact price j (j+1) j
    have down : (∫y:ℝ,‖physicalGaussianPolynomial Dn y‖)≤((j:ℝ)+1)*Z := by
      cases j with
      | zero =>
        simp [Dn,H,normalizedHermite,hermiteFactorialNormalizer,hermiteMode_zero,physicalGaussianPolynomial,positiveZ]
      | succ k =>
        dsimp only [Dn,H]
        rw [(normalizedHermite_ladders k).2,mul_left_comm (normalizedHermite (k+1))]
        exact (price k (k+1) k).trans (mul_le_mul_of_nonneg_right (by push_cast;linarith) positiveZ)
    have point (y:ℝ):‖physicalGaussianPolynomial Q y‖≤‖physicalGaussianPolynomial Dn y‖+
        ‖physicalGaussianPolynomial U y‖ := by
      simpa only [physicalGaussianPolynomial,Q,Dn,U,Polynomial.eval_sub,sub_mul] using
        norm_sub_le (physicalGaussianPolynomial Dn y) (physicalGaussianPolynomial U y)
    have total:=integral_mono (physicalGaussianPolynomial_integrable _).norm
      ((physicalGaussianPolynomial_integrable _).norm.add (physicalGaussianPolynomial_integrable _).norm) point
    simp only [Pi.add_apply,integral_add (physicalGaussianPolynomial_integrable Dn).norm (physicalGaussianPolynomial_integrable U).norm] at total
    linarith
  have tail:=tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a:=x) (fun y _↦hdiff y)
    (physicalGaussianPolynomial_integrable Q).integrableOn (physicalGaussianPolynomial_integrable (H*H)).integrableOn
  have val:=integral_Iic_of_hasDerivAt_of_tendsto' (a:=x) (fun y _↦hdiff y)
    (physicalGaussianPolynomial_integrable Q).integrableOn tail
  rw [sub_zero] at val
  have sq : ‖physicalHermiteFactor j x‖^2 ≤ 2*((j:ℝ)+1)*Z := by
    calc
      _=‖physicalGaussianPolynomial (H*H) x‖ := by rw [←physicalHermiteFactor_square,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      _≤∫y in Set.Iic x,‖physicalGaussianPolynomial Q y‖ := by rw [←val];exact norm_integral_le_integral_norm _
      _≤∫y:ℝ,‖physicalGaussianPolynomial Q y‖ := by
        exact setIntegral_le_integral (physicalGaussianPolynomial_integrable Q).norm (ae_of_all _ fun _↦norm_nonneg _)
      _≤_ := boundD
  change ‖physicalHermiteFactor j x‖≤2*(1+Z)*((j:ℝ)+1)
  have base:0≤Z*((j:ℝ)+1):=mul_nonneg positiveZ (by positivity)
  nlinarith only [sq,sq_nonneg (‖physicalHermiteFactor j x‖-1), Nat.cast_nonneg (α:=ℝ) j,base]

end PhysicalHermitePointPrices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
