import CriticalEmbedding.Endpoint.PrimaryGaussianRecursion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The original complex covector of a finite Gaussian transport wave

The physical variable is x, the Gaussian variable is (x-z)/d and the
polynomial variable is sqrt(2m)(x-z)/d. Differentiating in x distinguishes
the carrier scale d² from the spatial scale d. The matrix H may be complex.
Only transpose symmetry is used in differentiating its quadratic form.
-/
noncomputable section

open MvPolynomial Set Filter GlobalEmbedding.Paper
open scoped BigOperators Matrix ContDiff Classical
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport

variable {n : ℕ}
private abbrev Domain (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev PolynomialColumn (n : ℕ) := Fin n → MvPolynomial (Fin n) ℂ

/-- Physical offset measured in units of the width d. -/
def primaryOffset (z : Domain n) (d : ℝ) (x : Domain n) := d⁻¹ • (x-z)

/-- Polynomial coordinate in which the finite transport equations were solved. -/
def primaryNormalized (m : ℝ) (z : Domain n) (d : ℝ) (x : Domain n) :=
  Real.sqrt (2*m) • primaryOffset z d x

/-- Physical site associated to one point of the polynomial coordinate space. -/
def primaryObserver (m : ℝ) (z : Domain n) (d : ℝ) (Y : Domain n) :=
  z+(d*(Real.sqrt (2*m))⁻¹) • Y

theorem primaryNormalized_eq (m : ℝ) (z : Domain n) (d : ℝ) (x : Domain n) :
    primaryNormalized m z d x = (Real.sqrt (2*m)/d) • (x-z) := by
  rw [primaryNormalized,primaryOffset,smul_smul,div_eq_mul_inv]

theorem primaryNormalized_observer (m : ℝ) (z : Domain n) (d : ℝ) (hm : 0<m) (hd : 0<d) (Y : Domain n) :
    primaryNormalized m z d (primaryObserver m z d Y)=Y := by
  rw [primaryNormalized_eq,primaryObserver,add_sub_cancel_left,smul_smul]
  have ht : 0<Real.sqrt (2*m) := Real.sqrt_pos.2 (by positivity)
  rw [show (Real.sqrt (2*m)/d)*(d*(Real.sqrt (2*m))⁻¹)=1 by field_simp [hd.ne',ht.ne'],one_smul]

theorem primaryObserver_normalized (m : ℝ) (z : Domain n) (d : ℝ) (hm : 0<m) (hd : 0<d) (x : Domain n) :
    primaryObserver m z d (primaryNormalized m z d x)=x := by
  rw [primaryObserver,primaryNormalized_eq,smul_smul]
  have ht : 0<Real.sqrt (2*m) := Real.sqrt_pos.2 (by positivity)
  rw [show (d*(Real.sqrt (2*m))⁻¹)*(Real.sqrt (2*m)/d)=1 by field_simp [hd.ne',ht.ne'],one_smul]
  abel

private def complexCoordinate (i : Fin n) : Domain n →L[ℝ] ℂ :=
  Complex.ofRealCLM ∘L PiLp.proj 2 (fun _ : Fin n => ℝ) i

private theorem coordinate_basis (i l : Fin n) :
    complexCoordinate i (EuclideanSpace.basisFun (Fin n) ℝ l) = if i=l then 1 else 0 := by
  by_cases h : i=l
  · subst i
    simp [complexCoordinate,EuclideanSpace.basisFun_apply,PiLp.single_apply]
  · simp [complexCoordinate,EuclideanSpace.basisFun_apply,PiLp.single_apply,h,Ne.symm h]

private def affineCoordinate (a : ℝ) (z x : Domain n) (i : Fin n) : ℂ :=
  complexCoordinate i (a • (x-z))

private theorem affineCoordinate_smooth (a : ℝ) (z : Domain n) (i : Fin n) :
    ContDiff ℝ ∞ (fun x => affineCoordinate a z x i) :=
  (complexCoordinate i).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul a)

private theorem affineCoordinate_fderiv (a : ℝ) (z x : Domain n) (i l : Fin n) :
    fderiv ℝ (fun y => affineCoordinate a z y i) x (EuclideanSpace.basisFun (Fin n) ℝ l) =
      (a:ℂ)*(if i=l then 1 else 0) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ l
  have hs : HasFDerivAt (fun y : Domain n => y-z) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const z
  have h := (complexCoordinate i).hasFDerivAt.comp x (hs.const_smul a)
  change fderiv ℝ ((complexCoordinate i) ∘ (a • (fun y : Domain n => y-z))) x e = _
  rw [h.fderiv]
  change complexCoordinate i (a • e)=_
  rw [map_smul,Complex.real_smul,coordinate_basis]

private theorem derivative_mul {f g : Domain n → ℂ} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (x h : Domain n) :
    fderiv ℝ (fun y => f y*g y) x h =
      fderiv ℝ f x h * g x + f x * fderiv ℝ g x h := by
  rw [fderiv_fun_mul (sf.differentiable (by simp) x) (sg.differentiable (by simp) x)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

private theorem derivative_add {f g : Domain n → ℂ} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (x h : Domain n) :
    fderiv ℝ (fun y => f y+g y) x h = fderiv ℝ f x h + fderiv ℝ g x h := by
  rw [fderiv_fun_add (sf.differentiable (by simp) x) (sg.differentiable (by simp) x)] <;> rfl

private theorem derivative_const_mul {f : Domain n → ℂ} (c : ℂ) (sf : ContDiff ℝ ∞ f) (x h : Domain n) :
    fderiv ℝ (fun y => c*f y) x h = c*fderiv ℝ f x h := by
  rw [derivative_mul (contDiff_const (c:=c)) sf]
  simp only [fderiv_const_apply,ContinuousLinearMap.zero_apply,zero_mul,zero_add]

/-- Real differentiation of complex polynomials evaluated in a fixed affine
Cartesian chart. It includes constants and polynomials with arbitrary complex
coefficients. -/
def primaryPolynomial (a : ℝ) (z : Domain n) (p : MvPolynomial (Fin n) ℂ) (x : Domain n) :=
  eval (affineCoordinate a z x) p

theorem primaryPolynomial_smooth (a : ℝ) (z : Domain n) (p : MvPolynomial (Fin n) ℂ) :
    ContDiff ℝ ∞ (primaryPolynomial a z p) := by
  change ContDiff ℝ ∞ (fun x => eval (affineCoordinate a z x) p)
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [primaryPolynomial,eval_C] using (contDiff_const (c:=c) : ContDiff ℝ ∞ (fun _ : Domain n => c))
  | add p q hp hq =>
    simpa only [primaryPolynomial,map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [primaryPolynomial,map_mul,eval_X] using hp.mul (affineCoordinate_smooth a z i)

theorem primaryPolynomial_fderiv_basis (a : ℝ) (z : Domain n) (p : MvPolynomial (Fin n) ℂ)
    (x : Domain n) (l : Fin n) :
    fderiv ℝ (primaryPolynomial a z p) x (EuclideanSpace.basisFun (Fin n) ℝ l) =
      (a:ℂ)*primaryPolynomial a z (pderiv l p) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have eq : primaryPolynomial a z (C c) = fun _ => c := by
      funext y
      simp only [primaryPolynomial,eval_C]
    rw [eq]
    simp only [primaryPolynomial,pderiv_C,map_zero,fderiv_const_apply,ContinuousLinearMap.zero_apply,mul_zero]
  | add p q hp hq =>
    have f : primaryPolynomial a z (p+q) = fun y => primaryPolynomial a z p y+primaryPolynomial a z q y :=
      funext fun _ => map_add _ _ _
    rw [f,derivative_add (primaryPolynomial_smooth a z p) (primaryPolynomial_smooth a z q),hp,hq,map_add]
    simp only [primaryPolynomial,map_add,mul_add]
  | mul_X p i hp =>
    have f : primaryPolynomial a z (p*X i) = fun y => primaryPolynomial a z p y*affineCoordinate a z y i := by
      funext y
      simp only [primaryPolynomial,map_mul,eval_X]
    rw [f,derivative_mul (primaryPolynomial_smooth a z p) (affineCoordinate_smooth a z i),hp,affineCoordinate_fderiv,pderiv_mul]
    by_cases h : i=l
    · subst i
      simp only [pderiv_X_self,primaryPolynomial,map_mul,map_add,map_one,eval_X,eq_self,ite_true,mul_one]
      ring
    · simp only [pderiv_X_of_ne h,primaryPolynomial,map_mul,map_add,map_zero,eval_X,if_neg h,mul_zero,add_zero]
      ring

/-- Actual polynomial of the complex quadratic phase before the factor 1/2. -/
def primaryQuadratic (H : Matrix (Fin n) (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ i,X i*linearPhaseRow (H i)

theorem linearPhaseRow_eval (h : Fin n → ℂ) (y : Fin n → ℂ) :
    eval y (linearPhaseRow h)=∑ i,h i*y i := by
  simp only [linearPhaseRow,map_sum,map_mul,eval_C,eval_X]

theorem primaryQuadratic_eval (H : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) :
    eval y (primaryQuadratic H)=∑ i,∑ j,H i j*y i*y j := by
  simp only [primaryQuadratic,map_sum,map_mul,eval_X,linearPhaseRow_eval,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem linearPhaseRow_pderiv (h : Fin n → ℂ) (l : Fin n) :
    pderiv l (linearPhaseRow h) = C (h l) := by
  simp only [linearPhaseRow,map_sum,pderiv_C_mul]
  rw [Finset.sum_eq_single l]
  · rw [pderiv_X_self,mul_one]
  · intro i _ hi
    rw [pderiv_X_of_ne hi,mul_zero]
  · simp

/-- Transpose symmetry, rather than positivity or a reality condition, identifies
the two contributions obtained by differentiating the physical quadratic phase. -/
theorem primaryQuadratic_pderiv (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.transpose=H) (l : Fin n) :
    pderiv l (primaryQuadratic H)=linearPhaseRow (H l)+linearPhaseRow (H l) := by
  have symm (i : Fin n) : H i l=H l i := congrFun (congrFun hH l) i
  simp only [primaryQuadratic,map_sum,pderiv_mul,linearPhaseRow_pderiv,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single l]
    · rw [pderiv_X_self,one_mul]
    · intro i _ hi
      rw [pderiv_X_of_ne hi,zero_mul]
    · simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [symm i,mul_comm]

/-- The exponent before multiplication by i; its quadratic part is evaluated
with the original Gaussian offset and its linear part has wavelength d². -/
def primaryPhase (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (x : Domain n) : ℂ :=
  (ξ (x-z):ℂ)/(d:ℂ)^2 + primaryPolynomial d⁻¹ z (primaryQuadratic H) x / 2

def primaryCarrier (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (x : Domain n) : ℂ :=
  Complex.exp (Complex.I*primaryPhase H ξ z d x)

/-- This is the original complex exponential, with both slots evaluated at
(x-z)/d. Its imaginary quadratic part controls the damping without being
altered by the polynomial-coordinate normalization. -/
theorem primaryCarrier_eq_exp (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (x : Domain n) :
    primaryCarrier H ξ z d x = Complex.exp (Complex.I*((ξ (x-z):ℂ)/(d:ℂ)^2 +
      (∑ i,∑ j,H i j*(primaryOffset z d x i:ℂ)*(primaryOffset z d x j:ℂ))/2)) := by
  simp only [primaryCarrier,primaryPhase,primaryPolynomial,primaryQuadratic_eval] <;> rfl

private theorem covector_linear_smooth (ξ : StrongDual ℝ (Domain n)) (z : Domain n) :
    ContDiff ℝ ∞ (fun x : Domain n => (ξ (x-z):ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (ξ.contDiff.comp (contDiff_id.sub contDiff_const))

private theorem covector_linear_fderiv (ξ : StrongDual ℝ (Domain n)) (z x h : Domain n) :
    fderiv ℝ (fun y => (ξ (y-z):ℂ)) x h = (ξ h:ℂ) := by
  have base : HasFDerivAt (fun y : Domain n => y-z) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const z
  exact congrArg (fun L : Domain n →L[ℝ] ℂ => L h)
    (Complex.ofRealCLM.hasFDerivAt.comp x (ξ.hasFDerivAt.comp x base)).fderiv

theorem primaryPhase_smooth (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) : ContDiff ℝ ∞ (primaryPhase H ξ z d) :=
  ((covector_linear_smooth ξ z).div_const _).add ((primaryPolynomial_smooth d⁻¹ z (primaryQuadratic H)).div_const 2)

theorem primaryCarrier_smooth (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) : ContDiff ℝ ∞ (primaryCarrier H ξ z d) :=
  (contDiff_const.mul (primaryPhase_smooth H ξ z d)).cexp

private theorem derivative_div_const (c : ℂ) {f : Domain n → ℂ} (sf : ContDiff ℝ ∞ f) (x h : Domain n) :
    fderiv ℝ (fun y => f y/c) x h = fderiv ℝ f x h / c := by
  simp only [div_eq_mul_inv]
  rw [derivative_mul sf contDiff_const,fderiv_const_apply,ContinuousLinearMap.zero_apply,mul_zero,add_zero]

theorem primaryPhase_fderiv_basis (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (hH : H.transpose=H) (x : Domain n) (l : Fin n) :
    fderiv ℝ (primaryPhase H ξ z d) x (EuclideanSpace.basisFun (Fin n) ℝ l) =
      (ξ (EuclideanSpace.basisFun (Fin n) ℝ l):ℂ)/(d:ℂ)^2 +
      (d:ℂ)⁻¹ * eval (fun j => (primaryOffset z d x j:ℂ)) (linearPhaseRow (H l)) := by
  change fderiv ℝ (fun y => (ξ (y-z):ℂ)/(d:ℂ)^2 + primaryPolynomial d⁻¹ z (primaryQuadratic H) y/2) x _=_
  rw [derivative_add ((covector_linear_smooth ξ z).div_const _)
    ((primaryPolynomial_smooth d⁻¹ z (primaryQuadratic H)).div_const _)]
  rw [derivative_div_const _ (covector_linear_smooth ξ z),covector_linear_fderiv,
    derivative_div_const _ (primaryPolynomial_smooth d⁻¹ z (primaryQuadratic H)),primaryPolynomial_fderiv_basis,
    primaryQuadratic_pderiv H hH,Complex.ofReal_inv]
  simp only [primaryPolynomial,map_add]
  let v := eval (fun j => (primaryOffset z d x j:ℂ)) (linearPhaseRow (H l))
  change _+((d:ℂ)⁻¹*(v+v))/2 = _ + (d:ℂ)⁻¹*v
  ring

theorem primaryCarrier_fderiv_basis (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (hH : H.transpose=H) (x : Domain n) (l : Fin n) :
    fderiv ℝ (primaryCarrier H ξ z d) x (EuclideanSpace.basisFun (Fin n) ℝ l) =
      primaryCarrier H ξ z d x*(Complex.I*((ξ (EuclideanSpace.basisFun (Fin n) ℝ l):ℂ)/(d:ℂ)^2 +
        (d:ℂ)⁻¹*eval (fun j => (primaryOffset z d x j:ℂ)) (linearPhaseRow (H l)))) := by
  let f := fun y => Complex.I*primaryPhase H ξ z d y
  have sf : ContDiff ℝ ∞ f := contDiff_const.mul (primaryPhase_smooth H ξ z d)
  have h := (sf.differentiable (by simp) x).hasFDerivAt.cexp.fderiv
  change fderiv ℝ (fun y => Complex.exp (f y)) x _=_
  rw [h,ContinuousLinearMap.smul_apply,smul_eq_mul]
  dsimp only [f]
  rw [derivative_const_mul Complex.I (primaryPhase_smooth H ξ z d),primaryPhase_fderiv_basis H ξ z d hH] <;> rfl

/-- The polynomial amplitude evaluated at the actual point of the normalized
Cartesian frame. -/
def primaryAmplitude (m : ℝ) (z : Domain n) (d : ℝ) (p : MvPolynomial (Fin n) ℂ) (x : Domain n) :=
  eval (fun j => (primaryNormalized m z d x j:ℂ)) p

theorem primaryAmplitude_eq_polynomial (m : ℝ) (z : Domain n) (d : ℝ) (p : MvPolynomial (Fin n) ℂ) :
    primaryAmplitude m z d p = primaryPolynomial (Real.sqrt (2*m)/d) z p := by
  funext x
  simp only [primaryAmplitude,primaryPolynomial,primaryNormalized_eq] <;> rfl

theorem primaryAmplitude_smooth (m : ℝ) (z : Domain n) (d : ℝ) (p : MvPolynomial (Fin n) ℂ) :
    ContDiff ℝ ∞ (primaryAmplitude m z d p) := by
  rw [primaryAmplitude_eq_polynomial]
  exact primaryPolynomial_smooth _ _ _

theorem primaryAmplitude_fderiv_basis (m : ℝ) (z : Domain n) (d : ℝ) (p : MvPolynomial (Fin n) ℂ)
    (x : Domain n) (l : Fin n) :
    fderiv ℝ (primaryAmplitude m z d p) x (EuclideanSpace.basisFun (Fin n) ℝ l) =
      ((Real.sqrt (2*m):ℂ)/(d:ℂ))*primaryAmplitude m z d (pderiv l p) x := by
  rw [primaryAmplitude_eq_polynomial,primaryAmplitude_eq_polynomial,primaryPolynomial_fderiv_basis,Complex.ofReal_div]

private theorem normalized_linear_row (m : ℝ) (h : Fin n → ℂ) (z : Domain n) (d : ℝ) (x : Domain n) :
    eval (fun j => (primaryNormalized m z d x j:ℂ)) (linearPhaseRow h) =
      (Real.sqrt (2*m):ℂ)*eval (fun j => (primaryOffset z d x j:ℂ)) (linearPhaseRow h) := by
  rw [linearPhaseRow_eval,linearPhaseRow_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : (primaryNormalized m z d x i:ℂ)=(Real.sqrt (2*m):ℂ)*(primaryOffset z d x i:ℂ) := by
    change (((Real.sqrt (2*m))*(primaryOffset z d x i):ℝ):ℂ)=_
    rw [Complex.ofReal_mul]
  rw [e]
  ring

/-- Reading the exact polynomial envelope in the normalized frame gives
the derivative of the amplitude plus the quadratic-phase derivative.
This step cancels only sqrt(2m); the matrix remains the original H. -/
theorem primaryAmplitude_envelope (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (z : Domain n)
    (d : ℝ) (p : MvPolynomial (Fin n) ℂ) (hm : 0<m) (x : Domain n) (l : Fin n) :
    primaryAmplitude m z d (envelopeRow m H l p) x =
      (Real.sqrt (2*m):ℂ)*primaryAmplitude m z d (pderiv l p) x +
      Complex.I*eval (fun j => (primaryOffset z d x j:ℂ)) (linearPhaseRow (H l))*primaryAmplitude m z d p x := by
  have ht : (Real.sqrt (2*m):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  simp only [primaryAmplitude,envelopeRow,map_add,map_mul,eval_C,normalized_linear_row]
  field_simp [ht] <;> ring

/-- One actual cotangent column of the physical packet. All components use
the same phase and are multiplied by the original w²=d⁴. -/
def singlePrimaryCovector (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (f : PolynomialColumn n) (x : Domain n) (i : Fin n) : ℂ :=
  (d:ℂ)^4*(primaryCarrier H ξ z d x*primaryAmplitude m z d (f i) x)

theorem singlePrimaryCovector_apply (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (f : PolynomialColumn n) (x : Domain n) (i : Fin n) :
    singlePrimaryCovector m H ξ z d f x i =
      (d:ℂ)^4*primaryCarrier H ξ z d x*eval (fun j => (primaryNormalized m z d x j:ℂ)) (f i) := by
  simp only [singlePrimaryCovector,primaryAmplitude,mul_assoc]

theorem singlePrimaryCovector_smooth_component (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (f : PolynomialColumn n) (i : Fin n) :
    ContDiff ℝ ∞ (fun y => singlePrimaryCovector m H ξ z d f y i) :=
  contDiff_const.mul ((primaryCarrier_smooth H ξ z d).mul (primaryAmplitude_smooth m z d (f i)))

theorem singlePrimaryCovector_smooth (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (f : PolynomialColumn n) :
    ContDiff ℝ ∞ (singlePrimaryCovector m H ξ z d f) :=
  contDiff_pi.mpr (singlePrimaryCovector_smooth_component m H ξ z d f)

/-- Physical, unmodulated coordinate derivative. Differentiating d⁴ exp(iφ)
at the carrier wavelength d² leaves d²; the first envelope has an additional
d. Both terms retain the same complex multiplier. -/
theorem singlePrimaryCovector_fderiv_basis (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (f : PolynomialColumn n) (hm : 0<m) (hd : 0<d) (hH : H.transpose=H)
    (x : Domain n) (i l : Fin n) :
    fderiv ℝ (fun y => singlePrimaryCovector m H ξ z d f y i) x (EuclideanSpace.basisFun (Fin n) ℝ l) =
      (d:ℂ)^2*primaryCarrier H ξ z d x*(Complex.I*(ξ (EuclideanSpace.basisFun (Fin n) ℝ l):ℂ)*
        eval (fun j => (primaryNormalized m z d x j:ℂ)) (f i)+(d:ℂ)*
        eval (fun j => (primaryNormalized m z d x j:ℂ)) (envelopeRow m H l (f i))) := by
  have cd : (d:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hd.ne'
  change fderiv ℝ (fun y => (d:ℂ)^4*(primaryCarrier H ξ z d y*primaryAmplitude m z d (f i) y)) x _ =
    (d:ℂ)^2*primaryCarrier H ξ z d x*(Complex.I*(ξ (EuclideanSpace.basisFun (Fin n) ℝ l):ℂ)*
      primaryAmplitude m z d (f i) x+(d:ℂ)*primaryAmplitude m z d (envelopeRow m H l (f i)) x)
  rw [derivative_const_mul _ ((primaryCarrier_smooth H ξ z d).mul (primaryAmplitude_smooth m z d (f i))),
    derivative_mul (primaryCarrier_smooth H ξ z d) (primaryAmplitude_smooth m z d (f i)),
    primaryCarrier_fderiv_basis H ξ z d hH,primaryAmplitude_fderiv_basis,primaryAmplitude_envelope m H z d (f i) hm]
  field_simp [cd] <;> ring

theorem singlePrimaryCovector_at_observer (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (f : PolynomialColumn n) (hm : 0<m) (hd : 0<d) (Y : Domain n) (i : Fin n) :
    singlePrimaryCovector m H ξ z d f (primaryObserver m z d Y) i =
      (d:ℂ)^4*primaryCarrier H ξ z d (primaryObserver m z d Y)*eval (fun j => (Y j:ℂ)) (f i) := by
  rw [singlePrimaryCovector_apply,primaryNormalized_observer m z d hm hd]

section Superposition

private theorem waveValue_constant_mul {A : Type*} (t c : ℂ) (g : A → ℂ) (vs : List A) :
    waveValue t (fun f => c*g f) vs = c*waveValue t g vs := by
  induction vs with
  | nil => simp only [waveValue,mul_zero]
  | cons f rest ih =>
    rw [waveValue,waveValue,ih]
    simp only [smul_eq_mul]
    ring

private theorem waveValue_smooth_rows {A : Type*} (t : ℂ) (g : A → Domain n → ℂ) (vs : List A)
    (reg : ∀ f ∈ vs,ContDiff ℝ ∞ (g f)) :
    ContDiff ℝ ∞ (fun x => waveValue t (fun f => g f x) vs) := by
  induction vs with
  | nil => exact contDiff_const
  | cons f rest ih =>
    exact ((reg f (List.mem_cons_self ..)).const_smul (t^rest.length)).add
      (ih (fun h hh => reg h (List.mem_cons_of_mem _ hh)))

private theorem waveValue_fderiv_rows {A : Type*} (t : ℂ) (g : A → Domain n → ℂ) (vs : List A)
    (reg : ∀ f ∈ vs,ContDiff ℝ ∞ (g f)) (x h : Domain n) :
    fderiv ℝ (fun y => waveValue t (fun f => g f y) vs) x h =
      waveValue t (fun f => fderiv ℝ (g f) x h) vs := by
  induction vs with
  | nil => simp only [waveValue,fderiv_const_apply,ContinuousLinearMap.zero_apply]
  | cons f rest ih =>
    have sr := fun a ha => reg a (List.mem_cons_of_mem f ha)
    have st := waveValue_smooth_rows t g rest sr
    have sf := reg f (List.mem_cons_self ..)
    change fderiv ℝ (fun y => t^rest.length*g f y+waveValue t (fun a => g a y) rest) x h =
      t^rest.length*fderiv ℝ (g f) x h + waveValue t (fun a => fderiv ℝ (g a) x h) rest
    rw [derivative_add (contDiff_const.mul sf) st,derivative_const_mul _ sf,ih sr]

/-- Finite covector with the very descending coefficient list and powers
used by the transport recurrence. This includes the empty superposition. -/
def finitePrimaryCovector (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (vs : List (PolynomialColumn n)) (x : Domain n) (i : Fin n) : ℂ :=
  waveValue (d:ℂ) (fun f => singlePrimaryCovector m H ξ z d f x i) vs

theorem finitePrimaryCovector_smooth_component (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ)
    (ξ : StrongDual ℝ (Domain n)) (z : Domain n) (d : ℝ) (vs : List (PolynomialColumn n)) (i : Fin n) :
    ContDiff ℝ ∞ (fun y => finitePrimaryCovector m H ξ z d vs y i) :=
  waveValue_smooth_rows (d:ℂ) _ vs (fun f _ => singlePrimaryCovector_smooth_component m H ξ z d f i)

theorem finitePrimaryCovector_smooth (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (vs : List (PolynomialColumn n)) : ContDiff ℝ ∞ (finitePrimaryCovector m H ξ z d vs) :=
  contDiff_pi.mpr (finitePrimaryCovector_smooth_component m H ξ z d vs)

theorem finitePrimaryCovector_apply (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (vs : List (PolynomialColumn n)) (x : Domain n) (i : Fin n) :
    finitePrimaryCovector m H ξ z d vs x i = (d:ℂ)^4*primaryCarrier H ξ z d x*
      waveValue (d:ℂ) (fun f => eval (fun j => (primaryNormalized m z d x j:ℂ)) (f i)) vs := by
  simp only [finitePrimaryCovector,singlePrimaryCovector_apply,waveValue_constant_mul]

theorem finitePrimaryCovector_fderiv_basis (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (vs : List (PolynomialColumn n)) (hm : 0<m) (hd : 0<d) (hH : H.transpose=H)
    (x : Domain n) (i l : Fin n) :
    fderiv ℝ (fun y => finitePrimaryCovector m H ξ z d vs y i) x (EuclideanSpace.basisFun (Fin n) ℝ l) =
      (d:ℂ)^2*primaryCarrier H ξ z d x*waveValue (d:ℂ)
        (fun f => Complex.I*(ξ (EuclideanSpace.basisFun (Fin n) ℝ l):ℂ)*
          eval (fun j => (primaryNormalized m z d x j:ℂ)) (f i) + (d:ℂ)*
          eval (fun j => (primaryNormalized m z d x j:ℂ)) (envelopeRow m H l (f i))) vs := by
  change fderiv ℝ (fun y => waveValue (d:ℂ) (fun f => singlePrimaryCovector m H ξ z d f y i) vs) x _=_
  rw [waveValue_fderiv_rows (d:ℂ) (fun f y => singlePrimaryCovector m H ξ z d f y i) vs
    (fun f _ => singlePrimaryCovector_smooth_component m H ξ z d f i)]
  simp only [singlePrimaryCovector_fderiv_basis m H ξ z d _ hm hd hH,waveValue_constant_mul]

theorem finitePrimaryCovector_at_observer (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (vs : List (PolynomialColumn n)) (hm : 0<m) (hd : 0<d) (Y : Domain n) (i : Fin n) :
    finitePrimaryCovector m H ξ z d vs (primaryObserver m z d Y) i = (d:ℂ)^4*
      primaryCarrier H ξ z d (primaryObserver m z d Y)*waveValue (d:ℂ) (fun f => eval (fun j => (Y j:ℂ)) (f i)) vs := by
  rw [finitePrimaryCovector_apply,primaryNormalized_observer m z d hm hd]

/-- Derivative is still taken in the original physical chart and then evaluated
at this observer. No derivative of the change of variable enters this
pointwise reading. -/
theorem finitePrimaryCovector_fderiv_at_observer (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ (Domain n))
    (z : Domain n) (d : ℝ) (vs : List (PolynomialColumn n)) (hm : 0<m) (hd : 0<d)
    (hH : H.transpose=H) (Y : Domain n) (i l : Fin n) :
    fderiv ℝ (fun y => finitePrimaryCovector m H ξ z d vs y i) (primaryObserver m z d Y)
        (EuclideanSpace.basisFun (Fin n) ℝ l) =
      (d:ℂ)^2*primaryCarrier H ξ z d (primaryObserver m z d Y)*waveValue (d:ℂ)
        (fun f => Complex.I*(ξ (EuclideanSpace.basisFun (Fin n) ℝ l):ℂ)*eval (fun j => (Y j:ℂ)) (f i) +
          (d:ℂ)*eval (fun j => (Y j:ℂ)) (envelopeRow m H l (f i))) vs := by
  rw [finitePrimaryCovector_fderiv_basis m H ξ z d vs hm hd hH,primaryNormalized_observer m z d hm hd]

end Superposition
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
