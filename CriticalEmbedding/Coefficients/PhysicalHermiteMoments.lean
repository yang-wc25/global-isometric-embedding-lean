import CriticalEmbedding.Foundations.Target
import CriticalEmbedding.Correction.Phase1.HermiteTensorSpan
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Nat.Choose.Sum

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

section PhysicalHermiteUniqueness

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

theorem physical_gaussian_moments_fourier_zero {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (f : V → ℂ) (integrable : Integrable f)
    (a : ℝ) (positive : 0 < a)
    (moments : ∀ w : V, ∀ k : ℕ, (∫ x : V,
      ((inner ℝ x w : ℝ) : ℂ)^k*((Real.exp (-a*‖x‖^2) : ℂ)*f x)) = 0) :
    𝓕 (fun x : V ↦ (Real.exp (-a*‖x‖^2) : ℂ)*f x) = 0 := by
  let g := fun x : V ↦ (Real.exp (-a*‖x‖^2) : ℂ)*f x
  have sg : AEStronglyMeasurable g (volume : Measure V) :=
    (show Continuous (fun x : V ↦ (Real.exp (-a*‖x‖^2) : ℂ)) by fun_prop).aestronglyMeasurable.mul integrable.aestronglyMeasurable
  have ng (x : V) : ‖g x‖ = Real.exp (-a*‖x‖^2)*‖f x‖ := by
    simp only [g,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  change 𝓕 g = 0
  funext w
  let c : ℂ := ((-2*Real.pi : ℝ) : ℂ)*Complex.I
  let Z := fun x : V ↦ c*((inner ℝ x w : ℝ):ℂ)
  let D := ‖c‖*‖w‖
  have zbound (x : V) : ‖Z x‖ ≤ D*‖x‖ := by
    rw [show ‖Z x‖ = ‖c‖*|inner ℝ x w| by simp [Z,Complex.norm_real,Real.norm_eq_abs]]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x w) (norm_nonneg c)).trans_eq (by
      dsimp only [D]; ring)
  let term := fun (k : ℕ) (x : V) ↦ (Z x)^k/(k.factorial:ℂ)*g x
  let bound := fun (k : ℕ) (x : V) ↦ ‖Z x‖^k/(k.factorial:ℝ)*‖g x‖
  have sums (x : V) : HasSum (fun k ↦ bound k x) (Real.exp ‖Z x‖ * ‖g x‖) := by
    simpa only [bound,Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp ‖Z x‖).mul_right ‖g x‖
  have payable : Integrable (fun x ↦ ∑' k, bound k x) := by
    rw [show (fun x ↦ ∑' k, bound k x) = (fun x ↦ Real.exp ‖Z x‖*‖g x‖) from
      funext (fun x ↦ (sums x).tsum_eq)]
    have major := integrable.norm.const_mul (Real.exp (D^2/(4*a)))
    apply major.mono' ((show Continuous (fun x : V ↦ Real.exp ‖Z x‖) by dsimp [Z]; fun_prop).aestronglyMeasurable.mul sg.norm)
    filter_upwards [] with x
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),ng,
      ← mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have first := add_le_add (zbound x) (le_refl (-a*‖x‖^2))
    apply first.trans
    apply (le_div_iff₀ (show 0<4*a by positivity)).mpr
    nlinarith only [sq_nonneg (2*a*‖x‖-D)]
  have interchange : HasSum (fun k ↦ ∫ x : V, term k x)
      (∫ x : V, Complex.exp (Z x)*g x) :=
    hasSum_integral_of_dominated_convergence bound
      (fun k ↦ (show Continuous (fun x : V ↦ (Z x)^k/(k.factorial:ℂ)) by dsimp [Z]; fun_prop).aestronglyMeasurable.mul sg)
      (fun k ↦ ae_of_all _ (fun x ↦ by simp [term,bound,norm_pow]))
      (ae_of_all _ (fun x ↦ (sums x).summable)) payable
      (ae_of_all _ (fun x ↦ by simpa only [term,Complex.exp_eq_exp_ℂ] using
        (NormedSpace.expSeries_div_hasSum_exp (Z x)).mul_right (g x)))
  have coeff (k : ℕ) : (∫ x : V, term k x) = 0 := by
    have formula (x : V) : term k x = (c^k/(k.factorial:ℂ))*
        (((inner ℝ x w : ℝ):ℂ)^k*g x) := by
      dsimp [term,Z]; rw [mul_pow]; ring
    have hz : (∫ x : V, ((inner ℝ x w : ℝ):ℂ)^k*g x) = 0 := moments w k
    simp_rw [formula]
    rw [integral_const_mul,hz,mul_zero]
  have zero := interchange.tsum_eq.symm
  simp only [coeff,tsum_zero] at zero
  rw [Real.fourier_eq']
  change (∫ x : V, Complex.exp (((-2*Real.pi*inner ℝ x w : ℝ):ℂ)*Complex.I)*g x) = 0
  have character (x : V) : Z x = ((-2*Real.pi*inner ℝ x w : ℝ):ℂ)*Complex.I := by
    dsimp only [Z,c]
    push_cast
    ring
  simpa only [character] using zero

/-- Directional polynomial moments of a Gaussian-weighted physical field
determine the whole field. The exponential series of each Fourier
character is integrated against the same Gaussian and the original
field. The bound also applies to every continuous integrable field. -/
theorem physical_gaussian_directional_moments_unique {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (f : V → ℂ) (continuous : Continuous f) (integrable : Integrable f)
    (a : ℝ) (positive : 0 < a)
    (moments : ∀ w : V, ∀ k : ℕ, (∫ x : V,
      ((inner ℝ x w : ℝ) : ℂ)^k*((Real.exp (-a*‖x‖^2) : ℂ)*f x)) = 0) :
    f = 0 := by
  let g := fun x : V ↦ (Real.exp (-a*‖x‖^2) : ℂ)*f x
  have sg : Continuous g := by dsimp [g]; fun_prop
  have ng (x : V) : ‖g x‖ = Real.exp (-a*‖x‖^2)*‖f x‖ := by
    simp only [g,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have ig : Integrable g := integrable.mono sg.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [ng]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr positive.le) (sq_nonneg _))))
  have vanished : 𝓕 g = 0 := physical_gaussian_moments_fourier_zero f integrable a positive moments
  have fi : Integrable (𝓕 g) := by rw [vanished]; simp
  have inverse := sg.fourierInv_fourier_eq ig fi
  have zeroG : g = 0 := by
    rw [← inverse, vanished]
    funext y
    simp [Real.fourierInv_eq]
  funext x
  have eq := congrFun zeroG x
  exact (mul_eq_zero.mp (show (Real.exp (-a*‖x‖^2):ℂ)*f x=0 from eq)).resolve_left
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

open CriticalEmbedding.Correction.Phase1 in
/-- The coefficients here are integrals of the physical Schwartz function
against the tensor Hermite polynomials with the Gaussian at the specified
scale. Their joint kernel is zero. -/
theorem physical_tensor_hermite_moments_unique
    (f : SchwartzMap Model ℂ) (a : ℝ) (positive : 0<a)
    (moments : ∀ α : Fin n → ℕ, (∫ x : Model,
      MvPolynomial.eval (fun i ↦ (x i : ℂ)) (tensorHermiteMode α)*
        ((Real.exp (-a*‖x‖^2):ℂ)*f x)) = 0) : f = 0 := by
  classical
  let g := fun x : Model ↦ (Real.exp (-a*‖x‖^2):ℂ)*f x
  let value := fun (p : MvPolynomial (Fin n) ℂ) (x : Model) ↦
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) p
  have smooth (p : MvPolynomial (Fin n) ℂ) : Function.HasTemperateGrowth (value p) := by
    induction p using MvPolynomial.induction_on with
    | C z => simp [value]
    | add p q hp hq => simpa [value,Pi.add_def] using hp.add hq
    | mul_X p i hp =>
      have hi : (fun x : Model ↦ (x i : ℂ)).HasTemperateGrowth :=
        (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth
      simpa [value,Pi.mul_def] using hp.mul hi
  have testIntegrable (p : MvPolynomial (Fin n) ℂ) : Integrable (fun x ↦ value p x*g x) := by
    let product := SchwartzMap.smulLeftCLM ℂ (value p) f
    have seen (x : Model) : product x = value p x*f x :=
      SchwartzMap.smulLeftCLM_apply_apply (smooth p) f x
    apply product.integrable.mono
      ((smooth p).1.continuous.mul (show Continuous g by dsimp [g]; fun_prop)).aestronglyMeasurable
    filter_upwards [] with x
    change ‖value p x*((Real.exp (-a*‖x‖^2):ℂ)*f x)‖ ≤ ‖product x‖
    rw [seen,mul_left_comm (value p x) _ (f x),norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr positive.le) (sq_nonneg _)))
  let test : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun p ↦ ∫ x : Model, value p x*g x
      map_add' := fun p q ↦ by
        simp only [value,map_add,add_mul]
        exact integral_add (testIntegrable p) (testIntegrable q)
      map_smul' := fun z p ↦ by
        simp [value,MvPolynomial.smul_eq_C_mul,mul_assoc,integral_const_mul] }
  have polynomial (p : MvPolynomial (Fin n) ℂ) : test p = 0 := by
    have generated : Submodule.span ℂ (tensorHermiteMode (ι:=Fin n) ''
        {α | ∑ i, α i ≤ p.totalDegree}) ≤ test.ker := Submodule.span_le.mpr (by
      rintro _ ⟨α,_,rfl⟩
      exact moments α)
    rw [tensorHermiteMode_span_totalDegree] at generated
    exact generated ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl)
  have vanish := physical_gaussian_directional_moments_unique (f:Model→ℂ) f.continuous f.integrable a positive
    (fun w k ↦ by
      let P : MvPolynomial (Fin n) ℂ := ∑ i, MvPolynomial.C ((w i : ℝ):ℂ)*MvPolynomial.X i
      have evaluated (x : Model) : value P x = ((inner ℝ x w : ℝ):ℂ) := by
        simp [value,P,PiLp.inner_apply,RCLike.inner_apply,mul_comm]
      change (∫ x : Model, ((inner ℝ x w : ℝ):ℂ)^k*g x) = 0
      have zero := polynomial (P^k)
      change (∫ x : Model, value (P^k) x*g x) = 0 at zero
      simpa only [show ∀x, value (P^k) x = value P x^k from fun x ↦ map_pow _ _ _,evaluated] using zero)
  ext x
  exact congrFun vanish x

end PhysicalHermiteUniqueness

#print axioms physical_gaussian_directional_moments_unique
#print axioms physical_tensor_hermite_moments_unique

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
