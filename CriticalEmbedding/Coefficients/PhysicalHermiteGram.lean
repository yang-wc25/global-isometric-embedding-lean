import CriticalEmbedding.Coefficients.PhysicalHermiteMoments
import CriticalEmbedding.Endpoint.GaussianGrowingTail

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

section PhysicalHermiteGram

open MeasureTheory Polynomial CriticalEmbedding.Correction.Phase1

def physicalGaussianPolynomial (p : ℂ[X]) (x : ℝ) : ℂ :=
  p.eval (x:ℂ)*(Real.exp (-(1/2:ℝ)*x^2):ℂ)

theorem physicalGaussianPolynomial_integrable (p : ℂ[X]) :
    Integrable (physicalGaussianPolynomial p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).congr (ae_of_all _ fun x => by simp [physicalGaussianPolynomial,add_mul])
  | monomial m a =>
    have root := integrable_rpow_mul_exp_neg_mul_sq (b:=1/2) (by norm_num) (s:=(m:ℝ))
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m))
    have onReal : Integrable (fun x : ℝ ↦ x^m*Real.exp (-(1/2:ℝ)*x^2)) := by
      simpa only [Real.rpow_natCast] using root
    exact (onReal.ofReal.const_mul a).congr (ae_of_all _ fun x => by
      simp [physicalGaussianPolynomial,Polynomial.eval_monomial,mul_assoc])

private def physicalGaussianIntegral : ℂ[X] →ₗ[ℂ] ℂ where
  toFun p := ∫ x : ℝ, physicalGaussianPolynomial p x
  map_add' p q := by
    simpa only [physicalGaussianPolynomial,Polynomial.eval_add,add_mul] using
      integral_add (physicalGaussianPolynomial_integrable p) (physicalGaussianPolynomial_integrable q)
  map_smul' c p := by
    simp [physicalGaussianPolynomial,Polynomial.smul_eq_C_mul,mul_assoc,integral_const_mul]

/-- Creation and polynomial differentiation are adjoint for the physical
Gaussian density. The derivative of the full Gaussian product is integrable. -/
private theorem physicalGaussian_creation (p q : ℂ[X]) :
    physicalGaussianIntegral (hermiteCreation p*q) = physicalGaussianIntegral (p*q.derivative) := by
  let d : ℂ[X] := p*q.derivative-hermiteCreation p*q
  have gaussian (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Real.exp (-(1/2:ℝ)*y^2))
      ((-x)*Real.exp (-(1/2:ℝ)*x^2)) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul (-(1/2:ℝ))).exp using 1
    · rfl
    simp only [Pi.pow_apply,id_eq]
    ring
  have derivative (x : ℝ) : HasDerivAt (physicalGaussianPolynomial (p*q))
      (physicalGaussianPolynomial d x) x := by
    have product := ((p*q).hasDerivAt (x:ℂ)).comp_ofReal.mul (gaussian x).ofReal_comp
    convert product using 1
    · rfl
    dsimp only [physicalGaussianPolynomial,d,hermiteCreation]
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.derivative_mul,
      Polynomial.eval_add,Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  have zero : physicalGaussianIntegral d=0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable derivative (physicalGaussianPolynomial_integrable d)
      (physicalGaussianPolynomial_integrable (p*q))
  exact (sub_eq_zero.mp (show physicalGaussianIntegral (p*q.derivative)-
    physicalGaussianIntegral (hermiteCreation p*q)=0 by simpa only [d,map_sub] using zero)).symm

/-- The Gaussian integrals of the factorial-normalized Hermite modes in one
physical coordinate, with the unnormalized volume in the diagonal constant. -/
theorem physical_normalized_hermite_gram (m n₀ : ℕ) :
    (∫ x : ℝ, ((normalizedHermite m).eval (x:ℂ)*(normalizedHermite n₀).eval (x:ℂ))*
      (Real.exp (-(1/2:ℝ)*x^2):ℂ)) =
      if m=n₀ then ((Real.sqrt (2*Real.pi):ℝ):ℂ) else 0 := by
  let H := normalizedHermite
  let G := physicalGaussianIntegral
  let Z : ℂ := (Real.sqrt (2*Real.pi):ℝ)
  have hzero : H 0=1 := by simp [H,normalizedHermite,hermiteFactorialNormalizer,hermiteMode_zero]
  have scalar (c : ℂ) (p : ℂ[X]) : G (Polynomial.C c*p)=c*G p := by
    simpa only [Polynomial.smul_eq_C_mul,smul_eq_mul,RingHom.id_apply] using G.map_smul c p
  have nz (j : ℕ) : hermiteStepCoeff j ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (show 0<(j:ℝ)+1 by positivity)).ne'
  have vacuum : G 1=Z := by
    change (∫ x : ℝ, physicalGaussianPolynomial 1 x) = _
    simp only [physicalGaussianPolynomial,Polynomial.eval_one,one_mul,integral_complex_ofReal,
      integral_gaussian]
    rw [show Real.pi/(1/2:ℝ) = 2*Real.pi by ring]
  have boundary (j : ℕ) : G (H (j+1)*H 0)=0 := by
    have equal := physicalGaussian_creation (H j) (H 0)
    change G (hermiteCreation (H j)*H 0)=G (H j*(H 0).derivative) at equal
    rw [(normalizedHermite_ladders j).1,hzero,Polynomial.derivative_one,mul_zero,map_zero,mul_assoc] at equal
    rw [hzero]
    exact (mul_eq_zero.mp (show hermiteStepCoeff j*G (H (j+1)*1)=0 from
      (scalar _ _).symm.trans equal)).resolve_left (nz j)
  have lower (i j : ℕ) : hermiteStepCoeff i*G (H (i+1)*H (j+1)) =
      hermiteStepCoeff j*G (H i*H j) := by
    have equal := physicalGaussian_creation (H i) (H (j+1))
    change G (hermiteCreation (H i)*H (j+1))=G (H i*(H (j+1)).derivative) at equal
    rw [(normalizedHermite_ladders i).1,(normalizedHermite_ladders j).2,
      mul_assoc,mul_left_comm (H i)] at equal
    exact (scalar _ _).symm.trans (equal.trans (scalar _ _))
  have gram (i j : ℕ) : G (H i*H j) = if i=j then Z else 0 := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => simpa [hzero] using vacuum
      | succ j => simpa [mul_comm] using boundary j
    | succ i ih =>
      cases j with
      | zero => simpa using boundary i
      | succ j =>
        have step := lower i j
        rw [ih] at step
        by_cases ij : i=j
        · subst j
          simp only [if_pos rfl] at step ⊢
          exact mul_left_cancel₀ (nz i) step
        · simp only [if_neg ij,mul_zero] at step
          simpa [ij] using (mul_eq_zero.mp step).resolve_left (nz i)
  change (∫ x : ℝ, ((H m).eval (x:ℂ)*(H n₀).eval (x:ℂ))*
    (Real.exp (-(1/2:ℝ)*x^2):ℂ)) = if m=n₀ then Z else 0
  simpa only [G,physicalGaussianIntegral,LinearMap.coe_mk,AddHom.coe_mk,
    physicalGaussianPolynomial,Polynomial.eval_mul] using gram m n₀


/-- The product law of the same Euclidean volume turns the one-coordinate
Gaussian Gram into the Gram of the finite-dimensional tensor modes. -/
theorem physical_tensor_hermite_gram (α δ : Fin n → ℕ) :
    (∫ x : Model, (MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α)*
      MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode δ))*
        (Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ)) =
    if α=δ then ((Real.sqrt (2*Real.pi):ℝ):ℂ)^n else 0 := by
  classical
  let word := fun (k : Fin n → ℕ) (x : Model) ↦ MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode k)
  let one := fun i (t : ℝ) ↦ ((normalizedHermite (α i)).eval (t:ℂ)*
      (normalizedHermite (δ i)).eval (t:ℂ))*(Real.exp (-(1/2:ℝ)*t^2):ℂ)
  have tensor (k : Fin n → ℕ) (x : Model) :
      word k x = ∏ i, (normalizedHermite (k i)).eval (x i : ℂ) := by
    let assign := MvPolynomial.aeval (R:=ℂ) (fun i : Fin n ↦ (x i:ℂ))
    change assign (∏ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)
      (normalizedHermite (k i))) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simpa only [assign,MvPolynomial.aeval_X,Polynomial.coe_aeval_eq_eval] using
      (Polynomial.aeval_algHom_apply assign (MvPolynomial.X i) (normalizedHermite (k i))).symm
  have exponential (x : Model) :
      (Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ) = ∏ i, (Real.exp (-(1/2:ℝ)*(x i)^2):ℂ) := by
    rw [EuclideanSpace.real_norm_sq_eq,Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod]
  have physical (x : Model) : word α x*word δ x*(Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ) =
      ∏ i, one i (x i) := by
    rw [tensor,tensor,exponential,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib] <;> rfl
  change (∫ x : Model, word α x*word δ x*(Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ)) = _
  simp_rw [physical]
  have fubini : (∫ x : Model, ∏ i, one i (x i)) = ∏ i, ∫ t : ℝ, one i t := by
    exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp'
      (fun x : Fin n→ℝ ↦ ∏ i, one i (x i))).trans (integral_fin_nat_prod_volume_eq_prod one)
  rw [fubini]
  have entries (i : Fin n) : (∫ t : ℝ, one i t) =
      if α i=δ i then ((Real.sqrt (2*Real.pi):ℝ):ℂ) else 0 := physical_normalized_hermite_gram _ _
  simp_rw [entries]
  by_cases same : α=δ
  · simp [same]
  · obtain ⟨i,hi⟩ : ∃ i, α i ≠ δ i := by
      by_contra! all
      exact same (funext all)
    simp only [if_neg same]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Each coefficient of a finite physical Hermite superposition is recovered by
the integral against its same tensor mode, with the full Gaussian volume. -/
theorem physical_finite_hermite_coefficient (s : Finset (Fin n→ℕ)) (c : (Fin n→ℕ)→ℂ) (δ : Fin n→ℕ) :
    let test := fun (α : Fin n→ℕ) (x : Model) ↦
      MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α)
    (∫ x : Model, ((∑ α∈s,c α*test α x)*test δ x)*(Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ)) =
      if δ∈s then c δ*((Real.sqrt (2*Real.pi):ℝ):ℂ)^n else 0 := by
  classical
  intro test
  let f := fun α (x : Model) ↦ (test α x*test δ x)*(Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ)
  have separated (α) (x : Model) : f α x =
      ∏ i, physicalGaussianPolynomial (normalizedHermite (α i)*normalizedHermite (δ i)) (x i) := by
    let assign := MvPolynomial.aeval (R:=ℂ) (fun i : Fin n ↦ (x i:ℂ))
    have ev (k : Fin n → ℕ) : test k x=∏i,(normalizedHermite (k i)).eval (x i:ℂ) := by
      change assign (∏i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) (normalizedHermite (k i)))=_
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i _
      simpa only [assign,MvPolynomial.aeval_X,Polynomial.coe_aeval_eq_eval] using
        (Polynomial.aeval_algHom_apply assign (MvPolynomial.X i) (normalizedHermite (k i))).symm
    dsimp only [f]
    rw [ev,ev,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod,
      ←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
    simp only [physicalGaussianPolynomial,Polynomial.eval_mul]
  have integrable (α) : Integrable (f α) := by
    let g := fun i t ↦ physicalGaussianPolynomial (normalizedHermite (α i)*normalizedHermite (δ i)) t
    have tree : Integrable (fun x : Fin n→ℝ ↦ ∏i,g i (x i)) :=
      Integrable.fintype_prod_dep (fun i ↦ physicalGaussianPolynomial_integrable _)
    rw [show f α = _ from funext (separated α)]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integrable_comp_of_integrable tree
  have combine (x : Model) : ((∑α∈s,c α*test α x)*test δ x)*(Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ) =
      ∑α∈s,c α*f α x := by simp only [Finset.sum_mul,mul_assoc,f]
  simp_rw [combine]
  rw [integral_finsetSum s (fun α _ ↦ (integrable α).const_mul (c α))]
  have one (α) : (∫ x : Model, c α*f α x) =
      if α=δ then c δ*((Real.sqrt (2*Real.pi):ℝ):ℂ)^n else 0 := by
    rw [integral_const_mul,show (∫ x : Model,f α x)=_ from physical_tensor_hermite_gram α δ]
    split_ifs with same
    · rw [same]
    · exact mul_zero _
  simp_rw [one]
  simp

open scoped FourierTransform RealInnerProductSpace

/-- Both the mass and the normalization of the Cartesian evaluation are real. -/
theorem physical_hermite_real_eval (k : ℕ) (x : ℝ) :
    ∃s : ℝ,(normalizedHermite k).eval (x:ℂ)=(s:ℂ) := by
  let p : ℝ[X] := Polynomial.C (Real.sqrt (k.factorial:ℝ))⁻¹ *
    (Polynomial.hermite k).map (Int.castRingHom ℝ)
  have mapped : p.map Complex.ofRealHom=normalizedHermite k := by
    have cmp : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := Subsingleton.elim _ _
    simp [p,normalizedHermite,hermiteFactorialNormalizer,hermiteMode,Polynomial.map_map,cmp]
  refine ⟨p.eval x,?_⟩
  rw [←mapped]
  exact Polynomial.eval_map_apply (p:=p) (f:=Complex.ofRealHom) x

theorem physical_hermite_eval_product (α : Fin n→ℕ) (x : Model) :
    MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α)=
      ∏i,(normalizedHermite (α i)).eval (x i:ℂ) := by
  let assign := MvPolynomial.aeval (R:=ℂ) (fun i : Fin n ↦ (x i:ℂ))
  change assign (∏i,Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)
    (normalizedHermite (α i))) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [assign,MvPolynomial.aeval_X,Polynomial.coe_aeval_eq_eval] using
    (Polynomial.aeval_algHom_apply assign (MvPolynomial.X i) (normalizedHermite (α i))).symm

theorem physical_hermite_eval_conj (α : Fin n→ℕ) (x : Model) :
    (starRingEnd ℂ) (MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α))=
      MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α) := by
  rw [physical_hermite_eval_product,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨s,read⟩:=physical_hermite_real_eval (α i) (x i)
  rw [read,Complex.conj_ofReal]

/-- Lebesgue-square-integrable physical fields synthesized from arbitrary
square-summable Cartesian occupations. The factors in the displayed field
are the original Hermite evaluations, the square root of the Gaussian
density, and its exact volume normalization. -/
theorem physical_hermite_l2_synthesis :
    let Z := Real.sqrt ((Real.sqrt (2*Real.pi))^n)
    let packet := fun (α : Fin n → ℕ) (x : Model) ↦
      ((Z⁻¹:ℝ):ℂ)*MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α)*
        (Real.exp (-‖x‖^2/4):ℂ)
    ∃ B : (Fin n → ℕ) → Lp ℂ 2 (volume : Measure Model),
      (∀ α, (B α : Model→ℂ) =ᵐ[volume] packet α) ∧ Orthonormal ℂ B ∧
      ∃ synth : lp (fun _ : Fin n → ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Model),
        ∀ coeff, HasSum (fun α ↦ coeff α • B α) (synth coeff) := by
  classical
  intro Z packet
  let H := fun (α : Fin n → ℕ) (x : Model) ↦ MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α)
  let weight := fun (x : Model) ↦ (Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ)
  let scale : ℂ := ((Z⁻¹:ℝ):ℂ)^2
  have zpos : 0<Z := Real.sqrt_pos.mpr (pow_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) _)
  have tidy : scale*((Real.sqrt (2*Real.pi):ℝ):ℂ)^n=1 := by
    have exactSq : Z^2=(Real.sqrt (2*Real.pi))^n := Real.sq_sqrt (by positivity)
    have zcast : (↑Z:ℂ)^2=((Real.sqrt (2*Real.pi):ℝ):ℂ)^n := by exact_mod_cast exactSq
    dsimp only [scale]
    rw [←zcast,Complex.ofReal_inv,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr zpos.ne'))]
  have factor (α : Fin n→ℕ) (x : Model) : H α x=∏i,(normalizedHermite (α i)).eval (x i:ℂ) :=
    physical_hermite_eval_product α x
  have realH (α) (x : Model) : (starRingEnd ℂ) (H α x)=H α x := physical_hermite_eval_conj α x
  have square (x : Model) :
      (Real.exp (-‖x‖^2/4):ℂ)*(Real.exp (-‖x‖^2/4):ℂ)=weight x := by
    rw [←Complex.ofReal_mul,←Real.exp_add]
    dsimp only [weight]
    congr 2
    ring
  have paired (α δ) (x : Model) : inner ℂ (packet α x) (packet δ x) =
      scale*((H α x*H δ x)*weight x) := by
    change inner ℂ (((Z⁻¹:ℝ):ℂ)*H α x*(Real.exp (-‖x‖^2/4):ℂ))
      (((Z⁻¹:ℝ):ℂ)*H δ x*(Real.exp (-‖x‖^2/4):ℂ))=_
    simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal,realH]
    rw [←square]
    dsimp only [scale]
    ring
  have regular (α) : Continuous (packet α) := by
    change Continuous (fun x : Model ↦ ((Z⁻¹:ℝ):ℂ)*H α x*(Real.exp (-‖x‖^2/4):ℂ))
    simp_rw [factor]
    fun_prop
  have integrable (α) : MemLp (packet α) 2 (volume : Measure Model) := by
    apply (memLp_two_iff_integrable_sq_norm (regular α).aestronglyMeasurable).mpr
    have diag : Integrable (fun x : Model ↦ (H α x*H α x)*weight x) := by
      by_contra bad
      have value := physical_tensor_hermite_gram α α
      change (∫ x : Model,(H α x*H α x)*weight x)=_ at value
      rw [integral_undef bad,if_pos rfl] at value
      exact (pow_ne_zero n (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne')) value.symm
    have ii : Integrable (fun x : Model ↦ inner ℂ (packet α x) (packet α x)) := by
      simp_rw [paired]
      exact diag.const_mul scale
    simpa [inner_self_eq_norm_sq_to_K,norm_pow] using ii.norm
  let B := fun α ↦ (integrable α).toLp (packet α)
  have exposed (α) : (B α:Model→ℂ) =ᵐ[volume] packet α := (integrable α).coeFn_toLp
  have orth : Orthonormal ℂ B := by
    rw [orthonormal_iff_ite]
    intro α δ
    rw [MeasureTheory.L2.inner_def]
    calc
      _ = ∫ x : Model, inner ℂ (packet α x) (packet δ x) := by
        apply integral_congr_ae
        filter_upwards [exposed α,exposed δ] with x a b
        rw [a,b]
      _ = scale*(if α=δ then ((Real.sqrt (2*Real.pi):ℝ):ℂ)^n else 0) := by
        simp_rw [paired]
        rw [integral_const_mul]
        exact congrArg (scale*·) (physical_tensor_hermite_gram α δ)
      _ = _ := by split_ifs <;> simp only [tidy,mul_zero]
  exact ⟨B,exposed,orth,orth.orthogonalFamily.linearIsometry,fun coeff ↦ by
    simpa only [LinearIsometry.toSpanSingleton_apply] using orth.orthogonalFamily.hasSum_linearIsometry coeff⟩

open FourierTransform in
private theorem physical_integrable_fourier_unique (f : Model→ℂ) (hf : Integrable f)
    (zero : 𝓕 f=0) : ∀ᵐ x ∂(volume : Measure Model), f x=0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g smooth support
  have sc : HasCompactSupport (Complex.ofRealCLM ∘ g) := support.comp_left rfl
  let q : SchwartzMap Model ℂ := sc.toSchwartzMap (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  let inv : SchwartzMap Model ℂ := 𝓕⁻ q
  have recovers : 𝓕 (inv : Model→ℂ) = (q:Model→ℂ) := by
    change ((𝓕 (𝓕⁻ q) : SchwartzMap Model ℂ) : Model→ℂ)=(q:Model→ℂ)
    rw [FourierTransform.fourier_fourierInv_eq]
  have pairing : (∫x:Model,𝓕 (inv:Model→ℂ) x * f x) =
      ∫x:Model,inv x * 𝓕 f x := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L:=innerₗ Model) Real.continuous_fourierChar continuous_inner inv.integrable hf
  rw [recovers,zero] at pairing
  have killed : (∫x:Model,q x*f x)=0 := by simpa using pairing
  have point (x : Model) : g x • f x = q x*f x := by
    change g x • f x = (g x:ℂ)*f x
    rw [Complex.real_smul]
  simpa only [point] using killed

/-- The original Cartesian Hermite functions constitute a complete basis of physical
Lebesgue L². In particular the coefficients of any Schwartz forcing reconstruct that
same forcing in L². -/
theorem physical_hermite_l2_basis :
    let Z := Real.sqrt ((Real.sqrt (2*Real.pi))^n)
    ∃ B : HilbertBasis (Fin n→ℕ) ℂ (Lp ℂ 2 (volume : Measure Model)),
      (∀ α, (B α : Model→ℂ) =ᵐ[volume] fun x ↦
        ((Z⁻¹:ℝ):ℂ)*MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α)*
          (Real.exp (-‖x‖^2/4):ℂ)) ∧
      ∀ f : SchwartzMap Model ℂ, HasSum (fun α ↦ (B.repr (f.toLp 2 volume) α) • B α) (f.toLp 2 volume) := by
  classical
  intro Z
  obtain ⟨B,exposed,orth,_⟩:=physical_hermite_l2_synthesis (n:=n)
  let val := fun (q : MvPolynomial (Fin n) ℂ) (x : Model) ↦ MvPolynomial.eval (fun i ↦ (x i:ℂ)) q
  let fourth := fun x : Model ↦ (Real.exp (-‖x‖^2/4):ℂ)
  let eighth := fun x : Model ↦ (Real.exp (-(1/8:ℝ)*‖x‖^2):ℂ)
  have two (x:Model) : eighth x*eighth x=fourth x := by
    dsimp only [eighth,fourth]
    rw [←Complex.ofReal_mul,←Real.exp_add]
    congr 2
    ring
  have zpos : 0<Z := Real.sqrt_pos.mpr (pow_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) _)
  have spanTest : (Submodule.span ℂ (Set.range B))ᗮ=⊥ := by
    apply le_antisymm _ bot_le
    intro F hF
    change F=0
    let test := fun q (x : Model) ↦ val q x*(fourth x*F x)
    let vanish : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
      { carrier:= {q | Integrable (test q) ∧ (∫x:Model,test q x)=0}
        zero_mem':=by simp [test,val]
        add_mem':=by
          rintro a b ⟨ia,ha⟩ ⟨ib,hb⟩
          have adds : test (a+b)=test a+test b := by funext x; simp [test,val,add_mul]
          change Integrable (test (a+b)) ∧ (∫x:Model,test (a+b) x)=0
          rw [adds]
          exact ⟨ia.add ib,by simp only [Pi.add_apply,integral_add ia ib,ha,hb,add_zero]⟩
        smul_mem':=by
          rintro c a ⟨ia,ha⟩
          have scalar : test (c • a)=fun x ↦ c*test a x := by funext x; simp [test,val,MvPolynomial.smul_eq_C_mul,mul_assoc]
          change Integrable (test (c • a)) ∧ (∫x:Model,test (c • a) x)=0
          rw [scalar,integral_const_mul,ha,mul_zero]
          exact ⟨ia.const_mul c,rfl⟩ }
    have modes (α) : tensorHermiteMode α∈vanish := by
      have zero : inner ℂ (B α) F=0 := hF (B α) (Submodule.subset_span ⟨α,rfl⟩)
      have same : test (tensorHermiteMode α) =ᵐ[volume] fun x ↦ (Z:ℂ)*inner ℂ (B α x) (F x) := by
        filter_upwards [exposed α] with x eq
        rw [eq]
        change val (tensorHermiteMode α) x * (fourth x * F x) = (Z:ℂ) * inner ℂ (((Z⁻¹:ℝ):ℂ)*val (tensorHermiteMode α) x*fourth x) (F x)
        dsimp only [val,fourth]
        simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal,physical_hermite_eval_conj]
        rw [Complex.ofReal_inv]
        field_simp [Complex.ofReal_ne_zero.mpr zpos.ne'] <;> ring
      change Integrable (test (tensorHermiteMode α)) ∧ (∫x:Model, test (tensorHermiteMode α) x)=0
      refine ⟨((MeasureTheory.L2.integrable_inner (𝕜:=ℂ) (B α) F).const_mul (Z:ℂ)).congr same.symm,?_⟩
      rw [integral_congr_ae same,integral_const_mul,←MeasureTheory.L2.inner_def,zero,mul_zero]
    have allPolys (q : MvPolynomial (Fin n) ℂ) : q∈vanish := by
      have sp : Submodule.span ℂ (tensorHermiteMode (ι:=Fin n) '' {a | ∑i,a i≤q.totalDegree}) ≤ vanish :=
        Submodule.span_le.mpr (by rintro _ ⟨a,_,rfl⟩; exact modes a)
      rw [tensorHermiteMode_span_totalDegree] at sp
      exact sp ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl)
    have i8 : Integrable (fun x:Model ↦ eighth x*F x) := by
      have gs := integrable_floor_gaussian n (by norm_num : 0<(1/4:ℝ))
      have fs := (memLp_two_iff_integrable_sq_norm (Lp.memLp F).aestronglyMeasurable).mp (Lp.memLp F)
      apply (gs.add fs).mono' ((show Continuous eighth by dsimp [eighth];fun_prop).aestronglyMeasurable.mul (Lp.memLp F).aestronglyMeasurable)
      filter_upwards [] with x
      have sq : ‖eighth x‖^2=Real.exp (-(1/4:ℝ)*‖x‖^2) := by
        dsimp only [eighth]
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),sq,←Real.exp_add]
        congr 1
        ring
      change ‖eighth x*F x‖≤Real.exp (-(1/4:ℝ)*‖x‖^2)+‖F x‖^2
      rw [norm_mul,←sq]
      nlinarith only [sq_nonneg (‖eighth x‖-‖F x‖),sq_nonneg ‖eighth x‖,sq_nonneg ‖F x‖]
    have vanishFour := physical_gaussian_moments_fourier_zero (fun x:Model ↦ eighth x*F x) i8
      (1/8) (by norm_num) (fun w k ↦ by
        let q : MvPolynomial (Fin n) ℂ := ∑ i,MvPolynomial.C ((w i : ℝ):ℂ)*MvPolynomial.X i
        have seen (x:Model) : val q x = ((inner ℝ x w:ℝ):ℂ) := by
          simp [val,q,PiLp.inner_apply,RCLike.inner_apply,mul_comm]
        have mom := (allPolys (q^k)).2
        change (∫x:Model,val (q^k) x*(fourth x*F x))=0 at mom
        change (∫x:Model,((inner ℝ x w:ℝ):ℂ)^k*(eighth x*(eighth x*F x)))=0
        simpa only [←mul_assoc (eighth _) (eighth _),two,
          show ∀x,val (q^k) x=val q x^k from fun x ↦ map_pow _ _ _,seen] using mom)
    have fourthFour : 𝓕 (fun x:Model ↦ fourth x*F x)=0 := by
      have eq : (fun x:Model ↦ (Real.exp (-(1/8:ℝ)*‖x‖^2):ℂ)*(eighth x*F x))=(fun x ↦ fourth x*F x) :=
        funext fun x ↦ by change eighth x*(eighth x*F x)=_;rw [←mul_assoc,two]
      rw [←eq]
      exact vanishFour
    have int4 := (allPolys 1).1
    have killed := physical_integrable_fourier_unique (fun x:Model ↦ fourth x*F x)
      (by simpa [test,val] using int4) fourthFour
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [killed] with x hx
    exact (mul_eq_zero.mp hx).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  let basis := HilbertBasis.mkOfOrthogonalEqBot orth spanTest
  refine ⟨basis,?_,fun f ↦ basis.hasSum_repr (f.toLp 2 volume)⟩
  intro α
  simpa only [basis,HilbertBasis.coe_mkOfOrthogonalEqBot] using exposed α

end PhysicalHermiteGram

#print axioms physical_normalized_hermite_gram
#print axioms physical_tensor_hermite_gram
#print axioms physical_finite_hermite_coefficient
#print axioms physical_hermite_l2_synthesis
#print axioms physical_hermite_l2_basis

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
