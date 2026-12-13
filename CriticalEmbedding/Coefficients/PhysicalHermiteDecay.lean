import CriticalEmbedding.Coefficients.PhysicalHermiteGram
import CriticalEmbedding.Endpoint.PhysicalHermiteTransport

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

section PhysicalHermiteDecay

open MeasureTheory MvPolynomial CriticalEmbedding.Correction.Phase1
  CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped LineDeriv

def physicalPolynomialValue (p:MvPolynomial (Fin n) ℂ) (x:Model) : ℂ :=
  eval (fun i ↦ (x i:ℂ)) p

private theorem physicalPolynomial_temperate (p:MvPolynomial (Fin n) ℂ) :
    Function.HasTemperateGrowth (physicalPolynomialValue p) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    rw [show physicalPolynomialValue (C z) = (fun _ : Model ↦ z) by funext y; simp [physicalPolynomialValue]]
    exact Function.HasTemperateGrowth.const z
  | add p q hp hq =>
    rw [show physicalPolynomialValue (p+q) = physicalPolynomialValue p + physicalPolynomialValue q by
      funext y; simp [physicalPolynomialValue]]
    exact hp.add hq
  | mul_X p i hp =>
    have hi:(fun x:Model ↦ (x i:ℂ)).HasTemperateGrowth :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth
    rw [show physicalPolynomialValue (p*X i) = physicalPolynomialValue p * (fun x : Model ↦ (x i:ℂ)) by
      funext y; simp [physicalPolynomialValue]]
    exact hp.mul hi

def physicalGaussianMode (p:MvPolynomial (Fin n) ℂ) : SchwartzMap Model ℂ :=
  let vacuum:SchwartzMap Model ℝ := polynomialGaussian (fun _:Model ↦ (1:ℝ))
    (fun x ↦ (1/4:ℝ)*‖x‖^2) (by fun_prop) (by fun_prop) (by norm_num : 0<(1/4:ℝ)) (fun _ ↦ le_rfl)
  SchwartzMap.smulLeftCLM ℂ (physicalPolynomialValue p) (vacuum.postcompCLM Complex.ofRealCLM)

theorem physicalGaussianMode_apply (p:MvPolynomial (Fin n) ℂ) (x:Model) :
    physicalGaussianMode p x=physicalPolynomialValue p x*(Real.exp (-‖x‖^2/4):ℂ) := by
  unfold physicalGaussianMode
  rw [SchwartzMap.smulLeftCLM_apply_apply (physicalPolynomial_temperate p)]
  change _ * ((1*Real.exp (-((1/4:ℝ)*‖x‖^2)):ℝ):ℂ)=_
  rw [one_mul,show -((1/4:ℝ)*‖x‖^2) = -‖x‖^2/4 by ring]

private theorem physicalPolynomialValue_partial (p:MvPolynomial (Fin n) ℂ) (i:Fin n) (x:Model) :
    fderiv ℝ (physicalPolynomialValue p) x (EuclideanSpace.single i 1)=physicalPolynomialValue (pderiv i p) x := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    rw [show physicalPolynomialValue (C z) = (fun _ : Model ↦ z) by funext y; simp [physicalPolynomialValue]]
    simp [physicalPolynomialValue]
  | add p q hp hq =>
    have add : physicalPolynomialValue (p+q)=(fun z:Model ↦ physicalPolynomialValue p z+physicalPolynomialValue q z) :=
      funext fun _ ↦ map_add _ _ _
    rw [add,fderiv_fun_add ((physicalPolynomial_temperate p).1.differentiable (by simp)).differentiableAt ((physicalPolynomial_temperate q).1.differentiable (by simp)).differentiableAt,
      ContinuousLinearMap.add_apply,hp,hq]
    simp [physicalPolynomialValue]
  | mul_X p j hp =>
    let proj:=Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜:=ℝ) j)
    have mul : physicalPolynomialValue (p*MvPolynomial.X j)=(fun z:Model ↦ physicalPolynomialValue p z*proj z) :=
      funext fun _ ↦ by simp [physicalPolynomialValue,proj]
    rw [mul,fderiv_fun_mul ((physicalPolynomial_temperate p).1.differentiable (by simp)).differentiableAt proj.differentiableAt,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      proj.fderiv,hp]
    by_cases same:i=j
    · subst j; simp [physicalPolynomialValue,proj,pderiv_mul,PiLp.single_apply,add_comm]
    · simp [physicalPolynomialValue,proj,pderiv_mul,pderiv_X_of_ne same,PiLp.single_apply,same,Ne.symm same]

def physicalGaussianHalfCoordinate (i:Fin n) (f:SchwartzMap Model ℂ) : SchwartzMap Model ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x:Model ↦ (x i:ℂ)/2) f

theorem physicalGaussianHalfCoordinate_apply (i:Fin n) (f:SchwartzMap Model ℂ) (x:Model) :
    physicalGaussianHalfCoordinate i f x=((x i:ℂ)/2)*f x := by
  have hg:(fun y:Model ↦ (y i:ℂ)/2).HasTemperateGrowth := by
    simp only [div_eq_mul_inv]
    exact (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth.mul (.const _)
  exact SchwartzMap.smulLeftCLM_apply_apply hg f x

theorem physicalGaussianMode_partial (p:MvPolynomial (Fin n) ℂ) (i:Fin n) :
    ∂_{EuclideanSpace.single i (1:ℝ)} (physicalGaussianMode p)=
      physicalGaussianMode (pderiv i p)-physicalGaussianHalfCoordinate i (physicalGaussianMode p) := by
  ext x
  let v:=EuclideanSpace.single i (1:ℝ)
  let scalar:=fun y:Model ↦ (Real.exp (-‖y‖^2/4):ℂ)
  let t:=fun y:Model ↦ ((-(1/4:ℝ))*‖y‖^2)
  have dg:=((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1/4:ℝ))).exp
  have composed:=Complex.ofRealCLM.hasFDerivAt.comp x dg
  have represented:scalar=Complex.ofRealCLM ∘ (fun y:Model ↦ Real.exp (t y)) := by
    funext y; change (Real.exp (-‖y‖^2/4):ℂ)=(Real.exp ((-(1/4:ℝ))*‖y‖^2):ℂ)
    rw [show -‖y‖^2/4=(-(1/4:ℝ))*‖y‖^2 by ring]
  have smoothScalar : DifferentiableAt ℝ scalar x := by rw [represented]; exact composed.differentiableAt
  have gDeriv:fderiv ℝ scalar x v=(-(x i:ℂ)/2)*scalar x := by
    rw [represented,composed.fderiv]
    simp [t,v,ContinuousLinearMap.comp_apply,EuclideanSpace.inner_single_right]
    <;> push_cast <;> ring
  have repr : (physicalGaussianMode p:Model→ℂ)=fun y ↦ physicalPolynomialValue p y*scalar y :=
    funext (physicalGaussianMode_apply p)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,repr,
    fderiv_fun_mul ((physicalPolynomial_temperate p).1.differentiable (by simp)).differentiableAt smoothScalar,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    show fderiv ℝ scalar x (EuclideanSpace.single i 1)=_ from gDeriv,
    physicalPolynomialValue_partial]
  change _ = physicalGaussianMode (pderiv i p) x-physicalGaussianHalfCoordinate i (physicalGaussianMode p) x
  rw [physicalGaussianHalfCoordinate_apply,physicalGaussianMode_apply,physicalGaussianMode_apply]
  dsimp [scalar]
  ring

def physicalIntegralPair (f g : SchwartzMap Model ℂ) : ℂ :=
  (SchwartzMap.integralCLM ℂ volume) (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g)

theorem physicalIntegralPair_apply (f g : SchwartzMap Model ℂ) :
    physicalIntegralPair f g = ∫x:Model,f x*g x := rfl

private theorem physicalIntegralPair_half (i:Fin n) (f g:SchwartzMap Model ℂ) :
    physicalIntegralPair (physicalGaussianHalfCoordinate i f) g=
      physicalIntegralPair f (physicalGaussianHalfCoordinate i g) := by
  apply integral_congr_ae
  filter_upwards with x
  change physicalGaussianHalfCoordinate i f x * g x=f x * physicalGaussianHalfCoordinate i g x
  simp only [physicalGaussianHalfCoordinate_apply]
  ring

private def physicalCreationTest (i:Fin n) (f:SchwartzMap Model ℂ) : SchwartzMap Model ℂ :=
  physicalGaussianHalfCoordinate i f-∂_{EuclideanSpace.single i (1:ℝ)} f

private def physicalAnnihilationTest (i:Fin n) (f:SchwartzMap Model ℂ) : SchwartzMap Model ℂ :=
  physicalGaussianHalfCoordinate i f+∂_{EuclideanSpace.single i (1:ℝ)} f

private theorem physicalIntegralPair_ladders (i:Fin n) (p:MvPolynomial (Fin n) ℂ)
    (f:SchwartzMap Model ℂ) :
    physicalIntegralPair (physicalGaussianMode (polynomialCreation i p)) f=
      physicalIntegralPair (physicalGaussianMode p) (physicalAnnihilationTest i f) ∧
    physicalIntegralPair (physicalGaussianMode (pderiv i p)) f=
      physicalIntegralPair (physicalGaussianMode p) (physicalCreationTest i f) := by
  let g:=physicalGaussianMode p
  let v:=EuclideanSpace.single i (1:ℝ)
  have diff : ∂_{v} g=physicalGaussianMode (pderiv i p)-physicalGaussianHalfCoordinate i g :=
    physicalGaussianMode_partial p i
  have annih : physicalGaussianMode (pderiv i p)=physicalGaussianHalfCoordinate i g+∂_{v} g := by
    rw [diff]; abel
  have create : physicalGaussianMode (polynomialCreation i p)=physicalGaussianHalfCoordinate i g-∂_{v} g := by
    rw [diff]
    ext x
    change physicalGaussianMode (polynomialCreation i p) x =
      physicalGaussianHalfCoordinate i g x-(physicalGaussianMode (pderiv i p) x-physicalGaussianHalfCoordinate i g x)
    simp only [physicalGaussianHalfCoordinate_apply,g,physicalGaussianMode_apply,physicalPolynomialValue,
      polynomialCreation,map_sub,map_mul,eval_X]
    ring
  have derivative : physicalIntegralPair g (∂_{v} f) = -physicalIntegralPair (∂_{v} g) f :=
    SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ:=volume) g f v
  have half:=physicalIntegralPair_half i g f
  constructor
  · rw [create]
    change physicalIntegralPair _ _=physicalIntegralPair g (physicalGaussianHalfCoordinate i f+∂_{v} f)
    simpa only [physicalIntegralPair,map_sub,map_add,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply]
      using (show physicalIntegralPair (physicalGaussianHalfCoordinate i g) f-physicalIntegralPair (∂_{v} g) f=
        physicalIntegralPair g (physicalGaussianHalfCoordinate i f)+physicalIntegralPair g (∂_{v} f) by rw [half,derivative]; ring)
  · rw [annih]
    change physicalIntegralPair _ _=physicalIntegralPair g (physicalGaussianHalfCoordinate i f-∂_{v} f)
    simpa only [physicalIntegralPair,map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
      using (show physicalIntegralPair (physicalGaussianHalfCoordinate i g) f+physicalIntegralPair (∂_{v} g) f=
        physicalIntegralPair g (physicalGaussianHalfCoordinate i f)-physicalIntegralPair g (∂_{v} f) by rw [half,derivative]; ring)

def physicalShiftedOscillator (f:SchwartzMap Model ℂ) : SchwartzMap Model ℂ :=
  f+∑i:Fin n,physicalCreationTest i (physicalAnnihilationTest i f)

theorem physicalIntegralPair_number (α:Fin n→ℕ) (f:SchwartzMap Model ℂ) :
    let g:=physicalGaussianMode (tensorHermiteMode α)
    physicalIntegralPair g (physicalShiftedOscillator f) =
      ((1+∑i,α i:ℕ):ℂ)*physicalIntegralPair g f := by
  classical
  intro g
  have one (i:Fin n) : physicalIntegralPair g (physicalCreationTest i (physicalAnnihilationTest i f))=
      (α i:ℂ)*physicalIntegralPair g f := by
    rw [←(physicalIntegralPair_ladders i (tensorHermiteMode α) (physicalAnnihilationTest i f)).2,
      ←(physicalIntegralPair_ladders i (pderiv i (tensorHermiteMode α)) f).1,
      polynomialNumber_tensorHermiteMode,←MvPolynomial.smul_eq_C_mul]
    have smul:physicalGaussianMode ((α i:ℂ) • tensorHermiteMode α)=(α i:ℂ) • g := by
      ext x
      simp [g,physicalGaussianMode_apply,physicalPolynomialValue,MvPolynomial.smul_eq_C_mul,mul_assoc]
    rw [smul]
    simp [physicalIntegralPair]
  have expand:physicalIntegralPair g (physicalShiftedOscillator f)=
      physicalIntegralPair g f+∑i,physicalIntegralPair g (physicalCreationTest i (physicalAnnihilationTest i f)) := by
    simp only [physicalShiftedOscillator,physicalIntegralPair,map_add,map_sum]
  rw [expand]
  simp only [one,←Finset.sum_mul]
  push_cast
  ring

/-- Applying the shifted harmonic oscillator to the forcing gives the exact polynomial
weight on each original Cartesian coefficient. The weighted square sum is the physical
Lebesgue squared norm of the resulting Schwartz field. -/
theorem physical_schwartz_hermite_weighted_squares :
    let Z:=Real.sqrt ((Real.sqrt (2*Real.pi))^n)
    ∃ B:HilbertBasis (Fin n→ℕ) ℂ (Lp ℂ 2 (volume:Measure Model)),
      (∀α,(B α:Model→ℂ)=ᵐ[volume] fun x↦((Z⁻¹:ℝ):ℂ)*
        MvPolynomial.eval (fun i↦(x i:ℂ)) (tensorHermiteMode α)*(Real.exp (-‖x‖^2/4):ℂ)) ∧
      ∀f:SchwartzMap Model ℂ,∀J:ℕ,∃g:SchwartzMap Model ℂ,
        (∀α,B.repr (g.toLp 2 volume) α=(((1+∑i,α i:ℕ):ℂ)^J)*B.repr (f.toLp 2 volume) α) ∧
        HasSum (fun α:Fin n→ℕ↦((((1+∑i,α i:ℕ):ℝ)^J)*‖B.repr (f.toLp 2 volume) α‖)^2)
          (‖g.toLp 2 volume‖^2) := by
  classical
  intro Z
  obtain ⟨B,original,_⟩:=physical_hermite_l2_basis (n:=n)
  refine ⟨B,original,?_⟩
  have read (α:Fin n→ℕ) (f:SchwartzMap Model ℂ) :
      B.repr (f.toLp 2 volume) α=((Z⁻¹:ℝ):ℂ)*physicalIntegralPair (physicalGaussianMode (tensorHermiteMode α)) f := by
    rw [B.repr_apply_apply,MeasureTheory.L2.inner_def,physicalIntegralPair_apply,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [original α,f.coeFn_toLp 2 volume] with x hx hf
    rw [hx,hf]
    simp only [physicalGaussianMode_apply,physicalPolynomialValue,RCLike.inner_apply,map_mul,
      Complex.conj_ofReal,physical_hermite_eval_conj]
    ring
  have step (α:Fin n→ℕ) (f:SchwartzMap Model ℂ) :
      B.repr ((physicalShiftedOscillator f).toLp 2 volume) α=
        ((1+∑i,α i:ℕ):ℂ)*B.repr (f.toLp 2 volume) α := by
    rw [read,read,physicalIntegralPair_number]
    ring
  intro f J
  let g:SchwartzMap Model ℂ:=(physicalShiftedOscillator^[J]) f
  have coeff (α:Fin n→ℕ) : B.repr (g.toLp 2 volume) α=
      (((1+∑i,α i:ℕ):ℂ)^J)*B.repr (f.toLp 2 volume) α := by
    dsimp only [g]
    induction J with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',step,ih,pow_succ];ring
  refine ⟨g,coeff,?_⟩
  have square: HasSum (fun α:Fin n→ℕ↦‖B.repr (g.toLp 2 volume) α‖^2) (‖g.toLp 2 volume‖^2) := by
    simpa using lp.hasSum_norm (p:=2) (by norm_num) (B.repr (g.toLp 2 volume))
  convert square using 1
  funext α
  rw [coeff,norm_mul,norm_pow,Complex.norm_natCast]
end PhysicalHermiteDecay

#print axioms physical_schwartz_hermite_weighted_squares

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
