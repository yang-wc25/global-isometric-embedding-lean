import CriticalEmbedding.Installation.TangentPrimitive
import CriticalEmbedding.Installation.PulseCompanion
import CriticalEmbedding.Installation.TangentGramJets

/-! # The actual tangent position for a slow-and-angular profile

The same old dual tangent lift is multiplied by a true profile H(x,θ(x)).
Spatial derivatives of H, derivatives of the lowered covector and the old
coordinate Hessian are retained in the slow strain. This supplies the
chain rule needed for the pulse companion beyond a sine-only profile.
-/

noncomputable section
open Filter
open scoped Topology ContDiff
open CriticalEmbedding.Installation.TangentPrimitive

namespace CriticalEmbedding.Installation.ParameterizedTangent

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def reading (H : E × ℝ → ℝ) (θ : E → ℝ) (x : E) : ℝ := H (x,θ x)

def spatialDerivative (H : E × ℝ → ℝ) (θ : E → ℝ) (x v : E) : ℝ :=
  fderiv ℝ H (x,θ x) (v,0)

def angularDerivative (H : E × ℝ → ℝ) (θ : E → ℝ) (x : E) : ℝ :=
  deriv (fun t => H (x,t)) (θ x)

omit [FiniteDimensional ℝ E] in
theorem angularDerivative_eq (H : E × ℝ → ℝ) (θ : E → ℝ) (x : E)
    (hH : DifferentiableAt ℝ H (x,θ x)) :
    angularDerivative H θ x = fderiv ℝ H (x,θ x) (0,1) := by
  have hh := hH.hasFDerivAt.comp_hasDerivAt (θ x)
    ((hasDerivAt_const (θ x) x).prodMk (hasDerivAt_id (θ x)))
  change deriv (H ∘ fun t : ℝ => (x,t)) (θ x) = _
  exact hh.deriv

omit [FiniteDimensional ℝ E] in
theorem reading_fderiv (H : E × ℝ → ℝ) (θ : E → ℝ) (x v : E)
    (hH : DifferentiableAt ℝ H (x,θ x)) (hθ : DifferentiableAt ℝ θ x) :
    fderiv ℝ (reading H θ) x v = spatialDerivative H θ x v +
      angularDerivative H θ x * fderiv ℝ θ x v := by
  have hc := hH.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hθ.hasFDerivAt)
  simp only [id_eq] at hc
  change fderiv ℝ (H ∘ fun y => (y,θ y)) x v = _
  rw [hc.fderiv, angularDerivative_eq H θ x hH]
  change fderiv ℝ H (x,θ x) (v,fderiv ℝ θ x v) = _
  have hv : (v,fderiv ℝ θ x v) = (v,(0:ℝ)) +
      (fderiv ℝ θ x v) • ((0:E),(1:ℝ)) := by ext <;> simp
  rw [hv, map_add, map_smul]
  change spatialDerivative H θ x v + fderiv ℝ θ x v *
    fderiv ℝ H (x,θ x) (0,1) = _
  ring

def position (P : E → F) (ξ : E → StrongDual ℝ E)
    (H : E × ℝ → ℝ) (θ : E → ℝ) (x : E) : F :=
  reading H θ x • coefficient P ξ x

def slowStrain (P : E → F) (ξ : E → StrongDual ℝ E)
    (H : E × ℝ → ℝ) (θ : E → ℝ) (x v w : E) : ℝ :=
  spatialDerivative H θ x v * ξ x w + spatialDerivative H θ x w * ξ x v +
  reading H θ x * ((fderiv ℝ ξ x v) w + (fderiv ℝ ξ x w) v) -
    2 * inner ℝ (fderiv ℝ (fderiv ℝ P) x v w) (position P ξ H θ x)

theorem position_fderiv (P : E → F) (ξ : E → StrongDual ℝ E)
    (H : E × ℝ → ℝ) (θ : E → ℝ) (x v : E)
    (hP : ContDiffAt ℝ 2 P x) (hξ : DifferentiableAt ℝ ξ x)
    (hH : DifferentiableAt ℝ H (x,θ x)) (hθ : DifferentiableAt ℝ θ x)
    (hinj : Function.Injective (fderiv ℝ P x)) :
    fderiv ℝ (position P ξ H θ) x v =
      reading H θ x • fderiv ℝ (coefficient P ξ) x v +
      (spatialDerivative H θ x v + angularDerivative H θ x*fderiv ℝ θ x v) •
        coefficient P ξ x := by
  have hc := coefficient_differentiableAt P ξ x hP hξ hinj
  have hr : DifferentiableAt ℝ (reading H θ) x :=
    hH.comp x ((differentiableAt_id).prodMk hθ)
  change fderiv ℝ (fun y => reading H θ y • coefficient P ξ y) x v = _
  rw [fderiv_fun_smul hr hc]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, reading_fderiv H θ x v hH hθ]

theorem position_mixed_strain (P : E → F) (ξ : E → StrongDual ℝ E)
    (H : E × ℝ → ℝ) (θ : E → ℝ) (x v w : E)
    (hP : ContDiffAt ℝ 2 P x) (hξ : DifferentiableAt ℝ ξ x)
    (hH : DifferentiableAt ℝ H (x,θ x)) (hθ : DifferentiableAt ℝ θ x)
    (hinj : Function.Injective (fderiv ℝ P x)) :
    inner ℝ (fderiv ℝ P x v) (fderiv ℝ (position P ξ H θ) x w) +
      inner ℝ (fderiv ℝ (position P ξ H θ) x v) (fderiv ℝ P x w) =
      angularDerivative H θ x * (fderiv ℝ θ x v*ξ x w + fderiv ℝ θ x w*ξ x v) +
        slowStrain P ξ H θ x v w := by
  rw [← real_inner_comm (fderiv ℝ (position P ξ H θ) x v) (fderiv ℝ P x w),
    position_fderiv P ξ H θ x w hP hξ hH hθ hinj,
    position_fderiv P ξ H θ x v hP hξ hH hθ hinj]
  simp only [inner_add_right, real_inner_smul_right,
    coefficient_derivative_pair P ξ x w v hP hξ hinj,
    coefficient_derivative_pair P ξ x v w hP hξ hinj,
    coefficient_pair P ξ x w hinj, coefficient_pair P ξ x v hinj,
    slowStrain, position]
  rw [hP.isSymmSndFDerivAt (by norm_num) w v]
  ring

section ChartMetric
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.Installation.DonorGramJets
variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin N)

theorem actual_metric_increment (P : X → Y) (ξ : X → StrongDual ℝ X)
    (H : X × ℝ → ℝ) (θ : X → ℝ) (μ : ℝ) (x v w : X)
    (hP : ContDiffAt ℝ 2 P x) (hξ : DifferentiableAt ℝ ξ x)
    (hH : DifferentiableAt ℝ H (x,θ x)) (hθ : DifferentiableAt ℝ θ x)
    (hinj : Function.Injective (fderiv ℝ P x)) :
    let Z := position P ξ H θ
    coordinateGram (P+μ^2 • Z) x v w-coordinateGram P x v w =
      μ^2*(angularDerivative H θ x*(fderiv ℝ θ x v*ξ x w + fderiv ℝ θ x w*ξ x v) +
        slowStrain P ξ H θ x v w) + μ^4*coordinateGram Z x v w := by
  intro Z
  have hr : DifferentiableAt ℝ (reading H θ) x := hH.comp x ((differentiableAt_id).prodMk hθ)
  have hz : DifferentiableAt ℝ Z x := hr.smul (coefficient_differentiableAt P ξ x hP hξ hinj)
  have hp : DifferentiableAt ℝ P x := hP.differentiableAt (by norm_num)
  have hscaled : DifferentiableAt ℝ (μ^2 • Z) x := hz.const_smul (μ^2)
  have hg (f : X → Y) : coordinateGram f x v w =
      inner ℝ (fderiv ℝ f x v) (fderiv ℝ f x w) :=
    (gramOperator_pair f x v w).symm.trans ((fderiv ℝ f x).adjoint_inner_right _ _)
  rw [← position_mixed_strain P ξ H θ x v w hP hξ hH hθ hinj, hg, hg, hg,
    fderiv_add hp hscaled, fderiv_const_smul hz]
  simp only [add_apply, smul_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  dsimp only [Z]
  ring

/-- The same old graph, accumulated normal position and actual tangent
position retain both ordered cross terms after division by μ². -/
theorem full_divided_metric_increment (P Z : X → Y) (ξ : X → StrongDual ℝ X)
    (H : X × ℝ → ℝ) (θ : X → ℝ) (μ : ℝ) (hμ : μ ≠ 0) (x v w : X)
    (hP : ContDiffAt ℝ 2 P x) (hZ : DifferentiableAt ℝ Z x)
    (hξ : DifferentiableAt ℝ ξ x) (hH : DifferentiableAt ℝ H (x,θ x))
    (hθ : DifferentiableAt ℝ θ x) (hinj : Function.Injective (fderiv ℝ P x)) :
    let W := position P ξ H θ
    (coordinateGram ((P+μ • Z)+μ^2 • W) x v w-
      coordinateGram (P+μ • Z) x v w)/μ^2 =
      angularDerivative H θ x*(fderiv ℝ θ x v*ξ x w + fderiv ℝ θ x w*ξ x v) +
      slowStrain P ξ H θ x v w + inner ℝ v (TangentGramJets.dividedChange Z W μ x w) := by
  intro W
  have hp : DifferentiableAt ℝ P x := hP.differentiableAt (by norm_num)
  have hz := hZ.const_smul μ
  have hr : DifferentiableAt ℝ (reading H θ) x := hH.comp x ((differentiableAt_id).prodMk hθ)
  have hw : DifferentiableAt ℝ W x := hr.smul (coefficient_differentiableAt P ξ x hP hξ hinj)
  have hs := hw.const_smul (μ^2)
  have hg (f : X → Y) : coordinateGram f x v w =
      inner ℝ (fderiv ℝ f x v) (fderiv ℝ f x w) :=
    (gramOperator_pair f x v w).symm.trans ((fderiv ℝ f x).adjoint_inner_right _ _)
  rw [← position_mixed_strain P ξ H θ x v w hP hξ hH hθ hinj,
    TangentGramJets.dividedChange_pair]
  simp only [hg, fderiv_add (hp.add hz) hs, fderiv_add hp hz, fderiv_add hz hs,
    fderiv_const_smul hZ, fderiv_const_smul hw, add_apply, smul_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  dsimp only [W]
  field_simp [hμ]
  ring

end ChartMetric

section Pulse
open CriticalEmbedding.Installation.PulsePrimitive CriticalEmbedding.Installation.PulseCompanion
variable {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The angular slot of the joint companion is the derivative of its
literal scalar integral, with the slow data held at the same point. -/
theorem pulse_angularDerivative (T : ℝ) (hT : T ≠ 0) (K : X × ℝ → V)
    (a θ : X → ℝ) (x : X) (hK : Continuous (fun t => K (x,t)))
    (hp : Function.Periodic (fun t => K (x,t)) T) :
    angularDerivative (fun q => tangentProfile T (fun t => K (q.1,t)) (a q.1) q.2) θ x =
      (-(a x)^2/2)*(speedSquare T (fun t => K (x,t)) (θ x)-energy T (fun t => K (x,t))) :=
  (tangentProfile_hasDerivAt T hT _ hK hp (a x) (θ x)).deriv

theorem pulse_leading_cancellation (T : ℝ) (hT : T ≠ 0) (K : X × ℝ → V)
    (a θ : X → ℝ) (x : X) (hK : Continuous (fun t => K (x,t)))
    (hp : Function.Periodic (fun t => K (x,t)) T)
    (hm : periodMean T (fun t => K (x,t)) = 0) (μ ξv ξw : ℝ) :
    let U := twicePrimitive T (fun t => K (x,t))
    let H := fun q : X × ℝ => tangentProfile T (fun t => K (q.1,t)) (a q.1) q.2
    inner ℝ ((μ*a x*ξv) • deriv U (θ x)) ((μ*a x*ξw) • deriv U (θ x)) +
      μ^2*angularDerivative H θ x*(ξv*ξw+ξw*ξv) =
      μ^2*(a x)^2*energy T (fun t => K (x,t))*ξv*ξw := by
  intro U H
  have hu : deriv U (θ x) = periodicPrimitive T (fun t => K (x,t)) (θ x) :=
    (twicePrimitive_hasDerivAt T hT _ hK hp hm (θ x)).deriv
  rw [hu, pulse_angularDerivative T hT K a θ x hK hp,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  unfold speedSquare
  ring

end Pulse

#print axioms angularDerivative_eq
#print axioms reading_fderiv
#print axioms position_fderiv
#print axioms position_mixed_strain
#print axioms actual_metric_increment
#print axioms full_divided_metric_increment
#print axioms pulse_angularDerivative
#print axioms pulse_leading_cancellation

end CriticalEmbedding.Installation.ParameterizedTangent
