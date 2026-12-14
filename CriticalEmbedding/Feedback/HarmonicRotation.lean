import CriticalEmbedding.Feedback.PurchasedDraw

/-! Harmonic synthesis, the actual connection and phase rotation. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
open Correction.IntegerCarriers CriticalEmbedding.Phase1 Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation
open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {S : Type*} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {Vg : Type*} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Target₁" => E (criticalDim n)
local notation "Pos" => {t : ℝ // 0 < t}
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 12000

theorem registered_affine_jet_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (c : X) (d : Pos) (l : ℕ) (y : X) :
    ‖iteratedFDeriv ℝ l (fun z ↦ f (c+(d:ℝ) • z)) y‖ =
      (d:ℝ)^l * ‖iteratedFDeriv ℝ l f (c+(d:ℝ) • y)‖ := by
  let shift := fun z : X ↦ f (c+z)
  change ‖iteratedFDeriv ℝ l (shift ∘ GlobalEmbedding.Continuation.slowDilation (d:ℝ) d.property.ne') y‖ = _
  have step : iteratedFDeriv ℝ l shift ((d:ℝ) • y) = iteratedFDeriv ℝ l f (c+(d:ℝ) • y) :=
    iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) l c ((d:ℝ) • y)
  rw [GlobalEmbedding.Continuation.norm_iteratedFDeriv_slowDilation shift (d:ℝ) d.property l y,step]

#print axioms registered_affine_jet_norm

theorem registered_lower_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {d : Pos} {U Z : Set X} {f : X → V} {C : ℝ}
    (jet : ForcingJet (J+1) d U Z f C) : ForcingJet J d U Z f C :=
  ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
    fun l hl ↦ jet.budget.2.2 l (hl.trans (Nat.le_succ _))⟩

#print axioms registered_lower_jet

def registeredGramReader (a : X) :
    (X →L[ℝ] Target₁) →L[ℝ] (X →L[ℝ] Target₁) →L[ℝ] (X →L[ℝ] ℝ) :=
  let read : (X →L[ℝ] Target₁) →L[ℝ] Target₁ := ContinuousLinearMap.apply ℝ Target₁ a
  let dual : Target₁ →L[ℝ] StrongDual ℝ Target₁ := innerSL ℝ
  (ContinuousLinearMap.compL ℝ X Target₁ ℝ).comp (dual.comp read)

theorem registered_connection_read (j : Vg ≃ₗ[ℝ] SymmetricSquare X) (G : X → Target₁)
    (x a : X) (imm : Injective (fderiv ℝ G x)) :
    homogeneousStress j G (fun _ ↦ a) x = -integerFeedbackStressRead j
      ((registeredGramReader a (freeGramRightInverse (fderiv ℝ G x))).comp (ShapeResponse.rawHessian G x)) := by
  let T := freeGramRightInverse (fderiv ℝ G x)
  have form : packetLeviCivitaForm G (fun _ ↦ a) x =
      (-2:ℝ) • ((registeredGramReader a T).comp (ShapeResponse.rawHessian G x)) := by
    ext u w
    have read := increments_hessian_pairing_gram_normal G x u w a (0:Target₁) imm (by simp)
    change inner ℝ (ShapeResponse.rawHessian G x u w) (T a+0) =
      inner ℝ (primaryChristoffel G x u w) a+inner ℝ (primaryNormalHessian G x u w) 0 at read
    simp only [add_zero,inner_zero_right] at read
    change inner ℝ (fderiv ℝ (fun _ : X ↦ a) x u) w + inner ℝ (fderiv ℝ (fun _ : X ↦ a) x w) u -
      2*inner ℝ (primaryChristoffel G x u w) a = (-2)*inner ℝ (T a) (ShapeResponse.rawHessian G x u w)
    have dc : fderiv ℝ (fun _ : X ↦ a) x = 0 := (hasFDerivAt_const (𝕜:=ℝ) a x).fderiv
    simp only [dc,ContinuousLinearMap.zero_apply,inner_zero_left,zero_add,zero_sub,← read]
    rw [real_inner_comm (T a)]
    ring
  unfold homogeneousStress
  rw [form,map_smul,smul_smul]
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply,neg_apply,smul_eq_mul]
  ring

#print axioms registered_connection_read

def registeredHarmonicSynthesis (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (μ : ℝ) (G : X → Y)
    (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
    (C : X → X) (R : X → StrongDual ℝ S) (x : X) : Y :=
  let B := physicalMaterialShapeRow j μ G frame strength
  freeGramRightInverse (fderiv ℝ G x) (μ • C x) +
    frame x (strength x ((InnerProductSpace.toDual ℝ (E q)).symm
      ((R x).comp (metricRowRightInverse met (B x)))))

def registeredPhaseStress (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : X → StrongDual ℝ X) (C : X → X) (x : X) : StrongDual ℝ S :=
  mixedStressCovector j (ξ x) (InnerProductSpace.toDual ℝ X (C x))

/-- One quadrature, before any triangle inequality on the normal residual. -/
theorem registered_rotating_quadrature
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
    (C «D» : X → X) (T₁ T₂ : X → StrongDual ℝ S)
    (r s : X → ℝ) (ξ : X → StrongDual ℝ X) (x : X)
    (hr : HasFDerivAt r (s x • ξ x) x) (hs : HasFDerivAt s ((-r x) • ξ x) x)
    (hc : DifferentiableAt ℝ C x) (hd : DifferentiableAt ℝ «D» x) :
    let lift := registeredHarmonicSynthesis j met μ G frame strength
    let cut := fun z ↦ r z • C z + s z • «D» z
    let err := fun z ↦ homogeneousStress j G cut z - (1/2:ℝ) • (r z • T₁ z + s z • T₂ z)
    let R := fun z ↦ homogeneousStress j G C z - registeredPhaseStress j ξ «D» z - (1/2:ℝ) • T₁ z
    let I := fun z ↦ homogeneousStress j G «D» z + registeredPhaseStress j ξ C z - (1/2:ℝ) • T₂ z
    lift cut err x = r x • lift C R x + s x • lift «D» I x := by
  intro lift cut err R I
  have identity : err x = r x • R x + s x • I x := by
    dsimp only [err,cut,R,I]
    rw [homogeneousStress_add j G (fun y ↦ r y • C y) (fun y ↦ s y • «D» y) (hr.differentiableAt.smul hc) (hs.differentiableAt.smul hd),
      homogeneousStress_cutoff j G r C hr.differentiableAt hc,
      homogeneousStress_cutoff j G s «D» hs.differentiableAt hd,
      cutoffStress_eq_mixed,cutoffStress_eq_mixed,hr.fderiv,hs.fderiv]
    simp only [registeredPhaseStress,mixedStressCovector,ContinuousLinearMap.smul_comp]
    module
  dsimp only [lift,registeredHarmonicSynthesis]
  rw [identity]
  simp only [cut,ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,map_add,map_smul,smul_add]
  module

#print axioms registered_rotating_quadrature

theorem registeredPhaseStress_jet (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {N : ℕ} {Ω Z : Set X} {v : Pos} (op : IsOpen Ω) (sub : Z ⊆ Ω)
    {C : X → X} {ξ : X → StrongDual ℝ X} {L P : ℝ}
    (phase : ForcingJet N v Ω Z ξ P) (cut : ForcingJet N v Ω Z C L) :
    let read := (contractionKernelCovectorOperator j.toLinearMap).comp
      (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
    ForcingJet N v Ω Z (registeredPhaseStress j ξ C) ((2:ℝ)^N * P * (‖read‖ * L)) := by
  intro read
  exact ForcingJet.bilinear op sub (ContinuousLinearMap.compL ℝ S X ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ S X ℝ) phase (ForcingJet.linear op sub read cut)

#print axioms registeredPhaseStress_jet

/-- The exact profile used in harmonic_cut_profiles commutes with
rotation, including the term of degree two in the Gaussian width. -/
theorem registered_harmonic_profile_rotation (d : ℝ) (z A B : ℂ)
    (β : Fin 2 → StrongDual ℝ X) (a b : StrongDual ℝ X) :
    let sharp := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let profile := fun u : ℂ ↦
      (d • ((u*(A+B)).re • sharp (β 0) + (u*Complex.I*(A-B)).re • sharp (β 1)) +
          d^2 • sharp (u.re • a - u.im • b),
       d • ((u*(A+B)).im • sharp (β 0) + (u*Complex.I*(A-B)).im • sharp (β 1)) +
          d^2 • sharp (u.re • b + u.im • a))
    profile z = (z.re • (profile 1).1 + (-z.im) • (profile 1).2,
                 z.im • (profile 1).1 + z.re • (profile 1).2) := by
  intro sharp profile
  apply Prod.ext <;>
    simp only [profile,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,
      map_add,map_sub,map_smul] <;> module

#print axioms registered_harmonic_profile_rotation

end CriticalEmbedding.Convergence
