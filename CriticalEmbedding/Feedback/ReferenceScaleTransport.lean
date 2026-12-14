import CriticalEmbedding.Feedback.NormalReaderJets

/-! Transport the original covector through a constant change of the
reference scale. The variable covector keeps its derivative, and the
scaled physical parameter cancels the inverse scale of the tangent lift. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Convergence CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open scoped ContDiff Topology

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- Only the connection part depends on the reference map. The
derivative of the actual variable covector occurs on both sides. -/
theorem registered_stress_connection_at
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (F G : X → Y) (C : X → X) (x : X)
    (same : ∀ v : X,
      homogeneousStress j F (fun _ => v) x = homogeneousStress j G (fun _ => v) x) :
    homogeneousStress j F C x = homogeneousStress j G C x := by
  let TF := fderiv ℝ F x
  let TG := fderiv ℝ G x
  let HF := fderiv ℝ (fderiv ℝ F) x
  let HG := fderiv ℝ (fderiv ℝ G) x
  let connectionF := fun u v => inner ℝ ((TF.adjoint.comp TF).inverse (TF.adjoint (HF u v))) (C x)
  let connectionG := fun u v => inner ℝ ((TG.adjoint.comp TG).inverse (TG.adjoint (HG u v))) (C x)
  have forms : packetLeviCivitaForm F C x - packetLeviCivitaForm G C x =
      packetLeviCivitaForm F (fun _ => C x) x - packetLeviCivitaForm G (fun _ => C x) x := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change
      (inner ℝ (fderiv ℝ C x u) v + inner ℝ (fderiv ℝ C x v) u - 2*connectionF u v) -
        (inner ℝ (fderiv ℝ C x u) v + inner ℝ (fderiv ℝ C x v) u - 2*connectionG u v) =
      (inner ℝ (fderiv ℝ (fun _ : X => C x) x u) v +
        inner ℝ (fderiv ℝ (fun _ : X => C x) x v) u - 2*connectionF u v) -
      (inner ℝ (fderiv ℝ (fun _ : X => C x) x u) v +
        inner ℝ (fderiv ℝ (fun _ : X => C x) x v) u - 2*connectionG u v)
    ring
  let R : ChartForm X →L[ℝ] StrongDual ℝ S := (1/2:ℝ) • integerFeedbackStressRead j
  have read := congrArg R forms
  rw [map_sub R,map_sub R] at read
  change homogeneousStress j F C x - homogeneousStress j G C x =
    homogeneousStress j F (fun _ => C x) x - homogeneousStress j G (fun _ => C x) x at read
  rw [same (C x),sub_self] at read
  exact sub_eq_zero.mp read

/-- The full stress of the original variable covector is invariant
under the nonzero constant scale of the actual reference map. -/
theorem registered_offset_connection_field_scale
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (F G : X → Y) (a : ℝ) (nonzero : a ≠ 0)
    (same : F = a • G) {O : Set X} (op : IsOpen O) (smooth : ContDiffOn ℝ ∞ G O)
    (immersion : ∀ x ∈ O, Injective (fderiv ℝ G x)) (C : X → X) :
    EqOn (homogeneousStress j F C) (homogeneousStress j G C) O := by
  have first : EqOn (fderiv ℝ F) (a • fderiv ℝ G) O := by
    intro x hx
    rw [same]
    exact (((smooth.contDiffAt (op.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.const_smul a).fderiv
  have regular : ContDiffOn ℝ ∞ (fderiv ℝ G) O := smooth.fderiv_of_isOpen op (by simp)
  intro x hx
  have second : ShapeResponse.rawHessian F x = a • ShapeResponse.rawHessian G x :=
    (first.eventuallyEq_of_mem (op.mem_nhds hx)).fderiv_eq.trans
      (((regular.contDiffAt (op.mem_nhds hx)).differentiableAt
        (by simp)).hasFDerivAt.const_smul a).fderiv
  have injective : Injective (fderiv ℝ F x) := by
    rw [first hx]
    exact registered_offset_scaled_injective _ (immersion x hx) a nonzero
  apply registered_stress_connection_at j F G C x
  intro v
  have form : (registeredGramReader v (freeGramRightInverse (fderiv ℝ F x))).comp
        (ShapeResponse.rawHessian F x) =
      (registeredGramReader v (freeGramRightInverse (fderiv ℝ G x))).comp
        (ShapeResponse.rawHessian G x) := by
    rw [first hx,second]
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    change inner ℝ (freeGramRightInverse (a • fderiv ℝ G x) v)
        (a • ShapeResponse.rawHessian G x u w) =
      inner ℝ (freeGramRightInverse (fderiv ℝ G x) v) (ShapeResponse.rawHessian G x u w)
    rw [real_inner_smul_right,← real_inner_smul_left,
      registered_offset_lift_scale _ (immersion x hx) a nonzero]
  rw [registered_connection_read j F x v injective,
    registered_connection_read j G x v (immersion x hx),form]

/-- The physical covector is multiplied by the same scale as the
reference derivative. The resulting tangent displacement is unchanged. -/
theorem registered_offset_scaled_covector
    (F G : X → Y) (a μ : ℝ) (nonzero : a ≠ 0) (same : F = a • G)
    {O : Set X} (op : IsOpen O) (smooth : ContDiffOn ℝ ∞ G O)
    (immersion : ∀ x ∈ O, Injective (fderiv ℝ G x)) (C : X → X) :
    EqOn (fun x => freeGramRightInverse (fderiv ℝ F x) ((a*μ) • C x))
      (fun x => freeGramRightInverse (fderiv ℝ G x) (μ • C x)) O := by
  intro x hx
  change freeGramRightInverse (fderiv ℝ F x) ((a*μ) • C x) =
    freeGramRightInverse (fderiv ℝ G x) (μ • C x)
  have derivative : fderiv ℝ F x = a • fderiv ℝ G x := by
    rw [same]
    exact (((smooth.contDiffAt (op.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.const_smul a).fderiv
  rw [derivative,← smul_smul,map_smul]
  exact registered_offset_lift_scale (fderiv ℝ G x) (immersion x hx) a nonzero (μ • C x)

/-- The same jet price applies on the same open observation window.
No inverse power of the reference scale is introduced into the bill. -/
theorem registered_offset_stress_jet
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (F G : X → Y) (a : ℝ) (nonzero : a ≠ 0)
    (same : F = a • G) {O Z : Set X} (op : IsOpen O) (inside : Z ⊆ O)
    (smooth : ContDiffOn ℝ ∞ G O) (immersion : ∀ x ∈ O, Injective (fderiv ℝ G x))
    (C : X → X) {J : ℕ} {d : {r : ℝ // 0 < r}} {price : ℝ}
    (paid : ForcingJet J d O Z (homogeneousStress j G C) price) :
    ForcingJet J d O Z (homogeneousStress j F C) price := by
  exact ForcingJet.congr op inside paid
    (registered_offset_connection_field_scale j F G a nonzero same op smooth immersion C)

#print axioms registered_stress_connection_at
#print axioms registered_offset_connection_field_scale
#print axioms registered_offset_scaled_covector
#print axioms registered_offset_stress_jet

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
