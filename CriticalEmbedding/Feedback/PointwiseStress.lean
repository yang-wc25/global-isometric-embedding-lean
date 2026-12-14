import CriticalEmbedding.Endpoint.PhysicalPrimaryMetricSum
import CriticalEmbedding.Endpoint.PhysicalPrimaryStressBudget
import CriticalEmbedding.Endpoint.PrimaryWaveStress

/-! Pointwise prices for the true material stress. They apply at every
point of the moving cutoff, not only at its centre. -/
noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade


private abbrev pointStressMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pointStressMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pointStressMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] pointStressMapNorm pointStressMapSeminorm pointStressMapSpace

private abbrev pointStressMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pointStressMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := pointStressMapNorm A B
  infer_instance

attribute [local instance 2300] pointStressMapOpNorm pointStressMapTopology

private abbrev pointStressDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] pointStressDualSeminorm

private abbrev pointStressFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev pointStressFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] pointStressFormNorm pointStressFormSeminorm

private abbrev pointStressFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] pointStressFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
/-- Operator size of the actual Christoffel term at the centre. -/
def registeredCenterConnectionPrice (G : X → Y) (c : X) : ℝ :=
  let A := fderiv ℝ G c
  ‖(A.adjoint.comp A).inverse.comp A.adjoint‖ * ‖fderiv ℝ (fderiv ℝ G) c‖

theorem registered_center_stress_norm
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y) (V : X → X) (c : X) :
    ‖homogeneousStress j G V c‖ ≤ ‖integerFeedbackStressRead j‖ *
      (‖fderiv ℝ V c‖ + registeredCenterConnectionPrice G c * ‖V c‖) := by
  let A := fderiv ℝ G c
  let P := (A.adjoint.comp A).inverse.comp A.adjoint
  let H := fderiv ℝ (fderiv ℝ G) c
  let D₁ := fderiv ℝ V c
  let C := ‖D₁‖ + (‖P‖*‖H‖)*‖V c‖
  have form : ‖packetLeviCivitaForm G V c‖ ≤ 2*C := by
    have nn : 0 ≤ C := by unfold C; positivity
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have first (p q : X) : ‖inner ℝ (D₁ p) q‖ ≤ ‖D₁‖*‖p‖*‖q‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (D₁.le_opNorm p) (norm_nonneg _))
    have hess : ‖P (H u v)‖ ≤ ‖P‖ * (‖H‖*‖u‖*‖v‖) :=
      (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (((H u).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (H.le_opNorm u) (norm_nonneg _))) (norm_nonneg _))
    change ‖inner ℝ (D₁ u) v + inner ℝ (D₁ v) u - 2 * inner ℝ (P (H u v)) (V c)‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (first u v) (first v u)))
      (le_refl _)).trans ?_
    rw [norm_mul,Real.norm_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hess (norm_nonneg _)))
        (show (0:ℝ) ≤ 2 by norm_num))).trans_eq ?_
    unfold C
    ring
  unfold homogeneousStress
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine (mul_le_mul_of_nonneg_left (((integerFeedbackStressRead j).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left form (norm_nonneg _))) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  change 1/2 * (‖integerFeedbackStressRead j‖ * (2*C)) = ‖integerFeedbackStressRead j‖ * C
  ring

#print axioms registered_center_stress_norm

theorem mixed_covector_price (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ b : StrongDual ℝ X) :
    ‖mixedStressCovector j ξ b‖ ≤ ‖integerFeedbackStressRead j‖ * ‖ξ‖ * ‖b‖ := by
  let u := (InnerProductSpace.toDual ℝ X).symm b
  have cost := cutoffStress_bound j (fun z => ξ z) (fun _ => u) 0
  have eq := cutoffStress_eq_mixed j (fun z => ξ z) (fun _ => u) 0
  have deriv : fderiv ℝ (fun z => ξ z) 0 = ξ := ξ.hasFDerivAt.fderiv
  rw [eq,deriv] at cost
  simpa only [u,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map] using cost

theorem constant_stress_price (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y) (b : StrongDual ℝ X) (x : X) :
    let u := (InnerProductSpace.toDual ℝ X).symm b
    ‖homogeneousStress j G (fun _ => u) x‖ ≤ ‖integerFeedbackStressRead j‖ *
      (registeredCenterConnectionPrice G x * ‖b‖) := by
  intro u
  have price := registered_center_stress_norm j G (fun _ => u) x
  simpa only [u,fderiv_const_apply,norm_zero,zero_add,LinearIsometryEquiv.norm_map] using price

#print axioms mixed_covector_price
#print axioms constant_stress_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
