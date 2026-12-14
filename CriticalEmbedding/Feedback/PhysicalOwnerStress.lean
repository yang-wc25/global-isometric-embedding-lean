import CriticalEmbedding.Feedback.PhysicalOwnerAngles
import CriticalEmbedding.Convergence.Smoothing.ChartTensorBounds

/-! The first true source of the feedback uses the negative physical
Gram. Pulling both slots back and then applying the original stress
reader gives the two signed differences below. -/
noncomputable section
open Set Function IsManifold Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Classical InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Correction.Phase1 Correction.IntegerCarriers Convergence Endpoint Installation Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Register" => ((ℕ⊕ℕ) →₀ ℤ)
local notation "Form" => ChartForm X

private abbrev ownerFeedbackMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev ownerFeedbackMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev ownerFeedbackMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] ownerFeedbackMapNorm ownerFeedbackMapSeminorm ownerFeedbackMapSpace

private abbrev ownerFeedbackMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev ownerFeedbackMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := ownerFeedbackMapNorm A B
  infer_instance

attribute [local instance 2300] ownerFeedbackMapOpNorm ownerFeedbackMapTopology

private abbrev ownerFeedbackDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] ownerFeedbackDualSeminorm

private abbrev ownerFeedbackFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev ownerFeedbackFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] ownerFeedbackFormNorm ownerFeedbackFormSeminorm

private abbrev ownerFeedbackFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] ownerFeedbackFormSpace

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {W : QuarticWeight n M} {T : WeightCarrierTable W}

theorem owner_stress_variation (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (C : LiftedWeightCarriers T Register) (e ob : OpenPartialHomeomorph M X)
    (y : X) (mask : X → ℝ) (P : Register → Form × Form) (U : Finset Register) (B : ℝ) :
    let R := (ob : M → X) ∘ (e.symm : X → M)
    let J := fderiv ℝ R y
    let F := integerGramBinary C C ob (R y)
    let real := fun (Q : Register → Form × Form) m => -((Q m).1+(Q (-m)).1)
    let imag := fun (Q : Register → Form × Form) m => (Q m).2-(Q (-m)).2
    let read := fun H : Form => mask y • integerFeedbackStressRead j (H.bilinearComp J J)
    let rows := fun m => quarticFoldedSourceRows j C C C e ob m 0 mask
    (∑ m ∈ U, (‖real F m-real P m‖ + ‖imag F m-imag P m‖)) ≤ B →
    (∑ m ∈ U, (‖(rows m).1 y-read (real P m)‖ + ‖(rows m).2 y-read (imag P m)‖)) ≤
      |mask y| * ‖integerFeedbackStressRead j‖ * ‖J‖^2 * B := by
  intro R J F real imag read rows paid
  let cost := |mask y| * ‖integerFeedbackStressRead j‖ * ‖J‖^2
  have nn : 0 ≤ cost := by unfold cost; positivity
  have rate (A D₀ : Form) : ‖read A-read D₀‖ ≤ cost * ‖A-D₀‖ := by
    have sub : A.bilinearComp J J-D₀.bilinearComp J J = (A-D₀).bilinearComp J J := by
      ext u v
      simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.bilinearComp_apply]
    unfold read
    rw [← smul_sub,← map_sub,sub,norm_smul,Real.norm_eq_abs]
    have eval := (integerFeedbackStressRead j).le_opNorm ((A-D₀).bilinearComp J J)
    have over := mul_le_mul_of_nonneg_left (norm_bilinearComp_same_le (A-D₀) J)
      (norm_nonneg (integerFeedbackStressRead j))
    exact (mul_le_mul_of_nonneg_left (eval.trans over) (abs_nonneg _)).trans_eq
      (by unfold cost; ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left paid nn)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro m _
  have left : (rows m).1 y = read (real F m) := by
    change read (-(F m).1 + -(F (-m)).1) = _
    exact congrArg read (by unfold real; abel)
  have right : (rows m).2 y = read (imag F m) := by
    change read (-(F (-m)).2 - -(F m).2) = _
    exact congrArg read (by unfold imag; abel)
  rw [left,right,mul_add]
  exact add_le_add (rate _ _) (rate _ _)

#print axioms owner_stress_variation
end CriticalEmbedding.Feedback.PhysicalBand
