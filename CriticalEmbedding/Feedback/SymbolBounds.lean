import CriticalEmbedding.Feedback.FirstHermitePosition
import CriticalEmbedding.Feedback.PointwiseStress
import CriticalEmbedding.Feedback.GaussianDraw

/-! The constant mode at a chosen site. Bound the error using the
actual stress, its spatial variation and the complementary covectors.
All estimates below use the original physical inner products. -/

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

theorem sharp_pair_size (δ : ℝ) (pδ : 0 ≤ δ) (b : Fin 2 → StrongDual ℝ X)
    (c s : X → ℝ) (x : X) {B : ℝ} (bn : 0 ≤ B)
    (bc : |c x| ≤ B*δ) (bs : |s x| ≤ B*δ) (norms : ∀ k, ‖b k‖ ≤ B) :
    ‖registeredSymbolCut δ b c s x‖ ≤ 2*B^2*δ^2 := by
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  have term (a : ℝ) (i : Fin 2) (bound : |a| ≤ B*δ) :
      ‖a • sharp (b i)‖ ≤ B*δ*B := by
    rw [norm_smul,Real.norm_eq_abs,sharp.norm_map]
    exact mul_le_mul bound (norms i) (norm_nonneg _) (by positivity)
  rw [registeredSymbolCut,norm_smul,Real.norm_of_nonneg pδ]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (term _ 0 bs) (term _ 1 bc))) pδ).trans_eq (by ring)

theorem sharp_pair_fast (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : StrongDual ℝ X) (b : Fin 2 → StrongDual ℝ X) (c s : X → ℝ) (x : X)
    {B δ : ℝ} (dp : 0 ≤ δ) (bn : 0 ≤ B) (freq : ‖ξ‖ ≤ B)
    (bc : |c x| ≤ B*δ) (bs : |s x| ≤ B*δ) (norms : ∀ k, ‖b k‖ ≤ B) :
    ‖registeredSymbolFast j ξ b c s x‖ ≤ 2*‖integerFeedbackStressRead j‖*B^3*δ := by
  let R := ‖integerFeedbackStressRead j‖
  have rn : 0 ≤ R := norm_nonneg (integerFeedbackStressRead j)
  have term (a : ℝ) (i : Fin 2) (bound : |a| ≤ B*δ) :
      ‖a • mixedStressCovector j ξ (b i)‖ ≤ B*δ*(R*B*B) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul bound ((mixed_covector_price j ξ (b i)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left freq rn) (norms i) (norm_nonneg _)
        (by positivity))) (norm_nonneg _) (by positivity)
  unfold registeredSymbolFast
  exact ((norm_sub_le _ _).trans (add_le_add (term _ 0 bc) (term _ 1 bs))).trans_eq
    (by unfold R;ring)

/-- Only the two carrier derivatives remaining after exact removal of
the fast frequency are priced. -/
theorem sharp_pair_slow (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y)
    (ξ : StrongDual ℝ X) (b : Fin 2 → StrongDual ℝ X) (c s : X → ℝ) (x : X)
    {B δ γ : ℝ} (dp : 0 ≤ δ) (bn : 0 ≤ B) (gn : 0 ≤ γ)
    (bc : |c x| ≤ B*δ) (bs : |s x| ≤ B*δ) (norms : ∀ k, ‖b k‖ ≤ B)
    (connection : registeredCenterConnectionPrice G x * δ ≤ B * γ)
    (real : ‖δ • fderiv ℝ s x - c x • ξ‖ ≤ B*δ*γ)
    (imag : ‖δ • fderiv ℝ c x + s x • ξ‖ ≤ B*δ*γ) :
    let R := ‖integerFeedbackStressRead j‖
    ‖registeredSymbolSlow j G δ ξ b c s x‖ ≤ (2*R*B^3 + 2*R*B^2)*δ*γ := by
  intro R
  let Γ := registeredCenterConnectionPrice G x
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  have rn : 0 ≤ R := norm_nonneg (integerFeedbackStressRead j)
  have nn : 0 ≤ Γ := by unfold Γ registeredCenterConnectionPrice;positivity
  have slow (a : ℝ) (i : Fin 2) (bound : |a| ≤ B*δ) :
      ‖a • homogeneousStress j G (fun _ => sharp (b i)) x‖ ≤ R*B^3*γ := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ B*δ*(R*(Γ*B)) := mul_le_mul bound ((constant_stress_price j G (b i) x).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norms i) nn) rn)) (norm_nonneg _) (by positivity)
      _ = (R*B^2)*(Γ*δ) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left connection (show 0 ≤ R*B^2 by positivity)).trans_eq (by ring)
  have mixed (a : StrongDual ℝ X) (i : Fin 2) (bound : ‖a‖ ≤ B*δ*γ) :
      ‖mixedStressCovector j a (b i)‖ ≤ R*(B*δ*γ)*B :=
    (mixed_covector_price j a (b i)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left bound rn) (norms i) (norm_nonneg _) (by positivity))
  unfold registeredSymbolSlow
  apply (norm_add_le _ _).trans
  apply le_trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (le_refl _) (mixed _ 0 real))) (mixed _ 1 imag))
  rw [norm_smul,Real.norm_of_nonneg dp]
  exact (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (slow _ 0 bs) (slow _ 1 bc))) dp)
    le_rfl) le_rfl).trans_eq (by ring)

#print axioms sharp_pair_size
#print axioms sharp_pair_fast
#print axioms sharp_pair_slow

/-- Price all three contributions of the moving symbol. The error in
the complement is estimated in its own coordinates. Both linear maps
below are the actual maps at the original points. -/
def symbolErrorCost (R B : ℝ) : ℝ :=
  B*(B + 2*B^3) + B*(B*(2*R*B^3)) +
    B*(R*(B+B*B) + 2*R*B^3 + B*(2*R*B^3+2*R*B^2))

variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}

theorem symbol_error_bound (N : NormalMeanChart (n:=n) S k F ob σ)
    (z x : X) (ξ : StrongDual ℝ X) (b : Fin 2 → StrongDual ℝ X)
    (c s χ : X → ℝ) (cut : X → X)
    {B δ γ : ℝ} (dp : 0 ≤ δ) (bn : 0 ≤ B) (dg : δ ≤ γ)
    (freq : ‖ξ‖ ≤ B) (norms : ∀ i, ‖b i‖ ≤ B)
    (bc : |c x| ≤ B*δ) (bs : |s x| ≤ B*δ)
    (real : ‖δ • fderiv ℝ s x - c x • ξ‖ ≤ B*δ*γ)
    (imag : ‖δ • fderiv ℝ c x + s x • ξ‖ ≤ B*δ*γ)
    (mask : |χ x| ≤ B) (slope : ‖fderiv ℝ χ x‖ * δ ≤ B*γ) :
    let G := F ∘ (ob.symm : X → M)
    let L := fun y => (registeredSymbolLift N z y).toContinuousLinearMap
    let low := registeredSymbolCut δ b c s
    let extra := fun y => cut y - χ y • low y
    let R := ‖integerFeedbackStressRead N.stress‖
    registeredCenterConnectionPrice G x * δ ≤ B*γ →
    ‖freeGramRightInverse (fderiv ℝ G x)‖ * |σ| ≤ B →
    ‖L x‖ ≤ B → ‖L x-L z‖ ≤ B*γ →
    ‖extra x‖ ≤ B*δ^2 → ‖fderiv ℝ extra x‖ ≤ B*δ*γ →
      ‖registeredSlotTail N z δ ξ b c s χ cut x‖ ≤ symbolErrorCost R B * δ * γ := by
  intro G L low extra R connection lift bounded shift tiny derivative
  let A := freeGramRightInverse (fderiv ℝ G x)
  let Γ := registeredCenterConnectionPrice G x
  let j := N.stress
  let fast := registeredSymbolFast j ξ b c s x
  let slow := registeredSymbolSlow j G δ ξ b c s x
  have gp : 0 ≤ γ := dp.trans dg
  have rn : 0 ≤ R := norm_nonneg (integerFeedbackStressRead N.stress)
  have gn : 0 ≤ Γ := by unfold Γ registeredCenterConnectionPrice; positivity
  have raw : ‖low x‖ ≤ 2*B^2*δ^2 := sharp_pair_size δ dp b c s x bn bc bs norms
  have total : ‖cut x‖ ≤ (B+2*B^3)*δ^2 := by
    have eq : cut x = extra x + χ x • low x := (sub_add_cancel _ _).symm
    calc
      _ ≤ ‖extra x‖ + ‖χ x • low x‖ := by rw [eq]; exact norm_add_le _ _
      _ ≤ B*δ^2+B*(2*B^2*δ^2) := by
        rw [norm_smul,Real.norm_eq_abs]
        exact add_le_add tiny (mul_le_mul mask raw (norm_nonneg _) bn)
      _ = _ := by ring
  have tangent : ‖A (σ • cut x)‖ ≤ B*(B+2*B^3)*δ*γ := by
    apply (A.le_opNorm _).trans
    rw [norm_smul,Real.norm_eq_abs,← mul_assoc]
    apply (mul_le_mul lift total (norm_nonneg _) bn).trans
    calc
      _ = B*(B+2*B^3)*δ*δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left dg (by positivity)
  have normal : ‖χ x • (L x fast - L z fast)‖ ≤ B*(B*(2*R*B^3))*δ*γ := by
    have main : ‖fast‖ ≤ 2*R*B^3*δ := sharp_pair_fast j ξ b c s x dp bn freq bc bs norms
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul mask (((L x-L z).le_opNorm fast).trans
      (mul_le_mul shift main (norm_nonneg _) (by positivity))) (norm_nonneg _) bn).trans_eq ?_
    ring
  have remainder : ‖homogeneousStress j G extra x‖ ≤ R*(B+B*B)*δ*γ := by
    have zeroth : Γ*‖extra x‖ ≤ (B*γ)*(B*δ) := by
      calc
        _ ≤ Γ*(B*δ^2) := mul_le_mul_of_nonneg_left tiny gn
        _ = (Γ*δ)*(B*δ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right connection (by positivity)
    apply (registered_center_stress_norm j G extra x).trans
    exact (mul_le_mul_of_nonneg_left (add_le_add derivative zeroth) rn).trans_eq (by ring)
  have edge : ‖cutoffStress j χ low x‖ ≤ 2*R*B^3*δ*γ := by
    apply (cutoffStress_bound j χ low x).trans
    calc
      R * ‖fderiv ℝ χ x‖ * ‖low x‖ ≤ R * ‖fderiv ℝ χ x‖ * (2*B^2*δ^2) :=
        mul_le_mul_of_nonneg_left raw (by positivity)
      _ = 2*R*B^2*δ*(‖fderiv ℝ χ x‖*δ) := by ring
      _ ≤ 2*R*B^2*δ*(B*γ) := mul_le_mul_of_nonneg_left slope (by positivity)
      _ = _ := by ring
  have slowPrice : ‖χ x • slow‖ ≤ B*((2*R*B^3+2*R*B^2)*δ*γ) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul mask (sharp_pair_slow j G ξ b c s x dp bn gp bc bs norms connection real imag)
      (norm_nonneg _) bn
  let E₁ := homogeneousStress j G extra x
  let E₂ := cutoffStress j χ low x
  have all := ((norm_add_le (E₁+E₂) (χ x • slow)).trans
    (add_le_add ((norm_add_le E₁ E₂).trans (add_le_add remainder edge)) slowPrice))
  have final := ((L x).le_opNorm _).trans (mul_le_mul bounded all (norm_nonneg _) bn)
  change ‖A (σ • cut x) + χ x • (L x fast - L z fast) + L x (E₁ + E₂ + χ x • slow)‖ ≤ _
  refine ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add tangent normal)) final)).trans_eq ?_
  unfold symbolErrorCost
  ring

#print axioms symbol_error_bound

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
