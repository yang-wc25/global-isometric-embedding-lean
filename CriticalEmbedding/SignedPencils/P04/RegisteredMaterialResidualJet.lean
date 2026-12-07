import CriticalEmbedding.SignedPencils.P04.RegisteredOriginalResidualColumns

/-! # Material derivative of an original four-slot residual column

Differentiating the weighted square gives its mask derivative and both
Hessian slots. The velocity sum also differentiates the native reader
and the material four-column operator at the original positive scale.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04
open Manifold Module Matrix GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Stress CriticalEmbedding.Incidence CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Installation CriticalEmbedding.SignedPencils.P03
open scoped ContDiff BigOperators InnerProductSpace Classical

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {J K V W : Type*} [Fintype J] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Material derivative of the registered primitive coefficient, in the
original unordered stress coordinates. -/
theorem registered_masked_square_material_jet (b : Basis (Fin n) ℝ (Eu n)) (φ m : Eu n → ℝ)
    (x : Eu n) (h : Fin ((n+1).choose 2))
    (dm : DifferentiableAt ℝ m x) (dβ : DifferentiableAt ℝ (fderiv ℝ φ) x) :
    let Q := pencilStressReading (terminalCovectorBasis b) (Pi.single h 1)
    let β := fderiv ℝ φ
    let wt := fun z => m z * measuredSquareRow (terminalCovectorBasis b) (β z) (Pi.single h 1)
    DifferentiableAt ℝ wt x ∧ ∀ v, fderiv ℝ wt x v = fderiv ℝ m x v * Q (β x) (β x) +
      m x * (Q (fderiv ℝ β x v) (β x) + Q (β x) (fderiv ℝ β x v)) := by
  intro Q β wt
  let X := StrongDual ℝ (Eu n)
  let B : X →L[ℝ] X →L[ℝ] ℝ :=
    ((LinearMap.toContinuousLinearMap : Module.Dual ℝ X ≃ₗ[ℝ] (X →L[ℝ] ℝ)).toLinearMap.comp Q).toContinuousLinearMap
  let form := fun z => B (β z) (β z)
  have hd := (B.hasFDerivAt.comp x dβ.hasFDerivAt).clm_apply dβ.hasFDerivAt
  have hform : DifferentiableAt ℝ form x := hd.differentiableAt
  have hwt : wt = fun z => m z * form z := rfl
  rw [hwt]
  refine ⟨dm.mul hform,?_⟩
  intro v
  have prod := DFunLike.congr_fun (dm.hasFDerivAt.mul hd).fderiv v
  change fderiv ℝ (fun z => m z * form z) x v =
    m x * (B (β x) (fderiv ℝ β x v) + B (fderiv ℝ β x v) (β x)) +
    form x * fderiv ℝ m x v at prod
  rw [prod]
  change m x * (Q (β x) (fderiv ℝ β x v) + Q (fderiv ℝ β x v) (β x)) +
    Q (β x) (β x) * fderiv ℝ m x v = _
  ring

/-- A native material chart observer for the entire primitive residual
sum. Its weights are computed from the original covector fields rather
than supplied with their derivatives. -/
theorem registered_four_slot_material_jet (b : Basis (Fin n) ℝ (Eu n)) (φ mask : J → Eu n → ℝ)
    (B : J → Eu n → Eu 4 →L[ℝ] V) (L : Eu n → V →L[ℝ] W) (c : Eu n) (s : ℝ)
    (hs : 0<s) (y : Eu n) (h : Fin ((n+1).choose 2))
    (hB : ∀ l, DifferentiableAt ℝ (B l) (c+s • y)) (hL : DifferentiableAt ℝ L y)
    (hφ : ∀ l, DifferentiableAt ℝ (φ l) (c+s • y))
    (hβ : ∀ l, DifferentiableAt ℝ (fderiv ℝ (φ l)) (c+s • y))
    (hm : ∀ l, DifferentiableAt ℝ (mask l) (c+s • y)) :
    let point := fun z => c+s • z
    let x := point y
    let β := fun (l : J) => fderiv ℝ (φ l)
    let wt := fun (l : J) (a : Eu n) => originalMaskedSquareEntry (terminalCovectorBasis b)
      (fun j => β j a) (fun j => mask j a) l h
    let Q := pencilStressReading (terminalCovectorBasis b) (Pi.single h 1)
    let dw := fun (l : J) (v : Eu n) => fderiv ℝ (mask l) x v * Q (β l x) (β l x) +
      mask l x * (Q (fderiv ℝ (β l) x v) (β l x) + Q (β l x) (fderiv ℝ (β l) x v))
    let r := fun (l : J) (z : Eu n) => fourHarmonicAccelerationColumn ((φ l (point z)/s : ℝ) : Real.Angle)
    let v₁ := fun l => fourHarmonicAccelerationVelocity ((φ l x/s : ℝ) : Real.Angle)
    let col := fun z => ∑ l, wt l (point z) • L z (B l (point z) (r l z))
    DifferentiableAt ℝ col y ∧ ∀ v : Eu n, fderiv ℝ col y v =
      (∑ l, (wt l x * β l x v) • L y (B l x (v₁ l))) +
      (∑ l, wt l x • (fderiv ℝ L y v) (B l x (r l y))) +
      s • ∑ l, (dw l v • L y (B l x (r l y)) + wt l x • L y ((fderiv ℝ (B l) x v) (r l y))) := by
  intro point x β wt Q dw r v₁ col
  have weight (l : J) : DifferentiableAt ℝ (wt l) x ∧ ∀ v, fderiv ℝ (wt l) x v = dw l v :=
    registered_masked_square_material_jet b (φ l) (mask l) x h (hm l) (hβ l)
  let wave := fun z => ∑ l, wt l (point z) • L z (decodedFourHarmonicAcceleration
    (B l (point z)) (φ l (point z)/s))
  have same : col = wave := by
    funext z
    apply Finset.sum_congr rfl
    intro l _
    rw [(trigWave_decoded_fourHarmonicAcceleration (B l (point z))).1]
  obtain ⟨hd,jet⟩ := decodedFourHarmonicAcceleration_weighted_reader_sum_native_fderiv
    B φ wt L c s hs y hB hφ (fun l => (weight l).1) hL
  rw [same]
  refine ⟨hd,?_⟩
  intro v
  simpa only [(fun l => (weight l).2 v)] using jet v

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_four_slot_material_jet
