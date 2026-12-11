import CriticalEmbedding.SignedPencils.P04.RegisteredGraphResidualRows
import CriticalEmbedding.SignedPencils.P03.OriginalSprayMeasuredRows
import CriticalEmbedding.Stress.ReferenceNormalSprayFourierEnergy

/-! # The actual masked first reading of each four-slot velocity

The sum of the two native packet harmonics is the single physical
acceleration reading of the four-column operator. The primitive
coefficient is exactly the masked square used by the common material
election, with the same chart covector and the same single mask.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Matrix Set Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Stress CriticalEmbedding.Reference
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open CriticalEmbedding.Installation CriticalEmbedding.Installation.SlowDebit CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Installation.FiniteInstallationFamily CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open CriticalEmbedding.SignedPencils.P03
open scoped BigOperators Classical InnerProductSpace ContDiff

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n p m rest : ℕ} {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
  {Fib : Eu n → Type*} [∀ x, NormedAddCommGroup (Fib x)] [∀ x, InnerProductSpace ℝ (Fib x)] [∀ x, CompleteSpace (Fib x)]

/-- Put the original four acceleration columns into the two harmonic
cosine slots and the two sine slots at their prescribed scales. -/
def registeredFourSlotData (T : TerminalFourierData Reg Res Mode (Eu n) Fib)
    (B : (i : Res) → (x : Eu n) → Eu 4 →L[ℝ] Fib x) : TerminalFourierData Reg Res Mode (Eu n) Fib :=
  {T with
    cosAccel := fun i x h => (Real.sqrt 2 * (TerminalFourierData.harmonicOrder h : ℝ)) •
      B i x (EuclideanSpace.single (![0,2] h) 1)
    sinAccel := fun i x h => (Real.sqrt 2 * (TerminalFourierData.harmonicOrder h : ℝ)) •
      B i x (EuclideanSpace.single (![1,3] h) 1)}

/-- Sum the two physical harmonics before evaluating the moving weak
basis. This is the first of the two readings of the original spray. -/
theorem registered_four_slot_value (T : TerminalFourierData Reg Res Mode (Eu n) Fib)
    (B : (i : Res) → (x : Eu n) → Eu 4 →L[ℝ] Fib x) (four : FourPartData Ord Res Ax Mode Site (Eu n))
    (w : Window Reg (Label four) Donor Copy n p p) (y : Eu n) (l : ↥four.residual) :
    let x := w.point y
    let θ := nativePhase (T.read (T.residualRow l)) w.center w.scale y
    (∑ h : Fin 2, registeredWeakFourierMode (registeredFourSlotData T B) four w y l h) =
      four.residualMask l x • B l x (fourHarmonicAccelerationColumn (θ : Real.Angle)) := by
  intro x θ
  let U := registeredFourSlotData T B
  have sum : (∑ h : Fin 2, registeredWeakFourierMode U four w y l h) =
      four.residualMask l x • decodedFourHarmonicAcceleration (B l x) θ := by
    simp only [registeredWeakFourierMode,decodedFourHarmonicAcceleration,trigWave,Finset.smul_sum] <;> rfl
  exact sum.trans (congrArg (fun v => four.residualMask l x • v) ((trigWave_decoded_fourHarmonicAcceleration.{_, 0} (B l x)).1 θ))

/-- The primitive matrix entry of the square contraction has precisely
the unordered coordinate scaling used in the signed election. -/
theorem registered_masked_square_entry {J : Type*} [Fintype J] (b : Basis (Fin n) ℝ (Eu n))
    (β : J → StrongDual ℝ (Eu n)) (mask : J → ℝ) (k : J) (h : Fin ((n+1).choose 2)) :
    originalMaskedSquareEntry (terminalCovectorBasis b) β mask k h =
      mask k * materialSquareRow ((terminalCovectorBasis b).equivFun (β k)) h := by
  let d := terminalCovectorBasis b
  have eqn : dotProduct (materialSquareRow (d.equivFun (β k))) (Pi.single h 1) =
      pencilStressReading d (Pi.single h 1) (β k) (β k) := by
    rw [materialSquareRow_apply,pencilStressReading_apply]
  have unit : dotProduct (materialSquareRow (d.equivFun (β k))) (Pi.single h 1) =
      materialSquareRow (d.equivFun (β k)) h := by simp [dotProduct,Pi.single_apply]
  exact congrArg (fun s => mask k*s) (eqn.symm.trans unit)

/-- Reconstruct the entire residual column in the actual fiber
coordinates with the original masked square coefficient. -/
theorem registered_four_slot_vector (T : TerminalFourierData Reg Res Mode (Eu n) Fib)
    (B : (i : Res) → (x : Eu n) → Eu 4 →L[ℝ] Fib x) (four : FourPartData Ord Res Ax Mode Site (Eu n))
    (w : Window Reg (Label four) Donor Copy n p p) (y : Eu n) (b : Basis (Fin n) ℝ (Eu n))
    (basis : ∀ x, Eu rest ≃ₗᵢ[ℝ] Fib x) (h : Fin ((n+1).choose 2)) :
    let U := registeredFourSlotData T B
    let x := w.point y
    let β := fun l : ↥four.residual => fderiv ℝ (T.read (T.residualRow l)) x
    let mask := fun l : ↥four.residual => four.residualMask l x
    let angle := fun l : ↥four.residual => nativePhase (T.read (T.residualRow l)) w.center w.scale y
    (EuclideanSpace.equiv (Fin rest) ℝ).symm (fun i => ∑ l : ↥four.residual, ∑ a : Fin 2,
      ((basis x).symm (registeredWeakFourierMode U four w y l a)) i *
        materialSquareRow ((terminalCovectorBasis b).equivFun (β l)) h) =
      ∑ l : ↥four.residual, originalMaskedSquareEntry (terminalCovectorBasis b) β mask l h •
        (basis x).symm (B l x (fourHarmonicAccelerationColumn (angle l : Real.Angle))) := by
  intro U x β mask angle
  ext i
  let read := (EuclideanSpace.proj i).comp (basis x).symm.toContinuousLinearEquiv.toContinuousLinearMap
  change (∑ l : ↥four.residual, ∑ a : Fin 2, read (registeredWeakFourierMode U four w y l a) * _) =
    EuclideanSpace.proj i (∑ l : ↥four.residual, _)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_mul,← map_sum,registered_four_slot_value T B four w y l,map_smul,
    registered_masked_square_entry,map_smul]
  change (mask l * read (B l x (fourHarmonicAccelerationColumn (angle l : Real.Angle)))) *
    materialSquareRow ((terminalCovectorBasis b).equivFun (β l)) h =
    (mask l * materialSquareRow ((terminalCovectorBasis b).equivFun (β l)) h) *
    read (B l x (fourHarmonicAccelerationColumn (angle l : Real.Angle)))
  ring

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_four_slot_value
#print axioms CriticalEmbedding.SignedPencils.P04.registered_four_slot_vector
