import CriticalEmbedding.SignedPencils.P04.RegisteredOutputRows

/-! # The registered packet contribution on the actual old normal

The cosine and sine entries of both physical harmonics are transported
at their common native point. Each contracted packet coordinate is
the resulting old-normal scalar times its original material square.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P04

open Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Endpoint
open CriticalEmbedding.Reference CriticalEmbedding.NewBatch09 CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.DonorGramJets
open scoped InnerProductSpace Classical BigOperators

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n q d p : ℕ} {S Reg Lab Donor Copy : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [Fintype Lab] [Fintype Donor] [Fintype Copy]

/-- The actual packet vector in one of the two harmonic slots. It
includes the installed mask and both transported acceleration columns. -/
def registeredPacketMode (w : Window Reg Lab Donor Copy n d p) (y : Eu n) (a : Lab × Fin 2) : Eu p :=
  let x := w.point y
  let θ := (TerminalFourierData.harmonicOrder a.2 : ℝ) * nativePhase (w.main.phase a.1) w.center w.scale y
  w.main.mask a.1 x • (Real.cos θ • w.main.transport a.1 x ((w.main.accel a.1 x).1 a.2) +
    Real.sin θ • w.main.transport a.1 x ((w.main.accel a.1 x).2 a.2))

/-- Read the actual old-frame packet in the same unordered stress as
the registered ordinary and pulse rows. This applies to all outputs,
with no condition on a normal component or cutoff. -/
theorem registered_packet_output (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (b : Basis (Fin n) ℝ (Eu n))
    (y : Eu n) (t : PencilStressCoordinates n) (i : Fin q) :
    let β := fun l : Lab => fderiv ℝ (w.main.phase l) (w.point y)
    let e := EuclideanSpace.basisFun (Fin q) ℝ
    let x := (registeredStressCoordinates b j).symm t
    let packet := readTensor (f.reader w.C y) (packetAcceleration w.main w.center w.scale y)
    terminalTensorStressRead j packet x i = f.gain w.C i y * ∑ a : Lab × Fin 2,
      inner ℝ (f.frame y (e i)) (registeredPacketMode w y a) *
        dotProduct (materialSquareRow ((terminalCovectorBasis b).equivFun (β a.1))) t := by
  intro β e x packet
  let coeff := fun a : Lab × Fin 2 => inner ℝ (f.frame y (e i)) (registeredPacketMode w y a)
  let H := ∑ a : Lab × Fin 2, coeff a • (β a.1).smulRight (β a.1)
  have physical : normalHessianPair (e i) packet = f.gain w.C i y • H := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change inner ℝ (e i) (f.reader w.C y (packetAcceleration w.main w.center w.scale y u v)) =
      f.gain w.C i y * (H u v)
    rw [← ContinuousLinearMap.adjoint_inner_left,terminal_old_reader_column,terminalHeldStrength_basis,
      map_smul,real_inner_smul_left]
    apply congrArg (fun z : ℝ => f.gain w.C i y * z)
    change inner ℝ (f.frame y (e i))
      ((∑ a : Lab × Fin 2, (β a.1).smulRight ((β a.1).smulRight (registeredPacketMode w y a))) u v) = H u v
    simp only [H,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply,inner_sum,real_inner_smul_right,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [coeff]
    ring
  have diag (l : Lab) : integerFeedbackStressRead j ((β l).smulRight (β l)) x =
      dotProduct (materialSquareRow ((terminalCovectorBasis b).equivFun (β l))) t := by
    rw [terminalSquare_originalStress,supported_square_eq_mixed_diagonal,materialSquareRow_apply]
    exact registeredStressCoordinates_mixed b j t (β l) (β l)
  rw [terminalTensorStressRead_coordinate,show EuclideanSpace.basisFun (Fin q) ℝ i = e i from rfl,
    physical,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  apply congrArg (fun z : ℝ => f.gain w.C i y * z)
  simp only [H,map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,diag,coeff]

/-- A modewise orthogonality paid on the old normal eliminates the
packet contribution to that output for all stresses simultaneously. -/
theorem registered_packet_output_of_orthogonal (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (b : Basis (Fin n) ℝ (Eu n))
    (y : Eu n) (i : Fin q) (orth : ∀ a : Lab × Fin 2,
      inner ℝ (f.frame y (EuclideanSpace.basisFun (Fin q) ℝ i)) (registeredPacketMode w y a) = 0)
    (t : PencilStressCoordinates n) :
    terminalTensorStressRead j (readTensor (f.reader w.C y) (packetAcceleration w.main w.center w.scale y))
      ((registeredStressCoordinates b j).symm t) i = 0 := by
  rw [registered_packet_output]
  simp only [← EuclideanSpace.basisFun_apply, orth, zero_mul, Finset.sum_const_zero, mul_zero]

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_packet_output
#print axioms CriticalEmbedding.SignedPencils.P04.registered_packet_output_of_orthogonal
