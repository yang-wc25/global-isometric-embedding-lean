import CriticalEmbedding.SignedPencils.P04.RegisteredPacketRows

/-! # The original elected held table on every surviving ordinary output

The zero-amplitude coordinate of the canonical marked matrix retains its
original pulse scalar. On the actual registered ordinary position, subtracting
that canonical output leaves exactly the physical packet, including its
spatial derivative.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Matrix Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open CriticalEmbedding.Coefficients.AffineFundedStall CriticalEmbedding.Coefficients.FundedPrefixInventory
open CriticalEmbedding.Coefficients.MaterialDirection CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.SharpBaseline
open CriticalEmbedding.Incidence.FundedGraph CriticalEmbedding.Incidence.OldClassification CriticalEmbedding.Incidence.OldRows
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Installation CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Convergence
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open scoped BigOperators Classical

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n q m v d p : ℕ} {W Reg Lab Donor Copy S : Type*} [Fintype W]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [Fintype Lab] [Fintype Donor] [Fintype Copy] {hn : 0<n}

/-- The numeric scale and index are the actual pulse and funded vertical
index of the canonical marked matrix. This also covers zero pulse. -/
theorem canonical_marked_inactive_output (b : Basis (Fin n) ℝ (Eu n))
    (ord : Fin v ≃ PhysicalRegisterNames n W) (mark : PhysicalRegister.Mark n ((n-1).choose 2) hn W)
    (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (P : Matrix (Fin n) (Fin v) ℝ)
    (k : Fin ((n-1).choose 2)) (inactive : mark.amplitude k = 0) (t : PencilStressCoordinates n) :
    let d₀ := terminalCovectorBasis b
    let first := completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)
    matrixStressOutput d₀ (fundedVerticalIndex n) (markedMaterialMatrix ord mark banks P) t (fundedVerticalIndex n k) =
      mark.pulse k * dotProduct (materialSquareRow (P.mulVec (first k))) t := by
  intro d₀ first
  let u := d₀.equivFun.symm (P.mulVec (first k))
  have matrix : fundedOuter (P.mulVec (first k)) (P.mulVec (first k)) = materialProductRow d₀ u u := by
    ext i l
    simp only [materialProductRow,Matrix.of_apply,LinearEquiv.apply_symm_apply,fundedOuter_apply,u]
  calc
    _ = mark.pulse k * pencilStressReading d₀ t u u := by
      rw [matrixStressOutput_reads,markedMaterialMatrix_inactive ord mark banks P k inactive,
        matrix,← materialProductRow_read d₀ u u]
      simp [materialRowReading,Finset.mul_sum,mul_assoc]
    _ = _ := by
      rw [materialSquareRow_apply,pencilStressReading_apply]
      simp only [u,LinearEquiv.apply_symm_apply]

/-- At all the undeleted ordinary positions used by the original held
election, the discrepancy with that very table is the packet in the
same old normal, with the actual nominal scale. -/
theorem registered_canonical_ordinary_gap (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m)
    (slots : Fin m → Fin ((n-1).choose 2)) (b : Basis (Fin n) ℝ (Eu n))
    (ord : Fin v ≃ PhysicalRegisterNames n W) (mark : PhysicalRegister.Mark n ((n-1).choose 2) hn W)
    (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (P : Eu n → Matrix (Fin n) (Fin v) ℝ)
    (extra : Finset (Fin ((n-1).choose 2))) (i : OrdinaryFramePosition f)
    (keep : slots (rows i) ∉ erasedMarkedTargets mark.amplitude extra) (t : PencilStressCoordinates n) :
    let first := completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)
    let x := (registeredStressCoordinates b j).symm t
    let k := slots (rows i)
    let actual := fun y => registeredReferenceShape j w f rows slots b P first y x i
    let nominal := fun y => matrixStressOutput (terminalCovectorBasis b) (fundedVerticalIndex n)
      (markedMaterialMatrix ord mark banks (P (w.point y))) t (fundedVerticalIndex n k)
    let packet := fun y => terminalTensorStressRead j
      (readTensor (f.reader w.C y) (packetAcceleration w.main w.center w.scale y)) x i
    (fun y => mark.pulse k * actual y - nominal y) = (fun y => mark.pulse k * packet y) := by
  intro first x k actual nominal packet
  funext y
  have inactive := inactive_outside_erased mark.amplitude extra keep
  have hraw := registeredReferenceShape_ordinary_output j w f rows slots b P first y t i
  have hnom := canonical_marked_inactive_output b ord mark banks (P (w.point y)) k inactive t
  let value := dotProduct (materialSquareRow ((P (w.point y)).mulVec (first k))) t
  change actual y = value + packet y at hraw
  change nominal y = mark.pulse k * value at hnom
  rw [hraw,hnom]
  ring

/-- The identity holds as functions on the whole native chart, so the
derivative comparison uses the actual moving reader, frame and material
point without discarding their derivatives. -/
theorem registered_canonical_ordinary_jet_gap (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m)
    (slots : Fin m → Fin ((n-1).choose 2)) (b : Basis (Fin n) ℝ (Eu n))
    (ord : Fin v ≃ PhysicalRegisterNames n W) (mark : PhysicalRegister.Mark n ((n-1).choose 2) hn W)
    (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (P : Eu n → Matrix (Fin n) (Fin v) ℝ)
    (extra : Finset (Fin ((n-1).choose 2))) (i : OrdinaryFramePosition f)
    (keep : slots (rows i) ∉ erasedMarkedTargets mark.amplitude extra) (t : PencilStressCoordinates n) (y : Eu n) :
    let first := completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)
    let x := (registeredStressCoordinates b j).symm t
    let k := slots (rows i)
    let gap := fun z => mark.pulse k * registeredReferenceShape j w f rows slots b P first z x i -
      matrixStressOutput (terminalCovectorBasis b) (fundedVerticalIndex n)
        (markedMaterialMatrix ord mark banks (P (w.point z))) t (fundedVerticalIndex n k)
    let packet := fun z => mark.pulse k * terminalTensorStressRead j
      (readTensor (f.reader w.C z) (packetAcceleration w.main w.center w.scale z)) x i
    gap y = packet y ∧ fderiv ℝ gap y = fderiv ℝ packet y := by
  intro first x k gap packet
  have eqn : gap = packet := registered_canonical_ordinary_gap j w f rows slots b ord mark banks P extra i keep t
  rw [eqn]
  exact ⟨rfl,rfl⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_canonical_ordinary_gap
#print axioms CriticalEmbedding.SignedPencils.P04.registered_canonical_ordinary_jet_gap
