import CriticalEmbedding.SignedPencils.P04.RegisteredPacketRows

/-! # The measured and residual stack from the registered primitive columns

Both blocks are computed from the material squares and normal Fourier
coefficients before comparing them with the full physical shape. The
finite column identities also test any previously nominated pair of blocks.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Matrix Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open CriticalEmbedding.Installation CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Convergence
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open scoped BigOperators Classical

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n q m s v d p : ℕ} {S F Y Reg Lab Donor Copy : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype Lab] [Fintype Donor] [Fintype Copy]

/-- One column, in the actual target basis, of the primitive stress
matrix read in the native material chart. -/
def registeredMaterialColumn (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (b : Basis (Fin n) ℝ (Eu n))
    (P : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ) (y : Eu n)
    (h : Fin ((n+1).choose 2)) : Eu q :=
  let d₀ := terminalCovectorBasis b
  let ξ := fun k : Fin q => if hk : f.kind k = .ordinary then
    d₀.equivFun.symm ((P (w.point y)).mulVec (first (slots (rows ⟨k,hk⟩)))) else fderiv ℝ (f.phase k) (w.point y)
  let γ := fun k => if f.kind k = .ordinary then (1:ℝ) else f.gain w.C k y * f.modelWeight w.C k y
  let β := fun l : Lab => fderiv ℝ (w.main.phase l) (w.point y)
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  (EuclideanSpace.equiv (Fin q) ℝ).symm (fun i =>
    γ i * materialSquareRow (d₀.equivFun (ξ i)) h + f.gain w.C i y *
      ∑ a : Lab × Fin 2, inner ℝ (f.frame y (e i)) (registeredPacketMode w y a) *
        materialSquareRow (d₀.equivFun (β a.1)) h)

private theorem dot_single_stress {«D» : ℕ} (v : Fin «D» → ℝ) (h : Fin «D») :
    dotProduct v (Pi.single h 1) = v h := by
  simp [dotProduct,Pi.single_apply]

theorem registeredReferenceShape_material_column (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (b : Basis (Fin n) ℝ (Eu n))
    (P : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ) (y : Eu n)
    (h : Fin ((n+1).choose 2)) :
    registeredReferenceShape j w f rows slots b P first y ((registeredStressCoordinates b j).symm (Pi.single h 1)) =
      registeredMaterialColumn w f rows slots b P first y h := by
  ext i
  rw [registeredReferenceShape_output,registered_packet_output]
  simp only [dot_single_stress] <;> rfl

/-- The actual shared output column is evaluated once in the given
target frame, before projecting to the held and residual components. -/
def registeredMaterialStack {«D» : ℕ} (T : Eu q →L[ℝ] F) (column : Fin «D» → Eu q) :
    (Fin «D» → ℝ) →ₗ[ℝ] F :=
  ∑ h : Fin «D», (LinearMap.proj h : (Fin «D» → ℝ) →ₗ[ℝ] ℝ).smulRight (T (column h))

private theorem registeredMaterialStack_column {«D» : ℕ} (T : Eu q →L[ℝ] F) (column : Fin «D» → Eu q) (h : Fin «D») :
    registeredMaterialStack T column (Pi.single h 1) = T (column h) := by
  simp [registeredMaterialStack,LinearMap.sum_apply,Pi.single_apply]

/-- Given a physical target splitting, all data required for the source
and both row-comparison fields are produced on the actual full shape
from its original material and Fourier columns. -/
theorem exists_registered_material_stack (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (b : Basis (Fin n) ℝ (Eu n))
    (P : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ) (y : Eu n)
    (T : Eu q →L[ℝ] F) (target : F ≃ₗ[ℝ] ((Fin (verticalSlotCount n) → ℝ) × Y)) :
    let C := T.comp (registeredReferenceShape j w f rows slots b P first y)
    let column := registeredMaterialColumn w f rows slots b P first y
    let stack := target.toLinearMap.comp (registeredMaterialStack T column)
    let B := (LinearMap.fst ℝ (Fin (verticalSlotCount n) → ℝ) Y).comp stack
    let R := (LinearMap.snd ℝ (Fin (verticalSlotCount n) → ℝ) Y).comp stack
    ∃ a : InstalledPencilRows j C (terminalCovectorBasis b) B R,
      a.source = registeredStressCoordinates b j ∧ a.target = target ∧ a.heldTensorEntries := by
  intro C column stack B R
  apply exists_registered_installed_pencil_rows b j C B R target
  intro h
  change target (T (registeredReferenceShape j w f rows slots b P first y _)) =
    ((target (registeredMaterialStack T column (Pi.single h 1))).1,
     (target (registeredMaterialStack T column (Pi.single h 1))).2)
  rw [registeredReferenceShape_material_column,registeredMaterialStack_column] <;> rfl

/-- For independently elected held and residual tables the remaining
comparison is exactly their finite primitive output columns. -/
theorem registered_nominated_stack_iff (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (b : Basis (Fin n) ℝ (Eu n))
    (P : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ) (y : Eu n)
    (T : Eu q →L[ℝ] F) (target : F ≃ₗ[ℝ] ((Fin (verticalSlotCount n) → ℝ) × Y))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) (R : PencilStressCoordinates n →ₗ[ℝ] Y) :
    (∀ z, target (T (registeredReferenceShape j w f rows slots b P first y z)) =
      (B (registeredStressCoordinates b j z),R (registeredStressCoordinates b j z))) ↔
    ∀ h, target (T (registeredMaterialColumn w f rows slots b P first y h)) =
      (B (Pi.single h 1),R (Pi.single h 1)) := by
  constructor
  · intro all h
    have hh := all ((registeredStressCoordinates b j).symm (Pi.single h 1))
    simpa only [registeredReferenceShape_material_column,LinearEquiv.apply_symm_apply] using hh
  · intro cols
    let C := T.comp (registeredReferenceShape j w f rows slots b P first y)
    obtain ⟨a,hs,ht,_⟩ := exists_registered_installed_pencil_rows b j C B R target (by
      intro h
      change target (T (registeredReferenceShape j w f rows slots b P first y _)) = _
      rw [registeredReferenceShape_material_column]
      exact cols h)
    intro z
    simpa only [hs,ht,C,ContinuousLinearMap.comp_apply] using a.stack z

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_registered_material_stack
#print axioms CriticalEmbedding.SignedPencils.P04.registered_nominated_stack_iff
