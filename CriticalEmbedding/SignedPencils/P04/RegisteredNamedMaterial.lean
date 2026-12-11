import CriticalEmbedding.SignedPencils.P04.RegisteredFundedMasterTensor
import CriticalEmbedding.SignedPencils.P03.RegisteredMaterialGroupPatch

/-! # The output coordinates of a funded graph material datum

The actual graph frame has one measured or pulse position for each
funded vertical slot and additional weak positions. Reading these
coordinates gives the held and residual projections of the registered
data used by the signed-pencil election.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Incidence CriticalEmbedding.Reference
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.SignedPencils.P03
open scoped BigOperators Classical InnerProductSpace

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n q m s v d p r : ℕ} {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]

def registeredFundedPosition (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (i : Fin (m+1)) : Fin q :=
  Fin.lastCases (names.symm (.inr (.inl ()))) (fun h => names.symm (.inl h)) i

def registeredFundedOrder {t : ℕ} (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (order : Fin t ≃ Fin (m+1)) :
    Fin q ≃ Fin t ⊕ Fin r where
  toFun i := match names i with
    | .inl h => .inl (order.symm h.castSucc)
    | .inr (.inl _) => .inl (order.symm (Fin.last m))
    | .inr (.inr j) => .inr j
  invFun
    | .inl i => registeredFundedPosition names (order i)
    | .inr j => names.symm (.inr (.inr j))
  left_inv := by
    intro i
    obtain ⟨z,rfl⟩ := names.symm.surjective i
    rcases z with h | (⟨⟩ | j) <;> simp [registeredFundedPosition]
  right_inv := by
    rintro (i | j)
    · obtain ⟨h,rfl⟩ := order.symm.surjective i
      refine Fin.lastCases ?_ (fun a => ?_) h <;> simp [registeredFundedPosition]
    · simp

/-- Project the native Euclidean output to its named held and weak
coordinates. The inverse restores both parts to the original finite
output positions. -/
def registeredNamedOutputSplit {t : ℕ} (e : Fin q ≃ Fin t ⊕ Fin r) :
    Eu q ≃ₗ[ℝ] ((Fin t → ℝ) × Eu r) := by
  let read := fun z : Eu q => ((fun i => z (e.symm (.inl i))),
    (EuclideanSpace.equiv (Fin r) ℝ).symm (fun j => z (e.symm (.inr j))))
  let back := fun z : (Fin t → ℝ) × Eu r => (EuclideanSpace.equiv (Fin q) ℝ).symm
    (fun i => Sum.elim z.1 (fun j => z.2 j) (e i))
  refine { toFun := read, invFun := back, map_add' := ?_, map_smul' := ?_, left_inv := ?_, right_inv := ?_ }
  · intro x y
    apply Prod.ext
    · rfl
    · ext j
      rfl
  · intro a x
    apply Prod.ext
    · rfl
    · ext j
      rfl
  · intro z
    ext i
    obtain ⟨k,rfl⟩ := e.symm.surjective i
    rcases k with i | j <;> simp [read,back]
  · rintro ⟨x,y⟩
    apply Prod.ext
    · funext i
      simp [read,back]
    · ext j
      simp [read,back]

def registeredNamedGroupData (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (order : Fin (verticalSlotCount n) ≃ Fin (m+1)) (w : Window Reg Lab Donor Copy n d p)
    (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s)
    (b : Basis (Fin n) ℝ (Eu n)) (P : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ) (y : Eu n) :
    RegisteredMaterialGroupData Reg Lab Donor Copy (Eu q) (Eu r) n q m s v d p where
  window := w
  old := f
  rows := rows
  slots := slots
  primal := b
  coefficients := P
  first := first
  point := y
  output := ContinuousLinearMap.id ℝ _
  split := registeredNamedOutputSplit (registeredFundedOrder names order)

theorem registered_named_held_primitive (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (order : Fin (verticalSlotCount n) ≃ Fin (m+1)) (w : Window Reg Lab Donor Copy n d p)
    (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s)
    (b : Basis (Fin n) ℝ (Eu n)) (P : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ)
    (y : Eu n) (h : Fin ((n+1).choose 2)) (i : Fin (verticalSlotCount n)) :
    let A := registeredNamedGroupData names order w f rows slots b P first y
    A.held (Pi.single h 1) i =
      registeredMaterialColumn w f rows slots b P first y h (registeredFundedPosition names (order i)) := by
  intro A
  let col := registeredMaterialColumn w f rows slots b P first y
  have hs : registeredMaterialStack (ContinuousLinearMap.id ℝ (Eu q)) col (Pi.single h 1) = col h := by
    simp [registeredMaterialStack,LinearMap.sum_apply,Pi.single_apply]
  change (registeredMaterialStack (ContinuousLinearMap.id ℝ (Eu q)) col (Pi.single h 1))
    (registeredFundedPosition names (order i)) = _
  rw [hs]

/-- Every tangent product probes the actual held row of the registered
datum. The symmetrization agrees with the native symmetric-square
quotient even before using the packet tensor's symmetry. -/
theorem registered_named_held_product {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (order : Fin (verticalSlotCount n) ≃ Fin (m+1)) (w : Window Reg Lab Donor Copy n d p)
    (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s)
    (b : Basis (Fin n) ℝ (Eu n)) (P : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ)
    (y : Eu n) (u z : Eu n) (i : Fin (verticalSlotCount n)) :
    let A := registeredNamedGroupData names order w f rows slots b P first y
    let g := registeredFundedPosition names (order i)
    let d₀ := terminalCovectorBasis b
    let ξ := if hk : f.kind g=.ordinary then d₀.equivFun.symm ((P (w.point y)).mulVec (first (slots (rows ⟨g,hk⟩))))
      else fderiv ℝ (f.phase g) (w.point y)
    let scale := if f.kind g=.ordinary then (1:ℝ) else f.gain w.C g y * f.modelWeight w.C g y
    let axis := f.frame y (EuclideanSpace.basisFun (Fin q) ℝ g)
    let pack := packetAcceleration w.main w.center w.scale y
    let x := j.symm (symmetricSquareProduct (Eu n) u z)
    A.held (registeredStressCoordinates b j x) i =
      scale * (ξ u * ξ z) + f.gain w.C g y * (inner ℝ axis (pack u z) + inner ℝ axis (pack z u)) / 2 := by
  intro A g d₀ ξ scale axis pack x
  obtain ⟨installed,hs,ht,_⟩ := A.installed j
  have stack := congrArg (fun z : (Fin (verticalSlotCount n) → ℝ) × Eu r => z.1 i) (installed.stack x)
  rw [hs,ht] at stack
  change registeredReferenceShape j w f rows slots b P first y x g = A.held (registeredStressCoordinates b j x) i at stack
  rw [← stack]
  let t := registeredStressCoordinates b j x
  have read := registeredReferenceShape_output j w f rows slots b P first y t g
  have hx : (registeredStressCoordinates b j).symm t = x := (registeredStressCoordinates b j).symm_apply_apply x
  rw [hx] at read
  rw [read]
  have sq : dotProduct (materialSquareRow (d₀.equivFun ξ)) t = ξ u * ξ z := by
    rw [materialSquareRow_apply]
    have d := registeredStressCoordinates_mixed b j t ξ ξ
    rw [hx] at d
    change mixedStressCovector j ξ ξ x = _ at d
    rw [← supported_square_eq_mixed_diagonal] at d
    change supportedRankCovectorSquare ξ.toLinearMap (j x) = _ at d
    rw [show j x = symmetricSquareProduct (Eu n) u z from j.apply_symm_apply _,supportedRankCovectorSquare_product] at d
    exact d.symm
  change scale * dotProduct (materialSquareRow (d₀.equivFun ξ)) t + _ = _
  rw [sq]
  apply congrArg (fun h : ℝ => scale * (ξ u * ξ z) + h)
  rw [terminalTensorStressRead_coordinate,integerFeedbackStressRead_product]
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  have pair (v : Eu p) : inner ℝ (e g) (f.reader w.C y v) = f.gain w.C g y * inner ℝ axis v := by
    rw [← ContinuousLinearMap.adjoint_inner_left,terminal_old_reader_column,terminalHeldStrength_basis,map_smul,real_inner_smul_left]
  change (inner ℝ (e g) (f.reader w.C y (pack u z)) + inner ℝ (e g) (f.reader w.C y (pack z u))) / 2 = _
  rw [pair,pair]
  ring

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_named_held_primitive

#print axioms CriticalEmbedding.SignedPencils.P04.registered_named_held_product
