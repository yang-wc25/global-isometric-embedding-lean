import CriticalEmbedding.SignedPencils.P04.RegisteredPulseRange
import CriticalEmbedding.SignedPencils.P04.RegisteredCarriedGraphSeed

/-! # The weak vector of the carried registered packet

Each primitive residual column contains just the original masked weak
velocity modes. All named master axes are orthogonal to the same
transported weak space. The full mode vectors are read in the selected
weak fiber frame, including their native angle and mask.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Matrix Set Module Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Reference CriticalEmbedding.Incidence CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket CriticalEmbedding.Installation.SlowDebit
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.SignedPencils.P03
open scoped BigOperators Classical ContDiff InnerProductSpace

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n k m N q rest s t : ℕ} {X Reg Ord Res Mode Ax Site Donor Copy Lab : Type*}
  [Fintype Donor] [Fintype Copy]

theorem registered_named_residual_primitive [Fintype Lab] (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest))
    (order : Fin (verticalSlotCount n) ≃ Fin (m+1)) (w : Window Reg Lab Donor Copy n N N)
    (f : OldFrame n N q) (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s)
    (b : Basis (Fin n) ℝ (Eu n)) (P : Eu n → Matrix (Fin n) (Fin t) ℝ) (first : Fin s → Fin t → ℝ)
    (y : Eu n) (h : Fin ((n+1).choose 2)) (i : Fin rest) :
    let A := registeredNamedGroupData names order w f rows slots b P first y
    (A.residual (Pi.single h 1)) i =
      (registeredMaterialColumn w f rows slots b P first y h) (names.symm (.inr (.inr i))) := by
  intro A
  let col := registeredMaterialColumn w f rows slots b P first y
  have H : registeredMaterialStack (ContinuousLinearMap.id ℝ (Eu q)) col (Pi.single h 1) = col h := by
    simp [registeredMaterialStack,LinearMap.sum_apply,Pi.single_apply]
  change (registeredMaterialStack (ContinuousLinearMap.id ℝ (Eu q)) col (Pi.single h 1))
    (names.symm (.inr (.inr i))) = _
  rw [H]

variable {Fib : Eu n → Type*} [∀ x, NormedAddCommGroup (Fib x)]
  [∀ x, InnerProductSpace ℝ (Fib x)] [∀ x, CompleteSpace (Fib x)] [Fintype Reg]

/-- The complete residual vector for a primitive material stress.
The one geometric identification is between the actual named basis
vectors under the common transport; no projected packet row is supplied. -/
theorem registered_carried_weak_vector (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest))
    (order : Fin (verticalSlotCount n) ≃ Fin (m+1)) (data : Recipe X m k) (χ : Fin m → X → ℝ)
    (inv : Eu n → X) (axes : Eu n → Eu q →ₗᵢ[ℝ] Eu N) (accel : X → Eu N)
    (T : TerminalFourierData Reg Res Mode (Eu n) Fib) (four : FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × Fib x) →ₗᵢ[ℝ] Eu N) (recv : Ax → Fin (m+1))
    (w : Window Reg (Label four) Donor Copy n N N) (actual : w.main = carriedMainPacket T four L recv)
    (basis : ∀ x, Eu rest ≃ₗᵢ[ℝ] Fib x) (y : Eu n)
    (shared : ∀ i, axes y (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr i)))) =
      terminalWeakReader (L (w.point y)) (basis (w.point y) (EuclideanSpace.basisFun (Fin rest) ℝ i))) :
    let f := recipeTerminalFrame names data χ inv w.point axes accel
    ∀ (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (b : Basis (Fin n) ℝ (Eu n))
      (P : Eu n → Matrix (Fin n) (Fin t) ℝ) (first : Fin s → Fin t → ℝ) (h : Fin ((n+1).choose 2)),
    let A := registeredNamedGroupData names order w f rows slots b P first y
    let x := w.point y
    let coeff := fun (l : ↥four.residual) => materialSquareRow ((terminalCovectorBasis b).equivFun
      (fderiv ℝ (T.read (T.residualRow l)) x)) h
    A.residual (Pi.single h 1) = (EuclideanSpace.equiv (Fin rest) ℝ).symm
      (fun i => ∑ l : ↥four.residual, ∑ a : Fin 2, ((basis x).symm (registeredWeakFourierMode T four w y l a)) i * coeff l) := by
  intro f rows slots b P first h A x coeff
  let Q := fun z => terminalWeakReader (L z)
  let axis := fun (a : Ax) z => terminalNamedAxis (L z) (recv a)
  obtain ⟨weak,master⟩ := registered_actual_fourier_modes T four w Q axis actual y
    (fun a => terminalNamedAxis_norm (L x) (recv a))
  have phase (l : ↥four.residual) : w.main.phase (.inl l) = T.read (T.residualRow l) := by
    rw [actual]
    funext z
    change T.read (T.residualRow l) z / 1 = _
    rw [div_one]
  ext i
  let a := names.symm (.inr (.inr i))
  let e := EuclideanSpace.basisFun (Fin q) ℝ a
  let ei := EuclideanSpace.basisFun (Fin rest) ℝ i
  have ax : f.frame y e = Q x (basis x ei) := shared i
  have readWeak (l : ↥four.residual) (j : Fin 2) :
      inner ℝ (f.frame y e) (registeredPacketMode w y (.inl l,j)) =
        ((basis x).symm (registeredWeakFourierMode T four w y l j)) i := by
    let v := registeredWeakFourierMode T four w y l j
    rw [ax,weak,(Q x).inner_map_map]
    change inner ℝ (basis x ei) v = _
    calc
      _ = inner ℝ (basis x ei) (basis x ((basis x).symm v)) := by rw [LinearIsometryEquiv.apply_symm_apply]
      _ = inner ℝ ei ((basis x).symm v) := (basis x).inner_map_map _ _
      _ = _ := by simp [ei, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, v]
  have readMaster (l : MasterEntry four) (j : Fin 2) :
      inner ℝ (f.frame y e) (registeredPacketMode w y (.inr l,j)) = 0 := by
    rw [ax,master,real_inner_smul_right]
    simp only [Q,axis,x,terminalWeak_named,mul_zero]
  have spare : f.kind a=.spare ∧ f.modelWeight w.C a y=0 :=
    recipeTerminalFrame_spare names data χ w.C inv w.point axes accel i y
  have gain : f.gain w.C a y = 1 := by simp [OldFrame.gain,spare.1]
  rw [registered_named_residual_primitive]
  let ξ := if hh : f.kind a=.ordinary then (terminalCovectorBasis b).equivFun.symm
    ((P x).mulVec (first (slots (rows ⟨a,hh⟩)))) else fderiv ℝ (f.phase a) x
  change (if f.kind a=.ordinary then (1:ℝ) else f.gain w.C a y * f.modelWeight w.C a y) *
    materialSquareRow ((terminalCovectorBasis b).equivFun ξ) h + f.gain w.C a y *
    (∑ t : Label four × Fin 2, inner ℝ (f.frame y e) (registeredPacketMode w y t) *
      materialSquareRow ((terminalCovectorBasis b).equivFun (fderiv ℝ (w.main.phase t.1) x)) h) = _
  have ne : f.kind a ≠ .ordinary := by rw [spare.1]; intro hc; cases hc
  simp only [if_neg ne,spare.2,gain,one_mul,mul_zero,zero_mul,zero_add]
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [readWeak,readMaster,phase,zero_mul,Finset.sum_const_zero,add_zero] <;> rfl

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_carried_weak_vector
