import CriticalEmbedding.SignedPencils.P04.RegisteredCarriedColumnBudget
import CriticalEmbedding.SignedPencils.P04.RegisteredSolvedHeldJetBudget

/-! # Reassembly of the held and weak derivative prices

The inverse of the registered output coordinates acts on the two
actual derivative errors. Its norm is fixed by the named inventory
before the terminal window, the packet angle and the observation.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Matrix Set GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Incidence CriticalEmbedding.Installation
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.SignedPencils.P03
open scoped Classical

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

local notation "Idx" n:arg => Fin (Nat.choose (n+1) 2)
variable {n q m rest s t d : ℕ} {Reg Lab Donor Copy : Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy]

/-- Reassemble the actual primitive, the elected held angular derivative
and the weak four-slot angular derivative in the same output order. -/
theorem registered_named_full_column_budget
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest))
    (order : Fin (verticalSlotCount n) ≃ Fin (m+1)) (w : Window Reg Lab Donor Copy n d d)
    (f : OldFrame n d q) (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s)
    (b : Basis (Fin n) ℝ (Eu n)) (P : Eu n → Matrix (Fin n) (Fin t) ℝ) (first : Fin s → Fin t → ℝ)
    (y : Eu n) (h : Idx n) (H : Eu n →L[ℝ] (Fin (verticalSlotCount n) → ℝ)) (V : Eu n →L[ℝ] Eu rest)
    (pH pV : ℝ) :
    let A := registeredNamedGroupData names order w f rows slots b P first
    let held := fun z => (A z).held (Pi.single h 1)
    let weak := fun z => registeredPrimitiveResidual (A z) h
    let e := (registeredNamedOutputSplit (registeredFundedOrder names order)).toContinuousLinearEquiv
    let back := e.symm.toContinuousLinearMap
    let col := fun z => registeredMaterialColumn w f rows slots b P first z h
    DifferentiableAt ℝ held y → DifferentiableAt ℝ weak y →
    ‖fderiv ℝ held y-H‖≤pH → ‖fderiv ℝ weak y-V‖≤pV →
    HasFDerivAt col (fderiv ℝ col y) y ∧ col y=back (held y,weak y) ∧
      ‖fderiv ℝ col y-back.comp (H.prod V)‖≤‖back‖*max pH pV := by
  intro A held weak e back col hh hw bh bw
  have decompose (z : Eu n) : e (col z)=(held z,weak z) := by
    apply Prod.ext
    · funext i
      exact (registered_named_held_primitive names order w f rows slots b P first z h i).symm
    · rw [show weak z=(A z).residual (Pi.single h 1) from (registeredPrimitiveResidual_single (A z) h).symm]
      ext i
      exact (registered_named_residual_primitive names order w f rows slots b P first z h i).symm
  have restore (z : Eu n) : col z=back (held z,weak z) := by
    rw [← decompose z]
    exact (e.symm_apply_apply _).symm
  let «D» := (fderiv ℝ held y).prod (fderiv ℝ weak y)
  have full : HasFDerivAt col (back.comp «D») y := by
    rw [show col=back ∘ (fun z => (held z,weak z)) from funext restore]
    exact back.hasFDerivAt.comp y (hh.hasFDerivAt.prodMk hw.hasFDerivAt)
  refine ⟨full.differentiableAt.hasFDerivAt,restore y,?_⟩
  rw [full.fderiv]
  have linear : back.comp «D»-back.comp (H.prod V)=back.comp («D»-H.prod V) := by
    apply ContinuousLinearMap.ext
    intro u
    exact (back.map_sub _ _).symm
  rw [linear]
  apply (back.opNorm_comp_le («D» - H.prod V)).trans
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg back)
  have hmax : 0≤max pH pV := (norm_nonneg (fderiv ℝ held y - H)).trans (bh.trans (le_max_left _ _))
  refine ContinuousLinearMap.opNorm_le_bound («D» - H.prod V) hmax ?_
  intro u
  change max ‖(fderiv ℝ held y-H) u‖ ‖(fderiv ℝ weak y-V) u‖ ≤ _
  apply max_le
  · exact ((fderiv ℝ held y-H).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (bh.trans (le_max_left _ _)) (norm_nonneg _))
  · exact ((fderiv ℝ weak y-V).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (bw.trans (le_max_right _ _)) (norm_nonneg _))

/-- A common width handles the slow, earlier-pulse, and weak terms of
the same full column. All constants and the inverse output norm are
fixed before either positive physical scale is chosen. -/
theorem registered_named_full_column_reserve
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest))
    (order : Fin (verticalSlotCount n) ≃ Fin (m+1))
    (C₀ C₁ C₂ η : ℝ) (h₀ : 0≤C₀) (h₁ : 0≤C₁) (h₂ : 0≤C₂) (hη : 0<η) :
    let back := (registeredNamedOutputSplit (registeredFundedOrder names order)).toContinuousLinearEquiv.symm.toContinuousLinearMap
    ∃ reserve : ℝ, 0<reserve ∧ ∀ (r s : ℝ), 0<r → 0<s → s<reserve → s/r<reserve →
      ‖back‖*max (s*C₀+(s/r)*C₁) (s*C₂)<η := by
  intro back
  let B := (‖back‖+1)*(C₀+C₁+C₂+1)
  have hn : 0<‖back‖+1 := by positivity
  have hc : 0<C₀+C₁+C₂+1 := by linarith
  have hB : 0<B := mul_pos hn hc
  let a := η/B
  have ha : 0<a := div_pos hη hB
  refine ⟨a,ha,?_⟩
  intro r s _ _ width ratio
  have b₀ := mul_le_mul_of_nonneg_right width.le h₀
  have b₁ := mul_le_mul_of_nonneg_right ratio.le h₁
  have b₂ := mul_le_mul_of_nonneg_right width.le h₂
  have m : max (s*C₀+(s/r)*C₁) (s*C₂) ≤ a*(C₀+C₁+C₂) := by
    apply max_le
    · nlinarith [mul_nonneg ha.le h₂]
    · nlinarith [mul_nonneg ha.le h₀,mul_nonneg ha.le h₁]
  calc
    ‖back‖*max (s*C₀+(s/r)*C₁) (s*C₂) ≤ ‖back‖*(a*(C₀+C₁+C₂)) :=
      mul_le_mul_of_nonneg_left m (norm_nonneg _)
    _ ≤ (‖back‖+1)*(a*(C₀+C₁+C₂)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ < (‖back‖+1)*(a*(C₀+C₁+C₂+1)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) ha) hn
    _ = η := by
      change (‖back‖+1)*(a*(C₀+C₁+C₂+1))=η
      calc
        _ = a*B := by dsimp [B]; ring
        _ = η := div_mul_cancel₀ _ hB.ne'

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_named_full_column_budget
#print axioms CriticalEmbedding.SignedPencils.P04.registered_named_full_column_reserve
