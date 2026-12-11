import CriticalEmbedding.SignedPencils.P04.RegisteredWeakPacketRows
import CriticalEmbedding.SignedPencils.P04.RegisteredColumnJets
import CriticalEmbedding.SignedPencils.P03.RegisteredSubmersionMargin

/-! # The two measured parts of a full registered column

The named held and residual coordinates determine the original
Euclidean output at every point of the window. The inverse of this
specific splitting converts a tolerance on the two component jets
to the tolerance used for the complete material column.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Set GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Incidence CriticalEmbedding.Installation
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.SignedPencils.P03
open scoped Classical

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {X Y P R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- The same price controls the primitive value and its operator
derivative. Both projections are taken through the given splitting. -/
theorem registered_split_jet_tolerance (e : Y ≃L[ℝ] P × R) (η : ℝ) (hη : 0<η) :
    ∃ δ : ℝ, 0<δ ∧ ∀ (f : X → Y) (x : X) (a : Y) (G : X →L[ℝ] Y),
      let held := fun z => (e (f z)).1
      let residual := fun z => (e (f z)).2
      let H := (ContinuousLinearMap.fst ℝ P R).comp e.toContinuousLinearMap
      let V := (ContinuousLinearMap.snd ℝ P R).comp e.toContinuousLinearMap
      DifferentiableAt ℝ held x → DifferentiableAt ℝ residual x →
      ‖held x-(e a).1‖≤δ → ‖residual x-(e a).2‖≤δ →
      ‖fderiv ℝ held x-H.comp G‖≤δ → ‖fderiv ℝ residual x-V.comp G‖≤δ →
      HasFDerivAt f (fderiv ℝ f x) x ∧ ‖f x-a‖≤η ∧ ‖fderiv ℝ f x-G‖≤η := by
  let back := e.symm.toContinuousLinearMap
  let δ := η/(‖back‖+1)
  have hp : 0<‖back‖+1 := by positivity
  have hδ : 0<δ := div_pos hη hp
  have price : ‖back‖*δ≤η := by
    calc
      _ ≤ (‖back‖+1)*δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = η := by dsimp [δ]; field_simp [hp.ne']
  refine ⟨δ,hδ,?_⟩
  intro f x a G held residual H V hh hr hv₁ hv₂ hd₁ hd₂
  let «D» := (fderiv ℝ held x).prod (fderiv ℝ residual x)
  have hf : HasFDerivAt f (back.comp «D») x := by
    have pair := hh.hasFDerivAt.prodMk hr.hasFDerivAt
    have he : f = back ∘ (fun z => (held z,residual z)) :=
      funext fun z => (e.symm_apply_apply (f z)).symm
    rw [he]
    exact back.hasFDerivAt.comp x pair
  have norm₂ (z : Y) (r : ℝ) (hz₁ : ‖(e z).1‖≤r) (hz₂ : ‖(e z).2‖≤r) :
      ‖z‖≤‖back‖*r := by
    have orig : back (e z)=z := e.symm_apply_apply z
    calc
      ‖z‖ = ‖back (e z)‖ := congrArg (fun v : Y => ‖v‖) orig.symm
      _ ≤ ‖back‖*‖e z‖ := back.le_opNorm _
      _ ≤ ‖back‖*r := mul_le_mul_of_nonneg_left (max_le hz₁ hz₂) (norm_nonneg _)
  refine ⟨hf.differentiableAt.hasFDerivAt,(norm₂ _ δ ?_ ?_).trans price,?_⟩
  · rw [map_sub]
    exact hv₁
  · rw [map_sub]
    exact hv₂
  · rw [hf.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ hη.le
    intro v
    let z := (back.comp «D»-G) v
    have ez : e z = «D» v - e (G v) := by
      change e (e.symm («D» v)-G v) = _
      rw [map_sub,e.apply_symm_apply]
    have bound₁ : ‖(e z).1‖ ≤ δ*‖v‖ := by
      rw [ez]
      exact ((fderiv ℝ held x-H.comp G).le_opNorm v).trans (mul_le_mul_of_nonneg_right hd₁ (norm_nonneg _))
    have bound₂ : ‖(e z).2‖ ≤ δ*‖v‖ := by
      rw [ez]
      exact ((fderiv ℝ residual x-V.comp G).le_opNorm v).trans (mul_le_mul_of_nonneg_right hd₂ (norm_nonneg _))
    calc
      ‖z‖ ≤ ‖back‖*(δ*‖v‖) := norm₂ z _ bound₁ bound₂
      _ = (‖back‖*δ)*‖v‖ := (mul_assoc _ _ _).symm
      _ ≤ η*‖v‖ := mul_le_mul_of_nonneg_right price (norm_nonneg _)

variable {n q m rest s t d : ℕ} {Reg Lab Donor Copy : Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy]

/-- For this material stack, the two projections equal its actual
primitive held row and its actual primitive residual. This identifies
their derivatives as derivatives of functions on the same window. -/
theorem registered_named_column_tolerance
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest))
    (order : Fin (verticalSlotCount n) ≃ Fin (m+1)) (w : Window Reg Lab Donor Copy n d d)
    (f : OldFrame n d q) (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s)
    (b : Basis (Fin n) ℝ (Eu n)) (C : Eu n → Matrix (Fin n) (Fin t) ℝ) (first : Fin s → Fin t → ℝ)
    (η : ℝ) (hη : 0<η) :
    let e := (registeredNamedOutputSplit (registeredFundedOrder names order)).toContinuousLinearEquiv
    let H := (ContinuousLinearMap.fst ℝ (Fin (verticalSlotCount n) → ℝ) (Eu rest)).comp e.toContinuousLinearMap
    let V := (ContinuousLinearMap.snd ℝ (Fin (verticalSlotCount n) → ℝ) (Eu rest)).comp e.toContinuousLinearMap
    let data := registeredNamedGroupData names order w f rows slots b C first
    let cols := registeredMaterialColumn w f rows slots b C first
    ∃ δ : ℝ, 0<δ ∧ ∀ (y : Eu n) (h : Fin ((n+1).choose 2)) (a : Eu q) (G : Eu n →L[ℝ] Eu q),
      let held := fun z => (data z).held (Pi.single h 1)
      let residual := fun z => registeredPrimitiveResidual (data z) h
      DifferentiableAt ℝ held y → DifferentiableAt ℝ residual y →
      ‖held y-H a‖≤δ → ‖residual y-V a‖≤δ →
      ‖fderiv ℝ held y-H.comp G‖≤δ → ‖fderiv ℝ residual y-V.comp G‖≤δ →
      HasFDerivAt (fun z => cols z h) (fderiv ℝ (fun z => cols z h) y) y ∧
        ‖cols y h-a‖≤η ∧ ‖fderiv ℝ (fun z => cols z h) y-G‖≤η := by
  intro e H V data cols
  obtain ⟨δ,hδ,price⟩ := registered_split_jet_tolerance (X:=Eu n) e η hη
  refine ⟨δ,hδ,?_⟩
  intro y h a G held residual
  have heldEq : held=fun z => (e (cols z h)).1 := by
    funext z i
    exact registered_named_held_primitive names order w f rows slots b C first z h i
  have resEq : residual=fun z => (e (cols z h)).2 := by
    funext z
    rw [show residual z=(data z).residual (Pi.single h 1) from (registeredPrimitiveResidual_single (data z) h).symm]
    ext i
    exact registered_named_residual_primitive names order w f rows slots b C first z h i
  rw [heldEq,resEq]
  exact price (fun z => cols z h) y a G

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_named_column_tolerance
