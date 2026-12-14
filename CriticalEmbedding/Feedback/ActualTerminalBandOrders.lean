import CriticalEmbedding.Feedback.FineSlowJets
import CriticalEmbedding.Feedback.PurchasedCubicOrders

/-! Compare the true row, gate and profile orders of the two doubled
bands with the original finite visit table. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Convergence
open scoped Classical BigOperators NNReal

variable {n stage : ℕ}
local notation "Pos" => {t : ℝ // 0 < t}

/-- The retained band reads the high cubic clock. The complementary
band reads the ordinary cubic source order exactly. Only the former
requires the high position jets of the earlier primary profiles. -/
theorem RegisteredHermiteBudget.terminal_band_orders
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {dim a material degree : ℕ} {power : Pos}
    (par : PhysicalFeedbackParameters n stage) (m : ℕ) :
    let depth := nativeGridFeedbackDepth n stage
    let slots := registeredFineSlots ids
    let N := registeredFineMoments par
    let low := quarticFeedbackBase m depth 0
    let J := low+3
    let g := registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N
    let visit := fun i : Fin (2*depth+1+1) => g J (2*depth+1+1-i.val)
    let need := g J (2*depth+1+1+1)
    let high := g (quarticFeedbackBase m depth 1 + 3) (depth/2+1+1+1)
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
      (fun _ => power)) : ℝ)
    let γ := 5/3+4*C*(par.β+par.η)
    RegisteredHermiteBudget ids 7 J (2*depth+1) par dim power a material degree →
    (∀ i : Fin (2*depth+1+1), i.val ≤ depth → high+depth+3 ≤ visit i) ∧
      (∀ i, low+3 ≤ visit i) ∧
      (∀ i : Fin (2*depth+1+1), depth < i.val →
        γ ≤ registeredTerminalDriveExponent par i.val-par.η) ∧
      low+2 = quarticFeedbackSourceOrder m depth 1 ∧
      low+3 ≤ quarticFeedbackOrder m depth ∧
      high+depth+2+2 ≤ need+1 ∧ low+2+2 ≤ need+1 ∧
      low+3 ≤ high+depth+5 ∧ 0 ≤ γ := by
  intro depth slots N low J g visit need high C γ paid
  obtain ⟨large,_,power₀⟩ := RegisteredHermiteBudget.purchased_cubic_margins paid
  have moments : 7 ≤ N := purchased_cubic_moments par (registered_fine_moments par)
  have fit := (purchased_cubic_prefix_orders slots m N depth large moments).1
  have all := (RegisteredHermiteBudget.fine_all_sources m depth paid).2.2.2
  have order₀ : high+depth+6 ≤ visit 0 := (fit 0 (Nat.zero_le _)).1
  have stock : visit 0 + 1 ≤ need := (all 0).2
  have base : low+3+N ≤ visit 0 := (all 0).1
  have book := registered_primary_orders slots (registeredPrimarySectionSlots slots) N
    (quarticFeedbackBase m depth 1 + 3) (depth/2+1+1+1)
  have limit : quarticFeedbackBase m depth 1 + 3 ≤ high :=
    book.1.ge.trans (book.2.1 (depth/2+1+1+1))
  refine ⟨?_,fun i => (Nat.le_add_right J N).trans (all i).1,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact (show high+depth+3 ≤ high+depth+6 by omega).trans (fit i.val hi).1
  · intro i hi
    exact (lt_sub_iff_add_lt.mp (power₀ i hi).1).le
  · change m+2*(depth+1)+2 = m+1*(depth+1)+3+depth
    omega
  · change m+2*(depth+1)+3 ≤ m+5+3*depth
    omega
  · omega
  · omega
  · change m+1*(depth+1)+3 ≤ high at limit
    change m+2*(depth+1)+3 ≤ high+depth+5
    omega
  · have nn : 0 ≤ C := NNReal.coe_nonneg _
    have nb := par.beta_pos
    have ne := par.eta_pos
    unfold γ
    positivity

#print axioms RegisteredHermiteBudget.terminal_band_orders

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
