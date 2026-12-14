import CriticalEmbedding.Feedback.HistoryLayerNeighbors

/-! # Location of the occupied room columns in the original draw

The numerical code for the sheet is obtained using the same
enumeration as the stencil, which can differ from the order on
`Fin`. The witness retains the original sheet, lattice point and
moment slot, so all the identities attached to that stencil survive.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Metric Endpoint Convergence Installation
open scoped Classical BigOperators
variable {n cnt count : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_room_indices (K : Fin cnt → Set X) (compact : ∀ i, IsCompact (K i))
    (sheets slots : Fin cnt → ℕ) (step : Pos)
    (owner : Fin count → Fin cnt) (code : Fin count → ℕ × ℕ × (Fin n → ℤ))
    (unique : Injective (fun p => (owner p,code p)))
    (statement : ∀ p : Fin count, Fin (sheets (owner p)) →
      ↥(physicalLatticeSites (K (owner p)) (compact (owner p)) step) →
      Fin (slots (owner p)) → Prop)
    (present : ∀ p, ∃ a : Fin (sheets (owner p)),
      ∃ j : ↥(physicalLatticeSites (K (owner p)) (compact (owner p)) step),
      ∃ t : Fin (slots (owner p)), code p =
      ((Fintype.equivFin (Fin (sheets (owner p))) a).val,t.val,j.val) ∧ statement p a j t) :
    ∃ locate : Fin count ↪ HistoryLayerLabels K compact sheets slots step,
      ∀ p, ∃ a : Fin (sheets (owner p)),
      ∃ j : ↥(physicalLatticeSites (K (owner p)) (compact (owner p)) step),
      ∃ t : Fin (slots (owner p)), locate p = ⟨owner p,a,j,t⟩ ∧
        code p = ((Fintype.equivFin (Fin (sheets (owner p))) a).val,t.val,j.val) ∧
        statement p a j t := by
  choose a j t facts using present
  let Y := HistoryLayerLabels K compact sheets slots step
  let pos : Fin count → Y := fun p => ⟨owner p,a p,j p,t p⟩
  let index : Y → Fin cnt × ℕ × ℕ × (Fin n → ℤ) := fun y =>
    (y.1,(Fintype.equivFin (Fin (sheets y.1)) y.2.1).val,y.2.2.2.val,y.2.2.1.val)
  have same (p) : index (pos p) = (owner p,code p) := Prod.ext rfl (facts p).1.symm
  have inj : Injective pos := by
    intro p q eq
    apply unique
    exact (same p).symm.trans ((congrArg index eq).trans (same q))
  exact ⟨⟨pos,inj⟩,fun p => ⟨a p,j p,t p,rfl,facts p⟩⟩

#print axioms history_room_indices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
