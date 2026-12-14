import CriticalEmbedding.Feedback.PhysicalRetainedSupport

/-! A positive label in the original draw occurs in the installed layer.
The inverse is constructed using the very enumeration of the labelled
rooms. It is also valid for any later encoding of that same finite layer. -/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff Topology Classical
namespace CriticalEmbedding.Endpoint.PhysicalSampleRoom
open CriticalEmbedding.Phase1 Convergence Installation Correction.Phase1
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
variable {n : ℕ} {M Room : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem drawAddress_injective (K : Room → Set X) (compact : ∀ i, IsCompact (K i))
    (sheets slots : Room → ℕ) (step : Pos) :
    Injective (drawAddress K compact sheets slots step) := by
  rintro ⟨i,j,a,b⟩ ⟨i₁,j₁,a₁,b₁⟩ eq
  have hi : i = i₁ := congrArg Prod.fst eq
  subst i₁
  have hj : j = j₁ := (Fintype.equivFin (Fin (sheets i))).injective (Fin.ext (congrArg (·.2.1) eq))
  have ha : a = a₁ := Subtype.ext (congrArg (·.2.2.2) eq)
  have hb : b = b₁ := Fin.ext (congrArg (·.2.2.1) eq)
  rw [hj,ha,hb]

/-- Every physical point of every input room has an address in the
flattened index type, for the actual equivalence chosen on rooms. -/
theorem room_address_surjective [Fintype Room] (data : Room → PhysicalSampleRoom.{_,0} n M)
    (index : Fin (Fintype.card Room) ≃ Room) :
    let rooms := data ∘ index
    ∀ (i : Room) (p : (data i).Point), ∃ b : Fin (Count rooms),
      (index (room rooms b),label rooms b) = (i,(data i).code p) := by
  intro rooms i
  obtain ⟨j,rfl⟩ := index.surjective i
  intro p
  let x : Slots rooms := ⟨j,p⟩
  refine ⟨(locate rooms).symm x,?_⟩
  change (fun t : Slots rooms => (index t.1,(rooms t.1).code t.2))
    (locate rooms ((locate rooms).symm x)) = _
  rw [Equiv.apply_symm_apply] <;> rfl

/-- A later address map on the same finite data cannot omit one of
the positive original labels, even if it is not the original encoding. -/
theorem recover_charged_label {L : Type*} {N : ℕ} {positive : L → Prop}
    (size : Nonempty (Fin N ≃ {a // positive a}))
    (address : Fin N ↪ L) (paid : ∀ p, positive (address p)) :
    ∀ a, positive a → ∃! p, address p = a := by
  obtain ⟨e⟩ := size
  let injectLabels : Fin N → {a // positive a} := fun p => ⟨address p,paid p⟩
  have inj : Injective injectLabels := fun _ _ h => address.injective (congrArg Subtype.val h)
  have onto := (Finite.injective_iff_surjective_of_equiv (f:=injectLabels) e).mp inj
  intro a ha
  obtain ⟨p,eq⟩ := onto ⟨a,ha⟩
  have ep : address p = a := congrArg Subtype.val eq
  exact ⟨p,ep,fun q hq => address.injective (hq.trans ep.symm)⟩

/-- Equality of the number of installed rows and the number of
positive original labels. No choice of moment weights is involved. -/
theorem charged_label_equiv {L B : Type*} {N : ℕ} (positive : L → Prop)
    (name : L → B) (unique : Injective name) (address : Fin N → B)
    (restore : ∀ a, positive a → ∃ p, address p = name a)
    (held : Fin N ↪ L) (same : ∀ p, name (held p) = address p)
    (paid : ∀ p, positive (held p)) :
    Nonempty (Fin N ≃ {a // positive a}) := by
  let read : Fin N → {a // positive a} := fun p => ⟨held p,paid p⟩
  refine ⟨Equiv.ofBijective read ⟨?_,?_⟩⟩
  · intro p q h
    exact held.injective (congrArg Subtype.val h)
  · rintro ⟨a,ha⟩
    obtain ⟨p,hp⟩ := restore a ha
    exact ⟨p,Subtype.ext (unique ((same p).trans hp))⟩

#print axioms drawAddress_injective
#print axioms room_address_surjective
#print axioms recover_charged_label
#print axioms charged_label_equiv

end CriticalEmbedding.Endpoint.PhysicalSampleRoom
