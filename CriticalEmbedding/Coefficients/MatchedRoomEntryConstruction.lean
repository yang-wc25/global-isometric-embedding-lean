import CriticalEmbedding.Coefficients.MatchedRoomEntryTransport

/-! Construct the vertex operators and their reading equation on the
same family of rooms. The pointwise deck sign is evaluated on the
chosen room before any specialization to an energy bundle. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.MatchedRoomEntryConstruction

open Set Filter CategoryTheory
open NormalHomologyCostalk SignedSubspaceChains NestedNormalFlags CostalkFlagProducts
  SignedNormalChainComparison OriginalNormalProductComparison NormalThomCoverCone
  MatchedRoomComparisons MatchedRoomEntryTransport
open scoped Topology Classical

/-- A fixed sheet reading and the deck law of its primitive determine
the operator on each room and the class of every vertex. Both parts
use the same numbering, neighborhood proofs and deck sign. -/
def assemble {X P : TopCat.{0}} (τ : X ⟶ X) (G : Set P) (p : X ⟶ P) (k : ℕ)
    (u : (x : X) → costalk G (p x) k) {I : Type*} [Preorder I]
    (N : I →o Carrier τ P)
    (inside : ∀ i (w : (N i).val.1), (N i).val.2 ∈ 𝓝 (p w.val))
    (number : ∀ i, NormalChains.Group (region τ G (N i)) k ≃+ ℤ)
    (fixed : ∀ i (x : (N i).val.1), ∀ᶠ y in 𝓝 x,
      roomValue τ G p k u N inside i y = roomValue τ G p k u N inside i x)
    (sameFoot : ∀ x, p (τ x) = p x)
    (anti : ∀ x, Eq.ndrec (motive := fun t => ↥(costalk G t k)) (u (τ x)) (sameFoot x) = -u x) :
    {op : (i : I) → Operator (deck τ (N i).val.1 (N i).property) k (region τ G (N i)) //
      Calibrated τ G p k u N inside op} := by
  let sign := deckValue τ G p k u N inside sameFoot anti
  exact ⟨roomEntry τ G p k u N inside number fixed sign,
    roomEntriesRead τ G p k u N inside number fixed sign⟩

#print axioms assemble

end CriticalEmbedding.Coefficients.MatchedRoomEntryConstruction
