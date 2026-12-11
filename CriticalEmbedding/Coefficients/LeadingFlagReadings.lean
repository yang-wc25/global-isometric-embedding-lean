import CriticalEmbedding.Coefficients.NestedThomTargetLifts
import CriticalEmbedding.Coefficients.LeadingRoomCycles
import CriticalEmbedding.Coefficients.SignedCarrierPieces

/-! The leading component of the triangular lift, on the original
flag, is the elected normal product of its first rectangle. Reindexing
the length as zero plus the same length preserves the simplex and all
labels. Reading any original target flag commutes with this operator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.NestedThomTargetLifts
open CategoryTheory CategoryTheory.Limits NestedNormalFlags NestedCarrierResolution
open SingularSubdivision.Realization SignedSingular NestedThomEvaluation
open SignedNormalChainComparison NormalProductHomology NormalChains SingularChainComparison
open scoped Classical BigOperators

variable {I : Type} [Preorder I] {r k c : ℕ} {X M : TopCat.{0}} (τ : X ⟶ X) (G : Set M)
  (N : I →o Carrier τ M)
local notation "R" => rooms τ N
private def flagCast {r s : ℕ} (h : r=s) (v : Flag I r) : Flag I s where
  toFun j := v ⟨j.val,by omega⟩
  monotone' _ _ le := v.monotone le

private theorem castProjection {s : ℕ} (h : r=s) (v : Flag I r) (z : SingularChain (SheetAt τ N v) k) :
    castSource τ N h k (project τ N r k (attach τ N v k z))=
      project τ N s k (attach τ N (flagCast h v) k z) := by
  cases h
  rfl

private theorem zeroTail (v : Flag I r) :
    tailFlag 0 r (flagCast (Nat.zero_add r).symm v)=v := by
  apply OrderHom.ext
  funext j
  apply congrArg (fun i : Fin (r+1) => v i)
  exact Fin.ext (Nat.zero_add j.val)

private theorem sameInsertion {u v : Flag I r} (eq : u=v) {k : ℕ}
    (a : (relative (TopPair.ofSubset (RelativeCarrierResolution.localGood G R u))).X k)
    (b : (relative (TopPair.ofSubset (RelativeCarrierResolution.localGood G R v))).X k) (same : HEq a b) :
    RelativeCarrierResolution.relativeInsert G R u k a=RelativeCarrierResolution.relativeInsert G R v k b := by
  cases eq
  rw [eq_of_heq same]

variable (sq : ∀ x,τ (τ x)=x) (fr : ∀ x,τ x≠x)
  (entry : ∀ i : I,Operator (SignedSubspaceChains.deck τ (N i).val.1 (N i).property) c (region τ G (N i)))
  (edge : ∀ (i j : I) (ij : i≤j),Comparison (upperEdge τ G N entry ij) (lowerEdge τ G N entry ij))
  (off : ∀ i : I, ∀ k : ℕ,c<k → IsZero (NormalChains.Group (region τ G (N i)) k))
local notation "A" => NestedFlagTransport.elected τ G N sq fr entry edge off
local notation "L" => leading τ G N A

theorem leading_flag (v : Flag I r) (z : ChainGroup (sideDeck τ N v) k) :
    L r k (signedAttach τ N v k z)=RelativeCarrierResolution.relativeInsert G R v (c+k) ((entry (v 0)).value k z) := by
  obtain ⟨b,rfl⟩ := projection_surjective _ _ z
  let e : r=0+r := (Nat.zero_add r).symm
  change splitSigned τ G N (b := r) ((A).value 0 k (c+k) rfl)
      (castSource τ N e k (project τ N r k (attach τ N v k b)))=_
  rw [castProjection,splitSigned_flag]
  apply sameInsertion τ G N (zeroTail v)
  rfl

theorem read_leading (v : Flag I r) (z : Signed τ N r k) :
    RelativeCarrierResolution.relativePiece G R v (c+k) (L r k z)=
      (entry (v 0)).value k (signedRead τ N v k z) := by
  obtain ⟨J,h⟩ := signed_finite_pieces τ N z
  conv_lhs => rw [←h]
  conv_rhs => rw [←h]
  simp only [map_sum,leading_flag]
  apply Finset.sum_congr rfl
  intro u _
  by_cases e : u=v
  · subst u
    rw [RelativeCarrierResolution.relativePiece_self,signedRead_self]
  · rw [RelativeCarrierResolution.relativePiece_other G R e,signedRead_other τ N e,map_zero]

def SignedColumnCycle (r : ℕ) : (k : ℕ) → Signed τ N r k → Prop
  | 0,_ => True
  | j+1,x => verticalD τ N r j x=0

def signedRoomCycle (v : Flag I r) (k : ℕ) (q : Signed τ N r k) (cl : SignedColumnCycle τ N r k q) :
    (SourceCut (sideDeck τ N v) k).g.hom.ker :=
  ⟨signedRead τ N v k q,by
    cases k with
    | zero =>
      change (SignedChainComplex.complex (sideDeck τ N v)).d 0 0 _=0
      rw [(SignedChainComplex.complex (sideDeck τ N v)).shape 0 0 (by decide)] <;> rfl
    | succ k =>
      change (SignedChainComplex.complex (sideDeck τ N v)).d (k+1) k _=0
      rw [SignedChainComplex.complex_d]
      change SignedSingular.boundary _ k _=0
      rw [←signedRead_vertical,show verticalD τ N r k q=0 from cl,map_zero]⟩

end CriticalEmbedding.Coefficients.NestedThomTargetLifts
