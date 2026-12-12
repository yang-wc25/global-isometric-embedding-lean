import CriticalEmbedding.Coefficients.LeadingFlagReadings

/-! Surjectivity and kernel detection for the leading column of the
actual triangular target map. The representatives and fillings are
assembled from finitely many first-room cycles; the signed source
relations and the original relative target relations both enter
before any representatives are chosen. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.NestedThomTargetLifts
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open NestedNormalFlags NestedCarrierResolution SignedSingular SignedSubspaceChains NestedThomEvaluation
open SignedNormalChainComparison NormalProductHomology NormalChains SingularChainComparison
open scoped Classical BigOperators

variable {X M : TopCat.{0}} (τ : X ⟶ X) (G : Set M) {I : Type} [Preorder I] (N : I →o Carrier τ M)
  {c : ℕ} (sq : ∀ x,τ (τ x)=x) (fr : ∀ x,τ x≠x)
  (entry : ∀ i : I,Operator (deck τ (N i).val.1 (N i).property) c (region τ G (N i)))
  (edge : ∀ (i j : I) (ij : i≤j),Comparison (upperEdge τ G N entry ij) (lowerEdge τ G N entry ij))
  (off : ∀ i : I, ∀ k : ℕ,c<k → IsZero (NormalChains.Group (region τ G (N i)) k))
local notation "R" => rooms τ N
local notation "A" => NestedFlagTransport.elected τ G N sq fr entry edge off
local notation "L" => leading τ G N A
local notation "tv" => RelativeCarrierResolution.vertical G R
local notation "insert" => RelativeCarrierResolution.relativeInsert G R
local notation "readAt" => RelativeCarrierResolution.relativePiece G R
variable (r k : ℕ) (localIso : ∀ i : I,IsIso (homologyMap (NormalCycleTruncation.chainMap (entry i)) k))

private theorem sum_of_cycles {k : ℕ} (J : Finset (Flag I r))
    (p : ∀ v : Flag I r,(SourceCut (sideDeck τ N v) k).g.hom.ker) :
    SignedColumnCycle τ N r k (∑ v∈J,signedAttach τ N v k (p v).val) := by
  cases k with
  | zero => trivial
  | succ k =>
    change verticalD τ N r k _=0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro v hv
    have cl := (p v).property
    change (SignedChainComplex.complex (sideDeck τ N v)).d (k+1) k (p v).val=0 at cl
    rw [SignedChainComplex.complex_d] at cl
    rw [signedAttach_boundary,show SignedSingular.boundary _ k (p v).val=0 from cl,map_zero]

include localIso in
theorem leading_representatives (q : RelativeCarrierResolution.Group G R r (c+k))
    (closed : RelativeCarrierResolution.VerticalCycle G R r (c+k) q) :
    ∃ p : Signed τ N r k,SignedColumnCycle τ N r k p ∧
      ∃ w : RelativeCarrierResolution.Group G R r (c+k+1),tv r (c+k) w=q-L r k p := by
  obtain ⟨J,sum⟩ := RelativeCarrierResolution.finite_relativePieces G R q
  let z (v : Flag I r) := RelativeCarrierResolution.roomRepresentative G R v (c+k) q closed
  choose p w fill using fun v : Flag I r => original_representative (entry (v 0)) k (localIso (v 0)) (z v)
  refine ⟨∑ v∈J,signedAttach τ N v k (p v).val,sum_of_cycles τ N r J p,∑ v∈J,insert v (c+k+1) (w v),?_⟩
  calc
    tv r (c+k) (∑ v∈J,insert v (c+k+1) (w v)) =
        ∑ v∈J,insert v (c+k) ((show (relative (region τ G (N (v 0)))).X (c+k) from (z v).val) -
          (entry (v 0)).value k (p v).val) := by
          simp only [map_sum,RelativeCarrierResolution.relativeInsert_vertical]
          apply Finset.sum_congr rfl
          intro v _
          exact congrArg (fun u : (relative (region τ G (N (v 0)))).X (c+k) =>
            insert v (c+k) u) (fill v)
    _ = (∑ v∈J,insert v (c+k) (readAt v (c+k) q))-
        ∑ v∈J,L r k (signedAttach τ N v k (p v).val) := by
          simp only [map_sub,Finset.sum_sub_distrib,leading_flag] <;> rfl
    _ = _ := by rw [sum,map_sum]

include localIso in
theorem leading_fillings (p : Signed τ N r k) (closed : SignedColumnCycle τ N r k p)
    (w : RelativeCarrierResolution.Group G R r (c+k+1)) (bound : tv r (c+k) w=L r k p) :
    ∃ a : Signed τ N r (k+1),verticalD τ N r k a=p := by
  let z (v : Flag I r) := signedRoomCycle τ N v k p closed
  have fills (v : Flag I r) :
      (relative (region τ G (N (v 0)))).d (c+k+1) (c+k) (readAt v (c+k+1) w)=(entry (v 0)).value k (z v).val := by
    exact (RelativeCarrierResolution.relativePiece_boundary G R v (c+k) w).trans
      ((congrArg (fun u => readAt v (c+k) u) bound).trans
        (read_leading τ G N sq fr entry edge off v p))
  choose a ha using fun v : Flag I r => original_filling (entry (v 0)) k (localIso (v 0))
    (z v) (readAt v (c+k+1) w) (fills v)
  obtain ⟨J,sum⟩ := signed_finite_pieces τ N p
  refine ⟨∑ v∈J,signedAttach τ N v (k+1) (a v),?_⟩
  simp only [map_sum,signedAttach_boundary]
  refine Eq.trans ?_ sum
  apply Finset.sum_congr rfl
  intro v _
  exact congrArg (fun u : ChainGroup (sideDeck τ N v) k => signedAttach τ N v k u) (ha v)

#print axioms leading_representatives
#print axioms leading_fillings

end CriticalEmbedding.Coefficients.NestedThomTargetLifts
