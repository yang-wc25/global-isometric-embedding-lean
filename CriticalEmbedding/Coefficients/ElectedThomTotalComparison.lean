import CriticalEmbedding.Coefficients.RelativeVerticalTruncation
import CriticalEmbedding.Coefficients.TriangularColumnElimination
import CriticalEmbedding.Coefficients.NestedThomLiftBoundary

/-! The triangular map used by the genuine normal class is a
homology isomorphism. Positive-degree representatives and all kernel
fillings come from the finite horizontal elimination. In degree zero
only the first column survives, and its representative comes directly
from the original rectangle class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.NestedThomTargetLifts
open CategoryTheory CategoryTheory.Limits HomologicalComplex NestedCarrierResolution NestedNormalFlags
open SignedNormalChainComparison NormalProductHomology SignedSubspaceChains IntegralHomologyComparison
open scoped Classical BigOperators

variable {X M : TopCat.{0}} (τ : X ⟶ X) (G : Set M) {I : Type} [Preorder I] (N : I →o Carrier τ M) {c : ℕ}
  (sq : ∀ x,τ (τ x)=x) (fr : ∀ x,τ x≠x)
  (entry : ∀ i : I,Operator (deck τ (N i).val.1 (N i).property) c (region τ G (N i)))
  (edge : ∀ (i j : I) (ij : i≤j),Comparison (upperEdge τ G N entry ij) (lowerEdge τ G N entry ij))
  (off : ∀ i : I, ∀ k : ℕ,c<k → IsZero (NormalChains.Group (region τ G (N i)) k))
local notation "R" => rooms τ N
local notation "S" => diagonal τ N
local notation "T" => RelativeCarrierResolution.cutAt G R c
local notation "B" => RelativeCarrierResolution.cutTotal G R c
local notation "dS" => totalD τ N
local notation "dT" => RelativeCarrierResolution.cutBoundary G R c
local notation "E" => NestedFlagTransport.elected τ G N sq fr entry edge off
local notation "F" => cutValue τ G N E
local notation "φ" => NestedThomLiftBoundary.liftChain τ G N E

theorem columnAt_eq_cutAt (c n : ℕ) :
    columnAt G (rooms τ N) c n = RelativeCarrierResolution.cutAt G (rooms τ N) c n := rfl

theorem columnBoundary_eq_cutBoundary (c n : ℕ) :
    columnBoundary G (rooms τ N) c n = RelativeCarrierResolution.cutBoundary G (rooms τ N) c n := rfl

section Comparison
variable (A : NestedFlagHomotopies.System τ G N c)

/-- The lift constructed just from the floor condition is exactly the
map into the canonical truncated column, including its module structure. -/
theorem cutValue_eq_codRestrict (n : ℕ) :
    (cutValue τ G N A n : diagonal τ N n →ₗ[ℤ] RelativeCarrierResolution.cutAt G (rooms τ N) c n) =
      (targetValue τ G N A n).codRestrict (RelativeCarrierResolution.cutAt G (rooms τ N) c n)
        (targetValue_above τ G N A n) := rfl

end Comparison

private theorem elected_law : ChainLaw τ G N E := by
  intro n a
  exact Subtype.ext (NestedThomLiftBoundary.total_boundary τ G N E n a)

variable (iso : ∀ i : I, ∀ k : ℕ,IsIso (homologyMap (NormalCycleTruncation.chainMap (entry i)) k))

include iso in
private theorem represent_zero (q : T 0) :
    ∃ a : S 0,∃ b : T 1,dT 0 b=q-F 0 a := by
  let z := q.val.val 0 c
  obtain ⟨p,_,w,hw⟩ := leading_representatives τ G N sq fr entry edge off 0 0 (fun i => iso i 0) z (q.property.2 0)
  let a := signedSlot τ N 0 0 rfl p
  let b := normalSlot τ G N 0 0 rfl w
  have ha : BelowRow 1 a.val := signedSlot_below τ N _ _
  have hb : BelowRow 1 b.val.val := normalSlot_below τ G N _ _
  refine ⟨a,b,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext r j
  by_cases high : 1≤r
  · have qz : q.val.val r j=0 := by
      by_cases low : j<c
      · exact q.property.1 r j low
      · exact q.val.property r j (by omega)
    change (dT 0 b).val.val r j=q.val.val r j-(F 0 a).val.val r j
    rw [normalD_below τ G N b hb _ _ high,cutValue_below τ G N E ha _ _ high,qz,sub_self]
  · have er : r=0 := by omega
    subst r
    by_cases atfloor : j=c
    · subst j
      change (dT 0 b).val.val 0 c=z-(F 0 a).val.val 0 c
      rw [normalD_read τ G N b hb,normalSlot_at,pow_zero,one_smul,
        cutValue_top τ G N E (r := 0) (k := 0) rfl a ha,signedSlot_at,hw]
    · exact ((dT 0 b).val.property 0 j (by omega)).trans
        ((q-F 0 a).val.property 0 j (by omega)).symm

include iso in
/-- Every input is from the elected normal filtration. The conclusion
concerns its triangular chain map on the two original total complexes. -/
theorem elected_lift_homology_isIso (n : ℕ) : IsIso (homologyMap φ n) := by
  apply chain_isIso
  apply isIso_of_representatives_and_fillings
  · intro q
    cases n with
    | zero =>
      obtain ⟨a,b,hb⟩ := represent_zero τ G N sq fr entry edge off iso q.val
      have ca : (total τ N).d 0 0 a=0 := by rw [(total τ N).shape 0 0 (by decide)] <;> rfl
      refine ⟨⟨a,ca⟩,b,?_⟩
      change (B).d 1 0 b=(show T 0 from q.val) - F 0 a
      rw [RelativeCarrierResolution.cutTotal_d]
      exact hb
    | succ j =>
      have cq : dT j q.val=0 := by
        have h := q.property
        change (B).d (j+1) j q.val=0 at h
        rwa [RelativeCarrierResolution.cutTotal_d] at h
      let u : CyclePair τ G N E j := ⟨0,q.val,map_zero _,cq.trans (map_zero _).symm⟩
      obtain ⟨a,b,ha,hb⟩ := cone_filling τ G N sq fr entry edge off iso (elected_law τ G N sq fr entry edge off) u
      have ca : (total τ N).d (j+1) j a=0 := by rw [total_d]; exact ha
      refine ⟨⟨a,ca⟩,b,?_⟩
      change (B).d (j+2) (j+1) b=(show T (j+1) from q.val) - F (j+1) a
      rw [RelativeCarrierResolution.cutTotal_d]
      exact hb
  · rintro p ⟨w,hw⟩
    change (B).d (n+1) n w=F n p.val at hw
    rw [RelativeCarrierResolution.cutTotal_d] at hw
    let u : CyclePair τ G N E n := ⟨p.val,w,p.property,hw⟩
    obtain ⟨a,_,ha,_⟩ := cone_filling τ G N sq fr entry edge off iso (elected_law τ G N sq fr entry edge off) u
    refine ⟨a,?_⟩
    change (total τ N).d (n+1) n a=p.val
    rw [total_d]
    exact ha

variable [T2Space M] (openG : IsOpen G)
  (lower : RelativeCarrierResolution.BadLower G (rooms τ N))
  (fills : RelativeCarrierResolution.FillsBelow G (rooms τ N) c)

include iso openG lower fills in
/-- The elected system evaluates the signed flag resolution in the shifted
relative chains of the original subset pair. -/
theorem elected_systemMap_isIso (n : ℕ) :
    IsIso (homologyMap (SignedNormalTotals.systemMap τ G N E) n) := by
  letI := elected_lift_homology_isIso τ G N sq fr entry edge off iso n
  letI := RelativeTruncatedAugmentation.chainMap_isIso G R c fills openG lower n
  rw [← NestedThomLiftBoundary.liftChain_augmentation τ G N E,homologyMap_comp]
  infer_instance

include iso openG lower fills in
/-- The original rectangle evaluation uses the same elected operators
and has the same homology isomorphism in every degree. -/
theorem elected_evaluation_isIso (n : ℕ) :
    IsIso (homologyMap (NestedThomEvaluation.chainMap τ G N sq fr entry edge off) n) := by
  rw [← SignedNormalTotals.elected_map τ G N sq fr entry edge off]
  exact elected_systemMap_isIso τ G N sq fr entry edge off iso openG lower fills n

#print axioms columnAt_eq_cutAt
#print axioms columnBoundary_eq_cutBoundary
#print axioms cutValue_eq_codRestrict
#print axioms elected_lift_homology_isIso
#print axioms elected_systemMap_isIso
#print axioms elected_evaluation_isIso

end CriticalEmbedding.Coefficients.NestedThomTargetLifts
