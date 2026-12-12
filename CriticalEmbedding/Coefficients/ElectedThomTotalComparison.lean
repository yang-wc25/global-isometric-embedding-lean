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

private theorem floor_ext {q u : T 0} (at_zero : q.val.val 0 c = u.val.val 0 c) : q = u := by
  apply Subtype.ext
  apply Subtype.ext
  funext r j
  by_cases low : j<c
  · exact (q.property.1 r j low).trans (u.property.1 r j low).symm
  by_cases deg : r+j=c+0
  · have er : r=0 := by omega
    have ej : j=c := by omega
    subst r
    subst j
    exact at_zero
  · exact (q.val.property r j deg).trans (u.val.property r j deg).symm

-- Fix subtraction in the truncated column before inserting the lifted value.
include sq fr edge off iso in
private theorem represent_zero (q : T 0) :
    ∃ a : S 0,∃ b : T 1,dT 0 b = @Sub.sub ↥(T 0) _ q (F 0 a) := by
  let z := q.val.val 0 c
  obtain ⟨p,_,w,hw⟩ := leading_representatives τ G N sq fr entry edge off 0 0
    (fun i => iso i 0) z (q.property.2 0)
  let a : S 0 := signedSlot τ N 0 0 rfl p
  let b : T 1 := normalSlot τ G N (c := c) 0 0 rfl w
  have ha : BelowRow 1 a.val := signedSlot_below τ N (n := 0) (r := 0) (k := 0) rfl p
  have hb : BelowRow 1 b.val.val := normalSlot_below τ G N (c := c) (n := 1) (r := 0) (k := 0) rfl w
  have hpa : a.val 0 0 = p := signedSlot_at τ N (n := 0) (r := 0) (k := 0) rfl p
  have hwb : b.val.val 0 (c+0+1) = w :=
    normalSlot_at τ G N (c := c) (n := 1) (r := 0) (k := 0) rfl w
  refine ⟨a,b,floor_ext τ G N (c := c) ?_⟩
  change (columnBoundary G R c 0 b).val.val 0 (c+0) = z - (F 0 a).val.val 0 (c+0)
  rw [normalD_read τ G N (c := c) (n := 0) (r := 0) b hb (c+0),hwb,
    pow_zero,one_smul,cutValue_top τ G N E (n := 0) (r := 0) (k := 0) rfl a ha,hpa]
  exact hw

private theorem cone_homology {K L : ChainComplex SingularChainComparison.IntMod ℕ} (f : K ⟶ L)
    (at_zero : ∀ q : L.X 0, ∃ a : K.X 0, ∃ b : L.X 1, L.d 1 0 b = q - f.f 0 a)
    (fill : ∀ (j : ℕ) (p : K.X j) (w : L.X (j+1)),
      K.d j (j-1) p = 0 → L.d (j+1) j w = f.f j p →
      ∃ a : K.X (j+1), ∃ b : L.X (j+2),
        K.d (j+1) j a = p ∧ L.d (j+2) (j+1) b = w - f.f (j+1) a)
    (n : ℕ) : IsIso (homologyMap f n) := by
  apply chain_isIso f n
  apply isIso_of_representatives_and_fillings (chainArrow f n)
  · intro q
    cases n with
    | zero =>
      obtain ⟨a,b,hb⟩ := at_zero q.val
      have ca : K.d 0 0 a=0 := by rw [K.shape 0 0 (by decide)] <;> rfl
      exact ⟨⟨a,ca⟩,b,hb⟩
    | succ j =>
      have cq : L.d (j+1) j q.val=0 := q.property
      obtain ⟨a,b,ha,hb⟩ := fill j 0 q.val (map_zero (K.d j (j-1)).hom)
        (cq.trans (map_zero (f.f j).hom).symm)
      exact ⟨⟨a,ha⟩,b,hb⟩
  · rintro p ⟨w,hw⟩
    obtain ⟨a,_,ha,_⟩ := fill n p.val w p.property hw
    exact ⟨a,ha⟩

include iso in
/-- Every input is from the elected normal filtration. The conclusion
concerns its triangular chain map on the two original total complexes. -/
theorem elected_lift_homology_isIso (n : ℕ) : IsIso (homologyMap φ n) := by
  refine cone_homology φ ?_ ?_ n
  · intro q
    obtain ⟨a,b,hb⟩ := represent_zero τ G N sq fr entry edge off iso q
    refine ⟨a,b,?_⟩
    rw [RelativeCarrierResolution.cutTotal_d]
    exact hb
  · intro j p w closed bound
    rw [RelativeCarrierResolution.cutTotal_d] at bound
    let u : CyclePair τ G N E j := ⟨p,w,closed,bound⟩
    obtain ⟨a,b,ha,hb⟩ := cone_filling τ G N sq fr entry edge off iso
      (elected_law τ G N sq fr entry edge off) u
    refine ⟨a,b,?_,?_⟩
    · rw [total_d]
      exact ha
    · rw [RelativeCarrierResolution.cutTotal_d]
      exact hb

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
