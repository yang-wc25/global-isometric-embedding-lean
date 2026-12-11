import CriticalEmbedding.Coefficients.NestedResolutionMaps
import CriticalEmbedding.Coefficients.SignedNormalTotalHomotopy

/-! Evaluation after changing actual sheet spaces and original parameter
spaces. Every term is transported from the first sheet and included
from the last room. The equality is an equality of original chain maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.NestedEvaluationNaturality

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open NestedCarrierResolution NestedNormalFlags NestedFlagTransport SignedSingular
  SingularSubdivision SingularSubdivision.Realization SignedSubspaceChains
  NormalChains SingularChainComparison LocalRelativeHomology NestedThomEvaluation
  NestedFlagHomotopies
open scoped Classical BigOperators Simplicial

attribute [local instance 2300] NestedThomEvaluation.gradedModule

variable {X Y M P : TopCat.{0}} (τ : X ⟶ X) («G» : Set M) (υ : Y ⟶ Y) (U : Set P)
  {I J : Type} [Preorder I] [Preorder J] (N : I →o Carrier τ M) (K : J →o Carrier υ P)
  (ι : I →o J) (φ : X ⟶ Y) (equiv : τ ≫ φ=φ ≫ υ) (f : P ⟶ M) (good : MapsTo f U «G»)
  (sends : ∀ i,MapsTo φ (N i).val.1 (K (ι i)).val.1)
  (lands : ∀ i,MapsTo f (K (ι i)).val.2 (N i).val.2)

def ambientPair : TopPair.ofSubset U ⟶ TopPair.ofSubset «G» :=
  TopPair.ofHom f (TopCat.ofHom ⟨fun v => ⟨f v.val,good v.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

local notation "F" => ambientPair «G» U f good
local notation "p₀" => parameterArrow τ «G» N υ U K ι f good lands
local notation "s₀" => sourceArrow τ N υ K ι φ equiv sends
local notation "loc" => onCover τ N υ K ι φ sends
local notation "read₀" => NestedFlagTransport.read τ «G» N υ U K ι φ equiv f good sends lands
local notation "raw₀" => NestedResolutionMaps.rawMap τ υ N K ι φ sends
local notation "map₀" => NestedResolutionMaps.signedMap τ υ N K ι φ sends equiv
local notation "total₀" => NestedResolutionMaps.totalMap τ υ N K ι φ sends equiv

theorem last_square (i : I) : p₀ i ≫ regionInto τ «G» (N i)=regionInto υ U (K (ι i)) ≫ F := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro z <;> rfl

variable {r k t : ℕ} (B : NestedNormalFlags.Array υ U K r k t)

theorem read_at_flag (v : Flag I r) (z : SingularChain (SheetAt τ N v) k) :
    atFlag τ «G» N (read₀ B) v z=(relativeMap F).f t
      (atFlag υ U K B (ι.comp v) (push (loc (v 0)) k z)) := by
  let a := B (ι.comp v) (projection (sideDeck υ K (ι.comp v)) k (push (loc (v 0)) k z))
  change (relativeMap (regionInto τ «G» (N (v (Fin.last r))))).f t ((relativeMap (p₀ (v (Fin.last r)))).f t a)=
    (relativeMap F).f t ((relativeMap (regionInto υ U (K (ι (v (Fin.last r)))))).f t a)
  let j := v (Fin.last r)
  exact (NormalChains.relative_comp_apply (p₀ j) (regionInto τ «G» (N j)) t a).symm.trans
    ((congrArg (fun g => (relativeMap g).f t a) (last_square τ «G» υ U N K ι f good lands j)).trans
      (NormalChains.relative_comp_apply (regionInto υ U (K (ι j))) F t a))

private theorem mapsAgreeOnLabels {B : Type*} [AddCommGroup B] [Module ℤ B] (f g : Raw τ N r k →ₗ[ℤ] B)
    (h : ∀ (v : Flag I r) (z : SingularChain (SheetAt τ N v) k),
      f (attach τ N v k z)=g (attach τ N v k z)) : f=g := by
  apply Finsupp.lhom_ext
  intro s a
  have ha : Finsupp.single s a=a • gen τ N s := by simp [gen,Finsupp.smul_single]
  rw [ha,map_zsmul,map_zsmul,← attach_lift τ N s,h]

theorem read_signed (q : Signed τ N r k) :
    evaluate τ «G» N (read₀ B) q=(relativeMap F).f t (evaluate υ U K B (map₀ r k q)) := by
  let a := raw τ «G» N (read₀ B)
  let b := ((relativeMap F).f t).hom.comp ((raw υ U K B).comp (raw₀ r k))
  have eq : a=b := by
    apply mapsAgreeOnLabels
    intro v z
    change raw τ «G» N (read₀ B) (attach τ N v k z)=(relativeMap F).f t
      (raw υ U K B (raw₀ r k (attach τ N v k z)))
    rw [NestedResolutionMaps.raw_attach,NestedThomEvaluation.raw_attach,NestedThomEvaluation.raw_attach]
    exact read_at_flag τ «G» υ U N K ι φ equiv f good sends lands B v z
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact DFunLike.congr_fun eq z

def gradedMap : Graded (TopPair.ofSubset U) →ₗ[ℤ] Graded (TopPair.ofSubset «G») :=
  LinearMap.pi fun j => ((relativeMap F).f j).hom.comp (LinearMap.proj j)

theorem graded_put (j : ℕ) (z : (relative (TopPair.ofSubset U)).X j) :
    gradedMap «G» U f good (put _ j z)=put _ j ((relativeMap F).f j z) := by
  funext l
  by_cases h : l=j
  · subst l
    simp [gradedMap,put]
  · simp [gradedMap,put,h]

theorem graded_read (q : Signed τ N r k) :
    graded τ «G» N (read₀ B) q=gradedMap «G» U f good (graded υ U K B (map₀ r k q)) := by
  change put _ t (evaluate τ «G» N (read₀ B) q)=gradedMap «G» U f good (put _ t _)
  rw [graded_put,read_signed]

variable {c : ℕ} (A : NestedFlagHomotopies.System υ U K c)
local notation "along₀" => along τ «G» N υ U K ι φ equiv f good sends lands A
local notation "valS" => SignedNormalTotals.value τ «G» N along₀
local notation "valL" => SignedNormalTotals.value υ U K A
local notation "mapS" => SignedNormalTotals.systemMap τ «G» N along₀
local notation "mapL" => SignedNormalTotals.systemMap υ U K A
local notation "termsS" => SignedNormalTotals.terms τ «G» N along₀
local notation "termsL" => SignedNormalTotals.terms υ U K A
local notation "sumS" => SignedNormalTotals.diagonalSum τ «G» N termsS
local notation "sumL" => SignedNormalTotals.diagonalSum υ U K termsL
local notation "diagonal₀" => NestedResolutionMaps.diagonalMap τ υ N K ι φ sends equiv

theorem sum_read (n : ℕ) (q : diagonal τ N n) :
    sumS n q=gradedMap «G» U f good (sumL n (diagonal₀ n q)) := by
  change (∑ p∈Finset.antidiagonal n,termsS p.1 p.2 (q.val p.1 p.2))=
    gradedMap «G» U f good (∑ p∈Finset.antidiagonal n,termsL p.1 p.2 (map₀ p.1 p.2 (q.val p.1 p.2)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact graded_read τ «G» υ U N K ι φ equiv f good sends lands _ _

theorem chain_square : mapS=total₀ ≫ mapL ≫ NormalCycleTruncation.pairMap (c := c) F := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply NormalCycleTruncation.inclusion_injective (TopPair.ofSubset «G») c n
  change NormalCycleTruncation.inclusion _ c n (valS n z)=NormalCycleTruncation.inclusion _ c n
    (NormalCycleTruncation.pairComponent (c := c) F n (valL n (diagonal₀ n z)))
  erw [NormalCycleTruncation.pairComponent_read (c := c) F n,
    SignedNormalTotals.value_read τ «G» N along₀ n z, SignedNormalTotals.value_read υ U K A n (diagonal₀ n z)]
  exact congrArg (fun u : Graded (TopPair.ofSubset «G») => u (c+n))
    (sum_read τ «G» υ U N K ι φ equiv f good sends lands A n z)

#print axioms chain_square
end CriticalEmbedding.Coefficients.NestedEvaluationNaturality
