import CriticalEmbedding.Coefficients.SignedCoverSequence

/-!
# Naturality and comparison for original signed open covers

An actual equivariant continuous map preserving the two covering sets
induces the entire short exact diagram. Its connecting map is natural.
The resulting comparison theorem concerns the homology map of the
original continuous map, after the small-chain coordinates are removed.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedCoverNaturality

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open SignedSingular SignedExcision SignedSubspaceChains SignedCoverHomology SignedCoverSequence
open SingularSubdivision.Realization

variable {X Y : TopCat.{0}} {J : Type*} {k : ℕ}

theorem ordinary_push_inside (f : X ⟶ Y) (U : Set X) (V : Set Y) (h : MapsTo f U V)
    (c : SingularChain X k) (hc : c∈TwoOpenExcision.inside X U k) :
    push f k c∈TwoOpenExcision.inside Y V k := by
  rw [← TwoOpenExcision.small_const] at hc
  refine small_map X (fun _ : Unit => U) _ (push f k) ?_ c hc
  intro σ _ hσ
  rw [push_atom]
  apply Finsupp.single_mem_supported ℤ 1
  change range (TopCat.toSSetObjEquiv Y _ (post f σ))⊆V
  rw [range_subset_iff]
  intro t
  rw [post_map]
  exact h (hσ ⟨t,rfl⟩)

theorem ordinary_push_small (f : X ⟶ Y) (U : J → Set X) (V : J → Set Y)
    (h : ∀ j,MapsTo f (U j) (V j)) (c : SingularChain X k) (hc : c∈small X U k) :
    push f k c∈small Y V k := by
  refine small_map X U _ (push f k) ?_ c hc
  intro σ j hσ
  rw [push_atom]
  apply atom_small Y V _ j
  rw [range_subset_iff]
  intro t
  rw [post_map]
  exact h j (hσ ⟨t,rfl⟩)

variable (τ : X ⟶ X) (υ : Y ⟶ Y) (f : X ⟶ Y) (hf : τ ≫ f=f ≫ υ)

theorem signed_map_inside (U : Set X) (V : Set Y) (h : MapsTo f U V)
    (q : ChainGroup τ k) (hq : q∈inside τ U k) :
    SignedSingular.map τ υ f hf k q∈inside υ V k := by
  obtain ⟨c,hc,rfl⟩ := hq
  exact ⟨push f k c,ordinary_push_inside f U V h c hc,rfl⟩

def supportMap (U : Set X) (V : Set Y) (h : MapsTo f U V) (k : ℕ) :
    inside τ U k →ₗ[ℤ] inside υ V k :=
  ((SignedSingular.map τ υ f hf k).comp (inside τ U k).subtype).codRestrict _
    fun q => signed_map_inside τ υ f hf U V h q.val q.property

def supportComplexMap (U : Set X) (V : Set Y) (h : MapsTo f U V) :
    subComplex τ U ⟶ subComplex υ V :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (supportMap τ υ f hf U V h k)) (fun k => by
    rw [subComplex_d,subComplex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun q => Subtype.ext (map_boundary τ υ f hf q.val).symm)

theorem signed_map_small (U : J → Set X) (V : J → Set Y)
    (h : ∀ j,MapsTo f (U j) (V j)) (q : ChainGroup τ k) (hq : q∈smallGroup τ U k) :
    SignedSingular.map τ υ f hf k q∈smallGroup υ V k := by
  obtain ⟨c,hc,rfl⟩ := hq
  exact ⟨push f k c,ordinary_push_small f U V h c hc,rfl⟩

def coverMap (U : J → Set X) (V : J → Set Y) (h : ∀ j,MapsTo f (U j) (V j)) (k : ℕ) :
    smallGroup τ U k →ₗ[ℤ] smallGroup υ V k :=
  ((SignedSingular.map τ υ f hf k).comp (smallGroup τ U k).subtype).codRestrict _
    fun q => signed_map_small τ υ f hf U V h q.val q.property

def coverComplexMap (U : J → Set X) (V : J → Set Y) (h : ∀ j,MapsTo f (U j) (V j)) :
    smallComplex τ U ⟶ smallComplex υ V :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (coverMap τ υ f hf U V h k)) (fun k => by
    rw [smallComplex_d,smallComplex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun q => Subtype.ext (map_boundary τ υ f hf q.val).symm)

theorem inclusion_natural (U : J → Set X) (V : J → Set Y) (h : ∀ j,MapsTo f (U j) (V j)) :
    coverComplexMap τ υ f hf U V h ≫ SignedCoverHomology.inclusion υ V=
      SignedCoverHomology.inclusion τ U ≫ SignedChainComplex.mapComplex τ υ f hf := by
  apply HomologicalComplex.hom_ext
  intro k
  rfl

section TwoSets

variable (U V : Set X) (U' V' : Set Y) (hU : MapsTo f U U') (hV : MapsTo f V V')

include hU hV in
theorem pair_preserved : ∀ j,MapsTo f (TwoOpenExcision.pairCover U V j)
    (TwoOpenExcision.pairCover U' V' j) := by
  intro j
  cases j with
  | false => exact hU
  | true => exact hV

def doubleMap (k : ℕ) : DoubleGroup τ U V k →ₗ[ℤ] DoubleGroup υ U' V' k :=
  (supportMap τ υ f hf U U' hU k).prodMap (supportMap τ υ f hf V V' hV k)

def doubleComplexMap : doubleComplex τ U V ⟶ doubleComplex υ U' V' :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (doubleMap τ υ f hf U V U' V' hU hV k)) (fun k => by
    rw [doubleComplex_d,doubleComplex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun q => Prod.ext
      (Subtype.ext (map_boundary τ υ f hf q.1.val).symm)
      (Subtype.ext (map_boundary τ υ f hf q.2.val).symm))

include f hf hU hV in
/-- The diagram is induced by the same original map on every summand. -/
def sequenceMap : sequence τ U V ⟶ sequence υ U' V' where
  τ₁ := supportComplexMap τ υ f hf (U∩V) (U'∩V') (fun _ hx => ⟨hU hx.1,hV hx.2⟩)
  τ₂ := doubleComplexMap τ υ f hf U V U' V' hU hV
  τ₃ := coverComplexMap τ υ f hf (TwoOpenExcision.pairCover U V)
    (TwoOpenExcision.pairCover U' V') (pair_preserved f U V U' V' hU hV)
  comm₁₂ := by
    apply HomologicalComplex.hom_ext
    intro k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    apply Prod.ext <;> apply Subtype.ext
    · rfl
    · exact (map_neg (SignedSingular.map τ υ f hf k) q.val).symm
  comm₂₃ := by
    apply HomologicalComplex.hom_ext
    intro k
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun q => Subtype.ext
      (map_add (SignedSingular.map τ υ f hf k) q.1.val q.2.val).symm

theorem connecting_natural (iU : Invariant τ U) (iU' : Invariant υ U') (k : ℕ) :
    homologyMap (sequenceMap τ υ f hf U V U' V' hU hV).τ₃ (k+1) ≫ connecting υ U' V' iU' k=
      connecting τ U V iU k ≫ homologyMap (sequenceMap τ υ f hf U V U' V' hU hV).τ₁ k :=
  HomologicalComplex.HomologySequence.δ_naturality
    (sequenceMap τ υ f hf U V U' V' hU hV)
    (sequence_shortExact τ U V iU) (sequence_shortExact υ U' V' iU') (k+1) k rfl

/-- A comparison on the intersection and the two actual support
complexes gives the comparison on the covering small complex. -/
theorem cover_comparison (iU : Invariant τ U) (iU' : Invariant υ U') (k : ℕ)
    (h₁ : Epi (homologyMap (sequenceMap τ υ f hf U V U' V' hU hV).τ₁ k))
    (h₂ : IsIso (homologyMap (sequenceMap τ υ f hf U V U' V' hU hV).τ₂ k))
    (h₃ : ∀ j,(ComplexShape.down ℕ).Rel k j →
      IsIso (homologyMap (sequenceMap τ υ f hf U V U' V' hU hV).τ₁ j))
    (h₄ : ∀ j,(ComplexShape.down ℕ).Rel k j →
      Mono (homologyMap (sequenceMap τ υ f hf U V U' V' hU hV).τ₂ j)) :
    IsIso (homologyMap (sequenceMap τ υ f hf U V U' V' hU hV).τ₃ k) :=
  HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃
    (sequenceMap τ υ f hf U V U' V' hU hV)
    (sequence_shortExact τ U V iU) (sequence_shortExact υ U' V' iU') k h₁ h₂ h₃ h₄

/-- The final comparison is the actual equivariant continuous map on
the original signed singular complexes, not an unspecified isomorphism. -/
theorem original_cover_comparison (iU : Invariant τ U) (iU' : Invariant υ U')
    (oU : IsOpen U) (oV : IsOpen V) (cover : U∪V=univ)
    (oU' : IsOpen U') (oV' : IsOpen V') (cover' : U'∪V'=univ) (k : ℕ)
    (h₁ : Epi (homologyMap (sequenceMap τ υ f hf U V U' V' hU hV).τ₁ k))
    (h₂ : IsIso (homologyMap (sequenceMap τ υ f hf U V U' V' hU hV).τ₂ k))
    (h₃ : ∀ j,(ComplexShape.down ℕ).Rel k j →
      IsIso (homologyMap (sequenceMap τ υ f hf U V U' V' hU hV).τ₁ j))
    (h₄ : ∀ j,(ComplexShape.down ℕ).Rel k j →
      Mono (homologyMap (sequenceMap τ υ f hf U V U' V' hU hV).τ₂ j)) :
    IsIso (homologyMap (SignedChainComplex.mapComplex τ υ f hf) k) := by
  let φ := sequenceMap τ υ f hf U V U' V' hU hV
  let e := smallHomologyIso τ (TwoOpenExcision.pairCover U V)
    (pair_open U V oU oV) (pair_cover U V cover) k
  let e' := smallHomologyIso υ (TwoOpenExcision.pairCover U' V')
    (pair_open U' V' oU' oV') (pair_cover U' V' cover') k
  letI : IsIso (homologyMap φ.τ₃ k) :=
    cover_comparison τ υ f hf U V U' V' hU hV iU iU' k h₁ h₂ h₃ h₄
  have hn : homologyMap φ.τ₃ k ≫ e'.hom=
      e.hom ≫ homologyMap (SignedChainComplex.mapComplex τ υ f hf) k := by
    change homologyMap _ k ≫ homologyMap _ k=homologyMap _ k ≫ homologyMap _ k
    rw [← homologyMap_comp,← homologyMap_comp]
    exact congrArg (fun g => homologyMap g k)
      (inclusion_natural τ υ f hf (TwoOpenExcision.pairCover U V)
        (TwoOpenExcision.pairCover U' V') (pair_preserved f U V U' V' hU hV))
  have he : homologyMap (SignedChainComplex.mapComplex τ υ f hf) k=
      e.inv ≫ homologyMap φ.τ₃ k ≫ e'.hom := by
    apply (cancel_epi e.hom).mp
    simpa only [← Category.assoc,Iso.hom_inv_id,Category.id_comp] using hn.symm
  rw [he]
  infer_instance

end TwoSets

#print axioms supportComplexMap
#print axioms connecting_natural
#print axioms original_cover_comparison

end CriticalEmbedding.Coefficients.SignedCoverNaturality
