import CriticalEmbedding.Coefficients.NormalCycleTruncation
import CriticalEmbedding.Coefficients.DeletedSignedInclusion
import CriticalEmbedding.Coefficients.SignedCoverArrows

/-! Homological comparison on the same retained parameter pair.

The augmentation squares are cancelled in degree k of the actual
chain complexes.  The pair homology is shifted to degree c+k once,
using the natural truncation isomorphism.  The retained cover transfer
keeps both deck maps and the commuting square explicit.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.RetainedThomHomology
open CategoryTheory Set Function

private theorem invert_left_of_triangle {C : Type*} [Category C] {A B «D» : C} (x : A ⟶ B) (y : B ⟶ «D»)
    (z : A ⟶ «D») [IsIso y] [IsIso z] (e : x ≫ y=z) : IsIso x := by
  have i : x=z ≫ inv y := (by apply (cancel_mono y).mp; simpa only [Category.assoc,IsIso.inv_hom_id,
    Category.comp_id] using e : x=z ≫ inv y)
  exact i.symm ▸ (inferInstance : IsIso (z ≫ inv y))

private theorem invert_right_of_triangle {C : Type*} [Category C] {A B «D» : C} (x : A ⟶ B) (y : B ⟶ «D»)
    (z : A ⟶ «D») [IsIso x] [IsIso z] (e : x ≫ y=z) : IsIso y := by
  have i : y=inv x ≫ z := (by apply (cancel_epi x).mp; simpa only [←Category.assoc,IsIso.hom_inv_id,
    Category.id_comp] using e : y=inv x ≫ z)
  exact i.symm ▸ (inferInstance : IsIso (inv x ≫ z))

private theorem transport_total_isIso {C : Type*} [Category C] {A B U V W : C}
    (first : A ⟶ B) (sm : B ⟶ U) (vertical : U ⟶ V) (last : A ⟶ W) (lg : W ⟶ V)
    (iFirst : IsIso first) (iSm : IsIso sm) (iLast : IsIso last) (iLg : IsIso lg)
    (eq : (first ≫ sm) ≫ vertical = last ≫ lg) : IsIso vertical := by
  letI := iFirst
  letI := iSm
  letI := iLast
  letI := iLg
  exact invert_right_of_triangle (first ≫ sm) vertical (last ≫ lg) eq

theorem marked_degree_room {n k : ℕ} (bound : k ≤ n/20+1) :
    k+1 < n+6-(n+1-n/20) := by
  have := Nat.div_le_self n 20
  omega

section RetainedTransfer

open ColorCarrier.RelativeDisks SignedSubspaceChains

-- Both inputs use the retained subsets.  Destructure the square before
-- specializing its maps to the physical incidence and discriminant spaces.
theorem transferOnRetained {X Y U V : TopCat.{0}} {R : Type}
    (d : X ⟶ X) (e : Y ⟶ Y) (f : X ⟶ Y) (hf : d ≫ f = f ≫ e)
    (A : Set X) (B : Set Y) (iA : SignedExcision.Invariant d A) (iB : SignedExcision.Invariant e B)
    (keep : MapsTo f A B) (τ : U ⟶ U) (υ : V ⟶ V) (g : U ⟶ V) (hg : τ ≫ g = g ≫ υ)
    (a₀ : A → R) (b₀ : B → R) (u₀ : U → R) (v₀ : V → R) (k : ℕ)
    (source : IsIso (signedEmbedding d A iA k) ∧ IsIso (signedEmbedding e B iB k) ∧
      IsIso (HomologicalComplex.homologyMap (retainedSignedMap d e f hf A B iA iB keep) k))
    (diagram : ∃ (s : A ≃ₜ U) (l : B ≃ₜ V),
      (∀ x,s (deck d A iA x) = τ (s x)) ∧
      (∀ y,l (deck e B iB y) = υ (l y)) ∧
      (∀ x,u₀ (s x) = a₀ x) ∧ (∀ y,v₀ (l y) = b₀ y) ∧
      ∀ x,l (retainedMap f A B keep x) = g (s x)) :
    IsIso (HomologicalComplex.homologyMap (SignedChainComplex.mapComplex τ υ g hg) k) := by
  obtain ⟨s,l,hs,hl,_,_,comm⟩ := diagram
  have sourceEquiv (x : A) : retainedMap f A B keep (deck d A iA x) =
      deck e B iB (retainedMap f A B keep x) :=
    congrArg (fun q : TopCat.of A ⟶ TopCat.of B => q x)
      (retainedMap_deck d e f hf A B iA iB keep)
  have targetEquiv (x : U) : g (τ x) = υ (g x) :=
    congrArg (fun q : U ⟶ V => q x) hg
  exact SignedCoverArrows.transfer (X := ↥A) (Y := ↥B) (U := ↥U) (V := ↥V)
    (deck d A iA).hom (deck e B iB).hom τ.hom υ.hom
    (retainedMap f A B keep).hom g.hom s l sourceEquiv targetEquiv hs hl comm k source.2.2

end RetainedTransfer

private theorem isoOfPairMap {P Q : TopPair.{0}} (f : P ⟶ Q) (c k : ℕ)
    (h : IsIso (HomologicalComplex.homologyMap (NormalCycleTruncation.pairMap (c := c) f) k)) :
    IsIso ((LocalRelativeHomology.integral (c+k)).map f) := by
  letI := h
  exact invert_right_of_triangle (NormalCycleTruncation.homologyIso P c k).hom
    ((LocalRelativeHomology.integral (c+k)).map f)
    (HomologicalComplex.homologyMap (NormalCycleTruncation.pairMap (c := c) f) k ≫
      (NormalCycleTruncation.homologyIso Q c k).hom)
    (NormalCycleTruncation.pairMap_homology (c := c) f k).symm

-- Both augmentations are compared on the same source. Transport the
-- bottom map in degree k before cancelling the target augmentation.
theorem resolutionIsoOfSquare
    {A B X Y : ChainComplex SingularChainComparison.IntMod ℕ}
    {t : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {g : X ⟶ Y}
    (k : ℕ) (sq : t ≫ b = a ≫ g)
    (ha : IsIso (HomologicalComplex.homologyMap a k))
    (hb : IsIso (HomologicalComplex.homologyMap b k))
    (hg : IsIso (HomologicalComplex.homologyMap g k)) :
    IsIso (HomologicalComplex.homologyMap t k) := by
  letI := ha
  letI := hb
  letI := hg
  exact invert_left_of_triangle (HomologicalComplex.homologyMap t k)
    (HomologicalComplex.homologyMap b k)
    (HomologicalComplex.homologyMap a k ≫ HomologicalComplex.homologyMap g k)
    ((HomologicalComplex.homologyMap_comp t b k).symm.trans
      ((congrArg (fun q : A ⟶ Y => HomologicalComplex.homologyMap q k) sq).trans
        (HomologicalComplex.homologyMap_comp a g k)))

theorem resolutionIsoAtIdentity
    {A : ChainComplex SingularChainComparison.IntMod ℕ} {g : A ⟶ A}
    (k : ℕ) (ident : g = 𝟙 A) : IsIso (HomologicalComplex.homologyMap g k) := by
  rw [ident, HomologicalComplex.homologyMap_id]
  infer_instance

-- Keep the two naturality squares tied to the endpoints of the same homotopy.
def saturatedTransport
    {A B W : ChainComplex SingularChainComparison.IntMod ℕ}
    {P Q : TopPair.{0}} {c : ℕ}
    {x y : A ⟶ NormalCycleTruncation.complex Q c} {l : A ⟶ B} {r : A ⟶ W}
    {u u' : B ⟶ NormalCycleTruncation.complex P c}
    {v v' : W ⟶ NormalCycleTruncation.complex Q c}
    {p f : P ⟶ Q} {j : Q ⟶ Q}
    (H : _root_.Homotopy x y)
    (small : x = l ≫ u ≫ NormalCycleTruncation.pairMap (c := c) p)
    (large : y = r ≫ v ≫ NormalCycleTruncation.pairMap (c := c) j)
    (left : u = u') (right : v = v') (actual : p = f) (ident : j = 𝟙 Q) :
    _root_.Homotopy (l ≫ u' ≫ NormalCycleTruncation.pairMap (c := c) f) (r ≫ v') := by
  rw [left,actual] at small
  rw [right,ident,NormalCycleTruncation.pairMap_id,Category.comp_id] at large
  rw [← small,← large]
  exact H

-- The comparison takes place in degree k of the truncated complex.
-- The natural pair isomorphism supplies the shift to c+k only once.
theorem retainedOfHomotopy
    {A B W : ChainComplex SingularChainComparison.IntMod ℕ}
    {P Q : TopPair.{0}} (f : P ⟶ Q) (c k : ℕ)
    (l : A ⟶ B) (u : B ⟶ NormalCycleTruncation.complex P c)
    (r : A ⟶ W) (v : W ⟶ NormalCycleTruncation.complex Q c)
    (hl : IsIso (HomologicalComplex.homologyMap l k))
    (hu : IsIso (HomologicalComplex.homologyMap u k))
    (hr : IsIso (HomologicalComplex.homologyMap r k))
    (hv : IsIso (HomologicalComplex.homologyMap v k))
    (H : _root_.Homotopy (l ≫ u ≫ NormalCycleTruncation.pairMap (c := c) f) (r ≫ v)) :
    IsIso ((LocalRelativeHomology.integral (c+k)).map f) := by
  apply isoOfPairMap f c k
  refine transport_total_isIso (HomologicalComplex.homologyMap l k)
    (HomologicalComplex.homologyMap u k)
    (HomologicalComplex.homologyMap (NormalCycleTruncation.pairMap (c := c) f) k)
    (HomologicalComplex.homologyMap r k) (HomologicalComplex.homologyMap v k) hl hu hr hv ?_
  simpa only [HomologicalComplex.homologyMap_comp,Category.assoc] using H.homologyMap_eq k


#print axioms marked_degree_room
#print axioms transferOnRetained
#print axioms resolutionIsoOfSquare
#print axioms resolutionIsoAtIdentity
#print axioms saturatedTransport
#print axioms retainedOfHomotopy
end CriticalEmbedding.Coefficients.RetainedThomHomology
