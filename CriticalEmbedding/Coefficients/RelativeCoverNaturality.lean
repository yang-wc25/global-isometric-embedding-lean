import CriticalEmbedding.Coefficients.RelativeCoverSequence
import CriticalEmbedding.Coefficients.RelativeMapNaturality

/-!
# Naturality of the original relative gluing sequence

A single map preserving the relative subspaces and the two open sets
induces every arrow of the short exact diagram. Its connecting maps
commute and its five-lemma comparison ends on the original map of pairs.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.RelativeCoverNaturality

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open SingularSubdivision.Realization SingularSubdivision.SmallChains TwoOpenExcision
open SingularChainComparison SupportedSingular RelativeCoverSequence
open SignedSingular

variable {X Y : TopCat.{0}} {k : ℕ}
variable (f : X ⟶ Y) (U : Set X) (P : Set Y) (hU : MapsTo f U P)
variable (A : Set X) (B : Set Y) (hA : MapsTo f A B)

def supportMap (k : ℕ) : inside X U k →ₗ[ℤ] inside Y P k :=
  ((push f k).comp (inside X U k).subtype).codRestrict _
    fun c => SignedCoverNaturality.ordinary_push_inside f U P hU c.val c.property

def patchMap (k : ℕ) : RelativeGroup U A k →ₗ[ℤ] RelativeGroup P B k :=
  (dropped U A k).mapQ _ (supportMap f U P hU k) (fun c hc =>
    SignedCoverNaturality.ordinary_push_inside f A B hA c.val hc)

theorem patchMap_project (k : ℕ) (c : inside X U k) :
    patchMap f U P hU A B hA k ((dropped U A k).mkQ c)=
      (dropped P B k).mkQ (supportMap f U P hU k c) := rfl

def patchComplexMap : quotientComplex U A ⟶ quotientComplex P B :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (patchMap f U P hU A B hA k)) (fun k => by
    rw [quotientComplex_d,quotientComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ q : RelativeGroup U A (k+1), _
    intro q
    obtain ⟨c,rfl⟩ := (dropped U A (k+1)).mkQ_surjective q
    change (dropped P B k).mkQ (subD P k (supportMap f U P hU (k+1) c))=
      (dropped P B k).mkQ (supportMap f U P hU k (subD U k c))
    apply congrArg (dropped P B k).mkQ
    exact Subtype.ext (push_differential f c.val).symm)

variable (V : Set X) (Q : Set Y) (hV : MapsTo f V Q)

include hU hV in
theorem pair_preserved : ∀ j,MapsTo f (pairCover U V j) (pairCover P Q j) := by
  rintro (_|_) <;> assumption

def doubleMap (k : ℕ) : DoubleGroup U V A k →ₗ[ℤ] DoubleGroup P Q B k :=
  (patchMap f U P hU A B hA k).prodMap (patchMap f V Q hV A B hA k)

def doubleComplexMap : doubleComplex U V A ⟶ doubleComplex P Q B :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (doubleMap f U P hU A B hA V Q hV k)) (fun k => by
    rw [doubleComplex_d,doubleComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ q : DoubleGroup U V A (k+1), _
    rintro ⟨qa,qb⟩
    obtain ⟨a,rfl⟩ := (dropped U A (k+1)).mkQ_surjective qa
    obtain ⟨b,rfl⟩ := (dropped V A (k+1)).mkQ_surjective qb
    apply Prod.ext
    · change (dropped P B k).mkQ (subD P k (supportMap f U P hU (k+1) a))=
        (dropped P B k).mkQ (supportMap f U P hU k (subD U k a))
      exact congrArg (dropped P B k).mkQ (Subtype.ext (push_differential f a.val).symm)
    · change (dropped Q B k).mkQ (subD Q k (supportMap f V Q hV (k+1) b))=
        (dropped Q B k).mkQ (supportMap f V Q hV k (subD V k b))
      exact congrArg (dropped Q B k).mkQ (Subtype.ext (push_differential f b.val).symm))

/-- Both squares are induced by pushforward of the same original
integral chains; only linearity is needed for the overlap signs. -/
def sequenceMap : sequence U V A ⟶ sequence P Q B where
  τ₁ := patchComplexMap f (U∩V) (P∩Q) (fun _ hx => ⟨hU hx.1,hV hx.2⟩) A B hA
  τ₂ := doubleComplexMap f U P hU A B hA V Q hV
  τ₃ := RelativeMapNaturality.smallComplexMap f A B hA (pairCover U V) (pairCover P Q)
    (pair_preserved f U P hU V Q hV)
  comm₁₂ := by
    apply HomologicalComplex.hom_ext
    intro k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ q : RelativeGroup (U∩V) A k, _
    intro q
    obtain ⟨c,rfl⟩ := (dropped (U∩V) A k).mkQ_surjective q
    apply Prod.ext
    · rfl
    · symm
      change patchMap f V Q hV A B hA k (-((dropped V A k).mkQ (subIncl inter_subset_right k c)))=
        -((dropped Q B k).mkQ (subIncl inter_subset_right k
          (supportMap f (U∩V) (P∩Q) (fun _ hx => ⟨hU hx.1,hV hx.2⟩) k c)))
      rw [map_neg]
      rfl
  comm₂₃ := by
    apply HomologicalComplex.hom_ext
    intro k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ q : DoubleGroup U V A k, _
    rintro ⟨qa,qb⟩
    obtain ⟨a,rfl⟩ := (dropped U A k).mkQ_surjective qa
    obtain ⟨b,rfl⟩ := (dropped V A k).mkQ_surjective qb
    symm
    change RelativeMapNaturality.smallMap f A B hA (pairCover U V) (pairCover P Q)
        (pair_preserved f U P hU V Q hV) k
        (additionMap U V A k ((dropped U A k).mkQ a,(dropped V A k).mkQ b))=
      additionMap P Q B k (patchMap f U P hU A B hA k ((dropped U A k).mkQ a),
        patchMap f V Q hV A B hA k ((dropped V A k).mkQ b))
    rw [additionMap_project,RelativeMapNaturality.smallMap_project,
      patchMap_project,patchMap_project,additionMap_project]
    apply congrArg (RelativeSmallChains.smallProjection (pairCover P Q) B k)
    exact Subtype.ext ((push f k).map_add a.val b.val)

theorem connecting_natural (k : ℕ) :
    homologyMap (sequenceMap f U P hU A B hA V Q hV).τ₃ (k+1) ≫ connecting P Q B k=
      connecting U V A k ≫ homologyMap (sequenceMap f U P hU A B hA V Q hV).τ₁ k :=
  (HomologicalComplex.HomologySequence.δ_naturality
    (sequenceMap f U P hU A B hA V Q hV)
    (sequence_shortExact U V A) (sequence_shortExact P Q B) (k+1) k rfl).symm

/-- The assumptions are the actual four comparison arrows of the
relative long exact diagram in the adjacent degrees. -/
theorem cover_comparison (k : ℕ)
    (h₁ : Epi (homologyMap (sequenceMap f U P hU A B hA V Q hV).τ₁ k))
    (h₂ : IsIso (homologyMap (sequenceMap f U P hU A B hA V Q hV).τ₂ k))
    (h₃ : ∀ j,(ComplexShape.down ℕ).Rel k j →
      IsIso (homologyMap (sequenceMap f U P hU A B hA V Q hV).τ₁ j))
    (h₄ : ∀ j,(ComplexShape.down ℕ).Rel k j →
      Mono (homologyMap (sequenceMap f U P hU A B hA V Q hV).τ₂ j)) :
    IsIso (homologyMap (sequenceMap f U P hU A B hA V Q hV).τ₃ k) :=
  HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃
    (sequenceMap f U P hU A B hA V Q hV)
    (sequence_shortExact U V A) (sequence_shortExact P Q B) k h₁ h₂ h₃ h₄

/-- Removing small-chain coordinates yields the same original pair map. -/
theorem original_cover_comparison (oU : IsOpen U) (oV : IsOpen V) (cover : U∪V=univ)
    (oP : IsOpen P) (oQ : IsOpen Q) (cover' : P∪Q=univ) (k : ℕ)
    (h₁ : Epi (homologyMap (sequenceMap f U P hU A B hA V Q hV).τ₁ k))
    (h₂ : IsIso (homologyMap (sequenceMap f U P hU A B hA V Q hV).τ₂ k))
    (h₃ : ∀ j,(ComplexShape.down ℕ).Rel k j →
      IsIso (homologyMap (sequenceMap f U P hU A B hA V Q hV).τ₁ j))
    (h₄ : ∀ j,(ComplexShape.down ℕ).Rel k j →
      Mono (homologyMap (sequenceMap f U P hU A B hA V Q hV).τ₂ j)) :
    IsIso ((LocalRelativeHomology.integral k).map (RelativeMapNaturality.pairMap f A B hA)) := by
  apply RelativeMapNaturality.original_comparison f A B hA (pairCover U V) (pairCover P Q)
    (pair_preserved f U P hU V Q hV) (pair_open U V oU oV) (pair_cover U V cover)
    (pair_open P Q oP oQ) (pair_cover P Q cover') k
  exact cover_comparison f U P hU A B hA V Q hV k h₁ h₂ h₃ h₄

#print axioms sequenceMap
#print axioms connecting_natural
#print axioms cover_comparison
#print axioms original_cover_comparison

end CriticalEmbedding.Coefficients.RelativeCoverNaturality
