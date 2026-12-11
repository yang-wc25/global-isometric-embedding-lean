import CriticalEmbedding.Coefficients.SignedSubspaceChains

/-! Naturality of deletion on signed chains for the given inclusion of
topological spaces. The undeleted homotopy is used only in the bottom
row of the square. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks

open Function Set CategoryTheory HomologicalComplex SupportedSingular SignedSubspaceChains
open scoped Classical Topology

variable {X Y : TopCat.{0}} (σ : X ⟶ X) (τ : Y ⟶ Y) (f : X ⟶ Y) (hf : σ ≫ f=f ≫ τ)
    (A : Set X) (B : Set Y) (iA : SignedExcision.Invariant σ A) (iB : SignedExcision.Invariant τ B)
    (keep : MapsTo f A B)

def retainedMap : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun x => ⟨f x.val,keep x.property⟩,(f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

include hf in
theorem retainedMap_deck :
    deck σ A iA ≫ retainedMap f A B keep = retainedMap f A B keep ≫ deck τ B iB := by
  ext x
  exact congrArg (fun h : X ⟶ Y => h x.val) hf

def retainedSignedMap : SignedChainComplex.complex (deck σ A iA) ⟶ SignedChainComplex.complex (deck τ B iB) :=
  SignedChainComplex.mapComplex (deck σ A iA) (deck τ B iB) (retainedMap f A B keep)
    (retainedMap_deck σ τ f hf A B iA iB keep)

def signedEmbedding (k : ℕ) :=
  homologyMap (SignedChainComplex.mapComplex (deck σ A iA) σ (embed A) (deck_embed σ A iA)) k

theorem retainedSigned_natural (k : ℕ) :
    homologyMap (retainedSignedMap σ τ f hf A B iA iB keep) k ≫ signedEmbedding τ B iB k =
      signedEmbedding σ A iA k ≫ homologyMap (SignedChainComplex.mapComplex σ τ f hf) k := by
  have half : deck σ A iA ≫ (embed A ≫ f)=(embed A ≫ f) ≫ τ := by
    rw [←Category.assoc,deck_embed,Category.assoc,hf,Category.assoc]
  change homologyMap _ k ≫ homologyMap _ k=homologyMap _ k ≫ homologyMap _ k
  rw [←homologyMap_comp,←homologyMap_comp]
  apply congrArg (fun h => homologyMap h k)
  calc
    _ = SignedChainComplex.mapComplex (deck σ A iA) τ (retainedMap f A B keep ≫ embed B)
        (show deck σ A iA ≫ (retainedMap f A B keep ≫ embed B)=(retainedMap f A B keep ≫ embed B) ≫ τ from half) :=
      (SignedChainComplex.mapComplex_comp (deck σ A iA) (deck τ B iB) τ
        (retainedMap f A B keep) (embed B) (retainedMap_deck σ τ f hf A B iA iB keep)
        (deck_embed τ B iB) half).symm
    _ = SignedChainComplex.mapComplex (deck σ A iA) τ (embed A ≫ f) half := rfl
    _ = _ := SignedChainComplex.mapComplex_comp (deck σ A iA) σ τ
      (embed A) f (deck_embed σ A iA) hf half

/-- An isomorphism of the original homology groups and the two actual
deletion inclusions give an isomorphism induced by the restricted map. -/
theorem retainedSigned_isIso (k : ℕ) (small : IsIso (signedEmbedding σ A iA k))
    (large : IsIso (signedEmbedding τ B iB k))
    (whole : IsIso (homologyMap (SignedChainComplex.mapComplex σ τ f hf) k)) :
    IsIso (homologyMap (retainedSignedMap σ τ f hf A B iA iB keep) k) := by
  letI := small
  letI := large
  letI := whole
  let e := asIso (signedEmbedding τ B iB k)
  have eqn : homologyMap (retainedSignedMap σ τ f hf A B iA iB keep) k=
      signedEmbedding σ A iA k ≫ homologyMap (SignedChainComplex.mapComplex σ τ f hf) k ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [show e.hom = signedEmbedding τ B iB k from asIso_hom _]
    exact retainedSigned_natural σ τ f hf A B iA iB keep k
  rw [eqn]
  infer_instance

#print axioms retainedSigned_natural
#print axioms retainedSigned_isIso

end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks
