import CriticalEmbedding.Coefficients.SignedChainComplex

/-! Strict naturality for a square of continuous equivariant maps on
primitive generator covers, including the actual integral signed
homology homomorphism. -/

noncomputable section
set_option autoImplicit false
namespace CriticalEmbedding.Coefficients.SignedCoverArrows
open CategoryTheory HomologicalComplex SignedChainComplex

variable {X Y U V : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace U] [TopologicalSpace V]
  (τ : C(X,X)) (σ : C(Y,Y)) (δ : C(U,U)) (γ : C(V,V))

def equivariant {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : C(X,X)) (b : C(Y,Y)) (f : C(X,Y)) (h : ∀ x,f (a x)=b (f x)) :
    TopCat.ofHom a ≫ TopCat.ofHom f=TopCat.ofHom f ≫ TopCat.ofHom b :=
  TopCat.ext h

def chainMap (f : C(X,Y)) (h : ∀ x,f (τ x)=σ (f x)) :=
  mapComplex (TopCat.ofHom τ) (TopCat.ofHom σ) (TopCat.ofHom f) (equivariant τ σ f h)

private theorem chainMap_congr (f g : C(X,Y)) (hf : ∀ x,f (τ x)=σ (f x))
    (hg : ∀ x,g (τ x)=σ (g x)) (eq : f=g) :
    chainMap τ σ f hf=chainMap τ σ g hg := by
  subst g
  rfl

theorem compose {P : Type} [TopologicalSpace P] (θ : C(P,P)) (f : C(X,Y)) (g : C(Y,P))
    (hf : ∀ x,f (τ x)=σ (f x)) (hg : ∀ y,g (σ y)=θ (g y)) :
    chainMap τ σ f hf ≫ chainMap σ θ g hg=
      chainMap τ θ (g.comp f) (fun x => (congrArg g (hf x)).trans (hg _)) :=
  (mapComplex_comp _ _ _ _ _ _ _ _).symm

private def continuousMapOfHomeomorph {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (e : S ≃ₜ T) : C(S,T) := ⟨e,e.continuous⟩

def iso (e : X ≃ₜ Y) (h : ∀ x,e (τ x)=σ (e x)) :
    complex (TopCat.ofHom τ) ≅ complex (TopCat.ofHom σ) := by
  let f := (continuousMapOfHomeomorph e)
  let g := (continuousMapOfHomeomorph e.symm)
  have hg (y : Y) : g (σ y)=τ (g y) := by
    apply e.injective
    change e (e.symm (σ y))=e (τ (e.symm y))
    rw [e.apply_symm_apply,h,e.apply_symm_apply]
  refine ⟨chainMap τ σ f h,chainMap σ τ g hg,?_,?_⟩
  · have eq : g.comp f=ContinuousMap.id X := ContinuousMap.ext e.symm_apply_apply
    exact (compose τ σ τ f g h hg).trans ((chainMap_congr τ τ _ (ContinuousMap.id X) _
      (fun _ => rfl) eq).trans (mapComplex_id _ _))
  · have eq : f.comp g=ContinuousMap.id Y := ContinuousMap.ext e.apply_symm_apply
    exact (compose σ τ σ g f hg h).trans ((chainMap_congr σ σ _ (ContinuousMap.id Y) _
      (fun _ => rfl) eq).trans (mapComplex_id _ _))

variable (f : C(X,Y)) (g : C(U,V)) (e : X ≃ₜ U) (d : Y ≃ₜ V)
  (hf : ∀ x,f (τ x)=σ (f x)) (hg : ∀ x,g (δ x)=γ (g x))
  (he : ∀ x,e (τ x)=δ (e x)) (hd : ∀ x,d (σ x)=γ (d x))
  (sq : ∀ x,d (f x)=g (e x))

include sq in
/-- The equal maps send every simplex to the same actual topological
map and hence induce equal maps on the signed coinvariant chains. -/
theorem chain_square :
    chainMap τ σ f hf ≫ (iso σ γ d hd).hom =
      (iso τ δ e he).hom ≫ chainMap δ γ g hg := by
  change chainMap τ σ f hf ≫ chainMap σ γ (continuousMapOfHomeomorph d) hd=
    chainMap τ δ (continuousMapOfHomeomorph e) he ≫ chainMap δ γ g hg
  have same : (continuousMapOfHomeomorph d).comp f=g.comp (continuousMapOfHomeomorph e) := ContinuousMap.ext sq
  exact (compose τ σ γ f (continuousMapOfHomeomorph d) hf hd).trans
    ((chainMap_congr τ γ _ _ _ _ same).trans (compose τ δ γ (continuousMapOfHomeomorph e) g he hg).symm)

include sq in
theorem homology_square (k : ℕ) :
    homologyMap (chainMap τ σ f hf) k ≫ homologyMap (iso σ γ d hd).hom k =
      homologyMap (iso τ δ e he).hom k ≫ homologyMap (chainMap δ γ g hg) k := by
  rw [← homologyMap_comp,chain_square τ σ δ γ f g e d hf hg he hd sq,homologyMap_comp]

private theorem isIso_of_square {C : Type*} [Category C] {A B X Y : C}
    (l : A ≅ X) (r : B ≅ Y) (s : A ≅ B) (t : X ⟶ Y)
    (comm : l.hom ≫ t=s.hom ≫ r.hom) : IsIso t := by
  have first : t=l.inv ≫ (l.hom ≫ t) := (l.inv_hom_id_assoc t).symm
  have second : l.inv ≫ (l.hom ≫ t)=l.inv ≫ (s.hom ≫ r.hom) :=
    congrArg (fun h : A ⟶ Y => l.inv ≫ h) comm
  have factor : t=(l.symm ≪≫ (s ≪≫ r)).hom := first.trans second
  exact factor.symm ▸ (inferInstance : IsIso (l.symm ≪≫ (s ≪≫ r)).hom)

include he hd sq in
/-- If the retained marked arrow induces the given isomorphism, the
same holds for the horizontal arrow of true normal generators. -/
theorem transfer (k : ℕ) (source : IsIso (homologyMap (chainMap τ σ f hf) k)) :
    IsIso (homologyMap (chainMap δ γ g hg) k) := by
  let E := (homologyFunctor SingularChainComparison.IntMod _ k).mapIso (iso τ δ e he)
  let D := (homologyFunctor SingularChainComparison.IntMod _ k).mapIso (iso σ γ d hd)
  letI : IsIso (homologyMap (chainMap τ σ f hf) k) := source
  let A := asIso (homologyMap (chainMap τ σ f hf) k)
  have comm : E.hom ≫ homologyMap (chainMap δ γ g hg) k=A.hom ≫ D.hom :=
    (homology_square τ σ δ γ f g e d hf hg he hd sq k).symm
  exact isIso_of_square E D A (homologyMap (chainMap δ γ g hg) k) comm

end CriticalEmbedding.Coefficients.SignedCoverArrows
