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

theorem compose {P : Type} [TopologicalSpace P] (θ : C(P,P)) (f : C(X,Y)) (g : C(Y,P))
    (hf : ∀ x,f (τ x)=σ (f x)) (hg : ∀ y,g (σ y)=θ (g y)) :
    chainMap τ σ f hf ≫ chainMap σ θ g hg=
      chainMap τ θ (g.comp f) (fun x => (congrArg g (hf x)).trans (hg _)) :=
  (mapComplex_comp _ _ _ _ _ _ _ _).symm

def iso (e : X ≃ₜ Y) (h : ∀ x,e (τ x)=σ (e x)) :
    complex (TopCat.ofHom τ) ≅ complex (TopCat.ofHom σ) := by
  let f := e.toContinuousMap
  let g := e.symm.toContinuousMap
  have hg (y : Y) : g (σ y)=τ (g y) := by
    apply e.injective
    change e (e.symm (σ y))=e (τ (e.symm y))
    rw [e.apply_symm_apply,h,e.apply_symm_apply]
  refine ⟨chainMap τ σ f h,chainMap σ τ g hg,?_,?_⟩
  · rw [compose]
    have eq : g.comp f=ContinuousMap.id X := ContinuousMap.ext e.symm_apply_apply
    simp only [chainMap,eq]
    apply mapComplex_id
  · rw [compose]
    have eq : f.comp g=ContinuousMap.id Y := ContinuousMap.ext e.apply_symm_apply
    simp only [chainMap,eq]
    apply mapComplex_id

variable (f : C(X,Y)) (g : C(U,V)) (e : X ≃ₜ U) (d : Y ≃ₜ V)
  (hf : ∀ x,f (τ x)=σ (f x)) (hg : ∀ x,g (δ x)=γ (g x))
  (he : ∀ x,e (τ x)=δ (e x)) (hd : ∀ x,d (σ x)=γ (d x))
  (sq : ∀ x,d (f x)=g (e x))

/-- The equal maps send every simplex to the same actual topological
map and hence induce equal maps on the signed coinvariant chains. -/
theorem chain_square :
    chainMap τ σ f hf ≫ (iso σ γ d hd).hom =
      (iso τ δ e he).hom ≫ chainMap δ γ g hg := by
  change chainMap τ σ f hf ≫ chainMap σ γ d.toContinuousMap hd=
    chainMap τ δ e.toContinuousMap he ≫ chainMap δ γ g hg
  rw [compose,compose]
  have same : d.toContinuousMap.comp f=g.comp e.toContinuousMap := ContinuousMap.ext sq
  simp only [same]

theorem homology_square (k : ℕ) :
    homologyMap (chainMap τ σ f hf) k ≫ homologyMap (iso σ γ d hd).hom k =
      homologyMap (iso τ δ e he).hom k ≫ homologyMap (chainMap δ γ g hg) k := by
  rw [← homologyMap_comp,chain_square τ σ δ γ f g e d hf hg he hd sq,homologyMap_comp]

/-- If the retained marked arrow induces the given isomorphism, the
same holds for the horizontal arrow of true normal generators. -/
theorem transfer (k : ℕ) (source : IsIso (homologyMap (chainMap τ σ f hf) k)) :
    IsIso (homologyMap (chainMap δ γ g hg) k) := by
  let E := (homologyFunctor SingularChainComparison.IntMod _ k).mapIso (iso τ δ e he)
  let D := (homologyFunctor SingularChainComparison.IntMod _ k).mapIso (iso σ γ d hd)
  letI := source
  have eq : homologyMap (chainMap δ γ g hg) k=E.inv ≫ homologyMap (chainMap τ σ f hf) k ≫ D.hom := by
    apply (cancel_epi E.hom).mp
    simpa only [Iso.hom_inv_id_assoc] using (homology_square τ σ δ γ f g e d hf hg he hd sq k).symm
  rw [eq]
  infer_instance

end CriticalEmbedding.Coefficients.SignedCoverArrows
