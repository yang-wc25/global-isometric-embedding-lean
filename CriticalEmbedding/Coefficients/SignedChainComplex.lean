import CriticalEmbedding.Coefficients.SingularChainComparison
import Mathlib.Algebra.Homology.Homotopy

/-!
# The actual complex of signed singular chains

The degreewise signed quotient is assembled into a chain complex over
the integers. Its maps are induced by genuine maps of covering spaces.
An equivariant homotopy of the original integral chain maps descends
component by component; no exactness of taking coinvariants is assumed.
In particular the explicit signed subdivision prism induces the identity
on the homology of this complex.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedChainComplex

open CategoryTheory HomologicalComplex SignedSingular SingularSubdivision.Realization
open scoped Classical

abbrev IntMod := SingularChainComparison.IntMod

variable {X Y Z : TopCat.{0}}

def complex (τ : X ⟶ X) : ChainComplex IntMod ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (ChainGroup τ k))
    (fun k => ModuleCat.ofHom (boundary τ k)) (fun k => by
      apply ModuleCat.hom_ext
      exact LinearMap.ext (boundary_squared τ))

@[simp] theorem complex_d (τ : X ⟶ X) (k : ℕ) :
    (complex τ).d (k+1) k=ModuleCat.ofHom (boundary τ k) :=
  ChainComplex.of_d (fun j : ℕ => ModuleCat.of ℤ (ChainGroup τ j))
    (fun j : ℕ => ModuleCat.ofHom (boundary τ j)) k

def mapComplex (τ : X ⟶ X) (υ : Y ⟶ Y) (f : X ⟶ Y) (h : τ ≫ f=f ≫ υ) :
    complex τ ⟶ complex υ :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (SignedSingular.map τ υ f h k)) (fun k => by
    rw [complex_d,complex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun q => (map_boundary τ υ f h q).symm)

theorem mapComplex_project (τ : X ⟶ X) (υ : Y ⟶ Y) (f : X ⟶ Y)
    (h : τ ≫ f=f ≫ υ) (k : ℕ) (c : SingularChain X k) :
    (mapComplex τ υ f h).f k (projection τ k c)=projection υ k (push f k c) := rfl

def projectComplex (τ : X ⟶ X) : SingularChainComparison.complex X ⟶ complex τ :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (projection τ k)) (fun k => by
    rw [SingularChainComparison.complex_d,complex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun _ => rfl)

theorem project_natural (τ : X ⟶ X) (υ : Y ⟶ Y) (f : X ⟶ Y) (h : τ ≫ f=f ≫ υ) :
    SingularChainComparison.mapComplex f ≫ projectComplex υ=
      projectComplex τ ≫ mapComplex τ υ f h := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun _ => rfl

theorem mapComplex_id (τ : X ⟶ X) (h : τ ≫ 𝟙 X=𝟙 X ≫ τ) :
    mapComplex τ τ (𝟙 X) h=𝟙 (complex τ) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  obtain ⟨c,rfl⟩ := projection_surjective τ k q
  change projection τ k (push (𝟙 X) k c)=projection τ k c
  rw [push_id]

theorem mapComplex_comp (τ : X ⟶ X) (υ : Y ⟶ Y) (ω : Z ⟶ Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : τ ≫ f=f ≫ υ) (hg : υ ≫ g=g ≫ ω)
    (hfg : τ ≫ (f ≫ g)=(f ≫ g) ≫ ω) :
    mapComplex τ ω (f ≫ g) hfg=mapComplex τ υ f hf ≫ mapComplex υ ω g hg := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  obtain ⟨c,rfl⟩ := projection_surjective τ k q
  change projection ω k (push (f ≫ g) k c)=projection ω k (push g k (push f k c))
  rw [push_comp]

section Descent

variable (τ : X ⟶ X) (υ : Y ⟶ Y) (f g : X ⟶ Y)
  (hf : τ ≫ f=f ≫ υ) (hg : τ ≫ g=g ≫ υ)
  (H : _root_.Homotopy (SingularChainComparison.mapComplex f) (SingularChainComparison.mapComplex g))
  (equivariant : ∀ (i j : ℕ) (c : SingularChain X i),
    H.hom i j (push τ i c)=push υ j (H.hom i j c))

def ordinaryComponent (i j : ℕ) : SingularChain X i →ₗ[ℤ] SingularChain Y j :=
  (H.hom i j).hom

def signedComponent (i j : ℕ) : ChainGroup τ i →ₗ[ℤ] ChainGroup υ j :=
  SignedCoinvariant.descend (push τ i) (push υ j) (ordinaryComponent f g H i j)
    (equivariant i j)

def component (i j : ℕ) : (complex τ).X i ⟶ (complex υ).X j :=
  ModuleCat.ofHom (signedComponent τ υ f g H equivariant i j)

@[simp] theorem signedComponent_project (i j : ℕ) (c : SingularChain X i) :
    signedComponent τ υ f g H equivariant i j (projection τ i c)=
      projection υ j (ordinaryComponent f g H i j c) := rfl

@[simp] theorem component_project (i j : ℕ) (c : SingularChain X i) :
    component τ υ f g H equivariant i j (projection τ i c)=
      projection υ j (ordinaryComponent f g H i j c) := rfl

/-- This uses an actual homotopy of chain maps and its actual commuting
components. Taking a signed quotient is not assumed to preserve homology
isomorphisms in the absence of those homotopy data. -/
def descendHomotopy : _root_.Homotopy (mapComplex τ υ f hf) (mapComplex τ υ g hg) where
  hom := component τ υ f g H equivariant
  zero i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨c,rfl⟩ := projection_surjective τ i q
    change signedComponent τ υ f g H equivariant i j (projection τ i c)=0
    have hz : ordinaryComponent f g H i j=0 := by
      change (H.hom i j).hom=0
      rw [H.zero i j hij]
      rfl
    rw [signedComponent_project,hz,LinearMap.zero_apply,map_zero]
    rfl
  comm n := by
    cases n with
    | zero =>
      rw [_root_.Homotopy.dNext_zero_chainComplex,_root_.Homotopy.prevD_chainComplex,
        zero_add,complex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨c,rfl⟩ := projection_surjective τ 0 q
      have hh := H.comm 0
      rw [_root_.Homotopy.dNext_zero_chainComplex,_root_.Homotopy.prevD_chainComplex,
        zero_add,SingularChainComparison.complex_d] at hh
      have h := congrArg (fun L : (SingularChainComparison.complex X).X 0 ⟶
        (SingularChainComparison.complex Y).X 0 => L c) hh
      change push f 0 c=differential Y 0 (ordinaryComponent f g H 0 1 c)+push g 0 c at h
      change projection υ 0 (push f 0 c)=
        boundary υ 0 (signedComponent τ υ f g H equivariant 0 1 (projection τ 0 c))+
          projection υ 0 (push g 0 c)
      rw [signedComponent_project,boundary_project,← map_add]
      exact congrArg (projection υ 0) h
    | succ n =>
      rw [_root_.Homotopy.dNext_succ_chainComplex,_root_.Homotopy.prevD_chainComplex,
        complex_d,complex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨c,rfl⟩ := projection_surjective τ (n+1) q
      have hh := H.comm (n+1)
      rw [_root_.Homotopy.dNext_succ_chainComplex,_root_.Homotopy.prevD_chainComplex,
        SingularChainComparison.complex_d,SingularChainComparison.complex_d] at hh
      have h := congrArg (fun L : (SingularChainComparison.complex X).X (n+1) ⟶
        (SingularChainComparison.complex Y).X (n+1) => L c) hh
      change push f (n+1) c=ordinaryComponent f g H n (n+1) (differential X n c)+
        differential Y (n+1) (ordinaryComponent f g H (n+1) (n+2) c)+push g (n+1) c at h
      change projection υ (n+1) (push f (n+1) c)=
        signedComponent τ υ f g H equivariant n (n+1) (boundary τ n (projection τ (n+1) c))+
          boundary υ (n+1) (signedComponent τ υ f g H equivariant (n+1) (n+2) (projection τ (n+1) c))+
          projection υ (n+1) (push g (n+1) c)
      rw [boundary_project,signedComponent_project,signedComponent_project,boundary_project,← map_add,← map_add]
      exact congrArg (projection υ (n+1)) h

include H equivariant in
theorem homology_equal (k : ℕ) :
    homologyMap (mapComplex τ υ f hf) k=homologyMap (mapComplex τ υ g hg) k :=
  (descendHomotopy τ υ f g hf hg H equivariant).homologyMap_eq k

end Descent

/-- The specified equivariant maps and the specified equivariant chain
homotopies give the isomorphism on the actual signed homology objects. -/
def homologyIso (τ : X ⟶ X) (υ : Y ⟶ Y) (f : X ⟶ Y) (g : Y ⟶ X)
    (hf : τ ≫ f=f ≫ υ) (hg : υ ≫ g=g ≫ τ)
    (H₀ : _root_.Homotopy (SingularChainComparison.mapComplex (f ≫ g))
      (SingularChainComparison.mapComplex (𝟙 X)))
    (H₁ : _root_.Homotopy (SingularChainComparison.mapComplex (g ≫ f))
      (SingularChainComparison.mapComplex (𝟙 Y)))
    (eq₀ : ∀ (i j : ℕ) (c : SingularChain X i),H₀.hom i j (push τ i c)=push τ j (H₀.hom i j c))
    (eq₁ : ∀ (i j : ℕ) (c : SingularChain Y i),H₁.hom i j (push υ i c)=push υ j (H₁.hom i j c))
    (k : ℕ) : (complex τ).homology k ≅ (complex υ).homology k where
  hom := homologyMap (mapComplex τ υ f hf) k
  inv := homologyMap (mapComplex υ τ g hg) k
  hom_inv_id := by
    have hc : τ ≫ (f ≫ g)=(f ≫ g) ≫ τ := by
      rw [← Category.assoc,hf,Category.assoc,hg,← Category.assoc]
    rw [← homologyMap_comp,← mapComplex_comp τ υ τ f g hf hg hc,
      homology_equal τ τ (f ≫ g) (𝟙 X) hc (by simp) H₀ eq₀ k,mapComplex_id]
    exact homologyMap_id _ _
  inv_hom_id := by
    have hc : υ ≫ (g ≫ f)=(g ≫ f) ≫ υ := by
      rw [← Category.assoc,hg,Category.assoc,hf,← Category.assoc]
    rw [← homologyMap_comp,← mapComplex_comp υ τ υ g f hg hf hc,
      homology_equal υ υ (g ≫ f) (𝟙 Y) hc (by simp) H₁ eq₁ k,mapComplex_id]
    exact homologyMap_id _ _

/-- The existing subdivision is a morphism of this signed complex. -/
def subdivisionMap (τ : X ⟶ X) : complex τ ⟶ complex τ :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (SignedSingular.subdivide τ k)) (fun k => by
    rw [complex_d]
    apply ModuleCat.hom_ext
    change (boundary τ k).comp (subdivide τ (k+1))=(subdivide τ k).comp (boundary τ k)
    exact LinearMap.ext fun q => subdivide_is_chain_map τ q)

/-- The concrete prism, zero off adjacent degrees. -/
def subdivisionComponent (τ : X ⟶ X) (i j : ℕ) : (complex τ).X i ⟶ (complex τ).X j :=
  if h : i+1=j then ModuleCat.ofHom (SignedSingular.prism τ i) ≫
    eqToHom (congrArg (fun n => (complex τ).X n) h) else 0

@[simp] theorem subdivisionComponent_succ (τ : X ⟶ X) (i : ℕ) :
    subdivisionComponent τ i (i+1)=ModuleCat.ofHom (SignedSingular.prism τ i) := by
  rw [subdivisionComponent,dif_pos rfl]
  change ModuleCat.ofHom (SignedSingular.prism τ i) ≫ 𝟙 _=ModuleCat.ofHom (SignedSingular.prism τ i)
  exact Category.comp_id _

/-- Actual homotopy from the identity to signed subdivision; its
construction uses the original integer prism equations in every degree. -/
def subdivisionHomotopy (τ : X ⟶ X) : _root_.Homotopy (𝟙 (complex τ)) (subdivisionMap τ) where
  hom := subdivisionComponent τ
  zero i j hij := by
    exact dif_neg hij
  comm n := by
    cases n with
    | zero =>
      rw [_root_.Homotopy.dNext_zero_chainComplex,_root_.Homotopy.prevD_chainComplex,
        zero_add,subdivisionComponent_succ,complex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      change ∀ q : ChainGroup τ 0, _
      intro q
      change q=boundary τ 0 (SignedSingular.prism τ 0 q)+SignedSingular.subdivide τ 0 q
      rw [SignedSingular.prism_at_zero,sub_add_cancel]
    | succ n =>
      rw [_root_.Homotopy.dNext_succ_chainComplex,_root_.Homotopy.prevD_chainComplex,
        subdivisionComponent_succ,subdivisionComponent_succ,complex_d,complex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      change ∀ q : ChainGroup τ (n+1), _
      intro q
      change q=SignedSingular.prism τ n (boundary τ n q)+
        boundary τ (n+1) (SignedSingular.prism τ (n+1) q)+SignedSingular.subdivide τ (n+1) q
      have h := SignedSingular.prism_at_succ τ q
      rw [add_comm (SignedSingular.prism τ n (boundary τ n q))]
      rw [h,sub_add_cancel]

theorem subdivision_homology (τ : X ⟶ X) (k : ℕ) :
    homologyMap (subdivisionMap τ) k=𝟙 ((complex τ).homology k) := by
  rw [← (subdivisionHomotopy τ).homologyMap_eq k]
  exact homologyMap_id _ _

#print axioms project_natural
#print axioms descendHomotopy
#print axioms homology_equal
#print axioms homologyIso
#print axioms subdivisionHomotopy
#print axioms subdivision_homology

end CriticalEmbedding.Coefficients.SignedChainComplex

