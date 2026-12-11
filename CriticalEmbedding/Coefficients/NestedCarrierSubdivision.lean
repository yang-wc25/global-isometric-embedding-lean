import CriticalEmbedding.Coefficients.NestedCarrierContractions

/-!
# Subdivision and prisms with the original flag attached

Chains with one fixed flag are the genuine singular chains of its
first sheet domain. Subdivision and its prism act in that domain.
Naturality under its inclusions accounts for the first horizontal
face, where the sheet domain can enlarge. The remaining face maps
keep the same domain.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NestedCarrierResolution

open Set Function CategoryTheory SingularSubdivision SingularSubdivision.Realization
open SingularSubdivision.SmallChains NestedNormalFlags SignedSingular SupportedSingular SignedSubspaceChains
open scoped Classical Simplicial BigOperators

variable {I : Type} [Preorder I] {X M : TopCat.{0}} (τ : X ⟶ X) (nodes : I →o Carrier τ M)
  {r k l : ℕ}

abbrev SheetAt (v : Flag I r) := TopCat.of (nodes (v 0)).val.1

def labelAtom (v : Flag I r) (σ : Simplex (SheetAt τ nodes v) k) : Atom τ nodes r k :=
  ⟨v,post (embed _) σ,post_inside _ σ⟩

def liftAtom (s : Atom τ nodes r k) : Simplex (SheetAt τ nodes s.labels) k :=
  liftSimplex _ s.simplex s.fits

theorem label_lift (s : Atom τ nodes r k) : labelAtom τ nodes s.labels (liftAtom τ nodes s)=s :=
  Atom.ext rfl (post_lift _ _ s.fits)

theorem lift_label (v : Flag I r) (σ : Simplex (SheetAt τ nodes v) k) :
    liftAtom τ nodes (labelAtom τ nodes v σ)=σ :=
  post_injective _ (post_lift _ _ (post_inside _ σ))

def attach (v : Flag I r) (k : ℕ) : SingularChain (SheetAt τ nodes v) k →ₗ[ℤ] Raw τ nodes r k :=
  Finsupp.linearCombination ℤ fun σ => gen τ nodes (labelAtom τ nodes v σ)

theorem attach_atom (v : Flag I r) (σ : Simplex (SheetAt τ nodes v) k) :
    attach τ nodes v k (atom σ)=gen τ nodes (labelAtom τ nodes v σ) := by simp [attach,atom]

theorem attach_lift (s : Atom τ nodes r k) :
    attach τ nodes s.labels k (atom (liftAtom τ nodes s))=gen τ nodes s := by rw [attach_atom,label_lift]

theorem equal_on_labels {B : Type*} [AddCommGroup B] (f g : Raw τ nodes r k →ₗ[ℤ] B)
    (h : ∀ (v : Flag I r) (z : SingularChain (SheetAt τ nodes v) k),
      f (attach τ nodes v k z)=g (attach τ nodes v k z)) : f=g := by
  apply Finsupp.lhom_ext
  intro s a
  have ha : Finsupp.single s a=a • gen τ nodes s := by simp [gen,Finsupp.smul_single]
  rw [ha,map_smul,map_smul,← attach_lift τ nodes s,h]

def facetMap (v : Flag I (r+1)) (i : Fin (r+2)) :
    SheetAt τ nodes v ⟶ SheetAt τ nodes («omit» v i) :=
  nested (nodes.monotone (first_le_omit v i)).1

def sideSum (v : Flag I (r+1)) (k : ℕ) :
    SingularChain (SheetAt τ nodes v) k →ₗ[ℤ] Raw τ nodes r k :=
  ∑ i : Fin (r+2),((-1:ℤ)^i.val) • ((attach τ nodes («omit» v i) k).comp (push (facetMap τ nodes v i) k))

theorem attach_horizontal (v : Flag I (r+1)) (z : SingularChain (SheetAt τ nodes v) k) :
    horizontal τ nodes r k (attach τ nodes v k z)=sideSum τ nodes v k z := by
  refine on_atoms ((horizontal τ nodes r k).comp (attach τ nodes v k)) (sideSum τ nodes v k) ?_ z
  intro σ
  simp only [LinearMap.comp_apply,attach_atom,horizontal_gen,sideSum,LinearMap.sum_apply,
    LinearMap.smul_apply,push_atom]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun s : Atom τ nodes r k => ((-1:ℤ)^i.val) • gen τ nodes s)
  exact Atom.ext rfl ((post_comp (facetMap τ nodes v i) (embed _) σ).symm)

theorem attach_vertical (v : Flag I r) (z : SingularChain (SheetAt τ nodes v) (k+1)) :
    vertical τ nodes r k (attach τ nodes v (k+1) z)=attach τ nodes v k (differential _ k z) := by
  refine on_atoms ((vertical τ nodes r k).comp (attach τ nodes v (k+1)))
    ((attach τ nodes v k).comp (differential _ k)) ?_ z
  intro σ
  simp only [LinearMap.comp_apply,attach_atom,vertical_gen,differential_atom,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun s : Atom τ nodes r k => ((-1:ℤ)^j.val) • gen τ nodes s)
  exact Atom.ext rfl (post_face (embed _) σ j).symm

def sideDeck (v : Flag I r) : SheetAt τ nodes v ⟶ SheetAt τ nodes v :=
  deck τ _ (nodes (v 0)).property

theorem attach_flip (v : Flag I r) (z : SingularChain (SheetAt τ nodes v) k) :
    flip τ nodes r k (attach τ nodes v k z)=attach τ nodes v k (push (sideDeck τ nodes v) k z) := by
  refine on_atoms ((flip τ nodes r k).comp (attach τ nodes v k))
    ((attach τ nodes v k).comp (push (sideDeck τ nodes v) k)) ?_ z
  intro σ
  simp only [LinearMap.comp_apply,attach_atom,flip_gen,push_atom]
  apply congrArg (gen τ nodes)
  apply Atom.ext rfl
  exact (post_comp (embed _) τ σ).trans (post_comp (sideDeck τ nodes v) (embed _) σ).symm

theorem attach_forget (v : Flag I 0) (z : SingularChain (SheetAt τ nodes v) k) :
    forgetRaw τ nodes k (attach τ nodes v k z)=push (embed _) k z := by
  refine on_atoms ((forgetRaw τ nodes k).comp (attach τ nodes v k)) (push (embed _) k) ?_ z
  intro σ
  simp only [LinearMap.comp_apply,attach_atom,forgetRaw_gen,push_atom] <;> rfl

/-- Apply the indicated singular operator in the original first sheet
domain and keep every label. -/
def onSheets (T : (Y : TopCat.{0}) → SingularChain Y k →ₗ[ℤ] SingularChain Y l) (r : ℕ) :
    Raw τ nodes r k →ₗ[ℤ] Raw τ nodes r l :=
  Finsupp.linearCombination ℤ fun s =>
    attach τ nodes s.labels l (T _ (atom (liftAtom τ nodes s)))

theorem onSheets_attach (T : (Y : TopCat.{0}) → SingularChain Y k →ₗ[ℤ] SingularChain Y l)
    (v : Flag I r) (z : SingularChain (SheetAt τ nodes v) k) :
    onSheets τ nodes T r (attach τ nodes v k z)=attach τ nodes v l (T _ z) := by
  refine on_atoms ((onSheets τ nodes T r).comp (attach τ nodes v k))
    ((attach τ nodes v l).comp (T _)) ?_ z
  intro σ
  rw [LinearMap.comp_apply,attach_atom]
  simp only [onSheets,gen,Finsupp.linearCombination_single,one_smul,LinearMap.comp_apply,lift_label] <;> rfl

variable (T : (Y : TopCat.{0}) → SingularChain Y k →ₗ[ℤ] SingularChain Y l)
  (natural : ∀ {Y Z : TopCat.{0}} (f : Y ⟶ Z) z,push f l (T Y z)=T Z (push f k z))

include natural in
theorem onSheets_horizontal (r : ℕ) :
    (horizontal τ nodes r l).comp (onSheets τ nodes T (r+1))=
      (onSheets τ nodes T r).comp (horizontal τ nodes r k) := by
  apply equal_on_labels
  intro v z
  simp only [LinearMap.comp_apply,onSheets_attach,attach_horizontal,sideSum,LinearMap.sum_apply,
    LinearMap.smul_apply,map_sum,map_smul,natural]

include natural in
theorem onSheets_flip (r : ℕ) :
    (onSheets τ nodes T r).comp (flip τ nodes r k)=(flip τ nodes r l).comp (onSheets τ nodes T r) := by
  apply equal_on_labels
  intro v z
  simp only [LinearMap.comp_apply,attach_flip,onSheets_attach,natural]

include natural in
def onSignedSheets (r : ℕ) : Signed τ nodes r k →ₗ[ℤ] Signed τ nodes r l :=
  SignedCoinvariant.descend _ _ (onSheets τ nodes T r)
    (DFunLike.congr_fun (onSheets_flip τ nodes T natural r))

theorem signedSheets_horizontal (r : ℕ) (q : Signed τ nodes (r+1) k) :
    horizontalD τ nodes r l (onSignedSheets τ nodes T natural (r+1) q)=
      onSignedSheets τ nodes T natural r (horizontalD τ nodes r k q) := by
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact congrArg (project τ nodes r l) (DFunLike.congr_fun (onSheets_horizontal τ nodes T natural r) z)

def subdivide (N r k : ℕ) : Signed τ nodes r k →ₗ[ℤ] Signed τ nodes r k :=
  onSignedSheets τ nodes (fun Y => refineChain Y N k) (fun f z => push_refine f N k z) r

def prism (N r k : ℕ) : Signed τ nodes r k →ₗ[ℤ] Signed τ nodes r (k+1) :=
  onSignedSheets τ nodes (fun Y => SingularSubdivision.SmallChains.deformation Y N k) (fun f z => push_deformation f N k z) r

theorem subdivision_horizontal (N r k : ℕ) (q : Signed τ nodes (r+1) k) :
    horizontalD τ nodes r k (subdivide τ nodes N (r+1) k q)=
      subdivide τ nodes N r k (horizontalD τ nodes r k q) :=
  signedSheets_horizontal τ nodes _ _ r q

theorem prism_horizontal (N r k : ℕ) (q : Signed τ nodes (r+1) k) :
    horizontalD τ nodes r (k+1) (prism τ nodes N (r+1) k q)=
      prism τ nodes N r k (horizontalD τ nodes r k q) :=
  signedSheets_horizontal τ nodes _ _ r q

theorem subdivision_vertical (N r k : ℕ) (q : Signed τ nodes r (k+1)) :
    verticalD τ nodes r k (subdivide τ nodes N r (k+1) q)=
      subdivide τ nodes N r k (verticalD τ nodes r k q) := by
  let f := (vertical τ nodes r k).comp (onSheets τ nodes (fun Y => refineChain Y N (k+1)) r)
  let g := (onSheets τ nodes (fun Y => refineChain Y N k) r).comp (vertical τ nodes r k)
  have eq : f=g := by
    apply equal_on_labels
    intro v z
    simp only [f,g,LinearMap.comp_apply,onSheets_attach,attach_vertical,refineChain_boundary]
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact congrArg (project τ nodes r k) (DFunLike.congr_fun eq z)

theorem prism_vertical_zero (N r : ℕ) (q : Signed τ nodes r 0) :
    verticalD τ nodes r 0 (prism τ nodes N r 0 q)=q-subdivide τ nodes N r 0 q := by
  let f := (vertical τ nodes r 0).comp (onSheets τ nodes (fun Y => SingularSubdivision.SmallChains.deformation Y N 0) r)
  let g := LinearMap.id-onSheets τ nodes (fun Y => refineChain Y N 0) r
  have eq : f=g := by
    apply equal_on_labels
    intro v z
    simp only [f,g,LinearMap.comp_apply,onSheets_attach,attach_vertical,LinearMap.sub_apply,LinearMap.id_apply,
      SingularSubdivision.SmallChains.deformation_zero,map_sub]
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact (congrArg (project τ nodes r 0) (DFunLike.congr_fun eq z)).trans (map_sub _ _ _)

theorem prism_vertical_succ (N r k : ℕ) (q : Signed τ nodes r (k+1)) :
    verticalD τ nodes r (k+1) (prism τ nodes N r (k+1) q)+
      prism τ nodes N r k (verticalD τ nodes r k q)=q-subdivide τ nodes N r (k+1) q := by
  let f := (vertical τ nodes r (k+1)).comp (onSheets τ nodes (fun Y => SingularSubdivision.SmallChains.deformation Y N (k+1)) r)+
    (onSheets τ nodes (fun Y => SingularSubdivision.SmallChains.deformation Y N k) r).comp (vertical τ nodes r k)
  let g := LinearMap.id-onSheets τ nodes (fun Y => refineChain Y N (k+1)) r
  have eq : f=g := by
    apply equal_on_labels
    intro v z
    simp only [f,g,LinearMap.add_apply,LinearMap.comp_apply,onSheets_attach,attach_vertical,LinearMap.sub_apply,
      LinearMap.id_apply,← map_add,SingularSubdivision.SmallChains.deformation_succ,map_sub]
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact ((project τ nodes r (k+1)).map_add _ _).symm.trans
    ((congrArg (project τ nodes r (k+1)) (DFunLike.congr_fun eq z)).trans (map_sub _ _ _))
#print axioms label_lift
#print axioms lift_label
#print axioms attach_atom
#print axioms attach_lift
#print axioms equal_on_labels
#print axioms attach_horizontal
#print axioms attach_vertical
#print axioms attach_flip
#print axioms attach_forget
#print axioms onSheets_attach
#print axioms onSheets_horizontal
#print axioms onSheets_flip
#print axioms signedSheets_horizontal
#print axioms subdivision_horizontal
#print axioms prism_horizontal
#print axioms subdivision_vertical
#print axioms prism_vertical_zero
#print axioms prism_vertical_succ

end CriticalEmbedding.Coefficients.NestedCarrierResolution
