import CriticalEmbedding.Coefficients.SingularSmallChains
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Signed singular chains for a marking cover

For a continuous deck map, identify its action on integral singular
chains with minus the original chain. The quotient is constructed from
the actual singular simplices. Boundary, barycentric subdivision and the
explicit prism homotopy descend to this quotient because they commute
with postcomposition. Thus small-chain constructions retain orientation
signs instead of replacing a nontrivial orientation cover by an oriented
base. The definitions below do not assert a Thom isomorphism.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedCoinvariant

open Function
open scoped Classical

section Quotient

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The relations are exactly the images of the deck action plus the
identity; taking this range also retains all integral linear relations. -/
def relation (T : A →ₗ[ℤ] A) : Submodule ℤ A := (T+LinearMap.id).range

abbrev Group (T : A →ₗ[ℤ] A) := A ⧸ relation T

def project (T : A →ₗ[ℤ] A) : A →ₗ[ℤ] Group T := (relation T).mkQ

theorem project_surjective (T : A →ₗ[ℤ] A) : Surjective (project T) :=
  (relation T).mkQ_surjective

theorem project_deck (T : A →ₗ[ℤ] A) (a : A) : project T (T a)=-project T a := by
  have hz : project T (T a+a)=0 := by
    rw [project,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨a,rfl⟩
  have ha : project T (T a)+project T a=0 := by simpa only [map_add] using hz
  exact eq_neg_of_add_eq_zero_left ha

theorem relation_map (T : A →ₗ[ℤ] A) (S : B →ₗ[ℤ] B) (f : A →ₗ[ℤ] B)
    (commute : ∀ a,f (T a)=S (f a)) :
    relation T ≤ (relation S).comap f := by
  rintro _ ⟨a,rfl⟩
  change f (T a+a)∈(S+LinearMap.id).range
  refine ⟨f a,?_⟩
  simp only [LinearMap.add_apply,LinearMap.id_apply,map_add,commute]

def descend (T : A →ₗ[ℤ] A) (S : B →ₗ[ℤ] B) (f : A →ₗ[ℤ] B)
    (commute : ∀ a,f (T a)=S (f a)) : Group T →ₗ[ℤ] Group S :=
  (relation T).mapQ (relation S) f (relation_map T S f commute)

@[simp] theorem descend_project (T : A →ₗ[ℤ] A) (S : B →ₗ[ℤ] B) (f : A →ₗ[ℤ] B)
    (commute : ∀ a,f (T a)=S (f a)) (a : A) :
    descend T S f commute (project T a)=project S (f a) := rfl

theorem descend_comp (T : A →ₗ[ℤ] A) (S : B →ₗ[ℤ] B) (R : C →ₗ[ℤ] C)
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C)
    (hf : ∀ a,f (T a)=S (f a)) (hg : ∀ b,g (S b)=R (g b)) (q : Group T) :
    descend S R g hg (descend T S f hf q)=
      descend T R (g.comp f) (fun a => by simp only [LinearMap.comp_apply,hf,hg]) q := by
  obtain ⟨a,rfl⟩ := project_surjective T q
  rfl

theorem descend_id (T : A →ₗ[ℤ] A) (q : Group T) :
    descend T T LinearMap.id (fun _ => rfl) q=q := by
  obtain ⟨a,rfl⟩ := project_surjective T q
  rfl

/-- Equalities of the original integer chain maps remain literal
equalities after imposing the signed deck relation. -/
theorem descend_eq (T : A →ₗ[ℤ] A) (S : B →ₗ[ℤ] B) (f g : A →ₗ[ℤ] B)
    (hf : ∀ a,f (T a)=S (f a)) (hg : ∀ a,g (T a)=S (g a))
    (eq : ∀ a,f a=g a) (q : Group T) :
    descend T S f hf q=descend T S g hg q := by
  obtain ⟨a,rfl⟩ := project_surjective T q
  simp only [descend_project,eq]

end Quotient

end CriticalEmbedding.Coefficients.SignedCoinvariant

namespace CriticalEmbedding.Coefficients.SignedSingular

open CategoryTheory CategoryTheory.Limits Opposite Function
open SingularSubdivision SingularSubdivision.AffineChains SingularSubdivision.Realization
open scoped Simplicial Topology BigOperators Classical

universe w

variable {X Y Z : TopCat.{w}} {k d : ℕ}

/-- Actual postcomposition on the singular simplices, expressed by their
continuous maps on the original standard simplex. -/
def post (f : X ⟶ Y) (σ : Simplex X k) : Simplex Y k :=
  (TopCat.toSSetObjEquiv Y _).symm (f.hom.comp (TopCat.toSSetObjEquiv X _ σ))

@[simp] theorem post_map (f : X ⟶ Y) (σ : Simplex X k) :
    TopCat.toSSetObjEquiv Y _ (post f σ)=f.hom.comp (TopCat.toSSetObjEquiv X _ σ) :=
  (TopCat.toSSetObjEquiv Y _).apply_symm_apply _

theorem post_native (f : X ⟶ Y) (σ : Simplex X k) :
    post f σ=(TopCat.toSSet.map f).app (op ⦋k⦌) σ := rfl

theorem post_id (σ : Simplex X k) : post (𝟙 X) σ=σ := by
  apply (TopCat.toSSetObjEquiv X _).injective
  rw [post_map]
  rfl

theorem post_comp (f : X ⟶ Y) (g : Y ⟶ Z) (σ : Simplex X k) :
    post g (post f σ)=post (f ≫ g) σ := by
  apply (TopCat.toSSetObjEquiv Z _).injective
  simp only [post_map]
  rfl

theorem post_reparam (f : X ⟶ Y) (σ : Simplex X d) (v : Tuple (Domain d) (k+1)) :
    post f (reparam X σ v)=reparam Y (post f σ) v := by
  apply (TopCat.toSSetObjEquiv Y _).injective
  simp only [post_map,reparam_map]
  rfl

theorem post_face (f : X ⟶ Y) (σ : Simplex X (k+1)) (i : Fin (k+2)) :
    post f ((TopCat.toSSet.obj X).δ i σ)=(TopCat.toSSet.obj Y).δ i (post f σ) := by
  apply (TopCat.toSSetObjEquiv Y _).injective
  apply ContinuousMap.ext
  intro x
  rw [post_map,singular_coface]
  change f.hom (TopCat.toSSetObjEquiv X _ ((TopCat.toSSet.obj X).δ i σ) x)=_
  rw [singular_coface,post_map]
  rfl

def push (f : X ⟶ Y) (k : ℕ) : SingularChain X k →ₗ[ℤ] SingularChain Y k :=
  Finsupp.linearCombination ℤ (fun σ => atom (post f σ))

@[simp] theorem push_atom (f : X ⟶ Y) (σ : Simplex X k) :
    push f k (atom σ)=atom (post f σ) := by simp [push,atom]

theorem push_id (c : SingularChain X k) : push (𝟙 X) k c=c :=
  on_atoms (push (𝟙 X) k) LinearMap.id (fun σ => by simp [post_id]) c

theorem push_comp (f : X ⟶ Y) (g : Y ⟶ Z) (c : SingularChain X k) :
    push g k (push f k c)=push (f ≫ g) k c :=
  on_atoms ((push g k).comp (push f k)) (push (f ≫ g) k)
    (fun σ => by simp only [LinearMap.comp_apply,push_atom,post_comp]) c

theorem push_read (f : X ⟶ Y) (σ : Simplex X d) (c : Chain (Domain d) (k+1)) :
    push f k (read X σ k c)=read Y (post f σ) k c :=
  on_generators ((push f k).comp (read X σ k)) (read Y (post f σ) k)
    (fun v => by simp only [LinearMap.comp_apply,read_generator,push_atom,post_reparam]) c

/-- Naturality for the original alternating singular boundary. -/
theorem push_differential (f : X ⟶ Y) (c : SingularChain X (k+1)) :
    push f k (differential X k c)=differential Y k (push f (k+1) c) :=
  on_atoms ((push f k).comp (differential X k)) ((differential Y k).comp (push f (k+1)))
    (fun σ => by
      simp only [LinearMap.comp_apply,differential_atom,map_sum,map_smul,push_atom,post_face]) c

theorem push_subdivision (f : X ⟶ Y) (c : SingularChain X k) :
    push f k (subdivision X k c)=subdivision Y k (push f k c) :=
  on_atoms ((push f k).comp (subdivision X k)) ((subdivision Y k).comp (push f k))
    (fun σ => by
      simp only [LinearMap.comp_apply,subdivision_atom,push_atom,push_read]) c

theorem push_homotopy (f : X ⟶ Y) (c : SingularChain X k) :
    push f (k+1) (homotopy X k c)=homotopy Y k (push f k c) :=
  on_atoms ((push f (k+1)).comp (homotopy X k)) ((homotopy Y k).comp (push f k))
    (fun σ => by
      simp only [LinearMap.comp_apply,homotopy_atom,push_atom,push_read]) c

/-- The signed chain module of the actual covering space. For an
orientation cover, τ is its original deck involution. -/
abbrev ChainGroup (τ : X ⟶ X) (k : ℕ) := SignedCoinvariant.Group (push τ k)

def projection (τ : X ⟶ X) (k : ℕ) : SingularChain X k →ₗ[ℤ] ChainGroup τ k :=
  SignedCoinvariant.project (push τ k)

theorem projection_surjective (τ : X ⟶ X) (k : ℕ) : Surjective (projection τ k) :=
  SignedCoinvariant.project_surjective _

theorem deck_changes_sign (τ : X ⟶ X) (c : SingularChain X k) :
    projection τ k (push τ k c)=-projection τ k c :=
  SignedCoinvariant.project_deck _ _

/-- In particular, replacing a lift of a genuine singular simplex by
the other orientation lift negates that generator, integrally. -/
theorem atom_deck_changes_sign (τ : X ⟶ X) (σ : Simplex X k) :
    projection τ k (atom (post τ σ))=-projection τ k (atom σ) := by
  rw [← push_atom]
  exact deck_changes_sign τ _

def boundary (τ : X ⟶ X) (k : ℕ) : ChainGroup τ (k+1) →ₗ[ℤ] ChainGroup τ k :=
  SignedCoinvariant.descend (push τ (k+1)) (push τ k) (differential X k)
    (fun c => (push_differential τ c).symm)

def subdivide (τ : X ⟶ X) (k : ℕ) : ChainGroup τ k →ₗ[ℤ] ChainGroup τ k :=
  SignedCoinvariant.descend (push τ k) (push τ k) (subdivision X k)
    (fun c => (push_subdivision τ c).symm)

def prism (τ : X ⟶ X) (k : ℕ) : ChainGroup τ k →ₗ[ℤ] ChainGroup τ (k+1) :=
  SignedCoinvariant.descend (push τ k) (push τ (k+1)) (homotopy X k)
    (fun c => (push_homotopy τ c).symm)

@[simp] theorem boundary_project (τ : X ⟶ X) (c : SingularChain X (k+1)) :
    boundary τ k (projection τ (k+1) c)=projection τ k (differential X k c) := rfl

@[simp] theorem subdivide_project (τ : X ⟶ X) (c : SingularChain X k) :
    subdivide τ k (projection τ k c)=projection τ k (subdivision X k c) := rfl

@[simp] theorem prism_project (τ : X ⟶ X) (c : SingularChain X k) :
    prism τ k (projection τ k c)=projection τ (k+1) (homotopy X k c) := rfl

theorem boundary_squared (τ : X ⟶ X) (q : ChainGroup τ (k+2)) :
    boundary τ k (boundary τ (k+1) q)=0 := by
  obtain ⟨c,rfl⟩ := projection_surjective τ (k+2) q
  simp only [boundary_project,differential_squared,map_zero]

theorem subdivide_is_chain_map (τ : X ⟶ X) (q : ChainGroup τ (k+1)) :
    boundary τ k (subdivide τ (k+1) q)=subdivide τ k (boundary τ k q) := by
  obtain ⟨c,rfl⟩ := projection_surjective τ (k+1) q
  simp only [boundary_project,subdivide_project,subdivision_is_chain_map]

theorem prism_at_zero (τ : X ⟶ X) (q : ChainGroup τ 0) :
    boundary τ 0 (prism τ 0 q)=q-subdivide τ 0 q := by
  obtain ⟨c,rfl⟩ := projection_surjective τ 0 q
  simp only [boundary_project,prism_project,subdivide_project,homotopy_at_zero,map_sub]

/-- The true integer prism identity descends, including every deck
transition sign. No orientation of the base is selected. -/
theorem prism_at_succ (τ : X ⟶ X) (q : ChainGroup τ (k+1)) :
    boundary τ (k+1) (prism τ (k+1) q)+prism τ k (boundary τ k q)=q-subdivide τ (k+1) q := by
  obtain ⟨c,rfl⟩ := projection_surjective τ (k+1) q
  simp only [boundary_project,prism_project,subdivide_project,← map_add,homotopy_at_succ,map_sub]

/-- A map of the original covers descends whenever it commutes with
their specified deck maps. -/
def map (τ : X ⟶ X) (υ : Y ⟶ Y) (f : X ⟶ Y) (commute : τ ≫ f=f ≫ υ) (k : ℕ) :
    ChainGroup τ k →ₗ[ℤ] ChainGroup υ k :=
  SignedCoinvariant.descend (push τ k) (push υ k) (push f k) (fun c => by
    rw [push_comp,commute,← push_comp])

@[simp] theorem map_project (τ : X ⟶ X) (υ : Y ⟶ Y) (f : X ⟶ Y)
    (commute : τ ≫ f=f ≫ υ) (c : SingularChain X k) :
    map τ υ f commute k (projection τ k c)=projection υ k (push f k c) := rfl

theorem map_boundary (τ : X ⟶ X) (υ : Y ⟶ Y) (f : X ⟶ Y)
    (commute : τ ≫ f=f ≫ υ) (q : ChainGroup τ (k+1)) :
    map τ υ f commute k (boundary τ k q)=boundary υ k (map τ υ f commute (k+1) q) := by
  obtain ⟨c,rfl⟩ := projection_surjective τ (k+1) q
  simp only [map_project,boundary_project,push_differential]

theorem map_subdivide (τ : X ⟶ X) (υ : Y ⟶ Y) (f : X ⟶ Y)
    (commute : τ ≫ f=f ≫ υ) (q : ChainGroup τ k) :
    map τ υ f commute k (subdivide τ k q)=subdivide υ k (map τ υ f commute k q) := by
  obtain ⟨c,rfl⟩ := projection_surjective τ k q
  simp only [map_project,subdivide_project,push_subdivision]

theorem map_prism (τ : X ⟶ X) (υ : Y ⟶ Y) (f : X ⟶ Y)
    (commute : τ ≫ f=f ≫ υ) (q : ChainGroup τ k) :
    map τ υ f commute (k+1) (prism τ k q)=prism υ k (map τ υ f commute k q) := by
  obtain ⟨c,rfl⟩ := projection_surjective τ k q
  simp only [map_project,prism_project,push_homotopy]

/-- The signed small group is the image of chains whose actual
generators each lie in one member of the given cover. -/
def smallGroup {J : Type*} (τ : X ⟶ X) (U : J → Set X) (k : ℕ) : Submodule ℤ (ChainGroup τ k) :=
  (small X U k).map (projection τ k)

theorem small_representative {J : Type*} (τ : X ⟶ X) (U : J → Set X) (q : ChainGroup τ k) :
    q∈smallGroup τ U k ↔ ∃ c : SingularChain X k,c∈small X U k ∧ projection τ k c=q := Iff.rfl

theorem boundary_small {J : Type*} (τ : X ⟶ X) (U : J → Set X)
    (q : ChainGroup τ (k+1)) (hq : q∈smallGroup τ U (k+1)) :
    boundary τ k q∈smallGroup τ U k := by
  obtain ⟨c,hc,rfl⟩ := (small_representative τ U q).mp hq
  exact (small_representative τ U _).mpr
    ⟨differential X k c,differential_small X U c hc,(boundary_project τ c).symm⟩

theorem subdivide_small {J : Type*} (τ : X ⟶ X) (U : J → Set X)
    (q : ChainGroup τ k) (hq : q∈smallGroup τ U k) :
    subdivide τ k q∈smallGroup τ U k := by
  obtain ⟨c,hc,rfl⟩ := (small_representative τ U q).mp hq
  exact (small_representative τ U _).mpr
    ⟨subdivision X k c,subdivision_small X U c hc,(subdivide_project τ c).symm⟩

theorem prism_small {J : Type*} (τ : X ⟶ X) (U : J → Set X)
    (q : ChainGroup τ k) (hq : q∈smallGroup τ U k) :
    prism τ k q∈smallGroup τ U (k+1) := by
  obtain ⟨c,hc,rfl⟩ := (small_representative τ U q).mp hq
  exact (small_representative τ U _).mpr
    ⟨homotopy X k c,homotopy_small X U c hc,(prism_project τ c).symm⟩

/-- A signed cycle and its subdivision differ by the boundary of the
same signed prism. This remains true at degree zero. -/
theorem subdivided_cycle_zero (τ : X ⟶ X) (q : ChainGroup τ 0) :
    q-subdivide τ 0 q=boundary τ 0 (prism τ 0 q) := (prism_at_zero τ q).symm

theorem subdivided_cycle (τ : X ⟶ X) (q : ChainGroup τ (k+1))
    (cycle : boundary τ k q=0) :
    q-subdivide τ (k+1) q=boundary τ (k+1) (prism τ (k+1) q) := by
  have h := prism_at_succ τ q
  rw [cycle,map_zero,add_zero] at h
  exact h.symm


/-- Iterated refinement and its accumulated prism commute with every
actual map of the covering spaces. -/
theorem push_refine (f : X ⟶ Y) (r k : ℕ) (c : SingularChain X k) :
    push f k (SmallChains.refineChain X r k c)=SmallChains.refineChain Y r k (push f k c) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [SmallChains.refineChain_step,LinearMap.comp_apply,push_subdivision,ih]

theorem push_deformation (f : X ⟶ Y) (r k : ℕ) (c : SingularChain X k) :
    push f (k+1) (SmallChains.deformation X r k c)=SmallChains.deformation Y r k (push f k c) := by
  induction r with
  | zero => simp only [SmallChains.deformation,LinearMap.zero_apply,map_zero]
  | succ r ih =>
    simp only [SmallChains.deformation_step,LinearMap.add_apply,LinearMap.comp_apply,map_add,
      push_homotopy,push_refine,ih]

def refine (τ : X ⟶ X) (r k : ℕ) : ChainGroup τ k →ₗ[ℤ] ChainGroup τ k :=
  SignedCoinvariant.descend (push τ k) (push τ k) (SmallChains.refineChain X r k)
    (fun c => (push_refine τ r k c).symm)

def deformation (τ : X ⟶ X) (r k : ℕ) : ChainGroup τ k →ₗ[ℤ] ChainGroup τ (k+1) :=
  SignedCoinvariant.descend (push τ k) (push τ (k+1)) (SmallChains.deformation X r k)
    (fun c => (push_deformation τ r k c).symm)

@[simp] theorem refine_project (τ : X ⟶ X) (r k : ℕ) (c : SingularChain X k) :
    refine τ r k (projection τ k c)=projection τ k (SmallChains.refineChain X r k c) := rfl

@[simp] theorem deformation_project (τ : X ⟶ X) (r k : ℕ) (c : SingularChain X k) :
    deformation τ r k (projection τ k c)=projection τ (k+1) (SmallChains.deformation X r k c) := rfl

theorem refine_boundary (τ : X ⟶ X) (r k : ℕ) (q : ChainGroup τ (k+1)) :
    boundary τ k (refine τ r (k+1) q)=refine τ r k (boundary τ k q) := by
  obtain ⟨c,rfl⟩ := projection_surjective τ (k+1) q
  simp only [refine_project,boundary_project,SmallChains.refineChain_boundary]

theorem deformation_zero (τ : X ⟶ X) (r : ℕ) (q : ChainGroup τ 0) :
    boundary τ 0 (deformation τ r 0 q)=q-refine τ r 0 q := by
  obtain ⟨c,rfl⟩ := projection_surjective τ 0 q
  simp only [deformation_project,refine_project,boundary_project,SmallChains.deformation_zero,map_sub]

theorem deformation_succ (τ : X ⟶ X) (r k : ℕ) (q : ChainGroup τ (k+1)) :
    boundary τ (k+1) (deformation τ r (k+1) q)+deformation τ r k (boundary τ k q)=
      q-refine τ r (k+1) q := by
  obtain ⟨c,rfl⟩ := projection_surjective τ (k+1) q
  simp only [deformation_project,refine_project,boundary_project,← map_add,
    SmallChains.deformation_succ,map_sub]

theorem deformation_small {J : Type*} (τ : X ⟶ X) (U : J → Set X)
    (r k : ℕ) (q : ChainGroup τ k) (hq : q∈smallGroup τ U k) :
    deformation τ r k q∈smallGroup τ U (k+1) := by
  obtain ⟨c,hc,rfl⟩ := (small_representative τ U q).mp hq
  exact (small_representative τ U _).mpr ⟨SmallChains.deformation X r k c,
    SmallChains.deformation_small X U r k c hc,(deformation_project τ r k c).symm⟩

/-- Every signed chain has a uniformly small refinement. A representative
is selected only to prove this assertion; the resulting refinement is
the already-defined quotient map on the given chain. -/
theorem small_at_common_depth {J : Type*} (τ : X ⟶ X) (U : J → Set X)
    (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j) (q : ChainGroup τ k) :
    ∃ N : ℕ,∀ r,N≤r → refine τ r k q∈smallGroup τ U k := by
  obtain ⟨c,rfl⟩ := projection_surjective τ k q
  obtain ⟨N,hN⟩ := SmallChains.small_at_common_depth X U hU cover c
  refine ⟨N,?_⟩
  intro r hr
  exact (small_representative τ U _).mpr
    ⟨SmallChains.refineChain X r k c,hN r hr,(refine_project τ r k c).symm⟩

theorem small_cycle_representative {J : Type*} (τ : X ⟶ X) (U : J → Set X)
    (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j)
    (q : ChainGroup τ (k+1)) (hq : boundary τ k q=0) :
    ∃ s∈smallGroup τ U (k+1),boundary τ k s=0 ∧
      ∃ b : ChainGroup τ (k+2),boundary τ (k+1) b=q-s := by
  obtain ⟨N,hN⟩ := small_at_common_depth τ U hU cover q
  refine ⟨refine τ N (k+1) q,hN N le_rfl,?_,deformation τ N (k+1) q,?_⟩
  · rw [refine_boundary,hq,map_zero]
  · simpa only [hq,map_zero,add_zero] using deformation_succ τ N k q

theorem small_zero_representative {J : Type*} (τ : X ⟶ X) (U : J → Set X)
    (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j) (q : ChainGroup τ 0) :
    ∃ s∈smallGroup τ U 0,∃ b : ChainGroup τ 1,boundary τ 0 b=q-s := by
  obtain ⟨N,hN⟩ := small_at_common_depth τ U hU cover q
  exact ⟨_,hN N le_rfl,_,deformation_zero τ N q⟩

/-- A boundary that is small in the signed quotient admits a signed small
filling. Its lift need not have zero ordinary boundary: the proof stays
in the original quotient and uses the descended prism identity. -/
theorem small_filling {J : Type*} (τ : X ⟶ X) (U : J → Set X)
    (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j)
    (b : ChainGroup τ (k+1)) (hb : boundary τ k b∈smallGroup τ U k) :
    ∃ a∈smallGroup τ U (k+1),boundary τ k a=boundary τ k b := by
  obtain ⟨N,hN⟩ := small_at_common_depth τ U hU cover b
  refine ⟨refine τ N (k+1) b+deformation τ N k (boundary τ k b),
    (smallGroup τ U (k+1)).add_mem (hN N le_rfl) (deformation_small τ U N k _ hb),?_⟩
  have h : boundary τ k (deformation τ N k (boundary τ k b))=
      boundary τ k b-refine τ N k (boundary τ k b) := by
    cases k with
    | zero => exact deformation_zero τ N _
    | succ n => simpa only [boundary_squared,map_zero,add_zero] using
        deformation_succ τ N n (boundary τ (n+1) b)
  rw [map_add,refine_boundary,h]
  abel


#print axioms atom_deck_changes_sign
#print axioms boundary_squared
#print axioms subdivide_is_chain_map
#print axioms prism_at_succ
#print axioms map_prism
#print axioms prism_small
#print axioms subdivided_cycle
#print axioms small_at_common_depth
#print axioms small_cycle_representative
#print axioms small_filling

end CriticalEmbedding.Coefficients.SignedSingular

