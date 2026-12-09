import CriticalEmbedding.Coefficients.SignedSubspaceChains
import CriticalEmbedding.Coefficients.SingularSmallChains
import Mathlib.Order.Fin.Basic

/-!
# Integral chains with nested original carrier labels

An atom is a lifted singular simplex with an ordered flag of original
rectangles. Its image is in the first sheet domain and hence in all the
others. Removing a label keeps the original simplex. Taking a singular
face keeps the entire flag. The original deck action changes the lift
and preserves both differentials.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NestedNormalFlags

open Set Function CategoryTheory CategoryTheory.Limits HomologicalComplex
open SingularSubdivision.Realization SignedSingular SignedSubspaceChains SignedExcision
open SingularChainComparison
open scoped Classical BigOperators Topology

section Flags

variable {I : Type*} [Preorder I] {B : Type*} [AddCommGroup B] {n : ℕ}

abbrev Flag (I : Type*) [Preorder I] (n : ℕ) := Fin (n+1) →o I

def «omit» (v : Flag I (n+1)) (i : Fin (n+2)) : Flag I n :=
  ⟨fun j => v (i.succAbove j),v.monotone.comp (Fin.strictMono_succAbove i).monotone⟩

theorem first_le_omit (v : Flag I (n+1)) (i : Fin (n+2)) : v 0≤«omit» v i 0 :=
  v.monotone (Fin.zero_le _)

theorem omit_le_last (v : Flag I (n+1)) (i : Fin (n+2)) : «omit» v i (Fin.last n)≤v (Fin.last (n+1)) :=
  v.monotone (Fin.le_last _)

def alternation (g : Flag I n → B) (v : Flag I (n+1)) : B :=
  ∑ i : Fin (n+2),((-1:ℤ)^i.val) • g («omit» v i)

theorem alternating_square (g : Flag I n → B) (v : Flag I (n+2)) :
    alternation (alternation g) v=0 := by
  let read (t : Fin (n+1) → I) : B := if h : Monotone t then g ⟨t,h⟩ else 0
  have hit (w : Flag I n) : read w=g w := by simp only [read,dif_pos w.monotone] <;> rfl
  have twice := congrArg (SingularSubdivision.AffineChains.extend read)
    (SingularSubdivision.AffineChains.boundary_boundary (n+1) (SingularSubdivision.AffineChains.generator (v : Fin (n+3) → I)))
  simp only [SingularSubdivision.AffineChains.boundary_generator,map_sum,map_smul,
    SingularSubdivision.AffineChains.extend_generator,map_zero] at twice
  change (∑ i : Fin (n+3),((-1:ℤ)^i.val) •
    (∑ j : Fin (n+2),((-1:ℤ)^j.val) • read («omit» («omit» v i) j)))=0 at twice
  simpa only [hit,alternation] using twice

end Flags

variable {X M : TopCat.{0}} (τ : X ⟶ X) (G : Set M)

/-- The left support is invariant under the actual deck transformation;
the right support is an ordinary region of the physical parameter space. -/
abbrev Carrier (τ : X ⟶ X) (M : TopCat.{0}) :=
  {p : Set X × Set M // Invariant τ p.1}

end CriticalEmbedding.Coefficients.NestedNormalFlags

namespace CriticalEmbedding.Coefficients.NestedCarrierResolution

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open SingularSubdivision SingularSubdivision.Realization SignedSingular NestedNormalFlags
open scoped Classical BigOperators Simplicial Topology

variable {X M : TopCat.{0}} (τ : X ⟶ X) {I : Type} [Preorder I] (nodes : I →o Carrier τ M)
  {r k : ℕ}

abbrev Fits (v : Flag I r) (σ : Simplex X k) := range (TopCat.toSSetObjEquiv X _ σ)⊆(nodes (v 0)).val.1

@[ext] structure Atom (r k : ℕ) where
  labels : Flag I r
  simplex : Simplex X k
  fits : Fits τ nodes labels simplex

abbrev Raw (r k : ℕ) := Atom τ nodes r k →₀ ℤ

def gen (s : Atom τ nodes r k) : Raw τ nodes r k := Finsupp.single s 1

private def linear {B : Type*} [AddCommGroup B] (f : Atom τ nodes r k → B) :
    Raw τ nodes r k →ₗ[ℤ] B := Finsupp.linearCombination ℤ f

private theorem linear_gen {B : Type*} [AddCommGroup B] (f : Atom τ nodes r k → B) (s : Atom τ nodes r k) :
    linear τ nodes f (gen τ nodes s)=f s := by simp [linear,gen]

private theorem on_gen {B : Type*} [AddCommGroup B] (f g : Raw τ nodes r k →ₗ[ℤ] B)
    (h : ∀ s,f (gen τ nodes s)=g (gen τ nodes s)) : f=g := by
  apply Finsupp.lhom_ext
  intro s z
  have eq : Finsupp.single s z=z • gen τ nodes s := by simp [gen,Finsupp.smul_single]
  rw [eq,map_smul,map_smul,h]

def drop (s : Atom τ nodes (r+1) k) (i : Fin (r+2)) : Atom τ nodes r k :=
  ⟨«omit» s.labels i,s.simplex,fun x hx => (nodes.monotone (first_le_omit s.labels i)).1 (s.fits hx)⟩

def facet (s : Atom τ nodes r (k+1)) (j : Fin (k+2)) : Atom τ nodes r k :=
  ⟨s.labels,(TopCat.toSSet.obj X).δ j s.simplex,by
    rintro _ ⟨z,rfl⟩
    rw [singular_coface]
    exact s.fits (mem_range_self _)⟩

def opposite (s : Atom τ nodes r k) : Atom τ nodes r k :=
  ⟨s.labels,post τ s.simplex,by
    rintro _ ⟨z,rfl⟩
    rw [post_map]
    exact ((nodes (s.labels 0)).property _).mpr (s.fits (mem_range_self _))⟩

def horizontal (r k : ℕ) : Raw τ nodes (r+1) k →ₗ[ℤ] Raw τ nodes r k :=
  linear τ nodes fun s => ∑ i : Fin (r+2),((-1:ℤ)^i.val) • gen τ nodes (drop τ nodes s i)

def vertical (r k : ℕ) : Raw τ nodes r (k+1) →ₗ[ℤ] Raw τ nodes r k :=
  linear τ nodes fun s => ∑ j : Fin (k+2),((-1:ℤ)^j.val) • gen τ nodes (facet τ nodes s j)

def flip (r k : ℕ) : Raw τ nodes r k →ₗ[ℤ] Raw τ nodes r k :=
  linear τ nodes fun s => gen τ nodes (opposite τ nodes s)

theorem horizontal_gen (s : Atom τ nodes (r+1) k) : horizontal τ nodes r k (gen τ nodes s)=
    ∑ i : Fin (r+2),((-1:ℤ)^i.val) • gen τ nodes (drop τ nodes s i) := linear_gen τ nodes _ s

theorem vertical_gen (s : Atom τ nodes r (k+1)) : vertical τ nodes r k (gen τ nodes s)=
    ∑ j : Fin (k+2),((-1:ℤ)^j.val) • gen τ nodes (facet τ nodes s j) := linear_gen τ nodes _ s

theorem flip_gen (s : Atom τ nodes r k) :
    flip τ nodes r k (gen τ nodes s)=gen τ nodes (opposite τ nodes s) := linear_gen τ nodes _ s

theorem horizontal_squared (r k : ℕ) :
    (horizontal τ nodes r k).comp (horizontal τ nodes (r+1) k)=0 := by
  apply on_gen
  intro s
  let read (v : Flag I r) : Raw τ nodes r k :=
    if h : Fits τ nodes v s.simplex then gen τ nodes ⟨v,s.simplex,h⟩ else 0
  have term (i : Fin (r+3)) (j : Fin (r+2)) : read («omit» («omit» s.labels i) j)=
      gen τ nodes (drop τ nodes (drop τ nodes s i) j) := dif_pos (drop τ nodes (drop τ nodes s i) j).fits
  have eq := alternating_square read s.labels
  simpa only [LinearMap.comp_apply,horizontal_gen,map_sum,map_smul,LinearMap.zero_apply,alternation,term] using eq

theorem vertical_squared (r k : ℕ) : (vertical τ nodes r k).comp (vertical τ nodes r (k+1))=0 := by
  apply on_gen
  intro s
  let read (σ : Simplex X k) : Raw τ nodes r k :=
    if h : Fits τ nodes s.labels σ then gen τ nodes ⟨s.labels,σ,h⟩ else 0
  let L := Finsupp.linearCombination ℤ read
  have one (σ : Simplex X k) : L (atom σ)=read σ := by simp [L,atom]
  have two (i : Fin (k+3)) (j : Fin (k+2)) :
      read ((TopCat.toSSet.obj X).δ j ((TopCat.toSSet.obj X).δ i s.simplex))=
        gen τ nodes (facet τ nodes (facet τ nodes s i) j) := dif_pos (facet τ nodes (facet τ nodes s i) j).fits
  have eq := congrArg L (differential_squared X k (atom s.simplex))
  simpa only [LinearMap.comp_apply,vertical_gen,LinearMap.zero_apply,differential_atom,map_sum,map_smul,map_zero,one,two] using eq

theorem commute (r k : ℕ) :
    (horizontal τ nodes r k).comp (vertical τ nodes (r+1) k)=
      (vertical τ nodes r k).comp (horizontal τ nodes r (k+1)) := by
  apply on_gen
  intro s
  simp only [LinearMap.comp_apply,vertical_gen,horizontal_gen,map_sum,map_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact smul_comm ((-1 : ℤ) ^ j.val) ((-1 : ℤ) ^ i.val)
    (gen τ nodes (drop τ nodes (facet τ nodes s j) i))

theorem flip_horizontal (r k : ℕ) :
    (horizontal τ nodes r k).comp (flip τ nodes (r+1) k)=(flip τ nodes r k).comp (horizontal τ nodes r k) := by
  apply on_gen
  intro s
  simp only [LinearMap.comp_apply,flip_gen,horizontal_gen,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun u : Atom τ nodes r k => ((-1 : ℤ) ^ i.val) • gen τ nodes u)
  exact Atom.ext rfl rfl

theorem flip_vertical (r k : ℕ) :
    (vertical τ nodes r k).comp (flip τ nodes r (k+1))=(flip τ nodes r k).comp (vertical τ nodes r k) := by
  apply on_gen
  intro s
  simp only [LinearMap.comp_apply,flip_gen,vertical_gen,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun u : Atom τ nodes r k => ((-1:ℤ)^j.val) • gen τ nodes u)
  exact Atom.ext rfl (post_face τ s.simplex j).symm

abbrev Signed (r k : ℕ) := SignedCoinvariant.Group (flip τ nodes r k)
abbrev project (r k : ℕ) := SignedCoinvariant.project (flip τ nodes r k)

def horizontalD (r k : ℕ) : Signed τ nodes (r+1) k →ₗ[ℤ] Signed τ nodes r k :=
  SignedCoinvariant.descend _ _ (horizontal τ nodes r k) (DFunLike.congr_fun (flip_horizontal τ nodes r k))

def verticalD (r k : ℕ) : Signed τ nodes r (k+1) →ₗ[ℤ] Signed τ nodes r k :=
  SignedCoinvariant.descend _ _ (vertical τ nodes r k) (DFunLike.congr_fun (flip_vertical τ nodes r k))

theorem horizontalD_squared (r k : ℕ) (z : Signed τ nodes (r+2) k) :
    horizontalD τ nodes r k (horizontalD τ nodes (r+1) k z)=0 := by
  obtain ⟨u,rfl⟩ := SignedCoinvariant.project_surjective _ z
  change project τ nodes r k (((horizontal τ nodes r k).comp (horizontal τ nodes (r+1) k)) u)=0
  rw [horizontal_squared,LinearMap.zero_apply,map_zero]

theorem verticalD_squared (r k : ℕ) (z : Signed τ nodes r (k+2)) :
    verticalD τ nodes r k (verticalD τ nodes r (k+1) z)=0 := by
  obtain ⟨u,rfl⟩ := SignedCoinvariant.project_surjective _ z
  change project τ nodes r k (((vertical τ nodes r k).comp (vertical τ nodes r (k+1))) u)=0
  rw [vertical_squared,LinearMap.zero_apply,map_zero]

theorem signed_commute (r k : ℕ) (z : Signed τ nodes (r+1) (k+1)) :
    horizontalD τ nodes r k (verticalD τ nodes (r+1) k z)=
      verticalD τ nodes r k (horizontalD τ nodes r (k+1) z) := by
  obtain ⟨u,rfl⟩ := SignedCoinvariant.project_surjective _ z
  exact congrArg (project τ nodes r k) (DFunLike.congr_fun (commute τ nodes r k) u)

/-- Diagonal degree has only finitely many contributing bidegrees. No
cast is needed to read any component of the total chain or its boundary. -/
def diagonal (n : ℕ) : Submodule ℤ ((r k : ℕ) → Signed τ nodes r k) where
  carrier := {z | ∀ r k,r+k≠n → z r k=0}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb r k h := by
    simp only [Pi.add_apply, ha r k h, hb r k h, add_zero]
  smul_mem' z _ h r k e := by
    simp only [Pi.smul_apply, h r k e, smul_zero]

def totalD (n : ℕ) : diagonal τ nodes (n+1) →ₗ[ℤ] diagonal τ nodes n where
  toFun z := ⟨fun r k => horizontalD τ nodes r k (z.val (r+1) k)+((-1:ℤ)^r) • verticalD τ nodes r k (z.val r (k+1)),by
    intro r k off
    change horizontalD τ nodes r k (z.val (r+1) k) +
      ((-1:ℤ)^r) • verticalD τ nodes r k (z.val r (k+1)) = 0
    rw [z.property (r+1) k (by omega),z.property r (k+1) (by omega),map_zero,map_zero,smul_zero,add_zero]⟩
  map_add' z w := by
    apply Subtype.ext
    funext r k
    change horizontalD τ nodes r k (_+_)+((-1:ℤ)^r) • verticalD τ nodes r k (_+_)=_
    rw [map_add,map_add,smul_add]
    change (_+_)+(_+_)=(_+_)+(_+_)
    abel
  map_smul' t z := by
    apply Subtype.ext
    funext r k
    change horizontalD τ nodes r k (t • _)+((-1:ℤ)^r) • verticalD τ nodes r k (t • _)=t • (_+_)
    rw [map_smul,map_smul,smul_add,smul_comm t]

theorem totalD_squared (n : ℕ) (z : diagonal τ nodes (n+2)) :
    totalD τ nodes n (totalD τ nodes (n+1) z)=0 := by
  apply Subtype.ext
  funext r k
  change horizontalD τ nodes r k (horizontalD τ nodes (r+1) k (z.val (r+2) k)+
      ((-1:ℤ)^(r+1)) • verticalD τ nodes (r+1) k (z.val (r+1) (k+1)))+
    ((-1:ℤ)^r) • verticalD τ nodes r k (horizontalD τ nodes r (k+1) (z.val (r+1) (k+1))+
      ((-1:ℤ)^r) • verticalD τ nodes r (k+1) (z.val r (k+2)))=0
  rw [map_add,map_smul,horizontalD_squared,zero_add,map_add,map_smul,verticalD_squared,smul_zero,add_zero,
    signed_commute,pow_succ,mul_neg_one,neg_smul,neg_add_cancel]

def total : ChainComplex SingularChainComparison.IntMod ℕ :=
  ChainComplex.of (fun n : ℕ => ModuleCat.of ℤ (diagonal τ nodes n))
    (fun n : ℕ => ModuleCat.ofHom (totalD τ nodes n))
    (fun n => ModuleCat.hom_ext (LinearMap.ext (totalD_squared τ nodes n)))

theorem total_d (n : ℕ) : (total τ nodes).d (n+1) n=ModuleCat.ofHom (totalD τ nodes n) :=
  by
    unfold total
    exact ChainComplex.of_d (fun j : ℕ => ModuleCat.of ℤ (diagonal τ nodes j))
      (fun j : ℕ => ModuleCat.ofHom (totalD τ nodes j)) n

def forgetRaw (k : ℕ) : Raw τ nodes 0 k →ₗ[ℤ] SingularChain X k := linear τ nodes fun s => atom s.simplex

theorem forgetRaw_gen (s : Atom τ nodes 0 k) : forgetRaw τ nodes k (gen τ nodes s)=atom s.simplex :=
  linear_gen τ nodes _ s

theorem forgetRaw_flip (k : ℕ) : (forgetRaw τ nodes k).comp (flip τ nodes 0 k)=
    (push τ k).comp (forgetRaw τ nodes k) := by
  apply on_gen
  intro s
  simp only [LinearMap.comp_apply,flip_gen,forgetRaw_gen,push_atom] <;> rfl

theorem forgetRaw_vertical (k : ℕ) : (forgetRaw τ nodes k).comp (vertical τ nodes 0 k)=
    (differential X k).comp (forgetRaw τ nodes (k+1)) := by
  apply on_gen
  intro s
  simp only [LinearMap.comp_apply,vertical_gen,forgetRaw_gen,map_sum,map_smul,differential_atom] <;> rfl

theorem forgetRaw_horizontal (k : ℕ) : (forgetRaw τ nodes k).comp (horizontal τ nodes 0 k)=0 := by
  apply on_gen
  intro s
  simp only [LinearMap.comp_apply,horizontal_gen,map_sum,map_smul,forgetRaw_gen,LinearMap.zero_apply]
  calc
    _ = ∑ i : Fin 2, ((-1 : ℤ) ^ i.val) • atom s.simplex := rfl
    _ = _ := Fin.sum_univ_two _
    _ = 0 := by simp

def forget (k : ℕ) : Signed τ nodes 0 k →ₗ[ℤ] ChainGroup τ k :=
  SignedCoinvariant.descend _ _ (forgetRaw τ nodes k) (DFunLike.congr_fun (forgetRaw_flip τ nodes k))

theorem forget_horizontal (k : ℕ) (z : Signed τ nodes 1 k) :
    forget τ nodes k (horizontalD τ nodes 0 k z)=0 := by
  obtain ⟨c,rfl⟩ := SignedCoinvariant.project_surjective _ z
  change projection τ k (((forgetRaw τ nodes k).comp (horizontal τ nodes 0 k)) c)=0
  rw [forgetRaw_horizontal,LinearMap.zero_apply,map_zero]

theorem forget_vertical (k : ℕ) (z : Signed τ nodes 0 (k+1)) :
    forget τ nodes k (verticalD τ nodes 0 k z)=SignedSingular.boundary τ k (forget τ nodes (k+1) z) := by
  obtain ⟨c,rfl⟩ := SignedCoinvariant.project_surjective _ z
  exact congrArg (projection τ k) (DFunLike.congr_fun (forgetRaw_vertical τ nodes k) c)

def augmentAt (n : ℕ) : diagonal τ nodes n →ₗ[ℤ] ChainGroup τ n :=
  (forget τ nodes n).comp (((LinearMap.proj n).comp (LinearMap.proj 0)).comp (diagonal τ nodes n).subtype)

def augmentation : total τ nodes ⟶ SignedChainComplex.complex τ :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (augmentAt τ nodes n)) (fun k => by
    rw [total_d,SignedChainComplex.complex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change SignedSingular.boundary τ k (forget τ nodes (k+1) (z.val 0 (k+1)))=
      forget τ nodes k (horizontalD τ nodes 0 k (z.val 1 k)+((-1:ℤ)^0) • verticalD τ nodes 0 k (z.val 0 (k+1)))
    rw [pow_zero,one_smul,map_add,forget_horizontal,zero_add,forget_vertical])

end CriticalEmbedding.Coefficients.NestedCarrierResolution
