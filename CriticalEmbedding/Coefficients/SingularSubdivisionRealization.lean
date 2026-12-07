import CriticalEmbedding.Coefficients.SingularSubdivisionChains
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Subdivision of the singular complex of the actual topological space

A tuple of points of the original parameter simplex defines a continuous
affine parameterization in any dimension. Composing with the given
singular simplex realizes every integral affine chain. Realization
commutes with the ordinary face maps of the singular simplicial set
and with affine substitution. This gives subdivision, its chain homotopy
and evaluation in the ordinary categorical singular complex.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SingularSubdivision.Realization

open AffineChains Convexity CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Topology BigOperators Classical

variable {d k m : ℕ}

/-- Affine evaluation between two standard simplices whose dimensions
may differ, as required for the extra dimension of the chain homotopy. -/
def evaluate (v : Tuple (Domain d) (k+1)) (x : Domain k) : Domain d := iConvexComb x v

theorem evaluate_weight (v : Tuple (Domain d) (k+1)) (x : Domain k) (i : Vertex d) :
    (evaluate v x).weights i=∑ j,x.weights j*(v j).weights i := by
  have hw : (iConvexComb x v).weights=x.weights.sum (fun j r => r • (v j).weights) := by
    simp [iConvexComb,StdSimplex.weights_sConvexComb,StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index,add_smul]
  change (iConvexComb x v).weights i=_
  rw [hw,x.weights.sum_fintype (fun j r => r • (v j).weights) (fun j => zero_smul ℝ (v j).weights)]
  simp only [Finsupp.coe_finsetSum,Finset.sum_apply,Finsupp.smul_apply,smul_eq_mul]

def affineMap (v : Tuple (Domain d) (k+1)) : C(Domain k,Domain d) where
  toFun := evaluate v
  continuous_toFun := by
    apply coordinates_embedding.isInducing.continuous_iff.mpr
    apply continuous_pi
    intro i
    change Continuous (fun x : Domain k => (evaluate v x).weights i)
    simp_rw [evaluate_weight]
    exact continuous_finset_sum _ (fun j _ => (StdSimplex.continuous_weights_apply ℝ j).mul continuous_const)

theorem evaluate_vertex (v : Tuple (Domain d) (k+1)) (j : Vertex k) : evaluate v (.single j)=v j := by
  exact iConvexComb_single j v

theorem evaluate_standard (x : Domain d) : evaluate standard x=x := StdSimplex.iConvexComb_single x

theorem evaluate_comp (v : Tuple (Domain d) (k+1)) (w : Tuple (Domain k) (m+1)) (x : Domain m) :
    evaluate v (evaluate w x)=evaluate (evaluate v ∘ w) x :=
  (iConvexComb_assoc x w v).symm

theorem evaluate_centers (v : Tuple (Domain d) (k+1)) :
    ∀ n (w : Tuple (Domain k) (n+1)),
      evaluate v (barycenters k n w)=barycenters d n (evaluate v ∘ w) :=
  fun _ w => (iConvexComb_assoc _ w v).symm

universe w u v

abbrev Simplex (X : TopCat.{w}) (n : ℕ) := (TopCat.toSSet.obj X).obj (op ⦋n⦌)
abbrev SingularChain (X : TopCat.{w}) (n : ℕ) := Simplex X n →₀ ℤ

def atom {X : TopCat.{w}} {n : ℕ} (σ : Simplex X n) : SingularChain X n := Finsupp.single σ 1

def reparam (X : TopCat.{w}) (σ : Simplex X d) (v : Tuple (Domain d) (k+1)) : Simplex X k :=
  (TopCat.toSSetObjEquiv X _).symm ((TopCat.toSSetObjEquiv X _ σ).comp (affineMap v))

@[simp] theorem reparam_map (X : TopCat.{w}) (σ : Simplex X d) (v : Tuple (Domain d) (k+1)) :
    TopCat.toSSetObjEquiv X _ (reparam X σ v)=(TopCat.toSSetObjEquiv X _ σ).comp (affineMap v) :=
  (TopCat.toSSetObjEquiv X _).apply_symm_apply _

theorem reparam_standard (X : TopCat.{w}) (σ : Simplex X d) :
    reparam X σ standard=σ := by
  apply (TopCat.toSSetObjEquiv X _).injective
  rw [reparam_map]
  apply ContinuousMap.ext
  intro x
  exact congrArg (TopCat.toSSetObjEquiv X _ σ) (evaluate_standard x)

theorem reparam_comp (X : TopCat.{w}) (σ : Simplex X d) (v : Tuple (Domain d) (k+1))
    (w : Tuple (Domain k) (m+1)) :
    reparam X (reparam X σ v) w=reparam X σ (evaluate v ∘ w) := by
  apply (TopCat.toSSetObjEquiv X _).injective
  simp only [reparam_map]
  apply ContinuousMap.ext
  intro x
  exact congrArg (TopCat.toSSetObjEquiv X _ σ) (evaluate_comp v w x)

/-- A face in the actual singular set evaluates by the simplex-category
coface, which omits its indicated vertex. -/
theorem singular_coface (X : TopCat.{w}) (σ : Simplex X (k+1)) (i : Fin (k+2)) (x : Domain k) :
    TopCat.toSSetObjEquiv X _ ((TopCat.toSSet.obj X).δ i σ) x=
      TopCat.toSSetObjEquiv X _ σ (x.map i.succAbove) := rfl

theorem face_reparam (X : TopCat.{w}) (σ : Simplex X d) (v : Tuple (Domain d) (k+2)) (i : Fin (k+2)) :
    (TopCat.toSSet.obj X).δ i (reparam X σ v)=reparam X σ (face v i) := by
  apply (TopCat.toSSetObjEquiv X _).injective
  apply ContinuousMap.ext
  intro x
  rw [singular_coface,reparam_map,reparam_map]
  apply congrArg (TopCat.toSSetObjEquiv X _ σ)
  exact iConvexComb_map x i.succAbove v

def read (X : TopCat.{w}) (σ : Simplex X d) (k : ℕ) :
    Chain (Domain d) (k+1) →ₗ[ℤ] SingularChain X k :=
  extend fun v => atom (reparam X σ v)

@[simp] theorem read_generator (X : TopCat.{w}) (σ : Simplex X d) (v : Tuple (Domain d) (k+1)) :
    read X σ k (generator v)=atom (reparam X σ v) := extend_generator _ _

@[simp] theorem read_standard (X : TopCat.{w}) (σ : Simplex X d) :
    read X σ d (generator standard)=atom σ := by rw [read_generator,reparam_standard]

theorem read_substitution (X : TopCat.{w}) (σ : Simplex X d) (v : Tuple (Domain d) (k+1))
    (c : Chain (Domain k) (m+1)) :
    read X (reparam X σ v) m c=read X σ m (push (evaluate v) (m+1) c) :=
  on_generators (read X (reparam X σ v) m) ((read X σ m).comp (push (evaluate v) (m+1)))
    (fun w => by simp only [LinearMap.comp_apply,read_generator,push_generator,reparam_comp]) c

def differential (X : TopCat.{w}) (n : ℕ) : SingularChain X (n+1) →ₗ[ℤ] SingularChain X n :=
  Finsupp.linearCombination ℤ (fun σ =>
    ∑ i : Fin (n+2),((-1:ℤ)^i.val) • atom ((TopCat.toSSet.obj X).δ i σ))

theorem differential_atom (X : TopCat.{w}) (σ : Simplex X (k+1)) :
    differential X k (atom σ)=∑ i : Fin (k+2),((-1:ℤ)^i.val) • atom ((TopCat.toSSet.obj X).δ i σ) := by
  simp [differential,atom]

theorem differential_read (X : TopCat.{w}) (σ : Simplex X d) (c : Chain (Domain d) (k+2)) :
    differential X k (read X σ (k+1) c)=read X σ k (boundary (Domain d) (k+1) c) :=
  on_generators ((differential X k).comp (read X σ (k+1)))
    ((read X σ k).comp (boundary (Domain d) (k+1))) (fun v => by
      simp only [LinearMap.comp_apply,read_generator,differential_atom,boundary_generator,
        map_sum,map_smul,face_reparam]) c

theorem on_atoms {X : TopCat.{w}} {M : Type*} [AddCommGroup M]
    (f g : SingularChain X k →ₗ[ℤ] M) (h : ∀ σ,f (atom σ)=g (atom σ)) (c : SingularChain X k) : f c=g c := by
  have e : f=g := by
    apply Finsupp.lhom_ext
    intro σ a
    have ha : Finsupp.single σ a=a • atom σ := by simp [atom,Finsupp.smul_single]
    rw [ha,map_smul,map_smul,h]
  exact DFunLike.congr_fun e c

theorem differential_squared (X : TopCat.{w}) (k : ℕ) (c : SingularChain X (k+2)) :
    differential X k (differential X (k+1) c)=0 := by
  refine on_atoms ((differential X k).comp (differential X (k+1))) 0 ?_ c
  intro σ
  change differential X k (differential X (k+1) (atom σ))=0
  rw [← read_standard X σ,differential_read,differential_read,boundary_boundary,map_zero]

/-- Subdivision and its homotopy on the genuine singular generators.
No ordering or enumeration of the points of the topological space occurs. -/
def subdivision (X : TopCat.{w}) (k : ℕ) : SingularChain X k →ₗ[ℤ] SingularChain X k :=
  Finsupp.linearCombination ℤ fun σ =>
    read X σ k (subdivide (barycenters k) (k+1) (generator standard))

def homotopy (X : TopCat.{w}) (k : ℕ) : SingularChain X k →ₗ[ℤ] SingularChain X (k+1) :=
  Finsupp.linearCombination ℤ fun σ =>
    read X σ (k+1) (prism (barycenters k) (k+1) (generator standard))

theorem subdivision_atom (X : TopCat.{w}) (σ : Simplex X k) :
    subdivision X k (atom σ)=read X σ k (subdivide (barycenters k) (k+1) (generator standard)) := by
  simp [subdivision,atom]

theorem homotopy_atom (X : TopCat.{w}) (σ : Simplex X k) :
    homotopy X k (atom σ)=read X σ (k+1) (prism (barycenters k) (k+1) (generator standard)) := by
  simp [homotopy,atom]

theorem push_standard (v : Tuple (Domain d) (k+1)) :
    push (evaluate v) (k+1) (generator standard)=generator v := by
  rw [push_generator]
  apply congrArg generator
  funext i
  exact evaluate_vertex v i

/-- Subdividing after evaluating a chain gives the same integer chain
as evaluating its original barycentric subdivision. -/
theorem subdivision_read (X : TopCat.{w}) (σ : Simplex X d) (c : Chain (Domain d) (k+1)) :
    subdivision X k (read X σ k c)=read X σ k (subdivide (barycenters d) (k+1) c) := by
  refine on_generators ((subdivision X k).comp (read X σ k))
    ((read X σ k).comp (subdivide (barycenters d) (k+1))) ?_ c
  intro v
  simp only [LinearMap.comp_apply,read_generator,subdivision_atom,read_substitution,
    push_subdivide _ _ _ (evaluate_centers v),push_standard]

theorem homotopy_read (X : TopCat.{w}) (σ : Simplex X d) (c : Chain (Domain d) (k+1)) :
    homotopy X k (read X σ k c)=read X σ (k+1) (prism (barycenters d) (k+1) c) := by
  refine on_generators ((homotopy X k).comp (read X σ k))
    ((read X σ (k+1)).comp (prism (barycenters d) (k+1))) ?_ c
  intro v
  simp only [LinearMap.comp_apply,read_generator,homotopy_atom,read_substitution,
    push_prism _ _ _ (evaluate_centers v),push_standard]

theorem subdivision_is_chain_map (X : TopCat.{w}) (k : ℕ) (c : SingularChain X (k+1)) :
    differential X k (subdivision X (k+1) c)=subdivision X k (differential X k c) := by
  refine on_atoms ((differential X k).comp (subdivision X (k+1)))
    ((subdivision X k).comp (differential X k)) ?_ c
  intro σ
  change differential X k (subdivision X (k+1) (atom σ))=subdivision X k (differential X k (atom σ))
  rw [← read_standard X σ,subdivision_read,differential_read,differential_read,subdivision_read,boundary_subdivide]

theorem homotopy_at_zero (X : TopCat.{w}) (c : SingularChain X 0) :
    differential X 0 (homotopy X 0 c)=c-subdivision X 0 c := by
  refine on_atoms ((differential X 0).comp (homotopy X 0)) (LinearMap.id-subdivision X 0) ?_ c
  intro σ
  have h := boundary_prism (barycenters 0) 0 (generator standard)
  simp only [prism_zero,add_zero] at h
  change differential X 0 (homotopy X 0 (atom σ))=atom σ-subdivision X 0 (atom σ)
  rw [← read_standard X σ,homotopy_read,differential_read,h,map_sub,← subdivision_read]

theorem homotopy_at_succ (X : TopCat.{w}) (k : ℕ) (c : SingularChain X (k+1)) :
    differential X (k+1) (homotopy X (k+1) c)+homotopy X k (differential X k c)=
      c-subdivision X (k+1) c := by
  refine on_atoms (((differential X (k+1)).comp (homotopy X (k+1)))+
    (homotopy X k).comp (differential X k)) (LinearMap.id-subdivision X (k+1)) ?_ c
  intro σ
  change differential X (k+1) (homotopy X (k+1) (atom σ))+homotopy X k (differential X k (atom σ))=
    atom σ-subdivision X (k+1) (atom σ)
  rw [← read_standard X σ,homotopy_read,differential_read,differential_read,homotopy_read,subdivision_read,
    ← map_add,boundary_prism,map_sub]

/-- On a simplex already lying in a set, every tuple of the homotopy
(including potential coefficient cancellations) maps to the same set. -/
theorem reparam_range (X : TopCat.{w}) (σ : Simplex X d) (v : Tuple (Domain d) (k+1)) :
    Set.range (TopCat.toSSetObjEquiv X _ (reparam X σ v))⊆Set.range (TopCat.toSSetObjEquiv X _ σ) := by
  rw [reparam_map]
  rintro _ ⟨x,rfl⟩
  exact ⟨affineMap v x,rfl⟩

/-- The small-chain group for a family of subsets of the space. It is
generated by simplices lying entirely within one member, which may
differ between generators of a chain. -/
def small {J : Type*} (X : TopCat.{w}) (U : J → Set X) (k : ℕ) : Submodule ℤ (SingularChain X k) :=
  Finsupp.supported ℤ ℤ {σ | ∃ j,Set.range (TopCat.toSSetObjEquiv X _ σ)⊆U j}

theorem atom_small {J : Type*} (X : TopCat.{w}) (U : J → Set X) (σ : Simplex X k)
    (j : J) (hσ : Set.range (TopCat.toSSetObjEquiv X _ σ)⊆U j) : atom σ∈small X U k :=
  Finsupp.single_mem_supported ℤ 1 ⟨j,hσ⟩

theorem read_small {J : Type*} (X : TopCat.{w}) (U : J → Set X) (σ : Simplex X d)
    (j : J) (hσ : Set.range (TopCat.toSSetObjEquiv X _ σ)⊆U j) (c : Chain (Domain d) (k+1)) :
    read X σ k c∈small X U k := by
  refine map_carried Set.univ (small X U k) (read X σ k) ?_ c ?_
  · intro v _
    rw [read_generator]
    exact atom_small X U _ j ((reparam_range X σ v).trans hσ)
  · exact (carried_iff _ _).mpr fun _ _ _ => Set.mem_univ _

theorem small_map {J : Type*} (X : TopCat.{w}) (U : J → Set X) {M : Type*} [AddCommGroup M]
    (T : Submodule ℤ M) (L : SingularChain X k →ₗ[ℤ] M)
    (h : ∀ σ : Simplex X k,∀ j,Set.range (TopCat.toSSetObjEquiv X _ σ)⊆U j → L (atom σ)∈T)
    (c : SingularChain X k) (hc : c∈small X U k) : L c∈T := by
  have H : small X U k≤T.comap L := by
    rw [small,Finsupp.supported_eq_span_single,Submodule.span_le]
    rintro _ ⟨σ,⟨j,hj⟩,rfl⟩
    exact h σ j hj
  exact H hc

theorem differential_small {J : Type*} (X : TopCat.{w}) (U : J → Set X)
    (c : SingularChain X (k+1)) (hc : c∈small X U (k+1)) : differential X k c∈small X U k := by
  refine small_map X U _ _ ?_ c hc
  intro σ j hσ
  rw [← read_standard X σ,differential_read]
  exact read_small X U σ j hσ _

theorem subdivision_small {J : Type*} (X : TopCat.{w}) (U : J → Set X)
    (c : SingularChain X k) (hc : c∈small X U k) : subdivision X k c∈small X U k := by
  refine small_map X U _ _ ?_ c hc
  intro σ j hσ
  rw [subdivision_atom]
  exact read_small X U σ j hσ _

theorem homotopy_small {J : Type*} (X : TopCat.{w}) (U : J → Set X)
    (c : SingularChain X k) (hc : c∈small X U k) : homotopy X k c∈small X U (k+1) := by
  refine small_map X U _ _ ?_ c hc
  intro σ j hσ
  rw [homotopy_atom]
  exact read_small X U σ j hσ _

section LibraryComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

/-- Evaluate the integral coordinates in the ordinary coproduct singular
chain group of mathlib, with any coefficient object in a preadditive category. -/
def coordinatesToComplex (X : TopCat.{w}) (R : C) (k : ℕ) :
    SingularChain X k →ₗ[ℤ] (R ⟶ ((TopCat.toSSet.obj X).chainComplex R).X k) :=
  Finsupp.linearCombination ℤ (fun σ => (TopCat.toSSet.obj X).ιChainComplex (R := R) σ)

theorem coordinatesToComplex_atom (X : TopCat.{w}) (R : C) (σ : Simplex X k) :
    coordinatesToComplex X R k (atom σ)=(TopCat.toSSet.obj X).ιChainComplex σ := by
  simp [coordinatesToComplex,atom]

/-- The computed signed ordinary boundary is the differential of the
existing singular complex, on the original coproduct inclusions. -/
theorem library_boundary (X : TopCat.{w}) (R : C) (k : ℕ) (c : SingularChain X (k+1)) :
    coordinatesToComplex X R (k+1) c ≫ ((TopCat.toSSet.obj X).chainComplex R).d (k+1) k=
      coordinatesToComplex X R k (differential X k c) := by
  let D := ((TopCat.toSSet.obj X).chainComplex R).d (k+1) k
  let L := (Preadditive.rightComp R D).toIntLinearMap
  refine on_atoms (L.comp (coordinatesToComplex X R (k+1)))
    ((coordinatesToComplex X R k).comp (differential X k)) ?_ c
  intro σ
  change coordinatesToComplex X R (k+1) (atom σ) ≫ ((TopCat.toSSet.obj X).chainComplex R).d (k+1) k=
    coordinatesToComplex X R k (differential X k (atom σ))
  simp only [coordinatesToComplex_atom,SSet.ιChainComplex_d,differential_atom,map_sum,map_smul]

end LibraryComplex

#print axioms singular_coface
#print axioms subdivision_is_chain_map
#print axioms homotopy_at_succ
#print axioms library_boundary

end CriticalEmbedding.Coefficients.SingularSubdivision.Realization
