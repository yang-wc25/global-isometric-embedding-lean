import CriticalEmbedding.Coefficients.SingularBarycentricMesh
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Integral chains of barycentric pieces

An ordered tuple of vertices in a standard simplex defines an affine
singular simplex in it. The index counts vertices, so index zero is
the augmentation. Coning the subdivided boundary at the barycenter
retains the signs of every singular face. The same cone contracts the
difference from the identity, also for every iterate. The operators
are natural under maps preserving the chosen centers.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SingularSubdivision.AffineChains

open Convexity
open scoped Classical BigOperators

abbrev Tuple (X : Type*) (n : ℕ) := Fin n → X
abbrev Chain (X : Type*) (n : ℕ) := Tuple X n →₀ ℤ
abbrev Centers (X : Type*) := ∀ n : ℕ, Tuple X (n+1) → X

variable {X Y Z : Type*} {n : ℕ}

def generator (v : Tuple X n) : Chain X n := Finsupp.single v 1

def extend {M : Type*} [AddCommGroup M] (f : Tuple X n → M) : Chain X n →ₗ[ℤ] M :=
  Finsupp.linearCombination ℤ f

@[simp] theorem extend_generator {M : Type*} [AddCommGroup M] (f : Tuple X n → M) (v : Tuple X n) :
    extend f (generator v)=f v := by simp [extend,generator]

/-- Compare maps on the generators, including when the arity is zero. -/
theorem on_generators {M : Type*} [AddCommGroup M] (f g : Chain X n →ₗ[ℤ] M)
    (h : ∀ v,f (generator v)=g (generator v)) (c : Chain X n) : f c=g c := by
  have e : f=g := by
    apply Finsupp.lhom_ext
    intro v a
    have ha : Finsupp.single v a=a • generator v := by simp [generator,Finsupp.smul_single]
    rw [ha,map_smul,map_smul,h]
  exact DFunLike.congr_fun e c

def push (f : X → Y) (n : ℕ) : Chain X n →ₗ[ℤ] Chain Y n :=
  extend fun v => generator (f ∘ v)

@[simp] theorem push_generator (f : X → Y) (v : Tuple X n) :
    push f n (generator v)=generator (f ∘ v) := extend_generator _ _

theorem push_comp (f : X → Y) (g : Y → Z) (c : Chain X n) :
    push g n (push f n c)=push (g ∘ f) n c :=
  on_generators ((push g n).comp (push f n)) (push (g ∘ f) n)
    (fun v => by simp only [LinearMap.comp_apply,push_generator] <;> rfl) c

def face (v : Tuple X (n+1)) (i : Fin (n+1)) : Tuple X n := v ∘ i.succAbove

def boundary (X : Type*) (n : ℕ) : Chain X (n+1) →ₗ[ℤ] Chain X n :=
  extend fun v => ∑ i : Fin (n+1),((-1:ℤ)^i.val) • generator (face v i)

@[simp] theorem boundary_generator (v : Tuple X (n+1)) :
    boundary X n (generator v)=∑ i : Fin (n+1),((-1:ℤ)^i.val) • generator (face v i) :=
  extend_generator _ _

theorem push_boundary (f : X → Y) (c : Chain X (n+1)) :
    push f n (boundary X n c)=boundary Y n (push f (n+1) c) :=
  on_generators ((push f n).comp (boundary X n)) ((boundary Y n).comp (push f (n+1)))
    (fun v => by
      simp only [LinearMap.comp_apply,push_generator,boundary_generator,map_sum,map_smul] <;> rfl) c

def cone (n : ℕ) (p : X) : Chain X n →ₗ[ℤ] Chain X (n+1) :=
  extend fun v => generator (Fin.cons (α := fun _ => X) p v)

@[simp] theorem cone_generator (p : X) (v : Tuple X n) :
    cone n p (generator v)=generator (Fin.cons (α := fun _ => X) p v) :=
  extend_generator _ _

theorem generator_as_cone (v : Tuple X (n+1)) :
    generator v=cone n (v 0) (generator (Fin.tail v)) := by
  rw [cone_generator,Fin.cons_self_tail]

theorem push_cone (f : X → Y) (p : X) (c : Chain X n) :
    push f (n+1) (cone n p c)=cone n (f p) (push f n c) :=
  on_generators ((push f (n+1)).comp (cone n p)) ((cone n (f p)).comp (push f n))
    (fun v => by
      simp only [LinearMap.comp_apply,cone_generator,push_generator]
      apply congrArg generator
      funext i
      exact Fin.cases rfl (fun _ => rfl) i) c

theorem face_cone_zero (p : X) (v : Tuple X n) :
    face (Fin.cons (α := fun _ => X) p v) 0=v := by
  funext j
  simp [face]

theorem face_cone_succ (p : X) (v : Tuple X (n+1)) (i : Fin (n+1)) :
    face (Fin.cons (α := fun _ => X) p v) i.succ=Fin.cons p (face v i) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [face,Fin.succ_succAbove_zero]
  · simp [face,Fin.succ_succAbove_succ]

/-- The boundary of a vertex is the generator of the augmentation. -/
theorem boundary_cone_zero (p : X) (c : Chain X 0) :
    boundary X 0 (cone 0 p c)=c :=
  on_generators ((boundary X 0).comp (cone 0 p)) LinearMap.id
    (fun v => by simp [face_cone_zero,Fin.sum_univ_one]) c

/-- The oriented cone identity, without a nondegeneracy restriction on the tuple. -/
theorem boundary_cone (p : X) (c : Chain X (n+1)) :
    boundary X (n+1) (cone (n+1) p c)=c-cone n p (boundary X n c) := by
  refine on_generators ((boundary X (n+1)).comp (cone (n+1) p))
    (LinearMap.id-(cone n p).comp (boundary X n)) ?_ c
  intro v
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,cone_generator,
    boundary_generator,map_sum,map_smul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_smul,face_cone_zero,Fin.val_succ,pow_succ,
    mul_neg_one,neg_smul,face_cone_succ,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem boundary_boundary (n : ℕ) (c : Chain X (n+2)) :
    boundary X n (boundary X (n+1) c)=0 := by
  induction n with
  | zero =>
    refine on_generators ((boundary X 0).comp (boundary X 1)) 0 ?_ c
    intro v
    change boundary X 0 (boundary X 1 (generator v))=0
    rw [generator_as_cone v,boundary_cone,map_sub,boundary_cone_zero,sub_self]
  | succ n ih =>
    refine on_generators ((boundary X (n+1)).comp (boundary X (n+2))) 0 ?_ c
    intro v
    change boundary X (n+1) (boundary X (n+2) (generator v))=0
    rw [generator_as_cone v,boundary_cone,map_sub,boundary_cone,ih,map_zero,sub_zero,sub_self]

/-- The actual barycenter of every nonempty tuple in the ambient standard simplex. -/
def barycenters (d : ℕ) : Centers (Domain d) := fun n v =>
  iConvexComb (StdSimplex.barycenter (K := ℝ) (M := Fin (n+1))) v

/-- Recursive oriented barycentric subdivision. On a nonempty simplex it
is the cone from its center to the subdivided alternating boundary. -/
def subdivide (b : Centers X) : (n : ℕ) → Chain X n →ₗ[ℤ] Chain X n
  | 0 => LinearMap.id
  | n+1 => extend fun v => cone n (b n v) (subdivide b n (boundary X n (generator v)))

@[simp] theorem subdivide_zero (b : Centers X) (c : Chain X 0) : subdivide b 0 c=c := rfl

theorem subdivide_generator (b : Centers X) (v : Tuple X (n+1)) :
    subdivide b (n+1) (generator v)=cone n (b n v) (subdivide b n (boundary X n (generator v))) := by
  exact extend_generator (M := Chain X (n+1))
    (fun w : Tuple X (n+1) => cone n (b n w) (subdivide b n (boundary X n (generator w)))) v

theorem boundary_subdivide (b : Centers X) (n : ℕ) (c : Chain X (n+1)) :
    boundary X n (subdivide b (n+1) c)=subdivide b n (boundary X n c) := by
  induction n with
  | zero =>
    refine on_generators ((boundary X 0).comp (subdivide b 1)) ((subdivide b 0).comp (boundary X 0)) ?_ c
    intro v
    simp only [LinearMap.comp_apply,subdivide_generator,boundary_cone_zero]
  | succ n ih =>
    refine on_generators ((boundary X (n+1)).comp (subdivide b (n+2)))
      ((subdivide b (n+1)).comp (boundary X (n+1))) ?_ c
    intro v
    simp only [LinearMap.comp_apply]
    rw [subdivide_generator,boundary_cone,ih,boundary_boundary,map_zero,map_zero,sub_zero]

/-- Affine maps of simplices preserve subdivision at the chain level. -/
theorem push_subdivide (b : Centers X) (b' : Centers Y) (f : X → Y)
    (hf : ∀ n v,f (b n v)=b' n (f ∘ v)) (n : ℕ) (c : Chain X n) :
    push f n (subdivide b n c)=subdivide b' n (push f n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine on_generators ((push f (n+1)).comp (subdivide b (n+1)))
      ((subdivide b' (n+1)).comp (push f (n+1))) ?_ c
    intro v
    simp only [LinearMap.comp_apply,push_generator,subdivide_generator,push_cone,hf,ih,push_boundary]

/-- The homotopy is supported in the same affine simplex. Inductively cone
the original simplex minus its subdivision and minus the homotopy of its
boundary. The cone identity applies since this difference is a cycle. -/
def prism (b : Centers X) : (n : ℕ) → Chain X n →ₗ[ℤ] Chain X (n+1)
  | 0 => 0
  | n+1 => extend fun v => cone (n+1) (b n v)
      (generator v-subdivide b (n+1) (generator v)-prism b n (boundary X n (generator v)))

@[simp] theorem prism_zero (b : Centers X) (c : Chain X 0) : prism b 0 c=0 := rfl

theorem prism_generator (b : Centers X) (v : Tuple X (n+1)) :
    prism b (n+1) (generator v)=cone (n+1) (b n v)
      (generator v-subdivide b (n+1) (generator v)-prism b n (boundary X n (generator v))) := by
  exact extend_generator (M := Chain X (n+2)) (fun w : Tuple X (n+1) => cone (n+1) (b n w)
    (generator w-subdivide b (n+1) (generator w)-prism b n (boundary X n (generator w)))) v

theorem boundary_prism (b : Centers X) (n : ℕ) (c : Chain X (n+1)) :
    boundary X (n+1) (prism b (n+1) c)+prism b n (boundary X n c)=c-subdivide b (n+1) c := by
  induction n with
  | zero =>
    refine on_generators (((boundary X 1).comp (prism b 1))+(prism b 0).comp (boundary X 0))
      (LinearMap.id-subdivide b 1) ?_ c
    intro v
    change boundary X 1 (prism b 1 (generator v))+prism b 0 (boundary X 0 (generator v))=_
    rw [prism_generator,boundary_cone]
    simp only [map_sub,boundary_subdivide,prism_zero,subdivide_zero,map_zero,
      sub_self,sub_zero,add_zero,LinearMap.sub_apply,LinearMap.id_apply]
  | succ n ih =>
    refine on_generators (((boundary X (n+2)).comp (prism b (n+2)))+
      (prism b (n+1)).comp (boundary X (n+1))) (LinearMap.id-subdivide b (n+2)) ?_ c
    intro v
    have h := ih (boundary X (n+1) (generator v))
    rw [boundary_boundary,map_zero,add_zero] at h
    change boundary X (n+2) (prism b (n+2) (generator v))+
      prism b (n+1) (boundary X (n+1) (generator v))=generator v-subdivide b (n+2) (generator v)
    have cycle : boundary X (n+1) (generator v-subdivide b (n+2) (generator v)-
        prism b (n+1) (boundary X (n+1) (generator v)))=0 := by
      rw [map_sub,map_sub,boundary_subdivide,h,sub_self]
    rw [prism_generator,boundary_cone,cycle,map_zero,sub_zero]
    abel

theorem push_prism (b : Centers X) (b' : Centers Y) (f : X → Y)
    (hf : ∀ n v,f (b n v)=b' n (f ∘ v)) (n : ℕ) (c : Chain X n) :
    push f (n+1) (prism b n c)=prism b' n (push f n c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine on_generators ((push f (n+2)).comp (prism b (n+1)))
      ((prism b' (n+1)).comp (push f (n+1))) ?_ c
    intro v
    simp only [LinearMap.comp_apply,push_generator,prism_generator,push_cone,map_sub,hf,ih,
      push_subdivide b b' f hf,push_boundary]

/-- Iteration is literal composition of the integral chain maps. -/
def iter (b : Centers X) : (r n : ℕ) → Chain X n →ₗ[ℤ] Chain X n
  | 0,_ => LinearMap.id
  | r+1,n => (subdivide b n).comp (iter b r n)

theorem boundary_iter (b : Centers X) (r n : ℕ) (c : Chain X (n+1)) :
    boundary X n (iter b r (n+1) c)=iter b r n (boundary X n c) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [iter,LinearMap.comp_apply,boundary_subdivide,ih]

def iterPrism (b : Centers X) : (r n : ℕ) → Chain X n →ₗ[ℤ] Chain X (n+1)
  | 0,_ => 0
  | r+1,n => (prism b n).comp (iter b r n)+iterPrism b r n

theorem boundary_iterPrism (b : Centers X) (r n : ℕ) (c : Chain X (n+1)) :
    boundary X (n+1) (iterPrism b r (n+1) c)+iterPrism b r n (boundary X n c)=
      c-iter b r (n+1) c := by
  induction r with
  | zero => simp [iterPrism,iter]
  | succ r ih =>
    simp only [iterPrism,iter,LinearMap.add_apply,LinearMap.comp_apply,map_add]
    rw [← boundary_iter]
    have h := boundary_prism b n (iter b r (n+1) c)
    calc
      _ = (boundary X (n+1) (prism b (n+1) (iter b r (n+1) c))+
            prism b n (boundary X n (iter b r (n+1) c)))+
          (boundary X (n+1) (iterPrism b r (n+1) c)+iterPrism b r n (boundary X n c)) := by abel
      _ = _ := by rw [h,ih]; abel

/-- For a fixed cycle and a chosen depth, the difference from the actual
subdivided cycle is an explicit integral boundary. -/
theorem subdivided_cycle (b : Centers X) (r n : ℕ) (c : Chain X (n+1))
    (hc : boundary X n c=0) :
    boundary X n (iter b r (n+1) c)=0 ∧
      boundary X (n+1) (iterPrism b r (n+1) c)=c-iter b r (n+1) c := by
  constructor
  · rw [boundary_iter,hc,map_zero]
  · simpa only [hc,map_zero,add_zero] using boundary_iterPrism b r n c

/-- Chains all of whose named vertices belong to the specified subset.
The condition is required only for simplices with nonzero coefficient. -/
def carried (S : Set X) (n : ℕ) : Submodule ℤ (Chain X n) :=
  Finsupp.supported ℤ ℤ {v | ∀ i,v i∈S}

theorem carried_iff (S : Set X) (c : Chain X n) :
    c∈carried S n ↔ ∀ v∈c.support,∀ i,v i∈S := Iff.rfl

theorem generator_carried {S : Set X} {v : Tuple X n} (hv : ∀ i,v i∈S) :
    generator v∈carried S n := Finsupp.single_mem_supported ℤ 1 hv

theorem map_carried {M : Type*} [AddCommGroup M] (S : Set X)
    (T : Submodule ℤ M) (L : Chain X n →ₗ[ℤ] M)
    (h : ∀ v : Tuple X n,(∀ i,v i∈S) → L (generator v)∈T)
    (c : Chain X n) (hc : c∈carried S n) : L c∈T := by
  have H : carried S n≤T.comap L := by
    rw [carried,Finsupp.supported_eq_span_single,Submodule.span_le]
    rintro _ ⟨v,hv,rfl⟩
    exact h v hv
  exact H hc

theorem boundary_carried {S : Set X} {c : Chain X (n+1)} (hc : c∈carried S (n+1)) :
    boundary X n c∈carried S n := by
  refine map_carried S _ _ ?_ c hc
  intro v hv
  rw [boundary_generator]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (generator_carried (fun j => hv (i.succAbove j)))

theorem cone_carried {S : Set X} {p : X} (hp : p∈S) {c : Chain X n} (hc : c∈carried S n) :
    cone n p c∈carried S (n+1) := by
  refine map_carried S _ _ ?_ c hc
  intro v hv
  rw [cone_generator]
  apply generator_carried
  intro i
  exact Fin.cases hp hv i

theorem subdivide_carried (b : Centers X) {S : Set X}
    (hb : ∀ n (v : Tuple X (n+1)),(∀ i,v i∈S) → b n v∈S)
    (n : ℕ) (c : Chain X n) (hc : c∈carried S n) : subdivide b n c∈carried S n := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    refine map_carried S _ _ ?_ c hc
    intro v hv
    rw [subdivide_generator]
    exact cone_carried (hb n v hv) (ih _ (boundary_carried (generator_carried hv)))

theorem prism_carried (b : Centers X) {S : Set X}
    (hb : ∀ n (v : Tuple X (n+1)),(∀ i,v i∈S) → b n v∈S)
    (n : ℕ) (c : Chain X n) (hc : c∈carried S n) : prism b n c∈carried S (n+1) := by
  induction n with
  | zero => exact (carried S 1).zero_mem
  | succ n ih =>
    refine map_carried S _ _ ?_ c hc
    intro v hv
    rw [prism_generator]
    have hg := generator_carried hv
    exact cone_carried (hb n v hv) ((carried S (n+1)).sub_mem
      ((carried S (n+1)).sub_mem hg (subdivide_carried b hb _ _ hg))
      (ih _ (boundary_carried hg)))

theorem iter_carried (b : Centers X) {S : Set X}
    (hb : ∀ n (v : Tuple X (n+1)),(∀ i,v i∈S) → b n v∈S)
    (r n : ℕ) (c : Chain X n) (hc : c∈carried S n) : iter b r n c∈carried S n := by
  induction r with
  | zero => exact hc
  | succ r ih => exact subdivide_carried b hb n _ ih

theorem iterPrism_carried (b : Centers X) {S : Set X}
    (hb : ∀ n (v : Tuple X (n+1)),(∀ i,v i∈S) → b n v∈S)
    (r n : ℕ) (c : Chain X n) (hc : c∈carried S n) : iterPrism b r n c∈carried S (n+1) := by
  induction r with
  | zero => exact (carried S (n+1)).zero_mem
  | succ r ih => exact (carried S (n+1)).add_mem (prism_carried b hb n _ (iter_carried b hb r n c hc)) ih

#print axioms boundary_boundary
#print axioms boundary_subdivide
#print axioms boundary_prism
#print axioms push_prism
#print axioms subdivided_cycle

end CriticalEmbedding.Coefficients.SingularSubdivision.AffineChains
