import CriticalEmbedding.Coefficients.NormalProductSuspension
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Filling the degree-zero and degree-one relative normal cycles

A path from a fixed point to each supported vertex gives an integral
chain of edges with the prescribed boundary after subtracting the
augmentation. In a punctured real space of dimension at least two
the paths can be chosen in the puncture. The remaining closed chain
bounds in the original vector space by its contraction.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.LowNormalHomology

open CategoryTheory CategoryTheory.Limits Set Function Convexity
open SingularSubdivision SingularSubdivision.Realization SingularSubdivision.SmallChains
open TwoOpenExcision SupportedSingular SupportedRelativeHomology RelativeExcision
open SingularChainComparison LocalRelativeHomology NormalProductSuspension
open scoped Classical Simplicial BigOperators

variable {X : TopCat.{0}}

def point (x : X) : Simplex X 0 :=
  (TopCat.toSSetObjEquiv X _).symm (ContinuousMap.const (Domain 0) x)

def vertex (σ : Simplex X 0) : X := TopCat.toSSetObjEquiv X _ σ (.single 0)

theorem point_vertex (σ : Simplex X 0) : point (vertex σ)=σ := by
  apply (TopCat.toSSetObjEquiv X _).injective
  rw [point,Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro u
  exact congrArg (TopCat.toSSetObjEquiv X _ σ) (Subsingleton.elim _ u)

def endPoint (σ : Simplex X 1) (i : Fin 2) : X := TopCat.toSSetObjEquiv X _ σ (.single i)

theorem face_one (σ : Simplex X 1) (i : Fin 2) :
    (TopCat.toSSet.obj X).δ i σ=point (endPoint σ (i.succAbove 0)) := by
  rw [← point_vertex ((TopCat.toSSet.obj X).δ i σ)]
  apply congrArg point
  unfold vertex
  rw [singular_coface,StdSimplex.map_single]
  rfl

theorem edge_boundary (σ : Simplex X 1) : differential X 0 (atom σ)=
    atom (point (endPoint σ 1))-atom (point (endPoint σ 0)) := by
  rw [differential_atom,Fin.sum_univ_two,face_one,face_one]
  change (-1:ℤ)^0 • atom (point (endPoint σ 1))+(-1:ℤ)^1 • atom (point (endPoint σ 0))=_
  simp [sub_eq_add_neg]

def parameter (t : Domain 1) : unitInterval :=
  ⟨t.weights (1 : Fin 2),StdSimplex.weights_nonneg _,t.weights_apply_le_one _⟩

def pathEdge {a b : X} (γ : Path a b) : Simplex X 1 :=
  (TopCat.toSSetObjEquiv X _).symm ⟨fun t => γ (parameter t),
    γ.continuous.comp ((StdSimplex.continuous_weights_apply ℝ (1 : Fin 2)).subtype_mk _)⟩

theorem pathEdge_apply {a b : X} (γ : Path a b) (t : Domain 1) :
    TopCat.toSSetObjEquiv X _ (pathEdge γ) t=γ (parameter t) := by
  simp [pathEdge]

theorem path_boundary {a b : X} (γ : Path a b) :
    differential X 0 (atom (pathEdge γ))=atom (point b)-atom (point a) := by
  rw [edge_boundary]
  have h₀ : parameter (StdSimplex.single (R := ℝ) (0 : Fin 2))=0 := by
    apply Subtype.ext
    simp [parameter,StdSimplex.single,Finsupp.single_apply]
  have h₁ : parameter (StdSimplex.single (R := ℝ) (1 : Fin 2))=1 := by
    apply Subtype.ext
    simp [parameter,StdSimplex.single]
  simp only [endPoint,pathEdge_apply,h₀,h₁,Path.source,Path.target]

def mass (X : TopCat.{0}) : SingularChain X 0 →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ fun _ => 1

@[simp] theorem mass_atom (σ : Simplex X 0) : mass X (atom σ)=1 := by simp [mass,atom]

theorem mass_boundary (c : SingularChain X 1) : mass X (differential X 0 c)=0 :=
  on_atoms ((mass X).comp (differential X 0)) 0 (fun σ => by simp [edge_boundary]) c

def concentrated (a : X) : SingularChain X 0 →ₗ[ℤ] SingularChain X 0 :=
  (Finsupp.lsingle (point a)).comp (mass X)

theorem concentrated_inside (U : Set X) {a : X} (ha : a∈U) (c : SingularChain X 0) : concentrated a c∈inside X U 0 := by
  apply Finsupp.single_mem_supported
  rintro y ⟨t,rfl⟩
  simpa [point] using ha

def fanTerm (U : Set X) (a : X) (join : ∀ x∈U,JoinedIn U a x) (σ : Simplex X 0) : SingularChain X 1 :=
  if h : vertex σ∈U then atom (pathEdge (join (vertex σ) h).somePath) else 0

def fan (U : Set X) (a : X) (join : ∀ x∈U,JoinedIn U a x) : SingularChain X 0 →ₗ[ℤ] SingularChain X 1 :=
  Finsupp.linearCombination ℤ (fanTerm U a join)

@[simp] theorem fan_atom (U : Set X) (a : X) (join : ∀ x∈U,JoinedIn U a x) (σ : Simplex X 0) :
    fan U a join (atom σ)=fanTerm U a join σ := by simp [fan,atom]

theorem fan_inside (U : Set X) (a : X) (join : ∀ x∈U,JoinedIn U a x) (z : SingularChain X 0)
    (hz : z∈inside X U 0) : fan U a join z∈inside X U 1 := by
  let S : Set (Simplex X 0) := fun σ => range (TopCat.toSSetObjEquiv X _ σ) ⊆ U
  refine map_supported S (inside X U 1) (fan U a join) ?_ z hz
  intro σ hσ
  change fan U a join (atom σ) ∈ inside X U 1
  have hmem : vertex σ ∈ U := hσ ⟨.single 0,rfl⟩
  rw [fan_atom,fanTerm,dif_pos hmem]
  apply Finsupp.single_mem_supported
  rintro _ ⟨t,rfl⟩
  rw [pathEdge_apply]
  exact JoinedIn.somePath_mem _ _

theorem fan_boundary (U : Set X) (a : X) (join : ∀ x∈U,JoinedIn U a x) (z : SingularChain X 0)
    (hz : z∈inside X U 0) : differential X 0 (fan U a join z)=z-concentrated a z := by
  let L := (differential X 0).comp (fan U a join)-(LinearMap.id-concentrated a)
  have ker : inside X U 0≤L.ker := by
    rw [inside,Finsupp.supported_eq_span_single,Submodule.span_le]
    rintro _ ⟨σ,hσ,rfl⟩
    change differential X 0 (fan U a join (atom σ))-(atom σ-concentrated a (atom σ))=0
    have hmem : vertex σ ∈ U := hσ ⟨.single 0,rfl⟩
    rw [fan_atom,fanTerm,dif_pos hmem,path_boundary,point_vertex]
    simp [concentrated,atom,mass]
  exact sub_eq_zero.mp (show L z=0 from ker hz)

theorem zero_if_boundaries (U : Set X) (k : ℕ)
    (all : ∀ c : cycles X univ U k,c.val∈boundaries X univ U k) :
    IsZero ((integral k).obj (TopPair.ofSubset U)) := by
  let e := ((integral k).mapIso (univPairIso U)).symm ≪≫ nativeClassIso (subset_univ U) k
  suffices h : IsZero (ModuleCat.of ℤ (Group X univ U k)) from IsZero.of_iso h e
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  obtain ⟨c,rfl⟩ := (cycleBoundaries X univ U k).mkQ_surjective q
  exact (Submodule.Quotient.mk_eq_zero (cycleBoundaries X univ U k)).mpr (all c)

theorem degree_zero (U : Set X) (ambient : IsPathConnected (univ : Set X)) (u : U.Nonempty) :
    IsZero ((integral 0).obj (TopPair.ofSubset U)) := by
  obtain ⟨a,ha⟩ := u
  let join (x : X) (_ : x∈(univ : Set X)) := ambient.joinedIn a (mem_univ a) x (mem_univ x)
  apply zero_if_boundaries
  intro c
  have h := fan_boundary univ a join c.val (in_univ _ _ _)
  exact (mem_boundaries univ U c.val).mpr ⟨fan univ a join c.val,in_univ _ _ _,concentrated a c.val,
    concentrated_inside U ha c.val,by rw [h,sub_add_cancel]⟩

theorem fill_closed (c : SingularChain X 1) (hc : differential X 0 c=0)
    (vanish : IsZero ((TopCat.toSSet.obj X).homology IntObject 1)) :
    ∃ b : SingularChain X 2,differential X 1 b=c := by
  let K := complex X
  let e := (HomologicalComplex.homologyFunctor IntMod _ 1).mapIso (chainIso X)
  have zero : IsZero (K.homology 1) := IsZero.of_iso vanish e
  have he := (K.exactAt_iff_isZero_homology 1).mpr zero
  have s := (K.exactAt_iff' 2 1 0 (ChainComplex.prev ℕ 1) (ChainComplex.next_nat_succ 0)).mp he
  have h : (K.sc' 2 1 0).g c=0 := by change (complex X).d 1 0 c=0; rw [complex_d]; exact hc
  obtain ⟨b,hb⟩ := ((K.sc' 2 1 0).moduleCat_exact_iff.mp s) c h
  refine ⟨b,?_⟩
  change (complex X).d 2 1 b=c at hb
  rwa [complex_d] at hb

theorem degree_one (U : Set X) (connected : IsPathConnected U)
    (vanish : IsZero ((TopCat.toSSet.obj X).homology IntObject 1)) :
    IsZero ((integral 1).obj (TopPair.ofSubset U)) := by
  obtain ⟨a,_,joins⟩ := connected
  let join (x : X) (h : x∈U) := joins h
  apply zero_if_boundaries
  intro c
  let z := differential X 0 c.val
  have hz : z∈inside X U 0 := c.property.2
  have cent : concentrated a z=0 := by
    change Finsupp.single (point a) (mass X (differential X 0 c.val))=0
    rw [mass_boundary,Finsupp.single_zero]
  have bound : differential X 0 (fan U a join z)=z := by rw [fan_boundary U a join z hz,cent,sub_zero]
  have hc : differential X 0 (c.val-fan U a join z)=0 := by rw [map_sub,bound]; exact sub_self _
  obtain ⟨b,hb⟩ := fill_closed _ hc vanish
  exact (mem_boundaries univ U c.val).mpr ⟨b,in_univ _ _ _,fan U a join z,fan_inside U a join z hz,
    by rw [hb,sub_add_cancel]⟩

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem normal_zero [Nontrivial E] : IsZero ((integral 0).obj (normalPair E)) :=
  degree_zero _ isPathConnected_univ (by obtain ⟨x,hx⟩ := exists_ne (0:E); exact ⟨x,hx⟩)

theorem normal_one (dim : 1<Module.finrank ℝ E) : IsZero ((integral 1).obj (normalPair E)) := by
  have rank : 1<Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast dim
  exact degree_one _ (isPathConnected_compl_singleton_of_one_lt_rank rank 0) (isZero_vector_homology E IntObject 0)

#print axioms degree_zero
#print axioms degree_one
#print axioms normal_one

end CriticalEmbedding.Coefficients.LowNormalHomology
