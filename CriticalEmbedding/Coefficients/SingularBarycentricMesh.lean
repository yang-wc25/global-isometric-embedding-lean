import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Uniformly small barycentric subdivisions of actual singular simplices

Each permutation gives the usual maximal chain of initial vertex sets.
The common first vertex contributes at least 1/(d+1) of the weight of
every new vertex. Removing that common weight shrinks every coordinate
interval by d/(d+1), including after any number of subdivisions.
Compactness then gives a common depth for a finite family of genuine
singular simplices and an arbitrary open cover of the target.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SingularSubdivision

open Set Function Convexity Metric Filter
open scoped Classical Topology BigOperators

abbrev Vertex (d : ℕ) := Fin (d+1)
abbrev Domain (d : ℕ) := StdSimplex ℝ (Vertex d)
abbrev Vertices (d : ℕ) := Vertex d → Domain d
abbrev Word (d : ℕ) := List (Equiv.Perm (Vertex d))

variable {d : ℕ}

def coordinates (x : Domain d) : Vertex d → ℝ := fun i => x.weights i

theorem coordinates_embedding : Topology.IsEmbedding (coordinates (d := d)) :=
  StdSimplex.isEmbedding_toFun_comp_weights ℝ (Vertex d)

/-- Mapping a standard simplex affinely to the specified list of
vertices, using the genuine bundled simplex of the singular-set functor. -/
def blend (v : Vertices d) (x : Domain d) : Domain d := iConvexComb x v

theorem blend_weight (v : Vertices d) (x : Domain d) (i : Vertex d) :
    (blend v x).weights i=∑ j,x.weights j*(v j).weights i := by
  rw [blend,StdSimplex.weights_iConvexComb,
    x.weights.sum_fintype (fun j r => r • (v j).weights) (fun j => zero_smul ℝ (v j).weights)]
  simp only [Finsupp.coe_finsetSum,Finset.sum_apply,Finsupp.smul_apply,smul_eq_mul]

theorem blend_continuous (v : Vertices d) : Continuous (blend v) := by
  apply coordinates_embedding.isInducing.continuous_iff.mpr
  apply continuous_pi
  intro i
  change Continuous (fun x : Domain d => (blend v x).weights i)
  simp_rw [blend_weight]
  exact continuous_finset_sum _ (fun j _ => (StdSimplex.continuous_weights_apply ℝ j).mul continuous_const)

def affine (v : Vertices d) : C(Domain d,Domain d) := ⟨blend v,blend_continuous v⟩

theorem blend_vertex (v : Vertices d) (j : Vertex d) : blend v (.single j)=v j := by
  apply StdSimplex.ext
  ext i
  rw [blend_weight]
  simp [StdSimplex.single,Finsupp.single_apply]

theorem blend_identity (x : Domain d) : blend (fun i => .single i) x=x :=
  StdSimplex.iConvexComb_single x

/-- The composition law ensures that repeated subdivision means literal
composition of the corresponding continuous singular simplices. -/
theorem blend_comp (v w : Vertices d) (x : Domain d) :
    blend v (blend w x)=blend (fun j => blend v (w j)) x := by
  apply StdSimplex.ext
  ext k
  simp only [blend_weight,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

/-- The vertices of a barycentric cell are the barycenters of the
nonempty initial sets of one permutation. -/
def «prefix» (p : Equiv.Perm (Vertex d)) (j : Vertex d) : Finset (Vertex d) :=
  (Finset.Iic j).map p.toEmbedding

theorem first_mem_prefix (p : Equiv.Perm (Vertex d)) (j : Vertex d) : p 0∈«prefix» p j :=
  Finset.mem_map.mpr ⟨0,Finset.mem_Iic.mpr (Fin.zero_le _),rfl⟩

theorem prefix_nonempty (p : Equiv.Perm (Vertex d)) (j : Vertex d) : («prefix» p j).Nonempty :=
  ⟨p 0,first_mem_prefix p j⟩

def faceCenters (p : Equiv.Perm (Vertex d)) : Vertices d :=
  fun j => StdSimplex.subBarycenter («prefix» p j) (prefix_nonempty p j)

def child (v : Vertices d) (p : Equiv.Perm (Vertex d)) : Vertices d :=
  fun j => blend v (faceCenters p j)

def cell (v : Vertices d) : Word d → Vertices d
  | [] => v
  | p::ps => cell (child v p) ps

def standard : Vertices d := fun i => .single i

theorem cell_append (v : Vertices d) (p q : Word d) : cell v (p++q)=cell (cell v p) q := by
  induction p generalizing v with
  | nil => rfl
  | cons j js ih => exact ih (child v j)

theorem cell_chart (v : Vertices d) (p : Equiv.Perm (Vertex d)) :
    affine (child v p)=(affine v).comp (affine (faceCenters p)) := by
  apply ContinuousMap.ext
  intro x
  exact (blend_comp v (faceCenters p) x).symm

/-- The real coefficient of the vertex shared by all the initial faces. -/
def fraction (d : ℕ) : ℝ := ((d:ℝ)+1)⁻¹

def shrink (d : ℕ) : ℝ := 1-fraction d

theorem fraction_pos (d : ℕ) : 0<fraction d := by unfold fraction; positivity

theorem fraction_le_one (d : ℕ) : fraction d≤1 := by
  rw [fraction,inv_le_one₀ (by positivity : 0<(d:ℝ)+1)]
  exact le_add_of_nonneg_left (Nat.cast_nonneg d)

theorem shrink_nonneg (d : ℕ) : 0≤shrink d := sub_nonneg.mpr (fraction_le_one d)
theorem shrink_lt_one (d : ℕ) : shrink d<1 := sub_lt_self _ (fraction_pos d)

theorem center_weight (S : Finset (Vertex d)) (hS : S.Nonempty) {i : Vertex d} (hi : i∈S) :
    (StdSimplex.subBarycenter (K := ℝ) S hS).weights i=(S.card:ℝ)⁻¹ := by
  simp only [StdSimplex.weights_subBarycenter,Finsupp.coe_finsetSum,Finset.sum_apply,Finsupp.single_apply]
  simp [hi]

theorem center_common (p : Equiv.Perm (Vertex d)) (j : Vertex d) :
    fraction d≤(faceCenters p j).weights (p 0) := by
  have weight : (faceCenters p j).weights (p 0)=((«prefix» p j).card:ℝ)⁻¹ :=
    center_weight («prefix» p j) (prefix_nonempty p j) (first_mem_prefix p j)
  rw [weight]
  have hpos : 0<(«prefix» p j).card := Finset.card_pos.mpr ⟨_,first_mem_prefix p j⟩
  have hcard : («prefix» p j).card≤d+1 := by simpa only [Fintype.card_fin] using («prefix» p j).card_le_univ
  apply inv_anti₀ (by exact_mod_cast hpos)
  exact_mod_cast hcard

/-- Coordinate box for all named vertices of an affine simplex. -/
def Box (v : Vertices d) (lo : Vertex d → ℝ) (width : ℝ) : Prop :=
  ∀ j i,lo i≤(v j).weights i ∧ (v j).weights i≤lo i+width

theorem blend_box (v : Vertices d) (lo : Vertex d → ℝ) (width : ℝ) (h : Box v lo width)
    (x : Domain d) (i : Vertex d) :
    lo i≤(blend v x).weights i ∧ (blend v x).weights i≤lo i+width := by
  have hbound (a : ℝ) : (∑ j,x.weights j*a)=a := by rw [← Finset.sum_mul,x.total_of_fintype,one_mul]
  rw [blend_weight]
  exact ⟨(hbound (lo i)).symm.le.trans (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h j i).1 (x.weights_nonneg j)),
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j i).2 (x.weights_nonneg j)).trans (hbound _).le⟩

/-- Remove precisely the common share of an actual coordinate from a
probability vector. All remaining weights are nonnegative and sum
to the stated contraction factor. -/
theorem reserve_share (x : Domain d) (p : Vertex d) (hc : fraction d≤x.weights p)
    (u : Vertex d → ℝ) (lo hi : ℝ) (interval : ∀ i,lo≤u i ∧ u i≤hi) :
    fraction d*u p+shrink d*lo≤∑ i,x.weights i*u i ∧
      ∑ i,x.weights i*u i≤fraction d*u p+shrink d*hi := by
  let a := fun i : Vertex d => x.weights i-(if i=p then fraction d else 0)
  have ha (i) : 0≤a i := by
    by_cases he : i=p
    · simpa [a,he] using sub_nonneg.mpr hc
    · simpa [a,he] using x.weights_nonneg i
  have total : ∑ i,a i=shrink d := by
    simp [a,Finset.sum_sub_distrib,x.total_of_fintype,shrink]
  have recover : (∑ i,a i*u i)=(∑ i,x.weights i*u i)-fraction d*u p := by
    simp only [a,sub_mul,Finset.sum_sub_distrib]
    congr 1
    simp [ite_mul]
  have constant (s : ℝ) : (∑ i,a i*s)=shrink d*s := by rw [← Finset.sum_mul,total]
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (interval i).1 (ha i))
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (interval i).2 (ha i))
  rw [constant,recover] at lower
  rw [recover,constant] at upper
  constructor <;> linarith

theorem child_box (v : Vertices d) (lo : Vertex d → ℝ) (width : ℝ) (h : Box v lo width)
    (p : Equiv.Perm (Vertex d)) :
    Box (child v p) (fun i => fraction d*(v (p 0)).weights i+shrink d*lo i) (shrink d*width) := by
  intro j i
  have z := reserve_share (faceCenters p j) (p 0) (center_common p j)
    (fun j => (v j).weights i) (lo i) (lo i+width) (fun a => h a i)
  change _≤(blend v (faceCenters p j)).weights i ∧ (blend v (faceCenters p j)).weights i≤_
  rw [blend_weight]
  exact ⟨z.1,z.2.trans_eq (by ring)⟩

theorem iterated_box (v : Vertices d) (lo : Vertex d → ℝ) (width : ℝ) (h : Box v lo width)
    (ps : Word d) : ∃ b,Box (cell v ps) b (shrink d^ps.length*width) := by
  induction ps generalizing v lo width with
  | nil => exact ⟨lo,by simpa [cell] using h⟩
  | cons p ps ih =>
    obtain ⟨b,hb⟩ := ih _ _ _ (child_box v lo width h p)
    refine ⟨b,?_⟩
    simpa only [cell,List.length_cons,pow_succ,mul_assoc] using hb

theorem standard_box : Box (standard (d := d)) (fun _ => 0) 1 := by
  intro j i
  exact ⟨StdSimplex.weights_nonneg i,by
    simpa only [zero_add] using (StdSimplex.weights_apply_le_one (standard j) i)⟩

theorem cell_diameter (ps : Word d) (x y : Domain d) :
    dist (coordinates (blend (cell standard ps) x)) (coordinates (blend (cell standard ps) y))≤shrink d^ps.length := by
  obtain ⟨lo,hlo⟩ := iterated_box standard (fun _ => 0) 1 standard_box ps
  rw [mul_one] at hlo
  apply (dist_pi_le_iff (pow_nonneg (shrink_nonneg d) _)).mpr
  intro i
  have hx := blend_box _ _ _ hlo x i
  have hy := blend_box _ _ _ hlo y i
  rw [Real.dist_eq,abs_le]
  change -(shrink d^ps.length)≤_ ∧ _≤shrink d^ps.length
  dsimp [coordinates]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

/-- At a common sufficiently large depth all branches of a genuine
singular simplex land in individual members of the given open cover. -/
theorem small_singular_simplex {X : Type*} [TopologicalSpace X] {K : Type*}
    (σ : C(Domain d,X)) (U : K → Set X) (openU : ∀ k,IsOpen (U k))
    (cover : ∀ q : Domain d,∃ k,σ q∈U k) :
    ∃ N : ℕ,∀ ps : Word d,N≤ps.length →
      ∃ k,range (σ.comp (affine (cell standard ps)))⊆U k := by
  let enc := coordinates (d := d)
  have emb := coordinates_embedding (d := d)
  choose O hopen hO using fun k => emb.isInducing.isOpen_iff.mp ((openU k).preimage σ.continuous)
  have coverO : range enc⊆⋃ k,O k := by
    rintro _ ⟨q,rfl⟩
    obtain ⟨k,hk⟩ := cover q
    apply mem_iUnion.mpr
    refine ⟨k,?_⟩
    change q∈coordinates ⁻¹' O k
    rw [hO]
    exact hk
  obtain ⟨δ,hδ,sm⟩ := lebesgue_number_lemma_of_metric (isCompact_range emb.continuous) hopen coverO
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hδ (shrink_lt_one d)
  refine ⟨N,?_⟩
  intro ps hn
  let y := blend (cell standard ps) (.single 0)
  obtain ⟨k,hk⟩ := sm (enc y) ⟨y,rfl⟩
  refine ⟨k,?_⟩
  rintro _ ⟨q,rfl⟩
  change blend (cell standard ps) q∈σ ⁻¹' U k
  rw [← hO k]
  apply hk
  apply lt_of_le_of_lt (cell_diameter ps q (.single 0))
  exact (pow_le_pow_of_le_one (shrink_nonneg d) (shrink_lt_one d).le hn).trans_lt hN

/-- The depth also works for all simplices in the actual finite support
of a chain. The member of the cover may depend on the simplex and
the branch. -/
theorem small_finite_singular_family {X : Type*} [TopologicalSpace X] {K J : Type*}
    (σ : J → C(Domain d,X)) (s : Finset J) (U : K → Set X) (openU : ∀ k,IsOpen (U k))
    (cover : ∀ j∈s,∀ q : Domain d,∃ k,σ j q∈U k) :
    ∃ N : ℕ,∀ j∈s,∀ ps : Word d,N≤ps.length → ∃ k,range ((σ j).comp (affine (cell standard ps)))⊆U k := by
  choose depth hdepth using fun j : s => small_singular_simplex (σ j.val) U openU (cover j.val j.property)
  let N := Finset.univ.sup depth
  refine ⟨N,?_⟩
  intro j hj ps hn
  have bound : depth ⟨j,hj⟩≤N := Finset.le_sup (Finset.mem_univ _)
  exact hdepth ⟨j,hj⟩ ps (bound.trans hn)

open CategoryTheory Opposite
open scoped Simplicial

/-- The descendant of an actual singular simplex, as an actual simplex
of the singular simplicial set, with the same topological target. -/
def descendant (X : TopCat) (σ : (TopCat.toSSet.obj X).obj (op ⦋d⦌)) (ps : Word d) :
    (TopCat.toSSet.obj X).obj (op ⦋d⦌) :=
  (TopCat.toSSetObjEquiv X _).symm ((TopCat.toSSetObjEquiv X _ σ).comp (affine (cell standard ps)))

theorem descendant_map (X : TopCat) (σ : (TopCat.toSSet.obj X).obj (op ⦋d⦌)) (ps : Word d) :
    TopCat.toSSetObjEquiv X _ (descendant X σ ps)=
      (TopCat.toSSetObjEquiv X _ σ).comp (affine (cell standard ps)) :=
  (TopCat.toSSetObjEquiv X _).apply_symm_apply _

/-- A finite support in the genuine singular complex can be refined
at one depth for the whole support. -/
theorem small_singular_support (X : TopCat) (s : Finset ((TopCat.toSSet.obj X).obj (op ⦋d⦌)))
    {K : Type*} (U : K → Set X) (hU : ∀ i,IsOpen (U i)) (cover : ∀ x : X,∃ i,x∈U i) :
    ∃ N : ℕ,∀ σ∈s,∀ ps : Word d,N≤ps.length →
      ∃ i,range (TopCat.toSSetObjEquiv X _ (descendant X σ ps))⊆U i := by
  simpa only [descendant_map] using small_finite_singular_family
    (fun σ => TopCat.toSSetObjEquiv X (op ⦋d⦌) σ) s U hU (fun _ _ t => cover _)

#print axioms blend_comp
#print axioms center_common
#print axioms child_box
#print axioms cell_diameter
#print axioms small_finite_singular_family

end CriticalEmbedding.Coefficients.SingularSubdivision
