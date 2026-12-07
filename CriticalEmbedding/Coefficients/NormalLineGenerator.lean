import CriticalEmbedding.Coefficients.RelativeExcisionNaturality
import CriticalEmbedding.Coefficients.NormalDiskExcision
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
# The oriented integral generator of a real normal line

For a relative one-cycle in the real line, count the total signed
boundary in the positive component of the punctured line. The edge
from -1 to 1 has count one. A zero count gives an explicit filling
of its boundary in the puncture by straight edges to the two base
points. The residual absolute cycle bounds by contraction of the
ambient real line. Thus this integer gives the full original relative
homology, including the effect of reversing the line.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalLineGenerator

open CategoryTheory CategoryTheory.Limits Function Set Convexity
open SingularSubdivision SingularSubdivision.Realization SingularSubdivision.SmallChains
open SingularChainComparison TwoOpenExcision SupportedRelativeHomology RelativeExcision LocalRelativeHomology
open scoped Simplicial Classical BigOperators

abbrev Line := TopCat.of ℝ
abbrev Removed : Set Line := {x | x≠0}

def atPoint (x : ℝ) : Simplex Line 0 :=
  (TopCat.toSSetObjEquiv Line _).symm (ContinuousMap.const (Domain 0) x)

def value (σ : Simplex Line 0) : ℝ := TopCat.toSSetObjEquiv Line _ σ (.single 0)

@[simp] theorem value_atPoint (x : ℝ) : value (atPoint x)=x := by simp [value,atPoint]

theorem atPoint_value (σ : Simplex Line 0) : atPoint (value σ)=σ := by
  apply (TopCat.toSSetObjEquiv Line _).injective
  rw [atPoint,Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro y
  exact congrArg (TopCat.toSSetObjEquiv Line _ σ) (Subsingleton.elim _ y)

def sample (σ : Simplex Line 1) (j : Vertex 1) : ℝ := TopCat.toSSetObjEquiv Line _ σ (.single j)

theorem face_right (σ : Simplex Line 1) : (TopCat.toSSet.obj Line).δ (0 : Fin 2) σ=atPoint (sample σ 1) := by
  rw [← atPoint_value ((TopCat.toSSet.obj Line).δ _ σ)]
  apply congrArg atPoint
  unfold value
  rw [singular_coface,StdSimplex.map_single]
  rfl

theorem face_left (σ : Simplex Line 1) : (TopCat.toSSet.obj Line).δ (1 : Fin 2) σ=atPoint (sample σ 0) := by
  rw [← atPoint_value ((TopCat.toSSet.obj Line).δ _ σ)]
  apply congrArg atPoint
  unfold value
  rw [singular_coface,StdSimplex.map_single]
  rfl

theorem boundary_edge (σ : Simplex Line 1) : differential Line 0 (atom σ)=
    atom (atPoint (sample σ 1))-atom (atPoint (sample σ 0)) := by
  rw [differential_atom,Fin.sum_univ_two,face_right,face_left]
  simp [sub_eq_add_neg]

def edge (a b : ℝ) : Simplex Line 1 :=
  (TopCat.toSSetObjEquiv Line _).symm ⟨fun t =>
    (1-t.weights (1 : Fin 2))*a+t.weights (1 : Fin 2)*b,
    ((continuous_const.sub (StdSimplex.continuous_weights_apply ℝ (1 : Fin 2))).mul continuous_const).add
      ((StdSimplex.continuous_weights_apply ℝ (1 : Fin 2)).mul continuous_const)⟩

theorem edge_apply (a b : ℝ) (t : Domain 1) :
    TopCat.toSSetObjEquiv Line _ (edge a b) t=(1-t.weights 1)*a+t.weights 1*b := by
  simp [edge]

@[simp] theorem sample_edge_zero (a b : ℝ) : sample (edge a b) 0=a := by
  unfold sample
  rw [edge_apply]
  norm_num [StdSimplex.single,Finsupp.single_apply]

@[simp] theorem sample_edge_one (a b : ℝ) : sample (edge a b) 1=b := by
  unfold sample
  rw [edge_apply]
  norm_num [StdSimplex.single,Finsupp.single_apply]

def mass : SingularChain Line 0 →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun _ => 1)

def plus : SingularChain Line 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun σ => if 0 < value σ then 1 else 0)

@[simp] theorem mass_atom (σ : Simplex Line 0) : mass (atom σ)=1 := by simp [mass,atom]

@[simp] theorem plus_atom (σ : Simplex Line 0) : plus (atom σ)=(if 0 < value σ then 1 else 0) := by
  simp [plus,atom]

theorem mass_boundary (c : SingularChain Line 1) : mass (differential Line 0 c)=0 :=
  on_atoms (mass.comp (differential Line 0)) 0 (fun σ => by simp [boundary_edge]) c

theorem same_side (σ : Simplex Line 1) (h : range (TopCat.toSSetObjEquiv Line _ σ)⊆Removed)
    (i j : Vertex 1) : 0 < sample σ i ↔ 0 < sample σ j := by
  have connected := isPreconnected_range (TopCat.toSSetObjEquiv Line _ σ).continuous
  have mem (i : Vertex 1) : sample σ i∈range (TopCat.toSSetObjEquiv Line _ σ) := ⟨.single i,rfl⟩
  have go (i j : Vertex 1) (hi : 0 < sample σ i) : 0 < sample σ j := by
    by_contra hj
    have hz : (0:ℝ)∈range (TopCat.toSSetObjEquiv Line _ σ) :=
      connected.Icc_subset (mem j) (mem i) ⟨le_of_not_gt hj,hi.le⟩
    exact h hz rfl
  exact ⟨go i j,go j i⟩

/-- A chain wholly in the puncture makes zero contribution, because
each edge has both endpoints in the same component. -/
theorem plus_punctured_boundary (c : SingularChain Line 1) (hc : c∈inside Line Removed 1) :
    plus (differential Line 0 c)=0 := by
  let L := plus.comp (differential Line 0)
  have H : inside Line Removed 1≤L.ker := by
    rw [inside,Finsupp.supported_eq_span_single,Submodule.span_le]
    rintro _ ⟨σ,hσ,rfl⟩
    change plus (differential Line 0 (atom σ))=0
    rw [boundary_edge,map_sub,plus_atom,plus_atom,value_atPoint,value_atPoint]
    have side := same_side σ hσ 1 0
    by_cases h : 0 < sample σ 0
    · simp only [if_pos h,if_pos (side.mpr h),sub_self]
    · simp only [if_neg h,if_neg (fun z => h (side.mp z)),sub_self]
  exact H hc

def base (x : ℝ) : ℝ := if 0 < x then 1 else -1

def fan : SingularChain Line 0 →ₗ[ℤ] SingularChain Line 1 :=
  Finsupp.linearCombination ℤ (fun σ => atom (edge (base (value σ)) (value σ)))

theorem fan_atom (σ : Simplex Line 0) : fan (atom σ)=atom (edge (base (value σ)) (value σ)) := by simp [fan,atom]

theorem fan_inside (c : SingularChain Line 0) (hc : c∈inside Line Removed 0) :
    fan c∈inside Line Removed 1 := by
  let S : Set (Simplex Line 0) := fun σ => range (TopCat.toSSetObjEquiv Line _ σ)⊆Removed
  refine map_supported S (inside Line Removed 1) fan ?_ c hc
  intro σ hσ
  change fan (atom σ)∈_
  rw [fan_atom]
  apply Finsupp.single_mem_supported ℤ 1
  rintro _ ⟨t,rfl⟩
  change TopCat.toSSetObjEquiv Line _ (edge (base (value σ)) (value σ)) t≠0
  rw [edge_apply]
  have nz : value σ≠0 := hσ ⟨.single 0,rfl⟩
  have ht : 0≤t.weights 1 := t.weights_nonneg _
  have hu : t.weights 1≤1 := t.weights_apply_le_one _
  by_cases e : t.weights 1=1
  · simpa [e] using nz
  have low := sub_pos.mpr (lt_of_le_of_ne hu e)
  rcases lt_or_gt_of_ne nz with hx|hx
  · rw [base,if_neg (not_lt_of_gt hx)]
    have hb := mul_nonpos_of_nonneg_of_nonpos ht hx.le
    linarith
  · rw [base,if_pos hx]
    have hb := mul_nonneg ht hx.le
    linarith

def toBase : SingularChain Line 0 →ₗ[ℤ] SingularChain Line 0 :=
  (plus.smulRight (atom (atPoint 1)))+((mass-plus).smulRight (atom (atPoint (-1))))

theorem boundary_fan (c : SingularChain Line 0) : differential Line 0 (fan c)=c-toBase c := by
  refine on_atoms ((differential Line 0).comp fan) (LinearMap.id-toBase) ?_ c
  intro σ
  change differential Line 0 (fan (atom σ))=atom σ-toBase (atom σ)
  rw [fan_atom,boundary_edge,sample_edge_zero,sample_edge_one,atPoint_value]
  by_cases h : 0 < value σ <;> simp [toBase,base,h]

/-- A cycle in the original absolute line bounds, by contraction of
the original singular complex and the natural coproduct coordinate
isomorphism. -/
theorem absolute_filling (c : SingularChain Line 1) (hc : differential Line 0 c=0) :
    ∃ b : SingularChain Line 2,differential Line 1 b=c := by
  let K := complex Line
  let e := (HomologicalComplex.homologyFunctor IntMod _ 1).mapIso (chainIso Line)
  have zero : IsZero (K.homology 1) := IsZero.of_iso (isZero_vector_homology ℝ IntObject 0) e
  have he := (K.exactAt_iff_isZero_homology 1).mpr zero
  have s := (K.exactAt_iff' 2 1 0 (ChainComplex.prev ℕ 1) (ChainComplex.next_nat_succ 0)).mp he
  have h : (K.sc' 2 1 0).g c=0 := by
    change (complex Line).d 1 0 c=0
    rw [complex_d]
    exact hc
  obtain ⟨b,hb⟩ := ((K.sc' 2 1 0).moduleCat_exact_iff.mp s) c h
  refine ⟨b,?_⟩
  change (complex Line).d 2 1 b=c at hb
  rwa [complex_d] at hb

def reading : cycles Line univ Removed 1 →ₗ[ℤ] ℤ :=
  (plus.comp (differential Line 0)).comp (cycles Line univ Removed 1).subtype

theorem reading_kernel (c : cycles Line univ Removed 1) :
    reading c=0 ↔ c∈cycleBoundaries Line univ Removed 1 := by
  constructor
  · intro h
    let z := differential Line 0 c.val
    have hz : z∈inside Line Removed 0 := c.property.2
    have plusZero : plus z=0 := h
    have massZero : mass z=0 := mass_boundary c.val
    have baseZero : toBase z=0 := by simp [toBase,plusZero,massZero]
    have hfan : differential Line 0 (fan z)=z := by rw [boundary_fan,baseZero,sub_zero]
    have cycle : differential Line 0 (c.val-fan z)=0 := by rw [map_sub,hfan]; exact sub_self _
    obtain ⟨b,hb⟩ := absolute_filling _ cycle
    exact (mem_boundaries univ Removed _).mpr ⟨b,in_univ _ _ _,fan z,fan_inside z hz,by rw [hb]; abel⟩
  · intro h
    obtain ⟨b,_,v,hv,hb⟩ := (mem_boundaries univ Removed c.val).mp h
    change plus (differential Line 0 c.val)=0
    rw [← hb,map_add,differential_squared,zero_add,plus_punctured_boundary v hv]

def degree : Group Line univ Removed 1 →ₗ[ℤ] ℤ :=
  (cycleBoundaries Line univ Removed 1).liftQ reading (fun c hc => (reading_kernel c).mpr hc)

def generatorCycle : cycles Line univ Removed 1 := by
  let c := atom (edge (-1) 1)
  refine ⟨c,in_univ Line 1 c,?_⟩
  change differential Line 0 (atom (edge (-1) 1))∈inside Line Removed 0
  rw [boundary_edge,sample_edge_zero,sample_edge_one]
  apply (inside Line Removed 0).sub_mem <;> apply Finsupp.single_mem_supported ℤ 1
  · rintro _ ⟨t,rfl⟩
    change TopCat.toSSetObjEquiv Line _ (atPoint 1) t≠0
    simp [atPoint]
  · rintro _ ⟨t,rfl⟩
    change TopCat.toSSetObjEquiv Line _ (atPoint (-1)) t≠0
    simp [atPoint]

def generator := (cycleBoundaries Line univ Removed 1).mkQ generatorCycle

@[simp] theorem degree_generator : degree generator=1 := by
  change plus (differential Line 0 (atom (edge (-1) 1)))=1
  rw [boundary_edge,sample_edge_zero,sample_edge_one,map_sub,plus_atom,plus_atom,value_atPoint,value_atPoint]
  norm_num

def degreeEquiv : Group Line univ Removed 1 ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofBijective degree ⟨by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro q hq
    obtain ⟨c,rfl⟩ := (cycleBoundaries Line univ Removed 1).mkQ_surjective q
    exact (Submodule.mem_bot ℤ).mpr ((Submodule.Quotient.mk_eq_zero _).mpr ((reading_kernel c).mp hq)),
    fun z => ⟨z • generator,by rw [map_smul,degree_generator] <;> simp⟩⟩

def dilation (a : ℝ) : Line ⟶ Line := TopCat.ofHom ⟨fun x => a*x,continuous_const.mul continuous_id⟩

theorem post_dilation (a : ℝ) (σ : Simplex Line 0) :
    value (SignedSingular.post (dilation a) σ)=a*value σ := by
  unfold value
  rw [SignedSingular.post_map]
  rfl

/-- Positive scaling fixes the component count. Negative scaling
exchanges the two components, including the full multiplicities of
each endpoint in the original singular boundary. -/
theorem scaled_plus (a : ℝ) (ha : a≠0) (z : SingularChain Line 0) (hz : z∈inside Line Removed 0) :
    plus (SignedSingular.push (dilation a) 0 z)=if 0 < a then plus z else mass z-plus z := by
  let T := if 0 < a then plus else mass-plus
  let L := plus.comp (SignedSingular.push (dilation a) 0)-T
  have H : inside Line Removed 0≤L.ker := by
    rw [inside,Finsupp.supported_eq_span_single,Submodule.span_le]
    rintro _ ⟨σ,hσ,rfl⟩
    have nx : value σ≠0 := hσ ⟨.single 0,rfl⟩
    change plus (SignedSingular.push (dilation a) 0 (atom σ))-T (atom σ)=0
    rw [SignedSingular.push_atom,plus_atom,post_dilation]
    rcases lt_or_gt_of_ne ha with na|pa <;> rcases lt_or_gt_of_ne nx with nx|px
    · simp [T,not_lt_of_ge na.le,not_lt_of_ge nx.le,mul_pos_of_neg_of_neg na nx]
    · simp [T,not_lt_of_ge na.le,px,not_lt_of_ge (mul_neg_of_neg_of_pos na px).le]
    · simp [T,pa,not_lt_of_ge nx.le,not_lt_of_ge (mul_neg_of_pos_of_neg pa nx).le]
    · simp [T,pa,px,mul_pos pa px]
  have E : plus (SignedSingular.push (dilation a) 0 z)-T z=0 := H hz
  rw [sub_eq_zero] at E
  rcases lt_or_gt_of_ne ha with na|pa
  · simpa [T,not_lt_of_ge na.le] using E
  · simpa [T,pa] using E

/-- The sign on an oriented normal-line cycle agrees with the integral
generator, before one passes to the quotient by boundaries. -/
theorem signed_reading (a : ℝ) (ha : a≠0) (c : cycles Line univ Removed 1) :
    plus (differential Line 0 (SignedSingular.push (dilation a) 1 c.val))=
      IncidenceOrientation.sign a*reading c := by
  have inRemoved : differential Line 0 c.val∈inside Line Removed 0 := c.property.2
  rw [← SignedSingular.push_differential,scaled_plus a ha (differential Line 0 c.val) inRemoved,mass_boundary]
  change (if 0 < a then reading c else 0-reading c)=IncidenceOrientation.sign a*reading c
  rcases lt_or_gt_of_ne ha with na|pa
  · simp [IncidenceOrientation.sign,na,not_lt_of_ge na.le]
  · simp [IncidenceOrientation.sign,pa,not_lt_of_ge pa.le]

theorem reflection_generator :
    plus (differential Line 0 (SignedSingular.push (dilation (-1)) 1 generatorCycle.val))= -1 := by
  rw [signed_reading _ (by norm_num)]
  have h : reading generatorCycle=1 := degree_generator
  simp [IncidenceOrientation.sign,h]

def normalLineIntegral : (integral 1).obj (normalPair ℝ) ≅ IntObject :=
  ((integral 1).mapIso (univPairIso Removed)).symm ≪≫ nativeClassIso (subset_univ Removed) 1 ≪≫ degreeEquiv.toModuleIso

def diskLineIntegral (r : ℝ) (hr : 0 < r) : (integral 1).obj (diskPair ℝ r) ≅ IntObject :=
  diskInclusionIso ℝ r hr IntObject 1 ≪≫ normalLineIntegral

#print axioms reading_kernel
#print axioms degree_generator
#print axioms signed_reading
#print axioms reflection_generator
#print axioms normalLineIntegral
#print axioms diskLineIntegral

end CriticalEmbedding.Coefficients.NormalLineGenerator
