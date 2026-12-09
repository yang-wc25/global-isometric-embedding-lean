import CriticalEmbedding.Coefficients.IncidenceOrientationSystem
import CriticalEmbedding.Coefficients.ProjectiveEquatorialIncidence
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Matrix

/-!
# The marked determinant system along the equatorial deformation

The equation fiber is the dual of the recorded left line with values
in the dual of the actual held kernel. The projective tangent consists
of linear maps from that line to its quotient in the normal space.
Both depend only on the mark. The deformation therefore has constant
coefficient fibers and constant projected paths, with integral
transport equal to the identity even in a twisted system.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.IncidenceOrientation

open Set Module
open scoped Classical

/-- The determinant sign is constant on any connected family of
invertible transition matrices, even when the value is negative. -/
theorem sign_constant {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → ℝ) (hf : Continuous f) (nz : ∀ x,f x≠0) (x y : X) :
    sign (f x)=sign (f y) := by
  have allneg (a b : X) (ha : f a<0) : f b<0 := by
    by_contra h
    obtain ⟨t,ht⟩ := intermediate_value_univ a b hf (show (0:ℝ)∈Icc (f a) (f b) from ⟨ha.le,le_of_not_gt h⟩)
    exact nz t ht
  by_cases h : f x<0
  · simp [sign,h,allneg x y h]
  · have k : ¬f y<0 := fun hy => h (allneg y x hy)
    simp [sign,h,k]

theorem basisSign_constant {X D κ : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [Fintype κ] [AddCommGroup D] [Module ℝ D] (a b : X → Basis κ ℝ D)
    (h : Continuous fun x => (a x).toMatrix (b x)) (x y : X) :
    basisSign (a x) (b x)=basisSign (a y) (b y) := by
  apply sign_constant (fun t => (a t).det (b t))
  · simpa only [Basis.det_apply] using h.matrix_det
  · exact fun t => ((a t).isUnit_det (b t)).ne_zero

end CriticalEmbedding.Coefficients.IncidenceOrientation

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function CategoryTheory Stress AngularPolynomial Incidence.OldRows Incidence.FundedGraph
  IncidenceOrientation
open scoped Classical BigOperators InnerProductSpace Topology

variable {n : ℕ} {E V J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype J]
variable (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
  (kernel : Torus (n/20) → Submodule ℝ V) (row : Torus (n/20) → OldLine n → V →L[ℝ] ℝ)
  (c : J → Frequency (n/20) →₀ ℂ) (radius : OldLine n → ℝ)

local notation "Mk" => ProjectiveMark (E := E) A
local notation "Inc" => NonpolarIncidence (E := E) A kernel row c radius
local notation "Little" => {x : Inc // Small A kernel row c radius x}
local notation "Coeffs" => (OldLine n → EnergyColumnSpace E)
local notation "Polys" => (J → V →L[ℝ] E)

/-- The original unoriented line, recovered from the actual orthogonal
projection in the compact projective-mark record. -/
abbrev markLine (k : Mk) : Submodule ℝ E := k.val.2.1.toLinearMap.range

theorem markLine_record (θ : Torus (n/20)) (l : UnitLeft E) :
    markLine A (markOf A θ l)=Submodule.span ℝ {(l:E)} := lineMap_range _ (left_ne_zero l)

/-- The intrinsic marked tangent of the angle times the projective
normal space, using Hom(L,E/L) at the recorded line. -/
abbrev tangentFiber (k : Mk) :=
  (Fin (n/20) → ℝ) × (markLine A k →ₗ[ℝ] (E ⧸ markLine A k))

/-- The actual equation fiber Hom(L,W*) at the nominated angle. -/
abbrev equationFiber (k : Mk) :=
  markLine A k →ₗ[ℝ] Module.Dual ℝ (kernel k.val.1)

/-- The original coefficient and polynomial expression as an operator
in its held-stress argument. -/
def sectionOperator (k : Mk) (a : Coeffs) (u : Polys) : V →L[ℝ] E :=
  (∑ i,(row k.val.1 i).smulRight
    (energyColumnOperator (a i) (integerEnergyValue A k.val.1 i)))+
      angularPolynomialValue c u k.val.1

@[simp] theorem sectionOperator_apply (k : Mk) (a : Coeffs) (u : Polys) (Q : V) :
    sectionOperator A row c k a u Q=sectionValue A row c k.val.1 a u Q := by
  simp only [sectionOperator,sectionValue,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]

/-- The marked equation in the genuine determinant-system fiber. Its
arguments range over all representatives of the left line and all
vectors in the held kernel at the same angle. -/
def intrinsicEquation (k : Mk) (a : Coeffs) (u : Polys) : equationFiber A kernel k where
  toFun l :=
    { toFun := fun Q => inner ℝ (l:E) (sectionOperator A row c k a u (Q:V))
      map_add' := by intro Q R; simp only [Submodule.coe_add,map_add,inner_add_right]
      map_smul' := by intro t Q; simp only [Submodule.coe_smul_of_tower,map_smul,real_inner_smul_right,smul_eq_mul,RingHom.id_apply] }
  map_add' := by intro l m; ext Q; exact inner_add_left _ _ _
  map_smul' := by intro t l; ext Q; exact real_inner_smul_left _ _ _

theorem intrinsicEquation_apply (k : Mk) (a : Coeffs) (u : Polys)
    (l : markLine A k) (Q : kernel k.val.1) :
    intrinsicEquation A kernel row c k a u l Q=inner ℝ (l:E) (sectionValue A row c k.val.1 a u (Q:V)) := by
  change inner ℝ _ (sectionOperator A row c k a u _)=_
  rw [sectionOperator_apply]

/-- The intrinsic equation vanishes exactly on the original marked
incidence, including at parameters without a chosen continuous unit
left representative. -/
theorem intrinsicEquation_zero_iff (k : Mk) (a : Coeffs) (u : Polys) :
    intrinsicEquation A kernel row c k a u=0 ↔
    ∀ Q∈kernel k.val.1,k.val.2.1 (sectionValue A row c k.val.1 a u Q)=0 := by
  obtain ⟨⟨θ,l⟩,hk⟩ := k.property
  have eq : k=markOf A θ l := Subtype.ext hk.symm
  subst k
  have hl : (l:E)∈markLine A (markOf A θ l) := by
    rw [markLine_record]
    exact Submodule.mem_span_singleton_self _
  constructor
  · intro hz Q hQ
    apply (root_lift_iff A row c θ l a u Q).2
    let left : markLine A (markOf A θ l) := ⟨l,hl⟩
    let q : kernel (markOf A θ l).val.1 := ⟨Q,hQ⟩
    have zero : intrinsicEquation A kernel row c (markOf A θ l) a u left q=0 := calc
      _ = (0 : equationFiber A kernel (markOf A θ l)) left q :=
        congrArg (fun F : equationFiber A kernel (markOf A θ l) => F left q) hz
      _ = 0 := rfl
    exact (intrinsicEquation_apply A kernel row c (markOf A θ l) a u left q).symm.trans zero
  · intro hz
    apply LinearMap.ext
    intro m
    apply LinearMap.ext
    intro Q
    have hm : (m:E)∈Submodule.span ℝ {(l:E)} := by rw [← markLine_record A θ l]; exact m.property
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hm
    have h := (root_lift_iff A row c θ l a u Q.val).1 (hz Q.val Q.property)
    rw [intrinsicEquation_apply]
    change inner ℝ (m:E) (sectionValue A row c θ a u (Q:V)) = 0
    rw [← ht,real_inner_smul_left,h,mul_zero]

/-- Integral orientation coefficients of det D tensor the dual of
det TB, expressed directly in the intrinsic fibers. -/
abbrev markOrientation (ι κ : Type*) [Fintype ι] [Fintype κ] (k : Mk) :=
  RelativeLattice ι κ (tangentFiber A k) (equationFiber A kernel k)

/-- Every determinant frame transition of the incidence is taken over
this map, which is the same on the small slice. -/
def markProjection : C(Inc,Mk) :=
  ⟨fun x => x.val.1,continuous_fst.comp continuous_subtype_val⟩

def smallProjection : C(Little,Mk) :=
  (markProjection A kernel row c radius).comp ⟨Subtype.val,continuous_subtype_val⟩

/-- The actual common retraction fixes the intrinsic orientation group
pointwise, including its sign in each individual pair of frames. -/
def orbitCoefficient (ι κ : Type*) [Fintype ι] [Fintype κ]
    (x : Inc) (τ : unitInterval) :
    markOrientation A kernel ι κ x.val.1 ≃+
      markOrientation A kernel ι κ (homotopy A kernel row c radius τ x).val.1 :=
  AddEquiv.refl _

theorem orbitCoefficient_frame (ι κ : Type*) [Fintype ι] [Fintype κ]
    (x : Inc) (τ : unitInterval) (f : markOrientation A kernel ι κ x.val.1) (b) :
    (orbitCoefficient A kernel row c radius ι κ x τ f).val b=f.val b := rfl

/-- The time path from the common equator to the given root. -/
def orbitPath (x : Inc) : Path (homotopy A kernel row c radius 0 x) x where
  toFun := fun t => homotopy A kernel row c radius t x
  continuous_toFun := (continuous_homotopy A kernel row c radius).comp (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := homotopy_one A kernel row c radius x

theorem mark_orbitPath (x : Inc) :
    (orbitPath A kernel row c radius x).map (markProjection A kernel row c radius).continuous=
      Path.refl x.val.1 := by
  apply Path.ext
  funext t
  exact homotopy_over_mark A kernel row c radius t x

/-- In the fundamental groupoid the whole projected deformation path is
the identity arrow at the actual mark. No global orientability of the
mark or of the incidence is required. -/
theorem orbit_map_id (x : Inc) :
    (FundamentalGroupoid.map (markProjection A kernel row c radius)).map
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (orbitPath A kernel row c radius x)))=
      𝟙 (FundamentalGroupoid.mk x.val.1) := by
  change Path.Homotopic.Quotient.mk ((orbitPath A kernel row c radius x).map
    (markProjection A kernel row c radius).continuous)=Path.Homotopic.Quotient.mk (Path.refl x.val.1)
  exact congrArg (fun p : Path x.val.1 x.val.1 => Path.Homotopic.Quotient.mk p)
    (mark_orbitPath A kernel row c radius x)

/-- Parallel transport of any system on the mark, in particular an
integral orientation system, is the identity along the actual orbit. -/
theorem orbit_local_transport {C : Type*} [Category C] (L : FundamentalGroupoid Mk ⥤ C)
    (x : Inc) :
    ((FundamentalGroupoid.map (markProjection A kernel row c radius)) ⋙ L).map
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (orbitPath A kernel row c radius x)))=
      𝟙 (L.obj (FundamentalGroupoid.mk x.val.1)) := by
  let pt : FundamentalGroupoid Mk := FundamentalGroupoid.mk x.val.1
  have hid := orbit_map_id A kernel row c radius x
  exact (congrArg (fun p : pt ⟶ pt => L.map p) hid).trans (L.map_id pt)

/-- Equality of pullbacks includes every path in the incidence, not
just the vertical paths or the objectwise identification. -/
theorem same_pullback_at_time {C : Type*} [Category C] (L : FundamentalGroupoid Mk ⥤ C)
    (τ : unitInterval) :
    let h : C(Inc,Inc) := ⟨homotopy A kernel row c radius τ,
      (continuous_homotopy A kernel row c radius).comp (continuous_const.prodMk continuous_id)⟩
    (FundamentalGroupoid.map h ⋙ FundamentalGroupoid.map (markProjection A kernel row c radius)) ⋙ L=
      FundamentalGroupoid.map (markProjection A kernel row c radius) ⋙ L := by
  intro h
  rw [← FundamentalGroupoid.map_comp]
  have fixed : (markProjection A kernel row c radius).comp h=markProjection A kernel row c radius :=
    ContinuousMap.ext fun x => homotopy_over_mark A kernel row c radius τ x
  rw [fixed]

/-- Both maps of the homotopy equivalence commute with the actual
projection to the mark. -/
theorem small_equivalence_over_mark :
    let e := small_inclusion_equiv (E := E) A kernel row c radius
    (markProjection A kernel row c radius).comp e.toFun=smallProjection A kernel row c radius ∧
    (smallProjection A kernel row c radius).comp e.invFun=markProjection A kernel row c radius := by
  intro e
  exact ⟨rfl,ContinuousMap.ext fun _ => rfl⟩

#print axioms intrinsicEquation_zero_iff
#print axioms orbitCoefficient_frame
#print axioms orbit_local_transport
#print axioms same_pullback_at_time
#print axioms small_equivalence_over_mark

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

