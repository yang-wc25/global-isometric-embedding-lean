import CriticalEmbedding.Coefficients.GeneratedOrientationFrames
import CriticalEmbedding.Coefficients.NativeOrientationComparison

/-!
# Tangent determinant frames on the entire projective mark

An ambient endomorphism restricts to a map from the recorded line to
its actual quotient. Every tangent vector is obtained this way. The
same original projection reads the corresponding endomorphism as
`(1-P) A P`, which depends continuously on the mark, including marks
of exceptional and non-simple zeros.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function Module GeneratedOrientationFrames
open scoped Classical Topology

variable {n h : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (A : Matrix (Incidence.FundedGraph.OldLine n) (Fin (n/20)) ℤ)
local notation "Mk" => ProjectiveMark (E := E) A
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Line" => markLine (E := E) A

def markProjector (k : Mk) : E →L[ℝ] E := k.val.2.1

theorem markProjector_continuous : Continuous (markProjector (E := E) A) :=
  continuous_fst.comp (continuous_snd.comp continuous_subtype_val)

theorem markProjector_idempotent (k : Mk) (v : E) : markProjector A k (markProjector A k v)=markProjector A k v := by
  obtain ⟨⟨θ,l⟩,he⟩ := k.property
  have eq : k=markOf A θ l := Subtype.ext he.symm
  subst k
  exact lineMap_idem (l:E) v (left_ne_zero l)

def projectedLine (k : Mk) : E →ₗ[ℝ] Line k :=
  (markProjector A k).toLinearMap.rangeRestrict

theorem projectedLine_surj (k : Mk) : Surjective (projectedLine A k) := by
  intro v
  obtain ⟨u,hu⟩ := v.property
  exact ⟨u,Subtype.ext hu⟩

theorem projectedLine_fix (k : Mk) (l : Line k) : projectedLine A k l.val=l := by
  obtain ⟨v,hv⟩ := l.property
  apply Subtype.ext
  change markProjector A k l.val=l.val
  change markProjector A k v=l.val at hv
  rw [← hv,markProjector_idempotent]

def quotientLift (k : Mk) : (E ⧸ Line k) →ₗ[ℝ] E :=
  (Line k).liftQ (LinearMap.id-(markProjector A k).toLinearMap) (by
    rintro v hv
    change v-markProjector A k v=0
    exact sub_eq_zero.mpr (congrArg Subtype.val (projectedLine_fix A k ⟨v,hv⟩)).symm)

theorem quotientLift_mk (k : Mk) (v : E) : quotientLift A k ((Line k).mkQ v)=v-markProjector A k v := rfl

theorem quotientLift_right (k : Mk) (u : E ⧸ Line k) : (Line k).mkQ (quotientLift A k u)=u := by
  obtain ⟨v,rfl⟩ := (Line k).mkQ_surjective u
  rw [quotientLift_mk,map_sub]
  have zero : (Line k).mkQ (markProjector A k v)=0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,rfl⟩
  rw [zero,sub_zero]

def tangentSection (k : Mk) (v : Ang×(E →L[ℝ] E)) : tangentFiber A k :=
  (v.1,(Line k).mkQ.comp (v.2.toLinearMap.comp (Line k).subtype))

theorem tangentSection_surj (k : Mk) : Surjective (tangentSection A k) := by
  rintro ⟨v,T⟩
  let L := (quotientLift A k).comp (T.comp (projectedLine A k))
  refine ⟨(v,L.toContinuousLinearMap),Prod.ext rfl ?_⟩
  apply LinearMap.ext
  intro l
  change (Line k).mkQ (quotientLift A k (T (projectedLine A k l.val)))=T l
  rw [projectedLine_fix,quotientLift_right]

variable (b : Basis (Fin h) ℝ E)

def tangentProbe (k : Mk) : tangentFiber A k →ₗ[ℝ] (Ang×(Fin h → Fin h → ℝ)) where
  toFun v := (v.1,fun i j => b.repr (quotientLift A k (v.2 (projectedLine A k (b i)))) j)
  map_add' u v := by ext <;> simp [map_add]
  map_smul' r v := by ext <;> simp [map_smul]

theorem tangentProbe_injective (k : Mk) : Injective (tangentProbe A b k) := by
  intro u v eq
  refine Prod.ext (congrArg (fun p : Ang × (Fin h → Fin h → ℝ) => p.1) eq) ?_
  have seen : (quotientLift A k).comp (u.2.comp (projectedLine A k))=
      (quotientLift A k).comp (v.2.comp (projectedLine A k)) := by
    apply b.ext
    intro i
    apply b.repr.injective
    apply Finsupp.ext
    intro j
    exact congrArg (fun w : Ang×(Fin h → Fin h → ℝ) => w.2 i j) eq
  apply LinearMap.ext
  intro l
  obtain ⟨w,rfl⟩ := projectedLine_surj A k l
  exact (quotientLift_right A k _).symm.trans
    ((congrArg (Line k).mkQ (LinearMap.congr_fun seen w)).trans (quotientLift_right A k _))

theorem tangentProbe_section (k : Mk) (v : Ang×(E →L[ℝ] E)) (i j : Fin h) :
    (tangentProbe A b k (tangentSection A k v)).2 i j=
      b.repr (v.2 (markProjector A k (b i))-markProjector A k (v.2 (markProjector A k (b i)))) j := rfl

theorem tangentProbe_continuous (v : Ang×(E →L[ℝ] E)) :
    Continuous (fun k : Mk => tangentProbe A b k (tangentSection A k v)) := by
  apply continuous_const.prodMk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have P := markProjector_continuous (E := E) A
  have pv := v.2.continuous.comp (P.clm_apply (continuous_const (y := b i)))
  exact (b.coord j).toContinuousLinearMap.continuous.comp (pv.sub (P.clm_apply pv))

theorem markLine_dimension (k : Mk) : Module.finrank ℝ (Line k)=1 := by
  obtain ⟨⟨θ,l⟩,he⟩ := k.property
  have eq : k=markOf A θ l := Subtype.ext he.symm
  subst k
  rw [markLine_record]
  exact finrank_span_singleton (left_ne_zero l)

/-- The dimension is intrinsic, with no choice of coordinates on the ambient space. -/
theorem tangent_dimension_intrinsic (k : Mk) :
    Module.finrank ℝ (tangentFiber A k)=n/20+(Module.finrank ℝ E-1) := by
  have split := (Line k).finrank_quotient_add_finrank
  have line := markLine_dimension A k
  have q : Module.finrank ℝ (E ⧸ Line k)=Module.finrank ℝ E-1 := by omega
  change Module.finrank ℝ (Ang × ((Line k) →ₗ[ℝ] (E ⧸ Line k))) = _
  rw [Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_linearMap,line,one_mul,q]

include b in
/-- In the coordinates of the probe, the index count is the ambient dimension. -/
theorem tangent_dimension (k : Mk) : Module.finrank ℝ (tangentFiber A k)=n/20+(h-1) := by
  have ambient : Module.finrank ℝ E=h := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  rw [tangent_dimension_intrinsic A k,ambient]

def tangentGenerators : Family (Fin (n/20+(h-1))) (Ang×(E →L[ℝ] E)) (Ang×(Fin h → Fin h → ℝ))
    (tangentFiber (E := E) A) where
  sectionAt := tangentSection A
  basisAt k := ⟨(Module.finBasis ℝ (tangentFiber A k)).reindex (finCongr (tangent_dimension A b k))⟩
  covers := tangentSection_surj A
  probes p := ⟨tangentProbe A b,tangentProbe_injective A b p,fun v => (tangentProbe_continuous A b v).continuousAt⟩

#print axioms tangentSection_surj
#print axioms tangentProbe_continuous
#print axioms tangentGenerators

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
