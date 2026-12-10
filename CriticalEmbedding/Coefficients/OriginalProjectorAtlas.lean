import CriticalEmbedding.Coefficients.OriginalProjectiveMarks
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Instances.AddCircle.Defs

/-! A smooth atlas for the original projector record, with real angle
windows and affine coordinates on the recorded left line. Its inverse
uses an evaluation of the projector in the record itself. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function Filter Module Manifold Stress Incidence Incidence.OldRows Incidence.FundedGraph AngularPolynomial
open scoped ContDiff Topology BigOperators Classical InnerProductSpace

variable {n h : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (b : Module.Basis (Fin h) ℝ V)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Marks" => ProjectiveMark (E := V) A
local notation "θAt" => (fun (v : Ang) i => (v i : Real.Angle))

abbrev ProjectorModel (n h : ℕ) := (Fin (n/20) → ℝ) × (Fin (h-1) → ℝ)
abbrev LiftedProjectors (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  (Fin (n/20) → ℝ) × (V →L[ℝ] V) × (OldLine n → EnergyColumnSpace V →L[ℝ] EnergyColumnSpace V)

private local instance periodPos : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

def projectorAngleWindow (cut : ℝ) : OpenPartialHomeomorph ℝ Real.Angle :=
  AddCircle.openPartialHomeomorphCoe (2*Real.pi) cut

theorem angleWindow_value (c x : ℝ) : projectorAngleWindow c x=(x:Real.Angle) := rfl

def projectorSlots (j : Fin h) : (Fin (h-1) → ℝ) ≃L[ℝ] PencilWitnessCoordinates j :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun,pencilWitnessCoordinates_finrank])

def chartLeft (j : Fin h) (u : Fin (h-1) → ℝ) : V := projectiveLeftChart b j (projectorSlots j u)

theorem chartLeft_smooth (j : Fin h) : ContDiff ℝ ∞ (chartLeft b j) :=
  (projectiveLeftChart_smooth b j).comp (projectorSlots j).contDiff

theorem chartLeft_ne (j : Fin h) (u : Fin (h-1) → ℝ) : chartLeft b j u≠0 := by
  have one : b.equivFun (chartLeft b j u) j=1 := projectiveLeftChart_coeff b j _
  intro zero
  simp [zero] at one

def pivotValue (j : Fin h) (v : V) (P : V →L[ℝ] V) : ℝ := b.equivFun (P v) j

def projectorNormalized (j : Fin h) (v : V) (P : V →L[ℝ] V) : V :=
  (pivotValue b j v P)⁻¹ • P v

def projectorInverseSlots (j : Fin h) (v : V) (P : V →L[ℝ] V) : Fin (h-1) → ℝ :=
  (projectorSlots j).symm (fun i => b.equivFun (projectorNormalized b j v P) i.val)

theorem pivotValue_smooth (j : Fin h) (v : V) : ContDiff ℝ ∞ (pivotValue b j v) := by
  let ev : (V →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V v
  have coords : ContDiff ℝ ∞ (fun P : V →L[ℝ] V => b.equivFun (ev P)) :=
    b.equivFun.toContinuousLinearEquiv.contDiff.comp ev.contDiff
  exact (contDiff_apply ℝ (fun _ : Fin h => ℝ) j).comp coords

theorem projectorInverseSlots_smoothAt (j : Fin h) (v : V) (P : V →L[ℝ] V) (ok : pivotValue b j v P≠0) :
    ContDiffAt ℝ ∞ (projectorInverseSlots b j v) P := by
  have smooth : ContDiffAt ℝ ∞ (projectorNormalized b j v) P :=
    (((pivotValue_smooth b j v).contDiffAt).inv ok).smul ((ContinuousLinearMap.apply ℝ V v).contDiff.contDiffAt)
  have hc := b.equivFun.toContinuousLinearEquiv.contDiff.contDiffAt.comp P smooth
  have hs : ContDiffAt ℝ ∞ (fun T : V →L[ℝ] V => (fun i => b.equivFun (projectorNormalized b j v T) i.val : PencilWitnessCoordinates j)) P := by
    apply contDiffAt_pi.mpr
    intro i
    have hi := (contDiff_apply ℝ (fun _ : Fin h => ℝ) i.val).contDiffAt.comp P hc
    exact hi
  exact (projectorSlots j).symm.contDiff.contDiffAt.comp P hs

theorem chartLeft_inverseSlots (j : Fin h) (v : V) (P : V →L[ℝ] V) (ok : pivotValue b j v P≠0) :
    chartLeft b j (projectorInverseSlots b j v P)=projectorNormalized b j v P := by
  let t : Fin h → ℝ := b.equivFun (projectorNormalized b j v P)
  have atOne : t j=1 := by
    change b.equivFun ((pivotValue b j v P)⁻¹ • P v) j=1
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    exact inv_mul_cancel₀ ok
  let slots : PencilWitnessCoordinates j := fun i => t i.val
  have repr : normalizedPencilCoefficients j (projectorSlots j ((projectorSlots j).symm slots)) = t :=
    (congrArg (normalizedPencilCoefficients j) ((projectorSlots j).apply_symm_apply slots)).trans
      (normalizedPencilCoefficients_represents j t atOne)
  exact (congrArg b.equivFun.symm repr).trans (b.equivFun.symm_apply_apply (projectorNormalized b j v P))

theorem normalize_line_record (j : Fin h) (v l : V) (ok : pivotValue b j v (lineMap l)≠0) :
    b.equivFun l j≠0 ∧ projectorNormalized b j v (lineMap l)=(b.equivFun l j)⁻¹ • l := by
  let s := inner ℝ l v/inner ℝ l l
  have e : lineMap l v=s•l := lineMap_apply _ _
  have eq : pivotValue b j v (lineMap l)=s*b.equivFun l j := by simp [pivotValue,e,smul_eq_mul]
  have product_ne : s*b.equivFun l j≠0 := eq ▸ ok
  have live := mul_ne_zero_iff.mp product_ne
  refine ⟨live.2,?_⟩
  change (pivotValue b j v (lineMap l))⁻¹ • (lineMap l v)=_
  rw [e,eq,smul_smul]
  congr 1
  field_simp [live.1,live.2] <;> ring

theorem projective_slots_injective (j : Fin h) : Injective (chartLeft b j) := by
  intro u v eq
  have eq' := congrArg b.equivFun eq
  change b.equivFun (b.equivFun.symm (normalizedPencilCoefficients j (projectorSlots j u)))=
    b.equivFun (b.equivFun.symm (normalizedPencilCoefficients j (projectorSlots j v))) at eq'
  simp only [b.equivFun.apply_symm_apply] at eq'
  apply (projectorSlots j).injective
  funext i
  simpa only [normalizedPencilCoefficients,dif_neg i.property] using congrFun eq' i.val

theorem projectorSlots_left_inv (j : Fin h) (v : V) (u : Fin (h-1) → ℝ)
    (ok : pivotValue b j v (lineMap (chartLeft b j u))≠0) :
    projectorInverseSlots b j v (lineMap (chartLeft b j u))=u := by
  apply projective_slots_injective b j
  rw [chartLeft_inverseSlots b j v _ ok,(normalize_line_record b j v _ ok).2]
  rw [show b.equivFun (chartLeft b j u) j=1 from projectiveLeftChart_coeff b j _,inv_one,one_smul]

private theorem record_scale (θ : Torus (n/20)) (l : V) (s : ℝ) (hs : s≠0) (hl : l≠0) :
    record A θ (s•l)=record A θ l := Prod.ext rfl (Prod.ext (lineMap_scale _ hs _ hl)
      (funext fun i => physicalAxis_scale _ _ _ hs hl (angular_column_nonzero A _ i)))

def leftRecord (θ : Torus (n/20)) (l : V) (hl : l≠0) : Marks :=
  ⟨record A θ l,by
    let L : UnitLeft V := ⟨‖l‖⁻¹•l,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hl)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hl)]⟩
    refine ⟨(θ,L),?_⟩
    change record A θ (‖l‖⁻¹ • l)=record A θ l
    exact record_scale A θ l _ (inv_ne_zero (norm_ne_zero_iff.mpr hl)) hl⟩

theorem lineMap_smoothAt (l : V) (hl : l≠0) : ContDiffAt ℝ ∞ (lineMap (V := V)) l := by
  have denom : ContDiff ℝ ∞ (fun v : V => inner ℝ v v) := contDiff_id.inner ℝ contDiff_id
  have rankOne : ContDiff ℝ ∞ (fun v : V => (innerSL ℝ v).smulRight v) :=
    (innerSL ℝ (E := V)).contDiff.smulRight (contDiff_id : ContDiff ℝ ∞ (id : V → V))
  exact (denom.contDiffAt.inv (real_inner_self_pos.mpr hl).ne').smul rankOne.contDiffAt

theorem smooth_heightRiesz : ContDiff ℝ ∞ (fun z : V × FourEnergy => heightRieszColumns z.1 z.2) := by
  let entries (z : V × FourEnergy) (i : Fin 4) : V :=
    inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i) z.2 • z.1
  have smooth : ContDiff ℝ ∞ entries := contDiff_pi.mpr fun i =>
    (contDiff_const.inner ℝ contDiff_snd).smul contDiff_fst
  let toColumns : (Fin 4 → V) ≃L[ℝ] EnergyColumnSpace V :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => V)).symm
  have repr : (fun z : V × FourEnergy => heightRieszColumns z.1 z.2) = toColumns ∘ entries :=
    funext fun _ => PiLp.ext fun _ => rfl
  rw [repr]
  exact toColumns.contDiff.comp smooth

def liftedMarkRecord (j : Fin h) (v : ProjectorModel n h) : LiftedProjectors n V :=
  (v.1,lineMap (chartLeft b j v.2),fun i => physicalAxis (chartLeft b j v.2) (integerEnergyValue A (θAt v.1) i))

theorem liftedMarkRecord_smooth (j : Fin h) : ContDiff ℝ ∞ (liftedMarkRecord A b j) := by
  let l (v : ProjectorModel n h) : V := chartLeft b j v.2
  have hl : ContDiff ℝ ∞ l := (chartLeft_smooth b j).comp contDiff_snd
  apply ContDiff.prodMk contDiff_fst
  apply ContDiff.prodMk
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    have sm := (lineMap_smoothAt (l z) (chartLeft_ne b j z.2)).comp z hl.contDiffAt
    exact sm
  apply contDiff_pi.mpr
  intro i
  let r (v : ProjectorModel n h) : FourEnergy := integerEnergyValue A (θAt v.1) i
  have hr : ContDiff ℝ ∞ r := (integerEnergyValue_lift_smooth A i).comp contDiff_fst
  have hRiesz : ContDiff ℝ ∞ (fun v : ProjectorModel n h => heightRieszColumns (l v) (r v)) :=
    (smooth_heightRiesz (V := V)).comp (hl.prodMk hr)
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have sm := (lineMap_smoothAt (heightRieszColumns (l z) (r z))
    (riesz_ne_zero (l z) (r z) (chartLeft_ne b j z.2) (angular_column_nonzero A _ i))).comp z hRiesz.contDiffAt
  exact sm

def chartMark (j : Fin h) (z : ProjectorModel n h) : Marks :=
  leftRecord A (θAt z.1) (chartLeft b j z.2) (chartLeft_ne b j z.2)

theorem chartMark_continuous (j : Fin h) : Continuous (chartMark A b j) := by
  apply Continuous.subtype_mk
  exact (continuous_pi fun i => Real.Angle.continuous_coe.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_snd.comp (liftedMarkRecord_smooth A b j).continuous)

/-- Each atlas index chooses a nonzero coordinate on the left line, a
fixed vector on which the projector is read, and a cut on each angle. -/
structure ProjectorChartIndex (n h : ℕ) (V : Type*) where
  pivot : Fin h
  probe : V
  cut : Fin (n/20) → ℝ

variable (d : ProjectorChartIndex n h V)

def chartMarkInverse (m : Marks) : ProjectorModel n h :=
  (fun i => (projectorAngleWindow (d.cut i)).symm (m.val.1 i),projectorInverseSlots b d.pivot d.probe m.val.2.1)

def chartMarkSource : Set (ProjectorModel n h) := {z | (∀ i,z.1 i∈(projectorAngleWindow (d.cut i)).source) ∧
  pivotValue b d.pivot d.probe (lineMap (chartLeft b d.pivot z.2))≠0}

def chartMarkTarget : Set Marks := {m | (∀ i,m.val.1 i∈(projectorAngleWindow (d.cut i)).target) ∧
  pivotValue b d.pivot d.probe m.val.2.1≠0}

theorem chartMark_right_inv (m : Marks) (hm : m∈chartMarkTarget A b d) :
    chartMark A b d.pivot (chartMarkInverse A b d m)=m := by
  obtain ⟨⟨θ,l⟩,rec⟩ := m.property
  have stored : record A θ (l : V)=m.val := rec
  have hold : m.val.2.1=lineMap (l:V) := (congrArg (fun q : ProjectorData n V => q.2.1) stored).symm
  have θeq : m.val.1=θ := (congrArg (fun q : ProjectorData n V => q.1) stored).symm
  have ok : pivotValue b d.pivot d.probe (lineMap (l:V))≠0 := hold ▸ hm.2
  have angle : θAt (chartMarkInverse A b d m).1=θ := (funext (fun i =>
    (projectorAngleWindow (d.cut i)).right_inv (hm.1 i))).trans θeq
  have left : chartLeft b d.pivot (chartMarkInverse A b d m).2=(b.equivFun (l:V) d.pivot)⁻¹ • (l:V) := by
    change chartLeft b d.pivot (projectorInverseSlots b d.pivot d.probe m.val.2.1)=_
    rw [hold,chartLeft_inverseSlots b d.pivot d.probe _ ok,(normalize_line_record b d.pivot d.probe _ ok).2]
  apply Subtype.ext
  change record A (θAt (chartMarkInverse A b d m).1) (chartLeft b d.pivot (chartMarkInverse A b d m).2)=_
  rw [angle,left]
  exact (record_scale A θ (l:V) _ (inv_ne_zero (normalize_line_record b d.pivot d.probe _ ok).1) (left_ne_zero l)).trans stored

/-- This partial homeomorphism is on the actual compact record subtype.
The inverse uses the scalar read from its projector, and the stored
angular projectors are recovered by the right inverse. -/
def originalProjectorChart : OpenPartialHomeomorph (ProjectorModel n h) Marks where
  toFun := chartMark A b d.pivot
  invFun := chartMarkInverse A b d
  source := chartMarkSource b d
  target := chartMarkTarget A b d
  map_source' := fun z hz => ⟨fun i => (projectorAngleWindow _).map_source (hz.1 i),hz.2⟩
  map_target' m hm := by
    refine ⟨fun i => (projectorAngleWindow _).map_target (hm.1 i),?_⟩
    have h := congrArg (fun a : Marks => pivotValue b d.pivot d.probe a.val.2.1) (chartMark_right_inv A b d m hm)
    exact fun hz => hm.2 (h.symm.trans hz)
  left_inv' z hz := Prod.ext (funext fun i => (projectorAngleWindow _).left_inv (hz.1 i))
    (projectorSlots_left_inv b d.pivot d.probe z.2 hz.2)
  right_inv' := fun m hm => chartMark_right_inv A b d m hm
  open_source := by
    change IsOpen ({z : ProjectorModel n h | ∀ i,z.1 i∈(projectorAngleWindow (d.cut i)).source} ∩
      {z | pivotValue b d.pivot d.probe (lineMap (chartLeft b d.pivot z.2))≠0})
    apply IsOpen.inter
    · simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun i => (projectorAngleWindow (d.cut i)).open_source.preimage ((continuous_apply i).comp continuous_fst)
    · have line : Continuous (fun z : ProjectorModel n h => lineMap (chartLeft b d.pivot z.2)) :=
        continuous_fst.comp (continuous_snd.comp (liftedMarkRecord_smooth A b d.pivot).continuous)
      exact isOpen_ne_fun ((pivotValue_smooth b d.pivot d.probe).continuous.comp line) continuous_const
  open_target := by
    change IsOpen ({m : Marks | ∀ i,m.val.1 i∈(projectorAngleWindow (d.cut i)).target} ∩
      {m | pivotValue b d.pivot d.probe m.val.2.1≠0})
    apply IsOpen.inter
    · simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun i => (projectorAngleWindow (d.cut i)).open_target.preimage
        ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))
    · exact isOpen_ne_fun ((pivotValue_smooth b d.pivot d.probe).continuous.comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))) continuous_const
  continuousOn_toFun := (chartMark_continuous A b d.pivot).continuousOn
  continuousOn_invFun := by
    apply ContinuousOn.prodMk
    · apply continuousOn_pi.mpr
      intro i
      exact (projectorAngleWindow _).continuousOn_symm.comp
        ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)).continuousOn (fun m hm => hm.1 i)
    · apply continuousOn_of_forall_continuousAt
      intro m hm
      let left : Marks → (V →L[ℝ] V) := fun q => q.val.2.1
      have cleft : Continuous left := continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
      exact ContinuousAt.comp (f := left) (g := projectorInverseSlots b d.pivot d.probe) (x := m)
        (projectorInverseSlots_smoothAt b d.pivot d.probe m.val.2.1 hm.2).continuousAt cleft.continuousAt

theorem originalProjectorChart_covers (m : Marks) : ∃ d : ProjectorChartIndex n h V,m∈(originalProjectorChart A b d).target := by
  obtain ⟨⟨θ,l⟩,rec⟩ := m.property
  have stored : record A θ (l : V)=m.val := rec
  have left : m.val.2.1=lineMap (l:V) := (congrArg (fun x : ProjectorData n V => x.2.1) stored).symm
  have live : ∃ i,b.equivFun (l:V) i≠0 := by
    by_contra! no
    apply left_ne_zero l
    apply b.equivFun.injective
    funext i
    simpa only [map_zero,Pi.zero_apply] using no i
  obtain ⟨j,hj⟩ := live
  let cut (i : Fin (n/20)) : ℝ := (m.val.1 i).toReal-Real.pi
  refine ⟨⟨j,(l:V),cut⟩,?_,?_⟩
  · intro i
    have inside : (m.val.1 i).toReal∈(projectorAngleWindow (cut i)).source := by
      change _ ∈ Ioo _ _
      dsimp [cut]
      constructor <;> linarith [Real.pi_pos]
    have target := (projectorAngleWindow (cut i)).map_source inside
    simpa only [angleWindow_value,Real.Angle.coe_toReal] using target
  · change pivotValue b j (l:V) m.val.2.1≠0
    rw [left]
    have fix : lineMap (l:V) (l:V)=(l:V) := by
      rw [lineMap_apply,div_self (real_inner_self_pos.mpr (left_ne_zero l)).ne',one_smul]
    simpa only [pivotValue,fix] using hj

/-- In overlapping angle windows the change of lift is locally a constant
translation. It follows from the actual quotient equality and uniqueness
inside the second open interval. -/
theorem angleWindow_transition_smoothAt (cut v : ℝ) (ok : (v:Real.Angle)∈(projectorAngleWindow cut).target) :
    ContDiffAt ℝ ∞ (fun u : ℝ => (projectorAngleWindow cut).symm (u:Real.Angle)) v := by
  let window : OpenPartialHomeomorph ℝ Real.Angle := projectorAngleWindow cut
  let t : ℝ := window.symm (v:Real.Angle)
  have inside : t∈window.source := window.map_target ok
  have same : (t:Real.Angle)=(v:Real.Angle) := window.right_inv ok
  let shift (u : ℝ) : ℝ := u+(t-v)
  have sv : shift v=t := by dsimp [shift]; ring
  have smoothShift : ContDiff ℝ ∞ shift := contDiff_id.add contDiff_const
  have shiftMem : shift v∈window.source := sv.symm ▸ inside
  have windowNear : ∀ᶠ u in 𝓝 v,shift u∈window.source :=
    smoothShift.continuous.continuousAt (window.open_source.mem_nhds shiftMem)
  have eq : (fun u : ℝ => window.symm (u:Real.Angle)) =ᶠ[𝓝 v] shift := by
    filter_upwards [windowNear] with u hu
    have equiv : (shift u:Real.Angle)=(u:Real.Angle) := by
      change ((u+(t-v):ℝ):Real.Angle)=_
      rw [Real.Angle.coe_add,Real.Angle.coe_sub,same,sub_self,add_zero]
    exact (congrArg window.symm equiv).symm.trans (window.left_inv hu)
  exact smoothShift.contDiffAt.congr_of_eventuallyEq eq

/-- All changes of the concrete real coordinates are smooth. The angular
change is a local translation, and the left-line change is the rational
normalization of a selected nonzero projector reading. -/
theorem originalProjectorChart_transition (d' : ProjectorChartIndex n h V) :
    ContDiffOn ℝ ∞ (fun v : ProjectorModel n h => (originalProjectorChart A b d').symm (originalProjectorChart A b d v))
      ((originalProjectorChart A b d).source ∩ (originalProjectorChart A b d) ⁻¹' (originalProjectorChart A b d').target) := by
  intro v hv
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro j
    have hc : ContDiff ℝ ∞ (fun x : ProjectorModel n h => x.1 j) :=
      (contDiff_apply ℝ (fun _ : Fin (n/20) => ℝ) j).comp contDiff_fst
    have hw := (angleWindow_transition_smoothAt (d'.cut j) (v.1 j) (hv.2.1 j)).comp v hc.contDiffAt
    exact hw

  · have sm : ContDiff ℝ ∞ (fun p : ProjectorModel n h => (liftedMarkRecord A b d.pivot p).2.1) :=
      contDiff_fst.comp (contDiff_snd.comp (liftedMarkRecord_smooth A b d.pivot))
    have hm := (projectorInverseSlots_smoothAt b d'.pivot d'.probe (liftedMarkRecord A b d.pivot v).2.1 hv.2.2).comp v sm.contDiffAt
    exact hm

/-- A charted-space structure on the actual projector subtype, using the
pre-existing quotient topology and one common model for every pivot. -/
def originalProjectorChartedSpace : ChartedSpace (ProjectorModel n h) Marks where
  atlas := Set.range (fun d => (originalProjectorChart A b d).symm)
  chartAt m := (originalProjectorChart A b (originalProjectorChart_covers A b m).choose).symm
  mem_chart_source m := (originalProjectorChart_covers A b m).choose_spec
  chart_mem_atlas _ := Set.mem_range_self _

/-- The projector record has a genuine smooth atlas of dimension p+h−1. -/
theorem originalProjector_isManifold :
    letI := originalProjectorChartedSpace A b
    IsManifold 𝓘(ℝ,ProjectorModel n h) ∞ Marks := by
  letI := originalProjectorChartedSpace A b
  apply isManifold_of_contDiffOn 𝓘(ℝ,ProjectorModel n h) ∞ Marks
  rintro e e' ⟨d,rfl⟩ ⟨d',rfl⟩
  change ContDiffOn ℝ ∞ (fun v : ProjectorModel n h =>
      (originalProjectorChart A b d').symm (originalProjectorChart A b d v))
    (((originalProjectorChart A b d).source ∩
       (originalProjectorChart A b d) ⁻¹' (originalProjectorChart A b d').target) ∩
      range (id : ProjectorModel n h → ProjectorModel n h))
  simpa only [Set.range_id,Set.inter_univ] using originalProjectorChart_transition A b d d'

theorem originalProjectorChart_contMDiff :
    letI := originalProjectorChartedSpace A b
    ContMDiffOn 𝓘(ℝ,ProjectorModel n h) 𝓘(ℝ,ProjectorModel n h) ∞
        (chartMark A b d.pivot) (chartMarkSource b d) ∧
      ContMDiffOn 𝓘(ℝ,ProjectorModel n h) 𝓘(ℝ,ProjectorModel n h) ∞
        (chartMarkInverse A b d) (chartMarkTarget A b d) := by
  letI := originalProjectorChartedSpace A b
  letI : IsManifold 𝓘(ℝ,ProjectorModel n h) ∞ Marks := originalProjector_isManifold A b
  have member : (originalProjectorChart A b d).symm ∈ atlas (ProjectorModel n h) Marks := ⟨d,rfl⟩
  have maximal : (originalProjectorChart A b d).symm ∈ IsManifold.maximalAtlas 𝓘(ℝ,ProjectorModel n h) ∞ Marks :=
    IsManifold.subset_maximalAtlas member
  exact ⟨contMDiffOn_symm_of_mem_maximalAtlas maximal,contMDiffOn_of_mem_maximalAtlas maximal⟩

def liftedMarkInverse (j : Fin h) (probe : V) (y : LiftedProjectors n V) : ProjectorModel n h :=
  (y.1,projectorInverseSlots b j probe y.2.1)

/-- On the open pivot domain this smooth reading is a left inverse of
the actual map storing all the projectors. -/
theorem liftedMarkInverse_smoothAt (j : Fin h) (probe : V) (y : LiftedProjectors n V)
    (hy : pivotValue b j probe y.2.1≠0) : ContDiffAt ℝ ∞ (liftedMarkInverse b j probe) y := by
  apply ContDiffAt.prodMk contDiff_fst.contDiffAt
  have hs : ContDiff ℝ ∞ (fun z : LiftedProjectors n V => z.2.1) := contDiff_fst.comp contDiff_snd
  have hm := (projectorInverseSlots_smoothAt b j probe y.2.1 hy).comp y hs.contDiffAt
  exact hm

theorem liftedMarkInverse_record (j : Fin h) (probe : V) (u : ProjectorModel n h)
    (hu : pivotValue b j probe (lineMap (chartLeft b j u.2))≠0) :
    liftedMarkInverse b j probe (liftedMarkRecord A b j u)=u :=
  Prod.ext rfl (projectorSlots_left_inv b j probe u.2 hu)

/-- The differential of the actual recorded projectors admits a smooth
local left inverse in ambient coordinates. In particular it is a split
injection at every normalized left mark, with no angle loss. -/
theorem liftedMarkRecord_split (j : Fin h) (u : ProjectorModel n h) :
    ∃ L : LiftedProjectors n V →L[ℝ] ProjectorModel n h,
      L.comp (fderiv ℝ (liftedMarkRecord A b j) u)=ContinuousLinearMap.id ℝ _ := by
  let probe : V := chartLeft b j u.2
  let f : ProjectorModel n h → LiftedProjectors n V := liftedMarkRecord A b j
  let g : LiftedProjectors n V → ProjectorModel n h := liftedMarkInverse (n := n) b j probe
  have fixed : lineMap probe probe=probe := by
    rw [lineMap_apply,div_self (real_inner_self_pos.mpr (chartLeft_ne b j u.2)).ne',one_smul]
  have good : pivotValue b j probe (f u).2.1≠0 := by
    change b.equivFun (lineMap probe probe) j≠0
    rw [fixed,show b.equivFun probe j=1 from projectiveLeftChart_coeff b j _]
    exact one_ne_zero
  have live : ∀ᶠ v in 𝓝 u,pivotValue b j probe (f v).2.1≠0 := by
    have h : Continuous (fun v => pivotValue b j probe (f v).2.1) :=
      (pivotValue_smooth b j probe).continuous.comp (continuous_fst.comp (continuous_snd.comp
        (liftedMarkRecord_smooth A b j).continuous))
    exact (isOpen_ne_fun h continuous_const).mem_nhds good
  have agree : g ∘ f =ᶠ[𝓝 u] id := by
    filter_upwards [live] with v hv
    exact liftedMarkInverse_record A b j probe v hv
  have df : HasFDerivAt f (fderiv ℝ f u) u := ((liftedMarkRecord_smooth A b j).differentiable (by simp) u).hasFDerivAt
  have dg : HasFDerivAt g (fderiv ℝ g (f u)) (f u) :=
    ((liftedMarkInverse_smoothAt (n := n) b j probe (f u) good).differentiableAt (by simp)).hasFDerivAt
  have idOnChart : HasFDerivAt (g ∘ f) (ContinuousLinearMap.id ℝ (ProjectorModel n h)) u :=
    (hasFDerivAt_id (𝕜 := ℝ) u).congr_of_eventuallyEq agree
  refine ⟨fderiv ℝ g (f u),?_⟩
  exact (dg.comp u df).unique idOnChart

theorem liftedMarkRecord_injective_derivative (j : Fin h) (u : ProjectorModel n h) :
    Function.Injective (fderiv ℝ (liftedMarkRecord A b j) u) := by
  obtain ⟨L,hL⟩ := liftedMarkRecord_split A b j u
  intro x y eq
  have atX := DFunLike.congr_fun hL x
  have atY := DFunLike.congr_fun hL y
  exact atX.symm.trans ((congrArg L eq).trans atY)

theorem projector_model_dimension (n h : ℕ) : Module.finrank ℝ (ProjectorModel n h)=n/20+(h-1) := by
  simp only [ProjectorModel,Module.finrank_prod,Module.finrank_fin_fun]

#print axioms ProjectorModel
#print axioms LiftedProjectors
#print axioms projectorAngleWindow
#print axioms angleWindow_value
#print axioms projectorSlots
#print axioms chartLeft
#print axioms chartLeft_smooth
#print axioms chartLeft_ne
#print axioms pivotValue
#print axioms projectorNormalized
#print axioms projectorInverseSlots
#print axioms pivotValue_smooth
#print axioms projectorInverseSlots_smoothAt
#print axioms chartLeft_inverseSlots
#print axioms normalize_line_record
#print axioms projective_slots_injective
#print axioms projectorSlots_left_inv
#print axioms leftRecord
#print axioms lineMap_smoothAt
#print axioms smooth_heightRiesz
#print axioms liftedMarkRecord
#print axioms liftedMarkRecord_smooth
#print axioms chartMark
#print axioms chartMark_continuous
#print axioms ProjectorChartIndex
#print axioms chartMarkInverse
#print axioms chartMarkSource
#print axioms chartMarkTarget
#print axioms chartMark_right_inv
#print axioms originalProjectorChart
#print axioms originalProjectorChart_covers
#print axioms angleWindow_transition_smoothAt
#print axioms originalProjectorChart_transition
#print axioms originalProjectorChartedSpace
#print axioms originalProjector_isManifold
#print axioms originalProjectorChart_contMDiff
#print axioms liftedMarkInverse
#print axioms liftedMarkInverse_smoothAt
#print axioms liftedMarkInverse_record
#print axioms liftedMarkRecord_split
#print axioms liftedMarkRecord_injective_derivative
#print axioms projector_model_dimension
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

