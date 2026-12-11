import CriticalEmbedding.Coefficients.ResidualHomologyPatch

/-!
# The normal derivative between residual coordinate charts

Two smooth residual charts along the same local zero set give inverse
changes in tangent-normal coordinates. Their derivatives preserve the
horizontal tangent directions because the vertical coordinate vanishes
on the same submanifold. Passing to the normal coordinate gives mutually
inverse derivatives. Thus the change of the normal generator is an
actual derivative of the original transition.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.ResidualChartTransition

open Set Function Filter CategoryTheory LocalRelativeHomology NormalDisk
open FlagStarRows.ClosedIncidence ResidualHomologyPatch
open scoped Classical Topology ContDiff

variable {P Y Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {F : P → Y} {G : P → Z} {a : P} {O V : Set P}
  (H : ResidualCoordinates F a O) (J : ResidualCoordinates G a V)

abbrev Product (F : P → Y) (a : P) := Tangent F a × Y

theorem target_origin : (0 : Product F a)∈H.chart.target := by
  change ((0 : Tangent F a), (0 : Y)) ∈ H.chart.target
  rw [← H.at_center]
  exact H.chart.map_source H.center
theorem inverse_origin : H.chart.symm (0 : Product F a)=a := by
  change H.chart.symm ((0 : Tangent F a), (0 : Y)) = a
  rw [← H.at_center]
  exact H.chart.left_inv H.center

def transition : Product F a → Product G a := fun z => J.chart (H.chart.symm z)

theorem at_origin : transition H J 0=0 := by rw [transition,inverse_origin]; exact J.at_center

theorem smooth_at : ContDiffAt ℝ ∞ (transition H J) 0 := by
  have ds : ContDiffAt ℝ ∞ H.chart.symm 0 := H.from_smooth.contDiffAt (H.chart.open_target.mem_nhds (target_origin H))
  have dt : ContDiffAt ℝ ∞ J.chart (H.chart.symm 0) := by
    rw [inverse_origin]
    exact J.to_smooth.contDiffAt (J.chart.open_source.mem_nhds J.center)
  change ContDiffAt ℝ ∞ (J.chart ∘ H.chart.symm) (0 : Product F a)
  exact dt.comp 0 ds

theorem inverse_germ : (transition J H) ∘ (transition H J) =ᶠ[𝓝 0] id := by
  have hJ : H.chart.symm ⁻¹' J.chart.source∈𝓝 (0 : Product F a) := by
    apply (H.chart.symm.continuousAt (target_origin H)).preimage_mem_nhds
    rw [inverse_origin]
    exact J.chart.open_source.mem_nhds J.center
  filter_upwards [H.chart.open_target.mem_nhds (target_origin H),hJ] with z hz hj
  change H.chart (J.chart.symm (J.chart (H.chart.symm z)))=z
  rw [J.chart.left_inv hj,H.chart.right_inv hz]

def totalD : Product F a →L[ℝ] Product G a := fderiv ℝ (transition H J) 0

theorem derivative : HasFDerivAt (transition H J) (totalD H J) 0 :=
  ((smooth_at H J).differentiableAt (by simp)).hasFDerivAt

theorem inverse_total (v : Product F a) : totalD J H (totalD H J v)=v := by
  have q : HasFDerivAt (transition J H) (totalD J H) (transition H J 0) := by
    rw [at_origin]
    exact derivative J H
  have h := q.comp 0 (derivative H J)
  have e : (totalD J H).comp (totalD H J)=ContinuousLinearMap.id ℝ (Product F a) :=
    h.unique ((hasFDerivAt_id 0).congr_of_eventuallyEq (inverse_germ H J))
  exact DFunLike.congr_fun e v

abbrev SameZero (F : P → Y) (G : P → Z) (a : P) := ∀ᶠ p in 𝓝 a,F p=0 ↔ G p=0

theorem same_actual (good : Set P) (one : ∀ p∈H.chart.source,p∈good ↔ (H.chart p).2≠0)
    (two : ∀ p∈J.chart.source,p∈good ↔ (J.chart p).2≠0) : SameZero F G a := by
  filter_upwards [H.chart.open_source.mem_nhds H.center,J.chart.open_source.mem_nhds J.center] with p hp hq
  have h := (one p hp).symm.trans (two p hq)
  rw [H.normal_coordinate,J.normal_coordinate] at h
  simpa only [not_not] using not_congr h

theorem same_reverse (same : SameZero F G a) : SameZero G F a := same.mono fun _ h => h.symm

def tangentLift : Tangent F a →L[ℝ] Product F a := ContinuousLinearMap.inl ℝ _ _
def normalLift : Y →L[ℝ] Product F a := ContinuousLinearMap.inr ℝ _ _
def normalRead : Product G a →L[ℝ] Z := ContinuousLinearMap.snd ℝ _ _

theorem zero_horizontal (same : SameZero F G a) :
    (fun t : Tangent F a => (transition H J (t,0)).2)=ᶠ[𝓝 0] fun _ => 0 := by
  have hT : ContinuousAt (fun t : Tangent F a => (t,(0:Y))) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hx : Tendsto (fun t : Tangent F a => H.chart.symm (t,0)) (𝓝 0) (𝓝 a) := by
    have h : Tendsto H.chart.symm (𝓝 (0 : Product F a)) (𝓝 a) := by
      simpa only [inverse_origin] using (H.chart.symm.continuousAt (target_origin H)).tendsto
    have hcomp := h.comp hT.tendsto
    exact hcomp
  have inside : ∀ᶠ t : Tangent F a in 𝓝 0,(t,(0:Y))∈H.chart.target :=
    hT.tendsto (H.chart.open_target.mem_nhds (target_origin H))
  filter_upwards [inside,hx same] with t ht hz
  change (J.chart (H.chart.symm (t,0))).2=0
  rw [J.normal_coordinate]
  apply hz.mp
  rw [← H.normal_coordinate,H.chart.right_inv ht]

theorem tangent_derivative_zero (same : SameZero F G a) (t : Tangent F a) :
    (totalD H J (t,0)).2=0 := by
  let L := tangentLift (F := F) (a := a)
  let R := normalRead (G := G) (a := a)
  have atLift : HasFDerivAt (transition H J) (totalD H J) (L 0) := by
    rw [map_zero]
    exact derivative H J
  have lifted : HasFDerivAt (transition H J ∘ L) ((totalD H J).comp L) 0 :=
    atLift.comp 0 L.hasFDerivAt
  have d : HasFDerivAt (fun v : Tangent F a => (transition H J (v,0)).2)
      (R.comp ((totalD H J).comp L)) 0 :=
    R.hasFDerivAt.comp 0 lifted
  have c : HasFDerivAt (fun _ : Tangent F a => (0 : Z)) (0 : Tangent F a →L[ℝ] Z) 0 :=
    hasFDerivAt_const _ _
  have z : HasFDerivAt (fun v : Tangent F a => (transition H J (v,0)).2) 0 0 :=
    c.congr_of_eventuallyEq (zero_horizontal H J same)
  exact DFunLike.congr_fun (d.unique z) t

def part : Y →L[ℝ] Z := (normalRead (G := G) (a := a)).comp
  ((totalD H J).comp (normalLift (F := F) (a := a)))

theorem total_normal (same : SameZero F G a) (v : Product F a) :
    (totalD H J v).2=part H J v.2 := by
  rcases v with ⟨t,y⟩
  have split : ((t,y) : Product F a)=(t,0)+(0,y) := by simp
  calc
    (totalD H J (t,y)).2=(totalD H J ((t,0)+(0,y))).2 := congrArg (fun w => (totalD H J w).2) split
    _=(totalD H J (t,0)).2+(totalD H J (0,y)).2 := congrArg Prod.snd (map_add (totalD H J) _ _)
    _=part H J y := by rw [tangent_derivative_zero H J same,zero_add] <;> rfl

theorem part_inverse (same : SameZero F G a) (y : Y) : part J H (part H J y)=y := by
  calc
    _=(totalD J H (totalD H J (0,y))).2 := (total_normal J H (same_reverse same) (totalD H J (0,y))).symm
    _=y := congrArg Prod.snd (inverse_total H J (0,y))

def normalEquiv (same : SameZero F G a) : Y ≃L[ℝ] Z :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := part H J
      invFun := part J H
      left_inv := part_inverse H J same
      right_inv := part_inverse J H (same_reverse same)
      map_add' := (part H J).map_add
      map_smul' := (part H J).map_smul }

def normalTransition (y : Y) : Z := (transition H J (0,y)).2

theorem normal_zero : normalTransition H J (0:Y)=0 := congrArg Prod.snd (at_origin H J)

theorem normal_derivative (same : SameZero F G a) :
    HasFDerivAt (normalTransition H J) (normalEquiv H J same).toContinuousLinearMap 0 := by
  let R := normalRead (G := G) (a := a)
  let L := normalLift (F := F) (a := a)
  have atLift : HasFDerivAt (transition H J) (totalD H J) (L 0) := by
    rw [map_zero]
    exact derivative H J
  have lifted : HasFDerivAt (transition H J ∘ L) ((totalD H J).comp L) 0 :=
    atLift.comp 0 L.hasFDerivAt
  change HasFDerivAt (R ∘ (transition H J ∘ L)) (R.comp ((totalD H J).comp L)) (0 : Y)
  exact R.hasFDerivAt.comp 0 lifted

theorem nonzero_germ (same : SameZero F G a) :
    ∃ r : ℝ,0<r ∧ ∀ y∈Metric.closedBall (0:Y) r,
      ‖normalTransition H J y-normalEquiv H J same y‖≤(inverseMargin (normalEquiv H J same)/2)*‖y‖ := by
  obtain ⟨r,hr,_,h⟩ := exists_normal_radius (normalTransition H J) (normalEquiv H J same)
    univ isOpen_univ (mem_univ _) (normal_zero H J) (normal_derivative H J same)
  exact ⟨r,hr,h⟩

#print axioms tangent_derivative_zero
#print axioms normalEquiv
#print axioms normal_derivative
#print axioms nonzero_germ

end CriticalEmbedding.Coefficients.ResidualChartTransition
