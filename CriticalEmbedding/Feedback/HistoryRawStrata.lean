import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature
import Mathlib.MeasureTheory.Integral.Pi

/-! # Recover the original measure on the chosen raw strata

Normalization is undone once per distinguished physical coordinate.
Every untouched coordinate retains its original stratum law, including
any dependence among angular and radial components of a single draw.
-/

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators Classical ENNReal NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint
set_option backward.isDefEq.respectTransparency false

/-- On the distinguished coordinates, undoing the normalization of the
chosen strata recovers precisely the restriction of the original product law. -/
theorem raw_stratum_product_measure {I:Type*} [Fintype I]
    (X:I→Type*) [∀i,MeasurableSpace (X i)] (μ:∀i,Measure (X i)) [∀i,IsFiniteMeasure (μ i)]
    (U:∀i,Set (X i)) (meas:∀i,MeasurableSet (U i)) (positive:∀i,0<μ i (U i)) :
    let fiber:=fun i=>(μ i).comap ((↑):U i→X i)
    let law:=fun i=>samplingProbability (fiber i)
    let read:((i:I)→↥(U i))→((i:I)→X i):=fun x i=>(x i).val
    (∏i,μ i (U i)) • (Measure.pi law).map read =
      (Measure.pi μ).restrict (Set.univ.pi U) := by
  classical
  intro fiber law read
  have total (i:I):fiber i univ=μ i (U i) := by
    rw [show fiber i univ=μ i (Subtype.val '' (univ:Set (U i))) from
      comap_subtype_coe_apply (meas i) (μ i) univ]
    simp
  letI (i:I):IsFiniteMeasure (fiber i):=⟨(total i).trans_lt (measure_lt_top (μ i) (U i))⟩
  letI (i:I):IsProbabilityMeasure (law i):=samplingProbability_univ (fiber i) ((total i).trans_ne (positive i).ne')
  have hread:Measurable read:=Measurable.of_eval (fun i=>measurable_subtype_coe.comp (measurable_pi_apply i))
  rw [Measure.restrict_pi_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hread (MeasurableSet.univ_pi hs)]
  have pre:read ⁻¹' (Set.univ.pi s)=Set.univ.pi (fun i=>((↑):U i→X i) ⁻¹' s i) := rfl
  rw [pre,Measure.pi_pi,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change μ i (U i)*(((fiber i univ)⁻¹ • fiber i) (((↑):U i→X i) ⁻¹' s i))=_
  rw [Measure.smul_apply,smul_eq_mul,total i,←mul_assoc,ENNReal.mul_inv_cancel (positive i).ne'
    (measure_ne_top _ _),one_mul,Measure.restrict_apply (hs i)]
  simpa only [fiber,Subtype.range_coe] using (MeasurableEmbedding.subtype_coe (meas i)).comap_preimage (μ i) (s i)

/-- A stratum intersected with a bad section can lose its full mass once per
distinguished coordinate. Dependence between the angular and radial entries
of any single sampled point is allowed. -/
theorem raw_stratum_rectangle_bound {I:Type*} [Fintype I] (X:I→Type*) [∀i,MeasurableSpace (X i)]
    (μ:∀i,Measure (X i)) [∀i,IsFiniteMeasure (μ i)] (U:∀i,Set (X i))
    (meas:∀i,MeasurableSet (U i)) (reserve:ℝ≥0) (rp:0<reserve)
    (floor:∀i,(reserve:ℝ≥0∞)≤μ i (U i)) (A:Set ((i:I)→X i)) (ha:MeasurableSet A) :
    let law:=fun i=>samplingProbability ((μ i).comap ((↑):U i→X i))
    let read:((i:I)→↥(U i))→((i:I)→X i):=fun x i=>(x i).val
    (Measure.pi law).real (read ⁻¹' A) ≤ (Measure.pi μ).real A/(reserve:ℝ)^Fintype.card I := by
  classical
  intro law read
  have hr:(0:ℝ≥0∞)<reserve:=by exact_mod_cast rp
  have hp (i:I):0<μ i (U i):=hr.trans_le (floor i)
  have eqn:=raw_stratum_product_measure X μ U meas hp
  have hread:Measurable read:=Measurable.of_eval (fun i=>measurable_subtype_coe.comp (measurable_pi_apply i))
  have price:(reserve:ℝ≥0∞)^Fintype.card I*(Measure.pi law) (read ⁻¹' A) ≤ (Measure.pi μ) A := by
    have counted:(reserve:ℝ≥0∞)^Fintype.card I ≤∏i,μ i (U i) := by
      simpa only [Finset.prod_const,Finset.card_univ] using
        (Finset.prod_le_prod' (s:=Finset.univ) (fun i _=>floor i))
    calc
      _ ≤ (∏i,μ i (U i))*(Measure.pi law) (read ⁻¹' A) :=
        mul_le_mul_of_nonneg_right counted zero_le
      _ = ((∏i,μ i (U i)) • (Measure.pi law).map read) A := by
        rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hread ha]
      _ = ((Measure.pi μ).restrict (Set.univ.pi U)) A := congrArg (fun ν:Measure ((i:I)→X i)=>ν A) eqn
      _ ≤ (Measure.pi μ) A := by rw [Measure.restrict_apply ha]; exact measure_mono inter_subset_left
  have realPrice:=ENNReal.toReal_mono (measure_ne_top (Measure.pi μ) A) price
  rw [le_div_iff₀ (pow_pos (by exact_mod_cast rp) _)]
  simpa only [MeasureTheory.measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,mul_comm]
    using realPrice

/-- Integrate over every untouched original stratum. Only the nominated raw
coordinates enter the section estimate, also when several tree leaves use one draw. -/
theorem joint_sampled_section_bound {Key:Type*} [Fintype Key]
    (X:Key→Type*) [∀i,MeasurableSpace (X i)] (law:∀i,Measure (X i)) [∀i,IsProbabilityMeasure (law i)]
    (S:Finset Key) [DecidablePred (·∈S)] (bad:Set ((i:Key)→X i)) (meas:MeasurableSet bad) (price:ℝ≥0)
    (bound:let e:=MeasurableEquiv.piEquivPiSubtypeProd X (·∈S)
      ∀y:(i:{j:Key//j∉S})→X i.val,(Measure.pi (fun i:↥S=>law i.val)).real
        {x | e.symm (x,y)∈bad} ≤ (price:ℝ)) :
    (Measure.pi law).real bad≤price := by
  classical
  let e:=MeasurableEquiv.piEquivPiSubtypeProd X (·∈S)
  let inner:=Measure.pi (fun i:↥S=>law i.val)
  let outer:=Measure.pi (fun i:{j:Key//j∉S}=>law i.val)
  let event:=e.symm ⁻¹' bad
  have eventMeas:MeasurableSet event:=e.symm.measurable meas
  have map:MeasurePreserving e (Measure.pi law) (inner.prod outer):=by
    have sameFintype : (Subtype.fintype fun x : Key => x ∈ S) =
        (Finset.Subtype.fintype S) := Subsingleton.elim _ _
    have transport := congrArg (fun ft : Fintype ↥S =>
      MeasurePreserving e (Measure.pi law)
        ((@Measure.pi ↥S (fun i => X i.val) ft
          (fun i => inferInstance) (fun i => law i.val)).prod outer)) sameFintype
    exact transport.mp (measurePreserving_piEquivPiSubtypeProd law (·∈S))
  have pair:(Measure.pi law) bad=(inner.prod outer) event:=by
    rw [←map.map_eq,Measure.map_apply e.measurable eventMeas]
    congr 1
    ext x
    simp only [event,Set.mem_preimage,e.symm_apply_apply]
  have priceBound:(Measure.pi law) bad≤(price:ℝ≥0∞):=by
    rw [pair,Measure.prod_apply_symm eventMeas]
    calc
      _ ≤ ∫⁻ _y, (price:ℝ≥0∞) ∂outer := lintegral_mono (fun y=>by
        have cost:=ENNReal.ofReal_le_ofReal (bound y)
        rwa [ofReal_measureReal,ENNReal.ofReal_coe_nnreal] at cost)
      _ = _ := by simp [outer]
  simpa only [measureReal_def,ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top priceBound

/-- Pay an ordinary or a mixed test from its unconditioned physical section
bound. The remaining nodes retain their actual independent stratum laws. -/
theorem actual_raw_strata_sections {Key:Type*} [Fintype Key] (X:Key→Type*) [∀i,MeasurableSpace (X i)]
    (μ:∀i,Measure (X i)) [∀i,IsFiniteMeasure (μ i)] (U:∀i,Set (X i))
    (meas:∀i,MeasurableSet (U i)) (reserve:ℝ≥0) (rp:0<reserve)
    (floor:∀i,(reserve:ℝ≥0∞)≤μ i (U i)) (S:Finset Key) [DecidablePred (·∈S)]
    (B:Set ((i:Key)→X i)) (badMeas:MeasurableSet B) (price:ℝ≥0)
    (sections:let e:=MeasurableEquiv.piEquivPiSubtypeProd X (·∈S)
      ∀y:(i:{j:Key//j∉S})→↥(U i.val), (Measure.pi (fun i:↥S=>μ i.val)).real
        {x | e.symm (x,fun i=>(y i).val)∈B}≤price) :
    let law:=fun i=>samplingProbability ((μ i).comap ((↑):U i→X i))
    (Measure.pi law).real {x|(fun i=>(x i).val)∈B}≤(price:ℝ)/(reserve:ℝ)^S.card := by
  classical
  intro law
  let fiber (i:Key):=(μ i).comap ((↑):U i→X i)
  have total (i:Key):fiber i univ=μ i (U i) := by
    rw [show fiber i univ=μ i (Subtype.val '' (univ:Set (U i))) from
      comap_subtype_coe_apply (meas i) (μ i) univ]
    simp
  letI (i:Key):IsFiniteMeasure (fiber i):=⟨(total i).trans_lt (measure_lt_top (μ i) (U i))⟩
  have hr:(0:ℝ≥0∞)<reserve:=by exact_mod_cast rp
  letI (i:Key):IsProbabilityMeasure (law i):=samplingProbability_univ (fiber i)
    ((total i).trans_ne ((hr.trans_le (floor i)).ne'))
  let e:=MeasurableEquiv.piEquivPiSubtypeProd X (·∈S)
  let eU:=MeasurableEquiv.piEquivPiSubtypeProd (fun i=>↥(U i)) (·∈S)
  let read:((i:Key)→↥(U i))→((i:Key)→X i):=fun x i=>(x i).val
  have hread:Measurable read:=Measurable.of_eval (fun i=>measurable_subtype_coe.comp (measurable_pi_apply i))
  have bound := joint_sampled_section_bound (fun i=>↥(U i)) law S (read ⁻¹' B)
    (hread badMeas) (price/reserve^S.card)
  apply bound
  dsimp only
  intro y
  let test:Set ((i:↥S)→X i.val):={x | e.symm (x,fun i=>(y i).val)∈B}
  have testMeas:MeasurableSet test:=(e.symm.measurable.comp (measurable_id.prodMk measurable_const)) badMeas
  have fromRaw:=raw_stratum_rectangle_bound (fun i:↥S=>X i.val) (fun i=>μ i.val)
    (fun i=>U i.val) (fun i=>meas i.val) reserve rp (fun i=>floor i.val) test testMeas
  have rule:(fun x:(i:↥S)→↥(U i.val)=>read (eU.symm (x,y))) =
      (fun x=>(e.symm (fun i=>(x i).val,fun i=>(y i).val))) := by
    funext x j
    by_cases hj:j∈S <;> simp [read,eU,e,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,hj]
  change (Measure.pi (fun i:↥S=>law i.val)).real ((fun x=>read (eU.symm (x,y))) ⁻¹' B)≤_
  rw [rule]
  have sectionEq : ((fun x:(i:↥S)→↥(U i.val)=>
      e.symm (fun i=>(x i).val,fun i=>(y i).val)) ⁻¹' B) =
      ((fun x:(i:↥S)→↥(U i.val)=>fun i=>(x i).val) ⁻¹' test) := rfl
  rw [sectionEq,NNReal.coe_div,NNReal.coe_pow,←Fintype.card_coe S]
  exact fromRaw.trans (div_le_div_of_nonneg_right (sections y) (pow_nonneg reserve.property _))

#print axioms raw_stratum_product_measure
#print axioms raw_stratum_rectangle_bound
#print axioms joint_sampled_section_bound
#print axioms actual_raw_strata_sections

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
