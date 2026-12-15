import CriticalEmbedding.Convergence.PhysicalAppendedRadialPair
import CriticalEmbedding.CompactParametrix.FiniteLocalLemmaIncidence
import CriticalEmbedding.Endpoint.FixedMomentSampling
import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature

/-! One simultaneous draw on the actual disjoint raw-node addresses.
A repeated use of a node, including a cancelled leaf, is not a second
independent trial.  Ordinary bad sets are removed before conditioning. -/

noncomputable section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module MeasureTheory MeasureTheory.Measure
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GlobalEmbedding.Offline
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.NewBatch06 GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
namespace MeasuredCluster
open scoped MeasureTheory
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem cluster_registered_smooth {V I S : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (basis : I → StrongDual ℝ V) (rows : I → S) :
    ContDiff ℝ ∞ (fun z => (nativeRegisteredPencilMatrix j basis rows z).det) := by
  have entry (i l:I) : ContDiff ℝ ∞ (fun z => nativeRegisteredPencilMatrix j basis rows z i l) := by
    let col : S →L[ℝ] V := contractionKernelCovectorOperator j.toLinearMap (basis l)
    change ContDiff ℝ ∞ (fun ξ : StrongDual ℝ V => ξ (col (rows i)))
    have cov : ContDiff ℝ ∞ (fun ξ : StrongDual ℝ V => ξ) := contDiff_id
    exact cov.clm_apply contDiff_const

  have smoothProd (σ : Equiv.Perm I) (s : Finset I) :
      ContDiff ℝ ∞ (fun z => ∏ i ∈ s, nativeRegisteredPencilMatrix j basis rows z (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : StrongDual ℝ V => (1 : ℝ)))
    | insert i s hi ih => simpa only [Finset.prod_insert hi] using (entry (σ i) i).mul ih

  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (smoothProd σ Finset.univ)

/- The unnormalised restrictions are put back on exactly two nominated
coordinates. This isolates the finite-section argument from the old
top-level files and makes it work directly on an arbitrary address bank. -/

/-- On the distinguished coordinates, undoing the normalization of the
chosen strata recovers precisely the restriction of the original product law. -/
private theorem raw_stratum_product_measure {I:Type*} [Fintype I]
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
  have hread:Measurable read:=measurable_pi_iff.mpr (fun i => measurable_subtype_coe.comp (measurable_pi_apply (X:=fun j => ↥(U j)) i))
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
private theorem raw_stratum_rectangle_bound {I:Type*} [Fintype I] (X:I→Type*) [∀i,MeasurableSpace (X i)]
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
  have hread:Measurable read:=measurable_pi_iff.mpr (fun i => measurable_subtype_coe.comp (measurable_pi_apply (X:=fun j => ↥(U j)) i))
  have price:(reserve:ℝ≥0∞)^Fintype.card I*(Measure.pi law) (read ⁻¹' A) ≤ (Measure.pi μ) A := by
    have counted:(reserve:ℝ≥0∞)^Fintype.card I ≤∏i,μ i (U i) := by
      simpa only [Finset.prod_const,Finset.card_univ] using
        (Finset.prod_le_prod' (s:=Finset.univ) (fun i _=>floor i))
    calc
      _ ≤ (∏i,μ i (U i))*(Measure.pi law) (read ⁻¹' A) := by gcongr <;> exact counted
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
private theorem joint_sampled_section_bound {Key:Type*} [Fintype Key]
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
    convert measurePreserving_piEquivPiSubtypeProd law (·∈S) using 1 <;> congr! <;> apply Subsingleton.elim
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
private theorem actual_raw_strata_sections {Key:Type*} [Fintype Key] (X:Key→Type*) [∀i,MeasurableSpace (X i)]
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
  have hread:Measurable read:=measurable_pi_iff.mpr (fun i => measurable_subtype_coe.comp (measurable_pi_apply (X:=fun j => ↥(U j)) i))
  have bound := joint_sampled_section_bound (fun i=>↥(U i)) law S (read ⁻¹' B)
    (hread badMeas) (price/reserve^S.card)
  apply bound
  intro _ y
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
  have clipped := fromRaw.trans (div_le_div_of_nonneg_right (sections y) (pow_nonneg reserve.property _))
  simp only [NNReal.coe_div,NNReal.coe_pow,Fintype.card_coe] at clipped ⊢
  dsimp only [test,Set.preimage] at clipped ⊢
  convert clipped using 1 <;> congr! <;> apply Subsingleton.elim


private def twoRawLabels {Key:Type*} [DecidableEq Key] (a b:Key) (ne:a≠b):
    Fin 2≃↥({a,b}:Finset Key) :=
  Equiv.ofBijective (Fin.cases (⟨a,by simp⟩:↥({a,b}:Finset Key))
    (fun _=>⟨b,by simp⟩)) (by
    constructor
    · intro i j eqn
      fin_cases i <;> fin_cases j <;> first | rfl | exact (ne (congrArg Subtype.val eqn)).elim |
        exact (ne (congrArg Subtype.val eqn).symm).elim
    · rintro ⟨x,hx⟩
      rcases Finset.mem_insert.mp hx with h|h
      · exact ⟨0,Subtype.ext h.symm⟩
      · exact ⟨1,Subtype.ext (Finset.mem_singleton.mp h).symm⟩)

private theorem two_raw_labels_law {Key:Type*} [DecidableEq Key] (X:Key→Type*) [∀a,MeasurableSpace (X a)]
    (μ:∀a,Measure (X a)) [∀a,IsFiniteMeasure (μ a)] (a b:Key) (ne:a≠b) :
    let S:Finset Key:={a,b}
    MeasurePreserving (fun f:(x:↥S)→X x.val=>
      (f ⟨a,by simp [S]⟩, f ⟨b,by simp [S]⟩))
      (Measure.pi (fun x:↥S=>μ x.val)) ((μ a).prod (μ b)) := by
  intro S
  let name:Fin 2≃↥S:=twoRawLabels a b ne
  let Y:=fun j:↥S=>X j.val
  let reindex:=MeasurableEquiv.piCongrLeft Y name
  have h₁:=measurePreserving_piCongrLeft (fun i:↥S=>μ i.val) name
  have h₂:=measurePreserving_piFinTwo (fun i:Fin 2=>μ (name i).val)
  have read (f:(x:↥S)→X x.val) (k:Fin 2):reindex.symm f k=f (name k):=by
    have value:=MeasurableEquiv.piCongrLeft_apply_apply name (reindex.symm f) k
    change reindex (reindex.symm f) (name k)=_ at value
    rw [reindex.apply_symm_apply] at value
    exact value.symm
  have exactRead:(fun f:(x:↥S)→X x.val=>(f ⟨a,by simp [S]⟩,f ⟨b,by simp [S]⟩))=
      (MeasurableEquiv.piFinTwo (fun j:Fin 2=>Y (name j))) ∘ reindex.symm := by
    funext f
    exact Prod.ext (read f 0).symm (read f 1).symm
  rw [exactRead]
  exact h₂.comp (h₁.symm reindex)

private theorem registered_pair_raw_section {Key V I S₀:Type*} [Fintype Key] [DecidableEq Key]
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (Θ:Key→Type*) [∀a,MeasurableSpace (Θ a)] (μ:∀a,Measure (Θ a)) [∀a,IsFiniteMeasure (μ a)]
    (U:∀a,Set (Θ a)) (openU:∀a,MeasurableSet (U a)) (reserve:ℝ≥0) (rp:0<reserve)
    (floor:∀a,(reserve:ℝ≥0∞)≤μ a (U a))
    (tensor:S₀≃ₗ[ℝ]SymmetricSquare V) (basis:I→StrongDual ℝ V) (rows:I→S₀)
    (m:Key→₀ℤ) (c:Key→ℝ) (freq:∀a,Θ a→StrongDual ℝ V) (meas:∀a,Measurable (freq a))
    (a b:Key) (ha:a∈m.support) (hb:b∈m.support) (ne:a≠b) (tol:ℝ) (cost:ℝ≥0)
    (pair:∀shift:StrongDual ℝ V,((μ a).prod (μ b)).real {p:Θ a×Θ b |
      |(nativeRegisteredPencilMatrix tensor basis rows (shift+c a • freq a p.1+c b • freq b p.2)).det|≤tol}
        ≤cost) :
    let law:=fun i=>samplingProbability ((μ i).comap ((↑):U i→Θ i))
    (Measure.pi law).real {v|(abs (nativeRegisteredPencilMatrix tensor basis rows
      (∑i∈m.support,c i • freq i (v i).val)).det)≤tol}≤(cost:ℝ)/(reserve:ℝ)^2 := by
  classical
  intro law
  let p:=fun ξ=>(nativeRegisteredPencilMatrix tensor basis rows ξ).det
  have smooth:ContDiff ℝ ∞ p:=cluster_registered_smooth tensor basis rows
  let bad:Set ((i:Key)→Θ i):={v | |p (∑i∈m.support,c i • freq i (v i))|≤tol}
  have measurableBad:MeasurableSet bad:=by
    apply measurableSet_le _ measurable_const
    apply continuous_abs.measurable.comp
    exact smooth.continuous.measurable.comp (Finset.measurable_sum _ (fun i _=>
      (meas i).comp (measurable_pi_apply i) |>.const_smul (c i)))
  let S:Finset Key:={a,b}
  let e:=MeasurableEquiv.piEquivPiSubtypeProd Θ (·∈S)
  have res:=actual_raw_strata_sections Θ μ U openU reserve rp floor S bad measurableBad cost
  have card:S.card=2:=by simp [S,ne]
  rw [card] at res
  apply res
  intro _ y
  let tail:= (m.support.erase a).erase b
  have irrelevant(i:Key)(hi:i∈tail):i∉S:=by
    have del:=Finset.mem_erase.mp hi
    have old:=Finset.mem_erase.mp del.2
    simp [S,del.1,old.1]
  let shift:=∑i∈tail.attach,c i.val • freq i.val (y ⟨i.val,irrelevant _ i.property⟩).val
  let read:=fun x:(i:↥S)→Θ i.val=>(x ⟨a,by simp [S]⟩,x ⟨b,by simp [S]⟩)
  let tested:Set (Θ a×Θ b):={z | |p (shift+c a • freq a z.1+c b • freq b z.2)|≤tol}
  have tm:MeasurableSet tested:=by
    apply measurableSet_le _ measurable_const
    exact continuous_abs.measurable.comp (smooth.continuous.measurable.comp
      ((measurable_const.add (((meas a).comp measurable_fst).const_smul (c a))).add
         (((meas b).comp measurable_snd).const_smul (c b))))
  have coordinates (x:(i:↥S)→Θ i.val):
      (∑i∈m.support,c i • freq i ((e.symm (x,fun i=>(y i).val)) i))=
        shift+c a • freq a (read x).1+c b • freq b (read x).2:=by
    let f:=fun i=>c i • freq i ((e.symm (x,fun i=>(y i).val)) i)
    have ha':a∈S:=by simp [S]
    have hb':b∈S:=by simp [S]
    have haRead:f a=c a • freq a (read x).1:=by
      simp [f,e,read,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,ha']
    have hbRead:f b=c b • freq b (read x).2:=by
      simp [f,e,read,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,hb']
    have ht:(∑i∈tail,f i)=shift:=by
      rw [←Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro i _
      simp [f,e,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,irrelevant i.val i.property]
    have hba:b∈m.support.erase a:=Finset.mem_erase.mpr ⟨ne.symm,hb⟩
    have s₀:=Finset.sum_erase_add _ f ha
    have s₁:=Finset.sum_erase_add _ f hba
    change (∑i∈m.support,f i)=_
    rw [←s₀,←s₁]
    change (∑i∈tail,f i)+f b+f a=_
    rw [ht,haRead,hbRead];abel
  have same:{x:(i:↥S)→Θ i.val | e.symm (x,fun i=>(y i).val)∈bad}=read ⁻¹' tested:=by
    ext x
    change |p _|≤tol ↔ |p _|≤tol
    rw [coordinates x]
  have pres:=two_raw_labels_law Θ μ a b ne
  rw [same,MeasureTheory.measureReal_def,←Measure.map_apply pres.measurable tm,pres.map_eq]
  exact pair shift



/-- The three values encode one negative occurrence, a zero padding
slot, and one positive occurrence of an actual registered letter. -/
private def quarticOccurrenceSign (s:Fin 3):ℤ:=(s.val:ℤ)-1

private def quarticOccurrenceWord {Key:Type*} [DecidableEq Key] (s:Fin 4→Fin 3) (letter:Fin 4→Key):Key→₀ℤ:=
  ∑i:Fin 4,Finsupp.single (letter i) (quarticOccurrenceSign (s i))

private theorem quarticOccurrenceWord_support {Key:Type*} [DecidableEq Key] (s:Fin 4→Fin 3) (letter:Fin 4→Key) :
    (quarticOccurrenceWord s letter).support⊆Finset.univ.image letter := by
  classical
  intro a active
  by_contra absent
  have different(i:Fin 4):letter i≠a:=fun eqn=>absent (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eqn⟩)
  apply (Finsupp.mem_support_iff.mp active)
  simp [quarticOccurrenceWord,Finsupp.finsetSum_apply,Finsupp.single_apply,different]

/-- Every nonzero integer word of total multiplicity at most
four has an encoding using its original registered labels. Repetitions
are genuine occurrences. Zero padding uses a label already present. -/
private theorem quarticOccurrenceWord_of_mass {Key:Type*} [DecidableEq Key] (m:Key→₀ℤ) (nz:m≠0)
    (mass:(∑a∈m.support,|(m a:ℝ)|)≤4) :
    ∃s:Fin 4→Fin 3,∃letter:Fin 4→Key,quarticOccurrenceWord s letter=m ∧
      ∀i,letter i∈m.support := by
  classical
  obtain ⟨base,inside⟩:=Finsupp.support_nonempty_iff.mpr nz
  let Occ:=Σa:↥m.support,Fin (m a.val).natAbs
  let card:=Fintype.card Occ
  let number:=Fintype.equivFin Occ
  have length:card≤4:=by
    have val:(card:ℝ)=∑a∈m.support,|(m a:ℝ)|:=by
      simp only [card,Occ,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
      rw [Finset.sum_coe_sort m.support (fun i : Key => ((m i).natAbs:ℝ))]
      apply Finset.sum_congr rfl
      intro i _
      simpa only [Int.cast_natCast,Int.cast_abs] using
        congrArg (fun t : ℤ => (t : ℝ)) (Int.natCast_natAbs (m i))
    exact_mod_cast (val.trans_le mass)
  let embed:Fin card ↪ Fin 4:=⟨Fin.castLE length,fun a b h=>Fin.ext (congrArg (fun v : Fin 4 => v.val) h)⟩
  let key (i:Fin 4):Key:=if h:i.val<card then (number.symm ⟨i.val,h⟩).1.val else base
  let signOf(a:Key):Fin 3:=if 0≤m a then 2 else 0
  let s (i:Fin 4):Fin 3:=if i.val<card then signOf (key i) else 1
  let term (x:Occ):Key→₀ℤ:=Finsupp.single x.1.val (quarticOccurrenceSign (signOf x.1.val))
  have encoded:quarticOccurrenceWord s key=∑b:Occ,term b:=by
    have activeSlot (b:Fin card):Finsupp.single (key (embed b)) (quarticOccurrenceSign (s (embed b)))=
        term (number.symm b):=by simp [s,key,embed,term,b.isLt]
    have off (b:Fin 4) (_:b∈Finset.univ) (absent:b∉Finset.univ.map embed):
        Finsupp.single (key b) (quarticOccurrenceSign (s b))=0:=by
      have h:¬b.val<card:=fun hb=>absent
        (Finset.mem_map.mpr ⟨⟨b.val,hb⟩,Finset.mem_univ _,Fin.ext rfl⟩)
      simp [s,h,quarticOccurrenceSign]
    unfold quarticOccurrenceWord
    rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.map embed)) off,Finset.sum_map]
    simp only [activeSlot]
    exact number.symm.sum_comp term
  refine ⟨s,key,encoded.trans ?_,?_⟩
  · ext a
    rw [Finsupp.finsetSum_apply]
    dsimp only [Occ]
    rw [Fintype.sum_sigma]
    simp only [term,Finsupp.single_apply]
    by_cases ha:a∈m.support
    · let x:↥m.support:=⟨a,ha⟩
      rw [Finset.sum_eq_single x]
      · dsimp [x]
        simp only [if_pos rfl,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        by_cases positive:0≤m a
        · simp [signOf,positive,quarticOccurrenceSign,Int.natCast_natAbs,abs_of_nonneg positive]
        · simp [signOf,positive,quarticOccurrenceSign,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge positive)]
      · intro b _ hn
        have ne:b.val≠a:=fun eqn=>hn (Subtype.ext eqn)
        simp [ne]
      · simp
    · have every(b:↥m.support):b.val≠a:=fun eqn=>ha (eqn ▸ b.property)
      simp [every,Finsupp.notMem_support_iff.mp ha]
  · intro i
    dsimp only [key]
    split_ifs <;> first | exact (number.symm _).1.property | exact inside


/-- Count *words*, not readings or formal four-tuples. The padding only
uses the original support and introduces no dependency. -/
private theorem incident_bound {Key : Type*} [Fintype Key] [DecidableEq Key]
    (tests : Finset (Key →₀ ℤ)) (zone : Key → Finset Key)
    (size : ∀ m ∈ tests, (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4)
    (visible : ∀ m ∈ tests, ∀ a ∈ m.support, ∀ b ∈ m.support, b ∈ zone a)
    (a : Key) :
    (tests.filter (fun m => a ∈ m.support)).card ≤
      Fintype.card (Fin 4 → Fin 3) * (zone a).card ^ 4 := by
  classical
  let hits := tests.filter (fun m => a ∈ m.support)
  have available (m : ↥hits) :
      ∃ s : Fin 4 → Fin 3, ∃ key : Fin 4 → ↥(zone a),
        quarticOccurrenceWord s (fun i => (key i).val) = m.val := by
    obtain ⟨inside,ha⟩ := Finset.mem_filter.mp m.property
    have nz : m.val ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨a,ha⟩
    obtain ⟨s,letter,equal,sub⟩ := quarticOccurrenceWord_of_mass m.val nz (size m.val inside)
    exact ⟨s, fun i => ⟨letter i,visible m.val inside a ha _ (sub i)⟩,equal⟩
  choose signs address valid using available
  let code := fun m : ↥hits => (signs m,address m)
  have injective : Function.Injective code := by
    intro m t h
    apply Subtype.ext
    exact (valid m).symm.trans ((congrArg
      (fun z : (Fin 4 → Fin 3) × (Fin 4 → ↥(zone a)) =>
        quarticOccurrenceWord z.1 (fun i => (z.2 i).val)) h).trans (valid t))
  have estimate := Fintype.card_le_of_injective code injective
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] using estimate

/-- Remove a one-coordinate ordinary failure only once, even for a
repeated quadratic or quartic harmonic of that coordinate. -/
theorem mixed_window_mass {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (U bad : Set X) (window : MeasurableSet U) (reserve : ℝ≥0)
    (large : (reserve:ℝ≥0∞)+(reserve:ℝ≥0∞) ≤ μ U)
    (small : μ bad ≤ (reserve:ℝ≥0∞)) :
    let W := U \ toMeasurable μ bad
    MeasurableSet W ∧ (reserve:ℝ≥0∞) ≤ μ W ∧ W ⊆ U ∧ Disjoint W bad := by
  intro W
  refine ⟨window.diff (measurableSet_toMeasurable μ bad),?_,fun _ hx => hx.1,?_⟩
  · have cover : U ⊆ W ∪ toMeasurable μ bad := by
      intro x hx
      by_cases hit : x ∈ toMeasurable μ bad
      · exact Or.inr hit
      · exact Or.inl ⟨hx,hit⟩
    have le : (reserve:ℝ≥0∞)+(reserve:ℝ≥0∞) ≤ μ W + (reserve:ℝ≥0∞) :=
      large.trans ((measure_mono cover).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl ((measure_toMeasurable (μ:=μ) bad).trans_le small))))
    have finite := measure_ne_top μ W
    have cost := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite, ENNReal.coe_ne_top⟩) le
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.coe_ne_top,
      ENNReal.toReal_add finite ENNReal.coe_ne_top] at cost
    have low : (reserve:ℝ≥0∞).toReal ≤ (μ W).toReal := by linarith only [cost]
    simpa only [ENNReal.ofReal_toReal ENNReal.coe_ne_top, ENNReal.ofReal_toReal finite] using
      ENNReal.ofReal_le_ofReal low
  · exact Set.disjoint_left.mpr (fun _ hx hb => hx.2 (subset_toMeasurable μ bad hb))
#print axioms mixed_window_mass

/-- One draw of every raw node.  All candidate words and their chart
tests are fixed before the draw.  The same point is reused whenever
its address recurs.  Only events with two distinct surviving labels
are sent to the two-slot conditioning estimate. -/
theorem mixed_draw {Key V I S : Type*} [Fintype Key] [DecidableEq Key]
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (Θ : Key → Type*) [∀ a, MeasurableSpace (Θ a)]
    (μ : ∀ a, Measure (Θ a)) [∀ a, IsFiniteMeasure (μ a)]
    (window forbidden : ∀ a, Set (Θ a)) (opened : ∀ a, MeasurableSet (window a))
    (reserve : ℝ≥0) (rp : 0<reserve)
    (floor : ∀ a, (reserve:ℝ≥0∞)+(reserve:ℝ≥0∞) ≤ μ a (window a))
    (ordinary : ∀ a, μ a (forbidden a) ≤ (reserve:ℝ≥0∞))
    (tests : Finset (Key →₀ ℤ)) (zone : Key → Finset Key)
    (size : ∀ m ∈ tests, (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4)
    (visible : ∀ m ∈ tests, ∀ a ∈ m.support, ∀ b ∈ m.support, b ∈ zone a)
    (cap : ℕ) (localCount : ∀ a, (zone a).card ≤ cap)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare V)
    (basis : (Key →₀ ℤ) → I → StrongDual ℝ V) (rows : (Key →₀ ℤ) → I → S)
    (freq : (Key →₀ ℤ) → ∀ a, Θ a → StrongDual ℝ V)
    (mf : ∀ m ∈ tests, ∀ a, Measurable (freq m a))
    (wave : Key → ℝ) (fast : (Key →₀ ℤ) → ℝ) (tol : ℝ) (price : ℝ≥0)
    (pair : ∀ m ∈ tests,
      let c := fun a => (m a : ℝ)*(fast m/wave a)
      ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧ ∀ shift : StrongDual ℝ V,
        ((μ a).prod (μ b)).real {z | |(nativeRegisteredPencilMatrix tensor (basis m) (rows m)
          (shift + c a • freq m a z.1 + c b • freq m b z.2)).det| ≤ tol} ≤ (price:ℝ))
    (small : Real.exp 1*((price:ℝ)/(reserve:ℝ)^2)*
      ((4*(Fintype.card (Fin 4 → Fin 3)*cap^4):ℕ)+1:ℝ) < 1) :
    ∃ x : ∀ a, Θ a, (∀ a, x a ∈ window a ∧ x a ∉ forbidden a) ∧
      ∀ m ∈ tests, tol < |(nativeRegisteredPencilMatrix tensor (basis m) (rows m)
        (∑ a ∈ m.support, ((m a:ℝ)*(fast m/wave a)) • freq m a (x a))).det| := by
  classical
  let U := fun a => window a \ toMeasurable (μ a) (forbidden a)
  have clipped (a : Key) := mixed_window_mass (μ a) (window a) (forbidden a) (opened a)
    reserve (floor a) (ordinary a)
  have measurableU (a : Key) : MeasurableSet (U a) := (clipped a).1
  have massU (a : Key) : (reserve:ℝ≥0∞) ≤ μ a (U a) := (clipped a).2.1
  let raw := fun a => (μ a).comap ((↑) : U a → Θ a)
  let law := fun a => samplingProbability (raw a)
  have total (a : Key) : raw a univ = μ a (U a) := by
    rw [show raw a univ = μ a (Subtype.val '' (univ:Set (U a))) from
      comap_subtype_coe_apply (measurableU a) (μ a) univ]
    simp
  letI (a : Key) : IsFiniteMeasure (raw a) :=
    ⟨(total a).trans_lt (measure_lt_top (μ a) (U a))⟩
  have rr : (0:ℝ≥0∞)<reserve := by exact_mod_cast rp
  letI (a : Key) : IsProbabilityMeasure (law a) := samplingProbability_univ (raw a)
    ((total a).trans_ne (rr.trans_le (massU a)).ne')
  let Ω := (a : Key) → ↥(U a)
  let source (a : Key) : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun x : Ω => x a) inferInstance
  let distribution := Measure.pi law
  have sourceMeas (a : Key) : source a ≤ (inferInstance : MeasurableSpace Ω) :=
    measurable_iff_comap_le.mp (measurable_pi_apply (X:=fun j => ↥(U j)) a)
  have independent : ProbabilityTheory.iIndep source distribution :=
    (ProbabilityTheory.iIndepFun_iff_iIndep _ _ _).mp
      (ProbabilityTheory.iIndepFun_pi (μ:=law) (X:=fun a => (id : ↥(U a) → ↥(U a)))
        (fun _ => measurable_id.aemeasurable))
  let c := fun (m : Key →₀ ℤ) a => (m a : ℝ)*(fast m/wave a)
  let pencil := fun m ξ => (nativeRegisteredPencilMatrix tensor (basis m) (rows m) ξ).det
  let fail := fun m : Key →₀ ℤ => {x : Ω |
      |pencil m (∑ a ∈ m.support, c m a • freq m a (x a).val)| ≤ tol}
  let hits := fun a => tests.filter (fun m => a ∈ m.support)
  have readable (m : Key →₀ ℤ) (hm : m ∈ tests) :
      MeasurableSet[⨆ a ∈ (m.support : Set Key), source a] (fail m) := by
    let Z := ⨆ a ∈ (m.support : Set Key), source a
    have point (a : Key) (ha : a ∈ m.support) :
        @Measurable Ω (Θ a) Z inferInstance (fun x => (x a).val) := by
      have atSlot : @Measurable Ω ↥(U a) Z inferInstance (fun x => x a) :=
        measurable_iff_comap_le.mpr (le_iSup₂_of_le a ha le_rfl)
      exact measurable_subtype_coe.comp atSlot
    have smooth : ContDiff ℝ ∞ (pencil m) := cluster_registered_smooth tensor (basis m) (rows m)
    letI : MeasurableSpace Ω := Z
    change MeasurableSet {x : Ω | |pencil m
      (∑ a ∈ m.support, c m a • freq m a (x a).val)| ≤ tol}
    apply measurableSet_le _ measurable_const
    exact continuous_abs.measurable.comp (smooth.continuous.measurable.comp
      (Finset.measurable_sum _ (fun a ha => ((mf m hm a).comp (point a ha)).const_smul (c m a))))
  let volumeCap := Fintype.card (Fin 4 → Fin 3)*cap^4
  have incidence (m : Key →₀ ℤ) (hm : m ∈ tests) (a : Key) (ha : a ∈ m.support) :
      m ∈ hits a ∧ (hits a).card ≤ volumeCap + 1 := by
    refine ⟨Finset.mem_filter.mpr ⟨hm,ha⟩,?_⟩
    exact (incident_bound tests zone size visible a).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (localCount a) _)).trans (Nat.le_succ volumeCap))
  have bounded (m : Key →₀ ℤ) (hm : m ∈ tests) : m.support.card ≤ 4 := by
    obtain ⟨a,ha,_⟩ := pair m hm
    obtain ⟨s,key,eq,_⟩ := quarticOccurrenceWord_of_mass m
      (Finsupp.support_nonempty_iff.mp ⟨a,ha⟩) (size m hm)
    rw [←eq]
    exact (Finset.card_le_card (quarticOccurrenceWord_support s key)).trans
      (Finset.card_image_le.trans (by simp))
  have marginal (m : Key →₀ ℤ) (hm : m ∈ tests) :
      distribution.real (fail m) ≤ (price:ℝ)/(reserve:ℝ)^2 := by
    obtain ⟨a,ha,b,hb,ne,paid⟩ := pair m hm
    exact registered_pair_raw_section Θ μ U measurableU reserve rp massU tensor (basis m)
      (rows m) m (c m) (freq m) (mf m hm) a b ha hb ne tol price paid
  have mass := CompactParametrix.finite_local_lemma_avoidance_of_coordinate_incidence
    distribution source sourceMeas independent tests fail (fun m => m.support) hits 4 volumeCap
    ((price:ℝ)/(reserve:ℝ)^2) readable bounded incidence marginal small
  have nz : distribution (⋂ m ∈ tests, (fail m)ᶜ) ≠ 0 := by
    intro zero
    rw [measureReal_def,zero,ENNReal.toReal_zero] at mass
    exact (not_le_of_gt (Real.exp_pos _)) mass
  obtain ⟨x,good⟩ := nonempty_of_measure_ne_zero nz
  refine ⟨fun a => (x a).val,?_,?_⟩
  · intro a
    exact ⟨(x a).property.1,fun h => (x a).property.2 (subset_toMeasurable _ _ h)⟩
  · intro m hm
    exact lt_of_not_ge ((Set.mem_iInter₂.mp good) m hm)
#print axioms mixed_draw


/-- The bank may contain both original and new packets.  The `Fin`
index is the actual rule address, not a letter occurrence.  Different
packets may have different sheet and node counts.  The positive rule and
all its supplied extra moment obligations come from the same prescribed
windows; nothing is re-drawn after the determinant test. -/
theorem mixed_measured_draw {I V J S : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (drawing : ∀ k, NativeMarkSource 96 (k+1) ≃L[ℝ] NativeMarkSource 96 k × ℝ)
    (sheets slots : I → ℕ) (arity : ∀ i, Fin (sheets i) → ℕ)
    (T : I → Type*) [∀ i, NormedAddCommGroup (T i)] [∀ i, InnerProductSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)] (moments : ∀ i, mixedClusterBody drawing (arity i) → T i)
    (reserve : ℝ≥0) (rp : 0 < reserve) (cap : ℕ) (price : ℝ≥0)
    {h : ℝ} (hp : 0<h) (stage : ℕ) (tol : ℝ)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare V) :
    let Key := Σ i, Fin (slots i)
    let Θ := fun a : Key => ↥(mixedClusterBody drawing (arity a.1))
    let μ := fun a : Key => mixedClusterHaar drawing (arity a.1)
    let Rule := fun i => PositiveMomentRule (samplingProbability (mixedClusterHaar drawing (arity i)))
      (moments i) (slots i)
    ∀ (window forbidden : ∀ a, Set (Θ a)) (accepted : ∀ i, Rule i → Prop)
      (tests : Finset (Key →₀ ℤ)) (zone : Key → Finset Key)
      (basis : (Key →₀ ℤ) → J → StrongDual ℝ V) (rows : (Key →₀ ℤ) → J → S)
      (freq : (Key →₀ ℤ) → ∀ a, Θ a → StrongDual ℝ V)
      (wave : Key → ℝ) (fast : (Key →₀ ℤ) → ℝ),
    (∀ a, MeasurableSet (window a)) →
    (∀ a, (reserve:ℝ≥0∞)+(reserve:ℝ≥0∞) ≤ μ a (window a)) →
    (∀ a, μ a (forbidden a) ≤ (reserve:ℝ≥0∞)) →
    (∀ i, ∀ node : Fin (slots i) → mixedClusterBody drawing (arity i),
      (∀ j, node j ∈ window ⟨i,j⟩) → ∃ Q : Rule i, Q.node = node ∧ accepted i Q) →
    (∀ m ∈ tests, 1 < m.support.card) →
    (∀ m ∈ tests, (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4) →
    (∀ m ∈ tests, ∀ a ∈ m.support, ∀ b ∈ m.support, b ∈ zone a) →
    (∀ a, (zone a).card ≤ cap) →
    (∀ m ∈ tests, ∀ a, Measurable (freq m a)) →
    (∀ m ∈ tests, ∀ a ∈ m.support, h^(blockExponent stage+2*fourthExitSlope stage) ≤ wave a ∧
      wave a ≤ h^(blockExponent stage)) →
    (∀ m ∈ tests, ∀ a ∈ m.support, (∀ b ∈ m.support, wave a ≤ wave b) → fast m = wave a) →
    (∀ m ∈ tests, ∀ a ∈ m.support, ∀ b ∈ m.support, a ≠ b →
      (∀ i ∈ m.support, wave a ≤ wave i) →
      let c := fun i => (m i:ℝ)*(wave a/wave i)
      1 ≤ |c a| → h^(2*fourthExitSlope stage) ≤ |c b| → ∀ shift : StrongDual ℝ V,
      ((μ a).prod (μ b)).real {z | |(nativeRegisteredPencilMatrix tensor (basis m) (rows m)
        (shift + c a • freq m a z.1 + c b • freq m b z.2)).det| ≤ tol} ≤ (price:ℝ)) →
    Real.exp 1*((price:ℝ)/(reserve:ℝ)^2)*
      ((4*(Fintype.card (Fin 4 → Fin 3)*cap^4):ℕ)+1:ℝ) < 1 →
    ∃ Q : ∀ i, Rule i,
      let read := fun a : Key => (Q a.1).node a.2
      (∀ i, accepted i (Q i)) ∧
      (∀ a, read a ∈ window a ∧ read a ∉ forbidden a) ∧
      ∀ m ∈ tests, tol < |(nativeRegisteredPencilMatrix tensor (basis m) (rows m)
        (∑ a ∈ m.support, ((m a:ℝ)*(fast m/wave a)) • freq m a (read a))).det| := by
  intro Key Θ μ Rule window forbidden accepted tests zone basis rows freq wave fast
    opened floor ordinary realize several size visible localCount mf band earliest pair small
  letI (a : Key) : IsFiniteMeasure (μ a) := mixedClusterHaar_finite drawing (arity a.1)
  have choosePaid (m : Key →₀ ℤ) (hm : m ∈ tests) :
      let c := fun a => (m a:ℝ)*(fast m/wave a)
      ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧ ∀ shift : StrongDual ℝ V,
        ((μ a).prod (μ b)).real {z | |(nativeRegisteredPencilMatrix tensor (basis m) (rows m)
          (shift + c a • freq m a z.1 + c b • freq m b z.2)).det| ≤ tol} ≤ (price:ℝ) := by
    obtain ⟨a,ha,b,hb,ne,paid⟩ := fourth_site_fastest_pair (e:=blockExponent stage)
      (γ:=fourthExitSlope stage) m wave hp (several m hm) (band m hm) (size m hm)
    have lowest := fun i hi => (paid.2 i hi).1
    rw [earliest m hm a ha lowest]
    exact ⟨a,ha,b,hb,ne,pair m hm a ha b hb ne lowest paid.1 (paid.2 b hb).2.1⟩
  obtain ⟨x,good,hit⟩ := mixed_draw Θ μ window forbidden opened reserve rp floor ordinary
    tests zone size visible cap localCount tensor basis rows freq mf wave fast tol price choosePaid small
  choose Q exactNode valid using fun i =>
    realize i (fun j => x ⟨i,j⟩) (fun j => (good ⟨i,j⟩).1)
  refine ⟨Q,?_⟩
  intro read
  have same : read = x := by
    funext a
    exact congrFun (exactNode a.1) a.2
  rw [same]
  exact ⟨valid,good,hit⟩
#print axioms mixed_measured_draw
end MeasuredCluster
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
