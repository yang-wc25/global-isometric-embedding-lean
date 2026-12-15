import CriticalEmbedding.Convergence.PhysicalAppendedRadialEvent
import CriticalEmbedding.Endpoint.SpatialMaterialRows

/-! Unnormalised raw determinant law for two distinct addresses.  The
angular coordinate is the original compact chart, the last scalar
coordinate is read by the actual split.  Interference remains arbitrary. -/
noncomputable section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module MeasureTheory MeasureTheory.Measure
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GlobalEmbedding.Offline
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch07.Sublevel
open scoped MeasureTheory
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.NewBatch06 GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

/- Parameterising by the actual linear read keeps the original
rectangular pivots as well as the independent extra coordinate. -/
variable (drawing : ∀ k, NativeMarkSource 96 (k+1) ≃L[ℝ] NativeMarkSource 96 k × ℝ)
def mixedSheetBody {k : ℕ} (K : Set (NativeMarkSource 96 k)) : Set (NativeMarkSource 96 (k+1)) :=
  drawing k ⁻¹' (K ×ˢ mixedRadialInterval)

def mixedSheetLaw {k : ℕ} (μ : Measure (NativeMarkSource 96 k)) : Measure (NativeMarkSource 96 (k+1)) :=
  (μ.prod (volume : Measure ℝ)).map (drawing k).symm

theorem mixedSheetLaw_haar {k : ℕ} (μ : Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure] :
    (mixedSheetLaw drawing μ).IsAddHaarMeasure := by
  exact (drawing k).symm.isAddHaarMeasure_map (μ.prod (volume : Measure ℝ))

theorem mixedSheetBody_compact {k : ℕ} {K : Set (NativeMarkSource 96 k)} (hK : IsCompact K) :
    IsCompact (mixedSheetBody drawing K) := by
  exact (drawing k).toHomeomorph.isCompact_preimage.mpr (hK.prod isCompact_Icc)


/-- The newly elected sheet has precisely the product of the original
angular Haar measure and Lebesgue measure on the fixed radial interval.
In particular its angular marginal has the original unnormalised mass. -/
theorem mixedSheetLaw_joint {k : ℕ} (μ : Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure]
    (K : Set (NativeMarkSource 96 k)) (hK : IsCompact K) :
    (compactMaterialHaar (mixedSheetBody drawing K) (mixedSheetLaw drawing μ)).map
      (fun t : mixedSheetBody drawing K => drawing k t.val) =
      (μ.restrict K).prod ((volume : Measure ℝ).restrict mixedRadialInterval) := by
  letI := mixedSheetLaw_haar drawing μ
  let L := drawing k
  have whole := (compactMaterialHaar_spec (mixedSheetBody drawing K) (mixedSheetLaw drawing μ)
    (mixedSheetBody_compact drawing hK)).2
  have pre : L.symm ⁻¹' mixedSheetBody drawing K = K ×ˢ mixedRadialInterval := by
    ext p
    simp [mixedSheetBody,L]
  rw [show (fun t : mixedSheetBody drawing K => drawing k t.val) =
      (L : _ → _) ∘ Subtype.val from rfl,
    ←Measure.map_map L.continuous.measurable measurable_subtype_coe,whole]
  change ((Measure.map L.symm (μ.prod volume)).restrict (mixedSheetBody drawing K)).map L = _
  rw [Measure.restrict_map L.symm.continuous.measurable (mixedSheetBody_compact drawing hK).measurableSet,
    pre,Measure.map_map L.continuous.measurable L.symm.continuous.measurable,
    show (L : _ → _) ∘ L.symm = id from funext L.apply_symm_apply,Measure.map_id,
    Measure.prod_restrict]


/-- Two named sheets from distinct raw labels carry independent
radial coordinates even when those labels belong to a common moment rule.
The exact unnormalised directional Haar masses are retained. -/
theorem mixed_radial_pair_read {k l:ℕ}
    (μ:Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure]
    (ν:Measure (NativeMarkSource 96 l)) [ν.IsAddHaarMeasure]
    (K:Set (NativeMarkSource 96 k)) (L₁:Set (NativeMarkSource 96 l))
    (kc:IsCompact K) (lc:IsCompact L₁) :
    let oldX:=μ.restrict K
    let oldY:=ν.restrict L₁
    let radial:Measure ℝ:=volume.restrict mixedRadialInterval
    let input:Measure (mixedSheetBody drawing K × mixedSheetBody drawing L₁):=
      (compactMaterialHaar (mixedSheetBody drawing K) (mixedSheetLaw drawing μ)).prod
        (compactMaterialHaar (mixedSheetBody drawing L₁) (mixedSheetLaw drawing ν))
    MeasurePreserving (fun z:mixedSheetBody drawing K×mixedSheetBody drawing L₁=>
      let x:=drawing k z.1.val
      let y:=drawing l z.2.val
      ((x.1,y.1),(x.2,y.2))) input ((oldX.prod oldY).prod (radial.prod radial)) := by
  intro oldX oldY radial input
  letI hx : IsFiniteMeasure oldX:=⟨by change μ.restrict K univ < ⊤;rw [Measure.restrict_apply_univ];exact kc.measure_lt_top⟩
  letI hy : IsFiniteMeasure oldY:=⟨by change ν.restrict L₁ univ < ⊤;rw [Measure.restrict_apply_univ];exact lc.measure_lt_top⟩
  letI hr : IsProbabilityMeasure radial:=⟨by change volume.restrict mixedRadialInterval univ=1; rw [Measure.restrict_apply_univ,mixedRadialInterval_mass]⟩
  letI:=mixedSheetLaw_haar drawing μ
  letI:=mixedSheetLaw_haar drawing ν
  letI:= (compactMaterialHaar_spec _ (mixedSheetLaw drawing μ) (mixedSheetBody_compact drawing kc)).1
  letI:= (compactMaterialHaar_spec _ (mixedSheetLaw drawing ν) (mixedSheetBody_compact drawing lc)).1
  have px:MeasurePreserving (fun z:mixedSheetBody drawing K=>drawing k z.val)
      (compactMaterialHaar _ (mixedSheetLaw drawing μ)) (oldX.prod radial):=
    ⟨(drawing k).continuous.measurable.comp measurable_subtype_coe,mixedSheetLaw_joint drawing μ K kc⟩
  have py:MeasurePreserving (fun z:mixedSheetBody drawing L₁=>drawing l z.val)
      (compactMaterialHaar _ (mixedSheetLaw drawing ν)) (oldY.prod radial):=
    ⟨(drawing l).continuous.measurable.comp measurable_subtype_coe,mixedSheetLaw_joint drawing ν L₁ lc⟩
  have sw:MeasurePreserving Prod.swap (radial.prod oldY) (oldY.prod radial):=Measure.measurePreserving_swap
  letI : SFinite (oldY.prod radial) := Measure.prod.instSFinite (μ := oldY) (ν := radial)
  letI : SFinite (radial.prod oldY) := Measure.prod.instSFinite (μ := radial) (ν := oldY)
  letI : SFinite (radial.prod (oldY.prod radial)) :=
    Measure.prod.instSFinite (μ := radial) (ν := oldY.prod radial)
  letI : SFinite ((radial.prod oldY).prod radial) :=
    Measure.prod.instSFinite (μ := radial.prod oldY) (ν := radial)
  have x1:=measurePreserving_prodAssoc oldX radial (oldY.prod radial)
  have x2:=(MeasurePreserving.id oldX).prod
    ((measurePreserving_prodAssoc radial oldY radial).symm MeasurableEquiv.prodAssoc)
  have x3:=(MeasurePreserving.id oldX).prod (sw.prod (MeasurePreserving.id radial))
  have x4:=(MeasurePreserving.id oldX).prod (measurePreserving_prodAssoc oldY radial radial)
  have x5:=(measurePreserving_prodAssoc oldX oldY (radial.prod radial)).symm MeasurableEquiv.prodAssoc
  exact x5.comp (x4.comp (x3.comp (x2.comp (x1.comp (px.prod py)))))


open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
private theorem mixed_hessian_scale {V W:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (Q:QuadraticForm ℝ V) (chart:(ℝ×W)→ₗ[ℝ]V) (s:ℝ) :
    homogeneousCoefficientNorm ((s • Q).comp chart)=|s| * homogeneousCoefficientNorm (Q.comp chart) := by
  let B:=(homogeneousCoordinateEquiv W).symm.toLinearEquiv.toLinearMap
  have q : ((s • Q).comp chart).comp B=s • ((Q.comp chart).comp B) := by
    ext z
    rfl
  change ‖quadraticCoefficientFunctional (((s • Q).comp chart).comp B)‖=
    |s| * ‖quadraticCoefficientFunctional ((Q.comp chart).comp B)‖
  rw [q]
  change ‖quadraticCoefficientLinearMap _ (s • _)‖=_
  rw [map_smul,norm_smul,Real.norm_eq_abs] <;> rfl

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- The registered determinant pays for both true augmented sheets. The
directional estimate uses the second sheet's original quadratic sublevel
law. Interference and the signs of the two labels stay arbitrary. -/
theorem mixed_sheet_haar_bound {V W S I:Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {k l:ℕ} (μ:Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure]
    (ν:Measure (NativeMarkSource 96 l)) [ν.IsAddHaarMeasure]
    (K:Set (NativeMarkSource 96 k)) (L₁:Set (NativeMarkSource 96 l)) (kc:IsCompact K) (lc:IsCompact L₁)
    (j:S≃ₗ[ℝ]SymmetricSquare V) (basis:I→StrongDual ℝ V) (rows:I→S) (two:2≤Fintype.card I)
    (u:NativeMarkSource 96 k→StrongDual ℝ V) (v:NativeMarkSource 96 l→StrongDual ℝ V)
    (hu:Measurable u) (hv:Measurable v) (chart:(ℝ×W)≃L[ℝ]StrongDual ℝ V)
    (shift:StrongDual ℝ V) (c₁ c₂:ℝ) {h η ρ a r κ gain:ℝ} (hp:0<h)
    (scale:0<ρ) (positive:0<a) (small:a≤r) (floor:0<κ) (nonneg:0≤gain)
    (first:1≤|c₁|) (second:ρ≤|c₂|) {C ε:ℝ} {order:ℕ} (tested:h^(η/2)<ε)
    (quadratics:∀Q:QuadraticForm ℝ (StrongDual ℝ V),homogeneousCoefficientNorm (Q.comp chart.toLinearMap)=1 →
      ∀t:ℝ,0<t→t<ε→ν {y∈L₁ | |Q (v y)| ≤ t} ≤
        ENNReal.ofReal ((a^finrank ℝ (NativeMarkSource 96 l))⁻¹)*ENNReal.ofReal (C*t^((order:ℝ)⁻¹))) :
    let p:=fun ξ=>(nativeRegisteredPencilMatrix j basis rows ξ).det
    (∀x∈K,2*κ≤homogeneousCoefficientNorm
      ((LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ p) (u x)).toLinearMap₁₂).comp chart.toLinearMap)) →
    let α:=fun t:ℝ=>1+a*(t+1/2)
    let law₁:=compactMaterialHaar (mixedSheetBody drawing K) (mixedSheetLaw drawing μ)
    let law₂:=compactMaterialHaar (mixedSheetBody drawing L₁) (mixedSheetLaw drawing ν)
    let C₁:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant
      (Fintype.card I) (1+r) (1+r)
    (law₁.prod law₂) {z:mixedSheetBody drawing K×mixedSheetBody drawing L₁ |
      let x:=drawing k z.1.val
      let y:=drawing l z.2.val
      |p (shift+(α x.2*c₁) • u x.1+(α y.2*c₂) • v y.1)| ≤ gain*ρ^2*h^η} ≤
      μ K*(ENNReal.ofReal ((a^finrank ℝ (NativeMarkSource 96 l))⁻¹)*
          ENNReal.ofReal (C*(h^(η/2))^((order:ℝ)⁻¹)))+
      (μ K*ν L₁)*ENNReal.ofReal (a⁻¹^2*(C₁*gain/κ)^(((2*Fintype.card I:ℕ):ℝ)⁻¹)*
        h^(η/(4*(Fintype.card I:ℝ)))) := by
  classical
  intro p normed α law₁ law₂ C₁
  let X:=NativeMarkSource 96 k
  let Y:=NativeMarkSource 96 l
  let weak:Set (X×Y):={z | |(fderiv ℝ (fderiv ℝ p) (u z.1) (v z.2)) (v z.2)|<2*κ*h^(η/2)}
  let event:Set ((X×Y)×(ℝ×ℝ)):={z | |p (shift+(α z.2.1*c₁) • u z.1.1+
      (α z.2.2*c₂) • v z.1.2)| ≤ gain*ρ^2*h^η}
  let angularFee:=ENNReal.ofReal ((a^finrank ℝ Y)⁻¹)*ENNReal.ofReal (C*(h^(η/2))^((order:ℝ)⁻¹))
  have entry (i l:I) : ContDiff ℝ ∞ (fun z => nativeRegisteredPencilMatrix j basis rows z i l) := by
    let col : S →L[ℝ] V := contractionKernelCovectorOperator j.toLinearMap (basis l)
    change ContDiff ℝ ∞ (fun ξ : StrongDual ℝ V => ξ (col (rows i)))
    have cov : ContDiff ℝ ∞ (fun ξ : StrongDual ℝ V => ξ) := contDiff_id
    exact cov.clm_apply contDiff_const
  have sm:ContDiff ℝ ∞ p:=by
    have smoothProd (σ : Equiv.Perm I) (s : Finset I) :
        ContDiff ℝ ∞ (fun z => ∏ i ∈ s, nativeRegisteredPencilMatrix j basis rows z (σ i) i) := by
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : StrongDual ℝ V => (1 : ℝ)))
      | insert i s hi ih => simpa only [Finset.prod_insert hi] using (entry (σ i) i).mul ih
    dsimp only [p]
    simp_rw [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (smoothProd σ Finset.univ)
  have hes:=((sm.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuous
  have weakMeas:MeasurableSet weak:=by
    apply measurableSet_lt _ measurable_const
    have read:Continuous (fun z:StrongDual ℝ V × StrongDual ℝ V =>
        (fderiv ℝ (fderiv ℝ p) z.1 z.2) z.2):=
      ((hes.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
    exact continuous_abs.measurable.comp (read.measurable.comp
      ((hu.comp measurable_fst).prodMk (hv.comp measurable_snd)))
  have eventMeas:MeasurableSet event:=by
    apply measurableSet_le _ measurable_const
    apply continuous_abs.measurable.comp
    apply sm.continuous.measurable.comp
    dsimp [α]
    fun_prop
  have conditioned:∀ᵐ x ∂μ.restrict K,ν.restrict L₁ (Prod.mk x ⁻¹' weak)≤angularFee:=by
    filter_upwards [ae_restrict_mem kc.measurableSet] with x hx
    let Q:QuadraticForm ℝ (StrongDual ℝ V):=LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ p) (u x)).toLinearMap₁₂
    let normQ:=homogeneousCoefficientNorm (Q.comp chart.toLinearMap)
    have above:2*κ≤normQ:=normed x hx
    have normPos:0<normQ:=(mul_pos (by norm_num) floor).trans_le above
    have normalized:homogeneousCoefficientNorm ((normQ⁻¹ • Q).comp chart.toLinearMap)=1:=by
      rw [mixed_hessian_scale,abs_of_pos (inv_pos.mpr normPos)]
      exact inv_mul_cancel₀ normPos.ne'
    have smallEvent: (Prod.mk x ⁻¹' weak)∩L₁ ⊆ {y∈L₁ | |(normQ⁻¹ • Q) (v y)| ≤ h^(η/2)}:=by
      rintro y ⟨inside,hL⟩
      refine ⟨hL,?_⟩
      have vsmall:|Q (v y)|<2*κ*h^(η/2):=inside
      change |normQ⁻¹*Q (v y)| ≤ _
      rw [abs_mul,abs_of_pos (inv_pos.mpr normPos),←div_eq_inv_mul]
      exact (div_le_iff₀ normPos).mpr
        (by nlinarith only [vsmall.le,mul_le_mul_of_nonneg_right above (Real.rpow_nonneg hp.le (η/2))])
    have weakX : MeasurableSet (Prod.mk x ⁻¹' weak) :=
      (show Measurable (Prod.mk x : Y → X × Y) from measurable_const.prodMk measurable_id) weakMeas
    rw [Measure.restrict_apply weakX]
    exact (measure_mono smallEvent).trans (quadratics _ normalized _ (Real.rpow_pos_of_pos hp _) tested)
  letI : IsFiniteMeasure (μ.restrict K):=⟨by rw [Measure.restrict_apply_univ];exact kc.measure_lt_top⟩
  letI : IsFiniteMeasure (ν.restrict L₁):=⟨by rw [Measure.restrict_apply_univ];exact lc.measure_lt_top⟩
  let radial:Measure ℝ:=volume.restrict mixedRadialInterval
  have total:=mixed_two_angular_cost (μ.restrict K) (ν.restrict L₁)
    j basis rows two u v shift c₁ c₂ hp scale positive small floor nonneg first second angularFee
    weakMeas eventMeas conditioned
  let read:=fun z:mixedSheetBody drawing K×mixedSheetBody drawing L₁=>
    let x:=drawing k z.1.val
    let y:=drawing l z.2.val
    ((x.1,y.1),(x.2,y.2))
  have pres:=mixed_radial_pair_read drawing μ ν K L₁ kc lc
  change (law₁.prod law₂) (read ⁻¹' event)≤_
  rw [←Measure.map_apply pres.measurable eventMeas,pres.map_eq]
  simpa only [Measure.restrict_apply_univ] using total
#print axioms mixedSheetLaw_joint
#print axioms mixed_radial_pair_read
#print axioms mixed_sheet_haar_bound

/-- Pair input for a restricted test: the two carriers are the actual
angular labels rescaled by their own reserved radii.  The common bill
may depend on the two source laws, but not on interference. -/
theorem mixed_registered_radial_raw {V W S I:Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {k l:ℕ} (μ:Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure]
    (ν:Measure (NativeMarkSource 96 l)) [ν.IsAddHaarMeasure]
    (K:Set (NativeMarkSource 96 k)) (L₁:Set (NativeMarkSource 96 l)) (kc:IsCompact K) (lc:IsCompact L₁)
    (j:S≃ₗ[ℝ]SymmetricSquare V) (basis:I→StrongDual ℝ V) (rows:I→S) (two:2≤Fintype.card I)
    (u:NativeMarkSource 96 k→StrongDual ℝ V) (v:NativeMarkSource 96 l→StrongDual ℝ V)
    (hu:Measurable u) (hv:Measurable v) (chart:(ℝ×W)≃L[ℝ]StrongDual ℝ V)
    {n stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (c₁ c₂ : ℝ) {h R κ gain : ℝ} (hp : 0<h) (small : h≤1)
    (radius : 0<R) (floor : 0<κ) (nonneg : 0≤gain)
    (first : 1≤|c₁|) (second : h^(2*fourthExitSlope stage)≤|c₂|)
    {C ε : ℝ} {order : ℕ} (tested : h^(par.η/2)<ε) (fee : ℝ≥0) :
    let p := fun ξ => (nativeRegisteredPencilMatrix j basis rows ξ).det
    let a := R*h^par.β
    let α := fun t:ℝ => 1+a*(t+1/2)
    let law₁ := compactMaterialHaar (mixedSheetBody drawing K) (mixedSheetLaw drawing μ)
    let law₂ := compactMaterialHaar (mixedSheetBody drawing L₁) (mixedSheetLaw drawing ν)
    let freq₁ := fun x : mixedSheetBody drawing K =>
      α (drawing k x.val).2 • u (drawing k x.val).1
    let freq₂ := fun y : mixedSheetBody drawing L₁ =>
      α (drawing l y.val).2 • v (drawing l y.val).1
    let C₀ := bivariateCoefficientLengthConstant (Fintype.card I) (1+R) (1+R)
    (∀Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp chart.toLinearMap)=1 →
      ∀t:ℝ, 0<t → t<ε → ν {y∈L₁ | |Q (v y)| ≤ t} ≤
        ENNReal.ofReal ((a^finrank ℝ (NativeMarkSource 96 l))⁻¹)*ENNReal.ofReal (C*t^((order:ℝ)⁻¹))) →
    (∀x∈K, 2*κ ≤ homogeneousCoefficientNorm
      ((LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ p) (u x)).toLinearMap₁₂).comp chart.toLinearMap)) →
    μ K * (ENNReal.ofReal ((a^finrank ℝ (NativeMarkSource 96 l))⁻¹) *
          ENNReal.ofReal (C*(h^(par.η/2))^((order:ℝ)⁻¹))) +
      (μ K*ν L₁) * ENNReal.ofReal
        (R⁻¹^2*(C₀*gain/κ)^(((2*Fintype.card I:ℕ):ℝ)⁻¹) *
          h^(par.η/(4*(Fintype.card I:ℝ))-2*par.β)) ≤ (fee:ℝ≥0∞) →
    Measurable freq₁ ∧ Measurable freq₂ ∧
      ∀ shift:StrongDual ℝ V, (law₁.prod law₂).real
        {z | |p (shift + c₁ • freq₁ z.1 + c₂ • freq₂ z.2)| ≤
          gain*h^(par.η+4*fourthExitSlope stage)} ≤ (fee:ℝ) := by
  intro p a α law₁ law₂ freq₁ freq₂ C₀ quadratics normed invoice
  have rate : 0<a := mul_pos radius (Real.rpow_pos_of_pos hp _)
  have top : a≤R := mul_le_of_le_one_right radius.le
    (Real.rpow_le_one hp.le small par.beta_pos.le)
  refine ⟨?_,?_,?_⟩
  · have coord : Measurable (fun x : mixedSheetBody drawing K => drawing k x.val) :=
      (drawing k).continuous.measurable.comp measurable_subtype_coe
    exact ((show Measurable α by dsimp only [α]; fun_prop).comp
      (measurable_snd.comp coord)).smul (hu.comp (measurable_fst.comp coord))
  · have coord : Measurable (fun x : mixedSheetBody drawing L₁ => drawing l x.val) :=
      (drawing l).continuous.measurable.comp measurable_subtype_coe
    exact ((show Measurable α by dsimp only [α]; fun_prop).comp
      (measurable_snd.comp coord)).smul (hv.comp (measurable_fst.comp coord))
  intro shift
  have bound := mixed_sheet_haar_bound drawing μ ν K L₁ kc lc j basis rows two u v hu hv chart
    shift c₁ c₂ hp (Real.rpow_pos_of_pos hp _) rate top floor nonneg first second
    tested quadratics normed
  have settle : R⁻¹^2*(C₀*gain/κ)^(((2*Fintype.card I:ℕ):ℝ)⁻¹) *
      h^(par.η/(4*(Fintype.card I:ℝ))-2*par.β) =
      a⁻¹^2*(C₀*gain/κ)^(((2*Fintype.card I:ℕ):ℝ)⁻¹)*h^(par.η/(4*(Fintype.card I:ℝ))) := by
    dsimp only [a]
    rw [Real.rpow_sub hp, show 2*par.β = par.β*(2:ℕ) by push_cast; ring,
      Real.rpow_mul_natCast hp.le]
    simp only [_root_.mul_inv_rev, mul_pow, ← inv_pow, div_eq_mul_inv]
    ring
  rw [settle] at invoice
  have equal : gain*(h^(2*fourthExitSlope stage))^2*h^par.η =
      gain*h^(par.η+4*fourthExitSlope stage) := by
    rw [mul_assoc,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    congr 2
    push_cast
    ring
  have eq : {z : mixedSheetBody drawing K × mixedSheetBody drawing L₁ |
      |p (shift+c₁ • freq₁ z.1+c₂ • freq₂ z.2)| ≤ gain*h^(par.η+4*fourthExitSlope stage)} =
      {z : mixedSheetBody drawing K × mixedSheetBody drawing L₁ |
        let x := drawing k z.1.val
        let y := drawing l z.2.val
        |p (shift+(α x.2*c₁) • u x.1+(α y.2*c₂) • v y.1)| ≤
          gain*(h^(2*fourthExitSlope stage))^2*h^par.η} := by
    have rotate (c t : ℝ) (ξ : StrongDual ℝ V) : c • t • ξ = (t*c) • ξ :=
      (smul_smul c t ξ).trans (congrArg (fun a : ℝ => a • ξ) (mul_comm c t))
    ext z
    simp only [Set.mem_setOf_eq, freq₁, freq₂, rotate, equal]
  rw [eq]
  simpa only [measureReal_def,ENNReal.coe_toReal] using
    ENNReal.toReal_mono ENNReal.coe_ne_top (bound.trans invoice)
#print axioms mixed_registered_radial_raw


/-- Full, not normalised, joint node.  Here the type is definitionally
the old moment body at the actual radial split. -/
abbrev mixedClusterBody {k : ℕ} (arity : Fin k → ℕ) :=
  Set.univ.pi (fun i => mixedSheetBody drawing (nativeSamplingUnitBall (arity i)))

def mixedClusterHaar {k : ℕ} (arity : Fin k → ℕ) : Measure (mixedClusterBody drawing arity) :=
  compactMaterialHaar (mixedClusterBody drawing arity) (Measure.pi
    (fun i => mixedSheetLaw drawing (volume : Measure (NativeMarkSource 96 (arity i)))))

def mixedClusterSheet {k : ℕ} (arity : Fin k → ℕ) (i : Fin k) (z : mixedClusterBody drawing arity) :
    mixedSheetBody drawing (nativeSamplingUnitBall (arity i)) :=
  ⟨z.val i,z.property i (mem_univ i)⟩

theorem mixedClusterSheet_continuous {k : ℕ} (arity : Fin k → ℕ) (i : Fin k) :
    Continuous (mixedClusterSheet drawing arity i) :=
  ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

def mixedClusterRest {k : ℕ} (arity : Fin k → ℕ) (i : Fin k) : ℝ≥0∞ :=
  ∏ j ∈ Finset.univ.erase i, mixedSheetLaw drawing (volume : Measure (NativeMarkSource 96 (arity j)))
    (mixedSheetBody drawing (nativeSamplingUnitBall (arity j)))

/-- The exact unnormalised volume on all three original pivot blocks
and on the original free column. -/
theorem mixedMarkHaar (k : ℕ) : (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure := by
  change (volume : Measure (((Fin (96-2) → Fin (96-2) → ℝ) ×
    (Fin (96-2) → Fin 2 → ℝ) × (Fin 2 → Fin (96-2) → ℝ)) × (Fin k → ℝ))).IsAddHaarMeasure
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.volume_eq_prod]
  infer_instance

attribute [local instance] mixedMarkHaar

theorem mixedClusterHaar_finite {k : ℕ} (arity : Fin k → ℕ) :
    IsFiniteMeasure (mixedClusterHaar drawing arity) := by
  let law := fun i : Fin k => mixedSheetLaw drawing (volume : Measure (NativeMarkSource 96 (arity i)))
  letI (i : Fin k) : (law i).IsAddHaarMeasure := mixedSheetLaw_haar drawing volume
  exact (compactMaterialHaar_spec (mixedClusterBody drawing arity) (Measure.pi law)
    (isCompact_univ_pi (fun i => mixedSheetBody_compact drawing
      (nativeSamplingUnitBall_compact (arity i))))).1

/-- Projection of the full Haar node onto one actual angular column.
No assumption of equal masses (or of nonzero unused masses). -/
theorem mixed_cluster_marginal {k : ℕ} (arity : Fin k → ℕ) (i : Fin k) :
    (mixedClusterHaar drawing arity).map (mixedClusterSheet drawing arity i) =
      mixedClusterRest drawing arity i •
        compactMaterialHaar (mixedSheetBody drawing (nativeSamplingUnitBall (arity i)))
          (mixedSheetLaw drawing (volume : Measure (NativeMarkSource 96 (arity i)))) := by
  let Y := fun j => NativeMarkSource 96 (arity j+1)
  let law := fun j : Fin k => mixedSheetLaw drawing (volume : Measure (NativeMarkSource 96 (arity j)))
  let body := fun j : Fin k => mixedSheetBody drawing (nativeSamplingUnitBall (arity j))
  letI (j : Fin k) : (law j).IsAddHaarMeasure := mixedSheetLaw_haar drawing volume
  have compact (j : Fin k) : IsCompact (body j) :=
    mixedSheetBody_compact drawing (nativeSamplingUnitBall_compact (arity j))
  let K := mixedClusterBody drawing arity
  let σ := compactMaterialHaar K (Measure.pi law)
  let pr := mixedClusterSheet drawing arity i
  have emb := MeasurableEmbedding.subtype_coe (compact i).measurableSet
  have whole := (compactMaterialHaar_spec K (Measure.pi law) (isCompact_univ_pi compact)).2
  have one := (compactMaterialHaar_spec (body i) (law i) (compact i)).2
  let c := mixedClusterRest drawing arity i
  have ids : (Subtype.val : body i → Y i) ∘ pr =
      (Function.eval i : ((j : Fin k) → Y j) → Y i) ∘
        (Subtype.val : K → ((j : Fin k) → Y j)) := rfl
  have image : ((σ.map pr).map (Subtype.val : body i → Y i)) =
      c • (law i).restrict (body i) := by
    rw [Measure.map_map emb.measurable (mixedClusterSheet_continuous drawing arity i).measurable,
      ids, ← Measure.map_map (measurable_pi_apply i) measurable_subtype_coe, whole]
    change ((Measure.pi law).restrict (Set.univ.pi body)).map (Function.eval i) = _
    rw [Measure.restrict_pi_pi, Measure.pi_map_eval]
    simp only [Measure.restrict_apply_univ,c,mixedClusterRest,law,body]
  apply emb.map_injective
  rw [Measure.map_smul _ emb.measurable.aemeasurable, one]
  exact image
#print axioms mixed_cluster_marginal

theorem mixed_cluster_pair_law {k l:ℕ} (arity:Fin k→ℕ) (other:Fin l→ℕ) (i:Fin k) (j:Fin l)
    (event:Set (mixedSheetBody drawing (nativeSamplingUnitBall (arity i))×
      mixedSheetBody drawing (nativeSamplingUnitBall (other j)))) (meas:MeasurableSet event) :
    let μ:=compactMaterialHaar (mixedSheetBody drawing (nativeSamplingUnitBall (arity i)))
      (mixedSheetLaw drawing (volume:Measure (NativeMarkSource 96 (arity i))))
    let ν:=compactMaterialHaar (mixedSheetBody drawing (nativeSamplingUnitBall (other j)))
      (mixedSheetLaw drawing (volume:Measure (NativeMarkSource 96 (other j))))
    ((mixedClusterHaar drawing arity).prod (mixedClusterHaar drawing other))
      (Prod.map (mixedClusterSheet drawing arity i) (mixedClusterSheet drawing other j) ⁻¹' event)=
      (mixedClusterRest drawing arity i*mixedClusterRest drawing other j)*((μ.prod ν) event) := by
  intro μ ν
  letI := mixedClusterHaar_finite drawing arity
  letI := mixedClusterHaar_finite drawing other
  letI:=mixedSheetLaw_haar drawing (volume:Measure (NativeMarkSource 96 (arity i)))
  letI:=mixedSheetLaw_haar drawing (volume:Measure (NativeMarkSource 96 (other j)))
  letI:IsFiniteMeasure μ:=(compactMaterialHaar_spec _ _ (mixedSheetBody_compact drawing
    (nativeSamplingUnitBall_compact (arity i)))).1
  letI:IsFiniteMeasure ν:=(compactMaterialHaar_spec _ _ (mixedSheetBody_compact drawing
    (nativeSamplingUnitBall_compact (other j)))).1
  have hi:Measurable (mixedClusterSheet drawing arity i):=(mixedClusterSheet_continuous drawing arity i).measurable
  have hj:Measurable (mixedClusterSheet drawing other j):=(mixedClusterSheet_continuous drawing other j).measurable
  rw [←Measure.map_apply (hi.prodMap hj) meas,
    ←Measure.map_prod_map _ _ hi hj,mixed_cluster_marginal,mixed_cluster_marginal,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.smul_apply,smul_eq_mul]


theorem mixed_cluster_pair_price {k l:ℕ} (arity:Fin k→ℕ) (other:Fin l→ℕ) (i:Fin k) (j:Fin l)
    (E:Set (mixedSheetBody drawing (nativeSamplingUnitBall (arity i))×mixedSheetBody drawing (nativeSamplingUnitBall (other j)))) :
    let μ:=compactMaterialHaar (mixedSheetBody drawing (nativeSamplingUnitBall (arity i)))
      (mixedSheetLaw drawing (volume:Measure (NativeMarkSource 96 (arity i))))
    let ν:=compactMaterialHaar (mixedSheetBody drawing (nativeSamplingUnitBall (other j)))
      (mixedSheetLaw drawing (volume:Measure (NativeMarkSource 96 (other j))))
    ((mixedClusterHaar drawing arity).prod (mixedClusterHaar drawing other)).real
      (Prod.map (mixedClusterSheet drawing arity i) (mixedClusterSheet drawing other j) ⁻¹' E)≤
      ((mixedClusterRest drawing arity i).toReal*(mixedClusterRest drawing other j).toReal)*(μ.prod ν).real E := by
  intro μ ν
  letI := mixedClusterHaar_finite drawing arity
  letI := mixedClusterHaar_finite drawing other
  apply (measureReal_mono (Set.preimage_mono (f:=Prod.map (mixedClusterSheet drawing arity i) (mixedClusterSheet drawing other j))
    (subset_toMeasurable (μ.prod ν) E))).trans_eq
  have mass : (μ.prod ν) (toMeasurable (μ.prod ν) E)=(μ.prod ν) E := by
    rw [measure_toMeasurable]
  have exactMass := mixed_cluster_pair_law drawing arity other i j
    (toMeasurable (μ.prod ν) E) (measurableSet_toMeasurable _ _)
  change _ = _ * ((μ.prod ν) (toMeasurable (μ.prod ν) E)) at exactMass
  rw [mass] at exactMass
  simpa only [measureReal_def,ENNReal.toReal_mul] using congrArg ENNReal.toReal exactMass

/-- Go from the two projected sheets to the actual two full unreduced
nodes. The unused coordinates are integrated with their original masses,
not assigned independent extra trials or replaced by probabilities. -/
theorem mixed_registered_radial_pair {V W S I:Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {p₁ p₂ : ℕ} (arity : Fin p₁ → ℕ) (other : Fin p₂ → ℕ) (i₁ : Fin p₁) (i₂ : Fin p₂)
    (j:S≃ₗ[ℝ]SymmetricSquare V) (basis:I→StrongDual ℝ V) (rows:I→S) (two:2≤Fintype.card I)
    (u:NativeMarkSource 96 (arity i₁)→StrongDual ℝ V) (v:NativeMarkSource 96 (other i₂)→StrongDual ℝ V)
    (hu:Measurable u) (hv:Measurable v) (chart:(ℝ×W)≃L[ℝ]StrongDual ℝ V)
    {n stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (c₁ c₂ : ℝ) {h R κ gain : ℝ} (hp : 0<h) (small : h≤1)
    (radius : 0<R) (floor : 0<κ) (nonneg : 0≤gain)
    (first : 1≤|c₁|) (second : h^(2*fourthExitSlope stage)≤|c₂|)
    {C ε : ℝ} {order : ℕ} (tested : h^(par.η/2)<ε) (fee pair : ℝ≥0) :
    let k := arity i₁
    let l := other i₂
    let μ : Measure (NativeMarkSource 96 k) := volume
    let ν : Measure (NativeMarkSource 96 l) := volume
    let K := nativeSamplingUnitBall k
    let L₁ := nativeSamplingUnitBall l
    let p := fun ξ => (nativeRegisteredPencilMatrix j basis rows ξ).det
    let a := R*h^par.β
    let α := fun t:ℝ => 1+a*(t+1/2)
    let law₁ := compactMaterialHaar (mixedSheetBody drawing K) (mixedSheetLaw drawing μ)
    let law₂ := compactMaterialHaar (mixedSheetBody drawing L₁) (mixedSheetLaw drawing ν)
    let freq₁ := fun x : mixedSheetBody drawing K =>
      α (drawing k x.val).2 • u (drawing k x.val).1
    let freq₂ := fun y : mixedSheetBody drawing L₁ =>
      α (drawing l y.val).2 • v (drawing l y.val).1
    let C₀ := bivariateCoefficientLengthConstant (Fintype.card I) (1+R) (1+R)
    (∀Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp chart.toLinearMap)=1 →
      ∀t:ℝ, 0<t → t<ε → ν {y∈L₁ | |Q (v y)| ≤ t} ≤
        ENNReal.ofReal ((a^finrank ℝ (NativeMarkSource 96 (other i₂)))⁻¹)*ENNReal.ofReal (C*t^((order:ℝ)⁻¹))) →
    (∀x∈K, 2*κ ≤ homogeneousCoefficientNorm
      ((LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ p) (u x)).toLinearMap₁₂).comp chart.toLinearMap)) →
    μ K * (ENNReal.ofReal ((a^finrank ℝ (NativeMarkSource 96 (other i₂)))⁻¹) *
          ENNReal.ofReal (C*(h^(par.η/2))^((order:ℝ)⁻¹))) +
      (μ K*ν L₁) * ENNReal.ofReal
        (R⁻¹^2*(C₀*gain/κ)^(((2*Fintype.card I:ℕ):ℝ)⁻¹) *
          h^(par.η/(4*(Fintype.card I:ℝ))-2*par.β)) ≤ (fee:ℝ≥0∞) →
    (mixedClusterRest drawing arity i₁).toReal * (mixedClusterRest drawing other i₂).toReal *
        (fee:ℝ) ≤ (pair:ℝ) →
    let u₀ := freq₁ ∘ mixedClusterSheet drawing arity i₁
    let v₀ := freq₂ ∘ mixedClusterSheet drawing other i₂
    Measurable u₀ ∧ Measurable v₀ ∧ ∀ shift : StrongDual ℝ V,
    ((mixedClusterHaar drawing arity).prod (mixedClusterHaar drawing other)).real
      {z | |p (shift+c₁ • u₀ z.1+c₂ • v₀ z.2)| ≤ gain*h^(par.η+4*fourthExitSlope stage)} ≤
      (pair:ℝ) := by
  intro k l μ ν K L₁ p a α law₁ law₂ freq₁ freq₂ C₀ quadratics normed invoice rest u₀ v₀
  obtain ⟨mf,mg,raw⟩ := mixed_registered_radial_raw drawing μ ν K L₁
    (nativeSamplingUnitBall_compact k) (nativeSamplingUnitBall_compact l)
    j basis rows two u v hu hv chart par c₁ c₂ hp small radius floor nonneg first second tested fee
    quadratics normed invoice
  refine ⟨mf.comp (mixedClusterSheet_continuous drawing arity i₁).measurable,
    mg.comp (mixedClusterSheet_continuous drawing other i₂).measurable,?_⟩
  intro shift
  let E₀ : Set (mixedSheetBody drawing K × mixedSheetBody drawing L₁) :=
    {z | |p (shift+c₁ • freq₁ z.1+c₂ • freq₂ z.2)| ≤ gain*h^(par.η+4*fourthExitSlope stage)}
  exact (mixed_cluster_pair_price drawing arity other i₁ i₂ E₀).trans
    ((mul_le_mul_of_nonneg_left (raw shift)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans rest)
#print axioms mixed_registered_radial_pair
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
