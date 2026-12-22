import CriticalEmbedding.Coefficients.NativeRadialMomentSlotGrids

/-!
# Registered Mixed Angular-Radial Bounds & Occurrence Words

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.PolarGap
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open IsManifold
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance scalarFormGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance scalarFormSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

theorem registered_smooth_det {I V S : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (β : I → StrongDual ℝ V) (rows : I → S) :
    ContDiff ℝ ∞ (fun ξ : StrongDual ℝ V => (nativeRegisteredPencilMatrix j β rows ξ).det) := by
  have entry (i l : I) : ContDiff ℝ ∞ (fun ξ : StrongDual ℝ V => nativeRegisteredPencilMatrix j β rows ξ i l) := by
    let col : S →L[ℝ] V := contractionKernelCovectorOperator j.toLinearMap (β l)
    change ContDiff ℝ ∞ (fun ξ : StrongDual ℝ V => ξ (col (rows i)))
    exact (contDiff_id : ContDiff ℝ ∞ (fun ξ : StrongDual ℝ V => ξ)).clm_apply contDiff_const
  have smoothProd (σ : Equiv.Perm I) (s : Finset I) :
      ContDiff ℝ ∞ (fun ξ => ∏ i ∈ s, nativeRegisteredPencilMatrix j β rows ξ (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : StrongDual ℝ V => (1 : ℝ)))
    | insert i s hi ih => simpa only [Finset.prod_insert hi] using (entry (σ i) i).mul ih
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (smoothProd σ Finset.univ)

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance nativeMark_haar (k : ℕ) :
    (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k

private local instance nativeRadialLaw_volume_haar (k : ℕ) :
    (nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))).IsAddHaarMeasure :=
  nativeRadialLaw_haar _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section ReachedPhysicalCoefficients

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

section FixedSiteMomentPacket

variable (R₀:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (constMarkLaw H (owner xm)) (constMarkBody H (owner xm)) r xm)
    (E₁:ReachedGaussianPartition R₀)
variable (Rᵣ:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (constRadialLaw H (owner xm)) (constRadialBody H (owner xm)) r xm)
    (Eᵣ:ReachedGaussianPartition Rᵣ)

/-- Buy the calibrated radial cell tests at the same first installed amplitude.
Only the zeroth request is capped. Every later exit budget with the same zeroth
entry keeps this amplitude, including the budgets of the installed quartic. -/
theorem calibrated_initial_joint_radial_cells {Test BIdx F₁:Type*}
    [Fintype Test] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {codim₁:ℕ} (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal:Module.Basis BIdx ℝ F₁)
    (base:BufferedScalarAtlas L n M) (geometry:MixedPriceGeometry base)
    (grade sheets arityCap:ℕ) (inverse:Fin 3→MixedInverseRates) (kernel:Fin 3→MaterialGridKernelCosts)
    (costs:NativeGridSeedCosts)
    (dimension:Test→ℕ) (exponent:Test→{s:ℝ//0<s}) (required:ℝ) :
    let rates:=fun i=>MaterialGridKernelCosts.rates normal (inverse i)
    let spectral:=commonMaterialSpectralFraction (fun i=>(kernel i).spectralFraction tensor dual normal (inverse i))
    let early:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal base geometry 0 grade rates
      (calibratedSpatialMomentGaussianSeedCosts costs base geometry 0 grade 1 1 dimension exponent 1 1 1 1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    ∃degree>0,required<((degree+1:ℕ):ℝ)*early.β ∧ ∃slots>0,∃reserve>0,∃velocity>0,
      (∀k≤sheets,∀arity:Fin k→ℕ,(∀j,arity j≤arityCap)→RadialMomentStrata arity degree slots reserve ∧
       Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt slots≤velocity) ∧
      ∀(order:ℕ) (source position speed mass intensity shape frequency span:ℝ≥0)
        (fraction:{s:ℝ//0<s}) (oneDraw twoDraw:Test→ℝ≥0),
      let charged:=originalFirstMeanSeedCosts costs order source position speed
      let raw:=calibratedSpatialMomentGaussianSeedCosts charged base geometry 0 grade
        (physicalMaterialOverlap (n:=n) M L*sheets) slots dimension exponent mass intensity shape frequency
      let par:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal base geometry 0 grade rates raw
      par=early ∧ ∃cap>0,cap≤pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=codim₁)
        tensor dual normal base geometry 0 grade rates raw fraction ∧ cap≤1 ∧
        ∀(blocks:PhysicalTransferBlocks base) (request:ℕ→ℝ), (∀k,0<request k) →
        ∀(mc guard:ℝ),(0<mc)→∀hg:0<guard,
        let ask:=fun k:ℕ=>if k=0 then min (request 0) cap else request k
        let initial:=weightInitialAllowance ask mc
        let h₀:=installedQuarticAmplitude base blocks initial guard hg
        0<h₀ ∧ h₀≤request 0 ∧ h₀≤cap ∧
        (∀k:ℕ,k≠0→ ask k=request k) ∧
        (∀budget:ℕ→ℝ,budget 0=initial 0→ installedQuarticAmplitude base blocks budget guard hg=h₀) ∧
        ∀h:ℝ,∀hp:0<h,h≤h₀→
        OriginalChargedRadialMeshAt base geometry par spectral (commonMaterialDeterminantPrice raw.determinant) h hp ∧
        ∀j:Test,
        let e:=blockExponent 0
        let halo:=(span:ℝ)*h^(e/2-par.β)
        let w:=33*h^(e/2-e/640)/128
        let x:=fun t:Fin 2=>if t=0 then e else e+2*par.β
        let step:=fun t:Fin 2=>Real.sqrt (h^(x t))*h^par.β
        let m:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/step t)+5)^n⌉₊
        let p:=(oneDraw j:ℝ)/reserve*h^(par.η-par.β)+(twoDraw j:ℝ)/reserve^2*
          h^((exponent j:ℝ)*par.η-2*(dimension j:ℝ)*par.β)
        0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧ Real.exp 1*p*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*m^4):ℕ)+1:ℝ)<1 := by
  classical
  intro rates spectral early roomCap
  obtain ⟨degree,hd,enough,slots,hs,reserve,hr,velocity,hv,layout,buy⟩:=
    calibrated_joint_radial_cell_entry (tensor:=tensor) (codim₁:=codim₁) dual normal base geometry
      0 grade sheets arityCap inverse kernel costs dimension exponent required
  refine ⟨degree,hd,enough,slots,hs,reserve,hr,velocity,hv,layout,?_⟩
  intro order source position speed mass intensity shape frequency span fraction oneDraw twoDraw charged raw par
  obtain ⟨same,cap,cp,capGrid,capOne,receipts⟩:=
    buy order source position speed mass intensity shape frequency span fraction oneDraw twoDraw
  refine ⟨same,cap,cp,capGrid,capOne,?_⟩
  intro blocks request positive mc guard mcPos hg ask initial h₀
  have askPos:∀k,0<ask k:=by
    intro k
    by_cases first:k=0
    · simpa [ask,first] using lt_min (positive 0) cp
    · simpa [ask,first] using positive k
  have first:=installedQuarticAmplitude_spec base blocks initial (weightInitialAllowance_pos askPos mcPos) guard hg
  have below:h₀≤ initial 0:=
    first.2.2.trans ((finiteExitCap_le_uniform base blocks initial guard hg 0).trans
      (physicalUniformThreshold_spec base blocks.block initial guard hg (weightInitialAllowance_pos askPos mcPos) 0).2.2.1)
  have firstRequest:initial 0≤ask 0:=min_le_left _ _
  have ceiling:h₀≤min (request 0) cap:=by simpa only [ask,if_pos rfl] using below.trans firstRequest
  refine ⟨first.1,ceiling.trans (min_le_left _ _),ceiling.trans (min_le_right _ _),?_,?_,?_⟩
  · intro k hk
    simp only [ask,if_neg hk]
  · intro budget equal
    exact installedQuarticAmplitude_initial_congr base blocks budget initial guard hg equal
  · intro h hp paid
    exact receipts h hp ((paid.trans ceiling).trans (min_le_right _ _))

/-- Split the nominal mixed event on the original angular pair. On the
good angular section the two true radial coordinates have their independent
unit interval laws. Only this unconditioned computation uses that product. -/
theorem registered_mixed_angular_radial_bound {X Y I V S:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j:S ≃ₗ[ℝ] SymmetricSquare V) (β:I→StrongDual ℝ V) (rows:I→S)
    (two:2≤Fintype.card I) (u:X→StrongDual ℝ V) (v:Y→StrongDual ℝ V)
    (shift:StrongDual ℝ V) (c₁ c₂:ℝ) {h η ρ a r κ gain:ℝ} (hp:0<h)
    (scale:0<ρ) (positive:0<a) (small:a≤r) (floor:0<κ) (nonneg:0≤gain)
    (first:ρ≤|c₁|) (second:ρ≤|c₂|) (angularPrice:ℝ≥0∞) :
    let n:=Fintype.card I
    let p:=fun ξ=>(nativeRegisteredPencilMatrix j β rows ξ).det
    let weak:Set (X×Y):={z | |(fderiv ℝ (fderiv ℝ p) (u z.1) (v z.2)) (v z.2)| < 2*κ*h^(η/2)}
    let α:=fun t:ℝ=>1+a*(t+1/2)
    let radial:Measure ℝ:=volume.restrict nativeRadialInterval
    let event:Set ((X×Y)×(ℝ×ℝ)):= {z | |p (shift + (α z.2.1*c₁) • u z.1.1 +
        (α z.2.2*c₂) • v z.1.2)|≤gain*ρ^n*h^η}
    let C:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    MeasurableSet weak→MeasurableSet event→(∀ᵐ x ∂μ,ν (Prod.mk x ⁻¹' weak)≤angularPrice) →
    ((μ.prod ν).prod (radial.prod radial)) event ≤ μ univ*angularPrice+
      ((μ univ)*(ν univ))*ENNReal.ofReal
        (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ)))) := by
  classical
  intro n p weak α radial event C weakMeas eventMeas irregular
  letI : IsProbabilityMeasure radial:=⟨by
    change volume.restrict nativeRadialInterval univ=1
    rw [Measure.restrict_apply_univ,nativeRadialInterval_mass]⟩
  let spectral:=ENNReal.ofReal (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ))))
  let firstEvent:=weak ×ˢ (univ:Set (ℝ×ℝ))
  let secondEvent:=event∩(Prod.fst ⁻¹' weak)ᶜ
  have cover:event⊆firstEvent∪secondEvent:=by
    intro z hz
    by_cases thin:z.1∈weak
    · exact Or.inl ⟨thin,Set.mem_univ _⟩
    · exact Or.inr ⟨hz,thin⟩
  have one:((μ.prod ν).prod (radial.prod radial)) firstEvent ≤ μ univ*angularPrice:=by
    dsimp only [firstEvent]
    rw [Measure.prod_prod,measure_univ,mul_one,Measure.prod_apply weakMeas]
    calc
      _ ≤ ∫⁻ _x,angularPrice ∂μ := lintegral_mono_ae irregular
      _ = _ := by simp [mul_comm]
  have twoPrice:((μ.prod ν).prod (radial.prod radial)) secondEvent ≤ ((μ univ)*(ν univ))*spectral:=by
    rw [Measure.prod_apply (eventMeas.inter (measurable_fst weakMeas).compl)]
    calc
      _ ≤ ∫⁻ _z,spectral ∂(μ.prod ν) := by
        apply lintegral_mono
        intro z
        by_cases thin:z∈weak
        · have hempty : Prod.mk z ⁻¹' (event ∩ (Prod.fst ⁻¹' weak)ᶜ) = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            exact fun _ hz => hz.2 thin
          simp only [hempty, measure_empty, zero_le]
        · have hessian:2*κ*h^(η/2)≤|(fderiv ℝ (fderiv ℝ p) (u z.1) (v z.2)) (v z.2)|:=le_of_not_gt thin
          have sub:Prod.mk z ⁻¹' secondEvent⊆Prod.mk z ⁻¹' event:=fun _ hz=>hz.1
          exact (measure_mono sub).trans
            (registered_radial_determinant_price j β rows two (u z.1) (v z.2) shift c₁ c₂ hp
              scale positive small floor nonneg first second hessian)
      _ = _ := by simp [Measure.prod_apply, mul_comm]
  exact (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add one twoPrice))

/-- Two named sheets from two distinct raw labels carry two independent
radial coordinates even when those labels belong to a common moment rule.
The exact unnormalised directional Haar masses are retained. -/
theorem native_radial_pair_read {k l:ℕ}
    (μ:Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure]
    (ν:Measure (NativeMarkSource 96 l)) [ν.IsAddHaarMeasure]
    (K:Set (NativeMarkSource 96 k)) (L₁:Set (NativeMarkSource 96 l))
    (kc:IsCompact K) (lc:IsCompact L₁) :
    let oldX:=μ.restrict K
    let oldY:=ν.restrict L₁
    let radial:Measure ℝ:=volume.restrict nativeRadialInterval
    let input:Measure (nativeRadialBody K × nativeRadialBody L₁):=
      (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)).prod
        (compactMaterialHaar (nativeRadialBody L₁) (nativeRadialLaw ν))
    MeasurePreserving (fun z:nativeRadialBody K×nativeRadialBody L₁=>
      let x:=nativeRadialSourceSplit k z.1.val
      let y:=nativeRadialSourceSplit l z.2.val
      ((x.1,y.1),(x.2,y.2))) input ((oldX.prod oldY).prod (radial.prod radial)) := by
  intro oldX oldY radial input
  letI hx : IsFiniteMeasure oldX := ⟨by change μ.restrict K univ < (∞ : ℝ≥0∞); rw [Measure.restrict_apply_univ]; exact kc.measure_lt_top⟩
  letI hy : IsFiniteMeasure oldY := ⟨by change ν.restrict L₁ univ < (∞ : ℝ≥0∞); rw [Measure.restrict_apply_univ]; exact lc.measure_lt_top⟩
  letI hr : IsProbabilityMeasure radial := ⟨by change volume.restrict nativeRadialInterval univ = 1; rw [Measure.restrict_apply_univ, nativeRadialInterval_mass]⟩
  letI:=nativeRadialLaw_haar μ
  letI:=nativeRadialLaw_haar ν
  letI:= (compactMaterialHaar_spec _ (nativeRadialLaw μ) (nativeRadialBody_compact kc)).1
  letI:= (compactMaterialHaar_spec _ (nativeRadialLaw ν) (nativeRadialBody_compact lc)).1
  have px:MeasurePreserving (fun z:nativeRadialBody K=>nativeRadialSourceSplit k z.val)
      (compactMaterialHaar _ (nativeRadialLaw μ)) (oldX.prod radial):=
    ⟨(nativeRadialSourceSplit k).continuous.measurable.comp measurable_subtype_coe,nativeRadialLaw_joint μ K kc⟩
  have py:MeasurePreserving (fun z:nativeRadialBody L₁=>nativeRadialSourceSplit l z.val)
      (compactMaterialHaar _ (nativeRadialLaw ν)) (oldY.prod radial):=
    ⟨(nativeRadialSourceSplit l).continuous.measurable.comp measurable_subtype_coe,nativeRadialLaw_joint ν L₁ lc⟩
  have sw:MeasurePreserving Prod.swap (radial.prod oldY) (oldY.prod radial):=Measure.measurePreserving_swap
  have x1:=measurePreserving_prodAssoc oldX radial (oldY.prod radial)
  have x2:=(MeasurePreserving.id oldX).prod
    ((measurePreserving_prodAssoc radial oldY radial).symm MeasurableEquiv.prodAssoc)
  have x3:=(MeasurePreserving.id oldX).prod (sw.prod (MeasurePreserving.id radial))
  have x4:=(MeasurePreserving.id oldX).prod (measurePreserving_prodAssoc oldY radial radial)
  have x5:=(measurePreserving_prodAssoc oldX oldY (radial.prod radial)).symm MeasurableEquiv.prodAssoc
  exact x5.comp (x4.comp (x3.comp (x2.comp (x1.comp (px.prod py)))))

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
private theorem native_hessian_quadratic_scale {V W:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (Q:QuadraticForm ℝ V) (chart:(ℝ×W)→ₗ[ℝ]V) (s:ℝ) :
    homogeneousCoefficientNorm ((s • Q).comp chart)=|s| *homogeneousCoefficientNorm (Q.comp chart) := by
  let B:=(homogeneousCoordinateEquiv W).symm.toLinearEquiv.toLinearMap
  have q : ((s • Q).comp chart).comp B=s • ((Q.comp chart).comp B) := by
    ext z
    rfl
  change ‖quadraticCoefficientFunctional (((s • Q).comp chart).comp B)‖=
    |s| *‖quadraticCoefficientFunctional ((Q.comp chart).comp B)‖
  rw [q]
  change ‖quadraticCoefficientLinearMap _ (s • _)‖=_
  rw [map_smul,norm_smul,Real.norm_eq_abs] <;> rfl

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- The registered determinant pays for both true augmented sheets. The
directional estimate uses the second sheet's original quadratic sublevel
law. Interference and the signs of the two labels stay arbitrary. -/
theorem native_registered_mixed_sheet_price {V W S I:Type*}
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
    (first:ρ≤|c₁|) (second:ρ≤|c₂|) {C ε:ℝ} {order:ℕ} (tested:h^(η/2)<ε)
    (quadratics:∀Q:QuadraticForm ℝ (StrongDual ℝ V),homogeneousCoefficientNorm (Q.comp chart.toLinearMap)=1 →
      ∀t:ℝ,0<t→ t<ε→ν {y∈L₁ | |Q (v y)|≤t} ≤
        ENNReal.ofReal ((a^finrank ℝ (NativeMarkSource 96 l))⁻¹)*ENNReal.ofReal (C*t^((order:ℝ)⁻¹))) :
    let p:=fun ξ=>(nativeRegisteredPencilMatrix j basis rows ξ).det
    (∀x∈K,2*κ≤homogeneousCoefficientNorm
      ((LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ p) (u x)).toLinearMap₁₂).comp chart.toLinearMap)) →
    let α:=fun t:ℝ=>1+a*(t+1/2)
    let law₁:=compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)
    let law₂:=compactMaterialHaar (nativeRadialBody L₁) (nativeRadialLaw ν)
    let C₁:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant
      (Fintype.card I) (1+r) (1+r)
    (law₁.prod law₂) {z:nativeRadialBody K×nativeRadialBody L₁ |
      let x:=nativeRadialSourceSplit k z.1.val
      let y:=nativeRadialSourceSplit l z.2.val
      |p (shift+(α x.2*c₁) • u x.1+(α y.2*c₂) • v y.1)|≤gain*ρ^(Fintype.card I)*h^η} ≤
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
      (α z.2.2*c₂) • v z.1.2)|≤gain*ρ^(Fintype.card I)*h^η}
  let angularFee:=ENNReal.ofReal ((a^finrank ℝ Y)⁻¹)*ENNReal.ofReal (C*(h^(η/2))^((order:ℝ)⁻¹))
  have sm : ContDiff ℝ ∞ p := registered_smooth_det j basis rows
  have quadSmooth : ContDiff ℝ ∞ (fun w : StrongDual ℝ V × StrongDual ℝ V =>
      ((fderiv ℝ (fderiv ℝ p) w.1) w.2) w.2) := by
    have sm1 : ContDiff ℝ ∞ (fderiv ℝ p) := sm.fderiv_right (m := ∞) (by simp)
    have sm2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ p)) := sm1.fderiv_right (m := ∞) (by simp)
    exact ((sm2.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd
  have weakMeas : MeasurableSet weak := by
    apply measurableSet_lt _ measurable_const
    exact continuous_abs.measurable.comp (quadSmooth.continuous.measurable.comp
      ((hu.comp measurable_fst).prodMk (hv.comp measurable_snd)))
  have eventMeas:MeasurableSet event:=by
    apply measurableSet_le _ measurable_const
    apply continuous_abs.measurable.comp
    apply sm.continuous.measurable.comp
    have hα : Measurable α := ((measurable_id.add measurable_const).const_mul a).const_add 1
    have h1 : Measurable (fun z : (X × Y) × (ℝ × ℝ) => (α z.2.1 * c₁) • u z.1.1) :=
      ((hα.comp (measurable_fst.comp measurable_snd)).mul_const c₁).smul (hu.comp (measurable_fst.comp measurable_fst))
    have h2 : Measurable (fun z : (X × Y) × (ℝ × ℝ) => (α z.2.2 * c₂) • v z.1.2) :=
      ((hα.comp (measurable_snd.comp measurable_snd)).mul_const c₂).smul (hv.comp (measurable_snd.comp measurable_fst))
    exact (measurable_const.add h1).add h2
  have conditioned:∀ᵐ x ∂μ.restrict K,ν.restrict L₁ (Prod.mk x ⁻¹' weak)≤angularFee:=by
    filter_upwards [ae_restrict_mem kc.measurableSet] with x hx
    let Q:QuadraticForm ℝ (StrongDual ℝ V):=LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ p) (u x)).toLinearMap₁₂
    let normQ:=homogeneousCoefficientNorm (Q.comp chart.toLinearMap)
    have above:2*κ≤normQ:=normed x hx
    have normPos:0<normQ:=(mul_pos (by norm_num) floor).trans_le above
    have normalized:homogeneousCoefficientNorm ((normQ⁻¹ • Q).comp chart.toLinearMap)=1:=by
      rw [native_hessian_quadratic_scale,abs_of_pos (inv_pos.mpr normPos)]
      exact inv_mul_cancel₀ normPos.ne'
    have smallEvent: (Prod.mk x ⁻¹' weak)∩L₁ ⊆ {y∈L₁ | |(normQ⁻¹ • Q) (v y)|≤h^(η/2)}:=by
      rintro y ⟨inside,hL⟩
      refine ⟨hL,?_⟩
      have vsmall:|Q (v y)|<2*κ*h^(η/2):=inside
      change |normQ⁻¹*Q (v y)|≤_
      rw [abs_mul,abs_of_pos (inv_pos.mpr normPos),←div_eq_inv_mul]
      exact (div_le_iff₀ normPos).mpr
        (by nlinarith only [vsmall.le,mul_le_mul_of_nonneg_right above (Real.rpow_nonneg hp.le (η/2))])
    have hslice : MeasurableSet (Prod.mk x ⁻¹' weak) :=
      (measurable_const.prodMk measurable_id : Measurable (Prod.mk x)) weakMeas
    rw [Measure.restrict_apply hslice]
    exact (measure_mono smallEvent).trans (quadratics _ normalized _ (Real.rpow_pos_of_pos hp _) tested)
  letI : IsFiniteMeasure (μ.restrict K):=⟨by rw [Measure.restrict_apply_univ];exact kc.measure_lt_top⟩
  letI : IsFiniteMeasure (ν.restrict L₁):=⟨by rw [Measure.restrict_apply_univ];exact lc.measure_lt_top⟩
  let radial:Measure ℝ:=volume.restrict nativeRadialInterval
  have total:=registered_mixed_angular_radial_bound (μ.restrict K) (ν.restrict L₁)
    j basis rows two u v shift c₁ c₂ hp scale positive small floor nonneg first second angularFee
    weakMeas eventMeas conditioned
  let read:=fun z:nativeRadialBody K×nativeRadialBody L₁=>
    let x:=nativeRadialSourceSplit k z.1.val
    let y:=nativeRadialSourceSplit l z.2.val
    ((x.1,y.1),(x.2,y.2))
  have pres:=native_radial_pair_read μ ν K L₁ kc lc
  change (law₁.prod law₂) (read ⁻¹' event)≤_
  rw [←Measure.map_apply pres.measurable eventMeas,pres.map_eq]
  simpa only [Measure.restrict_apply_univ] using total

/-- Both raw angular losses are paid on the original radius `r*h^β₀`.
The first arm carries the dimension of the unaugmented sheet, and the
second carries the two true radial Jacobians. -/
theorem mixed_radial_sublevel_power {m n dim dv:ℕ} (order:0<m) (spatial:0<n)
    (covered:dim≤dv) (dimension:0<dv) {h r β₀ η A B c:ℝ}
    (hp:0<h) (small:h≤1) (rp:0<r) (beta:0≤β₀) (eta:0≤η)
    (first:0≤A) (second:0≤B) (angular:c≤1/(2*(m:ℝ))) (radial:c≤1/(4*(n:ℝ))) :
    let a:=r*h^β₀
    (a^dim)⁻¹*A*(h^(η/2))^((m:ℝ)⁻¹) + a⁻¹^2*B*h^(η/(4*(n:ℝ))) ≤
      ((r^dim)⁻¹*A+r⁻¹^2*B)*h^(c*η-2*(dv:ℝ)*β₀) := by
  intro a
  let exponent:=c*η-2*(dv:ℝ)*β₀
  have id (k:ℕ) (s:ℝ) : (a^k)⁻¹*h^s=(r^k)⁻¹*h^(s-(k:ℝ)*β₀):=by
    dsimp only [a]
    rw [mul_pow,_root_.mul_inv_rev,←Real.rpow_mul_natCast hp.le,←Real.rpow_neg hp.le,
      show s-(k:ℝ)*β₀= -(β₀*(k:ℝ))+s by ring,Real.rpow_add hp]
    ring
  have d:((dim:ℝ)*β₀)≤2*(dv:ℝ)*β₀:=mul_le_mul_of_nonneg_right
    (by have hcast:(dim:ℝ)≤dv:=by exact_mod_cast covered
        linarith [show (0:ℝ)≤dv by positivity]) beta
  have two:(2:ℝ)*β₀≤2*(dv:ℝ)*β₀:=mul_le_mul_of_nonneg_right
    (by have hcast:(1:ℝ)≤dv:=by exact_mod_cast dimension
        linarith) beta
  have aexp:exponent≤(η/2)*(m:ℝ)⁻¹-(dim:ℝ)*β₀:=by
    have e:=mul_le_mul_of_nonneg_right angular eta
    have rearrange:1/(2*(m:ℝ))*η=(η/2)*(m:ℝ)⁻¹:=by simp only [div_eq_mul_inv,_root_.mul_inv_rev,one_mul];ring
    rw [rearrange] at e
    dsimp only [exponent]
    linarith only [e,d]
  have bexp:exponent≤η/(4*(n:ℝ))-2*β₀:=by
    have e:=mul_le_mul_of_nonneg_right radial eta
    dsimp only [exponent]
    rw [show 1/(4*(n:ℝ))*η=η/(4*(n:ℝ)) by ring] at e
    linarith only [e,two]
  rw [add_mul]
  apply add_le_add
  · calc
      _ = ((r^dim)⁻¹*A)*h^((η/2)*(m:ℝ)⁻¹-(dim:ℝ)*β₀) := by
        rw [←Real.rpow_mul hp.le,show (a^dim)⁻¹*A*h^((η/2)*(m:ℝ)⁻¹)=
          A*((a^dim)⁻¹*h^((η/2)*(m:ℝ)⁻¹)) by ring,id];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small aexp)
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg rp.le _)) first)
  · calc
      _ = (r⁻¹^2*B)*h^(η/(4*(n:ℝ))-2*β₀) := by
        rw [inv_pow,show (a^2)⁻¹*B*h^(η/(4*(n:ℝ)))=B*((a^2)⁻¹*h^(η/(4*(n:ℝ)))) by ring,id]
        norm_num only [Nat.cast_ofNat]
        rw [← inv_pow];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small bexp)
        (mul_nonneg (sq_nonneg _) second)

/-- Read a fixed sheet of a full augmented moment node. Its angular and
radial labels are projected together. Other sheet masses are left visible. -/
def radialMomentSheet {k:ℕ} (arity:Fin k→ℕ) (j:Fin k) :
    radialMomentBody arity→ nativeRadialBody (nativeSamplingUnitBall (arity j)) :=
  materialSheetKey (fun l=>arity l+1) (fun l=>nativeRadialBody (nativeSamplingUnitBall (arity l))) j

noncomputable def radialOtherSheetMass {k:ℕ} (arity:Fin k→ℕ) (j:Fin k):ℝ≥0∞:=
  ∏l∈Finset.univ.erase j,nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity l)))
    (nativeRadialBody (nativeSamplingUnitBall (arity l)))

theorem radialMomentSheet_law {k:ℕ} (arity:Fin k→ℕ) (j:Fin k) :
    let K:=nativeSamplingUnitBall (arity j)
    let μ:Measure (NativeMarkSource 96 (arity j)):=volume
    (radialMomentHaar arity).map (radialMomentSheet arity j)=
      radialOtherSheetMass arity j • compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ) := by
  intro K μ
  let law:=fun i:Fin k=>nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity i)))
  letI (i:Fin k):(law i).IsAddHaarMeasure:=nativeRadialLaw_haar volume
  exact materialProduct_marginal (fun i=>arity i+1) law _ (fun i=>
    nativeRadialBody_compact (nativeSamplingUnitBall_compact (arity i))) j

theorem radialMomentSheet_pair_law {k l:ℕ} (arity:Fin k→ℕ) (other:Fin l→ℕ) (i:Fin k) (j:Fin l)
    (event:Set (nativeRadialBody (nativeSamplingUnitBall (arity i))×
      nativeRadialBody (nativeSamplingUnitBall (other j)))) (meas:MeasurableSet event) :
    let μ:=compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (arity i)))
      (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity i))))
    let ν:=compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (other j)))
      (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (other j))))
    ((radialMomentHaar arity).prod (radialMomentHaar other))
      (Prod.map (radialMomentSheet arity i) (radialMomentSheet other j) ⁻¹' event)=
      (radialOtherSheetMass arity i*radialOtherSheetMass other j)*((μ.prod ν) event) := by
  intro μ ν
  have finite {k:ℕ}(b:Fin k→ℕ):IsFiniteMeasure (radialMomentHaar b):=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi (fun i=>
      nativeRadialBody_compact (nativeSamplingUnitBall_compact (b i))))).1
  letI:=finite arity
  letI:=finite other
  letI:=nativeRadialLaw_haar (volume:Measure (NativeMarkSource 96 (arity i)))
  letI:=nativeRadialLaw_haar (volume:Measure (NativeMarkSource 96 (other j)))
  letI:IsFiniteMeasure μ:=(compactMaterialHaar_spec _ _ (nativeRadialBody_compact
    (nativeSamplingUnitBall_compact (arity i)))).1
  letI:IsFiniteMeasure ν:=(compactMaterialHaar_spec _ _ (nativeRadialBody_compact
    (nativeSamplingUnitBall_compact (other j)))).1
  have hi:Measurable (radialMomentSheet arity i):=(materialSheetKey_continuous _ _ i).measurable
  have hj:Measurable (radialMomentSheet other j):=(materialSheetKey_continuous _ _ j).measurable
  rw [←Measure.map_apply (hi.prodMap hj) meas,
    ←Measure.map_prod_map _ _ hi hj,radialMomentSheet_law,radialMomentSheet_law,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.smul_apply,smul_eq_mul]

/-- An event on a physical sheet is measured in the original product
moment law, including every complementary sheet mass. Outer-measurable
bounds suffice because the corresponding measurable hull has the same
mass on the sheet. -/
theorem radialMomentSheet_event_price {k:ℕ} (arity:Fin k→ℕ) (j:Fin k)
    {Y:Type*} [MeasurableSpace Y] (μ:Measure Y) [IsFiniteMeasure μ]
    (read:nativeRadialBody (nativeSamplingUnitBall (arity j))→Y)
    (paid:MeasurePreserving read (compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (arity j)))
      (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity j))))) μ) (B:Set Y) :
    (radialMomentHaar arity).real ((read ∘ radialMomentSheet arity j) ⁻¹' B)≤
      (radialOtherSheetMass arity j).toReal*μ.real B := by
  let hullSet:=toMeasurable μ B
  let proj:=radialMomentSheet arity j
  have mp:Measurable proj:=(materialSheetKey_continuous _ _ j).measurable
  letI:IsFiniteMeasure (radialMomentHaar arity):=(compactMaterialHaar_spec _ _
    (isCompact_univ_pi (fun l=>nativeRadialBody_compact (nativeSamplingUnitBall_compact (arity l))))).1
  apply (measureReal_mono (Set.preimage_mono (f:=read ∘ proj) (subset_toMeasurable μ B))).trans_eq
  rw [measureReal_def,←Measure.map_apply (paid.measurable.comp mp) (measurableSet_toMeasurable _ _),
    ←Measure.map_map paid.measurable mp,radialMomentSheet_law,Measure.map_smul _ paid.measurable.aemeasurable,paid.map_eq,
    Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,measure_toMeasurable]
  rfl

/-- The unconditioned pair cost entering the local lemma. The two draws
are distinct coordinates; they may have the same room, arity or sheet.
Their remaining angular coordinates are integrated with their actual mass. -/
theorem radialMomentSheet_pair_price {k l:ℕ} (arity:Fin k→ℕ) (other:Fin l→ℕ) (i:Fin k) (j:Fin l)
    (E:Set (nativeRadialBody (nativeSamplingUnitBall (arity i))×nativeRadialBody (nativeSamplingUnitBall (other j)))) :
    let μ:=compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (arity i)))
      (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity i))))
    let ν:=compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall (other j)))
      (nativeRadialLaw (volume:Measure (NativeMarkSource 96 (other j))))
    ((radialMomentHaar arity).prod (radialMomentHaar other)).real
      (Prod.map (radialMomentSheet arity i) (radialMomentSheet other j) ⁻¹' E)≤
      ((radialOtherSheetMass arity i).toReal*(radialOtherSheetMass other j).toReal)*(μ.prod ν).real E := by
  intro μ ν
  have finite {k:ℕ}(b:Fin k→ℕ):IsFiniteMeasure (radialMomentHaar b):=(compactMaterialHaar_spec _ _
    (isCompact_univ_pi (fun j=>nativeRadialBody_compact (nativeSamplingUnitBall_compact (b j))))).1
  letI:=finite arity
  letI:=finite other
  let hullSet:=toMeasurable (μ.prod ν) E
  apply (measureReal_mono (Set.preimage_mono (f:=Prod.map (radialMomentSheet arity i) (radialMomentSheet other j))
    (subset_toMeasurable (μ.prod ν) E))).trans_eq
  simp only [measureReal_def,radialMomentSheet_pair_law arity other i j hullSet (measurableSet_toMeasurable _ _),
    ENNReal.toReal_mul,hullSet]
  dsimp only [μ, ν]
  rw [measure_toMeasurable]

/-- Complementary masses and the two distinguished sheet masses have a
finite joint upper bound before the state and both spatial grids. -/
theorem finite_radial_sheet_masses (count arityCap:ℕ) :
    ∃fee:ℝ,1≤fee ∧ ∀{k:ℕ},∀arity:Fin k→ℕ,k≤count→(∀j,arity j≤arityCap)→∀ i,
      (radialOtherSheetMass arity i).toReal≤fee ∧
      (volume:Measure (NativeMarkSource 96 (arity i))).real (nativeSamplingUnitBall (arity i))≤fee := by
  classical
  let v (d:ℕ):ℝ:=(volume:Measure (NativeMarkSource 96 d)).real (nativeSamplingUnitBall d)
  let w (d:ℕ):ℝ:=(nativeRadialLaw (volume:Measure (NativeMarkSource 96 d))).real
    (nativeRadialBody (nativeSamplingUnitBall d))
  let A:=1+∑d:Fin (arityCap+1),(v d.val+w d.val)
  have nn(d:ℕ):0≤v d+w d:=add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have one:1≤A:=le_add_of_nonneg_right (Finset.sum_nonneg (fun d _=>nn d.val))
  have term(d:ℕ)(hd:d≤arityCap):v d≤A ∧ w d≤A:=by
    let t:Fin (arityCap+1):=⟨d,Nat.lt_succ_of_le hd⟩
    have all:=Finset.single_le_sum (f:=fun d:Fin (arityCap+1)=>v d.val+w d.val) (fun d _=>nn d.val)
      (Finset.mem_univ t)
    dsimp only [A]
    have hv:0≤v d:=ENNReal.toReal_nonneg
    have hw:0≤w d:=ENNReal.toReal_nonneg
    exact ⟨by linarith only [all,hw],by linarith only [all,hv]⟩
  refine ⟨max A (A^count),one.trans (le_max_left _ _),?_⟩
  intro k arity kc hc i
  refine ⟨?_,(term _ (hc i)).1.trans (le_max_left _ _)⟩
  let F:Finset (Fin k):=Finset.univ.erase i
  have card:F.card≤count:=(Finset.card_le_univ F).trans (by simpa only [Fintype.card_fin] using kc)
  change (∏j∈F,(nativeRadialLaw (volume:Measure (NativeMarkSource 96 (arity j))))
    (nativeRadialBody (nativeSamplingUnitBall (arity j)))).toReal≤_
  rw [ENNReal.toReal_prod]
  calc
    _ ≤ ∏_j∈F,A:=Finset.prod_le_prod₀ (fun _ _=>ENNReal.toReal_nonneg) (fun j _=>(term _ (hc j)).2)
    _ = A^F.card:=by simp only [Finset.prod_const]
    _ ≤ A^count:=pow_le_pow_right₀ one card
    _ ≤ _:=le_max_right _ _

/-- All centers in a physical quartic cluster may use the same deterministic
material reference. On the purchased flight scale their possible first-order
motion is smaller than the actual two-band determinant allowance. -/
theorem exists_registered_cluster_transfer_entry {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (span markFee tolerance ε₀:ℝ) (spanNN:0≤span) (feeNN:0≤markFee)
    (target:0<tolerance) (testWindow:0<ε₀):
    ∃entry>0,entry≤1 ∧ ∀h:ℝ,0<h→ h≤entry→
      let e:=blockExponent stage
      let w:=33*h^(e/2-e/640)/128
      let diam:=span*h^(e/2-par.β)
      let ρ:=h^(2*par.β)
      h^(par.η/2)<ε₀ ∧
      ∀ b:ℝ,0≤b→ b≤diam→ markFee*(b/w)≤tolerance*ρ^n*h^par.η := by
  let e:=blockExponent stage
  let cost:=128*markFee*span/33
  let gap:=e/640-par.β-(2*(n:ℝ)*par.β+par.η)
  have gp:0<gap:=by
    have det:=par.determinant_loss
    dsimp only [physicalFeedbackMargin] at det
    dsimp only [gap,e]
    linarith only [det,par.fine_width,blockExponent_pos stage]
  have cNN:0≤cost:=by dsimp only [cost];positivity
  have bound:=fixedSourceThreshold_spec cNN gp target
  have thin:=fixedSourceThreshold_spec (by norm_num:0≤(1:ℝ)) (half_pos par.eta_pos) (half_pos testWindow)
  let cap:=min (fixedSourceThreshold cost gap tolerance) (fixedSourceThreshold 1 (par.η/2) (ε₀/2))
  refine ⟨min 1 cap,lt_min one_pos (lt_min bound.1 thin.1),min_le_left _ _,?_⟩
  intro h hp under e₁ w diam ρ
  have small:=under.trans (min_le_right _ _)
  have move:=bound.2.2 h 1 hp (small.trans (min_le_left _ _)) one_pos le_rfl 1 le_rfl cost cNN le_rfl
  have sub:=thin.2.2 h 1 hp (small.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl 1 zero_le_one le_rfl
  simp only [one_mul,mul_one,pow_one] at move sub
  refine ⟨sub.trans_lt (half_lt_self testWindow),?_⟩
  intro b _ size
  have wp:0<w:=by dsimp only [w];positivity
  have rr:ρ^n*h^par.η=h^(2*(n:ℝ)*par.β+par.η):=by
    dsimp only [ρ]
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
    congr 1;ring
  have ratio:markFee*(diam/w)=cost*h^(e/640-par.β):=by
    have pp:0<h^(e/2-e/640):=Real.rpow_pos_of_pos hp _
    have powEq:h^(e/2-par.β)=h^(e/640-par.β)*h^(e/2-e/640):=by
      rw [←Real.rpow_add hp];congr 1;ring
    change markFee*(span*h^(e/2-par.β)/(33*h^(e/2-e/640)/128))=_
    rw [powEq]
    dsimp only [cost]
    field_simp [pp.ne']
    <;> ring
  calc
    _ ≤ markFee*(diam/w):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right size wp.le) feeNN
    _ = (h^gap*cost)*(ρ^n*h^par.η):=by
      rw [ratio,rr,show e/640-par.β=gap+(2*(n:ℝ)*par.β+par.η) by dsimp [gap];ring,Real.rpow_add hp]
      ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right move
        (mul_nonneg (pow_nonneg (Real.rpow_nonneg hp.le _) _) (Real.rpow_nonneg hp.le _))


/-- The fixed flight width pays the row oscillation on either receiver band.
The entry is chosen from the determinant price and the stage parameters,
before the actual determinant value or the state amplitude is supplied. -/
theorem exists_charged_grid_row_entry {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (C:{s:ℝ // 0<s}) :
    ∃ entry:ℝ,0<entry ∧ entry≤1 ∧ ∀ h:ℝ,0<h → h≤entry →
      let e:=blockExponent stage
      let w:=33*h^(e/2-e/640)/128
      ∀ Δ x:ℝ,h^par.detLoss≤(C:ℝ)*Δ → (x=e ∨ x=e+2*par.β) →
        0<w ∧ w≤1 ∧ Real.sqrt (h^x)≤w ∧ Real.sqrt (h^x)/w≤Δ/2 := by
  let e:=blockExponent stage
  let gain:=e/640-par.detLoss
  have gp:0<gain:=by
    have bound:par.detLoss≤physicalFeedbackMargin stage/4:=par.determinant_loss
    dsimp only [physicalFeedbackMargin] at bound
    dsimp only [gain,e]
    linarith only [blockExponent_pos stage,bound]
  let K:ℝ:=256*(C:ℝ)/33
  have hCpos : 0 < (C : ℝ) := C.property
  have nn:0≤K:=by dsimp [K]; positivity
  let target:=min 1 (C:ℝ)
  have pos:0<target:=lt_min one_pos C.property
  let entry:=fixedSourceThreshold K gain target
  have fee:=fixedSourceThreshold_spec nn gp pos
  refine ⟨entry,fee.1,fee.2.1.le,?_⟩
  intro h hp small e' w Δ x reserve band
  have smallH:=small.trans fee.2.1.le
  have epos:=blockExponent_pos stage
  have expPos:0≤e/2-e/640:=by dsimp only [e];linarith only [epos]
  have floorPos:0≤par.detLoss:=by
    dsimp only [PhysicalFeedbackParameters.detLoss]
    exact add_nonneg par.eta_pos.le (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le)
  have powNN:=Real.rpow_nonneg hp.le par.detLoss
  have powOne:=Real.rpow_le_one hp.le smallH floorPos
  have wp:0<w:=by dsimp only [w];positivity
  have wone:w≤1:=by
    have p:=Real.rpow_le_one hp.le smallH expPos
    change 33*h^(e/2-e/640)/128≤1
    linarith only [p]
  have below:e≤x:=by rcases band with eqn|eqn <;> rw [eqn] <;> dsimp [e,e'] <;> linarith only [par.beta_pos]
  have compare:Real.sqrt (h^x)≤h^(e/2):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp smallH
    linarith only [below]
  have moved:=fee.2.2 h 1 hp small one_pos le_rfl 1 le_rfl K nn le_rfl
  have table:h^gain*K≤target:=by simpa only [one_mul,mul_one,pow_one] using moved
  have decomp:h^(e/2)=h^(e/2-e/640)*h^gain*h^par.detLoss:=by
    rw [←Real.rpow_add hp,←Real.rpow_add hp]
    congr 1;dsimp only [gain];ring
  have scaled:(2*(C:ℝ))*(h^(e/2)/w)=(h^gain*K)*h^par.detLoss:=by
    have nz:0<h^(e/2-e/640):=Real.rpow_pos_of_pos hp _
    change (2*(C:ℝ))*(h^(e/2)/(33*h^(e/2-e/640)/128))=_
    rw [decomp];dsimp only [K]
    field_simp [nz.ne'];ring
  have first:(2*(C:ℝ))*(Real.sqrt (h^x)/w)≤target*h^par.detLoss:=
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right compare wp.le)
      (mul_nonneg (by norm_num) C.property.le)).trans_eq scaled).trans
        (mul_le_mul_of_nonneg_right table powNN)
  have atOne:(2*(C:ℝ))*(Real.sqrt (h^x)/w)≤C:=
    first.trans ((mul_le_of_le_one_right pos.le powOne).trans (min_le_right _ _))
  have atDelta:(2*(C:ℝ))*(Real.sqrt (h^x)/w)≤(C:ℝ)*Δ:=
    first.trans ((mul_le_of_le_one_left powNN (min_le_left _ _)).trans reserve)
  have half:Real.sqrt (h^x)/w≤1/2:=by
    apply (mul_le_mul_iff_of_pos_left C.property).mp
    nlinarith only [atOne]
  have relative:Real.sqrt (h^x)/w≤Δ/2:=by
    apply (mul_le_mul_iff_of_pos_left C.property).mp
    nlinarith only [atDelta]
  exact ⟨wp,wone,(div_le_one wp).mp (half.trans (by norm_num)),relative⟩


noncomputable def originalChargedGridRowCap {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (C:{s:ℝ // 0<s}) : ℝ := (exists_charged_grid_row_entry par C).choose

theorem originalChargedGridRowCap_spec {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (C:{s:ℝ // 0<s}) :
    let entry:=originalChargedGridRowCap par C
    0<entry ∧ entry≤1 ∧ ∀h:ℝ,0<h → h≤entry →
      let e:=blockExponent stage
      let w:=33*h^(e/2-e/640)/128
      ∀ Δ x:ℝ,h^par.detLoss≤(C:ℝ)*Δ → (x=e ∨ x=e+2*par.β) →
        0<w ∧ w≤1 ∧ Real.sqrt (h^x)≤w ∧ Real.sqrt (h^x)/w≤Δ/2 :=
  (exists_charged_grid_row_entry par C).choose_spec


/-- The determinant cap of the physical row comes from the initial
calibrated inventory. The later counts, first mean coefficients, Gaussian
prices and three inverse estimates all use the same feedback parameters
and the same determinant prices. -/
theorem charged_row_entry_before_grid_prices {Test BIdx F₁:Type*}
    [Fintype Test] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {codim₁:ℕ} (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₁)
    (base:BufferedScalarAtlas L n M) (geom:MixedPriceGeometry base)
    (stage grade:ℕ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (dimension:Test→ℕ) (exponent:Test→{s:ℝ//0<s}) :
    let orig:=calibratedSpatialMomentGaussianSeedCosts costs base geom stage grade 1 1 dimension exponent 1 1 1 1
    let early:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual basis base geom stage grade rates orig
    let entry:=originalChargedGridRowCap early (commonMaterialDeterminantPrice costs.determinant)
    0<entry ∧ entry≤1 ∧ ∀ (later:Fin 3→MixedInverseRates) (order mult slots:ℕ)
      (source position speed mass intensity shape frequency:ℝ≥0),
      let charged:=originalFirstMeanSeedCosts costs order source position speed
      let raw:=calibratedSpatialMomentGaussianSeedCosts charged base geom stage grade mult slots dimension exponent
        mass intensity shape frequency
      let par:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual basis base geom stage grade later raw
      par=early ∧ raw.determinant=costs.determinant ∧ ∀h,0<h→ h≤entry →
        let e:=blockExponent stage
        let w:=33*h^(e/2-e/640)/128
        ∀(i:Fin 3) (Δ x:ℝ),h^par.detLoss≤(raw.det i:ℝ)*Δ →
          (x=e ∨ x=e+2*par.β) → 0<w ∧ w≤1 ∧ Real.sqrt (h^x)≤w ∧ Real.sqrt (h^x)/w≤Δ/2 := by
  intro orig early entry
  obtain ⟨hp,h1,applyAt⟩:=originalChargedGridRowCap_spec early (commonMaterialDeterminantPrice costs.determinant)
  refine ⟨hp,h1,?_⟩
  intro later order mult slots source position speed mass intensity shape frequency charged raw par
  have eqP:par=early:=by
    unfold par early pricedGridParameters
    apply original_native_grid_parameters_of_losses (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=codim₁) (Manifold₁:=M)
      tensor dual basis stage grade
    · intro i; rfl
    · rfl
    · rfl
    · intro i; rfl
  have det:raw.determinant=costs.determinant:=rfl
  refine ⟨eqP,det,?_⟩
  intro h hh small e w i Δ x reserve band
  have hpΔ:0<Δ:=pos_of_mul_pos_right ((Real.rpow_pos_of_pos hh _).trans_le reserve) (raw.det i).2
  have common:h^par.detLoss≤(commonMaterialDeterminantPrice costs.determinant:ℝ)*Δ:=by
    rw [←det]
    exact reserve.trans (mul_le_mul_of_nonneg_right (le_commonMaterialDeterminantPrice raw.determinant i) hpΔ.le)
  rw [eqP] at common band
  exact applyAt h hh small Δ x common band


/-- The three values encode one negative occurrence, a zero padding
slot, and one positive occurrence of an actual registered letter. -/
def quarticOccurrenceSign (s:Fin 3):ℤ:=(s.val:ℤ)-1

def quarticOccurrenceWord {Key:Type*} [DecidableEq Key] (s:Fin 4→Fin 3) (letter:Fin 4→Key):Key→₀ℤ:=
  ∑i:Fin 4,Finsupp.single (letter i) (quarticOccurrenceSign (s i))

theorem quarticOccurrenceWord_support {Key:Type*} [DecidableEq Key] (s:Fin 4→Fin 3) (letter:Fin 4→Key) :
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
theorem quarticOccurrenceWord_of_mass {Key:Type*} [DecidableEq Key] (m:Key→₀ℤ) (nz:m≠0)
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
      refine Finset.sum_bij (fun a _ => a.val) (fun a _ => a.property)
        (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩) ?_
      intro a _
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact_mod_cast (val.trans_le mass)
  let embed:Fin card ↪ Fin 4:=Fin.castLEEmb length
  let key (i:Fin 4):Key:=if h:i.val<card then (number.symm ⟨i.val,h⟩).1.val else base
  let signOf(a:Key):Fin 3:=if 0≤m a then 2 else 0
  let s (i:Fin 4):Fin 3:=if i.val<card then signOf (key i) else 1
  let term (x:Occ):Key→₀ℤ:=Finsupp.single x.1.val (quarticOccurrenceSign (signOf x.1.val))
  have encoded:quarticOccurrenceWord s key=∑b:Occ,term b:=by
    have hon (b:Fin card):Finsupp.single (key (embed b)) (quarticOccurrenceSign (s (embed b)))=
        term (number.symm b):=by simp [s,key,embed,term,b.isLt]
    have off (b:Fin 4) (_:b∈Finset.univ) (absent:b∉Finset.univ.map embed):
        Finsupp.single (key b) (quarticOccurrenceSign (s b))=0:=by
      have h:¬b.val<card:=fun hb=>absent
        (Finset.mem_map.mpr ⟨⟨b.val,hb⟩,Finset.mem_univ _,Fin.ext rfl⟩)
      simp [s,h,quarticOccurrenceSign]
    unfold quarticOccurrenceWord
    rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.map embed)) off,Finset.sum_map]
    simp only [hon]
    exact number.symm.sum_comp term
  refine ⟨s,key,encoded.trans ?_,?_⟩
  · ext a
    rw [Finsupp.finsetSum_apply]
    dsimp only [Occ]
    simp only [Fintype.sum_sigma,term,Finsupp.single_apply]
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

/-- A selected physical word is either a nonzero harmonic at its own
anchor, with the ordinary ratio bought at that same draw, or it is tested
by the determinant at two distinct surviving labels. Keep the actual
nonzero folded forcing in both cases. -/
theorem selected_return_spectral_cases {Key:Type*} [DecidableEq Key]
    (palette:Finset Key) {order:ℕ} (low:order≤4) (body:Set Model)
    (source:Model→Model→Model→((Key→₀ℤ)→₀ℝ)×((Key→₀ℤ)→₀ℝ))
    (m:Key→₀ℤ) (selected:m∈Convergence.selectedReturnWordSet palette order body source)
    (Θ:Key→Type*) (draw:(a:Key)→Θ a) (ratio:(a:Key)→Θ a→ℝ) (ordinary mixed:ℝ) (test:QuarticStratumTest Key→ℝ)
    (ordinaryPaid:∀a∈m.support,draw a∉Endpoint.spectralFailure (ratio a) ordinary)
    (mixedPaid:2≤m.support.card→∃s:Fin 4→Fin 3,∃l:Fin 4→Key,
      quarticOccurrenceWord s l=m ∧ mixed < |test (some s,l)|) :
    (∃z∈body,∃u v,Convergence.foldedIntegerSource (source u v z) m≠0) ∧
      ((∃a∈palette,∃k:ℤ,k≠0 ∧ |(k:ℝ)|≤4 ∧ m=Finsupp.single a k ∧
        Endpoint.SpectralSeparated (ratio a (draw a)) ordinary) ∨
       (2≤m.support.card ∧ ∃s:Fin 4→Fin 3,∃l:Fin 4→Key,
         quarticOccurrenceWord s l=m ∧ mixed < |test (some s,l)|)) := by
  classical
  obtain ⟨nonzero,used,mass,active⟩:=Convergence.selectedReturnWordSet_spec selected
  refine ⟨active,?_⟩
  by_cases multi:2≤m.support.card
  · exact Or.inr ⟨multi,mixedPaid multi⟩
  have count:0<m.support.card:=Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr nonzero)
  obtain ⟨a,only⟩:=Finset.card_eq_one.mp (show m.support.card=1 by omega)
  have member:a∈m.support:=only ▸ Finset.mem_singleton_self a
  have bound:|(m a:ℝ)|≤(order:ℝ):=by simpa only [only,Finset.sum_singleton] using mass
  refine Or.inl ⟨a,used member,m a,Finsupp.mem_support_iff.mp member,
    bound.trans (by exact_mod_cast low),?_,Endpoint.spectralSeparated_of_not_failure (ordinaryPaid a member)⟩
  ext b
  by_cases same:a=b
  · subst b
    simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm same)]
    apply Finsupp.notMem_support_iff.mp
    simpa only [only,Finset.mem_singleton] using Ne.symm same


/-- Each surviving integer coefficient is attached to the fastest
wavelength among the actual surviving labels. Its modulus is bounded
below by the ratio of the two band wavelengths. -/
theorem quartic_fastest_coefficients {Key:Type*} [DecidableEq Key] (m:Key→₀ℤ) (fine:Key→Bool)
    {h e β₀:ℝ} (hp:0<h) (small:h≤1) (nonneg:0≤β₀)
    (mass:(∑a∈m.support,|(m a:ℝ)|)≤4) :
    let fast:=decide (∃a∈m.support,fine a=true)
    let width:=fun t:Bool=>if t then h^(e+2*β₀) else h^e
    let coeff:=fun a=>(m a:ℝ)*(width fast/width (fine a))
    ∀a∈m.support,h^(2*β₀)≤|coeff a| ∧ |coeff a|≤4 := by
  classical
  intro fast width coeff a active
  have lower:1≤|(m a:ℝ)|:=by
    have nz:=Finsupp.mem_support_iff.mp active
    rcases lt_or_gt_of_ne nz with neg|pos
    · rw [abs_of_neg (by exact_mod_cast neg)]
      exact_mod_cast (show 1≤ -(m a) by omega)
    · rw [abs_of_pos (by exact_mod_cast pos)]
      exact_mod_cast (show 1≤m a by omega)
  have upper:|(m a:ℝ)|≤4:=(Finset.single_le_sum (f:=fun i:Key=>|(m i:ℝ)|)
    (fun i _=>abs_nonneg _) active).trans mass
  have ratio:h^(e+2*β₀)/h^e=h^(2*β₀):=by
    rw [Real.rpow_add hp];field_simp [(Real.rpow_pos_of_pos hp e).ne']
  have smallRatio:=Real.rpow_le_one hp.le small (mul_nonneg (by norm_num:0≤(2:ℝ)) nonneg)
  have ratioNN:=Real.rpow_nonneg hp.le (2*β₀)
  by_cases seen:fine a=true
  · have has:fast=true:=decide_eq_true ⟨a,active,seen⟩
    simpa [coeff,width,has,seen,(Real.rpow_pos_of_pos hp (e+2*β₀)).ne'] using And.intro (smallRatio.trans lower) upper
  · have coarse:fine a=false:=Bool.eq_false_iff.mpr seen
    cases r:fast with
    | false =>
      simpa [coeff,width,r,coarse,(Real.rpow_pos_of_pos hp e).ne'] using And.intro (smallRatio.trans lower) upper
    | true =>
      simp only [coeff,width,r,coarse,ite_true,Bool.false_eq_true,ite_false,ratio,abs_mul,abs_of_nonneg ratioNN]
      exact ⟨le_mul_of_one_le_left ratioNN lower,(mul_le_of_le_one_right (abs_nonneg _) smallRatio).trans upper⟩



/-- The nominal mixed covector is the signed sum in the same physical
wavelengths as the registered word. At diagonal draws all occurrences of
one raw label use its one selected coordinate. -/
theorem quarticOccurrenceWord_read {Key V:Type*} [DecidableEq Key] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s:Fin 4→Fin 3) (letter:Fin 4→Key) (field:Key→V) :
    let m:=quarticOccurrenceWord s letter
    ∑a∈m.support,(m a:ℝ) • field a=∑i:Fin 4,((quarticOccurrenceSign (s i):ℤ):ℝ) • field (letter i) := by
  classical
  intro m
  have move:=congrArg (Finsupp.linearCombination ℤ field)
    (show m=∑i:Fin 4,Finsupp.single (letter i) (quarticOccurrenceSign (s i)) from rfl)
  rw [map_sum] at move
  simp only [Finsupp.linearCombination_single] at move
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Int.cast_smul_eq_zsmul] using move

/-- The one-label event is failure of the measured ordinary ratio.
For a mixed word only distinct surviving labels count as carriers. Its
determinant uses the actual material pencil at the designated reference.
The event still has the original four slots, including cancellations. -/
def registeredQuarticFailure {Key V S I:Type*} [DecidableEq Key] [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (Θ:Key→Type*) (tensor:S≃ₗ[ℝ]SymmetricSquare V)
    (basis:QuarticStratumTest Key→I→StrongDual ℝ V) (rows:QuarticStratumTest Key→I→S)
    (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Key,∀a,Θ a→StrongDual ℝ V)
    (wave:Key→ℝ) (fast:QuarticStratumTest Key→ℝ) (ordinary mixed:ℝ) (e:QuarticStratumTest Key)
    (ordinarySet:∀a,Set (Θ a):=fun a=>spectralFailure (ratio a) ordinary) :
    Set ((i:Fin 4)→Θ (e.2 i)) :=
  match e.1 with
  | none => {t|t 0∈ordinarySet (e.2 0)}
  | some s => {t| 2≤(quarticOccurrenceWord s e.2).support.card ∧
      |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
        (∑i:Fin 4,((quarticOccurrenceSign (s i):ℝ)*(fast e/wave (e.2 i))) •
          freq e (e.2 i) (t i))).det|≤mixed}

theorem registeredQuarticFailure_word {Key V S I:Type*} [DecidableEq Key] [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (Θ:Key→Type*) (tensor:S≃ₗ[ℝ]SymmetricSquare V)
    (basis:QuarticStratumTest Key→I→StrongDual ℝ V) (rows:QuarticStratumTest Key→I→S)
    (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Key,∀a,Θ a→StrongDual ℝ V)
    (wave:Key→ℝ) (fast:QuarticStratumTest Key→ℝ) (ordinary mixed:ℝ)
    (s:Fin 4→Fin 3) (letter:Fin 4→Key) (raw:∀a,Θ a) :
    let e:QuarticStratumTest Key:=(some s,letter)
    let m:=quarticOccurrenceWord s letter
    (fun i=>raw (letter i))∈registeredQuarticFailure Θ tensor basis rows ratio freq wave fast ordinary mixed e ↔
      2≤m.support.card ∧ |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
        (∑l∈m.support,((m l:ℝ)*(fast e/wave l)) • freq e l (raw l))).det|≤mixed := by
  intro e m
  have identity:=quarticOccurrenceWord_read s letter (fun l=>(fast e/wave l) • freq e l (raw l))
  dsimp only at identity
  simp only [smul_smul] at identity
  change _ ∧ _ ↔ _ ∧ _
  rw [←identity]

/-- A deterministic set of local words for both physical grids. Ordinary
events have one named label, independently of the padding convention.
Every signed mixed occurrence has all four original leaves in the cluster. -/
noncomputable def registeredClusterTests {Key:Type*} [Fintype Key] [DecidableEq Key] (zone:Key→Finset Key) :
    Finset (QuarticStratumTest Key) := by
  classical
  exact Finset.univ.filter fun e =>
    (∀i j,e.2 j∈zone (e.2 i)) ∧
    match e.1 with
    | none => ∀i,e.2 i=e.2 0
    | some s => 2≤(quarticOccurrenceWord s e.2).support.card

theorem registeredClusterTests_complete {Key:Type*} [Fintype Key] [DecidableEq Key] (zone:Key→Finset Key)
    (m:Key→₀ℤ) (mixed:2≤m.support.card) (mass:(∑a∈m.support,|(m a:ℝ)|)≤4)
    (nearby:∀a∈m.support,∀b∈m.support,b∈zone a):
    ∃s:Fin 4→Fin 3,∃letter:Fin 4→Key,(some s,letter)∈registeredClusterTests zone ∧
      quarticOccurrenceWord s letter=m ∧ ∀i,letter i∈m.support := by
  classical
  have nz:m≠0:=by rintro rfl;simpa using mixed
  obtain ⟨s,letter,same,keep⟩:=quarticOccurrenceWord_of_mass m nz mass
  refine ⟨s,letter,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i j=>nearby _ (keep i) _ (keep j),?_⟩,
    same,keep⟩
  simpa only [same] using mixed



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

theorem registered_pair_raw_section {Key V I S₀:Type*} [Fintype Key] [DecidableEq Key]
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
    let law:=fun i=>samplingProbability ((μ i).comap (Subtype.val : U i→Θ i))
    (Measure.pi law).real {v|(abs (nativeRegisteredPencilMatrix tensor basis rows
      (∑i∈m.support,c i • freq i (v i).val)).det)≤tol}≤(cost:ℝ)/(reserve:ℝ)^2 := by
  classical
  intro law
  let p:=fun ξ=>(nativeRegisteredPencilMatrix tensor basis rows ξ).det
  have smooth:ContDiff ℝ ∞ p:=registered_smooth_det tensor basis rows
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
  dsimp only at res
  apply res
  intro y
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

end FixedSiteMomentPacket
end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
