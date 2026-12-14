import CriticalEmbedding.Coefficients.NativePrepaidAffineRows
import CriticalEmbedding.Coefficients.NativeLateFrozenRows
import CriticalEmbedding.Coefficients.NativeUniformFrozenRows

/-! The same calibrated row and frame at later finite orders.
The one unit-scale derivative is paid by the protected initial curvature;
higher reference jets and projector derivatives use a later spatial ceiling.
Every finite-order price is chosen first; the single installation cap is
uniform over the entire family of moment orders and derivative orders. -/

noncomputable section
open Set Function Filter Bundle Manifold IsManifold Matrix
open GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.FirstJetClass
open Installation.PolarGap GlobalEmbedding.NormalPolar

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {qFrame : ℕ} {«ι» : Type*} [Fintype «ι»]
  {atlas : BufferedScalarAtlas «ι» n M}
  {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
variable (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

theorem late_elected_affine_row_frame_prices
    (a₀ L₀ bill low U₀ valueCost firstCost K:ℝ) (hα₀:0<a₀)
    (hb:0≤bill) (hl:0≤low) (hu:0≤U₀) (hc:0≤valueCost) (hf:0≤firstCost) (hk:0≤K) :
    ∃ rowLow>0,∃ rowHigh:ℕ→ℕ→ℝ,(∀ m J,0<rowHigh m J) ∧
    ∃ frameLow>0,∃ frameHigh:ℕ→ℝ,(∀ J,0<frameHigh J) ∧ ∃ Λ≥0,
    ∀ H:ℝ,0≤H → ∃ amplitudeCap>0,
    ∀ μ:ℝ,0<μ → μ≤amplitudeCap → ∀ m₀ J:ℕ,let I:=max 1 J
    ∃ widthCap>0,widthCap≤1 ∧
    ∀ (block:ℕ→TransferBlock) (stage order:ℕ), (block stage).grade=m₀ → I+1≤order →
    ∀ (centers:«ι»→Model) (s₀:Scale) (small:(s₀:ℝ)≤1),
    ∀ (g₁:Reference.Draft.Metric n M) (F:M→Target),
    ContMDiff IM 𝓘(ℝ,Target) ∞ F →
    ∀ (state:State) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers s₀ block g₁ F μ L₀ a₀ lowCheck stage order state →
    ‖state.low atlas centers s₀‖≤low →
    let β:=state.width*state.amplitude^(block stage).ε
    ∀ (bp:0<β), β≤1 → 2*β≤atlas.radius → β≤widthCap →
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers s₀ small
    let σ:=(s₀:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g₁ current σ state.amplitude
    let pair:=smoothedCorrectionPair (block stage).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (i:«ι») (Ω B₁:Set Model), IsOpen Ω → B₁⊆Ω → Convex ℝ B₁ →
    let e:=native.chart i
    Ω⊆atlas.observationSet centers s₀ i∩e.target →
    let f₀:=nativePosition (F ∘ ((atlas.chart i).symm:Model→M)) (centers i) s₀
    (∀ z∈B₁,∀ k≤1,‖μ⁻¹ • iteratedFDeriv ℝ (k+2) f₀ z‖≤bill+1+(if k=0 then H else 1)) →
    (∀ k,0<k → k≤I → ∀ z∈B₁,β^k*‖μ⁻¹ • iteratedFDeriv ℝ (k+2) f₀ z‖≤bill+2) →
    ∀ y∈B₁,B₁⊆Metric.closedBall y β → ∀ actual:Model→ObsOut→L[ℝ]Target,‖actual y‖≤U₀ →
    ∀ N:NormalMeanChart Fibre qFrame Fbar e σ,
    AffineMeasuredShapeChart tensor Fbar e σ y actual N →
    ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre,FullMetricRowJetPrice metric 1 K (N.row y) →
    ‖N.row y‖≤valueCost → ‖fderiv ℝ N.row y‖≤firstCost →
    let G₁:=Fbar ∘ (e.symm:Model→M)
    let ref:=fun z=>(firstJetNormal (fderiv ℝ G₁ z)).starProjection.comp (actual y)
    let rawRow:=physicalMaterialShapeRow tensor σ G₁ ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
    (∃ change:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),‖change‖≤Λ ∧
      N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+change (z-y)).comp (rawRow z)) ∧
      N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+change (z-y)).adjoint)) ∧
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ B₁ N.row rowLow ∧
    WeightedJetBound I ⟨β,bp⟩ B₁ N.row (rowHigh m₀ J) ∧
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ B₁ N.frame frameLow ∧
    WeightedJetBound I ⟨β,bp⟩ B₁ N.frame (frameHigh J) := by
  classical
  obtain ⟨p₁,hp₁,selectLow⟩:=elected_uniform_frozen_first_jet_prices (q₀:=qFrame)
    tensor atlas a₀ L₀ bill low U₀ hα₀ hb hl hu
  choose pJ hpJ selectHigh using (fun m I=>elected_late_frozen_positive_jet_prices (q₀:=qFrame)
    tensor atlas m I a₀ L₀ bill low U₀ hα₀ hb hl hu)
  let P:=max L₀ 1
  have hP:0≤P:=zero_le_one.trans (le_max_right _ _)
  obtain ⟨c₁,hc₁,frame₁⟩:=exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame 1 a₀ P hα₀ hP
  choose cJ hcJ frameJ using (fun I=>exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame I a₀ P hα₀ hP)
  let r₁:=max (valueCost+p₁) p₁
  let rJ (m I:ℕ):=max (valueCost+p₁) (pJ m I)
  have hr₁:0≤r₁:=hp₁.le.trans (le_max_right _ _)
  have hrJ (m I:ℕ):0≤rJ m I:=(hpJ m I).le.trans (le_max_right _ _)
  let Λ:=(firstCost+r₁)*K
  have hΛ:0≤Λ:=mul_nonneg (add_nonneg hf hr₁) hk
  let rate (d:ℕ):ℝ:=1+((d:ℝ)+1)*Λ
  have rateNN (d:ℕ):0≤rate d:=by dsimp only [rate]; positivity
  let rowFee (d:ℕ) (r:ℝ):ℝ:=1+rate d*r
  have feePos (d:ℕ) {r:ℝ} (hr:0≤r):0<rowFee d r:=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (rateNN d) hr)
  refine ⟨rowFee 1 r₁,feePos _ hr₁,fun m J=>rowFee (max 1 J) (rJ m (max 1 J)),
    fun m J=>feePos _ (hrJ m (max 1 J)),
    rowFee 1 (U₀*c₁),feePos _ (mul_nonneg hu hc₁.le),
    fun J=>rowFee (max 1 J) (U₀*cJ (max 1 J)),
    fun J=>feePos _ (mul_nonneg hu (hcJ (max 1 J)).le),Λ,hΛ,?_⟩
  intro H hH
  obtain ⟨amp₁,pa₁,smallJet⟩:=selectLow H hH
  refine ⟨amp₁,pa₁,?_⟩
  intro μ posμ amp m₀ J I
  obtain ⟨widthCap,widthPos,widthOne,largeJet⟩:=selectHigh m₀ I H hH μ posμ
  refine ⟨widthCap,widthPos,widthOne,?_⟩
  intro block stage order gradeEq grade centers s₀ small g₁ F baseSmooth state lowCheck
    source reached β bp bu buffer narrow native σ current demand pair Fbar i Ω B₁ opened sub convex e
    obs f₀ frozen weighted y hy window actual column N affine metric inverse atCenter firstAt G₁ ref rawRow
  let one:Scale:=⟨1,zero_lt_one⟩
  let scale:Scale:=⟨β,bp⟩
  let target₁:=Fbar ∘ (e.symm:Model→M)
  let offset:=(s₀:ℝ)⁻¹ • Fbar ((atlas.chart i).symm (centers i))
  let fn:=nativePosition (Fbar ∘ ((atlas.chart i).symm:Model→M)) (centers i) s₀
  have centered:(fun z=>(s₀:ℝ)⁻¹ • target₁ z-offset)=fn:=by
    funext z
    exact (smul_sub (s₀:ℝ)⁻¹ _ _).symm
  have obsAll:Ω⊆atlas.observationSet centers s₀ i:=fun _ hx=>(obs hx).1
  have obsB:B₁⊆atlas.observationSet centers s₀ i:=sub.trans obsAll
  have obsTarget:Ω⊆e.target:=fun _ hx=>(obs hx).2
  have Ipos:1≤I:=le_max_left _ _
  have lowSource:=normalized_native_shape_budget_at_source_order atlas centers s₀ small block g₁ F μ L₀ a₀
    lowCheck stage state order source 1 (by omega) one le_rfl (Or.inl le_rfl) i Ω obsAll
  have highSource:=normalized_native_shape_budget_at_source_order atlas centers s₀ small block g₁ F μ L₀ a₀
    lowCheck stage state order source I grade scale bu (Or.inr le_rfl) i Ω obsAll
  have cls:∀ z∈Ω,fderiv ℝ fn z∈FirstJetClass.firstJets L₀ a₀:=lowSource.1
  have clsB:∀ z∈B₁,fderiv ℝ fn z∈FirstJetClass.firstJets L₀ a₀:=fun z hz=>cls z (sub hz)
  have slopes₁:WeightedJetBound 1 one B₁ (fderiv ℝ fn) P:=
    ⟨lowSource.2.1.1,fun k kh z hz=>lowSource.2.1.2 k kh z (sub hz)⟩
  have slopesJ:WeightedJetBound I scale B₁ (fderiv ℝ fn) P:=
    ⟨highSource.2.1.1,fun k kh z hz=>highSource.2.1.2 k kh z (sub hz)⟩
  have nativeFacts:=source.native_source small
  have reg:ContDiffOn ℝ ∞ target₁ Ω:=
    (prepaid_physical_chart_immersion Fbar nativeFacts.1 nativeFacts.2.1 e (native.maximal i)).1.mono obsTarget
  have normReg:ContDiffOn ℝ ∞ fn Ω:=by
    rw [←centered]
    exact (reg.const_smul _).sub contDiffOn_const
  have inj:∀z∈Ω,Injective (fderiv ℝ fn z):=by
    intro z hz u v heq
    by_contra hne
    have h: a₀*‖u-v‖≤‖fderiv ℝ fn z (u-v)‖:=(cls z hz).2 _
    rw [map_sub,heq,sub_self,norm_zero] at h
    exact (not_lt_of_ge h) (mul_pos hα₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  let normRef:=fun z=>(firstJetNormal (fderiv ℝ fn z)).starProjection.comp (actual y)
  let id₀:=fun _:Model=>ContinuousLinearMap.id ℝ ObsOut
  let normRow:=physicalMaterialShapeRow tensor μ fn normRef id₀
  have smoothRef:ContDiffOn ℝ ∞ normRef Ω:=
    (prepaid_normal_projector_smooth fn opened normReg inj).clm_comp contDiffOn_const
  have smoothNorm:ContDiffOn ℝ ∞ normRow Ω:=prepaid_physical_shape_row_smooth tensor μ fn opened normReg normRef
    smoothRef (fun z _ v=>(firstJetNormal (fderiv ℝ fn z)).starProjection_apply_mem _)
  have aligned:=prepaid_scaled_terminal_shape_reading tensor opened target₁ fn reg s₀ s₀.property μ offset
    (fun z=>congrFun centered.symm z) normRef id₀
  have sameRow:EqOn normRow rawRow Ω:=by
    intro z hz
    obtain ⟨same,read⟩:=aligned z hz
    have here:PhysicalRowReading tensor σ target₁ ref id₀ normRow z:=by
      intro u w
      have h:=read u w
      change normRow z (tensor.symm (symmetricSquareProduct Model u w))=
        σ⁻¹ • (((normRef z).comp (id₀ z)).comp (ContinuousLinearMap.id ℝ ObsOut)).adjoint
          (nativeSecondFormArray target₁ z u w) at h
      change normRow z (tensor.symm (symmetricSquareProduct Model u w))=
        σ⁻¹ • ((ref z).comp (id₀ z)).adjoint (nativeSecondFormArray target₁ z u w)
      simpa only [normRef,ref,G₁,target₁,id₀,ContinuousLinearMap.comp_id,same] using h
    exact here.eq_material (reg.contDiffAt (opened.mem_nhds hz))
  obtain ⟨change,field,frameEq⟩:=affine
  let mat:=fun z:Model=>ContinuousLinearMap.id ℝ ObsOut+change (z-y)
  have rowEq:EqOn N.row (fun z=>(mat z).comp (normRow z)) Ω:=by
    intro z hz
    rw [field]
    change (mat z).comp (rawRow z)=(mat z).comp (normRow z)
    rw [sameRow hz]
  have frameOn:EqOn N.frame (fun z=>(normRef z).comp (mat z).adjoint) Ω:=by
    intro z hz
    rw [frameEq]
    change (ref z).comp (mat z).adjoint=(normRef z).comp (mat z).adjoint
    have plane:firstJetNormal (fderiv ℝ fn z)=firstJetNormal (fderiv ℝ target₁ z):=(aligned z hz).1
    simp only [normRef,ref,G₁,target₁,plane]
  have N0:N.row y=normRow y:=by
    simpa only [mat,sub_self,map_zero,add_zero,ContinuousLinearMap.id_comp] using rowEq (sub hy)
  rw [←gradeEq] at largeJet
  rw [show pJ (block stage).grade I=pJ m₀ I from congrArg (fun m=>pJ m I) gradeEq] at largeJet
  have lowJet:=smallJet (block stage).grade centers s₀ small β μ bp bu buffer posμ amp
    F state.position baseSmooth state.smooth reached demand i B₁ one obsB le_rfl clsB frozen
    (actual y) column
  have highJet:=largeJet centers s₀ small β bp bu buffer
    F state.position baseSmooth state.smooth reached demand i B₁ scale obsB narrow le_rfl
    clsB (fun z hz=>by
      have atZero := frozen z hz 0 (Nat.zero_le 1)
      rw [if_pos (rfl : (0:ℕ)=0)] at atZero
      exact atZero)
    weighted (actual y) column
  have firstRef:∀ z∈B₁,‖fderiv ℝ normRow z‖≤p₁:=by
    intro z hz
    simpa only [one,pow_one,one_mul,norm_iteratedFDeriv_one] using lowJet 1 (by decide) le_rfl z hz
  have ball₁:B₁⊆Metric.closedBall y 1:=window.trans (Metric.closedBall_subset_closedBall bu)
  have c0:‖normRow y‖≤valueCost:=N0 ▸ atCenter
  have bounds₁:WeightedJetBound 1 one B₁ normRow r₁:=
    prepaid_positive_row_jets_with_center normRow opened sub convex smoothNorm hy ball₁ c0 firstRef 1 one lowJet
  have boundsJ:WeightedJetBound I scale B₁ normRow (rJ m₀ I):=
    prepaid_positive_row_jets_with_center normRow opened sub convex smoothNorm hy ball₁ c0 firstRef I scale highJet
  have calibrated:‖change‖≤Λ:=by
    have jets: fderiv ℝ (fun z=>(mat z).comp (normRow z)) y=fderiv ℝ N.row y:=
      (rowEq.eventuallyEq_of_mem (opened.mem_nhds (sub hy))).fderiv_eq.symm
    have p:=weighted_affine_slope_from_measured_jet (M₀:=firstCost) (K:=K) (R:=r₁) metric normRow N.row y change opened smoothNorm
      one 1 hy sub ball₁ bounds₁ (N0 ▸ inverse) (by simpa only [one,one_mul] using firstAt) jets
    simpa only [one,one_mul,Λ] using p
  have slopeJ:(scale:ℝ)*‖change‖≤Λ:=
    (mul_le_of_le_one_left (norm_nonneg change) bu).trans calibrated
  have slope₁:(one:ℝ)*‖change‖≤Λ:=by simpa only [one,one_mul] using calibrated
  have lower (z:Model) (hz:z∈B₁) (v:Model):a₀*‖v‖≤‖fderiv ℝ fn z v‖:=(clsB z hz).2 v
  have fr₁:=frame₁ one Ω B₁ opened sub fn normReg inj lower slopes₁ (actual y) U₀ column y ball₁ change Λ slope₁
  have frJ:=frameJ I scale Ω B₁ opened sub fn normReg inj lower slopesJ (actual y) U₀ column y window change Λ slopeJ
  have ro₁:=weighted_affine_output_row normRow y change opened smoothNorm one 1 sub ball₁ bounds₁ slope₁
  have roJ:=weighted_affine_output_row normRow y change opened smoothNorm scale I sub window boundsJ slopeJ
  exact ⟨⟨change,calibrated,field,frameEq⟩,
    prepaid_affine_jet_bound_of_eqOn opened sub rowEq ro₁,
    prepaid_affine_jet_bound_of_eqOn opened sub rowEq roJ,
    prepaid_affine_jet_bound_of_eqOn opened sub frameOn fr₁,
    prepaid_affine_jet_bound_of_eqOn opened sub frameOn frJ⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
