import CriticalEmbedding.Coefficients.NativeTriangleMeanObservation
import CriticalEmbedding.Coefficients.NativePositivePacketSampling

/-!
# Triangle Mean Observation & Charged Grid Observer Reads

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

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private theorem integrable_of_continuousOn_iteratedFDeriv0 {n : ℕ} {Θ : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [CompactSpace Θ]
    {μ : Measure Θ} [IsFiniteMeasure μ]
    {O : Set (CriticalEmbedding.E n)} {z : CriticalEmbedding.E n} (hz : z ∈ O)
    {f : Θ → CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n)}
    (hs : ContinuousOn (fun q : CriticalEmbedding.E n × Θ => iteratedFDeriv ℝ 0 (f q.2) q.1) (O ×ˢ univ)) :
    Integrable (fun θ => f θ z) μ := by
  let forget := continuousMultilinearCurryFin0 ℝ (CriticalEmbedding.E n) (ChartForm (CriticalEmbedding.E n))
  have atSite : Continuous (fun θ : Θ => iteratedFDeriv ℝ 0 (f θ) z) :=
    hs.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hz, mem_univ _⟩)
  have cont : Continuous (fun θ : Θ => f θ z) := by
    have h1 := forget.continuous.comp atSite
    have heq : (⇑forget ∘ fun θ : Θ => iteratedFDeriv ℝ 0 (f θ) z) = fun θ => f θ z := by
      funext θ
      simp only [Function.comp_apply, forget, iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.apply_symm_apply]
    exact heq ▸ h1
  exact cont.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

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

variable (H₁ : ReachedGaussianTarget R E₀)

private local instance roomCommonBody_compact (x : M) :
    CompactSpace (R x).packet.commonBody :=
  isCompact_iff_compactSpace.mp
    (materialProductBody_compact (R x).packet.arity _ (R x).compact)

theorem ReachedGaussianPartition.triangleMean_observation_from_paid_sources
    (order p J depth:ℕ) (enough:J+1+p≤depth) (C:ℝ)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (count:ℕ) (counts:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value mass joint:ℝ) (positive:0<rate)
    (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) (mpos:1≤mass)
    (B K:ℝ) (hK:0≤K) (fee:ℕ→ℝ×ℝ) :
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1+1)
    let V:=nativeMaterialCoefficientPrice n count (J+1) 0 A mass joint rate value positive
    let Kgeo:=normalMeanGeometryPrice n J ((1+‖materialEntryDecode tensor‖*K)⁻¹)
      (∑l:Fin h,‖physicalNormalColumnRead tensor l‖*B) 2
    let q:=fun j:Fin (p+1)=>(2:ℝ)^(J+1)*(2^(J+1)*A*A)*(fee j.val).1+
      ‖integerFeedbackStressRead tensor‖*((1+mass*|(fee j.val).2|)*V)
    let PV:=fun j:Fin (p+1)=>|K*q j|
    let PJ:=fun j:Fin (p+1)=>|Kgeo*(‖normalMeanStressReader tensor‖*q j)|
    (∀i:↥E₀.labels,WeightedJetBound (J+1) w (R i.val).active (R i.val).normal.row B ∧
      WeightedJetBound (J+1) w (R i.val).active (R i.val).normal.frame 2 ∧
      (∀z∈(R i.val).active,FullMetricRowJetPrice metric 0 K ((R i.val).normal.row z))) →
    (∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀i:↥E₀.labels,∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀i:↥E₀.labels,∀Z⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice depth w Z joint) →
    (∀j≤depth,∀i:↥E₀.labels,
      WeightedJetBound (depth-j) w (E₀.equation R i).domain
        (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).chartRead i z) (fee j).1 ∧
      ∀a,WeightedJetBound (depth-j) w (E₀.equation R i).domain
        (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fee j).2) →
    ∀ d:ℝ,0≤d → ∀ b:L,∀ z∈site.obs b,
      let base:=(physicalMaterialOverlap (n:=n) M L:ℝ)*∑j:Fin (p+1),(d/(w:ℝ))^j.val*PV j
      let vel:=(((physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site J:ℝ))/(w:ℝ))*
        ∑j:Fin (p+1),(d/(w:ℝ))^j.val*PJ j
      let f:=(E₀.triangleMean R order p C d).field ∘ ((site.chart b).symm:Model→M)
      (∀ k≤J,(w:ℝ)^k*‖iteratedFDeriv ℝ (k+1) f z‖≤vel) ∧
      ∀ m, m+2≤J → ∀ δ:ℝ, 0≤δ → δ≤w →
        meanObservationPrice f z m δ ≤ max base (((m+3:ℕ):ℝ)*vel) := by
  classical
  intro A V Kgeo q PV PJ shape lawMass sheetMass gaussian all d hd b z hz base vel f
  have both (j:Fin (p+1)) (i:↥E₀.labels) :
      (∀y∈(E₀.equation R i).domain, ‖(E₀.triangleFields R order p C j i).field
        ((site.chart (owner i.val)).symm y)‖≤PV j/(w:ℝ)^j.val) ∧
      ForcingJet J w (E₀.equation R i).domain (E₀.equation R i).domain
        (fderiv ℝ ((E₀.triangleFields R order p C j i).field ∘ ((site.chart (owner i.val)).symm:Model→M)))
        (PJ j/(w:ℝ)^(j.val+1)) := by
    have hj:j.val≤depth:=by have hj₀:=j.isLt; omega
    have read:=E₀.triangle_material_source_pair R order p J depth enough C i j w one bumps siteSmall
      count (counts i) (cut i) rate value mass joint positive (early i) mpos fee
      (lawMass i) (sheetMass i) (gaussian i) (all j.val hj i)
    have u:=E₀.triangleField_native_from_room R order p J C i j w bumps siteSmall B K
      (fee j.val).1 ((1+mass*|(fee j.val).2|)*V) hK
      (shape i).1 (shape i).2.1 (shape i).2.2 read.1 read.2
    refine ⟨fun y hy=>(u.1 y hy).trans
      (div_le_div_of_nonneg_right (le_abs_self _) (pow_nonneg w.property.le _)),?_⟩
    refine ⟨u.2.smooth,u.2.budget.1,
      div_nonneg (abs_nonneg _) (pow_nonneg w.property.le _),?_⟩
    intro k hk y hy
    exact (u.2.budget.2.2 k hk y hy).trans
      (div_le_div_of_nonneg_right (le_abs_self _) (pow_nonneg w.property.le _))
  have zero:‖f z‖≤base:=E₀.triangleMean_value R order p C d hd w bumps PV (fun j=>abs_nonneg _)
    (fun j i=>(both j i).1) ((site.chart b).symm z)
  have next (k:ℕ) (hk:k≤J) : (w:ℝ)^k*‖iteratedFDeriv ℝ (k+1) f z‖≤vel :=
    E₀.spatialGradeSum_observed R p J d hd w w one bumps (E₀.triangleFields R order p C) PJ
      (fun j=>abs_nonneg _) (E₀.triangular_physical_leading_with_germs R order p C).choose_spec.1
      (fun j i=>(both j i).2) b z hz k hk
  refine ⟨next,?_⟩
  intro m hm δ hδ within
  unfold meanObservationPrice
  apply max_le_max zero
  calc
    _≤∑ _j:Fin (m+3),vel := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_iteratedFDeriv_fderiv]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ within j.val) (norm_nonneg _)).trans
        (next j.val (by have hj:=j.isLt; omega))
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem ReachedGaussianPartition.continuous_primary_balance (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (d:ℝ) (o:L) :
    let ob:=site.chart o
    let leading:=chartTensorField ob site.demand.val-chartTensorField ob
      (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
    let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
    EqOn (physical-leading) (fun z=>∑i:↥E₀.labels,E₀.observedRoomTriangle R order p C par band i o d z)
      ob.target := by
  classical
  intro ob leading physical
  let stages:=E₀.sharedTargets R order C
  let field:=fun i:↥E₀.labels=>E₀.observedRoomTriangle R order p C par band i o d
  have same:EqOn (physical-leading) (fun z=>∑i,field i z) ob.target:=by
    intro z hz
    have eqn:=((E₀.triangular_physical_leading_with_germs R order p C).choose_spec.2.2 d o).1 hz
    change physical z-leading z=_
    rw [show leading z=∑j:Fin (p+1),d^j.val • ∑l∈Finset.range (p-j.val+1),d^l •
      ∑i:↥E₀.labels,chartTensorField ob ((stages j.val).contribution R E₀ order j.val l C i).val z from eqn]
    dsimp only [physical,field,ReachedGaussianPartition.observedRoomTriangle]
    rw [Finset.sum_sub_distrib]
    congr 1
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
  exact same

/-- The error in the positive continuous Gaussian primary is measured
against the original demand minus the linear strain of the placed normal
field. Only the support multiplicity of the elected partition enters the
observer price. -/
theorem ReachedGaussianPartition.positive_primary_observer_price (order p N J:ℕ)
    (orderPaid:N+p+5≤J) (C:ℝ) (count:ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass joint:ℝ) (mpos:1≤mass) (prices:ℕ→ℝ) :
    let stages:=E₀.sharedTargets R order C
    let d:=Real.sqrt (h^x)
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let ν:=2*par.β/x
    let basisFee:=fun ab:Fin n×Fin n=>physicalTriangleBasisFee p N count ab.1 ab.2 amp mass joint
      rate value ν positive (physical_band_radius par band).1 prices
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
    let observerFee:=(physicalMaterialOverlap (n:=n) M L:ℝ)*materialTensorPullbackPrice N A*
      (‖materialSlotAssembler (n:=n)‖*∑ab,|basisFee ab|)
    (∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀i:↥E₀.labels,∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀i:↥E₀.labels,∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀i:↥E₀.labels,∀j≤p,∀a,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    (∀i:↥E₀.labels,∀a,E₀.admitsBand R order par x h i a)→ d≤w →
    (∀i:↥E₀.labels,∀a,∀z∈closedBall (R i.val).center (E₀.width i.val),
      0≤E₀.actualStrength R order p C i a d z) →
    ∀o:L,let ob:=site.chart o
    let leading:=chartTensorField ob site.demand.val-chartTensorField ob
      (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
    let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
    WeightedJetBound N w (CenteredGaussianMenu.sourceInterior site o) (physical-leading)
      ((d/(w:ℝ))^(p+1)*observerFee) := by
  classical
  intro stages d amp ν basisFee A observerFee lawMass sheetMass gaussian weights bandAdmitted within floorAt o ob leading physical
  let Z:=CenteredGaussianMenu.sourceInterior site o
  let field:=fun i:↥E₀.labels=>E₀.observedRoomTriangle R order p C par band i o d
  let base:=(d/(w:ℝ))^(p+1)*(‖materialSlotAssembler (n:=n)‖*∑ab,|basisFee ab|)
  let fee:=materialTensorPullbackPrice N A*base
  have Ann:1≤A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose_spec.1
  have dn:0≤d:=Real.sqrt_nonneg _
  have nn:0≤fee:=mul_nonneg (materialTensorPullbackPrice_pos N Ann).le
    (mul_nonneg (pow_nonneg (div_nonneg dn w.property.le) _) (mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg (fun ab _=>abs_nonneg _))))
  have target:Z⊆ob.target:=fun _ hz=>(interior_subset hz).1
  have native (i:↥E₀.labels):WeightedJetBound N w (ball (R i.val).center (E₀.width i.val/2))
      (E₀.roomTriangleError R order p C par band i d) base:=
    E₀.room_tensor_triangle_price R order p N J orderPaid C i count (counted i) (cut i) par band
      hh rate value positive (early i) w one bumps siteSmall mass joint mpos prices (lawMass i)
      (sheetMass i) (gaussian i) (weights i) (bandAdmitted i) within (floorAt i)
  have per (i:↥E₀.labels):WeightedJetBound N w Z (field i) fee:=by
    refine ⟨nn,?_⟩
    intro k hk z hz
    by_cases live:ob.symm z∈tsupport (E₀.amplitude R i)
    · exact (E₀.observed_triangle_at R order p C par band hh i o w one siteSmall N base
        (bandAdmitted i) (floorAt i) (native i) z hz live).2 k hk z (mem_singleton z)
    · have «near»:=E₀.observed_triangle_off R order p C par band i o d z (target hz) live
      have zero:iteratedFDeriv ℝ k (field i) z=0:=by
        simpa only [iteratedFDeriv_zero,Pi.zero_apply] using («near».iteratedFDeriv ℝ k).eq_of_nhds
      rw [zero,norm_zero,mul_zero]
      exact nn
  obtain ⟨hw,small,inner,covered,overlap,support,form⟩:=bumps
  have total:=weighted_jet_sum_overlap field ob.open_target
    (fun i=>E₀.observed_triangle_regular R order p C par band hh i o (bandAdmitted i) (floorAt i))
    target w N (physicalMaterialOverlap (n:=n) M L) per nn (by
      intro z hz
      let patch:=fun i:↥E₀.labels=>materialPhysicalBump (site.chart (owner i.val)) (R i.val).center
        (⟨(w:ℝ),hw⟩:{s:ℝ//0<s})
      apply le_trans (b:=((Finset.univ:Finset ↥E₀.labels).filter (fun i=>ob.symm z∈tsupport (patch i))).card)
      · apply Finset.card_le_card
        intro i hi
        have live:ob.symm z∈tsupport (E₀.amplitude R i):=by
          by_contra gone
          have «near»:=E₀.observed_triangle_off R order p C par band i o d z (target hz) gone
          exact (notMem_tsupport_iff_eventuallyEq.mpr «near») (Finset.mem_filter.mp hi).2
        have same:tsupport (E₀.amplitude R i)=tsupport (patch i):=
          (materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (support i)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,same ▸ live⟩
      · exact overlap (ob.symm z))
  have same:=E₀.continuous_primary_balance R order p C par band d o
  have costs:(physicalMaterialOverlap (n:=n) M L:ℝ)*fee=(d/(w:ℝ))^(p+1)*observerFee:=by
    dsimp only [fee,base,observerFee]
    ring
  refine ⟨costs ▸ total.1,?_⟩
  intro k hk z hz
  have «near»:=eventuallyEq_of_mem (ob.open_target.mem_nhds (target hz)) same
  rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds,←costs]
  exact total.2 k hk z hz

private def ReachedGaussianPartition.chargedGridErrorForm (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (d:ℝ) (step:{t:ℝ//0<t}) (z:Model):ChartForm Model:=
  materialSlotForm (fun uv:Fin n×Fin n=>∑a:Fin (R i.val).packet.count,
    (E₀.chargedPhysicalGridMean R order p C par band i a d step (nativeSlotBasis n uv.1) (nativeSlotBasis n uv.2) z-
      E₀.positiveBandMean R order p C par band i a (nativeSlotBasis n uv.1) (nativeSlotBasis n uv.2) d z))

private theorem ReachedGaussianPartition.charged_grid_symmetric (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (d:ℝ) (step:{t:ℝ//0<t}) (z u v:Model) :
    E₀.chargedGridErrorForm R order p C par band i d step z u v=
      E₀.chargedGridErrorForm R order p C par band i d step z v u := by
  apply materialSlotForm_symmetric
  intro j k
  apply Finset.sum_congr rfl
  intro a _
  rw [E₀.positive_mean_symmetric R order p C par band i a d z (nativeSlotBasis n j) (nativeSlotBasis n k)]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  apply integral_congr_ae
  filter_upwards [] with θ
  change (1/2:ℝ)*(inner ℝ (_:Target) _+inner ℝ (_:Target) _)=(1/2:ℝ)*(inner ℝ (_:Target) _+inner ℝ (_:Target) _)
  exact congrArg ((1/2:ℝ)*·) (congrArg₂ (·+·) (real_inner_comm _ _) (real_inner_comm _ _))

/-- The intrinsic difference of the physical lattice and the center
integral in the original room. Its two slots are built in the actual
owner chart. -/
def ReachedGaussianPartition.chargedGridErrorTensor (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (d:ℝ) (step:{t:ℝ//0<t}):SymmetricTensorSection (I:=IM) (M:=M):=
  materialPatchTensor (site.chart (owner i.val)) (E₀.chargedGridErrorForm R order p C par band i d step)
    (E₀.charged_grid_symmetric R order p C par band i d step)

private theorem ReachedGaussianPartition.charged_grid_off (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) {d:ℝ} (hd:0<d) (step:{t:ℝ//0<t}) (z:Model) (hz:z∈(site.chart (owner i.val)).target)
    (off:(site.chart (owner i.val)).symm z∉tsupport (E₀.amplitude R i)):
    E₀.chargedGridErrorForm R order p C par band i d step z=0 := by
  let e:=site.chart (owner i.val)
  let α:=E₀.amplitude R i
  let sm:=((E₀.amplitude_data R).1 i).1
  have dz:fderiv ℝ (α ∘ (e.symm:Model→M)) z=0:=by
    have «near»:∀ᶠ y in 𝓝 z,e.symm y∉tsupport α:=
      (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hz)).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds off)
    have zero:α ∘ (e.symm:Model→M)=ᶠ[𝓝 z] (0:Model→ℝ):=«near».mono fun t h=>show α (e.symm t) = 0 from image_eq_zero_of_notMem_tsupport h
    rw [zero.fderiv_eq];simp
  have gone (V:GlobalSamplingPrimary (R i.val).packet.commonBody n M) (a:ℝ) (pos:0≤a) (θ:(R i.val).packet.commonBody) (u v:Model):
      ((materialAmplitudePrimary V α sm).reweight (fun _=>a)).chartMean e θ z u v=0:=by
    rw [(materialAmplitudePrimary V α sm).chartMean_reweight (fun _=>a) (fun _=>pos) e θ z]
    change a*(materialAmplitudePrimary V α sm).chartMean e θ z u v=0
    rw [materialAmplitudePrimary_mean V α sm e (original_mixed_chart_maximal (site:=site) _) θ hz]
    have hα : α (e.symm z) = 0 := image_eq_zero_of_notMem_tsupport off
    simp [hα,dz]
  apply chartForm_eq_of_slots
  intro l k
  change materialSlotForm _ _ _=0
  rw [materialSlotForm_read]
  apply Finset.sum_eq_zero
  intro a _
  rw [E₀.positive_mean_off R order p C par band i a d z _ _ hz off,sub_zero]
  apply Finset.sum_eq_zero
  intro m _
  rw [show (∫θ,(E₀.chargedBandPrimary R order p C par band i a d (((step:ℝ)/d)^n)
      (physicalLatticeSite (step:ℝ) m)).chartMean e θ z (nativeSlotBasis n l) (nativeSlotBasis n k) ∂(E₀.gaussian R order i).law₀)=
      (∫_:((R i.val).packet.commonBody),(0:ℝ) ∂(E₀.gaussian R order i).law₀) by
    apply integral_congr_ae
    filter_upwards [] with θ
    apply gone
    exact mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg step.property.le hd.le) _) ((R i.val).packet.density a).property)
      (le_max_left _ _)]
  exact integral_zero _ _

private theorem ReachedGaussianPartition.charged_grid_form_regular_price (order p N J Ngrid:ℕ) (fit:N+p+1≤J)
    (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hp:0<h) (i:↥E₀.labels) (count:ℕ) (counted:(R i.val).packet.count≤count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate cap:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate cap)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass joint:ℝ) (prices:ℕ→ℝ) (step:{t:ℝ//0<t}):
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let stages:=E₀.sharedTargets R order C
    let d:=Real.sqrt (h^x)
    let V:=ball (R i.val).center (E₀.width i.val/2)
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let ν:=2*par.β/x
    let f:=fun uv:Fin n×Fin n=>physicalFrozenGridBasisFee p N Ngrid count uv.1 uv.2 amp mass joint rate cap ν
      positive (physical_band_radius par band).1 prices
    let sc:= (d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid
    G.law₀.real univ≤mass → (∀a,(P.density a:ℝ)≤mass) → (∀U⊆P.window,P.JointCoefficientPrice J w U joint) →
    (∀j≤p,∀a,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    (∀a,E₀.admitsBand R order par x h i a)→ d≤(w:ℝ)→(step:ℝ)≤d →
    (∀a,∀c∈closedBall (R i.val).center (E₀.width i.val),0≤E₀.actualStrength R order p C i a d c) →
    let F:=E₀.chargedGridErrorForm R order p C par band i d step
    ContDiffOn ℝ ∞ F (site.chart (owner i.val)).target ∧
      WeightedJetBound N ⟨h^x,Real.rpow_pos_of_pos hp _⟩ V F
        (sc*(‖materialSlotAssembler (n:=n)‖*∑uv:Fin n×Fin n,|f uv|)) := by
  classical
  intro G P stages d V amp ν f sc lawMass sheetMass gaussian weights admitted within mesh floor F
  let e:=site.chart (owner i.val)
  let δ:{s:ℝ//0<s}:=⟨h^x,Real.rpow_pos_of_pos hp _⟩
  let g:=fun (b:Fin n×Fin n) (a:Fin P.count) (z:Model)=>
    E₀.chargedPhysicalGridMean R order p C par band i a d step (nativeSlotBasis n b.1) (nativeSlotBasis n b.2) z-
    E₀.positiveBandMean R order p C par band i a (nativeSlotBasis n b.1) (nativeSlotBasis n b.2) d z
  let slot:=fun b:Fin n×Fin n=>fun z:Model=>∑a:Fin P.count,g b a z
  have oneRow(b:Fin n×Fin n)(a:Fin P.count):=E₀.charged_grid_mean_price R order p N J Ngrid fit C par band i a cut rate cap positive
    early b.1 (nativeSlotBasis n b.1) (nativeSlotBasis n b.2) w one bumps siteSmall mass joint prices lawMass (sheetMass a) gaussian
    (fun j hj=>weights j hj a) h hp (admitted a) within (floor a) step mesh
  have regular(b:Fin n×Fin n):ContDiffOn ℝ ∞ (slot b) V:=ContDiffOn.sum fun a _=>(oneRow b a).1
  have ownerReg:ContDiffOn ℝ ∞ F V:=materialSlotForm_smooth _ (fun j k=>regular (j,k))
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have nn:0≤sc:=add_nonneg (pow_nonneg (div_nonneg dd.le w.property.le) _)
    (pow_nonneg (div_nonneg step.property.le dd.le) _)
  have rr:ContDiffOn ℝ ∞ F e.target:=by
    intro z hz
    by_cases live:e.symm z∈tsupport (E₀.amplitude R i)
    · have active:=E₀.subordinate i (by rwa [←((E₀.amplitude_data R).1 i).2.2.1])
      have inV:z∈V:=by
        have h2 : e (e.symm z) ∈ V := Set.mem_preimage.mp active.2
        rwa [e.right_inv hz] at h2
      exact (ownerReg.contDiffAt (isOpen_ball.mem_nhds inV)).contDiffWithinAt
    · have gone:∀ᶠ y in 𝓝 z,e.symm y∉tsupport (E₀.amplitude R i):=
        (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hz)).preimage_mem_nhds
          ((isClosed_tsupport _).isOpen_compl.mem_nhds live)
      have zero:F=ᶠ[𝓝 z] 0:=by
        filter_upwards [gone,e.open_target.mem_nhds hz] with y off mem
        exact E₀.charged_grid_off R order p C par band i dd step y mem off
      exact (contDiffAt_const.congr_of_eventuallyEq zero).contDiffWithinAt
  refine ⟨rr,?_⟩
  let cap₁:=sc*∑b:Fin n×Fin n,|f b|
  have capNN:0≤cap₁:=mul_nonneg nn (Finset.sum_nonneg fun b _=>abs_nonneg _)
  have per(b:Fin n×Fin n):WeightedJetBound N δ V (slot b) cap₁:=by
    refine ⟨capNN,?_⟩
    intro k hk z hz
    change (δ:ℝ)^k*‖iteratedFDeriv ℝ k (fun y=>∑a:Fin P.count,g b a y) z‖≤_
    rw [iteratedFDeriv_fun_sum_apply (fun a _=>((oneRow b a).1.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp))]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg δ.property.le _)).trans
    rw [Finset.mul_sum]
    let price:=∑j:Fin (p+1),∑s:Fin 4,
      (2^N*((max 1 (max ‖nativeSlotBasis n b.1‖ ‖nativeSlotBasis n b.2‖))^2*(2^N*amp*amp))*(1+mass*prices j.val))*
      ((∑l:Fin (N+1),(originalFrozenGridFees n N (p-j.val) l.val Ngrid b.1 (maskedMomentSlot
        (nativeSlotBasis n b.1) (nativeSlotBasis n b.2) s) rate cap ν mass joint positive (physical_band_radius par band).1).1)+
       (∑l:Fin (N+1),(originalFrozenGridFees n N (p-j.val) l.val Ngrid b.1 (maskedMomentSlot
        (nativeSlotBasis n b.1) (nativeSlotBasis n b.2) s) rate cap ν mass joint positive (physical_band_radius par band).1).2))
    calc
      _≤∑_a:Fin P.count, sc*|price|:=Finset.sum_le_sum fun a _=>
        ((oneRow b a).2.2 k hk z hz).trans (mul_le_mul_of_nonneg_left (le_abs_self price) nn)
      _=sc*((P.count:ℝ)*|price|):=by simp [nsmul_eq_mul];ring
      _≤sc*|f b|:=by
        change _≤sc*|((count:ℝ)*price)|
        have hcnt : |(count:ℝ)| = (count:ℝ) := abs_of_nonneg (Nat.cast_nonneg count)
        rw [abs_mul,hcnt]
        gcongr
      _≤cap₁:=mul_le_mul_of_nonneg_left (material_fee_le_sum (fun b=>|f b|) (fun _=>abs_nonneg _) b) nn
  have all:=weighted_jet_finite_family slot isOpen_ball regular (Subset.rfl : V⊆V) δ N cap₁ capNN per
  have whole:=weighted_jet_linear_image materialSlotAssembler (fun z b=>slot b z) isOpen_ball
    (contDiffOn_pi.mpr regular) (Subset.rfl : V⊆V) δ N le_rfl all
  have hF : (⇑(materialSlotAssembler (n:=n)) ∘ fun z b => slot b z) = F := rfl
  rw [hF] at whole
  change WeightedJetBound N δ V F (sc * (‖materialSlotAssembler (n:=n)‖ * ∑ uv : Fin n × Fin n, |f uv|))
  simpa only [cap₁,mul_comm,mul_left_comm,mul_assoc] using whole

theorem ReachedGaussianPartition.sum_funded_patch_jets (i₀:L) (w δ:{t:ℝ//0<t})
    (bumps:E₀.PhysicalBumps R w) (small:(δ:ℝ)≤1) (siteSmall:(site.scale:ℝ)≤1) (N:ℕ)
    (F:↥E₀.labels→Model→ChartForm Model) (sym:∀i z u v,F i z u v=F i z v u)
    (smooth:∀i,ContDiffOn ℝ ∞ (F i) (site.chart (owner i.val)).target)
    (gone:∀i z,z∈(site.chart (owner i.val)).target→
      (site.chart (owner i.val)).symm z∉tsupport (E₀.amplitude R i)→F i z=0)
    (B:ℝ) (nn:0≤B) (native:∀i,WeightedJetBound N δ (ball (R i.val).center (E₀.width i.val/2)) (F i) B) :
    let ob:=site.chart i₀
    let e:=fun i:↥E₀.labels=>site.chart (owner i.val)
    let Xi:=fun i=>materialPatchTensor (e i) (F i) (sym i)
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
    WeightedJetBound N δ (CenteredGaussianMenu.sourceInterior site i₀)
      (fun z=>∑i:↥E₀.labels,chartTensorField ob (Xi i).val z)
      ((physicalMaterialOverlap (n:=n) M L:ℝ)*(materialTensorPullbackPrice N A*B)) := by
  classical
  intro ob e Xi A
  let Z:=CenteredGaussianMenu.sourceInterior site i₀
  let field:=fun i:↥E₀.labels=>chartTensorField ob (Xi i).val
  let bill:=compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun l=>(site.closed l).isCompact) site.inside (N+1)
  have Apos:1≤A:=bill.choose_spec.1
  have feeNN:0≤materialTensorPullbackPrice N A*B:=mul_nonneg (materialTensorPullbackPrice_pos N Apos).le nn
  have target:Z⊆ob.target:=fun z hz=>(interior_subset hz).1
  have support(i:↥E₀.labels):tsupport (E₀.amplitude R i)⊆(e i).source:=by
    rw [((E₀.amplitude_data R).1 i).2.2.1]
    exact (E₀.subordinate i).trans inter_subset_left
  have reg(i:↥E₀.labels):ContDiffOn ℝ ∞ (field i) ob.target:=
    materialPatchTensor_regular (e i) (original_mixed_chart_maximal (site:=site) _) (F i) (sym i)
      (smooth i) (tsupport (E₀.amplitude R i)) (isClosed_tsupport _) (support i) (gone i)
      ob (original_mixed_chart_maximal (site:=site) _)
  have outside(i:↥E₀.labels)(z:Model)(hz:z∈ob.target)(off:ob.symm z∉tsupport (E₀.amplitude R i)):
      field i=ᶠ[𝓝 z] 0:=by
    have far:∀ᶠ y in 𝓝 z,ob.symm y∉tsupport (E₀.amplitude R i):=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds off)
    filter_upwards [far,ob.open_target.mem_nhds hz] with t far target'
    by_cases source:ob.symm t∈(e i).source
    · change chartTensorField ob (materialPatchTensor (e i) (F i) (sym i)).val t=0
      rw [materialPatchTensor_observed (e i) ob (original_mixed_chart_maximal (site:=site) _)
        (original_mixed_chart_maximal (site:=site) _) _ _ target' source]
      dsimp only [Function.comp_apply]
      have hne : (site.chart (owner i.val)).symm (e i (ob.symm t)) ∉ tsupport (E₀.amplitude R i) := by
        dsimp only [e]
        rwa [(site.chart (owner i.val)).left_inv source]
      rw [gone i (e i (ob.symm t)) ((e i).map_source source) hne]
      ext u v
      rfl
    · ext u v
      change (if ob.symm t∈(e i).source then forgetScalarForm _ else 0)
        (inverseChartTangent ob t u) (inverseChartTangent ob t v)=0
      simp [source]
  have per(i:↥E₀.labels):WeightedJetBound N δ Z (field i) (materialTensorPullbackPrice N A*B):=by
    refine ⟨feeNN,?_⟩
    intro k hk z hz
    by_cases live:ob.symm z∈tsupport (E₀.amplitude R i)
    · let g:Model→Model:=(e i:M→Model) ∘ (ob.symm:Model→M)
      let Ω:=ob.target ∩ (ob.symm:Model→M) ⁻¹' (e i).source
      have op:IsOpen Ω:=ob.isOpen_inter_preimage_symm (e i).open_source
      have active:=E₀.subordinate i (by rwa [←((E₀.amplitude_data R).1 i).2.2.1])
      have here:z∈Ω:=⟨target hz,active.1⟩
      have inRoom:g z∈(E₀.equation R i).domain:=((E₀.buffer i.val).2
        (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall active.2))).1
      have src:=(R i.val).source (subset_closure inRoom)
      have inCore:ob.symm z∈site.window (owner i.val):=by
        have h:(e i).symm (e i (ob.symm z))∈site.window (owner i.val):=(interior_subset src).2
        rwa [(e i).left_inv active.1] at h
      have derivative(j:ℕ)(first:1≤j)(last:j≤N+1):‖iteratedFDeriv ℝ j g z‖≤A^j:=
        bill.choose_spec.2 (owner i.val) i₀ (site.center (owner i.val)) (site.center i₀) site.scale
          siteSmall j first last z here.1 ⟨inCore,(interior_subset hz).2⟩
      have sg:ContDiffOn ℝ ∞ g Ω:=maximalTransition_contDiffOn
        (original_mixed_chart_maximal (site:=site) (owner i.val)) (original_mixed_chart_maximal (site:=site) i₀)
      have ats:WeightedJetBound N δ ({g z}:Set Model) (F i) B:=by
        refine ⟨nn,?_⟩
        intro j hj u hu
        rw [Set.mem_singleton_iff.mp hu]
        exact (native i).2 j hj _ active.2
      have pull:=material_tensor_pullback_point_price g (F i) op (e i).open_target sg (smooth i)
        z here ((e i).map_source active.1) δ small N Apos ats derivative
      have same:field i=ᶠ[𝓝 z] (fun y=>(F i (g y)).bilinearComp (fderiv ℝ g y) (fderiv ℝ g y)):=by
        filter_upwards [op.mem_nhds here] with u hu
        exact materialPatchTensor_observed (e i) ob (original_mixed_chart_maximal (site:=site) _)
          (original_mixed_chart_maximal (site:=site) _) (F i) (sym i) hu.1 hu.2
      rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
      exact pull.2 k hk z (mem_singleton z)
    · have zero:iteratedFDeriv ℝ k (field i) z=0:=by
        simpa only [iteratedFDeriv_zero,Pi.zero_apply] using ((outside i z (target hz) live).iteratedFDeriv ℝ k).eq_of_nhds
      rw [zero,norm_zero,mul_zero]
      exact feeNN
  obtain ⟨hw,_,_,_,overlap,supportEq,_⟩:=bumps
  apply weighted_jet_sum_overlap field ob.open_target reg target δ N _ per feeNN
  intro z hz
  let patch:=fun i:↥E₀.labels=>materialPhysicalBump (e i) (R i.val).center (⟨(w:ℝ),hw⟩:{s:ℝ//0<s})
  apply le_trans (b:=((Finset.univ:Finset ↥E₀.labels).filter (fun i=>ob.symm z∈tsupport (patch i))).card)
  · apply Finset.card_le_card
    intro i hi
    have live:ob.symm z∈tsupport (E₀.amplitude R i):=by
      by_contra off
      exact (notMem_tsupport_iff_eventuallyEq.mpr (outside i z (target hz) off)) (Finset.mem_filter.mp hi).2
    have agree:tsupport (E₀.amplitude R i)=tsupport (patch i):=(materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (supportEq i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,agree ▸ live⟩
  · exact overlap (ob.symm z)

/-- The spatial lattice error in every genuine observation chart. The
multiplicity is the paid physical overlap and both covariant slots
are transported before the derivatives of the error are taken. -/
theorem ReachedGaussianPartition.charged_grid_observer_price (order p N J Ngrid:ℕ) (fit:N+p+1≤J)
    (C:ℝ) (count:ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hh:0<h)
    (rate cap:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate cap)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass joint:ℝ) (prices:ℕ→ℝ) (step:{s:ℝ//0<s}) :
    let stages:=E₀.sharedTargets R order C
    let d:=Real.sqrt (h^x)
    let H₀:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
    let ν:=2*par.β/x
    let fee:=physicalFrozenGridObserverFee n p N Ngrid count H₀ A rate cap ν mass joint positive
      (physical_band_radius par band).1 prices (physicalMaterialOverlap (n:=n) M L)
    (∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀i:↥E₀.labels,∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀i:↥E₀.labels,∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀i:↥E₀.labels,∀j≤p,∀a,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    (∀i:↥E₀.labels,∀a,E₀.admitsBand R order par x h i a) → d≤w → (step:ℝ)≤d →
    (∀i:↥E₀.labels,∀a,∀z∈closedBall (R i.val).center (E₀.width i.val),
      0≤E₀.actualStrength R order p C i a d z) →
    ∀o:L,let ob:=site.chart o
    WeightedJetBound N ⟨h^x,Real.rpow_pos_of_pos hh _⟩ (CenteredGaussianMenu.sourceInterior site o)
      (fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.chargedGridErrorTensor R order p C par band i d step).val z)
      (((d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid)*fee) := by
  classical
  intro stages d H₀ A ν fee lawMass sheetMass gaussian weights admitted within mesh floor o ob
  let Z:=CenteredGaussianMenu.sourceInterior site o
  let F:=fun i:↥E₀.labels=>E₀.chargedGridErrorForm R order p C par band i d step
  let sc:=(d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid
  let f:=fun ab:Fin n×Fin n=>physicalFrozenGridBasisFee p N Ngrid count ab.1 ab.2 H₀ mass joint rate cap ν positive
    (physical_band_radius par band).1 prices
  let B:=sc*(‖materialSlotAssembler (n:=n)‖*∑ab:Fin n×Fin n,|f ab|)
  let δ:{t:ℝ//0<t}:=⟨h^x,Real.rpow_pos_of_pos hh _⟩
  have dd:0<d:=Real.sqrt_pos.mpr δ.property
  have small:δ.val≤1:=by
    change h^x≤1
    rw [←Real.sq_sqrt (Real.rpow_nonneg hh.le x)]
    exact pow_le_one₀ dd.le (within.trans one)
  have bound(i:↥E₀.labels):=E₀.charged_grid_form_regular_price R order p N J Ngrid fit C par band hh i count (counted i)
    (cut i) rate cap positive (early i) w one bumps siteSmall mass joint prices step (lawMass i) (sheetMass i)
    (gaussian i) (weights i) (admitted i) within mesh (floor i)
  have nn:0≤B:=mul_nonneg (add_nonneg (pow_nonneg (div_nonneg dd.le w.property.le) _)
      (pow_nonneg (div_nonneg step.property.le dd.le) _))
    (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun uv _=>abs_nonneg _)))
  have total:=E₀.sum_funded_patch_jets R o w δ bumps small siteSmall N F
    (fun i=>E₀.charged_grid_symmetric R order p C par band i d step)
    (fun i=>(bound i).1) (fun i=>E₀.charged_grid_off R order p C par band i dd step)
    B nn (fun i=>(bound i).2)
  have eqn:(physicalMaterialOverlap (n:=n) M L:ℝ)*(materialTensorPullbackPrice N A*B)=sc*fee:=by
    dsimp only [B,fee,physicalFrozenGridObserverFee,f]
    ring
  rw [←eqn]
  exact total

/-- The Bochner sum in the observer is taken at the very same physical
sites. In particular the phase and spatial chart are not frozen before
differentiation. -/
def ReachedGaussianPartition.chargedGridObserverMean (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (d:ℝ) (step:{s:ℝ//0<s}) (ob:OpenPartialHomeomorph M Model) (z:Model):ChartForm Model:=
  let K:=closedBall (R i.val).center (E₀.width i.val)
  let G:=E₀.gaussian R order i
  ∑a:Fin (R i.val).packet.count,∑m∈physicalLatticeSites K (isCompact_closedBall _ _) step,
    ∫θ,(E₀.chargedBandPrimary R order p C par band i a d (((step:ℝ)/d)^n)
      (physicalLatticeSite (step:ℝ) m)).chartMean ob θ z ∂G.law₀

theorem ReachedGaussianPartition.charged_grid_angular_jets (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a)
    (ob:OpenPartialHomeomorph M Model) (maximal:ob∈maximalAtlas IM ∞ M)
    (c:Model) (hc:c∈(E₀.equation R i).domain) (jac:ℝ) (k:ℕ) :
    let d:=Real.sqrt (h^x)
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let U:=E₀.chargedBandPrimary R order p C par band i a d jac c
    ContinuousOn (fun q:Model×P.commonBody=>iteratedFDeriv ℝ k (U.chartMean ob q.2) q.1) (ob.target ×ˢ univ):=by
  intro d G P U
  let ν:=2*par.β/x
  let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let row:=E₀.unitPacket R order i a
  let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
  let mark:=fun θ:Θ=>row.raw (θ,(d,c))
  have buf:(d,c)∈row.buffer:=by rw [(E₀.unitPacket_cylinder R order i a).1];exact hc
  have legal:d∈Ioc 0 (Q.plan a).cap:=⟨Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _),
    ((E₀.admitsBand_iff R order par band hh i a).mp admitted).2⟩
  have sr:PolynomialMarkSmooth mark:=by
    let Φ:=fun θ:Θ=>(θ,(d,c))
    have smooth:ContDiff ℝ ∞ Φ:=contDiff_id.prodMk contDiff_const
    exact ⟨row.smooth.width.comp smooth,row.smooth.weight.comp smooth,row.smooth.frequency.comp smooth,
      row.smooth.damping.comp smooth,row.smooth.chirp.comp smooth,
      fun l=>(row.smooth.realCoeff l).comp smooth,fun l=>(row.smooth.imagCoeff l).comp smooth⟩
  have footprint:tsupport (E₀.amplitude R i)⊆(site.chart (owner i.val)).source:=by
    rw [((E₀.amplitude_data R).1 i).2.2.1];exact (E₀.subordinate i).trans inter_subset_left
  let gain:=jac*(P.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c)
  exact gaussian_amplitude_observer_jets (Q.plan a) legal (row.placed _ buf) mark sr (row.marks _ buf)
    (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 footprint gain ob maximal k

theorem ReachedGaussianPartition.charged_grid_angular_integrable (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a)
    (ob:OpenPartialHomeomorph M Model) (maximal:ob∈maximalAtlas IM ∞ M) (z:Model) (hz:z∈ob.target)
    (c:Model) (hc:c∈(E₀.equation R i).domain) (jac:ℝ) :
    let d:=Real.sqrt (h^x)
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let U:=E₀.chargedBandPrimary R order p C par band i a d jac c
    Integrable (fun θ=>U.chartMean ob θ z) G.law₀:=by
  intro d G P U
  letI : IsFiniteMeasure G.law₀ := G.law₀_finite
  exact integrable_of_continuousOn_iteratedFDeriv0 hz
    (E₀.charged_grid_angular_jets R order p C par band hh i a admitted ob maximal c hc jac 0)

/-- All material derivatives of the actual integrated grid exist in every original observing chart.
The finite angular rule is absent from this statement. -/
theorem ReachedGaussianPartition.charged_grid_observer_regular (order p m:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (admitted:∀a,E₀.admitsBand R order par x h i a)
    (step:{s:ℝ//0<s}) (ob:OpenPartialHomeomorph M Model) (maximal:ob∈maximalAtlas IM ∞ M) :
    ContDiffOn ℝ m (E₀.chargedGridObserverMean R order p C par band i (Real.sqrt (h^x)) step ob) ob.target := by
  classical
  let d:=Real.sqrt (h^x)
  let G:=E₀.gaussian R order i
  let law:=G.law₀
  let P:=(R i.val).packet
  let K:=closedBall (R i.val).center (E₀.width i.val)
  let sites:=physicalLatticeSites K (isCompact_closedBall _ _) step
  let loc : (Fin n → ℤ) → Model := physicalLatticeSite (n := n) (step:ℝ)
  let jac:=((step:ℝ)/d)^n
  letI : IsFiniteMeasure law:=G.law₀_finite
  apply ContDiffOn.sum (s:=Finset.univ)
  intro a _
  apply ContDiffOn.sum (s:=sites)
  intro m₁ hm
  let U:=E₀.chargedBandPrimary R order p C par band i a d jac (loc m₁)
  have active:loc m₁∈(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
    ((mem_physicalLatticeSites K (isCompact_closedBall _ _) step _).mp hm)
  let integral:NativeMeanObservation P.commonBody Model (ChartForm Model) m:=
    U.observed ob maximal ∅ isCompact_empty (empty_subset _)
      (fun k _=>E₀.charged_grid_angular_jets R order p C par band hh i a (admitted a)
        ob maximal (loc m₁) active jac k)
  exact integral.mean_regular law

/-- The intrinsic error section reads as the full installed spatial
lattice minus the continuous positive tensor in every observer, even
on the complement of the native chart. -/
theorem ReachedGaussianPartition.charged_grid_observer_read (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (admitted:∀a,E₀.admitsBand R order par x h i a)
    (step:{s:ℝ//0<s}) (ob:OpenPartialHomeomorph M Model) (maximal:ob∈maximalAtlas IM ∞ M) :
    let d:=Real.sqrt (h^x)
    let F:=E₀.chargedGridErrorTensor R order p C par band i d step
    let full:=E₀.integratedRoomTensor R order p C par band i d
    EqOn (chartTensorField ob F.val) (E₀.chargedGridObserverMean R order p C par band i d step ob-
      chartTensorField ob full.val) ob.target := by
  classical
  intro d F full z hz
  let e:=site.chart (owner i.val)
  let K:=closedBall (R i.val).center (E₀.width i.val)
  let sites:=physicalLatticeSites K (isCompact_closedBall _ _) step
  let jac:=((step:ℝ)/d)^n
  let loc : (Fin n → ℤ) → Model := physicalLatticeSite (n := n) (step:ℝ)
  let G:=E₀.gaussian R order i
  let U:=fun (a:Fin (R i.val).packet.count) (m:Fin n→ℤ)=>E₀.chargedBandPrimary R order p C par band i a d jac (loc m)
  let Ψ:=fun (a:Fin (R i.val).packet.count) (m:Fin n→ℤ) (θ:(R i.val).packet.commonBody)=>
    physicalHermitianMeanTensor ((U a m).realPosition θ) ((U a m).imagPosition θ)
  let grid:=E₀.chargedGridObserverMean R order p C par band i d step
  let Δ:=E₀.chargedGridErrorForm R order p C par band i d step
  let avg:=E₀.integratedRoomForm R order p C par band i d
  have own:e∈maximalAtlas IM ∞ M:=original_mixed_chart_maximal (site:=site) _
  have into:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have inside(m:Fin n→ℤ)(hm:m∈sites):loc m∈(E₀.equation R i).domain:=into
    ((mem_physicalLatticeSites K (isCompact_closedBall _ _) step m).mp hm)
  have ev (chart:OpenPartialHomeomorph M Model) (hc:chart∈maximalAtlas IM ∞ M)
      (t:Model) (ht:t∈chart.target) (u v:Model):
      grid chart t u v=∑a:Fin (R i.val).packet.count,∑m∈sites,∫θ,(U a m).chartMean chart θ t u v ∂G.law₀:=by
    dsimp only [grid,ReachedGaussianPartition.chargedGridObserverMean]
    simp only [_root_.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro m hm
    exact ((bilinearEvaluation u v).integral_comp_comm
      (E₀.charged_grid_angular_integrable R order p C par band hh i a (admitted a) chart hc t ht (loc m) (inside m hm) jac)).symm
  have combine(t:Model)(ht:t∈e.target):Δ t+avg t=grid e t:=by
    apply chartForm_eq_of_slots
    intro a b
    change materialSlotForm _ (nativeSlotBasis n a) (nativeSlotBasis n b)+
      materialSlotForm _ (nativeSlotBasis n a) (nativeSlotBasis n b)=_
    rw [materialSlotForm_read,materialSlotForm_read,ev e own t ht,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact sub_add_cancel _ _
  by_cases active:ob.symm z∈e.source
  · let g:Model→Model:=(e:M→Model) ∘ (ob.symm:Model→M)
    have et:g z∈e.target:=e.map_source active
    have moved: grid ob z=(grid e (g z)).bilinearComp (fderiv ℝ g z) (fderiv ℝ g z):=by
      ext u v
      change grid ob z u v=grid e (g z) (fderiv ℝ g z u) (fderiv ℝ g z v)
      rw [ev ob maximal z hz,ev e own (g z) et]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro m _
      apply integral_congr_ae
      exact ae_of_all _ (fun θ=>quarticPacketComponent_chart_transition e ob own maximal
        (Ψ a m θ).val z u v hz active)
    have eΔ:=materialPatchTensor_observed e ob own maximal Δ
      (E₀.charged_grid_symmetric R order p C par band i d step) hz active
    have ef:=materialPatchTensor_observed e ob own maximal avg
      (E₀.integrated_room_symmetric R order p C par band i d) hz active
    change chartTensorField ob (materialPatchTensor e Δ _).val z=grid ob z-chartTensorField ob (materialPatchTensor e avg _).val z
    rw [eΔ,ef,moved,←combine (g z) et]
    ext u v
    change Δ (g z) _ _=(Δ (g z) _ _+avg (g z) _ _)-avg (g z) _ _
    ring
  · have vanish (A:Model→ChartForm Model) (sA:∀t u v,A t u v=A t v u):
        chartTensorField ob (materialPatchTensor e A sA).val z=0:=by
      ext u v
      change (if ob.symm z∈e.source then forgetScalarForm _ else 0)
        (inverseChartTangent ob z u) (inverseChartTangent ob z v)=0
      simp [active]
    change chartTensorField ob (materialPatchTensor e Δ _).val z=grid ob z-chartTensorField ob (materialPatchTensor e avg _).val z
    rw [vanish,vanish,sub_zero]
    symm
    let α:=E₀.amplitude R i
    let sm:=((E₀.amplitude_data R).1 i).1
    have foot:tsupport α⊆e.source:=by
      rw [((E₀.amplitude_data R).1 i).2.2.1]
      exact (E₀.subordinate i).trans inter_subset_left
    have dead:ob.symm z∉tsupport α:=fun h=>active (foot h)
    have «near»:∀ᶠ q in 𝓝 z,ob.symm q∉tsupport α:=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds dead)
    have zero:α ∘ (ob.symm:Model→M)=ᶠ[𝓝 z] (0:Model→ℝ):=«near».mono fun t q=>show α (ob.symm t) = 0 from image_eq_zero_of_notMem_tsupport q
    have dz:fderiv ℝ (α ∘ (ob.symm:Model→M)) z=0:=by rw [zero.fderiv_eq];simp
    have gone (V:GlobalSamplingPrimary (R i.val).packet.commonBody n M)(b:ℝ)(nn:0≤b)(θ:(R i.val).packet.commonBody)(u v:Model):
        ((materialAmplitudePrimary V α sm).reweight (fun _=>b)).chartMean ob θ z u v=0:=by
      rw [(materialAmplitudePrimary V α sm).chartMean_reweight (fun _=>b) (fun _=>nn) ob θ z]
      change b*(materialAmplitudePrimary V α sm).chartMean ob θ z u v=0
      rw [materialAmplitudePrimary_mean V α sm ob maximal θ hz]
      have hα : α (ob.symm z) = 0 := image_eq_zero_of_notMem_tsupport dead
      simp [hα,dz]
    ext u v
    rw [ev ob maximal z hz]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro m _
    have value (θ:(R i.val).packet.commonBody):(U a m).chartMean ob θ z u v=0:=by
      apply gone
      exact mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg step.property.le (Real.sqrt_nonneg _)) _) ((R i.val).packet.density a).property)
        (le_max_left _ _)
    simp only [value,integral_zero]

end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
