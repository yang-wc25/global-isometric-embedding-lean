import CriticalEmbedding.Feedback.ActualSupportCosts

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section FailedRadialRoom
open Installation.PolarGap
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
section TransitionPrice
section RegisteredCoreCost
open GlobalEmbedding.Upgrade
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section UniformCore
section GaugeCubatureResolve
section GaugeFeedbackRows
open GlobalEmbedding.Paper.SymmetricSquareNorms
section GaugeNodeBudget

section RegisteredActualProfiles
open Metric

def registeredReturnTariff (k : ℕ) (A value P : ℝ) : ℝ :=
  let B := value+P+value*P*2
  2^(k+1)*A*B + 2^(k+1)*A*B

set_option maxHeartbeats 15000000 in
private theorem registered_return_profile_pair {value P A : ℝ}
    (U : FixedGaussianMaterial site) (m : PolynomialMark (Fin 1) n (criticalDim n))
    (z : X) (d : Pos) (χ : X → ℝ) (center : U.center = z)
    (width : U.width = d) (cut : U.cutoff = χ)
    (C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y)
    (n₀ : ‖m.realCoeff 0‖ ≤ value) (n₁ : ‖m.imagCoeff 0‖ ≤ value)
    (p₀ : ‖C₀‖ ≤ P) (p₁ : ‖C₁‖ ≤ P) (l₀ : ‖L₀‖ ≤ value*P) (l₁ : ‖L₁‖ ≤ value*P)
    (small : (d:ℝ) ≤ 1) (Z : Set X) (k : ℕ)
    (coord : ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (fun y : X => (d:ℝ) • y) 2)
    (sig : ∀ b, ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (registeredGaugeSignal m χ b) A) :
    let c := registeredGroundCarrier m χ 1 d z false
    let s := registeredGroundCarrier m χ 1 d z true
    let V := fun g f => registeredGaugeField g f z ((d:ℝ)^2)
      (m.realCoeff 0) (m.imagCoeff 0) C₀ C₁ L₀ L₁
    U.nativeReal = V c s → U.nativeImag = V s (-c) →
    ∃ f g : X → Y,
      U.nativeReal = GaussianPrimary.realPosition m.frequency f g z d ∧
      U.nativeImag = GaussianPrimary.imagPosition m.frequency f g z d ∧
      ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (fun y => GaussianPrimary.envelope y • f y)
        (registeredReturnTariff k A value P) ∧
      ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (fun y => GaussianPrimary.envelope y • g y)
        (registeredReturnTariff k A value P) := by
  intro c s V re im
  let H := { U with frequency := m.frequency }
  obtain ⟨B,_,ctr,wd,fr,co,_,br,bi⟩ := registered_gauge_material H m rfl C₀ C₁ L₀ L₁
  have ctr' : B.center = z := ctr.trans center
  have wd' : B.width = d := wd.trans width
  have co' : B.cutoff = χ := co.trans cut
  obtain ⟨r,i⟩ := registered_gauge_profiles B m fr C₀ C₁ L₀ L₁
    (by simpa only [ctr,wd,co] using br) (by simpa only [ctr,wd,co] using bi)
  change B.frequency = m.frequency at fr
  simp only [H,center,width,cut] at br bi
  simp only [wd',co'] at r i
  refine ⟨B.realShape,B.imagShape,?_,?_,?_,?_⟩
  · have eq : U.nativeReal = B.nativeReal := re.trans br.symm
    rw [eq,FixedGaussianMaterial.nativeReal,fr,ctr',wd']
  · have eq : U.nativeImag = B.nativeImag := im.trans bi.symm
    rw [eq,FixedGaussianMaterial.nativeImag,fr,ctr',wd']
  all_goals
    have ds : (d:ℝ)^2 ≤ 1 := pow_le_one₀ d.property.le small
    have nr : ‖m.realCoeff 0+(d:ℝ)^2 • C₁‖ ≤ value+P := by
      refine (norm_add_le _ _).trans (add_le_add n₀ ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) ds).trans p₁
    have ni : ‖m.imagCoeff 0-(d:ℝ)^2 • C₀‖ ≤ value+P := by
      refine (norm_sub_le _ _).trans (add_le_add n₁ ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) ds).trans p₀
    have pr := (ForcingJet.sub isOpen_univ (subset_univ Z)
      (ForcingJet.const (m.realCoeff 0+(d:ℝ)^2 • C₁))
      (ForcingJet.linear isOpen_univ (subset_univ Z) L₀ coord)).increase
        (add_le_add nr (mul_le_mul_of_nonneg_right l₀ (by norm_num : (0:ℝ) ≤ 2)))
    have pi₁ := (ForcingJet.sub isOpen_univ (subset_univ Z)
      (ForcingJet.const (m.imagCoeff 0-(d:ℝ)^2 • C₀))
      (ForcingJet.linear isOpen_univ (subset_univ Z) L₁ coord)).increase
        (add_le_add ni (mul_le_mul_of_nonneg_right l₁ (by norm_num : (0:ℝ) ≤ 2)))
  · change ForcingJet _ _ _ _ (registeredCoreProfile B false) _
    rw [r]
    exact ForcingJet.sub isOpen_univ (subset_univ Z)
      (ForcingJet.product isOpen_univ (subset_univ Z) (sig false) pr)
      (ForcingJet.product isOpen_univ (subset_univ Z) (sig true) pi₁)
  · change ForcingJet _ _ _ _ (registeredCoreProfile B true) _
    rw [i]
    exact ForcingJet.add isOpen_univ (subset_univ Z)
      (ForcingJet.product isOpen_univ (subset_univ Z) (sig true) pr)
      (ForcingJet.product isOpen_univ (subset_univ Z) (sig false) pi₁)


set_option maxHeartbeats 45000000 in
theorem ReachedGaussianPartition.registered_actual_profiles
    (order k : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (θ : (R i.val).packet.commonBody) (T U : FixedGaussianMaterial site)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate)
    (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {weight α K : ℝ} (ha : 0 < α) (right : (R i.val).packet.RightPrice K)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (w : Pos) (within : Real.sqrt (site.amplitude^x) ≤ (w:ℝ)) (bumps : E₀.PhysicalBumps R w) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := site.amplitude^par.β
    let «D» := E₀.chargedGridBody R order par (x:=x) site.positive i a z
    let Z := GaussianPrimary.offset z d '' «D»
    let m := ((E₀.gaussian R order i).menu a).mark θ ((d:ℝ),z)
    let fee := registeredReturnTariff k (registeredNodeSignalPrice site rate value positive (k+1))
      value (K/α)
    T.cutoff = (fun y => materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
      (z+(d:ℝ) • y) * (R i.val).ground.cut (τ • y)) →
    T.source = owner i.val → T.chart.symm '' T.body ⊆ tsupport (E₀.amplitude R i) →
    E₀.RegisteredActualStrain R order i a z d θ T U →
    U.source = owner i.val ∧ U.body ⊆ «D» ∧
    ∃ f g : X → Y,
      U.nativeReal = GaussianPrimary.realPosition m.frequency f g z d ∧
      U.nativeImag = GaussianPrimary.imagPosition m.frequency f g z d ∧
      ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (fun y => GaussianPrimary.envelope y • f y) fee ∧
      ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (fun y => GaussianPrimary.envelope y • g y) fee := by
  intro d τ «D» Z m fee masked home held strain
  obtain ⟨src,ctr,wd,_,co,body,re,im,_⟩ := strain
  have sub : U.body ⊆ «D» := by
    intro y hy
    refine ⟨?_,?_⟩
    · have same : tsupport U.cutoff ⊆ tsupport (fun v => (R i.val).ground.cut (τ • v)) := by
        rw [co,masked]
        apply closure_mono
        intro v hv
        exact (mul_ne_zero_iff.mp hv).2
      change y ∈ primaryCutoffBody U.cutoff U.center U.width at hy
      rw [ctr,wd] at hy
      exact (primaryCutoffBody_offset _ z d y).2 (same ((primaryCutoffBody_offset _ z d y).1 hy))
    · have eq : T.chart = site.chart (owner i.val) := congrArg site.chart home
      rw [eq] at held
      exact held ⟨y,body ▸ hy,rfl⟩
  refine ⟨src.trans home,sub,?_⟩
  have tp : 0 < τ := Real.rpow_pos_of_pos site.positive _
  have tone : τ ≤ 1 := Real.rpow_le_one site.positive.le site.small par.beta_pos.le
  have fine : (d:ℝ) ≤ τ := by
    change Real.sqrt (site.amplitude^x) ≤ site.amplitude^par.β
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul site.positive.le]
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    rcases band with h | h <;> rw [h] <;> linarith only [par.fine_width,blockExponent_pos stage]
  have small := fine.trans tone
  let D₀ := primaryCutoffBody (fun y => (R i.val).ground.cut (τ • y)) z d
  have cp : IsCompact D₀ := primaryCutoffBody_compact _
    (by
      have co : IsCompact (tsupport (fun y : X => (R i.val).ground.cut (τ • y))) := by
        apply (isCompact_closedBall (0:X) (2/τ)).of_isClosed_subset (isClosed_tsupport _)
        intro y hy
        have live := (R i.val).ground.cutSupport
          ((tsupport_comp_subset_preimage _ (continuous_const_smul τ)) hy)
        rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos tp,mul_comm] at live
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (le_div_iff₀ tp).mpr live
      exact co) z d
  have coord : ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (fun y : X => (d:ℝ) • y) 2 := by
    have id₀ := registered_node_offset z d τ tp tone (R i.val).ground.cut (R i.val).ground.cutSupport
      D₀ cp Subset.rfl (k+1)
    have into : «D» ⊆ D₀ := inter_subset_left
    have id₁ := registered_trim_jet id₀ Subset.rfl (Set.image_mono into)
    apply (ForcingJet.scale isOpen_univ (subset_univ Z) (d:ℝ) id₁).increase
    rw [abs_of_pos d.property]
    exact (mul_le_mul_of_nonneg_right fine (by positivity : 0 ≤ 2/τ)).trans_eq
      (by rw [mul_comm,div_mul_cancel₀ _ tp.ne'])
  have sig (b : Bool) : ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (registeredGaugeSignal m T.cutoff b)
      (registeredNodeSignalPrice site rate value positive (k+1)) := by
    rw [masked]
    exact E₀.registered_gauge_signal R order (k+1) i a cut rate value positive early d w small within
      bumps site.smallScale τ ⟨tp.le,tone⟩ z hz θ Z b
  let A := R i.val
  let field := A.packet.original a
  let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
  let N := fun k => field.angular.realGround k pt
  let ξ := m.frequency
  let b := field.angular.right pt
  let lift := registeredSlowColumn (site:=site) (owner i.val) z
  let C := fun k => lift (b k)
  let L₀ := registeredGaugeSlope ξ (b 0) (C 0) (lift ξ)
  let L₁ := registeredGaugeSlope ξ (b 1) (C 1) (lift ξ)
  have size : ‖(m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))‖ ≤ value :=
    ((R i.val).gaussian_mark_bounds (materialChartPart (site.chart (owner i.val)) (E₀.part i))
      (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order rate value early a θ ⟨z,hz⟩ (d:ℝ)).2
  simp only [Prod.norm_def,max_le_iff] at size
  have paid : ∀ β, ‖lift β‖ ≤ |site.slope| * (‖β‖/α) :=
    fun β => (registered_slow_column (site:=site) (owner i.val) z β ha floor).1
  have uniform := E₀.registered_node_slope R i a z hz θ ha right
  obtain ⟨v₀,h₀⟩ := registered_node_lift ha size.1 (le_max_left ‖b 0‖ ‖b 1‖) lift paid
  obtain ⟨v₁,h₁⟩ := registered_node_lift ha size.1 (le_max_right ‖b 0‖ ‖b 1‖) lift paid
  have hn := mul_le_mul_of_nonneg_left uniform ((norm_nonneg _).trans size.1)
  have gate : A.ground.gate z = 1 := (A.ground.plateau z (subset_closure hz)).eq_of_nhds
  have rc : m.realCoeff 0 = N 0 := by
    change A.ground.gate z • N 0 = N 0
    rw [gate,one_smul]
  have ic : m.imagCoeff 0 = N 1 := by
    change A.ground.gate z • N 1 = N 1
    rw [gate,one_smul]
  apply registered_return_profile_pair U m z d T.cutoff ctr wd co (C 0) (C 1) L₀ L₁
    size.2.2.2.1 size.2.2.2.2 (v₀.trans uniform) (v₁.trans uniform) (h₀.trans hn) (h₁.trans hn)
    small Z k coord sig
  · try dsimp only
    rw [rc,ic]
    exact re
  · try dsimp only
    rw [rc,ic]
    exact im

#print axioms ReachedGaussianPartition.registered_actual_profiles
end RegisteredActualProfiles

set_option maxHeartbeats 16000000 in
/-- Transport the projection of the corrected material at the physical
wavelength. At an inactive observation all derivatives vanish. -/
theorem registered_strain_observer {site : Site} (U : FixedGaussianMaterial site)
    (N : ℕ) (δ : Pos) (narrow : site.δ ≤ (δ:ℝ)) (C : ℝ)
    (paid : ∀ u v : X, ForcingJet N δ U.chart.target U.body
      (U.spatialSite.sourceProjection site.reference site.σ u v) (C*(‖u‖*‖v‖)))
    (o : L) (z : X) (hz : z ∈ site.obs o) (u v : X) :
    let factor := gaussianProjectionFactor site.atlas site.window site.closed site.inside N
    let charge := if (site.chart o).symm z ∈ U.chart.symm '' U.body then factor*C else 0
    ForcingJet N ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {z}
      (fun y => chartTensorField (site.chart o) (linearStrain (I:=IM) site.σ site.reference
        (U.onManifold U.nativeReal)) y u v) (charge*(‖u‖*‖v‖)) := by
  intro factor charge
  let e := site.chart o
  let S₀ := U.spatialSite
  let T := gaussianProjectionTransition site.atlas site.window site.closed site.inside N
  have spec := gaussianProjectionFactor_spec site.atlas site.window site.closed site.inside N
  have tn : 0 ≤ T := zero_le_one.trans spec.1
  have fnn : 0 ≤ factor := spec.2.1
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have ht : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have ds : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have pair := mul_nonneg (norm_nonneg u) (norm_nonneg v)
  have fee : 0 ≤ C*(‖u‖*‖v‖) := (paid u v).budget.2.1
  have pay : 0 ≤ charge*(‖u‖*‖v‖) := by
    dsimp only [charge]
    split
    · rw [mul_assoc]
      exact mul_nonneg fnn fee
    · exact (zero_mul (‖u‖*‖v‖)).symm.le
  have smooth : ContDiffOn ℝ ∞ (chartTensorField e
      (linearStrain (I:=IM) site.σ site.reference (U.onManifold U.nativeReal))) e.target := by
    change ContDiffOn ℝ ∞ (chartTensorField e
      (site.σ⁻¹ • metricCrossTerm (I:=IM) site.reference (U.onManifold U.nativeReal))) e.target
    rw [chartTensorField_smul]
    exact (chartTensorField_metricCrossTerm_contDiffOn e he _ _ site.smooth U.real_spec.1).const_smul (site.σ⁻¹)
  have reg := (smooth.clm_apply (contDiffOn_const (c:=u))).clm_apply (contDiffOn_const (c:=v))
  refine ⟨reg,reg.of_le (by simp),pay,?_⟩
  intro k hk y hy
  have hyz : y = z := Set.mem_singleton_iff.mp hy
  subst y
  suffices Nonempty (QuarticComponentJet (fun t => quarticPacketComponent e u v
      (linearStrain (I:=IM) site.σ site.reference S₀.realPosition) t) z k site.δ
      (charge*(‖u‖*‖v‖))) by
    obtain ⟨p⟩ := this
    have h := p.bound
    rw [iteratedFDerivWithin_of_isOpen k p.isOpen p.mem] at h
    exact h
  apply S₀.linearStrain_jet_on_support e he site.reference site.σ u v z ht k site.δ _ pay
  intro hit
  have active : (site.chart o).symm z ∈ U.chart.symm '' U.body := hit
  have xmem : U.chart (e.symm z) ∈ U.body := by
    obtain ⟨x,hx,eq⟩ := active
    change U.chart ((site.chart o).symm z) ∈ U.body
    rw [← eq,U.chart.right_inv (U.target hx)]
    exact hx
  have tr := spec.2.2.2 site.center site.scale site.smallScale U.source o z hz (U.window active)
  have read (q : ℕ) (hq : q ≤ k) (a b : X) :
      site.δ^q*‖iteratedFDeriv ℝ q (S₀.sourceProjection site.reference site.σ a b)
        (U.chart (e.symm z))‖ ≤ max 0 C*‖a‖*‖b‖ := by
    have row := (paid a b).budget.2.2 q (hq.trans hk) _ xmem
    rw [mul_assoc (max 0 C)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dp.le narrow q) (norm_nonneg (iteratedFDeriv ℝ q
      (S₀.sourceProjection site.reference site.σ a b) (U.chart (e.symm z))))).trans
      (row.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C)
        (mul_nonneg (norm_nonneg a) (norm_nonneg b))))
  have cn : 0 ≤ max 0 C := le_max_left _ _
  obtain ⟨p⟩ := S₀.observed_projection_bound e he site.reference site.smooth site.σ z ht hit
    k site.δ T (max 0 C) dp ds tn cn (fun j hj hq => tr j hj (by omega)) read u v
  refine ⟨⟨p.window,p.isOpen,p.mem,p.reg,p.bound.trans ?_⟩⟩
  have cap : max 0 C*(‖u‖*‖v‖) = C*(‖u‖*‖v‖) := by
    rw [mul_comm (max 0 C),mul_max_of_nonneg _ _ pair,mul_zero,mul_comm _ C,max_eq_right fee]
  dsimp only [charge]
  rw [if_pos active,mul_assoc (packetTransportPrice T k),cap,mul_assoc factor]
  exact mul_le_mul_of_nonneg_right (spec.2.2.1 k hk) fee

#print axioms registered_strain_observer

set_option maxHeartbeats 12000000 in
/-- Read the actual reweighted angular position of the same node in an
arbitrary observing chart, including its square-root sheet weight. -/
theorem registered_reweighted_strain_observer {site : Site} (U : FixedGaussianMaterial site)
    (f : M → Y) (magnitude : ℝ)
    (re : f = magnitude • U.onManifold U.nativeReal)
    (N : ℕ) (δ : Pos) (narrow : site.δ ≤ (δ:ℝ)) (C : ℝ)
    (paid : ∀ u v : X, ForcingJet N δ U.chart.target U.body
      (U.spatialSite.sourceProjection site.reference site.σ u v) (C*(‖u‖*‖v‖)))
    (o : L) (z : X) (hz : z ∈ site.obs o) (u v : X) :
    let factor := gaussianProjectionFactor site.atlas site.window site.closed site.inside N
    let charge := if (site.chart o).symm z ∈ U.chart.symm '' U.body then factor*C else 0
    ForcingJet N ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {z}
      (fun y => chartTensorField (site.chart o)
        (linearStrain (I:=IM) site.σ site.reference f) y u v)
      (|magnitude|*(charge*(‖u‖*‖v‖))) := by
  intro factor charge
  have ht : z ∈ (site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have op := (site.chart o).open_target
  have sub := Set.singleton_subset_iff.mpr ht
  have row := registered_strain_observer U N δ narrow C paid o z hz u v
  apply ForcingJet.congr op sub (ForcingJet.scale op sub magnitude row)
  intro y _
  rw [re]
  exact CriticalEmbedding.Endpoint.primary_strain_smul site.reference
    (U.onManifold U.nativeReal) U.real_spec.1 site.σ magnitude (site.chart o) u v y

#print axioms registered_reweighted_strain_observer

/-- Both admitted bands pay the observation width. The remaining
power is recorded exactly, before counts or angular weights. -/
theorem registered_strain_band_scale (site : Site) {stage : ℕ}
    (P : PhysicalFeedbackParameters n stage)
    (fine : site.exponent = blockExponent stage+2*P.β) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*P.β) :
    let d := Real.sqrt (site.amplitude^x)
    site.δ ≤ d^2 ∧ (2*d/site.amplitude^P.β)^2 = 4*site.amplitude^(x-2*P.β) := by
  intro d
  have sq : d^2 = site.amplitude^x := Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)
  constructor
  · rw [sq]
    change site.amplitude^site.exponent ≤ site.amplitude^x
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    rw [fine]
    rcases band with h | h
    · exact h.le.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) P.beta_pos.le))
    · exact h.le
  · rw [div_pow,mul_pow,sq,Real.rpow_sub site.positive,
      show 2*P.β = P.β + P.β by ring,Real.rpow_add site.positive,pow_two (site.amplitude^P.β)]
    ring

#print axioms registered_strain_band_scale

set_option maxHeartbeats 5500000 in
/-- At one corrected node, the real and imaginary positions use the
same gain. Their Hermitian mean contains the original angular weight
exactly once, even if the sheet strength vanishes. -/
theorem OriginalAngularAtoms.registered_reweighted_position
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {site : Site}
    (Q : OriginalAngularAtoms ν) (raw : GlobalSamplingPrimary Θ n M)
    (j : Fin Q.count) (U : FixedGaussianMaterial site)
    (step d : Pos) (density : ℝ≥0) (value gain : ℝ) :
    let jac := ((step:ℝ)/(d:ℝ))^n
    let strength := (density:ℝ)*max 0 value
    let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
    let B := Q.positions (raw.reweight (fun _ => gain))
    let magnitude := Real.sqrt gain*amp
    (Q.positions raw).realPosition j = amp • U.onManifold U.nativeReal →
    (Q.positions raw).imagPosition j = amp • U.onManifold U.nativeImag →
    B.realPosition j = magnitude • U.onManifold U.nativeReal ∧
    B.imagPosition j = magnitude • U.onManifold U.nativeImag ∧
    ∀ (ob : OpenPartialHomeomorph M X), ob ∈ maximalAtlas IM ∞ M →
      ∀ y ∈ ob.target, ob.symm y ∈ U.chart.source →
      let t := (U.chart : M → X) ∘ ob.symm
      ∀ u v : X, B.chartMean ob j y u v =
        (max 0 gain * (jac * (Q.weight j * strength))) *
          registeredNativeGram U (t y) (fderiv ℝ t y u) (fderiv ℝ t y v) := by
  intro jac strength amp B magnitude re im
  have er : B.realPosition j = magnitude • U.onManifold U.nativeReal := by
    change Real.sqrt (Q.weight j) • (Real.sqrt gain • raw.realPosition (Q.point j)) = _
    rw [smul_comm]
    change Real.sqrt gain • (Q.positions raw).realPosition j = _
    rw [re,smul_smul] <;> rfl
  have ei : B.imagPosition j = magnitude • U.onManifold U.nativeImag := by
    change Real.sqrt (Q.weight j) • (Real.sqrt gain • raw.imagPosition (Q.point j)) = _
    rw [smul_comm]
    change Real.sqrt gain • (Q.positions raw).imagPosition j = _
    rw [im,smul_smul] <;> rfl
  refine ⟨er,ei,?_⟩
  have jp : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le d.property.le) _
  have sp : 0 ≤ strength := mul_nonneg density.property (le_max_left _ _)
  have g : (Real.sqrt gain)^2 = max 0 gain := by
    rcases le_total 0 gain with h | h
    · rw [Real.sq_sqrt h,max_eq_right h]
    · rw [Real.sqrt_eq_zero_of_nonpos h,max_eq_left h,pow_two,mul_zero]
  have square : magnitude^2 = max 0 gain * (jac * (Q.weight j * strength)) := by
    dsimp only [magnitude,amp]
    rw [mul_pow,mul_pow,g,Real.sq_sqrt jp,Real.sq_sqrt (mul_nonneg (Q.positive j).le sp)]
  intro ob hob y hy live t u v
  exact (registered_slot_pull U B j magnitude er ei ob hob y hy live u v).trans
    (congrArg (fun q : ℝ => q * registeredNativeGram U (t y)
      (fderiv ℝ t y u) (fderiv ℝ t y v)) square)

#print axioms OriginalAngularAtoms.registered_reweighted_position

set_option maxHeartbeats 65000000 in
/-- Recover the strain estimates from an arbitrary already selected
masked grid at this failed state. The input tariff is not reselected. -/
theorem RegisteredFailedStage.registered_masked_strain_read
    {weightL α : ℝ} {orderCap : ℕ} {aux : ℕ → TransferBlock}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
      failed.stage orderCap failed.state)
    (depth : ℕ) (grade : depth+1 ≤ orderCap)
    {x : ℝ} (band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β) :
    let site := physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
      g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    ∀ {own : M → L} (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (own y))
        site (own y) tensor metric (laws (own y)) (body (own y)) r y)
      (part : ReachedGaussianPartition rooms),
      (∀ y, (rooms y).active ⊆ site.obs (own y)) →
      part.width = (fun y => (rooms y).radius/2) →
      ∀ (order p : ℕ) (scalar : ℝ) (step : Pos)
        (atoms : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          OriginalAngularAtoms (part.gaussian rooms order i).law₀)
        (w : Pos), Real.sqrt (site.amplitude^x) ≤ (w:ℝ) → part.PhysicalBumps rooms w →
      (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
      ∀ (rate value : ℝ) (positive : 0 < rate),
      (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds r rate value) →
      ∀ K : ℝ, 0 < α → (∀ i : ↥part.labels, (rooms i.val).packet.RightPrice K) →
      (∀ i a, part.admitsBand rooms order P x site.amplitude i a) →
      ∀ (prim : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M)
        (F : ℕ → ℝ), part.RegisteredMaskedGrid rooms order p scalar step atoms P band prim F →
      let τ := site.amplitude^P.β
      ∀ (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step))),
        let Q := atoms i l
        let loc := (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm l
        let a := loc.1
        let z := physicalLatticeSite (step:ℝ) loc.2.val
        let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let jac := ((step:ℝ)/(d:ℝ))^n
        let strength := ((rooms i.val).packet.density a:ℝ)*max 0 (part.actualStrength rooms order p scalar i a d z)
        let frozen := part.chargedGridPrimary rooms order p scalar P band i d step l
        ∃ T U : Fin Q.count → FixedGaussianMaterial site,
          (∀ j, (T j).cutoff = fun y =>
            materialChartPart (site.chart (own i.val)) (part.amplitude rooms i) (z+(d:ℝ) • y) *
              (rooms i.val).ground.cut (site.amplitude^P.β • y)) ∧
          (∀ j k, Q.point j = Q.point k → U j = U k) ∧
          (∀ j, let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
            (U j).source = (T j).source ∧ (U j).body = (T j).body ∧
            (T j).source = own i.val ∧ (T j).chart.symm '' (T j).body ⊆ tsupport (part.amplitude rooms i) ∧
            (∀ y ∈ (T j).body, ∀ k, |(y-z) k| ≤ (d:ℝ)*(3/site.amplitude^P.β)) ∧
            (Q.positions frozen).realPosition j = amp • (T j).onManifold (T j).nativeReal ∧
            (Q.positions frozen).imagPosition j = amp • (T j).onManifold (T j).nativeImag ∧
            (Q.positions (prim i l)).realPosition j = amp • (U j).onManifold (U j).nativeReal ∧
            (Q.positions (prim i l)).imagPosition j = amp • (U j).onManifold (U j).nativeImag ∧
            ∀ (k:ℕ) (u v:X),
              let raw := fun (B : FixedGaussianMaterial site) (y : X) => registeredNativeGram (site:=site) B y u v
              ForcingJet k d univ univ (raw (T j) - raw (U j))
                ((d:ℝ)^2*F k*(‖u‖*‖v‖))) ∧
          (∀ j, part.RegisteredActualStrain rooms order i a z d (Q.point j) (T j) (U j)) ∧
          ∀ j,
            let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
            let V := U j
            let Z := part.chargedGridBody rooms order P (x:=x) site.positive i a z
            let m := ((part.gaussian rooms order i).menu a).mark (Q.point j) ((d:ℝ),z)
            V.source = own i.val ∧ V.body ⊆ Z ∧
            (∀ k : ℕ,
              let η := registeredReturnTariff k
                (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α)
              ∃ f g : X → Y,
                V.nativeReal = GaussianPrimary.realPosition m.frequency f g z d ∧
                V.nativeImag = GaussianPrimary.imagPosition m.frequency f g z d ∧
                ForcingJet (k+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset z d '' Z)
                  (fun y => GaussianPrimary.envelope y • f y) η ∧
                ForcingJet (k+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset z d '' Z)
                  (fun y => GaussianPrimary.envelope y • g y) η) ∧
            ∀ gain : ℝ,
              let B := Q.positions ((prim i l).reweight (fun _ => gain))
              let magnitude := Real.sqrt gain*amp
              B.realPosition j = magnitude • V.onManifold V.nativeReal ∧
              B.imagPosition j = magnitude • V.onManifold V.nativeImag ∧
              (∀ (ob : OpenPartialHomeomorph M X), ob ∈ maximalAtlas IM ∞ M →
                ∀ y ∈ ob.target, ob.symm y ∈ V.chart.source →
                let t := (V.chart : M → X) ∘ ob.symm
                ∀ u v : X, B.chartMean ob j y u v =
                  (max 0 gain * (jac * (Q.weight j * strength))) *
                    registeredNativeGram V (t y) (fderiv ℝ t y u) (fderiv ℝ t y v)) ∧
              ∀ k < depth, ∀ (o : L) (y : X), y ∈ site.obs o → ∀ u v : X,
                let ρ := 2*(d:ℝ)/τ
                let fee := registeredStrainTariff k (max 1 weightL)
                  (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K site.slope
                let T₀ := gaussianProjectionFactor site.atlas site.window site.closed site.inside k
                let charge := if (site.chart o).symm y ∈ V.chart.symm '' V.body
                  then T₀*(ρ^2*fee) else 0
                ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
                  (fun t => chartTensorField (site.chart o)
                    (linearStrain (I:=IM) site.σ site.reference (B.realPosition j)) t u v)
                  (|magnitude|*(charge*(‖u‖*‖v‖))) := by
  intro site own rooms part seen width order p scalar step atoms w within bumps cut rate value
    positive early K ha right admitted prim F grid τ
  have floor (i : ↥part.labels) (z : X) (hz : z ∈ (part.equation rooms i).domain) :=
    RegisteredFailedStage.radial_slow_floor_with_prices (aux:=aux) failed smooth hμ hμ₁
      P geometry phase₀ wave₀ source (own i.val) z (seen i.val hz)
  intro i l Q loc a z d jac strength frozen
  obtain ⟨T,U,masked,agree,info,strain,paid⟩ :=
    RegisteredFailedStage.registered_masked_strain_rows (h:=h) (tensor:=tensor)
      (metric:=metric) (H:=H) (laws:=laws) (body:=body) (r:=r) (aux:=aux)
      failed smooth hμ hμ₁ P geometry phase₀ wave₀ exp source band (own:=own) rooms part
      seen width order p scalar step atoms w within bumps cut rate value positive early K ha
      right admitted prim F grid i l
  refine ⟨T,U,masked,agree,info,strain,?_⟩
  intro j amp V Z m
  have hz : z ∈ (part.equation rooms i).domain :=
    (part.buffer i.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (Metric.closedBall (rooms i.val).center (part.width i.val))
        (isCompact_closedBall _ _) step _).mp loc.2.property)
  obtain ⟨_,_,home,held,_,_,_,re,im,_⟩ := info j
  have profiles (k : ℕ) :=
    part.registered_actual_profiles rooms order k i a z hz (Q.point j) (T j) V (cut i) rate value
      positive (early i) ha (right i) (floor i z hz) P band w within bumps (masked j) home held (strain j)
  refine ⟨(profiles 0).1,(profiles 0).2.1,fun k => (profiles k).2.2,?_⟩
  intro gain B magnitude
  obtain ⟨er,ei,mean⟩ := Q.registered_reweighted_position (prim i l) j V step d
    ((rooms i.val).packet.density a) (part.actualStrength rooms order p scalar i a d z) gain re im
  refine ⟨er,ei,mean,?_⟩
  intro k hk o y hy u v ρ fee T₀ charge
  have enough : k+2 ≤ orderCap := by omega
  have narrow : site.δ ≤ (d:ℝ)^2 := (registered_strain_band_scale site P rfl band).1
  exact registered_reweighted_strain_observer V (B.realPosition j) magnitude er k
    ⟨(d:ℝ)^2,pow_pos d.property _⟩ narrow (ρ^2*fee)
    (fun a b => (paid j k enough a b).1) o y hy u v

#print axioms RegisteredFailedStage.registered_masked_strain_read

set_option maxHeartbeats 65000000 in
/-- The purchased depth supplies both the masked grid and its physical
strain estimates for all smaller orders, with the same material witnesses
for every order. The first-jet floor is read at the installed source. -/
theorem RegisteredFailedStage.registered_masked_strain_purchase
    {weightL α : ℝ} {orderCap : ℕ} {aux : ℕ → TransferBlock}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
      failed.stage orderCap failed.state)
    (depth : ℕ) (grade : depth+1 ≤ orderCap)
    {x : ℝ} (band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β) :
    let site := physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
      g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    ∀ {own : M → L} (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (own y))
        site (own y) tensor metric (laws (own y)) (body (own y)) r y)
      (part : ReachedGaussianPartition rooms),
      (∀ y, (rooms y).active ⊆ site.obs (own y)) →
      part.width = (fun y => (rooms y).radius/2) →
      ∀ (order p : ℕ) (scalar : ℝ) (step : Pos)
        (atoms : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          OriginalAngularAtoms (part.gaussian rooms order i).law₀)
        (w : Pos), Real.sqrt (site.amplitude^x) ≤ (w:ℝ) → part.PhysicalBumps rooms w →
      (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
      ∀ (rate value : ℝ) (positive : 0 < rate),
      (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds r rate value) →
      ∀ K : ℝ, 0 < α → (∀ i : ↥part.labels, (rooms i.val).packet.RightPrice K) →
      (∀ i a, part.admitsBand rooms order P x site.amplitude i a) →
      let τ := site.amplitude^P.β
      let F := fun k => registeredGaugeNodePrice k τ
        (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α)
      (∀ k, 0 ≤ F k) ∧
      ∃ (prim : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M),
      part.RegisteredMaskedGrid rooms order p scalar step atoms P band prim F ∧
      ∀ (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step))),
        let Q := atoms i l
        let loc := (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm l
        let a := loc.1
        let z := physicalLatticeSite (step:ℝ) loc.2.val
        let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let jac := ((step:ℝ)/(d:ℝ))^n
        let strength := ((rooms i.val).packet.density a:ℝ)*max 0 (part.actualStrength rooms order p scalar i a d z)
        let frozen := part.chargedGridPrimary rooms order p scalar P band i d step l
        ∃ T U : Fin Q.count → FixedGaussianMaterial site,
          (∀ j, (T j).cutoff = fun y =>
            materialChartPart (site.chart (own i.val)) (part.amplitude rooms i) (z+(d:ℝ) • y) *
              (rooms i.val).ground.cut (site.amplitude^P.β • y)) ∧
          (∀ j k, Q.point j = Q.point k → U j = U k) ∧
          (∀ j, let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
            (U j).source = (T j).source ∧ (U j).body = (T j).body ∧
            (T j).source = own i.val ∧ (T j).chart.symm '' (T j).body ⊆ tsupport (part.amplitude rooms i) ∧
            (∀ y ∈ (T j).body, ∀ k, |(y-z) k| ≤ (d:ℝ)*(3/site.amplitude^P.β)) ∧
            (Q.positions frozen).realPosition j = amp • (T j).onManifold (T j).nativeReal ∧
            (Q.positions frozen).imagPosition j = amp • (T j).onManifold (T j).nativeImag ∧
            (Q.positions (prim i l)).realPosition j = amp • (U j).onManifold (U j).nativeReal ∧
            (Q.positions (prim i l)).imagPosition j = amp • (U j).onManifold (U j).nativeImag ∧
            ∀ (k:ℕ) (u v:X),
              let raw := fun (B : FixedGaussianMaterial site) (y : X) => registeredNativeGram (site:=site) B y u v
              ForcingJet k d univ univ (raw (T j) - raw (U j))
                ((d:ℝ)^2*F k*(‖u‖*‖v‖))) ∧
          (∀ j, part.RegisteredActualStrain rooms order i a z d (Q.point j) (T j) (U j)) ∧
          ∀ j,
            let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
            let V := U j
            let Z := part.chargedGridBody rooms order P (x:=x) site.positive i a z
            let m := ((part.gaussian rooms order i).menu a).mark (Q.point j) ((d:ℝ),z)
            V.source = own i.val ∧ V.body ⊆ Z ∧
            (∀ k : ℕ,
              let η := registeredReturnTariff k
                (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α)
              ∃ f g : X → Y,
                V.nativeReal = GaussianPrimary.realPosition m.frequency f g z d ∧
                V.nativeImag = GaussianPrimary.imagPosition m.frequency f g z d ∧
                ForcingJet (k+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset z d '' Z)
                  (fun y => GaussianPrimary.envelope y • f y) η ∧
                ForcingJet (k+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset z d '' Z)
                  (fun y => GaussianPrimary.envelope y • g y) η) ∧
            ∀ gain : ℝ,
              let B := Q.positions ((prim i l).reweight (fun _ => gain))
              let magnitude := Real.sqrt gain*amp
              B.realPosition j = magnitude • V.onManifold V.nativeReal ∧
              B.imagPosition j = magnitude • V.onManifold V.nativeImag ∧
              (∀ (ob : OpenPartialHomeomorph M X), ob ∈ maximalAtlas IM ∞ M →
                ∀ y ∈ ob.target, ob.symm y ∈ V.chart.source →
                let t := (V.chart : M → X) ∘ ob.symm
                ∀ u v : X, B.chartMean ob j y u v =
                  (max 0 gain * (jac * (Q.weight j * strength))) *
                    registeredNativeGram V (t y) (fderiv ℝ t y u) (fderiv ℝ t y v)) ∧
              ∀ k < depth, ∀ (o : L) (y : X), y ∈ site.obs o → ∀ u v : X,
                let ρ := 2*(d:ℝ)/τ
                let fee := registeredStrainTariff k (max 1 weightL)
                  (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K site.slope
                let T₀ := gaussianProjectionFactor site.atlas site.window site.closed site.inside k
                let charge := if (site.chart o).symm y ∈ V.chart.symm '' V.body
                  then T₀*(ρ^2*fee) else 0
                ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
                  (fun t => chartTensorField (site.chart o)
                    (linearStrain (I:=IM) site.σ site.reference (B.realPosition j)) t u v)
                  (|magnitude|*(charge*(‖u‖*‖v‖))) := by
  intro site own rooms part seen width order p scalar step atoms w within bumps cut rate value
    positive early K ha right admitted τ F
  have floor (i : ↥part.labels) (z : X) (hz : z ∈ (part.equation rooms i).domain) :=
    RegisteredFailedStage.radial_slow_floor_with_prices (aux:=aux) failed smooth hμ hμ₁
      P geometry phase₀ wave₀ source (own i.val) z (seen i.val hz)
  obtain ⟨nn,prim,grid⟩ := part.registered_gauge_masked_grid rooms right order p scalar step
    atoms P band w within bumps cut rate value positive early weightL α ha admitted floor
  exact ⟨nn,prim,grid,RegisteredFailedStage.registered_masked_strain_read
    (h:=h) (tensor:=tensor) (metric:=metric) (H:=H) (laws:=laws) (body:=body) (r:=r)
    (aux:=aux) failed smooth hμ hμ₁ P geometry phase₀ wave₀ exp source depth grade band
    (own:=own) rooms part seen width order p scalar step atoms w within bumps cut rate value
    positive early K ha right admitted prim F grid⟩

#print axioms RegisteredFailedStage.registered_masked_strain_purchase

set_option maxHeartbeats 12000000 in
/-- The recovered pair of profiles prices the actual reweighted real
position at every observer. The affine phase uses the original mark,
and the charge is supported on the corrected material's own body. -/
theorem registered_native_profile_position {site : Site} (V : FixedGaussianMaterial site)
    (N : ℕ) (d : Pos) (z : X) (ξ : StrongDual ℝ X) (value profile : ℝ) (Z : Set X)
    (inside : V.body ⊆ Z) (small : (d:ℝ) ≤ 1) (band : site.δ ≤ (d:ℝ)^2)
    (freq : ‖ξ‖ ≤ value)
    (profiles : ∃ f g : X → Y,
      V.nativeReal = GaussianPrimary.realPosition ξ f g z d ∧
      V.nativeImag = GaussianPrimary.imagPosition ξ f g z d ∧
      ForcingJet (N+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset z d '' Z)
        (fun y => GaussianPrimary.envelope y • f y) profile ∧
      ForcingJet (N+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset z d '' Z)
        (fun y => GaussianPrimary.envelope y • g y) profile)
    (f₀ : M → Y) (magnitude : ℝ) (re : f₀ = magnitude • V.onManifold V.nativeReal)
    (nn : 0 ≤ magnitude) (o : L) (y : X) (hy : y ∈ site.obs o) :
    NativePacketBound (site.chart o) y N site.δ f₀
      (magnitude * (if (site.chart o).symm y ∈ V.chart.symm '' V.body then
        packetTransitionPrice (site.transition N) N * spatialPrimaryNativePrice N value profile else 0)) := by
  classical
  obtain ⟨f,g,rf,ig,jr,ji⟩ := profiles
  have sub : GaussianPrimary.offset z d '' V.body ⊆ GaussianPrimary.offset z d '' Z :=
    Set.image_mono inside
  have pn : 0 ≤ profile := jr.budget.2.1
  let raw : SampledGaussianMaterial V.chart V.body (V.onManifold V.nativeReal)
      (V.onManifold V.nativeImag) (GaussianPrimary.phase ξ z) ((d:ℝ)^2) N :=
    ⟨z,ξ,d,rfl,f,g,V.chart.target,univ,V.chart.open_target,isOpen_univ,V.target,Subset.rfl,
      (fun _ _ => mem_univ _),(fun _ _ => rfl),
      (fun t ht => (V.real_spec.2.2 t ht).eq_of_nhds.trans (congrFun rf t)),
      (fun t ht => (V.imag_spec.2.2 t ht).eq_of_nhds.trans (congrFun ig t)),
      ⟨profile,pn⟩,
      ⟨jr.smooth,jr.budget.1,pn,fun k hk t ht => jr.budget.2.2 k hk t (sub ht)⟩,
      ⟨ji.smooth,ji.budget.1,pn,fun k hk t ht => ji.budget.2.2 k hk t (sub ht)⟩⟩
  have native := (spatialPrimary_observed_native site V raw small band o y hy).1
  have tn : 0 ≤ packetTransitionPrice (site.transition N) N := by
    have tr : 0 ≤ site.transition N := zero_le_one.trans
      (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N).1
    unfold packetTransitionPrice
    positivity
  have cap : spatialPrimaryNativePrice N ‖ξ‖ profile ≤ spatialPrimaryNativePrice N value profile := by
    unfold spatialPrimaryNativePrice
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    apply mul_le_mul_of_nonneg_right _ pn
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le_max_left 1 freq) (N+1))
      (by positivity)
  have charge :
      (if (site.chart o).symm y ∈ V.chart.symm '' V.body then
        packetTransitionPrice (site.transition N) N * spatialPrimaryNativePrice N ‖ξ‖ profile else 0) ≤
      (if (site.chart o).symm y ∈ V.chart.symm '' V.body then
        packetTransitionPrice (site.transition N) N * spatialPrimaryNativePrice N value profile else 0) := by
    split_ifs <;> first | exact mul_le_mul_of_nonneg_left cap tn | exact le_rfl
  have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have ht := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hy
  rw [re]
  apply nativePacketBound_nonnegative_smul V.real_spec.1 he ht nn
  exact ⟨native.1.trans charge,fun k hk => (native.2 k hk).trans charge⟩

#print axioms registered_native_profile_position

set_option maxHeartbeats 16000000 in
/-- Decode a single physical mode, before summation. Its two material
fields and its unit-phase Hermitian pairing all use the same angular slot. -/
theorem ReachedGaussianPartition.registered_return_layout
    (order : ℕ) (step d : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (gain : E₀.registeredSheetIndex R step → ℝ) :
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms prim (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σ q : E₀.registeredSheetIndex R step, Fin 1 × Fin (atoms q.1 q.2).count
    let enum : Fin W.weight.count ≃ layout := (Fintype.equivFin layout).symm
    ∀ a : Fin W.weight.count,
      let node := enum a
      let i := node.1.1
      let l := node.1.2
      let Q := atoms i l
      let j := node.2.2
      let B := Q.positions ((raw i l).reweight (fun _ => gain node.1))
      let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
      let z := physicalLatticeSite (step:ℝ) loc.2.val
      let mark := ((E₀.gaussian R order i).menu loc.1).mark (Q.point j) ((d:ℝ),z)
      W.weight.realField a = B.realPosition j ∧ W.weight.imagField a = B.imagPosition j ∧
      W.weight.wavelength a = (d:ℝ)^2 ∧ W.label a = sampledPrimaryLabel a ∧
      E₀.chargedGridRoom R order step atoms a = i ∧
      E₀.chargedGridPhaseData R order step d atoms a = (owner i.val,z,mark.frequency) ∧
      ∀ (tab : WeightCarrierTable W.weight) (ob : OpenPartialHomeomorph M X) (y u v : X),
        fourierHermitianPair
          (weightFourierVelocity W.weight tab.phase ob (some a) y u)
          (weightFourierVelocity W.weight tab.phase ob (some a) y v) = B.chartMean ob j y u v := by
  intro prim W layout enum a node i l Q j B loc z mark
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro tab ob y u v
  exact hermitianPair_demodulated (tab.phase a y) (tab.unit a y)
    (weightChartVelocity ob (W.weight.realField a) y u) (weightChartVelocity ob (W.weight.imagField a) y u)
    (weightChartVelocity ob (W.weight.realField a) y v) (weightChartVelocity ob (W.weight.imagField a) y v)

#print axioms ReachedGaussianPartition.registered_return_layout

set_option maxHeartbeats 80000000 in
/-- Fix the corrected materials before choosing the return gains. The
actual finite Fourier fields retain the native Gram factor and the
strain estimate at the physical observation width for every gain. -/
theorem RegisteredFailedStage.registered_indexed_strain
    {weightL α : ℝ} {orderCap : ℕ} {aux : ℕ → TransferBlock}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
      failed.stage orderCap failed.state)
    (depth : ℕ) (grade : depth+1 ≤ orderCap)
    {x : ℝ} (band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β) :
    let site := physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
      g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    ∀ {own : M → L} (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (own y))
        site (own y) tensor metric (laws (own y)) (body (own y)) r y)
      (part : ReachedGaussianPartition rooms),
      (∀ y, (rooms y).active ⊆ site.obs (own y)) →
      part.width = (fun y => (rooms y).radius/2) →
      ∀ (order p : ℕ) (scalar : ℝ) (step : Pos)
        (atoms : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          OriginalAngularAtoms (part.gaussian rooms order i).law₀)
        (w : Pos), Real.sqrt (site.amplitude^x) ≤ (w:ℝ) → part.PhysicalBumps rooms w →
      (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
      ∀ (rate value : ℝ) (positive : 0 < rate),
      (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds r rate value) →
      ∀ K : ℝ, 0 < α → (∀ i : ↥part.labels, (rooms i.val).packet.RightPrice K) →
      (∀ i a, part.admitsBand rooms order P x site.amplitude i a) →
      ∀ (prim : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M)
        (F : ℕ → ℝ), part.RegisteredMaskedGrid rooms order p scalar step atoms P band prim F →
      let τ := site.amplitude^P.β
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let jac := ((step:ℝ)/(d:ℝ))^n
      let layout := Σ q : part.registeredSheetIndex rooms step, Fin 1 × Fin (atoms q.1 q.2).count
      let enum := (Fintype.equivFin layout).symm
      ∃ src : Fin (Fintype.card layout) → FixedGaussianMaterial site,
      ∀ gain : part.registeredSheetIndex rooms step → ℝ,
        let fresh := fun i l => (prim i l).reweight (fun _ => gain ⟨i,l⟩)
        let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
          ⟨originalSiteLatticeWeight atoms fresh (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩
        ∀ a : Fin W.weight.count,
          let node := enum a
          let i := node.1.1
          let l := node.1.2
          let Q := atoms i l
          let j := node.2.2
          let loc := (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm l
          let z := physicalLatticeSite (step:ℝ) loc.2.val
          let intensity := Q.weight j * (((rooms i.val).packet.density loc.1:ℝ) *
            max 0 (part.actualStrength rooms order p scalar i loc.1 d z))
          let magnitude := Real.sqrt (gain node.1)*(Real.sqrt jac*Real.sqrt intensity)
          let V := src a
          V.source = own i.val ∧ V.center = z ∧ V.width = d ∧
          V.body ⊆ part.chargedGridBody rooms order P (x:=x) site.positive i loc.1 z ∧
          W.weight.realField a = magnitude • V.onManifold V.nativeReal ∧
          W.weight.imagField a = magnitude • V.onManifold V.nativeImag ∧
          (∀ (tab : WeightCarrierTable W.weight) (ob : OpenPartialHomeomorph M X),
            ob ∈ maximalAtlas IM ∞ M → ∀ y ∈ ob.target, ob.symm y ∈ V.chart.source →
            let t := (V.chart : M → X) ∘ ob.symm
            ∀ u v : X, fourierHermitianPair
              (weightFourierVelocity W.weight tab.phase ob (some a) y u)
              (weightFourierVelocity W.weight tab.phase ob (some a) y v) =
              (max 0 (gain node.1)*(jac*intensity)) *
                registeredNativeGram V (t y) (fderiv ℝ t y u) (fderiv ℝ t y v)) ∧
          (∀ N : ℕ,
            let signal := registeredNodeSignalPrice site rate value positive (N+1)
            let profile := registeredReturnTariff N signal value (K/α)
            let price := packetTransitionPrice (site.transition N) N * spatialPrimaryNativePrice N value profile
            ∀ o y, y ∈ site.obs o →
            NativePacketBound (site.chart o) y N site.δ (W.weight.realField a)
              (magnitude * (if (site.chart o).symm y ∈ V.chart.symm '' V.body then price else 0))) ∧
          ∀ k < depth, ∀ (o : L) (y : X), y ∈ site.obs o → ∀ u v : X,
            let ρ := 2*(d:ℝ)/τ
            let fee := registeredStrainTariff k (max 1 weightL)
              (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K site.slope
            let T₀ := gaussianProjectionFactor site.atlas site.window site.closed site.inside k
            let charge := if (site.chart o).symm y ∈ V.chart.symm '' V.body then T₀*(ρ^2*fee) else 0
            ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
              (fun t => chartTensorField (site.chart o)
                (linearStrain (I:=IM) site.σ site.reference (W.weight.realField a)) t u v)
              (|magnitude|*(charge*(‖u‖*‖v‖))) := by
  classical
  intro site own rooms part seen width order p scalar step atoms w within bumps cut rate value
    positive early K ha right admitted prim F grid τ
  have slots :=
    RegisteredFailedStage.registered_masked_strain_read (h:=h) (tensor:=tensor)
      (metric:=metric) (H:=H) (laws:=laws) (body:=body) (r:=r) (aux:=aux)
      failed smooth hμ hμ₁ P geometry phase₀ wave₀ exp source depth grade band (own:=own) rooms part
      seen width order p scalar step atoms w within bumps cut rate value positive early K ha right admitted prim F grid
  intro d jac layout enum
  let src := fun a : Fin (Fintype.card layout) =>
    (slots (enum a).1.1 (enum a).1.2).choose_spec.choose (enum a).2.2
  refine ⟨src,?_⟩
  intro gain fresh W a node i l Q j loc z intensity magnitude V
  obtain ⟨_,_,_,strain,paid⟩ := (slots i l).choose_spec.choose_spec
  obtain ⟨_,center,wd,_⟩ := strain j
  obtain ⟨home,inside,profiles,all⟩ := paid j
  obtain ⟨re,im,mean,jet⟩ := all (gain node.1)
  obtain ⟨realField,imagField,_,_,_,_,pair⟩ :=
    part.registered_return_layout rooms order step d atoms prim gain a
  refine ⟨home,center,wd,inside,realField.trans re,imagField.trans im,?_,?_,?_⟩
  · intro tab ob maximal y hy live t u v
    exact (pair tab ob y u v).trans (mean ob maximal y hy live u v)
  · intro N signal profile price o y hy
    let m := ((part.gaussian rooms order i).menu loc.1).mark (Q.point j) ((d:ℝ),z)
    have hz : z ∈ (part.equation rooms i).domain :=
      (part.buffer i.val).2.trans inter_subset_left
        ((mem_physicalLatticeSites (Metric.closedBall (rooms i.val).center (part.width i.val))
          (isCompact_closedBall _ _) step _).mp loc.2.property)
    have size : ‖(m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))‖ ≤ value :=
      ((rooms i.val).gaussian_mark_bounds (materialChartPart (site.chart (own i.val)) (part.part i))
        (part.charts i).1 (part.charts i).2.1 (part.charts i).2.2.1 order rate value
        (early i) loc.1 (Q.point j) ⟨z,hz⟩ (d:ℝ)).2
    simp only [Prod.norm_def,max_le_iff] at size
    have nn : 0 ≤ magnitude := by dsimp only [magnitude]; positivity
    exact registered_native_profile_position V N d z m.frequency value profile _ inside
      (admitted i loc.1).1 (registered_strain_band_scale site P rfl band).1 size.1
      (profiles N) _ magnitude (realField.trans re) nn o y hy
  · intro k hk o y hy u v ρ fee T₀ charge
    rw [realField]
    exact jet k hk o y hy u v

#print axioms RegisteredFailedStage.registered_indexed_strain

set_option maxHeartbeats 7500000 in
/-- Count the corrected materials of the actual angular grid. Their own
closed bodies lie in the charged masks. The phase extension can have a
larger body and does not enter the count. -/
theorem ReachedGaussianPartition.registered_strain_active_count [DecidableEq L]
    (order : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w : Pos) (bumps : E₀.PhysicalBumps R w) (sheets angles : ℕ)
    (sheetBound : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ angles) :
    let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms j.1 j.2).count
    let enum := (Fintype.equivFin layout).symm
    let room := fun a => (enum a).1.1
    let pick := fun a => (Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a => physicalLatticeSite (step:ℝ) (pick a).2.val
    let tags := physicalMaterialOverlap (n:=n) M L*sheets*angles
    ∀ src : Fin (Fintype.card layout) → FixedGaussianMaterial site,
      (∀ a, (src a).source = owner (room a).val) →
      (∀ a, (src a).body ⊆ E₀.chargedGridBody R order par (x:=x) site.positive
        (room a) (pick a).1 (center a)) →
      ∀ o z, ((activeIntegerPacketModes site.chart (fun a => (src a).source)
        (fun a => (src a).body) o z).card:ℝ) ≤
        (tags:ℝ)*(2*((2:ℝ≥0):ℝ)*site.amplitude^(-(par.β+par.β))+5)^n := by
  classical
  intro layout enum room pick center tags src home held o z
  let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let angle := fun a => (enum a).2.2
  let idx := fun a => -(pick a).2.val
  let sites (i : ↥E₀.labels) := physicalLatticeSites (Metric.closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have inj : Injective (fun a => (room a,(pick a).1.val,(angle a).val,idx a)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  let point := (site.chart o).symm z
  let act := activeIntegerPacketModes site.chart (fun a => (src a).source) (fun a => (src a).body) o z
  have active (a) (ha : a ∈ act) : point ∈ (src a).chart.symm '' (src a).body :=
    (Finset.mem_filter.mp ha).2
  obtain ⟨hw,_,_,_,overlap,supportEq,_⟩ := bumps
  let patch := fun i : ↥E₀.labels => materialPhysicalBump (site.chart (owner i.val))
    (R i.val).center (⟨(w:ℝ),hw⟩ : Pos)
  let kept := Finset.univ.filter fun i : ↥E₀.labels => point ∈ tsupport (patch i)
  have keeps (a) (ha : a ∈ act) : room a ∈ kept := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have agree : tsupport (E₀.amplitude R (room a)) = tsupport (patch (room a)) :=
      (materialSquareAmplitude_tsupport E₀.amplitudeBase _).trans (supportEq _)
    obtain ⟨y,hy,back⟩ := active a ha
    rw [← agree,← back,FixedGaussianMaterial.chart,home a]
    exact (held a hy).2
  let T := site.amplitude^(-(par.β+par.β))
  have tp : 0 ≤ T := Real.rpow_nonneg site.positive.le _
  have scaled : (d:ℝ)*(2/site.amplitude^par.β) = (step:ℝ)*(2*T) := by
    rw [spacing]
    change (d:ℝ)*(2/site.amplitude^par.β) = ((d:ℝ)*site.amplitude^par.β)*(2*T)
    dsimp only [T]
    rw [show -(par.β+par.β) = -par.β + -par.β by ring,
      Real.rpow_add site.positive,Real.rpow_neg site.positive.le]
    field_simp [(Real.rpow_pos_of_pos site.positive par.β).ne'] <;> ring
  let coord (i : ↥E₀.labels) : Fin n → ℝ :=
    fun j => ((step:ℝ)⁻¹ • ((site.chart (owner i.val)) point-(0:X))) j
  have close (a) (ha : a ∈ act) : ∀ j, |coord (room a) j-(idx a j:ℝ)| ≤ 2*T := by
    obtain ⟨y,hy,back⟩ := active a ha
    have chartEq : (site.chart (owner (room a).val)) point = y := by
      rw [← back,← home a]
      exact (src a).chart.right_inv ((src a).target hy)
    let χ := ((E₀.gaussian R order (room a)).menu (pick a).1).cutoff
    have cut : ∀ v ∈ tsupport χ, ∀ j : Fin n, |v j| ≤ (2:ℝ) := by
      intro v hv j
      have inside : v ∈ Metric.closedBall (0:X) 2 := (R (room a).val).ground.cutSupport hv
      exact (PiLp.norm_apply_le v j).trans
        (by simpa only [Metric.mem_closedBall,dist_zero_right] using inside)
    have tight := primaryCutoffBody_coordinate_bound _ (center a) d
      (scaled_primary_cutoff_radius χ (Real.rpow_pos_of_pos site.positive par.β) cut) y (held a hy).1
    intro j
    change |((step:ℝ)⁻¹ • ((site.chart (owner (room a).val)) point-(0:X))) j-(idx a j:ℝ)| ≤ 2*T
    rw [chartEq]
    refine primaryGrid_coordinate_bound (0:X) y step (idx a) ?_ j
    intro k
    rw [← show center a = nativeGridCenter (0:X) step (idx a) from physicalLatticeSite_original step _]
    exact (tight k).trans_eq scaled
  have card := registered_site_count act kept room (fun a => (pick a).1.val)
    (fun a => (angle a).val) idx inj (physicalMaterialOverlap (n:=n) M L)
    sheets angles (overlap point) keeps
    (fun a _ => (pick a).1.isLt.trans_le (sheetBound _))
    (fun a _ => (angle a).isLt.trans_le (angleBound _ _))
    coord (radius:=2*T) (by positivity) close
  have enlarge : 2*(2*T)+3 ≤ 2*((2:ℝ≥0):ℝ)*T+5 := by
    rw [NNReal.coe_ofNat, mul_assoc]
    exact add_le_add le_rfl (by norm_num)
  exact card.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) enlarge n) (Nat.cast_nonneg _))

#print axioms ReachedGaussianPartition.registered_strain_active_count

end GaugeNodeBudget
end GaugeFeedbackRows
end GaugeCubatureResolve
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
