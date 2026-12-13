import CriticalEmbedding.Feedback.ActualBandVelocity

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
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000
open GaussianPrimary Metric
open scoped MeasureTheory
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)
local notation "Letter" => (ℕ⊕ℕ)
section RegisteredGridSingle
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare Model} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

section RegisteredActualSpeed

open Metric
set_option maxHeartbeats 45000000 in
theorem ReachedGaussianPartition.registered_return_sampled
    (order p N sheets : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (j : Fin (atoms i l).count) :
    let Q := atoms i l
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let a := loc.1
    let z := physicalLatticeSite (step:ℝ) loc.2.val
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let jac := ((step:ℝ)/(d:ℝ))^n
    let strength := ((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d z)
    let G := E₀.gaussian R order i
    let e := site.chart (owner i.val)
    let «D» := E₀.chargedGridBody R order par (x:=x) site.positive i a z
    let B := Q.positions ((raw i l).reweight (fun _ => gain ⟨i,l⟩))
    let magnitude := Real.sqrt (gain ⟨i,l⟩)*(Real.sqrt jac*Real.sqrt (Q.weight j*strength))
    let fee := registeredReturnTariff N (registeredNodeSignalPrice site rate value positive (N+1)) value (K/α)
    ∃ src : FixedGaussianMaterial site, src.source=owner i.val ∧ src.center=z ∧ src.width=d ∧
      src.frequency=((G.menu a).mark (Q.point j) ((d:ℝ),z)).frequency ∧
      src.body=closedBall (R i.val).center (E₀.width i.val) ∧ «D»⊆src.body ∧
      e.symm '' «D» ⊆ site.window (owner i.val) ∧
      tsupport (B.realPosition j) ⊆ e.symm '' «D» ∧ tsupport (B.imagPosition j) ⊆ e.symm '' «D» ∧
      ∃ fr fi : M → PacketTarget,
      ∃ data : SampledGaussianMaterial e «D» fr fi
          (src.extension.phase ∘ (e.symm : Model → M)) ((d:ℝ)^2) N,
        data.center=z ∧ data.spatial=d ∧ data.frequency=src.frequency ∧ ‖data.frequency‖≤value ∧
        (data.profile:ℝ)=fee ∧
        B.realPosition j=magnitude • fr ∧ B.imagPosition j=magnitude • fi := by
  classical
  intro Q loc a z d jac strength G e «D» B magnitude fee
  have hz : z ∈ (E₀.equation R i).domain :=
    (E₀.buffer i.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
        (isCompact_closedBall _ _) step _).mp loc.2.property)
  obtain ⟨src,home,ctr,wd,freq,wide,subset,window,old,oc,ow,ofr,ob,_⟩ :=
    E₀.charged_site_sampled_material_with_buffer R order p N C i a (cut i) rate value positive
      (early i) par band site.positive small (admitted i a) w within bumps siteSmall z hz jac Q j
  obtain ⟨T,U,masked,_,info,strain⟩ := grid i l
  obtain ⟨_,_,source,held,_,_,_,re,im,_⟩ := info j
  obtain ⟨spot,inside,f,g,fr,fi,jr,ji⟩ :=
    E₀.registered_actual_profiles R order N i a z hz (Q.point j) (T j) (U j) (cut i) rate value
      positive (early i) ha (right i) (floor i z hz) par band w within bumps (masked j) source held (strain j)
  let V := U j
  let r₀ := V.onManifold V.nativeReal
  let r₁ := V.onManifold V.nativeImag
  obtain ⟨er₀,ei₀,_⟩ := Q.registered_reweighted_position (raw i l) j V step d
    ((R i.val).packet.density a) (E₀.actualStrength R order p C i a d z) (gain ⟨i,l⟩) re im
  have er : B.realPosition j = magnitude • r₀ := er₀
  have ei : B.imagPosition j = magnitude • r₁ := ei₀
  have eq : V.chart = e := congrArg site.chart spot
  have cap : V.chart.symm '' V.body ⊆ e.symm '' «D» := by rw [eq]; exact Set.image_mono inside
  refine ⟨src,home,ctr,wd,freq,wide,subset,window,?_,?_,r₀,r₁,?_⟩
  · rw [er]
    exact (tsupport_smul_subset_right (fun _ : M => magnitude) _).trans (V.real_spec.2.1.trans cap)
  · rw [ei]
    exact (tsupport_smul_subset_right (fun _ : M => magnitude) _).trans (V.imag_spec.2.1.trans cap)
  · refine ⟨⟨z,src.frequency,d,rfl,f,g,old.native,univ,old.openNative,isOpen_univ,
      old.marked,old.target,(fun _ _ => mem_univ _),by
        have phase := old.phase
        rw [oc,ofr] at phase
        exact phase,by
        intro y hy
        have same := (V.real_spec.2.2 y (by rw [eq]; exact old.target hy)).eq_of_nhds
        rw [eq] at same
        rw [freq,← fr]
        exact same,by
        intro y hy
        have same := (V.imag_spec.2.2 y (by rw [eq]; exact old.target hy)).eq_of_nhds
        rw [eq] at same
        rw [freq,← fi]
        exact same,⟨fee,jr.budget.2.1⟩,jr,ji⟩,rfl,rfl,rfl,?_,rfl,er,ei⟩
    exact ofr ▸ ob


set_option maxHeartbeats 80000000 in
theorem ReachedGaussianPartition.registered_return_native_reach [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a : Fin U.weight.count => Real.sqrt (gain (enum a).1) * (Real.sqrt jac *
      Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2 *
        (((R (room a).val).packet.density (pick a).1:ℝ) *
          max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))))
    let tariff := registeredReturnTariff N (registeredNodeSignalPrice site rate value positive (N+1))
      value (K/α)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
      (∀a:Fin U.weight.count,cover.body a⊆closedBall (center a)
        (Real.sqrt (n:ℝ)*((d:ℝ)*(2/site.amplitude^par.β)))) ∧
      ∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  classical
  intro d prim U layout enum room pick center jac magnitude tariff count
  let angle := fun a:Fin U.weight.count=>(enum a).2.2
  let sites (i:↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have receipt (a:Fin U.weight.count) := E₀.registered_return_sampled R order p N sheets C
    par band small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted
    atoms raw F grid gain ha right floor (room a) (enum a).1.2 (angle a)
  choose src sourceEq centerEq widthEq frequencies wideBody inOriginal carried realSupp imagSupp
    f g data dataCenter dataWidth dataFreq freqCap profileEq realEq imagEq using receipt
  have hc (a:Fin U.weight.count) : center a∈(E₀.equation R (room a)).domain := by
    apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  have bodies (a:Fin U.weight.count) := E₀.charged_grid_position_body R order p C par band site.positive
    (room a) (pick a).1 (admitted _ _) (center a) (hc a) jac (atoms (room a) (enum a).1.2) (angle a)
  have inj : Injective (fun a:Fin U.weight.count=>(room a,(pick a).1.val,(angle a).val,-(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i:↥E₀.labels=>(R i.val).packet.count)
      sites (fun i l=>(atoms i l).count)).comp enum.injective
  obtain ⟨cover,countEq,lossEq,_,sourceId,bodyId⟩ := E₀.grid_cover_with_data R order par (x:=x) small
    step spacing w bumps sheets angles sheetBound U room pick (fun a=>(angle a).val)
    (fun a=>(angle a).isLt.trans_le (angleBound _ _)) inj (fun _=>rfl) (by
      intro a e
      obtain ⟨closed,target,_,_,amp,size⟩ := bodies a
      exact ⟨closed,target,realSupp a,imagSupp a,amp,size⟩)
  refine ⟨cover,countEq,lossEq,src,?_,?_,?_⟩
  · constructor
    · intro a
      rw [sourceId,bodyId]
      exact ⟨rfl,sourceEq a,centerEq a,frequencies a,inOriginal a⟩
    · intro a
      refine ⟨sourceEq a,wideBody a,?_⟩
      change (site.chart (src a).source).symm '' cover.body a⊆tsupport (E₀.amplitude R (room a))
      rw [sourceEq a,bodyId]
      exact (bodies a).2.2.2.2.1
  · intro a z hz
    rw [bodyId] at hz
    let cap:ℝ:=(d:ℝ)*(2/site.amplitude^par.β)
    have nonnegative:0≤cap:=mul_nonneg d.property.le (div_nonneg (by norm_num) (Real.rpow_pos_of_pos site.positive _).le)
    have coord (k:Fin n):|(z-center a) k|≤cap:=by
      apply (bodies a).2.2.2.2.2 (2:ℝ≥0) _ z hz k
      intro v hv k
      have q:v∈Metric.closedBall (0:Model) 2:=(R (room a).val).ground.cutSupport hv
      exact (PiLp.norm_apply_le v k).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using q)
    have squared:‖z-center a‖^2≤(n:ℝ)*cap^2:=by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑k:Fin n,‖(z-center a) k‖^2≤∑_k:Fin n,cap^2:=by
          apply Finset.sum_le_sum
          intro k _
          exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using coord k) 2
        _=(n:ℝ)*cap^2:=by simp
    change _root_.Dist.dist z (center a)≤Real.sqrt (n:ℝ)*cap
    simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg (z-center a)),
      Real.sqrt_mul (Nat.cast_nonneg n : (0:ℝ)≤n),Real.sqrt_sq nonnegative] using Real.sqrt_le_sqrt squared
  intro a e φ tab fee
  dsimp only [e,φ,tab]
  rw [sourceId,bodyId]
  let e := site.chart (owner (room a).val)
  let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
  let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
  let F₀ := data a
  have tagged : φ (.inl a.val)=(src a).extension.phase ∘ (e.symm:Model→M) := by
    simp [φ,chargedPhaseRegister,a.isLt]
  have re : EqOn ((U.weight.realField a) ∘ (e.symm:Model→M))
      (magnitude a • GaussianPrimary.realPosition F₀.frequency F₀.realShape F₀.imagShape F₀.center F₀.spatial) F₀.native := by
    intro z hz
    change U.weight.realField a (e.symm z)=magnitude a • _
    rw [show U.weight.realField a = _ from realEq a]
    exact congrArg (fun y:PacketTarget=>magnitude a • y) (F₀.realPosition hz)
  have im : EqOn ((U.weight.imagField a) ∘ (e.symm:Model→M))
      (magnitude a • GaussianPrimary.imagPosition F₀.frequency F₀.realShape F₀.imagShape F₀.center F₀.spatial) F₀.native := by
    intro z hz
    change U.weight.imagField a (e.symm z)=magnitude a • _
    rw [show U.weight.imagField a = _ from imagEq a]
    exact congrArg (fun y:PacketTarget=>magnitude a • y) (F₀.imagPosition hz)
  have sm : ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField a) :=
    ((atoms (room a) (enum a).1.2).positions (prim (room a) (enum a).1.2)).imagSmooth (angle a)
  have smallD : (F₀.spatial:ℝ)≤1 := (congrArg Subtype.val (dataWidth a)).le.trans (admitted (room a) (pick a).1).1
  have phase := F₀.phase
  rw [←tagged] at phase
  have wkey : chargedWaveRegister U.weight.count d later (.inl a.val)=(F₀.spatial:ℝ)^2 := by
    simpa only [chargedWaveRegister,if_pos a.isLt] using F₀.width
  have native := sampled_gaussian_native_velocity (W:=U.weight) a (.inl a.val) tab φ (chargedWaveRegister U.weight.count d later)
    rfl e (nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner (room a).val)) (site.center _) site.scale) sm N F₀.spatial smallD wkey
    F₀.native F₀.normalized (E₀.chargedGridBody R order par (x:=x) site.positive (room a) (pick a).1 (center a))
    F₀.openNative F₀.openNormalized F₀.marked F₀.target F₀.center F₀.frequency F₀.realShape F₀.imagShape
    (magnitude a) (F₀.profile:ℝ) F₀.maps phase re im F₀.realJets F₀.imagJets
  refine ⟨rfl,sourceEq a,centerEq a,widthEq a, (by simpa only [dataFreq a] using freqCap a),carried a,
    F₀.native,F₀.openNative,F₀.marked,F₀.target,?_⟩
  have nonneg : 0≤magnitude a := by dsimp only [magnitude]; positivity
  simpa only [F₀,fee,abs_of_nonneg nonneg,dataWidth a,profileEq a,dataFreq a] using native

set_option maxHeartbeats 80000000 in
theorem ReachedGaussianPartition.registered_return_native [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a : Fin U.weight.count => Real.sqrt (gain (enum a).1) * (Real.sqrt jac *
      Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2 *
        (((R (room a).val).packet.density (pick a).1:ℝ) *
          max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))))
    let tariff := registeredReturnTariff N (registeredNodeSignalPrice site rate value positive (N+1))
      value (K/α)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
      ∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  classical
  intro d prim U layout enum room pick center jac magnitude tariff count
  obtain ⟨cover,countEq,lossEq,src,geom,_,letter⟩ := E₀.registered_return_native_reach R
    order p N sheets angles C par band small step spacing w within bumps siteSmall sheetBound cut rate value
    positive early admitted atoms raw F grid gain ha right floor angleBound other later
  exact ⟨cover,countEq,lossEq,src,geom,letter⟩

set_option maxHeartbeats 90000000 in
/-- Full nonzero modes of the reweighted, corrected grid. The profiles
are those of the corrected material, demodulated with the original mark. -/
theorem ReachedGaussianPartition.registered_actual_band_velocity_reach_width [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    {η : ℝ} (low : η < 1/2) (close : ∀ i, |gain i - 1| ≤ η/(1-η))
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨2*Real.sqrt μcap,by positivity⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := registeredReturnTariff N (registeredNodeSignalPrice site rate value positive (N+1))
      value (K/α)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∃cover:MixedPrimaryCover observed U,cover.countRate=count.coefficient ∧
        cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
        E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
        (∀ a,cover.body a ⊆ closedBall (E₀.chargedGridPhaseData R order step d atoms a).2.1
          (Real.sqrt (n:ℝ)*((d:ℝ)*(2/site.amplitude^par.β)))) ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→
        ∀ transit : ℕ, (k ≤ transit ∨ (transit = 0 ∧ y = x)) →
        ∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (registeredPrimaryWidthRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N transit) par.β 0 z := by
  classical
  intro d prim U mass material tariff count wave
  obtain ⟨cover,countEq,lossEq,src,geom,reach,letter⟩ := E₀.registered_return_native_reach R
    order p N sheets angles C par band small step spacing w within bumps siteSmall sheetBound cut rate value
    positive early admitted atoms raw F grid gain ha right floor angleBound other later
  refine ⟨src,?_⟩
  intro phase observed
  let originalCover : MixedPrimaryCover observed U :=
    ⟨cover.source,cover.body,cover.primary,cover.closed,cover.realBody,cover.imagBody,
      cover.label,cover.countRate,cover.loss,cover.count⟩
  refine ⟨originalCover,countEq,lossEq,geom,reach,?_⟩
  intro k grade chart chartBound y receiver transit mode o z hz v
  let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
  let room := fun a:Fin U.weight.count=>(enum a).1.1
  let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
  let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
  let jac:=((step:ℝ)/(d:ℝ))^n
  let scalar := fun a : Fin U.weight.count => Real.sqrt (gain (enum a).1) * (Real.sqrt jac *
      Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2 *
        (((R (room a).val).packet.density (pick a).1:ℝ) *
          max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))))
  have mesh : (step:ℝ)≤d := spacing.le.trans (mul_le_of_le_one_right d.property.le
    (Real.rpow_le_one site.positive.le small par.beta_pos.le))
  have scalarCap (a:Fin U.weight.count) : scalar a≤(mass*material:ℝ≥0) := by
    have hc : center a∈(E₀.equation R (room a)).domain := by
      apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
    have mag := E₀.registered_one_band_magnitude R order p J C (room a) (pick a).1 d w step within mesh
      (center a) hc fees (paid _ _) μcap sheetCap (lawBound _) (sheetMass _ _) (atoms _ _) (enum a).2.2
    have limit : η/(1-η) ≤ 1 := (div_le_one (by linarith : 0 < 1-η)).mpr (by linarith)
    have gt : gain (enum a).1 ≤ 2 := by
      have z := ((le_abs_self _).trans (close (enum a).1)).trans limit
      linarith
    have root : Real.sqrt (gain (enum a).1) ≤ 2 :=
      (Real.sqrt_le_iff.mpr ⟨by norm_num,gt.trans (by norm_num)⟩)
    have jp : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le d.property.le) _
    dsimp only [scalar]
    rw [← Real.sqrt_mul jp,mul_left_comm jac,← mul_assoc jac,Real.sqrt_mul
      ((atoms (room a) (enum a).1.2).positive (enum a).2.2).le]
    have purchased := mul_le_mul root mag (by positivity) (by norm_num)
    simpa only [mass,material,NNReal.coe_mul,mul_assoc] using purchased
  let tab := fun t:L=>WeightCarrierTable.integer U.weight U.label (observed.phase t) (observed.wavelength t)
  let active := activeIntegerPacketModes site.chart cover.source cover.body o z
  let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside k
  let τ := par.β
  let sourceCap := ((mass*material:ℝ≥0):ℝ)*(tariff.toNNReal:ℝ)*(1+(2:ℝ)^N*(value.toNNReal:ℝ))
  let moved := site.amplitude^(-(transit:ℝ)*τ)
  let eachFee := (chart:ℝ)*(moved*sourceCap)
  let list : Option (Fin U.weight.count) → ℝ := Option.elim' 0 (fun a=>if a∈active then eachFee else 0)
  have target : z∈(site.chart o).target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  have y0 : 0≤y := by rcases receiver with rfl | rfl <;> linarith only [blockExponent_pos stage,par.beta_pos]
  have smallV : (v:ℝ)≤1 := (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le small y0)).trans_eq Real.sqrt_one
  have mv : 0≤moved := Real.rpow_nonneg site.positive.le _
  have sc : 0≤sourceCap := by dsimp only [sourceCap]; positivity
  have ef : 0≤eachFee := mul_nonneg chart.property (mul_nonneg mv sc)
  have carried (a:Fin U.weight.count) (hit:a∈active) :
      ∃O:Set Model,IsOpen O ∧ z∈O ∧
        ForcingJet k v O {z} (fun y=>(fullIntegerVelocityOperators (tab o) (site.chart o) y (some a)).1) eachFee ∧
        ForcingJet k v O {z} (fun y=>(fullIntegerVelocityOperators (tab o) (site.chart o) y (some a)).2) eachFee := by
    obtain ⟨_,_,_,_,freq,window,Ω,openΩ,marked,domain,re,im⟩ := letter a
    obtain ⟨p₀,hp₀,eqp⟩ := (Finset.mem_filter.mp hit).2
    let e := site.chart (cover.source a)
    have atSource : (site.chart o).symm z∈e.source := eqp ▸ e.map_target (domain (marked hp₀))
    have atP : e ((site.chart o).symm z)=p₀ := by rw [←eqp];exact e.right_inv (domain (marked hp₀))
    let rawFee := scalar a*tariff*(1+(2:ℝ)^N*‖(src a).frequency‖)
    let factor := (max 1 ((v:ℝ)/(d:ℝ)))^k
    have fr : ForcingJet k v Ω (cover.body a)
        (fun y=>(fullIntegerVelocityOperators (tab (cover.source a)) e y (some a)).1) (factor*rawFee) :=
      re.change_width grade Subset.rfl Subset.rfl
    have fi : ForcingJet k v Ω (cover.body a)
        (fun y=>(fullIntegerVelocityOperators (tab (cover.source a)) e y (some a)).2) (factor*rawFee) :=
      im.change_width grade Subset.rfl Subset.rfl
    have factorBound : factor ≤ moved := by
      rcases mode with enough | ⟨free,same⟩
      · have kk : (k:ℝ) ≤ transit := by exact_mod_cast enough
        exact (forcingSeed_width_ratio site.positive small par.beta_pos.le
          (le_refl (0:ℝ)) band receiver k).trans
            (Real.rpow_le_rpow_of_exponent_ge site.positive small (by
              dsimp only [τ]
              nlinarith only [mul_le_mul_of_nonneg_right kk par.beta_pos.le]))
      · have widthEq : (v:ℝ) = (d:ℝ) := by
          change Real.sqrt (site.amplitude^y) = Real.sqrt (site.amplitude^x)
          rw [same]
        dsimp only [factor,moved]
        simpa only [widthEq,div_self d.property.ne',max_self,one_pow,free,Nat.cast_zero,neg_zero,
          zero_mul,Real.rpow_zero] using (le_refl (1:ℝ))
    have rawCap : rawFee ≤ sourceCap := by
      have mag : 0 ≤ scalar a := by dsimp only [scalar]; positivity
      exact mul_le_mul
        ((mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal tariff) mag).trans
          (mul_le_mul_of_nonneg_right (scalarCap a) (NNReal.coe_nonneg _)))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (freq.trans (Real.le_coe_toNNReal _)) (by positivity)))
        (by positivity) (by positivity)
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside k
    obtain ⟨V,op,mem,rr,ii⟩ := returnedVelocity_at_observer U site phase wave
      (cover.source a) o (some a) k v smallV Ω (cover.body a) openΩ z target atSource T (by exact_mod_cast tr.1)
      (by change e ((site.chart o).symm z)∈Ω;rw [atP];exact marked hp₀)
      (by change e ((site.chart o).symm z)∈cover.body a;rw [atP];exact hp₀)
      (fun l positive enough=>tr.2 site.center site.scale site.smallScale _ _ z hz
        (window ⟨p₀,hp₀,eqp⟩) l positive (by omega)) (factor*rawFee) ⟨fr,fi⟩
    have price : (returnedVelocityChartPrice T k:ℝ)*(factor*rawFee)≤eachFee :=
      mul_le_mul (by exact_mod_cast chartBound) (mul_le_mul factorBound rawCap re.budget.2.1 mv)
        fr.budget.2.1 chart.property
    exact ⟨V,op,mem,rr.increase price,ii.increase price⟩
  have off (a:Fin U.weight.count) (outside:a∉active) :
      (site.chart o).symm z∉tsupport (U.weight.realField a)∪tsupport (U.weight.imagField a) := by
    intro hit
    exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit.elim (cover.realBody a) (cover.imagBody a)⟩)
  have mean := fullIntegerVelocityOperators_mean (tab o) (site.chart o)
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) k v (site.chart o).target {z}
    (site.chart o).open_target (Set.singleton_subset_iff.mpr target) Subset.rfl 0 le_rfl (by
      intro j _ y _
      change (v:ℝ)^j*‖iteratedFDeriv ℝ (j+1) (fun _:Model=>(0:PacketTarget)) y‖≤0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0:PacketTarget),Pi.zero_apply,norm_zero,mul_zero])
  obtain ⟨O,op,member,ins,table⟩ := exists_singleton_fullVelocityJetTable (tab o) (site.chart o) z target
    k v (site.chart o).target (site.chart o).open_target target active (fun _=>eachFee) 0 off mean carried
  refine ⟨O,list,op,member,ins,table,?_⟩
  have countPaid : count.Pays site.amplitude site.δ τ 0 (active.card:ℝ) := by
    refine ⟨Nat.cast_nonneg _,(cover.count o z hz).trans ?_⟩
    rw [countEq,lossEq]
    dsimp only [τ,ForcingSeedRate.value,NNReal.coe_mul]
    simp only [Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    apply mul_le_mul_of_nonneg_left _ count.coefficient.property
    apply Real.rpow_le_rpow_of_exponent_ge site.positive small
    exact le_of_eq (by ring)
  let word : ForcingSeedRate := ⟨chart*((mass*material)*tariff.toNNReal*(1+(2:ℝ≥0)^N*value.toNNReal)),transit⟩
  have single : word.Pays site.amplitude site.δ τ 0 eachFee := by
    refine ⟨ef,?_⟩
    dsimp only [word,eachFee,moved,sourceCap,ForcingSeedRate.value]
    push_cast
    simp only [Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    exact le_of_eq (by ring)
  have total : (∑a,list a)=(active.card:ℝ)*eachFee := by
    rw [Fintype.sum_option]
    have restrict : (∑i,list (some i))=∑i∈active,list (some i) :=
      (Finset.sum_subset (Finset.subset_univ active) (fun _ _ hi=>by simp [list,hi])).symm
    have constant : (∑i∈active,list (some i))=∑_i∈active,eachFee :=
      Finset.sum_congr rfl (fun i hi=>by simp [list,hi])
    rw [restrict,constant]
    simp [list,nsmul_eq_mul]
  rw [total]
  exact countPaid.mul site.positive (Real.rpow_pos_of_pos site.positive _) single

#print axioms ReachedGaussianPartition.registered_actual_band_velocity_reach_width

set_option maxHeartbeats 90000000 in
theorem ReachedGaussianPartition.registered_actual_band_velocity_reach [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    {η : ℝ} (low : η < 1/2) (close : ∀ i, |gain i - 1| ≤ η/(1-η))
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨2*Real.sqrt μcap,by positivity⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := registeredReturnTariff N (registeredNodeSignalPrice site rate value positive (N+1))
      value (K/α)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∃cover:MixedPrimaryCover observed U,cover.countRate=count.coefficient ∧
        cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
        E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
        (∀ a,cover.body a ⊆ closedBall (E₀.chargedGridPhaseData R order step d atoms a).2.1
          (Real.sqrt (n:ℝ)*((d:ℝ)*(2/site.amplitude^par.β)))) ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) par.β 0 z := by
  classical
  intro d prim U mass material tariff count wave
  obtain ⟨src,cover,amount,loss,geom,reach,allWidths⟩ :=
    E₀.registered_actual_band_velocity_reach_width R order p N J sheets angles C par band
      small step spacing w within bumps siteSmall sheetBound cut rate value positive early
      admitted atoms raw F grid gain ha right floor low close angleBound other later fees μcap
      sheetCap lawBound sheetMass paid
  refine ⟨src,?_⟩
  intro phase observed
  refine ⟨cover,amount,loss,geom,reach,?_⟩
  intro k grade chart chartBound y receiver
  exact allWidths k grade chart chartBound y receiver N (Or.inl grade)

#print axioms ReachedGaussianPartition.registered_actual_band_velocity_reach

set_option maxHeartbeats 90000000 in
/-- Full nonzero modes of the reweighted, corrected grid. The profiles
are those of the corrected material, demodulated with the original mark. -/
theorem ReachedGaussianPartition.registered_actual_band_velocity [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    {η : ℝ} (low : η < 1/2) (close : ∀ i, |gain i - 1| ≤ η/(1-η))
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨2*Real.sqrt μcap,by positivity⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := registeredReturnTariff N (registeredNodeSignalPrice site rate value positive (N+1))
      value (K/α)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∃cover:MixedPrimaryCover observed U,cover.countRate=count.coefficient ∧
        cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
        E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) par.β 0 z := by
  classical
  intro d prim U mass material tariff count wave
  obtain ⟨src,cover,hc,hl,geom,_,speed⟩ := E₀.registered_actual_band_velocity_reach R
    order p N J sheets angles C par band small step spacing w within bumps siteSmall sheetBound cut
    rate value positive early admitted atoms raw F grid gain ha right floor low close angleBound other later
    fees μcap sheetCap lawBound sheetMass paid
  exact ⟨src,cover,hc,hl,geom,speed⟩

#print axioms ReachedGaussianPartition.registered_actual_band_velocity

end RegisteredActualSpeed

/-- Joint receipt on the actual two-band grid. The cost uses the original
coefficient, and the diagonal is the sum of both physical contributions. -/
theorem ReachedGaussianPartition.registered_two_band_prices [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (nPos : 0<n) (low : site.amplitude ≤ fixedSourceThreshold 2 par.η 1)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (within:∀t,Real.sqrt (site.amplitude^(x t))≤(w:ℝ))
    (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀t i a,E₀.admitsBand R order par (x t) site.amplitude i a)
    (atoms:∀t:Fin 2,∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i (step t)))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀t i l,(atoms t i l).count≤angles) (other:Letter→M→ℝ) (later:Letter→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d:=fun t:Fin 2=>(⟨Real.sqrt (site.amplitude^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let prim:=fun t i=>E₀.chargedGridPrimary R order p C par (band t) i (d t) (step t)
    let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let W := registered_band_weight U
    let I := Σ t : Fin 2, Fin (U t).weight.count
    let read : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
    let geometry := fun t => E₀.chargedGridPhaseData R order (step t) (d t) (atoms t)
    let picked := fun a => geometry (read a).1 (read a).2
    ∀ (src : Fin W.weight.count → FixedGaussianMaterial site) (wave:Letter→ℝ),
      let live := site.withMaterialPhases (chargedPhaseRegister src other) wave
      ∀ P:MixedPrimaryCover live W, ChargedPhaseLayout P src picked →
        (∀ l, W.weight.wavelength l = wave (Sum.inl l.val)) →
        (∀ (φ : Letter → Model → ℝ) (waves:Letter→ℝ) (e:OpenPartialHomeomorph M Model) (z u v:Model),
          W.observedGram W φ waves e z u v = ∑ t, ∑ i, ∑ l, (atoms t i l).diagonal (prim t i l) e z u v) ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          live.observedVelocityWindow W o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) (par.β+par.η) 0 z := by
  classical
  intro d prim U mass material tariff count W I read geometry picked src wave live P layout wavelengths
  have selected (t:Fin 2) := E₀.registered_one_band_velocity R order p N J sheets angles C par
    (band t) site.small (step t) (spacing t) w (within t) bumps siteSmall sheetBound cut rate value
    positive early (admitted t) (atoms t) (angleBound t) other later fees μcap sheetCap lawBound sheetMass paid
  let prior := fun t => (selected t).choose
  let Q := fun t => (selected t).choose_spec.choose
  have both (t:Fin 2) := (selected t).choose_spec.choose_spec
  have smooth (t:Fin 2) (l:Fin (U t).weight.count) :
      ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l) := by
    let slots := Σ q:(Σ i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i (step t)))),Fin 1×Fin (atoms t q.1 q.2).count
    let a := (Fintype.equivFin slots).symm l
    exact ((atoms t a.1.1 a.1.2).positions (prim t a.1.1 a.1.2)).imagSmooth a.2.2
  constructor
  · intro φ waves e z u v
    apply (registered_joined_diagonal U (fun _ => rfl) smooth (fun _ => rfl) φ waves e z u v).trans
    apply Finset.sum_congr rfl
    intro t _
    simpa only [Fintype.sum_sigma,Fin.sum_univ_one] using originalLatticeWeight_registered_zero
      (I₁:=Σ i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i (step t))))
      (angle:=fun j=>(R j.1.val).packet.commonBody)
      (law₁:=fun j=>(E₀.gaussian R order j.1).law₀) (points:=fun _=>1)
      (fun j=>atoms t j.1 j.2) (fun j _=>prim t j.1 j.2) (fun _=>(d t:ℝ)^2) φ waves e z u v
  · intro k grade chart cap y yb o z hz width
    let wv := fun t => chargedWaveRegister (U t).weight.count (d t) later
    let cost := sampledPrimarySeedRate count (mass*material) tariff.toNNReal value.toNNReal chart N
    have one : 1 ≤ (cost.loss:ℝ) := by
      change 1 ≤ (((n:ℝ≥0)*2 + N : ℝ≥0):ℝ)
      push_cast
      have np : (1:ℝ) ≤ n := by exact_mod_cast nPos
      linarith [Nat.cast_nonneg N (α:=ℝ)]
    refine registered_joined_full_velocity site U other wv prior geometry Q
      (fun t => (both t).2.2.1.1) (fun _ => rfl) (fun _ => rfl) o z k width cost par.β par.η par.eta_pos low one
      (fun t => (both t).2.2.2 k grade chart cap y yb o z hz) src wave P layout ?_
    intro l
    rw [← wavelengths l]
    change (d (read l).1:ℝ)^2 = _
    simp only [wv,chargedWaveRegister,if_pos (read l).2.isLt]

#print axioms ReachedGaussianPartition.registered_two_band_prices
end RegisteredGridSingle

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
