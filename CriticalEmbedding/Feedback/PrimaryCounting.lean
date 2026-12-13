import CriticalEmbedding.Feedback.PhysicalSeedOrders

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

section RegisteredPrimaryReading

-- The angular rule determines the count. Its velocities are read from the
-- actual placed positions, even when their Taylor coefficients have changed.
private theorem registered_primary_velocity [DecidableEq L]
    (site : Site) (U : Weight) (src : Fin U.weight.count → FixedGaussianMaterial site)
    (phaseSrc : Fin U.weight.count → FixedGaussianMaterial site)
    (other : Key → M → ℝ) (later : Key → ℝ) (d : Pos) (small : (d:ℝ) ≤ 1)
    (width : ∀ i, (src i).width = d) (label : ∀ i, U.label i = Finsupp.single (.inl i.val) 1)
    (zero : U.weight.mean = 0) (sm : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U.weight.imagField i))
    (ρ : Fin U.weight.count → ℝ)
    (re : ∀ i, U.weight.realField i = ρ i • (src i).onManifold (src i).nativeReal)
    (im : ∀ i, U.weight.imagField i = ρ i • (src i).onManifold (src i).nativeImag)
    (H N : ℕ) (grade : N ≤ H)
    (raw : ∀ i, SampledGaussianMaterial (src i).chart (src i).body
      ((src i).onManifold (src i).nativeReal) ((src i).onManifold (src i).nativeImag)
      ((phaseSrc i).extension.phase ∘ ((src i).chart.symm : X → M)) (((src i).width:ℝ)^2) H)
    (v : Pos) (sv : (v:ℝ) ≤ 1) (τ : ℝ)
    (ratio : (max 1 ((v:ℝ)/(d:ℝ)))^N ≤ site.amplitude^(-((H:ℝ≥0):ℝ)*τ))
    (count : ForcingSeedRate) (sample shape freq chart : ℝ≥0)
    (mass : ∀ i, |ρ i| ≤ sample) (profile : ∀ i, (raw i).profile ≤ shape)
    (frequency : ∀ i, ‖(raw i).frequency‖ ≤ freq)
    (chartBound : returnedVelocityChartPrice
      (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N ≤ chart) :
    let phase := chargedPhaseRegister phaseSrc other
    let wave := chargedWaveRegister U.weight.count d later
    let installed := site.withMaterialPhases phase wave
    ∀ cover : MixedPrimaryCover installed U,
      (∀ i, cover.source i = (src i).source) → (∀ i, cover.body i ⊆ (src i).body) →
      cover.countRate ≤ count.coefficient → (cover.loss:ℝ) ≤ (count.loss:ℝ)*τ →
      ∀ o z, z ∈ site.obs o →
        installed.observedVelocityWindow U o N v
          (sampledPrimarySeedRate count sample shape freq chart H) τ 0 z := by
  intro phase wave installed cover sources bodies many loss o z hz
  have carried (i) : (installed.chart (cover.source i)).symm '' cover.body i ⊆
      site.window (cover.source i) := by
    rw [sources i]
    exact (Set.image_mono (bodies i)).trans (src i).window
  refine primary_observed_velocity_of_native_jets site phase wave U cover zero carried N v sv τ count
    (sample*shape*(1+(2:ℝ≥0)^H*freq)) chart H many loss chartBound ?_ o z hz
  intro i
  rw [sources i]
  let e := (src i).chart
  let φ := installed.phase (src i).source
  let tab := WeightCarrierTable.integer U.weight U.label φ wave
  let F := raw i
  have dF : (F.spatial:ℝ) = (d:ℝ) := by
    have sq := F.width.symm
    rw [width i] at sq
    simpa only [Real.sqrt_sq F.spatial.property.le,Real.sqrt_sq d.property.le] using congrArg Real.sqrt sq
  have wkey : wave (.inl i.val) = (F.spatial:ℝ)^2 := by
    simp only [wave,chargedWaveRegister,if_pos i.isLt,dF]
  have ph : EqOn (φ (.inl i.val)) (GaussianPrimary.phase F.frequency F.center) F.native := by
    have same : φ (.inl i.val) = (phaseSrc i).extension.phase ∘ (e.symm : X → M) := by
      change phase (.inl i.val) ∘ (e.symm : X → M) = _
      simp only [phase,chargedPhaseRegister,dif_pos i.isLt]
    rw [same]
    exact F.phase
  have realPos : EqOn (U.weight.realField i ∘ (e.symm : X → M))
      (ρ i • GaussianPrimary.realPosition F.frequency F.realShape F.imagShape F.center F.spatial) F.native := by
    rw [re i]
    exact fun _ ht => congrArg (fun y : Y => ρ i • y) (F.realPosition ht)
  have imagPos : EqOn (U.weight.imagField i ∘ (e.symm : X → M))
      (ρ i • GaussianPrimary.imagPosition F.frequency F.realShape F.imagShape F.center F.spatial) F.native := by
    rw [im i]
    exact fun _ ht => congrArg (fun y : Y => ρ i • y) (F.imagPosition ht)
  have sameKey : tab.phase i = materialIntegerPhase (Finsupp.single (.inl i.val) 1) φ wave := by
    change materialIntegerPhase (U.label i) φ wave = _
    rw [label i]
  have native := sampled_gaussian_native_velocity (W := U.weight) i (.inl i.val) tab φ wave sameKey e
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) _ _) (sm i)
    H F.spatial (dF.le.trans small) wkey F.native F.normalized (src i).body
    F.openNative F.openNormalized F.marked F.target F.center F.frequency F.realShape F.imagShape
    (ρ i) F.profile F.maps ph realPos imagPos F.realJets F.imagJets
  let fee := |ρ i| * (F.profile:ℝ)*(1+(2:ℝ)^H*‖F.frequency‖)
  let unitFee := sample*shape*(1+(2:ℝ≥0)^H*freq)
  have bound : fee ≤ (unitFee:ℝ) := by
    dsimp only [fee,unitFee]
    push_cast
    exact mul_le_mul (mul_le_mul (mass i) (by exact_mod_cast profile i) F.profile.2 sample.2)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (frequency i) (by positivity)))
      (by positivity) (by positivity)
  have gain : (max 1 ((v:ℝ)/(F.spatial:ℝ)))^N ≤ site.amplitude^(-((H:ℝ≥0):ℝ)*τ) := by
    rw [dF]
    exact ratio
  have total := mul_le_mul gain bound native.1.budget.2.1 (Real.rpow_nonneg site.positive.le _)
  exact ⟨F.native,F.openNative,(bodies i).trans F.marked,F.target,
    (native.1.change_width (v := v) grade Subset.rfl (bodies i)).increase total,
    (native.2.change_width (v := v) grade Subset.rfl (bodies i)).increase total⟩

-- Keep the material cutoff for counting and the larger chamber for
-- phase extension. Both phases agree on an open set around the cutoff.
private def registered_change_phase {site : Site} {H : ℕ}
    (A B : FixedGaussianMaterial site) (hs : B.source = A.source)
    (hc : B.center = A.center) (hf : B.frequency = A.frequency) (hb : A.body ⊆ B.body)
    (F : SampledGaussianMaterial A.chart A.body (A.onManifold A.nativeReal)
      (A.onManifold A.nativeImag) (A.extension.phase ∘ (A.chart.symm : X → M)) ((A.width:ℝ)^2) H) :
    SampledGaussianMaterial A.chart A.body (A.onManifold A.nativeReal)
      (A.onManifold A.nativeImag) (B.extension.phase ∘ (A.chart.symm : X → M)) ((A.width:ℝ)^2) H where
  center := F.center
  frequency := F.frequency
  spatial := F.spatial
  width := F.width
  realShape := F.realShape
  imagShape := F.imagShape
  native := F.native ∩ A.extension.buffer ∩ B.extension.buffer
  normalized := F.normalized
  openNative := (F.openNative.inter A.extension.openBuffer).inter B.extension.openBuffer
  openNormalized := F.openNormalized
  marked := fun _ hx => ⟨⟨F.marked hx,A.extension.bodyIn hx⟩,B.extension.bodyIn (hb hx)⟩
  target := fun _ hx => F.target hx.1.1
  maps := fun _ hx => F.maps hx.1.1
  phase := by
    intro z hz
    have seen := B.extension.agrees hz.2
    change B.extension.phase (B.chart.symm z) = GaussianPrimary.phase B.frequency B.center z at seen
    rw [show B.chart = A.chart from congrArg site.chart hs,hf,hc] at seen
    exact seen.trans ((A.extension.agrees hz.1.2).symm.trans (F.phase hz.1.1))
  realPosition := fun _ hx => F.realPosition hx.1.1
  imagPosition := fun _ hx => F.imagPosition hx.1.1
  profile := F.profile
  realJets := F.realJets
  imagJets := F.imagJets

private def registered_on_installed {site : Site} (B : FixedGaussianMaterial site)
    (phase : Key → M → ℝ) (wave : Key → ℝ) :
    FixedGaussianMaterial (site.withMaterialPhases phase wave) :=
  ⟨B.source,B.center,B.width,B.frequency,B.cutoff,B.regular,B.compact,
    B.cosine,B.sine,B.cosine_regular,B.sine_regular,B.target,B.window⟩

theorem registered_primary_amplitude {a β : ℝ} (ha : 0 < a) (sa : a ≤ 1)
    (bp : 0 ≤ β) : 1 ≤ a^(-(β+β)) := by
  simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge ha sa
    (neg_nonpos.mpr (add_nonneg bp bp))

theorem registered_primary_count_price {a β : ℝ} (ha : 0 < a) (bp : 0 ≤ β)
    (tags : ℕ) :
    let rate := primaryGridCountRate n tags 2 2
    (tags:ℝ)*(9*a^(-(β+β)))^n =
      (rate.coefficient:ℝ)*a^(-((rate.loss*⟨β,bp⟩:ℝ≥0):ℝ)) := by
  intro rate
  have price : (rate.coefficient:ℝ) = (tags:ℝ)*9^n := by norm_num [rate,primaryGridCountRate]
  have loss : ((rate.loss*⟨β,bp⟩:ℝ≥0):ℝ) = (n:ℝ)*2*β := by
    have scale (b : ℝ≥0) : (((n:ℝ≥0)*2*b : ℝ≥0):ℝ) = (n:ℝ)*2*(b:ℝ) := by
      simp only [NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_ofNat]
    exact scale ⟨β,bp⟩
  rw [price,loss,mul_pow,← Real.rpow_mul_natCast ha.le,show -(β+β)*(n:ℝ) = -((n:ℝ)*2*β) by ring]
  ring

private theorem registered_primary_cover [DecidableEq L]
    (site : Site) (U : Weight) (src : Fin U.weight.count → FixedGaussianMaterial site)
    (phase : Key → M → ℝ) (wave : Key → ℝ)
    (ρ : Fin U.weight.count → ℝ)
    (re : ∀ i, U.weight.realField i = ρ i • (src i).onManifold (src i).nativeReal)
    (im : ∀ i, U.weight.imagField i = ρ i • (src i).onManifold (src i).nativeImag)
    (label : ∀ i, U.label i = Finsupp.single (.inl i.val) 1)
    (β : ℝ) (hβ : 0 ≤ β) (tags : ℕ)
    (count : ∀ b z, z ∈ site.obs b →
      ((activeIntegerPacketModes site.chart (fun a => (src a).source) (fun a => (src a).body) b z).card:ℝ)
        ≤ (tags:ℝ)*(9*site.amplitude^(-(β+β)))^n) :
    let rate := primaryGridCountRate n tags 2 2
    ∃ cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U,
      cover.countRate = rate.coefficient ∧ cover.loss = rate.loss*⟨β,hβ⟩ ∧
      (∀ i, cover.source i = (src i).source) ∧ (∀ i, cover.body i = (src i).body) := by
  intro rate
  let cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U := {
    source := fun i => (src i).source
    body := fun i => (src i).body
    primary := fun i => .inl i.val
    label := fun i => Or.inl (label i)
    closed := fun i => (src i).closedBody
    realBody := by
      intro i
      rw [re i]
      exact (tsupport_smul_subset_right (fun _ : M => ρ i) _).trans (src i).real_spec.2.1
    imagBody := by
      intro i
      rw [im i]
      exact (tsupport_smul_subset_right (fun _ : M => ρ i) _).trans (src i).imag_spec.2.1
    countRate := rate.coefficient
    loss := rate.loss*⟨β,hβ⟩
    count := by
      intro b z hz
      exact (count b z hz).trans_eq (registered_primary_count_price (n:=n) site.positive hβ tags) }
  exact ⟨cover,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

private theorem registered_primary_ratio {h a β η x y : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (bp : 0 ≤ β) (ep : 0 ≤ η) (src : x = a ∨ x = a+2*β) (dst : y = a ∨ y = a+2*β)
    {N H : ℕ} (le : N ≤ H) :
    (max 1 (Real.sqrt (h^y)/Real.sqrt (h^x)))^N ≤ h^(-((H:ℝ≥0):ℝ)*(β+η)) := by
  refine (forcingSeed_width_ratio hp small bp ep src dst N).trans ?_
  apply Real.rpow_le_rpow_of_exponent_ge hp small
  push_cast
  exact mul_le_mul_of_nonneg_right (neg_le_neg (by exact_mod_cast le)) (add_nonneg bp ep)

private theorem registered_atom_magnitude {h t β : ℝ} {A : ℝ≥0} (hp : 0 < h) (small : h ≤ 1)
    (loss : 0 ≤ β) (paid : t ≤ (A:ℝ)^2) :
    |Real.sqrt (h^β)*Real.sqrt t| ≤ (A:ℝ) := by
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _)
    ((Real.sqrt_le_sqrt (Real.rpow_le_one hp.le small loss)).trans_eq Real.sqrt_one)).trans
    ((Real.sqrt_le_sqrt paid).trans_eq (Real.sqrt_sq A.property))

variable {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
  {law : ∀ i, Measure (angle i)} {points : I → ℕ}

abbrev registeredPrimaryLattice
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M) (d : Pos) : Weight :=
  ⟨originalSiteLatticeWeight atoms prim (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩

-- Reuse the same placed positions in the component and velocity purchases.
private theorem registered_primary_purchase_at_halo [DecidableEq L]
    (site : Site) (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (fine : site.exponent = blockExponent stage + 2*P.β)
    (m count slots : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (pre : ℝ) (mass intensity shape freq err halo : ℝ≥0)
    (reserve : spatialPrimaryLoss n P.β P.β ≤ 1/160)
    (other : Key → M → ℝ) (later : Key → ℝ) :
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let cost := registeredFirstMovement (registeredPhysicalAtoms geometry stage m count slots
      det dv power pre mass intensity shape freq)
    let depth := nativeGridFeedbackDepth n stage
    let H := quarticFeedbackOrder m depth
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let U := registeredPrimaryLattice atoms prim d
    ∀ (src phaseSrc : Fin U.weight.count → FixedGaussianMaterial site)
      (t : Fin U.weight.count → ℝ) (steps : ℕ) (buffer : Pos),
    (∀ i, (src i).width = d) →
    (∀ i, (phaseSrc i).source = (src i).source ∧ (phaseSrc i).center = (src i).center ∧
      (phaseSrc i).frequency = (src i).frequency ∧ (src i).body ⊆ (phaseSrc i).body) →
    (∀ i, t i ≤ ((mass*intensity:ℝ≥0):ℝ)^2) →
    (∀ b z, z ∈ site.obs b →
      ((activeIntegerPacketModes site.chart (fun a => (src a).source) (fun a => (src a).body) b z).card:ℝ)
        ≤ ((count*slots:ℕ):ℝ)*(2*(halo:ℝ)*site.amplitude^(-(P.β+P.β))+5)^n) →
    (∀ b z, z ∈ site.obs b →
      ((activeIntegerPacketModes site.chart (fun a => (src a).source) (fun a => (src a).body) b z).card:ℝ)
        ≤ ((count*slots:ℕ):ℝ)*(9*site.amplitude^(-(P.β+P.β)))^n) →
    ∀ raw : ∀ i, SampledGaussianMaterial (src i).chart (src i).body
      ((src i).onManifold (src i).nativeReal) ((src i).onManifold (src i).nativeImag)
      ((src i).extension.phase ∘ ((src i).chart.symm : X → M)) (((src i).width:ℝ)^2) H,
    (∀ i, (raw i).profile ≤ shape) → (∀ i, ‖(raw i).frequency‖ ≤ freq) →
    (d:ℝ)^2*((d:ℝ)/buffer)^steps ≤ site.amplitude^(2:ℝ) →
    (∀ i, ∀ x ∈ (src i).body, ∀ u v : X,
      ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
          ((src i).spatialSite.sourceProjection site.reference site.σ u v)
          (((d:ℝ)^2*((d:ℝ)/buffer)^steps)*((err:ℝ)*‖u‖*‖v‖))) →
    let ρ := fun i => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (t i)
    (∀ i, U.weight.realField i = ρ i • (src i).onManifold (src i).nativeReal) →
    (∀ i, U.weight.imagField i = ρ i • (src i).onManifold (src i).nativeImag) →
    let A := spatialPrimaryTotalPrice n (count*slots) 1 halo (mass*intensity)
    A*(packetTransitionPrice (site.transition H) H*spatialPrimaryNativePrice H freq shape)*
      site.amplitude^(3/160:ℝ) ≤ 1 →
    A*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*err)*
      site.amplitude^(3/160:ℝ) ≤ 1 →
    let phase := chargedPhaseRegister phaseSrc other
    let wave := chargedWaveRegister U.weight.count d later
    let installed := site.withMaterialPhases phase wave
    (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) ∧
    U.weight.mean = 0 ∧ (∀ i, U.label i = Finsupp.single (.inl i.val) 1) ∧
    ∃ cover : MixedPrimaryCover installed U,
      cover.countRate ≤ cost.primaryCount.coefficient ∧
      (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) ∧
      (∀ i, cover.source i = (src i).source) ∧ (∀ i, cover.body i = (src i).body) ∧
      ∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage+2*P.β) →
      ∀ o z, z ∈ site.obs o →
        let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
          cost.primary (P.β+P.η) 0 z := by
  intro geometry cost depth H d U src phaseSrc t steps buffer width layout intensityCap many counted
    raw profile frequency gain projection ρ re im A move last phase wave installed
  have smallD : (d:ℝ) ≤ 1 := by
    have nonneg : 0 ≤ site.exponent := by
      rw [fine]
      exact add_nonneg (blockExponent_pos stage).le (mul_nonneg (by norm_num) P.beta_pos.le)
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small nonneg)).trans_eq Real.sqrt_one
  have sq : (d:ℝ)^2 = site.δ := Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)
  have zero : U.weight.mean = 0 := rfl
  have label : ∀ i, U.label i = Finsupp.single (.inl i.val) 1 := fun _ => rfl
  refine ⟨?_,zero,label,?_⟩
  · have charged (i) (x) (hx : x ∈ (src i).body) (u v : X) :
        ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
            ((src i).spatialSite.sourceProjection site.reference site.σ u v)
            ((((src i).width:ℝ)^2*(((src i).width:ℝ)/buffer)^steps)*((err:ℝ)*‖u‖*‖v‖)) := by
      rw [width i]
      exact projection i x hx u v
    obtain ⟨row,reconstructed,regular,jet⟩ :=
      Endpoint.charged_rows_of_local_projection_jets src m steps buffer err charged
    let B := fun i => registered_on_installed (src i) phase wave
    refine Endpoint.registered_charged_site_primary atoms prim (fun _ => (d:ℝ)^2) installed m depth steps
      B t P.β P.β P.beta_pos.le P.beta_pos.le reserve (count*slots) halo (mass*intensity) freq shape err
      intensityCap many raw profile frequency (fun i => (congrArg Subtype.val (width i)).le.trans smallD)
      (fun i => sq.ge.trans (congrArg (fun w : Pos => (w:ℝ)^2) (width i)).symm.le)
      buffer (fun i => ?_) row reconstructed regular jet
      (fun i => congrArg (fun w : Pos => (w:ℝ)^2) (width i).symm)
      (fun i => ?_) (fun i => ?_) move last
    · change ((src i).width:ℝ)^2*(((src i).width:ℝ)/buffer)^steps ≤ site.amplitude^(2:ℝ)
      rw [width i]
      exact gain
    · exact (re i).trans (smul_smul _ _ _).symm
    · exact (im i).trans (smul_smul _ _ _).symm
  obtain ⟨cover,ce,le,hs,hb⟩ := registered_primary_cover site U src phase wave ρ re im label
    P.β P.beta_pos.le (count*slots) counted
  have cc : cover.countRate ≤ cost.primaryCount.coefficient := ce.le
  have widen : (primaryGridCountRate n (count*slots) 2 2).loss ≤ cost.primaryCount.loss := by
    change (n:ℝ≥0)*2 ≤ (n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dv) (fun _ => power)
    exact le_add_of_nonneg_right (zero_le _)
  have loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) := by
    rw [le,NNReal.coe_mul]
    exact mul_le_mul (show ((primaryGridCountRate n (count*slots) 2 2).loss:ℝ) ≤
      (cost.primaryCount.loss:ℝ) from widen) (le_add_of_nonneg_right P.eta_pos.le)
      P.beta_pos.le cost.primaryCount.loss.property
  have smooth (i) : ContMDiff IM 𝓘(ℝ,Y) ∞ (U.weight.imagField i) := by
    rw [im i]
    exact contMDiff_const.smul (src i).imag_spec.1
  have magnitude (i) : |ρ i| ≤ ((mass*intensity:ℝ≥0):ℝ) :=
    registered_atom_magnitude site.positive site.small
      (mul_nonneg (Nat.cast_nonneg n) P.beta_pos.le) (intensityCap i)
  let observed := fun i => registered_change_phase (src i) (phaseSrc i) (layout i).1
    (layout i).2.1 (layout i).2.2.1 (layout i).2.2.2 (raw i)
  refine ⟨cover,cc,loss,hs,hb,?_⟩
  intro j y bynd o z hz v
  have yn : 0 ≤ y := by
    rcases bynd with rfl | rfl <;> linarith only [blockExponent_pos stage,P.beta_pos]
  have sv : (v:ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small yn)).trans_eq Real.sqrt_one
  let budget := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth
  have grade := quarticFeedbackSourceOrder_le m depth j
  exact registered_primary_velocity site U src phaseSrc other later d smallD width label zero smooth
    ρ re im H _ grade observed v sv (P.β+P.η)
    (registered_primary_ratio site.positive site.small P.beta_pos.le P.eta_pos.le (Or.inr fine) bynd grade)
    cost.primaryCount (mass*intensity) shape freq budget magnitude profile frequency
    (returnedVelocityAtlasBudget_covers site m depth j)
    cover hs (fun i => (hb i).le) cc loss o z hz

theorem registered_primary_purchase [DecidableEq L]
    (site : Site) (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (fine : site.exponent = blockExponent stage + 2*P.β)
    (m count slots : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (pre : ℝ) (mass intensity shape freq err : ℝ≥0)
    (reserve : spatialPrimaryLoss n P.β P.β ≤ 1/160)
    (other : Key → M → ℝ) (later : Key → ℝ) :
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let cost := registeredFirstMovement (registeredPhysicalAtoms geometry stage m count slots
      det dv power pre mass intensity shape freq)
    let depth := nativeGridFeedbackDepth n stage
    let H := quarticFeedbackOrder m depth
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let U := registeredPrimaryLattice atoms prim d
    ∀ (src phaseSrc : Fin U.weight.count → FixedGaussianMaterial site)
      (t : Fin U.weight.count → ℝ) (steps : ℕ) (buffer : Pos),
    (∀ i, (src i).width = d) →
    (∀ i, (phaseSrc i).source = (src i).source ∧ (phaseSrc i).center = (src i).center ∧
      (phaseSrc i).frequency = (src i).frequency ∧ (src i).body ⊆ (phaseSrc i).body) →
    (∀ i, t i ≤ ((mass*intensity:ℝ≥0):ℝ)^2) →
    (∀ b z, z ∈ site.obs b →
      ((activeIntegerPacketModes site.chart (fun a => (src a).source) (fun a => (src a).body) b z).card:ℝ)
        ≤ ((count*slots:ℕ):ℝ)*(2*((2:ℝ≥0):ℝ)*site.amplitude^(-(P.β+P.β))+5)^n) →
    ∀ raw : ∀ i, SampledGaussianMaterial (src i).chart (src i).body
      ((src i).onManifold (src i).nativeReal) ((src i).onManifold (src i).nativeImag)
      ((src i).extension.phase ∘ ((src i).chart.symm : X → M)) (((src i).width:ℝ)^2) H,
    (∀ i, (raw i).profile ≤ shape) → (∀ i, ‖(raw i).frequency‖ ≤ freq) →
    (d:ℝ)^2*((d:ℝ)/buffer)^steps ≤ site.amplitude^(2:ℝ) →
    (∀ i, ∀ x ∈ (src i).body, ∀ u v : X,
      ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
          ((src i).spatialSite.sourceProjection site.reference site.σ u v)
          (((d:ℝ)^2*((d:ℝ)/buffer)^steps)*((err:ℝ)*‖u‖*‖v‖))) →
    let ρ := fun i => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (t i)
    (∀ i, U.weight.realField i = ρ i • (src i).onManifold (src i).nativeReal) →
    (∀ i, U.weight.imagField i = ρ i • (src i).onManifold (src i).nativeImag) →
    let A := spatialPrimaryTotalPrice n (count*slots) 1 2 (mass*intensity)
    A*(packetTransitionPrice (site.transition H) H*spatialPrimaryNativePrice H freq shape)*
      site.amplitude^(3/160:ℝ) ≤ 1 →
    A*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*err)*
      site.amplitude^(3/160:ℝ) ≤ 1 →
    let phase := chargedPhaseRegister phaseSrc other
    let wave := chargedWaveRegister U.weight.count d later
    let installed := site.withMaterialPhases phase wave
    (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) ∧
    U.weight.mean = 0 ∧ (∀ i, U.label i = Finsupp.single (.inl i.val) 1) ∧
    ∃ cover : MixedPrimaryCover installed U,
      cover.countRate ≤ cost.primaryCount.coefficient ∧
      (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) ∧
      (∀ i, cover.source i = (src i).source) ∧ (∀ i, cover.body i = (src i).body) ∧
      ∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage+2*P.β) →
      ∀ o z, z ∈ site.obs o →
        let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
          cost.primary (P.β+P.η) 0 z := by
  intro geometry cost depth H d U src phaseSrc t steps buffer width layout intensityCap many
    raw profile frequency gain projection ρ re im A move last phase wave installed
  refine registered_primary_purchase_at_halo site atoms prim P fine m count slots det dv power pre
    mass intensity shape freq err 2 reserve other later src phaseSrc t steps buffer width layout intensityCap
    many ?_ raw profile frequency gain projection re im move last
  intro b z hz
  apply (many b z hz).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  have scale := registered_primary_amplitude site.positive site.small P.beta_pos.le
  push_cast
  linarith only [scale]

theorem registered_primary_wavelength (site : Site) {stage : ℕ}
    (P : PhysicalFeedbackParameters n stage)
    (fine : site.exponent = blockExponent stage+2*P.β) (k : ℕ) (later : Key → ℝ) :
    chargedWaveRegister k (Real.sqrt site.δ) later =
      chargedWavelengthRegister (fun _ : Fin k => site.amplitude^(blockExponent stage+2*P.β)) later := by
  have sq : (Real.sqrt site.δ)^2 = site.amplitude^(blockExponent stage+2*P.β) := by
    rw [← fine]
    exact Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)
  funext key
  cases key with
  | inl i =>
    by_cases hi : i < k <;> simp [chargedWaveRegister,chargedWavelengthRegister,hi,sq]
  | inr _ => rfl

-- Keeping the fractional part in the floor estimate saves two
-- endpoints in each coordinate, including the outer cutoff.
private theorem registered_primary_shift {t R : ℝ} {m : ℤ}
    (close : |t-(m:ℝ)| ≤ R) : m-⌊t⌋ ∈ primaryGridIntegerWindow ⌊R⌋₊ := by
  obtain ⟨lo,hi⟩ := abs_le.mp close
  have lower : -(⌊R⌋₊:ℝ)-2 < (m:ℝ) - (⌊t⌋:ℝ) := by
    linarith only [hi,Int.floor_le t,Nat.lt_floor_add_one R]
  have upper : (m:ℝ) - (⌊t⌋:ℝ) < (⌊R⌋₊:ℝ)+2 := by
    linarith only [lo,Int.lt_floor_add_one t,Nat.lt_floor_add_one R]
  have low : -(⌊R⌋₊:ℤ)-2 < m-⌊t⌋ := by exact_mod_cast lower
  have high : m-⌊t⌋ < (⌊R⌋₊:ℤ)+2 := by exact_mod_cast upper
  apply Finset.mem_Icc.mpr
  omega

private theorem registered_primary_box {A J : Type*} [Fintype J]
    (I : Finset A) (tag : A → J) (index : A → Fin n → ℤ)
    (unique : Injective (fun a ↦ (tag a, index a)))
    (coordinate : J → Fin n → ℝ) {R : ℝ} (hr : 0 ≤ R)
    («near» : ∀ a ∈ I, ∀ j, |coordinate (tag a) j - (index a j : ℝ)| ≤ R) :
    (I.card : ℝ) ≤ Fintype.card J * (2 * R + 3) ^ n := by
  classical
  let shift (a : A) : J × (Fin n → ℤ) :=
    (tag a, fun j ↦ index a j - ⌊coordinate (tag a) j⌋)
  have injective : Injective shift := by
    intro a b equal
    have tagEq : tag a = tag b := congrArg Prod.fst equal
    apply unique
    apply Prod.ext tagEq
    funext j
    have h := congrArg (fun p : J × (Fin n → ℤ) ↦ p.2 j) equal
    change index a j - ⌊coordinate (tag a) j⌋ =
      index b j - ⌊coordinate (tag b) j⌋ at h
    rw [tagEq] at h
    change index a j = index b j
    omega
  have contains : I.image shift ⊆ Finset.univ ×ˢ primaryGridIntegerBox n ⌊R⌋₊ := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
    intro j
    exact registered_primary_shift («near» b hb j)
  have count : I.card ≤ Fintype.card J * (2 * ⌊R⌋₊ + 3) ^ n := by
    rw [← primaryGridIntegerBox_card,← Finset.card_univ,← Finset.card_product,
      ← Finset.card_image_of_injective I injective]
    exact Finset.card_le_card contains
  have cast : (I.card:ℝ) ≤ Fintype.card J * (2*(⌊R⌋₊:ℝ)+3)^n := by exact_mod_cast count
  exact cast.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [Nat.floor_le hr]) n) (Nat.cast_nonneg _))

theorem registered_site_count {A Room : Type*} [Fintype Room]
    (S : Finset A) (kept : Finset Room) (room : A → Room) (sheet angle : A → ℕ)
    (index : A → Fin n → ℤ)
    (unique : Injective (fun a => (room a, sheet a, angle a, index a)))
    (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ a ∈ S, room a ∈ kept)
    (hs : ∀ a ∈ S, sheet a < sheets) (ha : ∀ a ∈ S, angle a < angles)
    (coord : Room → Fin n → ℝ) {radius : ℝ} (hr : 0 ≤ radius)
    («near» : ∀ a ∈ S, ∀ k, |coord (room a) k - (index a k : ℝ)| ≤ radius) :
    (S.card : ℝ) ≤ ((rooms * sheets * angles : ℕ) : ℝ) * (2 * radius + 3)^n := by
  classical
  let tag (a : ↥S) : ↥kept × Fin sheets × Fin angles :=
    (⟨room a.val, active a.val a.property⟩, ⟨sheet a.val, hs a.val a.property⟩,
      ⟨angle a.val, ha a.val a.property⟩)
  have inj : Injective (fun a : ↥S => (tag a, index a.val)) := by
    intro a b e
    apply Subtype.ext
    apply unique
    exact Prod.ext (congrArg (fun p => p.1.1.val) e)
      (Prod.ext (congrArg (fun p => p.1.2.1.val) e)
        (Prod.ext (congrArg (fun p => p.1.2.2.val) e)
          (congrArg (fun p : (↥kept × Fin sheets × Fin angles) × (Fin n → ℤ) ↦ p.2) e)))
  let J := ↥kept × Fin sheets × Fin angles
  have counted := registered_primary_box (Finset.univ : Finset ↥S)
    tag (fun a => index a.val) inj (fun a : J => coord a.1.val) hr
    (fun a _ k => «near» a.val a.property k)
  have cap : Fintype.card J ≤ rooms * sheets * angles := by
    simpa [J, Nat.mul_assoc] using Nat.mul_le_mul_right angles (Nat.mul_le_mul_right sheets size)
  rw [Finset.card_univ, Fintype.card_coe] at counted
  exact counted.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity))

section SelectedPrimary

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

private theorem ReachedGaussianPartition.registered_buffered_material
    (i : ↥E₀.labels) (A : FixedGaussianMaterial site) (home : A.source = owner i.val)
    (held : A.chart.symm '' A.body ⊆ tsupport (E₀.amplitude R i)) :
    ∃ B : FixedGaussianMaterial site, B.source = A.source ∧ B.center = A.center ∧
      B.frequency = A.frequency ∧ A.body ⊆ B.body ∧
      B.body = Metric.closedBall (R i.val).center (E₀.width i.val) ∧
      B.realShape = A.realShape ∧ B.imagShape = A.imagShape := by
  let x := (R i.val).center
  let scale : Pos := ⟨E₀.width i.val/4,div_pos (E₀.buffer i.val).1 (by norm_num)⟩
  let position : X ≃ₜ X := (nativeCoordinateHomeomorph A.center A.width).symm
  let cut : X → ℝ := materialScaledBump x scale ∘ (position : X → X)
  have radius : 4*(scale:ℝ) = E₀.width i.val := by dsimp only [scale]; ring
  have half : 2*(scale:ℝ) = E₀.width i.val/2 := by dsimp only [scale]; ring
  have regularPos : ContDiff ℝ ∞ (position : X → X) := contDiff_const.add (contDiff_id.const_smul _)
  have reg : ContDiff ℝ ∞ cut := (materialScaledBump_contDiff x scale).comp regularPos
  have supp : tsupport cut = position ⁻¹' Metric.closedBall x (E₀.width i.val) := by
    rw [cut,tsupport_comp_eq_preimage,materialScaledBump_tsupport,radius]
  have compact : HasCompactSupport cut := by
    change IsCompact (tsupport cut)
    rw [supp]
    have pre : position ⁻¹' Metric.closedBall x (E₀.width i.val) =
        position.symm '' Metric.closedBall x (E₀.width i.val) := by
      ext y
      constructor
      · intro hy
        exact ⟨position y,hy,position.symm_apply_apply y⟩
      · rintro ⟨z,hz,rfl⟩
        exact (position.apply_symm_apply z).symm ▸ hz
    rw [pre]
    exact (isCompact_closedBall _ _).image position.symm.continuous
  have full : primaryCutoffBody cut A.center A.width =
      Metric.closedBall x (E₀.width i.val) := by
    ext y
    rw [primaryCutoffBody_offset,supp]
    change position (position.symm y) ∈ _ ↔ _
    rw [position.apply_symm_apply]
  have inside : A.body ⊆ Metric.ball x (E₀.width i.val/2) := by
    intro y hy
    have live := held (show A.chart.symm y ∈ A.chart.symm '' A.body from ⟨y,hy,rfl⟩)
    rw [((E₀.amplitude_data R).1 i).2.2.1] at live
    have mem := (E₀.subordinate i live).2
    change (site.chart (owner i.val)) (A.chart.symm y) ∈ Metric.ball x (E₀.width i.val/2) at mem
    rw [← home] at mem
    exact (A.chart.right_inv (A.target hy)) ▸ mem
  have unchanged (f : X → Y) : cut • (A.cutoff • f) = A.cutoff • f := by
    funext y
    by_cases hz : A.cutoff y = 0
    · simp only [Pi.smul_apply,hz,zero_smul,smul_zero]
    have live : position y ∈ A.body := ⟨y,subset_tsupport _ hz,rfl⟩
    have one : cut y = 1 := by
      apply materialScaledBump_one x scale
      rw [half]
      exact (Metric.mem_ball.mp (inside live)).le
    simp only [Pi.smul_apply,one,one_smul]
  have target : primaryCutoffBody cut A.center A.width ⊆ (site.chart A.source).target := by
    rw [home,full]
    exact (E₀.buffer i.val).2.trans inter_subset_right
  have window : (site.chart A.source).symm '' primaryCutoffBody cut A.center A.width ⊆
      site.window A.source := by
    rw [home,full]
    rintro _ ⟨y,hy,rfl⟩
    exact (interior_subset ((R i.val).source (subset_closure ((E₀.buffer i.val).2 hy).1))).2
  let B : FixedGaussianMaterial site :=
    ⟨A.source,A.center,A.width,A.frequency,cut,reg,compact,A.realShape,A.imagShape,
      A.smooth_shapes.1,A.smooth_shapes.2,target,window⟩
  refine ⟨B,rfl,rfl,rfl,?_,full,unchanged A.cosine,unchanged A.sine⟩
  change A.body ⊆ primaryCutoffBody cut A.center A.width
  rw [full]
  exact inside.trans (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le)))

theorem ReachedGaussianPartition.registered_primary_count [DecidableEq L]
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (sheets angles order : ℕ) (halo : ℝ≥0) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleCap : ∀ i l, (atoms i l).count ≤ angles) :
    let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms j.1 j.2).count
    let enum := (Fintype.equivFin layout).symm
    let room := fun a => (enum a).1.1
    let pick := fun a => (Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a => physicalLatticeSite (step:ℝ) (pick a).2.val
    let num := physicalMaterialOverlap (n:=n) M L*sheets*angles
    ∀ src : Fin (Fintype.card layout) → FixedGaussianMaterial site,
    (∀ a, (src a).source = owner (room a).val) →
    (∀ a, (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (room a))) →
    (∀ a, ∀ y ∈ (src a).body, ∀ j, |(y-center a) j| ≤ Real.sqrt site.δ*((halo:ℝ)/site.amplitude^P.β)) →
    ∀ b z, z ∈ site.obs b →
      ((activeIntegerPacketModes site.chart (fun a => (src a).source) (fun a => (src a).body) b z).card:ℝ)
        ≤ (num:ℝ)*(2*(halo:ℝ)*site.amplitude^(-(P.β+P.β))+3)^n := by
  classical
  intro layout enum room pick center num src home held tight b z _
  let angle := fun a => (enum a).2.2
  let sites (i : ↥E₀.labels) := physicalLatticeSites (Metric.closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  let idx := fun a => -(pick a).2.val
  have inj : Injective (fun a => (room a,(pick a).1.val,(angle a).val,idx a)) :=
    (gaussian_site_register_injective (fun i : ↥E₀.labels => (R i.val).packet.count)
      sites (fun i l => (atoms i l).count)).comp enum.injective
  let point := (site.chart b).symm z
  let act := activeIntegerPacketModes site.chart (fun a => (src a).source) (fun a => (src a).body) b z
  obtain ⟨hw,_,_,_,overlap,supportEq,_⟩ := bumps
  let patch := fun i : ↥E₀.labels => materialPhysicalBump (site.chart (owner i.val)) (R i.val).center
    (⟨(w:ℝ),hw⟩ : Pos)
  let kept : Finset ↥E₀.labels := Finset.univ.filter (fun i => point ∈ tsupport (patch i))
  have active (a) (ha : a ∈ act) : point ∈ (src a).chart.symm '' (src a).body :=
    (Finset.mem_filter.mp ha).2
  have keeps (a) (ha : a ∈ act) : room a ∈ kept := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have supportAgree : tsupport (E₀.amplitude R (room a)) = tsupport (patch (room a)) :=
      (materialSquareAmplitude_tsupport E₀.amplitudeBase _).trans (supportEq _)
    rw [← supportAgree]
    exact held a (active a ha)
  let radius := (halo:ℝ)*site.amplitude^(-(2:ℝ)*P.β)
  let coord (i : ↥E₀.labels) : Fin n → ℝ :=
    fun j => ((step:ℝ)⁻¹ • ((site.chart (owner i.val)) point-(0:X))) j
  have close (a) (ha : a ∈ act) : ∀ j, |coord (room a) j-(idx a j:ℝ)| ≤ radius := by
    obtain ⟨y,hy,back⟩ := active a ha
    have chartEq : (site.chart (owner (room a).val)) point = y := by
      rw [← back,← home a]
      exact (src a).chart.right_inv ((src a).target hy)
    have scaled : Real.sqrt site.δ*((halo:ℝ)/site.amplitude^P.β) = (step:ℝ)*radius := by
      rw [spacing]
      dsimp only [radius]
      rw [show -(2:ℝ)*P.β = (-P.β)+(-P.β) by ring,Real.rpow_add site.positive,
        Real.rpow_neg site.positive.le]
      field_simp [(Real.rpow_pos_of_pos site.positive P.β).ne'] <;> ring
    intro j
    change |((step:ℝ)⁻¹ • ((site.chart (owner (room a).val)) point-(0:X))) j-(idx a j:ℝ)| ≤ radius
    rw [chartEq]
    refine primaryGrid_coordinate_bound (0:X) y step (idx a) ?_ j
    intro k
    rw [← show center a = nativeGridCenter (0:X) step (idx a) from physicalLatticeSite_original step _]
    exact (tight a y hy k).trans_eq scaled
  have charged := registered_site_count act kept room (fun a => (pick a).1.val)
    (fun a => (angle a).val) idx inj (physicalMaterialOverlap (n:=n) M L)
    sheets angles (overlap point) keeps
    (fun a _ => (pick a).1.isLt.trans_le (sheetCap _))
    (fun a _ => (angle a).isLt.trans_le (angleCap _ _))
    coord (radius := radius) (by dsimp only [radius]; positivity) close
  have eqn : (2:ℝ)*radius = 2*(halo:ℝ)*site.amplitude^(-(P.β+P.β)) := by
    dsimp only [radius]
    rw [show -(2:ℝ)*P.β = -(P.β+P.β) by ring]
    ring
  rw [eqn] at charged
  exact charged

-- Geometry, three derivative orders and first mean use one corrected
-- finite lattice. The phase is extended only after the actual support
-- and its charge have been fixed.
theorem ReachedGaussianPartition.registered_buffered_primary_wave_data
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (other : Key → M → ℝ) (later : Key → ℝ) (stage m order p J : ℕ)
    (rates : Fin 3 → MixedInverseRates) (P : PhysicalFeedbackParameters n stage)
    (fine : site.exponent = blockExponent stage+2*P.β)
    (slots : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (rootMass intensity shape freq err halo : ℝ≥0) (cap : (halo:ℝ) ≤ 3)
    (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (count : ℕ) (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rate value mass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ mass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (coarse : Real.sqrt (site.amplitude^(blockExponent stage)) ≤ t/128)
    (reserve : spatialPrimaryLoss n P.β P.β ≤ 1/160) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let w : {s : ℝ // 0 < s} := ⟨t/128,hw⟩
    let C := registeredFirstSourcePrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count rate value mass joint positive B K fee
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let tags := physicalMaterialOverlap (n:=n) M L*count
    let raw := registeredPhysicalAtoms geometry stage m tags slots det dv power C rootMass intensity shape freq
    let cost := registeredFirstMovement raw
    let depth := nativeGridFeedbackDepth n stage
    let high := quarticFeedbackOrder m depth
    let book := prepaidGridBook (κ:=Key) («ι»:=L) (q:=q) (M:=M) tensor dual basis m depth
      (fun i => (rates i).buffered)
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    N+p+5 ≤ J →
    pricedGridParameters (κ:=Key) (q:=q) tensor dual basis site.atlas geometry stage m rates cost = P →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    ∀ (chart : L → M),
    (∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i)) →
    (∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i)) →
    ∀ (step : {s : ℝ // 0 < s})
      (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        OriginalAngularAtoms (E₀.gaussian R order i).law₀)
      (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
      (continuum : L → CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n)) (sampling eps : ℝ),
    (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β →
    (∀ i l, (atoms i l).count ≤ slots) →
    (raw.meanMovement 0:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 →
    sampling+eps ≤ 3 →
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ o : L, let ob := site.chart o
      let physical := continuum o
      let sampled := fun z ↦ ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob z
      let leading := chartTensorField ob site.demand.val - chartTensorField ob
        (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference
          (E₀.triangleMean R order p scalar d).field)
      ∀ z ∈ site.obs o, ∀ k ≤ N, ∀ u v : CriticalEmbedding.E n,
        Nonempty (QuarticComponentJet (fun y ↦ (physical y-sampled y) u v) z k site.δ
          ((sampling*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y ↦ (leading y-physical y) u v) z k site.δ
          ((eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    let U := registeredPrimaryLattice atoms prim d
    let geometryAt := E₀.chargedGridPhaseData R order step d atoms
    let room := E₀.chargedGridRoom R order step atoms
    let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms j.1 j.2).count
    let enum := (Fintype.equivFin layout).symm
    let pick := fun a => (Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    ∀ (src : Fin U.weight.count → FixedGaussianMaterial site)
      (amount : Fin U.weight.count → ℝ) (steps : ℕ) (buffer : Pos),
    (∀ i, (src i).width = d) →
    (∀ i, (src i).source = (geometryAt i).1 ∧ (src i).center = (geometryAt i).2.1 ∧
      (src i).frequency = (geometryAt i).2.2 ∧
      (src i).chart.symm '' (src i).body ⊆ tsupport (E₀.amplitude R (room i)) ∧
      ∀ y ∈ (src i).body, ∀ j, |(y-(geometryAt i).2.1) j| ≤
        Real.sqrt site.δ*((halo:ℝ)/site.amplitude^P.β)) →
    (∀ i, amount i ≤ ((rootMass*intensity:ℝ≥0):ℝ)^2) →
    ∀ data : ∀ i, SampledGaussianMaterial (src i).chart (src i).body
      ((src i).onManifold (src i).nativeReal) ((src i).onManifold (src i).nativeImag)
      ((src i).extension.phase ∘ ((src i).chart.symm : X → M)) (((src i).width:ℝ)^2) high,
    (∀ i, (data i).profile ≤ shape) → (∀ i, ‖(data i).frequency‖ ≤ freq) →
    (d:ℝ)^2*((d:ℝ)/buffer)^steps ≤ site.amplitude^(2:ℝ) →
    (∀ i, ∀ x ∈ (src i).body, ∀ u v : X,
      ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
          ((src i).spatialSite.sourceProjection site.reference site.σ u v)
          (((d:ℝ)^2*((d:ℝ)/buffer)^steps)*((err:ℝ)*‖u‖*‖v‖))) →
    let ρ := fun i => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (amount i)
    (∀ i, U.weight.realField i = ρ i • (src i).onManifold (src i).nativeReal) →
    (∀ i, U.weight.imagField i = ρ i • (src i).onManifold (src i).nativeImag) →
    let A := spatialPrimaryTotalPrice n (tags*slots) 1 halo (rootMass*intensity)
    A*(packetTransitionPrice (site.transition high) high*spatialPrimaryNativePrice high freq shape)*
      site.amplitude^(3/160:ℝ) ≤ 1 →
    A*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*err)*
      site.amplitude^(3/160:ℝ) ≤ 1 →
    ∃ phaseSrc : Fin U.weight.count → FixedGaussianMaterial site,
    let phase := chargedPhaseRegister phaseSrc other
    let wave := chargedWaveRegister U.weight.count d later
    let installed := site.withMaterialPhases phase wave
    (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) ∧
    U.weight.mean = 0 ∧ (∀ i, U.label i = Finsupp.single (.inl i.val) 1) ∧
    (∀ i, ‖(geometryAt i).2.2‖ ≤ value) ∧
    ∃ cover : MixedPrimaryCover installed U,
      cover.countRate ≤ cost.primaryCount.coefficient ∧
      (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) ∧
      E₀.ChargedBufferedLayout R cover phaseSrc geometryAt room ∧
      Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates cost U U U 0) ∧
      ∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage+2*P.β) →
      ∀ o z, z ∈ site.obs o →
        let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
          (book.2 0) (P.β+P.η) 0 z := by
  intro N w C geometry tags raw cost depth high book enough chosen rooms targets chart charted carries
    step atoms prim continuum sampling eps spacing slotsBound gate budget d components U geometryAt room
    layout enum pick src amount steps buffer width tagged paid data profile frequency
    gain projection ρ re im A move last

  have home (i) : (src i).source = owner (room i).val := (tagged i).1
  have held (i) : (src i).chart.symm '' (src i).body ⊆ tsupport (E₀.amplitude R (room i)) :=
    (tagged i).2.2.2.1
  choose phaseSrc hs hc hf contained wide realProfile imagProfile using fun i =>
    E₀.registered_buffered_material R (room i) (src i) (home i) (held i)
  have tight := E₀.registered_primary_count R P count slots order halo w bumps
    (fun i => counts i.val) step spacing atoms slotsBound src home held (fun i => (tagged i).2.2.2.2)
  have factor := registered_primary_amplitude site.positive site.small P.beta_pos.le
  have coverFactor : 2*(halo:ℝ)*site.amplitude^(-(P.β+P.β))+3 ≤ 9*site.amplitude^(-(P.β+P.β)) := by
    nlinarith only [factor,mul_le_mul_of_nonneg_right cap (zero_le_one.trans factor)]
  have rawFactor : 2*(halo:ℝ)*site.amplitude^(-(P.β+P.β))+3 ≤
      2*(halo:ℝ)*site.amplitude^(-(P.β+P.β))+5 := by linarith
  have many := fun b z hz => (tight b z hz).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) rawFactor n) (Nat.cast_nonneg _))
  have counted := fun b z hz => (tight b z hz).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) coverFactor n) (Nat.cast_nonneg _))
  obtain ⟨primary,zero,label,cover,amountPaid,loss,sources,bodies,read⟩ :=
    registered_primary_purchase_at_halo site atoms prim P fine m tags slots det dv power C
      rootMass intensity shape freq err halo reserve other later src phaseSrc amount steps buffer
      width (fun i => ⟨hs i,hc i,hf i,contained i⟩) paid many counted data profile frequency gain projection
      re im move last
  refine ⟨phaseSrc,?_⟩
  intro phase wave installed
  have bounded := E₀.chargedGridPhaseData_norm R order step d atoms rate value
    (fun i => (rooms i.val).2.1)
  refine ⟨primary,zero,label,bounded,cover,amountPaid,loss,?_,?_,read⟩
  · constructor
    · intro i
      rw [sources i,bodies i]
      exact ⟨(tagged i).1,hs i,(hc i).trans (tagged i).2.1,
        (hf i).trans (tagged i).2.2.1,contained i⟩
    · intro i
      refine ⟨(hs i).trans (home i),wide i,?_⟩
      rw [bodies i,FixedGaussianMaterial.chart,hs i]
      exact held i
  · have priced := registered_physical_atoms_paid geometry stage m tags slots det dv power C
      rootMass intensity shape freq
    have elected := registered_physical_election (q:=q) tensor dual basis geometry stage m tags slots det
      dv power C rootMass intensity shape freq rates rates
    have same : pricedGridParameters (κ:=Key) (q:=q) tensor dual basis site.atlas geometry stage m rates raw = P :=
      elected.1.trans (elected.2.1.symm.trans chosen)
    have widthRaw : site.exponent = blockExponent stage+2*(pricedGridParameters (κ:=Key) (q:=q)
        tensor dual basis site.atlas geometry stage m rates raw).β := by rw [same]; exact fine
    have coarseLe : blockExponent stage ≤ site.exponent :=
      (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) P.beta_pos.le)).trans_eq fine.symm
    have spent : sampling+eps ≤ (raw.meanError 0:ℝ) :=
      budget.trans ((by norm_num : (3:ℝ) ≤ 2*1+1).trans (priced.2.2.2.1 1 le_rfl))
    exact E₀.registered_measured_first_mean_data (q:=q) R dual basis phase wave stage m order p J
      rates raw scalar t hw bumps count counts rate value mass joint positive mpos B K fee rows
      coarse coarseLe priced.1 enough priced.2.1 rooms targets chart charted carries step atoms prim continuum
      sampling eps widthRaw priced.2.2.1 gate spent components (fun _ => (d:ℝ)^2)

theorem ReachedGaussianPartition.registered_primary_wave_data
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (other : Key → M → ℝ) (later : Key → ℝ) (stage m order p J : ℕ)
    (rates : Fin 3 → MixedInverseRates) (P : PhysicalFeedbackParameters n stage)
    (fine : site.exponent = blockExponent stage+2*P.β)
    (slots : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (rootMass intensity shape freq err : ℝ≥0)
    (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (count : ℕ) (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rate value mass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ mass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (coarse : Real.sqrt (site.amplitude^(blockExponent stage)) ≤ t/128)
    (reserve : spatialPrimaryLoss n P.β P.β ≤ 1/160) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let w : {s : ℝ // 0 < s} := ⟨t/128,hw⟩
    let C := registeredFirstSourcePrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count rate value mass joint positive B K fee
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let tags := physicalMaterialOverlap (n:=n) M L*count
    let raw := registeredPhysicalAtoms geometry stage m tags slots det dv power C rootMass intensity shape freq
    let cost := registeredFirstMovement raw
    let depth := nativeGridFeedbackDepth n stage
    let high := quarticFeedbackOrder m depth
    let book := prepaidGridBook (κ:=Key) («ι»:=L) (q:=q) (M:=M) tensor dual basis m depth
      (fun i => (rates i).buffered)
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    N+p+5 ≤ J →
    pricedGridParameters (κ:=Key) (q:=q) tensor dual basis site.atlas geometry stage m rates cost = P →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    ∀ (chart : L → M),
    (∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i)) →
    (∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i)) →
    ∀ (step : {s : ℝ // 0 < s})
      (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        OriginalAngularAtoms (E₀.gaussian R order i).law₀)
      (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
      (continuum : L → CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n)) (sampling eps : ℝ),
    (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β →
    (∀ i l, (atoms i l).count ≤ slots) →
    (raw.meanMovement 0:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 →
    sampling+eps ≤ 3 →
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ o : L, let ob := site.chart o
      let physical := continuum o
      let sampled := fun z ↦ ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob z
      let leading := chartTensorField ob site.demand.val - chartTensorField ob
        (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference
          (E₀.triangleMean R order p scalar d).field)
      ∀ z ∈ site.obs o, ∀ k ≤ N, ∀ u v : CriticalEmbedding.E n,
        Nonempty (QuarticComponentJet (fun y ↦ (physical y-sampled y) u v) z k site.δ
          ((sampling*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y ↦ (leading y-physical y) u v) z k site.δ
          ((eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    let U := registeredPrimaryLattice atoms prim d
    let geometryAt := E₀.chargedGridPhaseData R order step d atoms
    let room := E₀.chargedGridRoom R order step atoms
    let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms j.1 j.2).count
    let enum := (Fintype.equivFin layout).symm
    let pick := fun a => (Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    ∀ (src : Fin U.weight.count → FixedGaussianMaterial site)
      (amount : Fin U.weight.count → ℝ) (steps : ℕ) (buffer : Pos),
    (∀ i, (src i).width = d) →
    (∀ i, (src i).source = (geometryAt i).1 ∧ (src i).center = (geometryAt i).2.1 ∧
      (src i).frequency = (geometryAt i).2.2 ∧ (src i).body ⊆ E₀.chargedGridBody R order P
        (x := site.exponent) site.positive (room i) (pick i).1 (geometryAt i).2.1) →
    (∀ i, amount i ≤ ((rootMass*intensity:ℝ≥0):ℝ)^2) →
    ∀ data : ∀ i, SampledGaussianMaterial (src i).chart (src i).body
      ((src i).onManifold (src i).nativeReal) ((src i).onManifold (src i).nativeImag)
      ((src i).extension.phase ∘ ((src i).chart.symm : X → M)) (((src i).width:ℝ)^2) high,
    (∀ i, (data i).profile ≤ shape) → (∀ i, ‖(data i).frequency‖ ≤ freq) →
    (d:ℝ)^2*((d:ℝ)/buffer)^steps ≤ site.amplitude^(2:ℝ) →
    (∀ i, ∀ x ∈ (src i).body, ∀ u v : X,
      ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
          ((src i).spatialSite.sourceProjection site.reference site.σ u v)
          (((d:ℝ)^2*((d:ℝ)/buffer)^steps)*((err:ℝ)*‖u‖*‖v‖))) →
    let ρ := fun i => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (amount i)
    (∀ i, U.weight.realField i = ρ i • (src i).onManifold (src i).nativeReal) →
    (∀ i, U.weight.imagField i = ρ i • (src i).onManifold (src i).nativeImag) →
    let A := spatialPrimaryTotalPrice n (tags*slots) 1 2 (rootMass*intensity)
    A*(packetTransitionPrice (site.transition high) high*spatialPrimaryNativePrice high freq shape)*
      site.amplitude^(3/160:ℝ) ≤ 1 →
    A*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*err)*
      site.amplitude^(3/160:ℝ) ≤ 1 →
    ∃ phaseSrc : Fin U.weight.count → FixedGaussianMaterial site,
    let phase := chargedPhaseRegister phaseSrc other
    let wave := chargedWaveRegister U.weight.count d later
    let installed := site.withMaterialPhases phase wave
    (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) ∧
    U.weight.mean = 0 ∧ (∀ i, U.label i = Finsupp.single (.inl i.val) 1) ∧
    (∀ i, ‖(geometryAt i).2.2‖ ≤ value) ∧
    ∃ cover : MixedPrimaryCover installed U,
      cover.countRate ≤ cost.primaryCount.coefficient ∧
      (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) ∧
      E₀.ChargedBufferedLayout R cover phaseSrc geometryAt room ∧
      Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates cost U U U 0) ∧
      ∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage+2*P.β) →
      ∀ o z, z ∈ site.obs o →
        let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
          (book.2 0) (P.β+P.η) 0 z := by
  intro N w C geometry tags raw cost depth high book enough chosen rooms targets chart charted carries
    step atoms prim continuum sampling eps spacing slotsBound gate budget d components U geometryAt room
    layout enum pick src amount steps buffer width tagged paid data profile frequency
    gain projection ρ re im A move last

  refine E₀.registered_buffered_primary_wave_data (q:=q) R dual basis other later stage m order p J
    rates P fine slots det dv power rootMass intensity shape freq err 2 (by norm_num) scalar t hw bumps
    count counts rate value mass joint positive mpos B K fee rows coarse reserve enough chosen rooms targets
    chart charted carries step atoms prim continuum sampling eps spacing slotsBound gate budget components
    src amount steps buffer width ?_ paid data profile frequency gain projection re im move last
  intro i
  refine ⟨(tagged i).1,(tagged i).2.1,(tagged i).2.2.1,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [FixedGaussianMaterial.chart,(tagged i).1]
    exact ((tagged i).2.2.2 hx).2
  · let χ := ((E₀.gaussian R order (room i)).menu (pick i).1).cutoff
    have cut : ∀ y ∈ tsupport χ, ∀ j : Fin n, |y j| ≤ ((2:ℝ≥0):ℝ) := by
      intro v hv j
      have inside : v ∈ Metric.closedBall (0:X) 2 := (R (room i).val).ground.cutSupport hv
      exact (PiLp.norm_apply_le v j).trans
        (by simpa [Metric.mem_closedBall,dist_zero_right] using inside)
    intro x hx k
    exact primaryCutoffBody_coordinate_bound _ (geometryAt i).2.1 d
      (scaled_primary_cutoff_radius χ (Real.rpow_pos_of_pos site.positive P.β) cut)
      x ((tagged i).2.2.2 hx).1 k

end SelectedPrimary

section ForwardSupport
open scoped Matrix MatrixOrder ComplexOrder

-- The support is controlled by the reconstructed field, independently
-- of the particular extension used for the outer profile.
theorem registered_forward_support
    {site : Site} {i : L} {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {G : X → Y}
    {frame : X → CriticalEmbedding.E h →L[ℝ] Y}
    {strength : X → CriticalEmbedding.E h →L[ℝ] CriticalEmbedding.E h}
    {H₀ : Matrix (Fin n) (Fin n) ℂ} {symm : H₀.transpose=H₀}
    {hp : (phaseImaginaryWeight H₀).PosDef} {ξ : StrongDual ℝ X}
    {vs : List (Fin n → MvPolynomial (Fin n) ℂ)} {χ η : X → ℝ} {ρ : ℝ} {z : X} {d : Pos}
    (B : PositiveForwardMaterial site i j μ G frame strength H₀ symm hp ξ vs χ η ρ z d)
    (cut : tsupport χ ⊆ Metric.closedBall (0:X) 2)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) :
    let A := B.placed.masked mask sm
    let active := {x : X | ρ • GaussianPrimary.offset A.center A.width x ∈ Metric.closedBall (0:X) 2}
    tsupport A.nativeReal ⊆ active ∧ tsupport A.nativeImag ⊆ active := by
  intro A active
  have re : A.nativeReal = mask • B.placed.nativeReal :=
    funext fun x => (B.placed.masked_positions mask sm x).1
  have im : A.nativeImag = mask • B.placed.nativeImag :=
    funext fun x => (B.placed.masked_positions mask sm x).2
  let warp := fun x : X => ρ • primaryOffset z d x
  have cont : Continuous warp :=
    ((continuous_id.sub continuous_const).const_smul ((d:ℝ)⁻¹)).const_smul ρ
  have support : tsupport (χ ∘ warp) ⊆ active := by
    intro x hx
    change ρ • GaussianPrimary.offset B.placed.center B.placed.width x ∈ Metric.closedBall (0:X) 2
    rw [B.center,B.width]
    exact cut ((tsupport_comp_subset_preimage χ cont) hx)
  rw [re,im,B.realField,B.imagField]
  constructor
  · exact (tsupport_smul_subset_right mask _).trans
      ((reconstructedPosition_cutoff_support j μ G (χ ∘ warp) _ frame strength).trans support)
  · exact (tsupport_smul_subset_right mask _).trans
      ((reconstructedPosition_cutoff_support j μ G (χ ∘ warp) _ frame strength).trans support)

private theorem registered_trim_cutoff (c : X) (d : Pos) (ρ : ℝ) (rp : 0 < ρ) :
    ∃ θ : X → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ x, ρ • GaussianPrimary.offset c d x ∈ Metric.closedBall (0:X) 2 → θ x = 1) ∧
      ∀ x ∈ tsupport θ, ∀ j, |(x-c) j| ≤ (d:ℝ)*(3/ρ) := by
  let buf : ContDiffBump (0:X) := ⟨2,3,by norm_num,by norm_num⟩
  let warp := fun x : X => ρ • GaussianPrimary.offset c d x
  have smooth : ContDiff ℝ ∞ warp :=
    ((contDiff_id.sub contDiff_const).const_smul ((d:ℝ)⁻¹)).const_smul ρ
  refine ⟨(buf : X → ℝ) ∘ warp,buf.contDiff.comp smooth,
    fun x hx => buf.one_of_mem_closedBall hx,?_⟩
  intro x hx j
  have hv : warp x ∈ tsupport (buf : X → ℝ) :=
    (tsupport_comp_subset_preimage (buf : X → ℝ) smooth.continuous) hx
  rw [buf.tsupport_eq] at hv
  have bound : ‖warp x‖ ≤ 3 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  have estimate : |(warp x) j| ≤ 3 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (warp x) j).trans bound
  change |ρ * ((d:ℝ)⁻¹ * (x-c) j)| ≤ 3 at estimate
  rw [abs_mul,abs_of_pos rp,abs_mul,abs_inv,abs_of_pos d.property] at estimate
  field_simp [d.property,rp] at estimate ⊢
  linarith only [estimate]

private theorem registered_trimmed_fields {site : Site} (A : FixedGaussianMaterial site)
    (ρ : ℝ) (rp : 0 < ρ) :
    let active := {x : X | ρ • GaussianPrimary.offset A.center A.width x ∈ Metric.closedBall (0:X) 2}
    tsupport A.nativeReal ⊆ active → tsupport A.nativeImag ⊆ active →
    ∃ (θ : X → ℝ) (sm : ContDiff ℝ ∞ θ), let B := A.masked θ sm
    B.nativeReal = A.nativeReal ∧ B.nativeImag = A.nativeImag ∧
      B.body ⊆ A.body ∧ ∀ x ∈ B.body, ∀ j, |(x-A.center) j| ≤ (A.width:ℝ)*(3/ρ) := by
  intro active realSupp imagSupp
  obtain ⟨θ,sm,one,cap⟩ := registered_trim_cutoff A.center A.width ρ rp
  refine ⟨θ,sm,?_⟩
  intro B
  have keep (g : X → Y) (supported : tsupport g ⊆ active) (x : X) : θ x • g x = g x := by
    by_cases hx : x ∈ tsupport g
    · rw [one x (supported hx),one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx,smul_zero]
  refine ⟨funext fun x => (A.masked_positions θ sm x).1.trans (keep _ realSupp x),
    funext fun x => (A.masked_positions θ sm x).2.trans (keep _ imagSupp x),
    (A.masked_body_subset θ sm).trans inter_subset_left,
    fun x hx => cap x ((A.masked_body_subset θ sm) hx).2⟩

theorem registered_trim_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {d : Pos} {O U I J : Set X} {F : X → E} {C : ℝ}
    (jet : ForcingJet N d O I F C) (inside : U ⊆ O) (test : J ⊆ I) :
    ForcingJet N d U J F C :=
  ⟨jet.smooth.mono inside,jet.budget.1.mono inside,jet.budget.2.1,
    fun j hj y hy => jet.budget.2.2 j hj y (test hy)⟩

private theorem registered_trim_projection {site : Site} (A B : FixedGaussianMaterial site)
    (source : B.source = A.source)
    (positions : B.onManifold B.nativeReal = A.onManifold A.nativeReal)
    {m : ℕ} {δ : Pos} {x u v : X} (hx : x ∈ B.body) {bound : ℝ}
    (read : ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ForcingJet m δ O {x}
      (A.spatialSite.sourceProjection site.reference site.σ u v) bound) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ForcingJet m δ O {x}
      (B.spatialSite.sourceProjection site.reference site.σ u v) bound := by
  obtain ⟨O,op,mem,jet⟩ := read
  have fresh : IsOpen (O ∩ B.chart.target) := op.inter B.chart.open_target
  have seen : x ∈ O ∩ B.chart.target := ⟨mem,B.target hx⟩
  refine ⟨_,fresh,seen,ForcingJet.congr fresh (singleton_subset_iff.mpr seen)
    (registered_trim_jet jet inter_subset_left Subset.rfl) ?_⟩
  intro y hy
  exact (Endpoint.charged_projection_germ_of_same_position B A source positions y hy.2 u v).eq_of_nhds

-- Trim the true extension after recording the forward positions.  The
-- microscopic jets are restricted on the same chart and the projection
-- uses the equality of the manifold fields, including the boundary.
theorem registered_trimmed_material {site : Site} (A : FixedGaussianMaterial site)
    (ρ : ℝ) (rp : 0 < ρ) (N m : ℕ) (δ : Pos) (shape : ℝ≥0) (fee : X → X → ℝ) :
    let active := {x : X | ρ • GaussianPrimary.offset A.center A.width x ∈ Metric.closedBall (0:X) 2}
    let sample := GaussianPrimary.offset A.center A.width '' A.body
    tsupport A.nativeReal ⊆ active → tsupport A.nativeImag ⊆ active →
    ForcingJet (N+1) ⟨1,one_pos⟩ univ sample
      (fun y => GaussianPrimary.envelope y • A.realShape y) shape →
    ForcingJet (N+1) ⟨1,one_pos⟩ univ sample
      (fun y => GaussianPrimary.envelope y • A.imagShape y) shape →
    (∀ x ∈ A.body, ∀ u v : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ForcingJet m δ O {x}
      (A.spatialSite.sourceProjection site.reference site.σ u v) (fee u v)) →
    ∃ B : FixedGaussianMaterial site, B.source = A.source ∧ B.center = A.center ∧
      B.width = A.width ∧ B.frequency = A.frequency ∧ B.body ⊆ A.body ∧
      (∀ x ∈ B.body, ∀ j, |(x-A.center) j| ≤ (A.width:ℝ)*(3/ρ)) ∧
      B.onManifold B.nativeReal = A.onManifold A.nativeReal ∧
      B.onManifold B.nativeImag = A.onManifold A.nativeImag ∧
      (∀ x ∈ B.body, ∀ u v : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ForcingJet m δ O {x}
        (B.spatialSite.sourceProjection site.reference site.σ u v) (fee u v)) ∧
      ∃ data : SampledGaussianMaterial B.chart B.body (B.onManifold B.nativeReal)
          (B.onManifold B.nativeImag) (B.extension.phase ∘ (B.chart.symm : X → M))
          ((B.width:ℝ)^2) N, data.frequency = A.frequency ∧ data.profile = shape := by
  intro active sample realSupp imagSupp realPrice imagPrice projection
  obtain ⟨θ,sm,re,im,body,close⟩ := registered_trimmed_fields A ρ rp realSupp imagSupp
  let B := A.masked θ sm
  have realEq : B.onManifold B.nativeReal = A.onManifold A.nativeReal := congrArg A.onManifold re
  have imagEq : B.onManifold B.nativeImag = A.onManifold A.nativeImag := congrArg A.onManifold im
  refine ⟨B,rfl,rfl,rfl,rfl,body,close,realEq,imagEq,?_,?_⟩
  · intro x hx u v
    exact registered_trim_projection A B rfl realEq hx (projection x (body hx) u v)
  · let data : SampledGaussianMaterial B.chart B.body (B.onManifold B.nativeReal)
        (B.onManifold B.nativeImag) (B.extension.phase ∘ (B.chart.symm : X → M))
        ((B.width:ℝ)^2) N :=
      ⟨A.center,A.frequency,A.width,rfl,A.realShape,A.imagShape,B.extension.buffer,univ,
        B.extension.openBuffer,isOpen_univ,B.extension.bodyIn,B.extension.domainIn,
        (fun _ _ => mem_univ _),B.extension.agrees,
        (fun x hx => ((B.real_spec.2.2 x (B.extension.domainIn hx)).eq_of_nhds).trans (congrFun re x)),
        (fun x hx => ((B.imag_spec.2.2 x (B.extension.domainIn hx)).eq_of_nhds).trans (congrFun im x)),
        shape,registered_trim_jet realPrice Subset.rfl (Set.image_mono body),
        registered_trim_jet imagPrice Subset.rfl (Set.image_mono body)⟩
    exact ⟨data,rfl,rfl⟩

end ForwardSupport

section AngularFields

-- Read the positive pair in the original source chart before its
-- conditional extension to angles absent from the selected rule.
private theorem registered_masked_pair {site : Site}
    (B : FixedGaussianMaterial site) (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask)
    {Θ : Type*} (G : GlobalSamplingPrimary Θ n M) (θ : Θ) :
    let A := B.masked mask sm
    G.realPosition θ = A.onManifold A.nativeReal →
    G.imagPosition θ = A.onManifold A.nativeImag →
    ∀ x ∈ B.chart.target, ∀ u v : X, G.chartMean B.chart θ x u v =
      chargedMaskedGram B mask (primaryOffset B.center B.width x) u v := by
  intro A re im x hx u v
  let e := B.chart
  have atlas : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart B.source) (site.center B.source) site.scale
  have realGerm : G.realPosition θ ∘ (e.symm : X → M) =ᶠ[𝓝 x] A.nativeReal := by
    rw [re]
    exact A.real_spec.2.2 x hx
  have imagGerm : G.imagPosition θ ∘ (e.symm : X → M) =ᶠ[𝓝 x] A.nativeImag := by
    rw [im]
    exact A.imag_spec.2.2 x hx
  have dr (w : X) : weightChartVelocity e (G.realPosition θ) x w = fderiv ℝ A.nativeReal x w :=
    (fderiv_chart_repr_apply _ e atlas hx
      ((G.realSmooth θ).contMDiffAt.mdifferentiableAt (by simp)) w).symm.trans
        (congrArg (fun l : X →L[ℝ] Y => l w) (realGerm.fderiv_eq (𝕜 := ℝ)))
  have di (w : X) : weightChartVelocity e (G.imagPosition θ) x w = fderiv ℝ A.nativeImag x w :=
    (fderiv_chart_repr_apply _ e atlas hx
      ((G.imagSmooth θ).contMDiffAt.mdifferentiableAt (by simp)) w).symm.trans
        (congrArg (fun l : X →L[ℝ] Y => l w) (imagGerm.fderiv_eq (𝕜 := ℝ)))
  change (1/2:ℝ)*(inner ℝ (weightChartVelocity e (G.realPosition θ) x u)
    (weightChartVelocity e (G.realPosition θ) x v) +
    inner ℝ (weightChartVelocity e (G.imagPosition θ) x u)
      (weightChartVelocity e (G.imagPosition θ) x v)) = _
  rw [dr,dr,di,di]
  let w := primaryOffset B.center B.width x
  have back : B.center + (B.width:ℝ) • w = x := by
    dsimp only [w,primaryOffset]
    rw [smul_smul,mul_inv_cancel₀ B.width.property.ne',one_smul]
    abel
  let gram := fun t => (1/2:ℝ)*(inner ℝ (fderiv ℝ A.nativeReal t u) (fderiv ℝ A.nativeReal t v) +
    inner ℝ (fderiv ℝ A.nativeImag t u) (fderiv ℝ A.nativeImag t v))
  have read : gram (B.center + (B.width:ℝ) • w) = chargedMaskedGram B mask w u v :=
    (Endpoint.charged_masked_native_estimate B mask sm w u v).1
  exact (congrArg gram back.symm).trans read

theorem registered_primary_reweight {w jac a : ℝ} (wp : 0 < w) (jp : 0 ≤ jac)
    (f : M → Y) :
    Real.sqrt w • (Real.sqrt (jac*a) • f) =
      (Real.sqrt jac*Real.sqrt (w*a)) • f := by
  rw [smul_smul,←Real.sqrt_mul wp.le,←Real.sqrt_mul jp,mul_left_comm w jac]

-- Choose once per angle, so repeated nodes use the same placement.
-- The mass is paid separately for every occurrence in the rule.
theorem registered_primary_marked_cell {site : Site}
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} (Q : OriginalAngularAtoms ν)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask)
    (jac strength : ℝ) (jp : 0 ≤ jac) (sp : 0 ≤ strength)
    (receipt : Θ → FixedGaussianMaterial site → Prop)
    (buy : ∀ θ ∈ range Q.point, ∃ B : FixedGaussianMaterial site, receipt θ B) :
    ∃ (B : Fin Q.count → FixedGaussianMaterial site) (P : GlobalSamplingPrimary Θ n M),
      (∀ j, receipt (Q.point j) (B j)) ∧
      (∀ j k, Q.point j = Q.point k → B j = B k) ∧
      ∀ j, let A := (B j).masked mask sm
        let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
        (Q.positions P).realPosition j = amp • A.onManifold A.nativeReal ∧
        (Q.positions P).imagPosition j = amp • A.onManifold A.nativeImag ∧
        ∀ x ∈ (B j).chart.target, ∀ u v : X, (Q.positions P).chartMean (B j).chart j x u v =
          (Q.weight j*(jac*strength))*chargedMaskedGram (B j) mask
            (primaryOffset (B j).center (B j).width x) u v := by
  classical
  choose select paid using fun θ : ↥(range Q.point) => buy θ.val θ.property
  let point (j : Fin Q.count) : ↥(range Q.point) := ⟨Q.point j,j,rfl⟩
  let B := fun j => select (point j)
  let A := fun θ => (select θ).masked mask sm
  let re := fun θ : Θ => if ht : θ ∈ range Q.point then
      (A ⟨θ,ht⟩).onManifold (A ⟨θ,ht⟩).nativeReal else (0 : M → Y)
  let im := fun θ : Θ => if ht : θ ∈ range Q.point then
      (A ⟨θ,ht⟩).onManifold (A ⟨θ,ht⟩).nativeImag else (0 : M → Y)
  let G : GlobalSamplingPrimary Θ n M :=
    ⟨re,im,by
      intro θ
      by_cases ht : θ ∈ range Q.point
      · simp only [re,dif_pos ht]
        exact (A ⟨θ,ht⟩).real_spec.1
      · simp only [re,dif_neg ht]
        exact contMDiff_const,by
      intro θ
      by_cases ht : θ ∈ range Q.point
      · simp only [im,dif_pos ht]
        exact (A ⟨θ,ht⟩).imag_spec.1
      · simp only [im,dif_neg ht]
        exact contMDiff_const⟩
  let P := G.reweight (fun _ => jac*strength)
  refine ⟨B,P,fun j => paid (point j),fun j k h => congrArg select (Subtype.ext h),?_⟩
  intro j T amp
  have hr : G.realPosition (Q.point j) = T.onManifold T.nativeReal := by
    change re (Q.point j) = _
    simp only [re,dif_pos (show Q.point j ∈ range Q.point from (point j).property)]
    <;> rfl
  have hi : G.imagPosition (Q.point j) = T.onManifold T.nativeImag := by
    change im (Q.point j) = _
    simp only [im,dif_pos (show Q.point j ∈ range Q.point from (point j).property)]
    <;> rfl
  refine ⟨?_,?_,?_⟩
  · change Real.sqrt (Q.weight j) • (Real.sqrt (jac*strength) • G.realPosition (Q.point j)) = _
    rw [hr]
    exact registered_primary_reweight (Q.positive j) jp _
  · change Real.sqrt (Q.weight j) • (Real.sqrt (jac*strength) • G.imagPosition (Q.point j)) = _
    rw [hi]
    exact registered_primary_reweight (Q.positive j) jp _
  · intro x hx u v
    have price := (P.select Q.point).chartMean_reweight Q.weight (fun j => (Q.positive j).le)
      (B j).chart j x
    have mass := G.chartMean_reweight (fun _ => jac*strength) (fun _ => mul_nonneg jp sp)
      (B j).chart (Q.point j) x
    change (Q.positions P).chartMean (B j).chart j x =
      Q.weight j • P.chartMean (B j).chart (Q.point j) x at price
    change P.chartMean (B j).chart (Q.point j) x = _ at mass
    rw [price,mass,smul_smul]
    change (Q.weight j*(jac*strength))*G.chartMean (B j).chart (Q.point j) x u v = _
    rw [registered_masked_pair (B j) mask sm G (Q.point j) hr hi x hx u v]

end AngularFields

end RegisteredPrimaryReading
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
