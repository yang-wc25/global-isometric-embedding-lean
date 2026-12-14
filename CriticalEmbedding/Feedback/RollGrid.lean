import CriticalEmbedding.Feedback.JointGridWeight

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
section QuarterGauge
section SupportPrice

set_option maxHeartbeats 34000000 in
/-- The actual secondary packet with the two-polarization Gram receipt.
The material sampled for the physical prices is the same as for the wide jet. -/
theorem RegisteredFailedStage.radial_roll_packet_compact
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (rate value : ℝ) (positive : 0 < rate)
    {owner : M → L} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let site := roomSite
    let exit : Site := {(site.fourthExit stage) with demand := T}
    let δ : Pos := ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩
    let N₀ := quarticFeedbackOrder m depth
    let h₁ := secondaryAmplitude site.amplitude
    let hp : 0 < h₁ := (site.secondary stage).positive
    let d : Pos := ⟨Real.sqrt (h₁^blockExponent stage),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let band : blockExponent stage = blockExponent stage ∨
        blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
    let tariff := fun N : ℕ => (2:ℝ)^(N+1)*materialNativeAmplitudePrice exit.atlas
      ⟨exit.window,exit.closed,exit.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let V₁ := max 1 (max value (max (weightL/α) (max (tariff N₀) (tariff (N₀+1)))))
    let K := registeredRollReceiptPrice n N₀ V₁
    let shape := tariff N₀ + K*((1+value)*tariff (N₀+1)*weightL/α)
    let C := registeredKPrice (max m 2) shape value (max 1 weightL) μ
    ∀ (F : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) exit (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x) (E₀ : ReachedGaussianPartition F),
    ∀ (w : Pos), E₀.PhysicalBumps F w → (d:ℝ) ≤ (w:ℝ) →
    ∀ (order : ℕ) (scalar : ℝ) (i : ↥E₀.labels) (a : Fin (F i.val).packet.count),
    (F i.val).active ⊆ site.obs (owner i.val) →
    (F i.val).ground.cut = physicalGroundCutoff n →
    (F i.val).packet.PolynomialGaussianBounds r rate value →
    ∀ admitted : E₀.admitsBand F order P.secondary (blockExponent stage) h₁ i a,
    ∀ (z : X) (hz : z ∈ (E₀.equation F i).domain)
      (atoms : OriginalAngularAtoms (E₀.gaussian F order i).law₀),
    let G := E₀.gaussian F order i
    let Q := powerGaussianFamily G (2*P.secondary.β/blockExponent stage)
      (physical_band_radius P.secondary band).1 (physical_band_radius P.secondary band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff F order P.secondary band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let pick := plan.selected (d:ℝ) good z active
    let mask := materialChartPart (exit.chart (owner i.val)) (E₀.amplitude F i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data F).2.2.1 i).1
    let jac := site.amplitude^((n:ℝ)*P.β)
    let strength := ((F i.val).packet.density a:ℝ) * max 0 (E₀.actualStrength F order (depth-520) scalar i a d z)
    0 ≤ K ∧
    ∃ (U : Fin atoms.count → FixedGaussianMaterial exit)
        (P₀ : GlobalSamplingPrimary ((F i.val).packet.commonBody) n M),
      (∀ j k, atoms.point j = atoms.point k → U j = U k) ∧
      ∀ j, let B := pick (atoms.point j)
        let A := U j
        let amp := Real.sqrt jac * Real.sqrt (atoms.weight j * strength)
        (ForcingJet N₀ d univ univ (registeredRollGridGain (B.masked mask sm) A)
            ((d:ℝ)^2 * registeredRollGramCost N₀ V₁ (registeredRollProfilePrice n N₀ V₁)) ∧
          ∀ x ∈ tsupport (registeredRollGridGain (B.masked mask sm) A),
            ‖GaussianPrimary.offset z d x‖ ≤ 4) ∧
        RegisteredJointReceipt B mask sm N₀ K A ∧
        (atoms.positions P₀).realPosition j = amp • A.onManifold A.nativeReal ∧
        (atoms.positions P₀).imagPosition j = amp • A.onManifold A.nativeImag ∧
        (∀ u v : X, (atoms.positions P₀).chartMean A.chart j z u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram B mask 0 u v) ∧
        (∀ y ∈ A.chart.target, ∀ u v : X, (atoms.positions P₀).chartMean A.chart j y u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram A (fun _ => 1)
            (primaryOffset A.center A.width y) u v) ∧
        A.source = owner i.val ∧ (A.width:ℝ) = Real.sqrt exit.δ ∧
        A.chart.symm '' A.body ⊆ tsupport (E₀.amplitude F i) ∧
        (∃ data : SampledGaussianMaterial A.chart A.body (A.onManifold A.nativeReal)
            (A.onManifold A.nativeImag) (A.extension.phase ∘ (A.chart.symm : X → M)) ((A.width:ℝ)^2) N₀,
          data.frequency = B.frequency ∧ (data.profile:ℝ) ≤ shape ∧ ‖data.frequency‖ ≤ value) ∧
        (δ:ℝ)^2 * registeredJointCurvature A m δ ≤ C ∧
        ∀ y ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {y}
          (A.spatialSite.sourceProjection exit.reference exit.σ u v)
          (min C ((max (dist y z) (δ:ℝ))^2 * registeredJointCurvature A m δ) * (‖u‖*‖v‖)) := by
  classical
  intro stage m depth site exit δ N₀ h₁ hp d band tariff V₁ K shape C F E₀ w bumps within
  intro order scalar i a observed cut early admitted z hz atoms
  intro G Q plan good active pick mask sm jac strength
  have seenZ : z ∈ site.obs (owner i.val) := observed hz
  have floor := RegisteredFailedStage.radial_slow_floor failed smooth hμ hμ₁ P geometry
    phase₀ wave₀ source (owner i.val) z seenZ
  have hess := RegisteredFailedStage.radial_joint_hessian_at_order failed smooth hμ hμ₁ P
    geometry phase₀ wave₀ source (owner i.val) z seenZ
  have jp : 0 ≤ jac := Real.rpow_nonneg site.positive.le _
  have sp : 0 ≤ strength := mul_nonneg ((F i.val).packet.density a).property (le_max_left _ _)
  obtain ⟨kp,U,P₀,same,read⟩ := E₀.registered_roll_cell F order i a cut rate value positive
    early P.secondary band hp (site.secondary stage).small admitted w within bumps z hz atoms
    N₀ jac strength jp sp ha floor hess
  refine ⟨kp,U,P₀,same,?_⟩
  intro j B A amp
  obtain ⟨split,receipt,re,im,centerMean,allMean,offCenter⟩ := read j
  obtain ⟨data,label,fast,profile⟩ := E₀.registered_joint_material F order i a cut rate value
    positive early P.secondary band hp (site.secondary stage).small admitted w within bumps z hz
    (atoms.point j) A N₀ kp ha floor hess receipt
  have receipt' := receipt
  obtain ⟨_,home,_,wide,_,_,sameBody,_⟩ := receipt'
  have location (U : FixedGaussianMaterial exit)
      (home : U.source = (B.masked mask sm).source)
      (sameBody : U.body = (B.masked mask sm).body) :
      U.source = owner i.val ∧
      U.chart.symm '' U.body ⊆ tsupport (E₀.amplitude F i) ∧
      ∀ y ∈ U.body, y ∈ site.obs U.source := by
    let chart₀ := exit.chart (owner i.val)
    have atOwner : U.source = owner i.val := home
    have align : U.chart = chart₀ := by rw [FixedGaussianMaterial.chart,atOwner] <;> rfl
    have support : tsupport (E₀.amplitude F i) ⊆ chart₀.source := by
      rw [((E₀.amplitude_data F).1 i).2.2.1]
      exact (E₀.subordinate i).trans inter_subset_left
    have held : U.body ⊆ chart₀ '' tsupport (E₀.amplitude F i) := by
      have image : tsupport mask = chart₀ '' tsupport (E₀.amplitude F i) :=
        materialChartPart_tsupport chart₀ _ support
      rw [sameBody,← image]
      exact fun _ hy => (B.masked_body_subset mask sm hy).2
    refine ⟨atOwner,?_,?_⟩
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨p,hp,rfl⟩ := held hy
      rw [align,chart₀.left_inv (support hp)]
      exact hp
    intro y hy
    obtain ⟨p,hp,rfl⟩ := held hy
    rw [((E₀.amplitude_data F).1 i).2.2.1] at hp
    have mem := (E₀.subordinate i hp).2
    change chart₀ p ∈ Metric.ball (F i.val).center (E₀.width i.val/2) at mem
    have inCell : chart₀ p ∈ (F i.val).active := ((E₀.buffer i.val).2
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball
        (half_le_self (E₀.buffer i.val).1.le) mem))).1
    rw [atOwner]
    exact observed inCell
  obtain ⟨atOwner,support,seen⟩ := location A home sameBody
  have width : (A.width:ℝ) = Real.sqrt exit.δ :=
    (congrArg Subtype.val (show A.width = d from wide)).trans
      (congrArg Real.sqrt (site.fourthExit_width P rfl).1)
  refine ⟨split,receipt,re,im,centerMean,allMean,atOwner,width,support,⟨data,label,profile,fast⟩,?_⟩
  have fit : (A.width:ℝ)^2 = (δ:ℝ) := by
    rw [width]
    exact Real.sq_sqrt δ.property.le
  have unit : (δ:ℝ) ≤ 1 := Real.rpow_le_one exit.positive.le exit.small exit.exponent_nonneg
  have grade : max m 2 ≤ N₀ := by unfold N₀ quarticFeedbackOrder; omega
  have one : 1 ≤ m := (chosen.block (stage+1)).grade_pos
  let G₀ := (e:ℝ)⁻¹ • (site.reference ∘ (A.chart.symm : X → M))
  have sm₀ : ContDiffOn ℝ ∞ G₀ A.chart.target :=
    ((site.smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas A.spatialSite.maximal)).contDiffOn).const_smul _
  have reg := sm₀.fderiv_of_isOpen A.chart.open_target (m:=∞) (by simp)
  have ref : ForcingJet (max m 2) δ A.chart.target A.body (fderiv ℝ G₀) (max 1 weightL) := by
    refine ⟨reg,reg.of_le (by simp),zero_le_one.trans (le_max_left _ _),?_⟩
    intro k hk x hx
    have first := (RegisteredFailedStage.radial_comparison failed smooth hμ hμ₁ P geometry
      phase₀ wave₀ exp source A.source x (seen x hx) A.chart.target A.chart.open_target (A.target hx) Subset.rfl).1
    exact first.budget.2.2 k (by change k ≤ m+1; omega) x (mem_singleton x)
  have direct := registered_K_direct A (max m 2) δ e (max 1 weightL) μ grade data
    shape value profile fast fit unit rfl ref
  obtain ⟨upper,slots⟩ := registered_K_of_joint A m δ C direct
  refine ⟨upper,?_⟩
  intro y hy u v
  rcases le_total C ((max (dist y z) (δ:ℝ))^2 * registeredJointCurvature A m δ) with le | le
  · rw [min_eq_left le]
    exact slots y hy u v
  · rw [min_eq_right le]
    exact (offCenter m δ).2 y hy u v

#print axioms RegisteredFailedStage.radial_roll_packet_compact

set_option maxHeartbeats 88000000 in
/-- The physical reading and the signed source use one set of rotated fields.
Both polarizations may move. The wide Gram bill retains the square of the
packet width, including in the signed sum over all active lattice cells. -/
theorem RegisteredFailedStage.radial_roll_grid_quote_on_flight
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (sheets slots : ℕ)
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let site := roomSite
    ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x,
    (∀ x, (R x).packet.count ≤ sheets) →
    (∀ x, (R x).active ⊆ site.obs (owner x)) →
    (∀ x, Metric.closedBall (R x).center (2*(R x).radius) ⊆
      CenteredGaussianMenu.sourceInterior site (owner x)) →
    ∀ rate value : ℝ, ∀ positive : 0 < rate,
    (∀ x, (R x).ground.cut = physicalGroundCutoff n ∧ (R x).packet.PolynomialGaussianBounds r rate value) →
    ∀ (T : SymmetricTensorSection (I:=IM) (M:=M))
      (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target),
    ∀ w : Pos, Real.sqrt (site.amplitude^blockExponent stage) ≤ (w:ℝ) → (w:ℝ) ≤ 1 →
    ∀ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    let exit : Site := {(site.fourthExit stage) with demand := T}
    ∀ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) → E₀.PhysicalBumps F w →
    let s := Real.sqrt (secondaryAmplitude site.amplitude ^ blockExponent stage)
    let step : Pos := ⟨s*site.amplitude^P.β,mul_pos (Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos site.positive (4097/4096:ℝ)) _)) (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ (order deg : ℕ) (scalar : ℝ) (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1)
      (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
        RadialFixedMomentPacket (arity i) deg slots),
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    let d : Pos := ⟨Real.sqrt exit.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos exit.positive _)⟩
    let H₀ := quarticFeedbackOrder m depth
    let δ : Pos := ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩
    let tariff := fun N : ℕ => (2:ℝ)^(N+1)*materialNativeAmplitudePrice exit.atlas
      ⟨exit.window,exit.closed,exit.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let V₁ := max 1 (max value (max (weightL/α) (max (tariff H₀) (tariff (H₀+1)))))
    let repair := registeredRollReceiptPrice n H₀ V₁
    let shape := tariff H₀ + repair*((1+value)*tariff (H₀+1)*weightL/α)
    let cap₀ := registeredKPrice (max m 2) shape value (max 1 weightL) μ
    ∃ prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      GlobalSamplingPrimary ((F i.val).packet.commonBody) n M,
    (let band : blockExponent stage = blockExponent stage ∨
         blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
     let frozen := fun i : ↥E₀.labels =>
       E₀.chargedGridPrimary F order (depth-520) scalar P.secondary band i s step
     let budget := s^2 * registeredRollGramCost H₀ V₁ (registeredRollProfilePrice n H₀ V₁)
     ∀ (radius : ℝ) (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
     (∀ i : ↥E₀.labels, (E₀.gaussian F order i).law₀.real univ ≤ (mass:ℝ)) →
     (∀ (i : ↥E₀.labels) j, ((F i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
     (∀ (i : ↥E₀.labels) j k, k ≤ depth-520 →
       WeightedJetBound (J-k) w (E₀.equation F i).domain (fun z => (w:ℝ)^k •
         (E₀.sharedTargets F order scalar k).densityRead F E₀ order k scalar i j z) (fees k).2) →
     Real.sqrt mass * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees) ≤ (radius:ℝ) →
     E₀.RegisteredJointStart F order step atoms frozen prim H₀
       ⟨s,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (site.secondary stage).positive _)⟩
       ((sheets:ℝ) * 11^n * radius^2 * budget)) ∧
    let W := secondarySiteLatticeWeight atoms prim (fun _ => exit.δ)
    let roomAt := E₀.chargedGridRoom F order step atoms
    let address := E₀.chargedGridPhaseData F order step d atoms
    ∃ (src : Fin W.weight.count → FixedGaussianMaterial exit) (t : Fin W.weight.count → ℝ),
    (∀ a, (src a).width = d) ∧
    (∀ a, (src a).source = (address a).1 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
      ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) ∧
    (∀ a, (src a).center = (address a).2.1 ∧ (src a).frequency = (address a).2.2) ∧
    (∀ a, 0 ≤ t a) ∧
    let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (t a)
    (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) ∧
    (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) ∧
    ∃ raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
    (∀ a, ((raw a).profile:ℝ) ≤ shape ∧ ‖(raw a).frequency‖ ≤ value) ∧
    ∀ (radius freq quoted err : ℝ≥0),
    let A₀ := spatialPrimaryTotalPrice n (registeredReturnCount n M L sheets*slots) 1 2 radius
    A₀*(packetTransitionPrice (site.transition H₀) H₀*spatialPrimaryNativePrice H₀ freq quoted)*
      site.amplitude^(3/160:ℝ) ≤ 11 →
    A₀*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*err)*
      site.amplitude^(3/160:ℝ) ≤ 11 →
    ∀ (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
    (∀ i : ↥E₀.labels, (E₀.gaussian F order i).law₀.real univ ≤ (mass:ℝ)) →
    (∀ (i : ↥E₀.labels) j, ((F i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
    (∀ (i : ↥E₀.labels) j k, k ≤ depth-520 →
      WeightedJetBound (J-k) w (E₀.equation F i).domain (fun z => (w:ℝ)^k •
        (E₀.sharedTargets F order scalar k).densityRead F E₀ order k scalar i j z) (fees k).2) →
    Real.sqrt mass * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees) ≤ (radius:ℝ) →
    shape ≤ (quoted:ℝ) → value ≤ (freq:ℝ) →
    (∀ a, t a ≤ (Real.sqrt mass *
      Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees))^2) ∧
    (((W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
        ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
          site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
            (site.fourthExit stage).δ 11 11)) ∧
      let grid := Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step))
      let index := Σ j : grid, Fin 1 × Fin (atoms j.1 j.2).count
      let key := fun a : Fin W.weight.count => ((Fintype.equivFin index).symm a).1
      ∀ (gain : grid → ℝ), (∀ j, 0 ≤ gain j) →
      let fresh := fun i l => (prim i l).reweight (fun _ => gain ⟨i,l⟩)
      let W₁ := secondarySiteLatticeWeight atoms fresh (fun _ => exit.δ)
      let t₁ := fun a => gain (key a) * t a
      let ρ₁ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β)) * Real.sqrt (t₁ a)
      (∀ a, W₁.weight.realField a = ρ₁ a • (src a).onManifold (src a).nativeReal) ∧
      (∀ a, W₁.weight.imagField a = ρ₁ a • (src a).onManifold (src a).nativeImag) ∧
      (((∀ a, t₁ a ≤ (radius:ℝ)^2) ∨
          ((∀ j, gain j ≤ 2) ∧ Real.sqrt 2 * (Real.sqrt mass *
            Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees)) ≤ (radius:ℝ))) →
        W₁.weight.mean = 0 ∧ W₁.label = secondaryRegisterLabel ∧
        ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W₁.weight
          site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
            (site.fourthExit stage).δ 11 11))) ∨
    ∃ a, RegisteredJointExcess (src a) m δ cap₀
      (site.amplitude^(2:ℝ)*(err:ℝ)) ∧
      RegisteredProjectionWitness (src a) (registeredProjectionLevel m (m+(depth-520+1))
        (registeredKPrice (m+(depth-520+1)) shape value (max 1 weightL) μ)
        (site.amplitude^(2:ℝ)*(err:ℝ)))) := by
  intro stage m depth site R counts observed collars rate value positive rooms T reg w wide one fit F exit
    E₀ kept bumps s step order deg scalar arity layout packets atoms d H₀ δ tariff V₁ repair shape cap₀
  classical
  have smaller (x : M) : Metric.closedBall (F x).center (2*(F x).radius) ⊆
      CenteredGaussianMenu.sourceInterior exit (owner x) :=
    (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_left (fit x) (by norm_num : (0:ℝ) ≤ 2))).trans (collars x)
  have ample (x : M) : 8*(w:ℝ) ≤ (F x).radius := by
    change 8*(w:ℝ) ≤ 32*(w:ℝ)
    linarith only [w.property]
  obtain ⟨within,admitted⟩ := E₀.registered_band_from_flight F order P.secondary
    (site.secondary stage).positive (site.secondary stage).small one kept
    (fun i => smaller i.val) (fun i => ample i.val) ((registered_fourth_flight P site.positive site.small).trans wide)
  have seen (x : M) : (F x).active ⊆ site.obs (owner x) := by
    have sub : (F x).active ⊆ (R x).active := Metric.ball_subset_ball (fit x)
    exact sub.trans (observed x)
  let loc := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) =>
    (Fintype.equivFin (E₀.chargedGridIndex F i step)).symm l
  let node := fun i l => physicalLatticeSite (step:ℝ) (loc i l).2.val
  have hz (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) :
      node i l ∈ (E₀.equation F i).domain := by
    apply ((E₀.buffer i.val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _
      (isCompact_closedBall _ _) step _).mp (loc i l).2.property
  have cell (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) :=
    RegisteredFailedStage.radial_roll_packet_compact (h:=h) (owner:=owner) (tensor:=tensor)
      (metric:=metric) (H:=H) (r:=r)
      (laws:=fun _ => nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (body:=fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
      failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source T rate value positive
      F E₀ w bumps within order scalar i (loc i l).1 (seen i.val)
      (rooms i.val).1 (rooms i.val).2 (admitted i (loc i l).1) (node i l) (hz i l) (atoms i l)
  choose U prim same fullRead using fun i l => (cell i l).2
  have read (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step)))
      (j : Fin (atoms i l).count) := (fullRead i l j).2
  let W := secondarySiteLatticeWeight atoms prim (fun _ => exit.δ)
  let roomAt := E₀.chargedGridRoom F order step atoms
  let address := E₀.chargedGridPhaseData F order step d atoms
  have delta : s = (d:ℝ) := congrArg Real.sqrt (site.fourthExit_width P rfl).1
  have rad := (secondaryAmplitude_angular site.positive P).1
  have sp : 0 < s := lt_of_lt_of_eq d.property delta.symm
  let band : blockExponent stage = blockExponent stage ∨
      blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
  let frozen := fun i : ↥E₀.labels =>
    E₀.chargedGridPrimary F order (depth-520) scalar P.secondary band i s step
  let jac := site.amplitude^((n:ℝ)*P.β)
  have measure : ((step:ℝ)/s)^n = jac := by
    have den : (step:ℝ)/s = site.amplitude^P.β := by
      rw [div_eq_iff sp.ne',mul_comm] <;> rfl
    rw [den]
    dsimp only [jac]
    rw [mul_comm (n:ℝ),Real.rpow_mul_natCast site.positive.le]
  have gridGain (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step)))
      (j : Fin (atoms i l).count) :
      let a := (loc i l).1
      let z := node i l
      let θ := (atoms i l).point j
      let e₀ := exit.chart (owner i.val)
      let G := E₀.gaussian F order i
      let Q := powerGaussianFamily G (2*P.secondary.β/blockExponent stage)
        (physical_band_radius P.secondary band).1 (physical_band_radius P.secondary band).2.1
      let plan := Q.plan a
      let good : s ∈ Ioc 0 plan.cap :=
        ⟨sp,((E₀.admitsBand_iff F order P.secondary band (site.secondary stage).positive i a).mp
          (admitted i a)).2⟩
      let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure (hz i l))
      let B₀ := plan.selected s good z active θ
      let mask := materialChartPart e₀ (E₀.amplitude F i)
      let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data F).2.2.1 i).1
      let T₀ := B₀.masked mask sm
      let U₀ := U i l j
      let strength := ((F i.val).packet.density a:ℝ) *
        max 0 (E₀.actualStrength F order (depth-520) scalar i a s z)
      let q := (atoms i l).weight j * (jac * strength)
      ∃ gain : X → ChartForm X,
        (∀ x ∈ tsupport gain, ∀ k : Fin n, |(x-z) k| ≤ s*4) ∧
        ForcingJet H₀ ⟨s,sp⟩ univ univ gain
          (q * (s^2 * registeredRollGramCost H₀ V₁ (registeredRollProfilePrice n H₀ V₁))) ∧
        (∀ y ∈ e₀.target, ((atoms i l).positions (prim i l)).chartMean e₀ j y -
          ((atoms i l).positions (frozen i l)).chartMean e₀ j y = gain y) := by
    intro a z θ e₀ G Q plan good active B₀ mask sm T₀ U₀ strength q
    have jp : 0 ≤ jac := Real.rpow_nonneg site.positive.le _
    have sn : 0 ≤ strength := mul_nonneg ((F i.val).packet.density a).property (le_max_left _ _)
    have hq : 0 ≤ q := mul_nonneg ((atoms i l).positive j).le (mul_nonneg jp sn)
    let diff := registeredRollGridGain T₀ U₀
    have unscaled : ForcingJet H₀ ⟨s,sp⟩ univ univ diff
        (s^2 * registeredRollGramCost H₀ V₁ (registeredRollProfilePrice n H₀ V₁)) :=
      (fullRead i l j).1.1
    have scaled := ForcingJet.scale isOpen_univ (Subset.refl univ) q unscaled
    rw [abs_of_nonneg hq] at scaled
    refine ⟨q • diff,?_,scaled,?_⟩
    · intro x hx k
      have hit : x ∈ tsupport diff := tsupport_smul_subset_right (fun _ : X => q) diff hx
      have size : ‖GaussianPrimary.offset z s x‖ ≤ 4 := (fullRead i l j).1.2 x hit
      have back : s • GaussianPrimary.offset z s x = x-z := smul_inv_smul₀ sp.ne' _
      refine (PiLp.norm_apply_le (x-z) k).trans ?_
      rw [← back,norm_smul,Real.norm_of_nonneg sp.le]
      exact mul_le_mul_of_nonneg_left size sp.le
    intro y hy
    have home : U₀.chart = e₀ := by
      obtain ⟨_,_,_,_,_,srcEq,_⟩ := read i l j
      exact congrArg exit.chart srcEq
    have atU : y ∈ U₀.chart.target := by rw [home]; exact hy
    let amp := Real.sqrt jac * Real.sqrt ((atoms i l).weight j * strength)
    have placed := plan.family_at s good z active
    have pair := registered_masked_positions B₀ (E₀.amplitude F i) sm
    have square : amp^2 = q := by
      dsimp only [amp,q]
      rw [mul_pow,Real.sq_sqrt jp,Real.sq_sqrt (mul_nonneg ((atoms i l).positive j).le sn),
        mul_left_comm jac]
    have fr : ((atoms i l).positions (frozen i l)).realPosition j =
        amp • T₀.onManifold T₀.nativeReal := by
      change Real.sqrt ((atoms i l).weight j) •
        (Real.sqrt (((step:ℝ)/s)^n*((F i.val).packet.density a:ℝ)*max 0
          (E₀.actualStrength F order (depth-520) scalar i a s z)) •
          (fun p => E₀.amplitude F i p • (plan.family s z).realPosition θ p)) = _
      rw [placed,measure,mul_assoc jac]
      exact (registered_primary_reweight (a:=strength) ((atoms i l).positive j) jp _).trans
        (congrArg (fun f => amp • f) pair.1)
    have fi : ((atoms i l).positions (frozen i l)).imagPosition j =
        amp • T₀.onManifold T₀.nativeImag := by
      change Real.sqrt ((atoms i l).weight j) •
        (Real.sqrt (((step:ℝ)/s)^n*((F i.val).packet.density a:ℝ)*max 0
          (E₀.actualStrength F order (depth-520) scalar i a s z)) •
          (fun p => E₀.amplitude F i p • (plan.family s z).imagPosition θ p)) = _
      rw [placed,measure,mul_assoc jac]
      exact (registered_primary_reweight (a:=strength) ((atoms i l).positive j) jp _).trans
        (congrArg (fun f => amp • f) pair.2)
    ext u v : 2
    change ((atoms i l).positions (prim i l)).chartMean e₀ j y u v -
      ((atoms i l).positions (frozen i l)).chartMean e₀ j y u v =
        q * registeredRollGridGain T₀ U₀ y u v
    have fresh : ((atoms i l).positions (prim i l)).chartMean e₀ j y u v =
        amp^2 * registeredJointPairGram U₀.nativeReal U₀.nativeImag y u v := by
      rw [← home]
      exact registered_joint_chart_gram U₀ ((atoms i l).positions (prim i l)) j amp
        (read i l j).2.1 (read i l j).2.2.1 y atU u v
    have prior : ((atoms i l).positions (frozen i l)).chartMean e₀ j y u v =
        amp^2 * registeredJointPairGram T₀.nativeReal T₀.nativeImag y u v :=
      registered_joint_chart_gram T₀ ((atoms i l).positions (frozen i l)) j amp fr fi y hy u v
    rw [fresh,prior,square,registered_roll_grid_gain_apply,mul_sub]
  choose gain reach broad terms using gridGain
  let held := fun (i : ↥E₀.labels) l (P₀ : GlobalSamplingPrimary ((F i.val).packet.commonBody) n M) =>
    let G := (atoms i l).positions P₀
    ∀ j, tsupport (G.realPosition j) ⊆ tsupport (E₀.amplitude F i) ∧
      tsupport (G.imagPosition j) ⊆ tsupport (E₀.amplitude F i)
  have heldBoth : ∀ i l, held i l (frozen i l) ∧ held i l (prim i l) := by
    intro i l
    constructor
    · intro j
      let a := (loc i l).1
      let z := node i l
      let b := ((step:ℝ)/s)^n * ((F i.val).packet.density a:ℝ) *
        max 0 (E₀.actualStrength F order (depth-520) scalar i a s z)
      let Q := powerGaussianFamily (E₀.gaussian F order i) (2*P.secondary.β/blockExponent stage)
        (physical_band_radius P.secondary band).1 (physical_band_radius P.secondary band).2.1
      let V := ((Q.plan a).family s z).select (atoms i l).point
      have old (f : M → Y) : tsupport (Real.sqrt ((atoms i l).weight j) •
          (Real.sqrt b • (fun p => E₀.amplitude F i p • f p))) ⊆ tsupport (E₀.amplitude F i) := by
        apply closure_mono
        intro p hp
        change E₀.amplitude F i p ≠ 0
        intro h
        apply hp
        simp only [Pi.smul_apply,h,zero_smul,smul_zero]
      exact ⟨old (V.realPosition j),old (V.imagPosition j)⟩
    · intro j
      obtain ⟨_,re,im,_,_,_,_,support,_⟩ := read i l j
      have scaled (q : ℝ) (f : M → Y) (h : tsupport f ⊆ tsupport (E₀.amplitude F i)) :
          tsupport (q • f) ⊆ tsupport (E₀.amplitude F i) :=
        (tsupport_smul_subset_right (fun _ : M => q) f).trans h
      rw [re,im]
      exact ⟨scaled _ _ ((U i l j).real_spec.2.1.trans support),
        scaled _ _ ((U i l j).imag_spec.2.1.trans support)⟩
  let factor := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) =>
    jac * (((F i.val).packet.density (loc i l).1:ℝ) *
      max 0 (E₀.actualStrength F order (depth-520) scalar i (loc i l).1 s (node i l)))
  let index := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step))),
    Fin 1 × Fin (atoms j.1 j.2).count
  let enum := (Fintype.equivFin index).symm
  let l := fun a : Fin W.weight.count => (enum a).1.2
  let pick := fun a : Fin W.weight.count => (Fintype.equivFin (E₀.chargedGridIndex F (roomAt a) step)).symm (l a)
  let center := fun a : Fin W.weight.count => physicalLatticeSite (step:ℝ) (pick a).2.val
  let atom := fun a : Fin W.weight.count => atoms (roomAt a) (l a)
  let angle := fun a : Fin W.weight.count => (enum a).2.2
  have hc (a : Fin W.weight.count) : center a ∈ (E₀.equation F (roomAt a)).domain := by
    apply ((E₀.buffer (roomAt a).val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  let src := fun a : Fin W.weight.count => U (roomAt a) (l a) (angle a)
  have readAt (a : Fin W.weight.count) := read (roomAt a) (l a) (angle a)
  have tracked {B A : FixedGaussianMaterial exit} {mask : X → ℝ}
      {sm : ContDiff ℝ ∞ mask} {N : ℕ} {K : ℝ}
      (receipt : RegisteredJointReceipt B mask sm N K A) :
      A.center = B.center ∧ A.frequency = B.frequency ∧ A.body ⊆ B.body := by
    obtain ⟨_,_,ctr,_,freq,_,sameBody,_⟩ := receipt
    refine ⟨ctr,freq,?_⟩
    rw [sameBody]
    exact fun _ hy => (B.masked_body_subset mask sm hy).1
  have widths (a) : (src a).width = d := by
    obtain ⟨_,_,_,_,_,_,wide,_⟩ := readAt a
    exact Subtype.ext wide
  have located (a) : (src a).source = (address a).1 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
      ∀ y ∈ (src a).body, ∀ k, |(y-(address a).2.1) k| ≤ (d:ℝ)*(3/site.amplitude^P.β) := by
    obtain ⟨receipt,_,_,_,_,home,_,support,_⟩ := readAt a
    refine ⟨home,support,?_⟩
    let G := E₀.gaussian F order (roomAt a)
    let χ := (G.menu (pick a).1).cutoff
    have cut : ∀ v ∈ tsupport χ, ∀ k : Fin n, |v k| ≤ ((3:ℝ≥0):ℝ) := by
      intro v hv k
      have inside : v ∈ Metric.closedBall (0:X) 2 := (F (roomAt a).val).ground.cutSupport hv
      exact (PiLp.norm_apply_le v k).trans ((show ‖v‖ ≤ 2 by
        simpa only [Metric.mem_closedBall,dist_zero_right] using inside).trans (by norm_num))
    have hp : 0 < secondaryAmplitude site.amplitude := (site.secondary stage).positive
    let ds : Pos := ⟨s,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    have band : blockExponent stage = blockExponent stage ∨
        blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
    let Q := powerGaussianFamily G (2*P.secondary.β/blockExponent stage)
      (physical_band_radius P.secondary band).1 (physical_band_radius P.secondary band).2.1
    have radius : Q.radius (pick a).1 ds = secondaryAmplitude site.amplitude^P.secondary.β :=
      ((physical_band_radius P.secondary band).2.2 _ hp).1
    intro y hy k
    have live : y ∈ primaryCutoffBody (fun v => χ (Q.radius (pick a).1 ds • v)) (center a) ds :=
      (tracked receipt).2.2 hy
    rw [radius] at live
    have bound : |(y-center a) k| ≤ s*(3/secondaryAmplitude site.amplitude^P.secondary.β) :=
      primaryCutoffBody_coordinate_bound _ (center a) ds
        (scaled_primary_cutoff_radius χ (Real.rpow_pos_of_pos hp P.secondary.β) cut) y live k
    rw [delta,rad] at bound
    exact bound
  have idents (a) : (src a).center = (address a).2.1 ∧ (src a).frequency = (address a).2.2 := by
    have record := tracked (readAt a).1
    refine ⟨record.1,?_⟩
    have freq : (src a).frequency = (((E₀.gaussian F order (roomAt a)).menu (pick a).1).mark
        ((atom a).point (angle a)) (s,center a)).frequency := record.2.1
    rw [delta] at freq
    exact freq
  let t := fun a : Fin W.weight.count => (atom a).weight (angle a) *
    (((F (roomAt a).val).packet.density (pick a).1:ℝ) * max 0
      (E₀.actualStrength F order (depth-520) scalar (roomAt a) (pick a).1 s (center a)))
  have nonneg (a : Fin W.weight.count) : 0 ≤ t a :=
    mul_nonneg ((atom a).positive (angle a)).le (mul_nonneg
      ((F (roomAt a).val).packet.density (pick a).1).property (le_max_left _ _))
  let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β)) * Real.sqrt (t a)
  have re (a : Fin W.weight.count) :
      W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal := by
    let i := roomAt a
    let j := angle a
    exact (read i (l a) j).2.1
  have im (a : Fin W.weight.count) :
      W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag := by
    let i := roomAt a
    let j := angle a
    exact (read i (l a) j).2.2.1
  have perNode (a : Fin W.weight.count) :
      ∃ raw : SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
      (raw.profile:ℝ) ≤ shape ∧ ‖raw.frequency‖ ≤ value := by
    obtain ⟨_,_,_,_,_,_,_,_,⟨data,_,profile,freq⟩,_⟩ := readAt a
    exact ⟨data,profile,freq⟩
  choose data fee using perNode
  refine ⟨prim,?_,src,t,widths,located,idents,nonneg,re,im,data,fee,?_⟩
  · intro band₀ frozen₀ budget₀ radius J fees mass sheet lawBound sheetsBound prices bound
    let bill := fun (i : ↥E₀.labels) l j => (atoms i l).weight j * factor i l * budget₀
    have paidWidth (i : ↥E₀.labels) l j : ForcingJet H₀ ⟨s,sp⟩ univ univ
        (gain i l j) (bill i l j) := broad i l j
    have massWidth (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) :
        ∑ j, bill i l j ≤ (E₀.gaussian F order i).law₀.real univ * factor i l * budget₀ := by
      apply le_of_eq
      dsimp only [bill]
      rw [← Finset.sum_mul,← Finset.sum_mul,(atoms i l).mass]
    have jacNN : 0 ≤ jac := Real.rpow_nonneg site.positive.le _
    have budgetNN : 0 ≤ budget₀ := mul_nonneg (sq_nonneg _)
      (registered_roll_gram_cost_nonneg H₀ V₁ (registeredRollProfilePrice n H₀ V₁))
    have cellPrice (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) :
        ∑ j, bill i l j ≤ jac * (radius:ℝ)^2 * budget₀ := by
      let a := (loc i l).1
      have hs := registered_placed_strength F E₀ i order (depth-520) J scalar a
        ⟨s,sp⟩ w within (node i l) (hz i l) fees (prices i a)
      have area := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) bound 2
      rw [mul_pow,Real.sq_sqrt mass.property,
        Real.sq_sqrt (mul_nonneg sheet.property ((le_max_left _ _).trans hs))] at area
      refine (massWidth i l).trans (mul_le_mul_of_nonneg_right ?_ budgetNN)
      dsimp only [factor]
      rw [mul_left_comm _ jac]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ area) jacNN
      exact mul_le_mul (lawBound i)
        (mul_le_mul (sheetsBound i a) hs (le_max_left _ _) sheet.property)
        (mul_nonneg ((F i.val).packet.density a).property (le_max_left _ _)) mass.property
    have smallρ : site.amplitude^P.β ≤ 1 :=
      Real.rpow_le_one site.positive.le site.small P.beta_pos.le
    refine E₀.registered_joint_start F order step atoms frozen prim H₀ ⟨s,sp⟩
      ((sheets:ℝ) * 11^n * radius^2 * budget₀) (by positivity) gain bill heldBoth
      terms paidWidth ?_
    intro i y live active
    refine E₀.registered_joint_live_flat F i step ⟨site.amplitude,site.positive⟩ P.β
      (s:=s) (radius:=radius) (sheets:=sheets) (angles:=fun l => (atoms i l).count)
      (counts i.val) budgetNN y live (bill i) smallρ rfl ?_ (fun l _ => cellPrice i l)
    intro l hl k
    obtain ⟨j,hj⟩ := active l hl
    exact (reach i l j y hj k).trans_eq (mul_comm s 4)
  intro radius freq quoted err A₀ move₀ last₀ J fees mass sheet lawBound sheetsBound prices bound profile frequency
  have atomic (a : Fin W.weight.count) : t a ≤ (Real.sqrt mass *
      Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees))^2 :=
    E₀.charged_grid_atomic_intensity_le F order (depth-520) J scalar (roomAt a)
      (pick a).1 ⟨s,sp⟩ w within (center a) (hc a) fees (prices _ _) mass sheet
      (lawBound _) (sheetsBound _ _) (atom a) (angle a)
  refine ⟨atomic,?_⟩
  have intensity (a : Fin W.weight.count) : t a ≤ (radius:ℝ)^2 :=
    (atomic a).trans (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) bound 2)
  let ε := site.amplitude^(2:ℝ)*(err:ℝ)
  by_cases failure : ∃ a, RegisteredJointExcess (src a) m δ cap₀ ε
  · obtain ⟨a,bad⟩ := failure
    refine Or.inr ⟨a,bad,?_⟩
    let i := roomAt a
    let A := src a
    obtain ⟨receipt,_,_,_,_,home,wide,support,_⟩ := readAt a
    have atOwner : A.source = owner i.val := home
    have align : A.chart = exit.chart (owner i.val) := congrArg exit.chart atOwner
    have observedBody : A.body ⊆ site.obs A.source := by
      intro y hy
      have hb : A.chart.symm y ∈ tsupport (E₀.amplitude F i) := support ⟨y,hy,rfl⟩
      rw [((E₀.amplitude_data F).1 i).2.2.1] at hb
      have mem := (E₀.subordinate i hb).2
      change exit.chart (owner i.val) (A.chart.symm y) ∈ Metric.ball (F i.val).center
        (E₀.width i.val/2) at mem
      rw [← align,A.chart.right_inv (A.target hy)] at mem
      have active : y ∈ (F i.val).active := ((E₀.buffer i.val).2
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball
          (half_le_self (E₀.buffer i.val).1.le) mem))).1
      rw [atOwner]
      exact seen i.val active
    have direct := RegisteredFailedStage.radial_projection_full failed smooth hμ hμ₁ P geometry
      phase₀ wave₀ exp source T A wide observedBody (data a) shape value (fee a).1 (fee a).2
    have zero : ∀ u v : X, ForcingJet 1 δ A.chart.target {A.center}
        (A.spatialSite.sourceProjection exit.reference exit.σ u v) 0 := by
      obtain ⟨_,_,base,_,_,_,_,_,_,_,_,_,core⟩ := receipt
      rw [show A.center = center a from base]
      exact core δ
    exact registered_projection_witness A (m:=m) (J:=m+(depth-520+1)) (by omega) δ
      (mul_nonneg (Real.rpow_nonneg site.positive.le _) err.property) direct zero bad
  left
  have spc : (step:ℝ) = Real.sqrt exit.δ*exit.amplitude^P.β :=
    congrArg (fun x : ℝ => Real.sqrt x*site.amplitude^P.β) (site.fourthExit_width P rfl).1
  have capProfile : ∀ a, (data a).profile ≤ quoted := fun a => by
    exact_mod_cast (show ((data a).profile:ℝ) ≤ (quoted:ℝ) from (fee a).1.trans profile)
  have capFrequency := fun a => (fee a).2.trans frequency
  have projection : ∀ a, ∀ x ∈ (src a).body, ∀ u₀ v₀ : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      ForcingJet m δ O {x} ((src a).spatialSite.sourceProjection site.reference site.σ u₀ v₀)
        (site.amplitude^(2:ℝ)*((err:ℝ)*‖u₀‖*‖v₀‖)) := by
    intro a x hx u₀ v₀
    obtain ⟨receipt,_,_,_,_,_,_,_,_,_,field⟩ := readAt a
    obtain ⟨_,_,base,_,_,_,_,_,_,_,_,_,core⟩ := receipt
    have central : ∀ u v : X, ForcingJet 1 δ (src a).chart.target {(src a).center}
        ((src a).spatialSite.sourceProjection exit.reference exit.σ u v) 0 := by
      rw [show (src a).center = center a from base]
      exact core δ
    have capAt : ∀ y ∈ (src a).body, ∀ u v : X, ForcingJet m δ (src a).chart.target {y}
        ((src a).spatialSite.sourceProjection exit.reference exit.σ u v)
        (min cap₀ ((max (dist y (src a).center) (δ:ℝ))^2 *
          registeredJointCurvature (src a) m δ) * (‖u‖*‖v‖)) := by
      rw [show (src a).center = center a from base]
      exact field
    have εp : 0 ≤ ε := mul_nonneg (Real.rpow_nonneg site.positive.le _) err.property
    have localPrice := registered_joint_test (src a) m δ cap₀ ε εp central capAt
      (fun bad => failure ⟨a,bad⟩) x hx u₀ v₀
    refine ⟨(src a).chart.target,(src a).chart.open_target,(src a).target hx,?_⟩

    exact localPrice.increase (by unfold ε; exact le_of_eq (by ring))
  constructor
  · exact E₀.registered_secondary_exit_at_square F P sheets slots order w bumps
      (fun i => counts i.val) step spc atoms (fun _ _ => le_rfl) prim m depth radius
      freq quoted err src t widths located intensity data capProfile capFrequency projection re im move₀ last₀
  intro grid index key gain nn fresh W₁ t₁ ρ₁
  let enum := (Fintype.equivFin index).symm
  have moved (a : Fin W.weight.count) :
      W₁.weight.realField a = Real.sqrt (gain (key a)) • W.weight.realField a ∧
      W₁.weight.imagField a = Real.sqrt (gain (key a)) • W.weight.imagField a :=
    registered_joint_weight_positions (atoms (key a).1 (key a).2)
      (prim (key a).1 (key a).2) (enum a).2.2 (gain (key a))
  have scale (a : Fin W.weight.count) : Real.sqrt (gain (key a)) * ρ a = ρ₁ a := by
    dsimp only [ρ,ρ₁,t₁]
    rw [Real.sqrt_mul (nn (key a)),mul_left_comm (Real.sqrt (gain (key a)))]
  have re₁ (a : Fin W.weight.count) :
      W₁.weight.realField a = ρ₁ a • (src a).onManifold (src a).nativeReal := by
    rw [(moved a).1,re a,smul_smul,scale a]
  have im₁ (a : Fin W.weight.count) :
      W₁.weight.imagField a = ρ₁ a • (src a).onManifold (src a).nativeImag := by
    rw [(moved a).2,im a,smul_smul,scale a]
  refine ⟨re₁,im₁,?_⟩
  intro charge
  refine E₀.registered_secondary_exit_at_square F P sheets slots order w bumps
    (fun i => counts i.val) step spc atoms (fun _ _ => le_rfl) fresh m depth radius
    freq quoted err src t₁ widths located ?_ data capProfile capFrequency projection re₁ im₁ move₀ last₀
  rcases charge with exactCaps | ⟨upper,paid₂⟩
  · exact exactCaps
  intro a
  exact registered_joint_weight_intensity (nn (key a)) (upper (key a))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (atomic a) paid₂

#print axioms RegisteredFailedStage.radial_roll_grid_quote_on_flight

/-- The original purchase at the exact coarse square root width. -/
theorem RegisteredFailedStage.radial_roll_grid_quote_intensity
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (sheets slots : ℕ)
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let site := roomSite
    ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x,
    (∀ x, (R x).packet.count ≤ sheets) →
    (∀ x, (R x).active ⊆ site.obs (owner x)) →
    (∀ x, Metric.closedBall (R x).center (2*(R x).radius) ⊆
      CenteredGaussianMenu.sourceInterior site (owner x)) →
    ∀ rate value : ℝ, ∀ positive : 0 < rate,
    (∀ x, (R x).ground.cut = physicalGroundCutoff n ∧ (R x).packet.PolynomialGaussianBounds r rate value) →
    ∀ (T : SymmetricTensorSection (I:=IM) (M:=M))
      (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target),
    let w : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    let exit : Site := {(site.fourthExit stage) with demand := T}
    ∀ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) → E₀.PhysicalBumps F w →
    let s := Real.sqrt (secondaryAmplitude site.amplitude ^ blockExponent stage)
    let step : Pos := ⟨s*site.amplitude^P.β,mul_pos (Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos site.positive (4097/4096:ℝ)) _)) (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ (order deg : ℕ) (scalar : ℝ) (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1)
      (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
        RadialFixedMomentPacket (arity i) deg slots),
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    let d : Pos := ⟨Real.sqrt exit.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos exit.positive _)⟩
    let H₀ := quarticFeedbackOrder m depth
    let δ : Pos := ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩
    let tariff := fun N : ℕ => (2:ℝ)^(N+1)*materialNativeAmplitudePrice exit.atlas
      ⟨exit.window,exit.closed,exit.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let V₁ := max 1 (max value (max (weightL/α) (max (tariff H₀) (tariff (H₀+1)))))
    let repair := registeredRollReceiptPrice n H₀ V₁
    let shape := tariff H₀ + repair*((1+value)*tariff (H₀+1)*weightL/α)
    let cap₀ := registeredKPrice (max m 2) shape value (max 1 weightL) μ
    ∃ prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      GlobalSamplingPrimary ((F i.val).packet.commonBody) n M,
    (let band : blockExponent stage = blockExponent stage ∨
         blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
     let frozen := fun i : ↥E₀.labels =>
       E₀.chargedGridPrimary F order (depth-520) scalar P.secondary band i s step
     let budget := s^2 * registeredRollGramCost H₀ V₁ (registeredRollProfilePrice n H₀ V₁)
     ∀ (radius : ℝ) (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
     (∀ i : ↥E₀.labels, (E₀.gaussian F order i).law₀.real univ ≤ (mass:ℝ)) →
     (∀ (i : ↥E₀.labels) j, ((F i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
     (∀ (i : ↥E₀.labels) j k, k ≤ depth-520 →
       WeightedJetBound (J-k) w (E₀.equation F i).domain (fun z => (w:ℝ)^k •
         (E₀.sharedTargets F order scalar k).densityRead F E₀ order k scalar i j z) (fees k).2) →
     Real.sqrt mass * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees) ≤ (radius:ℝ) →
     E₀.RegisteredJointStart F order step atoms frozen prim H₀
       ⟨s,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (site.secondary stage).positive _)⟩
       ((sheets:ℝ) * 11^n * radius^2 * budget)) ∧
    let W := secondarySiteLatticeWeight atoms prim (fun _ => exit.δ)
    let roomAt := E₀.chargedGridRoom F order step atoms
    let address := E₀.chargedGridPhaseData F order step d atoms
    ∃ (src : Fin W.weight.count → FixedGaussianMaterial exit) (t : Fin W.weight.count → ℝ),
    (∀ a, (src a).width = d) ∧
    (∀ a, (src a).source = (address a).1 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
      ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) ∧
    (∀ a, (src a).center = (address a).2.1 ∧ (src a).frequency = (address a).2.2) ∧
    (∀ a, 0 ≤ t a) ∧
    let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (t a)
    (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) ∧
    (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) ∧
    ∃ raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
    (∀ a, ((raw a).profile:ℝ) ≤ shape ∧ ‖(raw a).frequency‖ ≤ value) ∧
    ∀ (radius freq quoted err : ℝ≥0),
    let A₀ := spatialPrimaryTotalPrice n (registeredReturnCount n M L sheets*slots) 1 2 radius
    A₀*(packetTransitionPrice (site.transition H₀) H₀*spatialPrimaryNativePrice H₀ freq quoted)*
      site.amplitude^(3/160:ℝ) ≤ 11 →
    A₀*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*err)*
      site.amplitude^(3/160:ℝ) ≤ 11 →
    ∀ (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
    (∀ i : ↥E₀.labels, (E₀.gaussian F order i).law₀.real univ ≤ (mass:ℝ)) →
    (∀ (i : ↥E₀.labels) j, ((F i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
    (∀ (i : ↥E₀.labels) j k, k ≤ depth-520 →
      WeightedJetBound (J-k) w (E₀.equation F i).domain (fun z => (w:ℝ)^k •
        (E₀.sharedTargets F order scalar k).densityRead F E₀ order k scalar i j z) (fees k).2) →
    Real.sqrt mass * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees) ≤ (radius:ℝ) →
    shape ≤ (quoted:ℝ) → value ≤ (freq:ℝ) →
    (∀ a, t a ≤ (Real.sqrt mass *
      Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees))^2) ∧
    (((W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
        ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
          site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
            (site.fourthExit stage).δ 11 11)) ∧
      let grid := Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step))
      let index := Σ j : grid, Fin 1 × Fin (atoms j.1 j.2).count
      let key := fun a : Fin W.weight.count => ((Fintype.equivFin index).symm a).1
      ∀ (gain : grid → ℝ), (∀ j, 0 ≤ gain j) →
      let fresh := fun i l => (prim i l).reweight (fun _ => gain ⟨i,l⟩)
      let W₁ := secondarySiteLatticeWeight atoms fresh (fun _ => exit.δ)
      let t₁ := fun a => gain (key a) * t a
      let ρ₁ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β)) * Real.sqrt (t₁ a)
      (∀ a, W₁.weight.realField a = ρ₁ a • (src a).onManifold (src a).nativeReal) ∧
      (∀ a, W₁.weight.imagField a = ρ₁ a • (src a).onManifold (src a).nativeImag) ∧
      (((∀ a, t₁ a ≤ (radius:ℝ)^2) ∨
          ((∀ j, gain j ≤ 2) ∧ Real.sqrt 2 * (Real.sqrt mass *
            Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees)) ≤ (radius:ℝ))) →
        W₁.weight.mean = 0 ∧ W₁.label = secondaryRegisterLabel ∧
        ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W₁.weight
          site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
            (site.fourthExit stage).δ 11 11))) ∨
    ∃ a, RegisteredJointExcess (src a) m δ cap₀
      (site.amplitude^(2:ℝ)*(err:ℝ)) ∧
      RegisteredProjectionWitness (src a) (registeredProjectionLevel m (m+(depth-520+1))
        (registeredKPrice (m+(depth-520+1)) shape value (max 1 weightL) μ)
        (site.amplitude^(2:ℝ)*(err:ℝ)))) := by
  intro stage m depth site R counts observed collars rate value positive rooms T reg w
  have one : (w:ℝ) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le)
  exact RegisteredFailedStage.radial_roll_grid_quote_on_flight
    (h:=h) (owner:=owner) (metric:=metric) (H:=H) (r:=r)
    failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source tensor sheets slots
    R counts observed collars rate value positive rooms T reg w le_rfl one

#print axioms RegisteredFailedStage.radial_roll_grid_quote_intensity

/-- Preserve both original alternatives on the very same selected columns. -/
theorem RegisteredFailedStage.radial_roll_grid_quote
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (sheets slots : ℕ)
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let site := roomSite
    ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x,
    (∀ x, (R x).packet.count ≤ sheets) →
    (∀ x, (R x).active ⊆ site.obs (owner x)) →
    (∀ x, Metric.closedBall (R x).center (2*(R x).radius) ⊆
      CenteredGaussianMenu.sourceInterior site (owner x)) →
    ∀ rate value : ℝ, ∀ positive : 0 < rate,
    (∀ x, (R x).ground.cut = physicalGroundCutoff n ∧ (R x).packet.PolynomialGaussianBounds r rate value) →
    ∀ (T : SymmetricTensorSection (I:=IM) (M:=M))
      (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target),
    let w : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    let exit : Site := {(site.fourthExit stage) with demand := T}
    ∀ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) → E₀.PhysicalBumps F w →
    let s := Real.sqrt (secondaryAmplitude site.amplitude ^ blockExponent stage)
    let step : Pos := ⟨s*site.amplitude^P.β,mul_pos (Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos site.positive (4097/4096:ℝ)) _)) (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ (order deg : ℕ) (scalar : ℝ) (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1)
      (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
        RadialFixedMomentPacket (arity i) deg slots),
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    let d : Pos := ⟨Real.sqrt exit.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos exit.positive _)⟩
    let H₀ := quarticFeedbackOrder m depth
    let δ : Pos := ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩
    let tariff := fun N : ℕ => (2:ℝ)^(N+1)*materialNativeAmplitudePrice exit.atlas
      ⟨exit.window,exit.closed,exit.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let V₁ := max 1 (max value (max (weightL/α) (max (tariff H₀) (tariff (H₀+1)))))
    let repair := registeredRollReceiptPrice n H₀ V₁
    let shape := tariff H₀ + repair*((1+value)*tariff (H₀+1)*weightL/α)
    let cap₀ := registeredKPrice (max m 2) shape value (max 1 weightL) μ
    ∃ prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      GlobalSamplingPrimary ((F i.val).packet.commonBody) n M,
    (let band : blockExponent stage = blockExponent stage ∨
         blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
     let frozen := fun i : ↥E₀.labels =>
       E₀.chargedGridPrimary F order (depth-520) scalar P.secondary band i s step
     let budget := s^2 * registeredRollGramCost H₀ V₁ (registeredRollProfilePrice n H₀ V₁)
     ∀ (radius : ℝ) (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
     (∀ i : ↥E₀.labels, (E₀.gaussian F order i).law₀.real univ ≤ (mass:ℝ)) →
     (∀ (i : ↥E₀.labels) j, ((F i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
     (∀ (i : ↥E₀.labels) j k, k ≤ depth-520 →
       WeightedJetBound (J-k) w (E₀.equation F i).domain (fun z => (w:ℝ)^k •
         (E₀.sharedTargets F order scalar k).densityRead F E₀ order k scalar i j z) (fees k).2) →
     Real.sqrt mass * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees) ≤ (radius:ℝ) →
     E₀.RegisteredJointStart F order step atoms frozen prim H₀
       ⟨s,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (site.secondary stage).positive _)⟩
       ((sheets:ℝ) * 11^n * radius^2 * budget)) ∧
    let W := secondarySiteLatticeWeight atoms prim (fun _ => exit.δ)
    let roomAt := E₀.chargedGridRoom F order step atoms
    let address := E₀.chargedGridPhaseData F order step d atoms
    ∃ (src : Fin W.weight.count → FixedGaussianMaterial exit) (t : Fin W.weight.count → ℝ),
    (∀ a, (src a).width = d) ∧
    (∀ a, (src a).source = (address a).1 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
      ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) ∧
    (∀ a, (src a).center = (address a).2.1 ∧ (src a).frequency = (address a).2.2) ∧
    (∀ a, 0 ≤ t a) ∧
    let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (t a)
    (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) ∧
    (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) ∧
    ∃ raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
    (∀ a, ((raw a).profile:ℝ) ≤ shape ∧ ‖(raw a).frequency‖ ≤ value) ∧
    ∀ (radius freq quoted err : ℝ≥0),
    let A₀ := spatialPrimaryTotalPrice n (registeredReturnCount n M L sheets*slots) 1 2 radius
    A₀*(packetTransitionPrice (site.transition H₀) H₀*spatialPrimaryNativePrice H₀ freq quoted)*
      site.amplitude^(3/160:ℝ) ≤ 11 →
    A₀*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*err)*
      site.amplitude^(3/160:ℝ) ≤ 11 →
    ∀ (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
    (∀ i : ↥E₀.labels, (E₀.gaussian F order i).law₀.real univ ≤ (mass:ℝ)) →
    (∀ (i : ↥E₀.labels) j, ((F i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
    (∀ (i : ↥E₀.labels) j k, k ≤ depth-520 →
      WeightedJetBound (J-k) w (E₀.equation F i).domain (fun z => (w:ℝ)^k •
        (E₀.sharedTargets F order scalar k).densityRead F E₀ order k scalar i j z) (fees k).2) →
    Real.sqrt mass * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees) ≤ (radius:ℝ) →
    shape ≤ (quoted:ℝ) → value ≤ (freq:ℝ) →
    ((W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
        ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
          site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
            (site.fourthExit stage).δ 11 11)) ∧
      let grid := Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step))
      let index := Σ j : grid, Fin 1 × Fin (atoms j.1 j.2).count
      let key := fun a : Fin W.weight.count => ((Fintype.equivFin index).symm a).1
      ∀ (gain : grid → ℝ), (∀ j, 0 ≤ gain j) →
      let fresh := fun i l => (prim i l).reweight (fun _ => gain ⟨i,l⟩)
      let W₁ := secondarySiteLatticeWeight atoms fresh (fun _ => exit.δ)
      let t₁ := fun a => gain (key a) * t a
      let ρ₁ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β)) * Real.sqrt (t₁ a)
      (∀ a, W₁.weight.realField a = ρ₁ a • (src a).onManifold (src a).nativeReal) ∧
      (∀ a, W₁.weight.imagField a = ρ₁ a • (src a).onManifold (src a).nativeImag) ∧
      (((∀ a, t₁ a ≤ (radius:ℝ)^2) ∨
          ((∀ j, gain j ≤ 2) ∧ Real.sqrt 2 * (Real.sqrt mass *
            Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees)) ≤ (radius:ℝ))) →
        W₁.weight.mean = 0 ∧ W₁.label = secondaryRegisterLabel ∧
        ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W₁.weight
          site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
            (site.fourthExit stage).δ 11 11))) ∨
    ∃ a, RegisteredJointExcess (src a) m δ cap₀
      (site.amplitude^(2:ℝ)*(err:ℝ)) ∧
      RegisteredProjectionWitness (src a) (registeredProjectionLevel m (m+(depth-520+1))
        (registeredKPrice (m+(depth-520+1)) shape value (max 1 weightL) μ)
        (site.amplitude^(2:ℝ)*(err:ℝ))) := by
  intro stage m depth site R counts observed collars rate value positive rooms T reg w fit F exit
    E₀ kept bumps s step order deg scalar arity layout packets atoms d H₀ δ tariff V₁ repair shape cap₀
  obtain ⟨prim,start,src,t,widths,located,idents,tnn,re,im,data,fee,buy⟩ :=
    RegisteredFailedStage.radial_roll_grid_quote_intensity
      (h:=h) (owner:=owner) (metric:=metric) (H:=H) (r:=r)
      failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source tensor sheets slots
      R counts observed collars rate value positive rooms T reg fit E₀ kept bumps
      order deg scalar arity layout packets
  refine ⟨prim,start,src,t,widths,located,idents,tnn,re,im,data,fee,?_⟩
  intro radius freq quoted err A₀ move₀ last₀ J fees mass sheet lawBound sheetsBound prices bound profile frequency
  exact (buy radius freq quoted err move₀ last₀ J fees mass sheet lawBound sheetsBound prices
    bound profile frequency).2

#print axioms RegisteredFailedStage.radial_roll_grid_quote

end SupportPrice

end QuarterGauge

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
