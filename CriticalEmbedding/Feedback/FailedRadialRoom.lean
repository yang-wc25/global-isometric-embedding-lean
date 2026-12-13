import CriticalEmbedding.Feedback.ForwardGrid
import CriticalEmbedding.Feedback.ReturnGeometry
import CriticalEmbedding.Feedback.ShortFeedback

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

/-- Recover the width and both support conditions at the actual failed
state, using the original cutoff purchase and the measured flight. -/
theorem RegisteredFailedStage.radial_room_geometry
    (chart : L → M)
    (charted : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (cover : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i))
    (flight : RegisteredFlightGain P failed.state.amplitude) :
    let k := failed.stage
    let site := roomSite
    let t := (1+32:ℝ)*failed.state.amplitude^(blockExponent k/2-P.β-(blockExponent k/640-P.β))
    site.exponent = blockExponent k + 2*P.β ∧
    (∀ i, site.obs i ⊆ CenteredGaussianMenu.sourceInterior site i) ∧
    (∀ i, tsupport (site.atlas.part i) ⊆ site.window i) ∧
    0 < t/128 ∧ Real.sqrt (site.amplitude^blockExponent k) ≤ t/128 ∧
    Real.sqrt (site.fourthExit k).δ ≤ Real.sqrt site.δ ∧
    Real.sqrt site.δ ≤ t/128 ∧
    ∀ x : ℝ, x = t/4 → 32*Real.sqrt (site.amplitude^blockExponent k) ≤ x := by
  intro k site t
  have positive : 0 < t/128 := by
    unfold t
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos failed.state.positive _)) (by norm_num)
  have fine : site.exponent = blockExponent k + 2*P.β := rfl
  obtain ⟨_,coarse,precise,_⟩ := registered_flight_grid_gain P site fine ⟨t/128,positive⟩ rfl flight
  refine ⟨fine,observed_inside_physical_source site chart charted cover,
    fun i => (registered_part_carried atlas chart charted i).trans ((cover i).trans interior_subset),
    positive,coarse,
    Real.sqrt_le_sqrt (site.fourthExit_width P fine).2,precise,?_⟩
  intro x hx
  change Real.sqrt (site.amplitude^blockExponent k) ≤ t/128 at coarse
  linarith only [coarse,hx]

#print axioms RegisteredFailedStage.radial_room_geometry

/-- The same installation used by the failed state gives the normalized
first jet on its original observation set, also after changing the demand
or passing to the fourth width. -/
theorem RegisteredFailedStage.radial_slow_floor_with_prices
    {weightL α : ℝ} {orderCap : ℕ} {aux : ℕ → TransferBlock}
    (source : PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
      failed.stage orderCap failed.state) :
    let site := roomSite
    ∀ i z, z ∈ site.obs i →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘ ((site.chart i).symm : X → M)) z ∈
        Installation.FirstJetClass.firstJets weightL α := by
  intro site i z hz
  let F := site.reference
  let G := F ∘ ((site.chart i).symm : X → M)
  let R := (e:ℝ)⁻¹ • G
  let centered := nativePosition (F ∘ ((atlas.chart i).symm : X → M)) (centers i) e
  have ht : fderiv ℝ centered z ∈ Installation.FirstJetClass.firstJets weightL α :=
    ((source.native_source small).2.2 i z hz).1
  have reg : ContDiffAt ℝ ∞ R z :=
    nativeReferenceMap_smooth atlas centers e F site.smooth i z hz
  have diff := reg.differentiableAt (by simp)
  let k := (e:ℝ)⁻¹ • F ((atlas.chart i).symm (centers i))
  have sub : centered = R - fun _ => k := by
    funext y
    change (e:ℝ)⁻¹ • (F ((atlas.chart i).symm (centers i+(e:ℝ) • y)) -
      F ((atlas.chart i).symm (centers i))) = (e:ℝ)⁻¹ •
      F ((atlas.chart i).symm (centers i+(e:ℝ) • y)) - (e:ℝ)⁻¹ • F ((atlas.chart i).symm (centers i))
    rw [smul_sub]
  have eq : fderiv ℝ centered z = fderiv ℝ R z := by
    rw [sub]
    exact (diff.hasFDerivAt.sub_const k).fderiv
  have back : G = (e:ℝ) • R := (smul_inv_smul₀ e.property.ne' G).symm
  have du : fderiv ℝ G z = (e:ℝ) • fderiv ℝ R z := by
    rw [back]
    exact (diff.hasFDerivAt.const_smul (e:ℝ)).fderiv
  change (e:ℝ)⁻¹ • fderiv ℝ G z ∈ _
  rw [du,smul_smul,inv_mul_cancel₀ e.property.ne',one_smul,←eq]
  exact ht

theorem RegisteredFailedStage.radial_slow_floor_at_order
    {weightL α : ℝ} {orderCap : ℕ}
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage orderCap failed.state) :
    let site := roomSite
    ∀ i z, z ∈ site.obs i →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘ ((site.chart i).symm : X → M)) z ∈
        Installation.FirstJetClass.firstJets weightL α := by
  exact RegisteredFailedStage.radial_slow_floor_with_prices (aux:=chosen.block) failed smooth hμ hμ₁ P geometry phase₀ wave₀ source

theorem RegisteredFailedStage.radial_slow_floor
    {weightL α : ℝ}
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state) :
    let site := roomSite
    ∀ i z, z ∈ site.obs i →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘ ((site.chart i).symm : X → M)) z ∈
        Installation.FirstJetClass.firstJets weightL α := by
  exact RegisteredFailedStage.radial_slow_floor_at_order failed smooth hμ hμ₁ P geometry phase₀ wave₀ source

#print axioms RegisteredFailedStage.radial_slow_floor

private theorem radial_subcount_price {a : ℝ} (ha : 0 < a) {n x y : ℕ} (xy : x ≤ y)
    (radius : ℝ≥0) (v : ℝ)
    (paid : spatialPrimaryTotalPrice n y 1 2 radius*v*a^(3/160:ℝ) ≤ 1) :
    spatialPrimaryTotalPrice n x 1 2 radius*v*a^(3/160:ℝ) ≤ 11 := by
  have mono : spatialPrimaryTotalPrice n x 1 2 radius ≤ spatialPrimaryTotalPrice n y 1 2 radius := by
    unfold spatialPrimaryTotalPrice
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr xy) (by positivity))
        (Real.sqrt_nonneg _)) radius.property
  rcases le_total 0 v with pos | neg
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mono pos)
      (Real.rpow_nonneg ha.le _)).trans (paid.trans (by norm_num))
  · have nn : 0 ≤ spatialPrimaryTotalPrice n x 1 2 radius := by
      unfold spatialPrimaryTotalPrice
      positivity
    exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos nn neg)
      (Real.rpow_nonneg ha.le _)).trans (by norm_num)

/-- A single prepaid quote with the coarse return count pays for the
radial nodes on the shortened rooms. The changed demand has no role in
this homogeneous solve. The packet count, angular count, mesh spacing
and both finite purchase inequalities are recovered here. -/
theorem RegisteredFailedStage.radial_room_secondary
    {q : ℕ} {Idx V : Type*} [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ V)
    (C sheets slots : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (reply : RegisteredPhysicalQuote) (B K u : ℝ)
    {spatialLoss : ℕ}
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let count := registeredCoarseCount n C M L sheets
    let site := roomSite
    (reply.withPrimaryCount count slots).PaidFailure (q:=q) tensor dual basis geometry stage m
      count slots det dv power P B K u chosen centers e small g Fout smooth μ hμ hμ₁ failed.state spatialLoss →
    ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x,
    (∀ x, (R x).packet.count ≤ sheets) →
    ∀ (T : SymmetricTensorSection (I:=IM) (M:=M))
      (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target),
    let w : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    let exit : Site := {(site.fourthExit stage) with demand := T}
    ∀ E₀ : ReachedGaussianPartition F, E₀.PhysicalBumps F w →
    let s := Real.sqrt (secondaryAmplitude site.amplitude ^ blockExponent stage)
    let step : Pos := ⟨s*site.amplitude^P.β,mul_pos (Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos site.positive (4097/4096:ℝ)) _)) (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ (order deg : ℕ) (scalar : ℝ) (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1)
      (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
        RadialFixedMomentPacket (arity i) deg slots),
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order (depth-520) scalar P.secondary
      (x:=blockExponent stage) (Or.inl rfl) i s step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    let d : Pos := ⟨Real.sqrt exit.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos exit.positive _)⟩
    let W := secondarySiteLatticeWeight atoms prim (fun _ => exit.δ)
    let roomAt := E₀.chargedGridRoom F order step atoms
    let address := E₀.chargedGridPhaseData F order step d atoms
    let H₀ := quarticFeedbackOrder m depth
    let radius := reply.mass*reply.intensity
    ∀ (src : Fin W.weight.count → FixedGaussianMaterial exit) (t : Fin W.weight.count → ℝ),
      (∀ a, (src a).width = d) →
      (∀ a, (src a).source = (address a).1 ∧
        (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
        ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) →
      (∀ a, t a ≤ (radius:ℝ)^2) →
      ∀ raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
      (∀ a, (raw a).profile ≤ reply.shape) → (∀ a, ‖(raw a).frequency‖ ≤ reply.frequency) →
      (∀ a, ∀ x ∈ (src a).body, ∀ u v : X,
        ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet m ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩ O {x}
            ((src a).spatialSite.sourceProjection site.reference site.σ u v)
            ((site.amplitude^(2:ℝ))*((reply.error:ℝ)*‖u‖*‖v‖))) →
      let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (t a)
      (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) →
      (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) →
      W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
        site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
          (site.fourthExit stage).δ 11 11) := by
  intro stage m depth count site paid R counts T reg w fit F exit E₀ bumps s step order deg scalar arity
    layout packets prim atoms d W roomAt address H₀ radius src t width located intensity raw profile frequency
    projection ρ re im
  have delta : secondaryAmplitude site.amplitude ^ blockExponent stage = exit.δ :=
    (site.fourthExit_width P rfl).1
  have spacing : (step:ℝ) = Real.sqrt exit.δ*exit.amplitude^P.β :=
    congrArg (fun x : ℝ => Real.sqrt x*site.amplitude^P.β) delta
  have sub : registeredReturnCount n M L sheets*slots ≤ count*slots :=
    Nat.mul_le_mul_right slots (Nat.le_add_right _ _)
  obtain ⟨_,move,last⟩ := RegisteredPhysicalQuote.PaidFailure.primary_prices (spatialLoss:=spatialLoss)
    (q:=q) tensor dual basis geometry stage m count slots det dv power P reply B K u chosen centers
    e small g Fout smooth μ hμ hμ₁ failed.state paid phase₀ wave₀
  exact E₀.registered_secondary_exit_at_square F P sheets slots order w bumps
    (fun i => counts i.val) step spacing atoms (fun _ _ => le_rfl) prim m depth radius
    reply.frequency reply.shape reply.error src t width located intensity raw profile frequency projection
    re im (radial_subcount_price site.positive sub radius _ move)
    (radial_subcount_price site.positive sub radius _ last)

#print axioms RegisteredFailedStage.radial_room_secondary

set_option maxHeartbeats 7000000 in
/-- The square projection purchase is independent of the particular
placement at an angle. Keep the packet addresses, atom counts and tariff. -/
theorem RegisteredFailedStage.radial_room_secondary_changed
    {q : ℕ} {Idx V : Type*} [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ V)
    (C sheets slots : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (reply : RegisteredPhysicalQuote) (B K u : ℝ)
    {spatialLoss : ℕ}
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let count := registeredCoarseCount n C M L sheets
    let site := roomSite
    (reply.withPrimaryCount count slots).PaidFailure (q:=q) tensor dual basis geometry stage m
      count slots det dv power P B K u chosen centers e small g Fout smooth μ hμ hμ₁ failed.state spatialLoss →
    ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x,
    (∀ x, (R x).packet.count ≤ sheets) →
    ∀ (T : SymmetricTensorSection (I:=IM) (M:=M))
      (reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target),
    let w : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    let exit : Site := {(site.fourthExit stage) with demand := T}
    ∀ E₀ : ReachedGaussianPartition F, E₀.PhysicalBumps F w →
    let s := Real.sqrt (secondaryAmplitude site.amplitude ^ blockExponent stage)
    let step : Pos := ⟨s*site.amplitude^P.β,mul_pos (Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos site.positive (4097/4096:ℝ)) _)) (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ (order deg : ℕ) (scalar : ℝ) (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1)
      (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
        RadialFixedMomentPacket (arity i) deg slots),
    ∀ prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      GlobalSamplingPrimary ((F i.val).packet.commonBody) n M,
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    let d : Pos := ⟨Real.sqrt exit.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos exit.positive _)⟩
    let W := secondarySiteLatticeWeight atoms prim (fun _ => exit.δ)
    let roomAt := E₀.chargedGridRoom F order step atoms
    let address := E₀.chargedGridPhaseData F order step d atoms
    let H₀ := quarticFeedbackOrder m depth
    let radius := reply.mass*reply.intensity
    ∀ (src : Fin W.weight.count → FixedGaussianMaterial exit) (t : Fin W.weight.count → ℝ),
      (∀ a, (src a).width = d) →
      (∀ a, (src a).source = (address a).1 ∧
        (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
        ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) →
      (∀ a, t a ≤ (radius:ℝ)^2) →
      ∀ raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
      (∀ a, (raw a).profile ≤ reply.shape) → (∀ a, ‖(raw a).frequency‖ ≤ reply.frequency) →
      (∀ a, ∀ x ∈ (src a).body, ∀ u v : X,
        ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet m ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩ O {x}
            ((src a).spatialSite.sourceProjection site.reference site.σ u v)
            ((site.amplitude^(2:ℝ))*((reply.error:ℝ)*‖u‖*‖v‖))) →
      let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (t a)
      (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) →
      (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) →
      W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
        site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
          (site.fourthExit stage).δ 11 11) := by
  intro stage m depth count site paid R counts T reg w fit F exit E₀ bumps s step order deg scalar arity
    layout packets prim atoms d W roomAt address H₀ radius src t width located intensity raw profile frequency
    projection ρ re im
  have delta : secondaryAmplitude site.amplitude ^ blockExponent stage = exit.δ :=
    (site.fourthExit_width P rfl).1
  have spacing : (step:ℝ) = Real.sqrt exit.δ*exit.amplitude^P.β :=
    congrArg (fun x : ℝ => Real.sqrt x*site.amplitude^P.β) delta
  have sub : registeredReturnCount n M L sheets*slots ≤ count*slots :=
    Nat.mul_le_mul_right slots (Nat.le_add_right _ _)
  obtain ⟨_,move,last⟩ := RegisteredPhysicalQuote.PaidFailure.primary_prices (spatialLoss:=spatialLoss)
    (q:=q) tensor dual basis geometry stage m count slots det dv power P reply B K u chosen centers
    e small g Fout smooth μ hμ hμ₁ failed.state paid phase₀ wave₀
  exact E₀.registered_secondary_exit_at_square F P sheets slots order w bumps
    (fun i => counts i.val) step spacing atoms (fun _ _ => le_rfl) prim m depth radius
    reply.frequency reply.shape reply.error src t width located intensity raw profile frequency projection
    re im (radial_subcount_price site.positive sub radius _ move)
    (radial_subcount_price site.positive sub radius _ last)

#print axioms RegisteredFailedStage.radial_room_secondary_changed

private theorem radial_taylor_shrink {b d «D» : ℝ} (hb : 0 < b) (hd : 0 < d)
    (le : d ≤ «D») {steps terms : ℕ} (order : steps+2 ≤ terms)
    (paid : («D»/b)^terms ≤ («D»/b)^steps*«D»^2) :
    (d/b)^terms ≤ (d/b)^steps*d^2 := by
  have hD := hd.trans_le le
  let r := d/«D»
  have rn : 0 ≤ r := div_nonneg hd.le hD.le
  have ro : r ≤ 1 := (div_le_one hD).2 le
  have split : r*«D» = d := div_mul_cancel₀ d hD.ne'
  have ratio : r*(«D»/b) = d/b := by rw [← mul_div_assoc,split]
  calc
    _ = r^terms*(«D»/b)^terms := by rw [← mul_pow,ratio]
    _ ≤ r^(steps+2)*((«D»/b)^steps*«D»^2) :=
      mul_le_mul (pow_le_pow_of_le_one rn ro order) paid
        (pow_nonneg (div_nonneg hD.le hb.le) _) (pow_nonneg rn _)
    _ = (r*(«D»/b))^steps*(r*«D»)^2 := by rw [pow_add,mul_pow,mul_pow]; ring
    _ = _ := by rw [ratio,split]

/-- Transfer the actual fine-band Taylor allowance to the exit width.
The divisor is the original flight radius. No third band is required
in the room purchase. -/
theorem RegisteredFailedStage.radial_room_taylor
    (flight : RegisteredFlightGain P failed.state.amplitude) :
    let k := failed.stage
    let m := (chosen.block (k+1)).grade
    let site := roomSite
    let depth := nativeGridFeedbackDepth n k
    let p := depth-520+1
    let Q := m+3*p
    let b := (1+32:ℝ)*site.amplitude^(blockExponent k/2-P.β-(blockExponent k/640-P.β))/128
    let d := Real.sqrt (site.fourthExit k).δ
    0 < b ∧ b ≤ 1 ∧ d ≤ b ∧ d^2*(d/b)^(2*p) ≤ site.amplitude^(2:ℝ) ∧
    (d/b)^(Q+1) ≤ (d/b)^(2*p)*d^2 ∧
    Q+1 ≤ quarticFeedbackOrder m depth ∧
    Q+2 ≤ quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k m)
      depth (0:Fin 2).castSucc+3 := by
  intro k m site depth p Q b d
  have bp : 0 < b := by
    unfold b
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)) (by norm_num)
  have fine : site.exponent = blockExponent k + 2*P.β := rfl
  have smaller : d ≤ Real.sqrt site.δ := Real.sqrt_le_sqrt (site.fourthExit_width P fine).2
  have positive : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)
  obtain ⟨_,_,db,gain⟩ := registered_flight_grid_gain P site fine ⟨b,bp⟩ rfl flight
  have eq : b = (1+32:ℝ)*site.amplitude^(blockExponent k/2-blockExponent k/640)/128 := by
    unfold b
    rw [show blockExponent k/2-P.β-(blockExponent k/640-P.β) =
      blockExponent k/2-blockExponent k/640 by ring]
  obtain ⟨_,_,_,_,taylor⟩ := flight.2.2 (blockExponent k+2*P.β) (Or.inr rfl)
  obtain ⟨_,order,grade,paid⟩ := taylor m
  refine ⟨bp,eq.trans_le flight.2.1,smaller.trans db,?_,?_,order,grade⟩
  · exact (mul_le_mul (pow_le_pow_left₀ positive.le smaller 2)
      (pow_le_pow_left₀ (div_nonneg positive.le bp.le)
        (div_le_div_of_nonneg_right smaller bp.le) (2*p))
      (pow_nonneg (div_nonneg positive.le bp.le) _) (sq_nonneg _)).trans gain
  · apply radial_taylor_shrink bp positive smaller (by dsimp only [Q,p]; omega)
    have delta : site.δ = site.amplitude^(blockExponent k+2*P.β) := rfl
    rw [eq,delta]
    exact paid

#print axioms RegisteredFailedStage.radial_room_taylor

theorem RegisteredFailedStage.radial_slow_limit
    {weightL α : ℝ}
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (flight : RegisteredFlightGain P failed.state.amplitude) :
    let site := roomSite
    let k := failed.stage
    let m := (chosen.block (k+1)).grade
    let p := nativeGridFeedbackDepth n k-520+1
    let Q := m+3*p
    let b := (1+32:ℝ)*site.amplitude^(blockExponent k/2-P.β-(blockExponent k/640-P.β))/128
    let δ : Pos := ⟨(site.fourthExit k).δ,Real.rpow_pos_of_pos site.positive _⟩
    let d := Real.sqrt (δ:ℝ)
    ∀ (i : L) (z : X), z ∈ site.obs i →
    let F := site.reference ∘ ((site.chart i).symm : X → M)
    let G := (e:ℝ)⁻¹ • F
    ∀ (V outer : X → Y) (right : StrongDual ℝ X) (O : Set X) (fee «D» : ℝ), 0 ≤ fee →
    (∀ u : X, μ⁻¹ * inner ℝ (((e:ℝ)⁻¹ • fderiv ℝ F z) u) (V z) = (d^2)^2 * right u) →
    ForcingJet (m+1) δ O {z} (V-outer) (μ*fee*(d^2*(d/b)^(Q+1))) →
    ForcingJet m δ O {z} (μ⁻¹ • primaryLowered G outer)
      ((δ:ℝ)*(d^2*(d/b)^(2*p))*«D») →
    ∀ u : X, |right u| ≤ (d/b)^(2*p)*(«D»+weightL*fee)*‖u‖ := by
  intro site k m p Q b δ d i z seen F G V outer right O fee «D» nn read paid low
  have dp : 0 < d := Real.sqrt_pos.mpr δ.property
  have sq : d^2 = (δ:ℝ) := Real.sq_sqrt δ.property.le
  have target : z ∈ (site.chart i).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) _ _ seen
  have atlas₁ : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have regular : ContDiffAt ℝ ∞ F z :=
    ((site.smooth ((site.chart i).symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas atlas₁ target)).contDiffAt
  have deriv : fderiv ℝ G z = (e:ℝ)⁻¹ • fderiv ℝ F z :=
    ((regular.differentiableAt (by simp)).hasFDerivAt.const_smul _).fderiv
  have cap := (RegisteredFailedStage.radial_slow_floor failed smooth hμ hμ₁ P geometry
    phase₀ wave₀ source i z seen).1
  have reserve := (RegisteredFailedStage.radial_room_taylor failed smooth hμ hμ₁ P geometry
    phase₀ wave₀ flight).2.2.2.2.1
  refine registered_paid_slow_necessary G V outer z right μ weightL fee «D» (d/b)
    ⟨d,dp⟩ δ p Q m O hμ nn ?_ ?_ reserve paid ?_
  · intro u
    rw [deriv]
    exact read u
  · rw [deriv]
    exact cap
  · change ForcingJet m δ O {z} _ (d^2*(d^2*(d/b)^(2*p))*«D»)
    rw [sq]
    rw [sq] at low
    exact low

#print axioms RegisteredFailedStage.radial_slow_limit

/-- On the very same reference used for failure, the measured Taylor
remainder and the masked outer variation suffice for the local square
budget. Both derivatives of the mask are retained. -/
theorem RegisteredFailedStage.radial_room_projection
    (flight : RegisteredFlightGain P failed.state.amplitude)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) :
    let k := failed.stage
    let m := (chosen.block (k+1)).grade
    let site := roomSite
    let exit : Site := {(site.fourthExit k) with demand := T}
    let p := nativeGridFeedbackDepth n k-520+1
    let Q := m+3*p
    let b := (1+32:ℝ)*site.amplitude^(blockExponent k/2-P.β-(blockExponent k/640-P.β))/128
    let δ : Pos := ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩
    ∀ (B : FixedGaussianMaterial exit) (a : X → ℝ) (sa : ContDiff ℝ ∞ a),
    (B.width:ℝ) = Real.sqrt exit.δ →
    ∀ (outer : X → Y) (x u v : X) (O : Set X), IsOpen O → x ∈ O → O ⊆ B.chart.target →
    ∀ (fee A H price : ℝ) (err : ℝ≥0), 0 ≤ fee → 0 ≤ H →
    let S := (B.masked a sa).spatialSite
    let d := (B.width:ℝ)
    let θ := d/b
    let ell : Pos := ⟨d^2,pow_pos B.width.property _⟩
    let gain := d^2*θ^(2*p)
    let E := fee*(d^2*θ^(Q+1))
    let G := (e:ℝ)⁻¹ • (site.reference ∘ (B.chart.symm : X → M))
    let Δ := B.spatialSite.localReal-outer
    let fee' := (2:ℝ)^(m+1)*A*fee
    price+(2*(2^(Q+1)+2^Q)+(2:ℝ)^(m+1))*H*fee' ≤ (err:ℝ) →
    ForcingJet (m+1) ell O {x} a A →
    ForcingJet (m+1) ell O {x} Δ E →
    ForcingJet (m+1) ell O {x} (primaryLowered G Δ) (μ*((2^(Q+1)+2^Q)*H*E)) →
    ForcingJet m δ O {x} (μ⁻¹ • ShapeResponse.rawHessian G) H →
    ForcingJet m δ O {x} (fun y ↦ μ⁻¹ * (a y * incrementsCoordinateMetricVariation G outer y u v +
      fderiv ℝ a y u * inner ℝ (primaryLowered G outer y) v +
      fderiv ℝ a y v * inner ℝ (primaryLowered G outer y) u)) (gain*(price*‖u‖*‖v‖)) →
    ForcingJet m δ O {x} (S.sourceProjection site.reference site.σ u v)
      ((site.amplitude^(2:ℝ))*((err:ℝ)*‖u‖*‖v‖)) := by
  intro k m site exit p Q b δ B a sa width outer x u v O op mem target fee A H price err hf hH
    S d θ ell gain E G Δ fee' budget mask pos lower hess outerPrice
  obtain ⟨bp,b1,db,discount,reserve,_⟩ :=
    RegisteredFailedStage.radial_room_taylor failed smooth hμ hμ₁ P geometry phase₀ wave₀ flight
  let buffer : Pos := ⟨b,bp⟩
  have fast : (δ:ℝ) ≤ (B.width:ℝ)^2 := by
    rw [width]
    exact (Real.sq_sqrt (Real.rpow_nonneg exit.positive.le _)).ge
  have enough : θ^(Q+1) ≤ θ^(2*p)*d^2 := by
    dsimp only [θ,d]
    rw [width]
    exact reserve
  have gainBound : gain ≤ site.amplitude^(2:ℝ) := by
    dsimp only [gain,θ,d]
    rw [width]
    exact discount
  have paid := Endpoint.charged_masked_projection_of_taylor B a sa e μ hμ rfl outer x u v m Q (2*p)
    buffer δ (width.trans_le db) b1 fast O op mem target fee A H price hf hH
    enough mask pos lower hess outerPrice
  have nn : 0 ≤ gain := mul_nonneg (sq_nonneg _)
    (pow_nonneg (div_nonneg B.width.property.le bp.le) _)
  exact paid.increase ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget (norm_nonneg u))
      (norm_nonneg v)) nn).trans
    (mul_le_mul_of_nonneg_right gainBound (by positivity)))

#print axioms RegisteredFailedStage.radial_room_projection

set_option maxHeartbeats 14000000 in
/-- Keep the fourth partition and its actual Gaussian fields. Only numerical tariff comparisons,
the shared density estimates and the local Taylor calculation are needed for the secondary price. -/
theorem RegisteredFailedStage.radial_room_sources
    (flight : RegisteredFlightGain P failed.state.amplitude)
    {q : ℕ} {Idx V : Type*} [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ V)
    (C sheets slots : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (reply : RegisteredPhysicalQuote) (B K u : ℝ)
    {spatialLoss : ℕ}
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let count := registeredCoarseCount n C M L sheets
    let site := roomSite
    (reply.withPrimaryCount count slots).PaidFailure (q:=q) tensor dual basis geometry stage m
      count slots det dv power P B K u chosen centers e small g Fout smooth μ hμ hμ₁ failed.state spatialLoss →
    ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x,
    (∀ x, (R x).packet.count ≤ sheets) →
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
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order (depth-520) scalar P.secondary
      (x:=blockExponent stage) (Or.inl rfl) i s step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    let d : Pos := ⟨Real.sqrt exit.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos exit.positive _)⟩
    let W := secondarySiteLatticeWeight atoms prim (fun _ => exit.δ)
    let roomAt := E₀.chargedGridRoom F order step atoms
    let address := E₀.chargedGridPhaseData F order step d atoms
    let H₀ := quarticFeedbackOrder m depth
    let radius := reply.mass*reply.intensity
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice exit.atlas
      ⟨exit.window,exit.closed,exit.inside⟩ (H₀+1)*((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let mask := fun i : ↥E₀.labels => materialChartPart (exit.chart (owner i.val)) (E₀.amplitude F i)
    let sm := fun i : ↥E₀.labels => ((E₀.amplitude_data F).2.2.1 i).1
    ∃ originals : Fin W.weight.count → FixedGaussianMaterial exit,
    let src := fun a => (originals a).masked (mask (roomAt a)) (sm (roomAt a))
    ∃ t : Fin W.weight.count → ℝ,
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
    (∀ a, ((raw a).profile:ℝ) = tariff ∧ ‖(raw a).frequency‖ ≤ value) ∧
    ∀ (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
    (∀ i : ↥E₀.labels, (E₀.gaussian F order i).law₀.real univ ≤ (mass:ℝ)) →
    (∀ (i : ↥E₀.labels) j, ((F i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
    (∀ (i : ↥E₀.labels) j k, k ≤ depth-520 →
      WeightedJetBound (J-k) w (E₀.equation F i).domain (fun z => (w:ℝ)^k •
        (E₀.sharedTargets F order scalar k).densityRead F E₀ order k scalar i j z) (fees k).2) →
    Real.sqrt mass * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees) ≤ (radius:ℝ) →
    tariff ≤ (reply.shape:ℝ) → value ≤ (reply.frequency:ℝ) →
    (∀ i, ∀ x ∈ (src i).body, ∀ u v : X,
      let B := originals i
      let a := mask (roomAt i)
      let p := depth-520+1
      let Q := m+3*p
      let b := (1+32:ℝ)*site.amplitude^(blockExponent stage/2-P.β-(blockExponent stage/640-P.β))/128
      let δ : Pos := ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩
      ∃ (outer : X → Y) (O : Set X), IsOpen O ∧ x ∈ O ∧ O ⊆ B.chart.target ∧
      let A := materialNativeAmplitudePrice exit.atlas ⟨exit.window,exit.closed,exit.inside⟩ (m+1)
      ∃ fee H price : ℝ, 0 ≤ fee ∧ 0 ≤ H ∧
      let d := (B.width:ℝ)
      let θ := d/b
      let ell : Pos := ⟨d^2,pow_pos B.width.property _⟩
      let gain := d^2*θ^(2*p)
      let E := fee*(d^2*θ^(Q+1))
      let G := (e:ℝ)⁻¹ • (site.reference ∘ (B.chart.symm : X → M))
      let Δ := B.spatialSite.localReal-outer
      let fee' := (2:ℝ)^(m+1)*A*fee
      price+(2*(2^(Q+1)+2^Q)+(2:ℝ)^(m+1))*H*fee' ≤ (reply.error:ℝ) ∧
      ForcingJet (m+1) ell O {x} Δ E ∧
      ForcingJet (m+1) ell O {x} (primaryLowered G Δ) (μ*((2^(Q+1)+2^Q)*H*E)) ∧
      ForcingJet m δ O {x} (μ⁻¹ • ShapeResponse.rawHessian G) H ∧
      ForcingJet m δ O {x} (fun y ↦ μ⁻¹ * (a y * incrementsCoordinateMetricVariation G outer y u v +
        fderiv ℝ a y u * inner ℝ (primaryLowered G outer y) v +
        fderiv ℝ a y v * inner ℝ (primaryLowered G outer y) u)) (gain*(price*‖u‖*‖v‖))) →
    W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
        site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
          (site.fourthExit stage).δ 11 11) := by
  intro stage m depth count site paid R counts collars rate value positive rooms T reg w fit F exit
    E₀ kept bumps s step order deg scalar arity layout packets prim atoms d W roomAt address H₀ radius
    tariff mask sm
  have one : (w:ℝ) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le)
  have smaller (z : M) : Metric.closedBall (F z).center (2*(F z).radius) ⊆
      CenteredGaussianMenu.sourceInterior exit (owner z) :=
    (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (fit z) (by norm_num : (0:ℝ) ≤ 2))).trans
      (collars z)
  have ample (z : M) : 8*(w:ℝ) ≤ (F z).radius := by
    change 8*(w:ℝ) ≤ 32*(w:ℝ)
    linarith only [w.property]
  obtain ⟨within,admitted⟩ := E₀.registered_band_from_flight F order P.secondary
    (site.secondary stage).positive (site.secondary stage).small one kept
    (fun i ↦ smaller i.val) (fun i ↦ ample i.val) (registered_fourth_flight P site.positive site.small)
  have delta : s = (d:ℝ) := congrArg Real.sqrt (site.fourthExit_width P rfl).1
  have rad := (secondaryAmplitude_angular site.positive P).1
  let jac := site.amplitude^((n:ℝ)*P.β)
  have jp : 0 < jac := Real.rpow_pos_of_pos site.positive _
  have sp : 0 < s := lt_of_lt_of_eq d.property delta.symm
  have measure : ((step:ℝ)/s)^n = jac := by
    have den : (step:ℝ)/s = site.amplitude^P.β := by
      rw [div_eq_iff sp.ne',mul_comm]
      rfl
    rw [den]
    dsimp only [jac]
    rw [mul_comm (n:ℝ),Real.rpow_mul_natCast site.positive.le]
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
  let t := fun a : Fin W.weight.count => (atom a).weight (angle a)*
    (((F (roomAt a).val).packet.density (pick a).1:ℝ)*max 0
      (E₀.actualStrength F order (depth-520) scalar (roomAt a) (pick a).1 s (center a)))
  choose originals info using fun a : Fin W.weight.count =>
    E₀.registered_source_cell F order (depth-520) H₀ scalar (roomAt a) (pick a).1
      (rooms (roomAt a).val).1 rate value positive (rooms (roomAt a).val).2 P.secondary
      (x:=blockExponent stage) (Or.inl rfl) (site.secondary stage).positive (site.secondary stage).small
      (admitted _ _) w within bumps (center a) (hc a) (((step:ℝ)/s)^n) (le_trans jp.le measure.ge)
      (atom a) (angle a)
  let src := fun a => (originals a).masked (mask (roomAt a)) (sm (roomAt a))
  have widths (a) : (src a).width = d :=
    Subtype.ext ((congrArg Subtype.val (info a).2.2.1).trans delta)
  have located (a) : (src a).source = (address a).1 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
      ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β) := by
    refine ⟨(info a).1,(info a).2.2.2.2.1,?_⟩
    intro y hy j
    have bound : |(y-center a) j| ≤ s*(3/secondaryAmplitude site.amplitude^P.secondary.β) :=
      (info a).2.2.2.2.2.1 y hy j
    rw [delta,rad] at bound
    exact bound
  have idents (a) : (src a).center = (address a).2.1 ∧ (src a).frequency = (address a).2.2 := by
    refine ⟨(info a).2.1,?_⟩
    have freq : (src a).frequency = (((E₀.gaussian F order (roomAt a)).menu (pick a).1).mark
        ((atom a).point (angle a)) (s,center a)).frequency := (info a).2.2.2.1
    rw [delta] at freq
    exact freq
  have re (a) : W.weight.realField a = (Real.sqrt jac*Real.sqrt (t a)) • (src a).onManifold (src a).nativeReal := by
    rw [← measure]
    exact (info a).2.2.2.2.2.2.1
  have im (a) : W.weight.imagField a = (Real.sqrt jac*Real.sqrt (t a)) • (src a).onManifold (src a).nativeImag := by
    rw [← measure]
    exact (info a).2.2.2.2.2.2.2.1
  choose data paidAt using fun a => (info a).2.2.2.2.2.2.2.2
  refine ⟨originals,t,widths,located,idents,?_,re,im,data,paidAt,?_⟩
  · intro a
    exact mul_nonneg ((atom a).positive (angle a)).le (mul_nonneg
      ((F (roomAt a).val).packet.density (pick a).1).property (le_max_left _ _))
  intro J fees mass sheet lawBound sheetsBound prices bound profile frequency outer
  have intensity (a) : t a ≤ (radius:ℝ)^2 := by
    have cap := E₀.charged_grid_atomic_intensity_le F order (depth-520) J scalar (roomAt a)
      (pick a).1 ⟨s,sp⟩ w within (center a) (hc a) fees (prices _ _) mass sheet
      (lawBound _) (sheetsBound _ _) (atom a) (angle a)
    exact cap.trans (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) bound 2)
  refine RegisteredFailedStage.radial_room_secondary (q:=q) (h:=h) (owner:=owner) (spatialLoss:=spatialLoss)
    (metric:=metric) (H:=H) (r:=r) failed smooth hμ hμ₁ P geometry phase₀ wave₀ tensor dual basis
    C sheets slots det dv power reply B K u paid R counts T reg fit E₀ bumps order deg scalar arity layout
    packets src t widths located intensity data (fun a => by exact_mod_cast (show ((data a).profile:ℝ) ≤ (reply.shape:ℝ) from (paidAt a).1.le.trans profile)) (fun a => (paidAt a).2.trans frequency) ?_ re im
  intro a x hx u₀ v₀
  obtain ⟨f,O,op,hit,target,fee,H₁,price,hf,hH,budget,err,low,hess,model⟩ := outer a x hx u₀ v₀
  let A := materialNativeAmplitudePrice exit.atlas ⟨exit.window,exit.closed,exit.inside⟩ (m+1)
  let ell : Pos := ⟨((originals a).width:ℝ)^2,pow_pos (originals a).width.property _⟩
  have le : (ell:ℝ) ≤ w := by
    have same : ((originals a).width:ℝ) = s := (congrArg Subtype.val (widths a)).trans delta.symm
    change ((originals a).width:ℝ)^2 ≤ (w:ℝ)
    rw [same,pow_two]
    exact (mul_le_of_le_one_right sp.le (within.trans one)).trans within
  have maskJet := E₀.charged_source_mask_jet F (roomAt a) (m+1) w ell le bumps site.smallScale O {x}
  exact ⟨O,op,hit,RegisteredFailedStage.radial_room_projection failed smooth hμ hμ₁ P geometry
    phase₀ wave₀ flight T (originals a) (mask (roomAt a)) (sm (roomAt a))
    (congrArg Subtype.val (widths a)) f x u₀ v₀ O op hit target fee A H₁ price reply.error hf hH
    budget maskJet err low hess model⟩

#print axioms RegisteredFailedStage.radial_room_sources

section RadialTaylor

theorem registered_radial_reference_jets (G : X → Y) (O : Set X) (op : IsOpen O)
    (regular : ContDiffOn ℝ ∞ G O) (x : X) (mem : x ∈ O)
    (m N : ℕ) (enough : m+1 ≤ N) (L b : ℝ) (ell : Pos)
    (small : (ell:ℝ) ≤ 1) (fits : (ell:ℝ) ≤ b)
    (low : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k G x‖ ≤ L)
    (high : ∀ k : ℕ, 3 ≤ k → k ≤ N+1 → b^(k-2)*‖iteratedFDeriv ℝ k G x‖ ≤ 1) :
    ForcingJet (m+1) ell O {x} (fderiv ℝ G) (max 1 L) ∧
    ForcingJet m ell O {x} (ShapeResponse.rawHessian G) (max 1 L) := by
  have pay (j k : ℕ) (a : 1 ≤ k) (d : k ≤ N+1) (h : k-2 ≤ j) :
      (ell:ℝ)^j*‖iteratedFDeriv ℝ k G x‖ ≤ max 1 L := by
    by_cases «near» : k ≤ 3
    · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ell.property.le small)).trans
        ((low k a «near»).trans (le_max_right _ _))
    · have upper : (ell:ℝ)^j ≤ b^(k-2) :=
        (pow_le_pow_of_le_one ell.property.le small h).trans (pow_le_pow_left₀ ell.property.le fits _)
      exact (mul_le_mul_of_nonneg_right upper (norm_nonneg _)).trans
        ((high k (by omega) d).trans (le_max_left _ _))
  have dr := regular.fderiv_of_isOpen op (m:=∞) (by simp)
  have dd := dr.fderiv_of_isOpen op (m:=∞) (by simp)
  have nn : 0 ≤ max 1 L := zero_le_one.trans (le_max_left _ _)
  constructor
  · refine ⟨dr,dr.of_le (by simp),nn,?_⟩
    intro j hj z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    rw [norm_iteratedFDeriv_fderiv]
    exact pay j (j+1) (by omega) (by omega) (by omega)
  · refine ⟨dd,dd.of_le (by simp),nn,?_⟩
    intro j hj z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    simp only [ShapeResponse.rawHessian,norm_iteratedFDeriv_fderiv]
    exact pay j (j+1+1) (by omega) (by omega) (by omega)

private theorem registered_radial_lowered {G Δ : X → Y} {O : Set X} (op : IsOpen O)
    {x : X} (mem : x ∈ O) {m Q : ℕ} (grade : m ≤ Q)
    {L E μ₀ : ℝ} (positive : 0 < μ₀) {ell : Pos}
    (tangent : ForcingJet (m+1) ell O {x} (fderiv ℝ G) L)
    (paid : ForcingJet (m+1) ell O {x} Δ E) :
    ForcingJet (m+1) ell O {x} (primaryLowered G Δ)
      (μ₀*((2^(Q+1)+2^Q)*(μ₀⁻¹*L)*E)) := by
  let adj : (X →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] X) := ContinuousLinearMap.adjoint
  let read := adj.toContinuousLinearEquiv.toContinuousLinearMap
  have short : ‖read‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    change ‖adj T‖ ≤ 1*‖T‖
    rw [adj.norm_map,one_mul]
  apply (ForcingJet.bilinear op (singleton_subset_iff.mpr mem) read short tangent paid).increase
  have scale : (2:ℝ)^(m+1) ≤ 2^(Q+1)+2^Q :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_succ grade)).trans
      (le_add_of_nonneg_right (by positivity))
  calc
    _ = (2:ℝ)^(m+1)*L*E := by ring
    _ ≤ (2^(Q+1)+2^Q)*L*E := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right scale tangent.budget.2.1) paid.budget.2.1
    _ = _ := by field_simp [positive.ne'] <;> ring

/-- The actual comparison map at the failed iteration, observed at the exit
width. The loss in dividing its Hessian by the slope is kept explicit. -/
theorem RegisteredFailedStage.radial_comparison
    {weightL α : ℝ}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state) :
    let site := roomSite
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let ell : Pos := ⟨(site.fourthExit stage).δ,Real.rpow_pos_of_pos site.positive _⟩
    ∀ i x, x ∈ site.obs i → ∀ O : Set X, IsOpen O → x ∈ O → O ⊆ (site.chart i).target →
    let G := (e:ℝ)⁻¹ • (site.reference ∘ ((site.chart i).symm : X → M))
    ForcingJet (m+1) ell O {x} (fderiv ℝ G) (max 1 weightL) ∧
    ForcingJet m ell O {x} (μ⁻¹ • ShapeResponse.rawHessian G) (μ⁻¹ * max 1 weightL) := by
  intro site stage m ell i x hx O op hit sub G
  have targets : (site.chart i) ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have regular : ContDiffOn ℝ ∞ G O :=
    ((site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas targets)).contDiffOn.mono sub).const_smul _
  have band : blockExponent stage+2*P.β = blockExponent stage ∨
      blockExponent stage+2*P.β = blockExponent stage+2*P.β := Or.inr rfl
  have windows := failed.standard.feedback_windows exp P (C:=1)
    (Δ:=failed.state.amplitude^P.detLoss) one_pos (by rw [one_mul]) band
  have tiny : site.δ ≤ 1 := windows.2.2.2.2.2.1
  have le : (ell:ℝ) ≤ site.δ := (site.fourthExit_width P rfl).2
  have root : site.δ ≤ Real.sqrt site.δ := by
    have pos : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
    have unit := (Real.sqrt_le_sqrt tiny).trans_eq Real.sqrt_one
    exact (Real.sq_sqrt pos).symm.le.trans (by
      rw [pow_two]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) unit)
  have rows := source.global_comparison_jets small i x hx
  let b := failed.state.width*failed.state.amplitude^(chosen.block stage).ε
  let N := quarticFeedbackOrder m (nativeGridFeedbackDepth n stage)
  have enough : m+1 ≤ N := by unfold N quarticFeedbackOrder; omega
  obtain ⟨first,second⟩ := registered_radial_reference_jets G O op regular x hit m N enough weightL b ell
    (le.trans tiny) (le.trans (root.trans windows.2.2.1)) rows.2.1 rows.2.2
  have scaled := ForcingJet.scale op (singleton_subset_iff.mpr hit) μ⁻¹ second
  rw [abs_of_pos (inv_pos.mpr hμ)] at scaled
  exact ⟨first,scaled⟩

private theorem registered_radial_outer {O : Set X} (op : IsOpen O)
    {x : X} (mem : x ∈ O) (u v : X) {a : X → ℝ} {G f : X → Y}
    {δ : Pos} {m : ℕ} {A gain D₀ D₁ μ₀ : ℝ}
    (mask : ForcingJet (m+1) δ O {x} a A)
    (strain : ForcingJet m δ O {x} (fun y => μ₀⁻¹ * incrementsCoordinateMetricVariation G f y u v)
      (gain*(D₀*‖u‖*‖v‖)))
    (lower : ForcingJet m δ O {x} (μ₀⁻¹ • primaryLowered G f) ((δ:ℝ)*gain*D₁)) :
    ForcingJet m δ O {x} (fun y ↦ μ₀⁻¹ * (a y * incrementsCoordinateMetricVariation G f y u v +
      fderiv ℝ a y u * inner ℝ (primaryLowered G f y) v +
      fderiv ℝ a y v * inner ℝ (primaryLowered G f y) u))
      (gain*((2^m*A*(D₀+2*D₁))*‖u‖*‖v‖)) := by
  have sub : ({x}:Set X) ⊆ O := singleton_subset_iff.mpr mem
  have da : ForcingJet m δ O {x} (fderiv ℝ a) (A/(δ:ℝ)) := by
    apply ForcingJet.derivative op mask.smooth (div_nonneg mask.budget.2.1 δ.property.le)
    intro k hk z hz
    rw [le_div_iff₀ δ.property]
    simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using
      mask.budget.2.2 (k+1) (Nat.succ_le_succ hk) z hz
  have along (w : X) : ForcingJet m δ O {x} (fun y ↦ fderiv ℝ a y w) (‖w‖*(A/(δ:ℝ))) := by
    let eval : (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
    have bound : ‖eval‖ ≤ ‖w‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (fun T => (T.le_opNorm w).trans_eq (mul_comm _ _))
    exact (ForcingJet.linear op sub eval da).increase (mul_le_mul_of_nonneg_right bound da.budget.2.1)
  have pair (w : X) : ForcingJet m δ O {x}
      (fun y => inner ℝ w ((μ₀⁻¹ • primaryLowered G f) y)) (‖w‖*((δ:ℝ)*gain*D₁)) := by
    let read : X →L[ℝ] ℝ := innerSL ℝ w
    have short : ‖read‖ ≤ ‖w‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (fun z => norm_inner_le_norm w z)
    exact (ForcingJet.linear op sub read lower).increase (mul_le_mul_of_nonneg_right short lower.budget.2.1)
  have top : ForcingJet m δ O {x} a A :=
    ⟨mask.smooth,mask.smooth.of_le (by simp),mask.budget.2.1,fun k hk => mask.budget.2.2 k (by omega)⟩
  have sum := ForcingJet.add op sub (ForcingJet.add op sub (ForcingJet.product op sub top strain)
    (ForcingJet.product op sub (along u) (pair v))) (ForcingJet.product op sub (along v) (pair u))
  refine (ForcingJet.congr op sub sum ?_).increase ?_
  · intro y _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,real_inner_smul_right,
      real_inner_comm v (primaryLowered G f y),real_inner_comm u (primaryLowered G f y)]
    ring
  · apply le_of_eq
    field_simp [δ.property.ne'] <;> ring

/-- An error allowance independent of the subsequently chosen physical slope. -/
def registeredRadialProjectionFee (m depth : ℕ) (weightL A fee D₀ D₁ : ℝ) : ℝ :=
  let Q := m+3*(depth-520+1)
  2^m*A*(D₀+2*D₁)+(2*(2^(Q+1)+2^Q)+(2:ℝ)^(m+1))*
    max 1 weightL*((2:ℝ)^(m+1)*A*fee)

set_option maxHeartbeats 10000000 in
/-- Price a node of the actual masked lattice using the observed comparison tables.
The order and width of the Taylor error are those of the failed state. -/
theorem RegisteredFailedStage.radial_room_taylor_budget
    {weightL α : ℝ}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    {owner : M → L} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let site := roomSite
    let exit : Site := {(site.fourthExit stage) with demand := T}
    let w : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ (F : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) exit (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x) (E₀ : ReachedGaussianPartition F),
    E₀.PhysicalBumps F w →
    ∀ (i : ↥E₀.labels) (B : FixedGaussianMaterial exit),
    (F i.val).active ⊆ site.obs (owner i.val) →
    B.source = owner i.val → (B.width:ℝ) = Real.sqrt exit.δ →
    let a := materialChartPart (exit.chart (owner i.val)) (E₀.amplitude F i)
    let src := B.masked a ((E₀.amplitude_data F).2.2.1 i).1
    src.chart.symm '' src.body ⊆ tsupport (E₀.amplitude F i) →
    ∀ x ∈ src.body, ∀ (u v : X) (err : ℝ≥0),
    let p := depth-520+1
    let Q := m+3*p
    let b := (1+32:ℝ)*site.amplitude^(blockExponent stage/2-P.β-(blockExponent stage/640-P.β))/128
    let δ : Pos := ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩
    ∀ (outer : X → Y) (O : Set X), IsOpen O → x ∈ O → O ⊆ B.chart.target →
    let A := materialNativeAmplitudePrice exit.atlas ⟨exit.window,exit.closed,exit.inside⟩ (m+1)
    ∀ fee D₀ D₁ : ℝ, 0 ≤ fee →
    registeredRadialProjectionFee m depth weightL A fee D₀ D₁ ≤ (err:ℝ) →
    let d := (B.width:ℝ)
    let θ := d/b
    let gain := d^2*θ^(2*p)
    let G := (e:ℝ)⁻¹ • (site.reference ∘ (B.chart.symm : X → M))
    ForcingJet (m+1) δ O {x} (B.spatialSite.localReal-outer) (μ*fee*(d^2*θ^(Q+1))) →
    ForcingJet m δ O {x} (fun y => μ⁻¹ * incrementsCoordinateMetricVariation G outer y u v)
      (gain*(D₀*‖u‖*‖v‖)) →
    ForcingJet m δ O {x} (μ⁻¹ • primaryLowered G outer) ((δ:ℝ)*gain*D₁) →
      ∃ (outer : X → Y) (O : Set X), IsOpen O ∧ x ∈ O ∧ O ⊆ B.chart.target ∧
      let A := materialNativeAmplitudePrice exit.atlas ⟨exit.window,exit.closed,exit.inside⟩ (m+1)
      ∃ fee H price : ℝ, 0 ≤ fee ∧ 0 ≤ H ∧
      let d := (B.width:ℝ)
      let θ := d/b
      let ell : Pos := ⟨d^2,pow_pos B.width.property _⟩
      let gain := d^2*θ^(2*p)
      let E := fee*(d^2*θ^(Q+1))
      let G := (e:ℝ)⁻¹ • (site.reference ∘ (B.chart.symm : X → M))
      let Δ := B.spatialSite.localReal-outer
      let fee' := (2:ℝ)^(m+1)*A*fee
      price+(2*(2^(Q+1)+2^Q)+(2:ℝ)^(m+1))*H*fee' ≤ (err:ℝ) ∧
      ForcingJet (m+1) ell O {x} Δ E ∧
      ForcingJet (m+1) ell O {x} (primaryLowered G Δ) (μ*((2^(Q+1)+2^Q)*H*E)) ∧
      ForcingJet m δ O {x} (μ⁻¹ • ShapeResponse.rawHessian G) H ∧
      ForcingJet m δ O {x} (fun y ↦ μ⁻¹ * (a y * incrementsCoordinateMetricVariation G outer y u v +
        fderiv ℝ a y u * inner ℝ (primaryLowered G outer y) v +
        fderiv ℝ a y v * inner ℝ (primaryLowered G outer y) u)) (gain*(price*‖u‖*‖v‖)) := by
  intro stage m depth site exit w F E₀ bumps i B active home width a src support x hx u v err
    p Q b δ outer O op hit target A fee D₀ D₁ nn budget d θ gain G raw strain lower
  have live := support (show src.chart.symm x ∈ src.chart.symm '' src.body from ⟨x,hx,rfl⟩)
  rw [((E₀.amplitude_data F).1 i).2.2.1] at live
  have mem := (E₀.subordinate i live).2
  change (exit.chart (owner i.val)) (src.chart.symm x) ∈
    Metric.ball (F i.val).center (E₀.width i.val/2) at mem
  rw [← home] at mem
  have smallBall : x ∈ Metric.ball (F i.val).center (E₀.width i.val/2) :=
    (src.chart.right_inv (src.target hx)) ▸ mem
  have inCell : x ∈ (F i.val).active := ((E₀.buffer i.val).2
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self (E₀.buffer i.val).1.le) smallBall))).1
  have seen : x ∈ site.obs B.source := by rw [home]; exact active inCell
  obtain ⟨first,hess⟩ := RegisteredFailedStage.radial_comparison failed smooth hμ hμ₁ P geometry
    phase₀ wave₀ exp source B.source x seen O op hit target
  have order : m ≤ Q := Nat.le_add_right _ _
  have lifted := registered_radial_lowered op hit order hμ first raw
  have fits : (δ:ℝ) ≤ w := by
    have prior : site.δ ≤ site.amplitude^blockExponent stage :=
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) P.beta_pos.le))
    have unit : (w:ℝ) ≤ 1 :=
      (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small
        (blockExponent_pos stage).le)).trans_eq Real.sqrt_one
    exact (site.fourthExit_width P rfl).2.trans (prior.trans
      ((Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)).symm.le.trans
        (by rw [pow_two]; exact mul_le_of_le_one_right w.property.le unit)))
  have mask := E₀.charged_source_mask_jet F i (m+1) w δ fits bumps site.smallScale O {x}
  have price := registered_radial_outer op hit u v mask strain lower
  have same : (⟨d^2,pow_pos B.width.property _⟩:Pos) = δ := by
    apply Subtype.ext
    change (B.width:ℝ)^2 = exit.δ
    rw [width,Real.sq_sqrt (Real.rpow_nonneg exit.positive.le _)]
  refine ⟨outer,O,op,hit,target,μ*fee,μ⁻¹*max 1 weightL,2^m*A*(D₀+2*D₁),
    mul_nonneg hμ.le nn,mul_nonneg (inv_nonneg.mpr hμ.le) (zero_le_one.trans (le_max_left _ _)),
    ?_,?_,?_,hess,price⟩
  · refine le_trans (le_of_eq ?_) budget
    unfold registeredRadialProjectionFee
    dsimp only [Q,p]
    field_simp [hμ.ne'] <;> ring
  · change ForcingJet (m+1) (⟨d^2,pow_pos B.width.property _⟩:Pos) O {x} _ _
    rw [same]
    exact raw
  · change ForcingJet (m+1) (⟨d^2,pow_pos B.width.property _⟩:Pos) O {x} _ _
    rw [same]
    exact lifted

#print axioms RegisteredFailedStage.radial_comparison
#print axioms RegisteredFailedStage.radial_room_taylor_budget

/-- Any position error fitting the actual flight has very small second
derivative, even when paired with the original tangent. This test applies to
all proposed corrections, independently of how the outer field was chosen. -/
theorem RegisteredFailedStage.radial_motion_limit
    {weightL α : ℝ}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (flight : RegisteredFlightGain P failed.state.amplitude) :
    let site := roomSite
    let k := failed.stage
    let m := (chosen.block (k+1)).grade
    let p := nativeGridFeedbackDepth n k-520+1
    let Q := m+3*p
    let b := (1+32:ℝ)*site.amplitude^(blockExponent k/2-P.β-(blockExponent k/640-P.β))/128
    let δ : Pos := ⟨(site.fourthExit k).δ,Real.rpow_pos_of_pos site.positive _⟩
    let d := Real.sqrt (δ:ℝ)
    ∀ (i : L) (z : X), z ∈ site.obs i →
    let G := (e:ℝ)⁻¹ • (site.reference ∘ ((site.chart i).symm : X → M))
    ∀ (V outer : X → Y) (O : Set X) (fee : ℝ), 0 ≤ fee →
    ForcingJet (m+1) δ O {z} (V-outer) (μ*fee*(d^2*(d/b)^(Q+1))) →
    ∀ u : X, |μ⁻¹ * inner ℝ (fderiv ℝ G z u) (fderiv ℝ (fderiv ℝ (V-outer)) z u u)| ≤
      max 1 weightL*fee*‖u‖^3*site.amplitude := by
  intro site k m p Q b δ d i z seen G V outer O fee nn paid u
  obtain ⟨_,_,_,square,reserve,_⟩ := RegisteredFailedStage.radial_room_taylor
    failed smooth hμ hμ₁ P geometry phase₀ wave₀ flight
  have target : z ∈ (site.chart i).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) _ _ seen
  have tangent := (RegisteredFailedStage.radial_comparison failed smooth hμ hμ₁ P geometry
    phase₀ wave₀ exp source i z seen (site.chart i).target (site.chart i).open_target target Subset.rfl).1
  have atZ : ‖fderiv ℝ G z‖ ≤ max 1 weightL := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      tangent.budget.2.2 0 (Nat.zero_le _) z (mem_singleton _)
  have small : site.amplitude ≤ (δ:ℝ) := by
    change site.amplitude ≤ site.amplitude^(blockExponent k+2*fourthExitSlope k)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (show blockExponent k+2*fourthExitSlope k ≤ 1 by
        linarith only [blockExponent_le k,(fourthExitSlope_spec k).2])
  have pay : (d/b)^(Q+1) ≤ site.amplitude*(δ:ℝ) := by
    refine le_trans reserve ?_
    change (d/b)^(2*p)*d^2 ≤ site.amplitude*(δ:ℝ)
    rw [mul_comm _ (d^2)]
    refine le_trans square ?_
    rw [Real.rpow_two,pow_two]
    exact mul_le_mul_of_nonneg_left small site.positive.le
  let J := fderiv ℝ (fderiv ℝ (V-outer)) z
  have hm : 1 ≤ m := (chosen.block (k+1)).grade_pos
  have upper : (δ:ℝ)^2*‖J‖ ≤ μ*fee*(d^2*(d/b)^(Q+1)) := by
    have jet := paid.budget.2.2 2 (by omega) z (mem_singleton _)
    have same : ‖J‖ = ‖iteratedFDeriv ℝ 2 (V-outer) z‖ := by
      calc
        _ = ‖iteratedFDeriv ℝ 0 (fderiv ℝ (fderiv ℝ (V-outer))) z‖ := by rw [norm_iteratedFDeriv_zero]
        _ = _ := by rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    rw [same]
    exact jet
  have norm : ‖J‖ ≤ μ*fee*site.amplitude := by
    apply le_of_mul_le_mul_left _ (pow_pos δ.property 2)
    apply upper.trans
    have eq : d^2 = (δ:ℝ) := Real.sq_sqrt δ.property.le
    rw [eq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pay δ.property.le)
      (mul_nonneg hμ.le nn)).trans_eq (by ring)
  rw [abs_mul,abs_of_pos (inv_pos.mpr hμ)]
  have gu := ((fderiv ℝ G z).le_opNorm u).trans (mul_le_mul_of_nonneg_right atZ (norm_nonneg _))
  have ju := ((J u).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ((J.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right norm (norm_nonneg _))) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm (fderiv ℝ G z u) (J u)).trans
    (mul_le_mul gu ju (norm_nonneg _) ((norm_nonneg _).trans gu))) (inv_nonneg.mpr hμ.le)).trans_eq
      (by field_simp [hμ.ne'] <;> ring)

#print axioms RegisteredFailedStage.radial_motion_limit

set_option maxHeartbeats 8500000 in
/-- On the original failed site, the early position allowance for the
actual first correction forces a small cubic reading of the same right column. -/
theorem RegisteredFailedStage.radial_ground_motion_cost
    {weightL α : ℝ}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (flight : RegisteredFlightGain P failed.state.amplitude)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    {i : L} {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {H : Type*} {laws : H → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ} {x₀ : M} :
    let site := roomSite
    let k := failed.stage
    let exit : Site := {(site.fourthExit k) with demand := T}
    let m := (chosen.block (k+1)).grade
    let count := nativeGridFeedbackDepth n k-520+1
    let Q := m+3*count
    let b := (1+32:ℝ)*site.amplitude^(blockExponent k/2-P.β-(blockExponent k/640-P.β))/128
    let δ : Pos := ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩
    let d : Pos := ⟨Real.sqrt (δ:ℝ),Real.sqrt_pos.mpr δ.property⟩
    ∀ (R : OriginalSpatialSiteRoom (h:=h) (Hh:=H) exit i tensor metric laws body r x₀)
      (j : Fin R.packet.count) (θ : R.packet.commonBody) (z : X),
    z ∈ R.active → R.active ⊆ site.obs i →
    let field := R.packet.original j
    let p := (z,field.offset z + R.packet.samplingRadius • (R.packet.key j θ).val)
    let ξ := field.frequency p
    let right := field.angular.right p 1
    let N := fun y : X => field.angular.realGround 1 (y,p.2)
    let menu := R.packet.groundPacket j R.ground.gate R.ground.smoothGate R.ground.gateSupport
      R.ground.cut R.ground.smoothCut R.ground.compactCut R.ground.unitCut
    let ρ := site.amplitude^P.β
    let amp := fun side => (fun y : X => menu.cutoff (ρ • y)) • menu.amplitude θ ((d:ℝ),z) side
    let V := GaussianPrimary.realPosition (menu.mark θ ((d:ℝ),z)).frequency (amp false) (amp true) z d
    let C := registeredGroundMotion ξ z (fderiv ℝ N z)
    ∀ (O : Set X) (fee : ℝ), 0 ≤ fee →
    ForcingJet (m+1) δ O {z} (V-(V+C)) (μ*fee*((d:ℝ)^2*((d:ℝ)/b)^(Q+1))) →
    ∀ u : X, |(ξ u)^2*right u| ≤ max 1 weightL*fee*‖u‖^3*site.amplitude := by
  intro site k exit m count Q b δ d R j θ z hz obs field p ξ right N menu ρ amp V C O fee nn paid u
  have limit := RegisteredFailedStage.radial_motion_limit failed smooth hμ hμ₁ P geometry
    phase₀ wave₀ exp source flight i z (obs hz) V (V+C) O fee nn paid u
  let G := site.reference ∘ ((site.chart i).symm : X → M)
  have same : V-(V+C) = -C := by abel
  have reg : ContDiff ℝ ∞ C := (registered_ground_motion_jet ξ z (fderiv ℝ N z)).1
  have minus : fderiv ℝ (fderiv ℝ (V-(V+C))) z u u = -(fderiv ℝ (fderiv ℝ C) z u u) := by
    rw [same]
    have eq : fderiv ℝ (-C) = -fderiv ℝ C := by
      funext y
      exact (reg.differentiable (by simp) y).hasFDerivAt.neg.fderiv
    have second : fderiv ℝ (-fderiv ℝ C) z = -fderiv ℝ (fderiv ℝ C) z :=
      ((reg.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z).hasFDerivAt.neg.fderiv
    rw [eq,second]
    rfl
  have normal : site.σ⁻¹ * inner ℝ (fderiv ℝ G z u) (fderiv ℝ (fderiv ℝ C) z u u) =
      (ξ u)^2*right u := by
    obtain ⟨_,_,_,read⟩ := R.registered_ground_motion j θ z hz ρ d
    obtain ⟨_,bad,restore,_⟩ := read u
    change site.σ⁻¹ * inner ℝ (fderiv ℝ (fderiv ℝ G) z u u) (fderiv ℝ V z u) =
      -(ξ u)^2*right u at bad
    change inner ℝ (fderiv ℝ (fderiv ℝ G) z u u) (fderiv ℝ V z u) +
      inner ℝ (fderiv ℝ G z u) (fderiv ℝ (fderiv ℝ C) z u u) = 0 at restore
    rw [show inner ℝ (fderiv ℝ G z u) (fderiv ℝ (fderiv ℝ C) z u u) =
        -inner ℝ (fderiv ℝ (fderiv ℝ G) z u u) (fderiv ℝ V z u) from by linarith only [restore],
      mul_neg,bad]
    ring
  have target : z ∈ (site.chart i).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) _ _ (obs hz)
  have atlas : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have diff : DifferentiableAt ℝ G z :=
    (((site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas atlas)).contDiffOn z target).contDiffAt
      ((site.chart i).open_target.mem_nhds target)).differentiableAt (by simp)
  have scale : fderiv ℝ ((e:ℝ)⁻¹ • G) z = (e:ℝ)⁻¹ • fderiv ℝ G z :=
    (diff.hasFDerivAt.const_smul _).fderiv
  change |μ⁻¹ * inner ℝ (fderiv ℝ ((e:ℝ)⁻¹ • G) z u) (fderiv ℝ (fderiv ℝ (V-(V+C))) z u u)| ≤ _ at limit
  rw [scale,ContinuousLinearMap.smul_apply,real_inner_smul_left,minus,inner_neg_right,← mul_assoc,
    show μ⁻¹*(e:ℝ)⁻¹ = site.σ⁻¹ by change _ = ((e:ℝ)*μ)⁻¹; rw [mul_inv_rev],
    mul_neg,normal,abs_neg] at limit
  exact limit

#print axioms RegisteredFailedStage.radial_ground_motion_cost

end RadialTaylor

/-- A necessary first-order test for the actual frozen node. In particular,
normality at the center alone does not pay the linear projection. -/
theorem registered_radial_frozen_test {site : Site} (B : FixedGaussianMaterial site)
    (u v x : X) (hx : x ∈ B.chart.target) (m : ℕ) (grade : 1 ≤ m)
    (δ : Pos) (O : Set X) (K : ℝ) (paid : ForcingJet m δ O {x}
      (B.spatialSite.sourceProjection site.reference site.σ u u) K) :
    let G := site.reference ∘ (B.chart.symm : X → M)
    let V := B.spatialSite.localReal
    let hess := fderiv ℝ (fderiv ℝ G) x v u
    let second := fderiv ℝ (fderiv ℝ V) x v u
    (δ:ℝ)*|site.σ⁻¹ * (2*(inner ℝ hess (fderiv ℝ V x u) +
      inner ℝ (fderiv ℝ G x u) second))| ≤ K*‖v‖ := by
  intro G V hess second
  have regular : ContDiffOn ℝ ∞ G B.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas B.spatialSite.maximal)).contDiffOn
  have dr : DifferentiableAt ℝ (fderiv ℝ G) x :=
    ((regular.fderiv_of_isOpen B.chart.open_target (m:=∞) (by simp)).contDiffAt
      (B.chart.open_target.mem_nhds hx)).differentiableAt (by simp)
  have dv : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (B.spatialSite.local_smooth.1.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x
  let pair := fun y => inner ℝ (fderiv ℝ G y u) (fderiv ℝ V y u)
  have left : DifferentiableAt ℝ (fun y => fderiv ℝ G y u) x :=
    dr.clm_apply (differentiableAt_const u)
  have right : DifferentiableAt ℝ (fun y => fderiv ℝ V y u) x :=
    dv.clm_apply (differentiableAt_const u)
  have smooth : DifferentiableAt ℝ pair x := left.inner ℝ right
  have eqn : B.spatialSite.sourceProjection site.reference site.σ u u =ᶠ[𝓝 x]
      (fun y => (site.σ⁻¹*2) • pair y) := by
    filter_upwards [B.chart.open_target.mem_nhds hx] with y hy
    rw [primaryGaussianProjection_metric B.spatialSite site.reference site.smooth site.σ y u u hy]
    have dg := (regular.contDiffAt (B.chart.open_target.mem_nhds hy)).differentiableAt (by simp)
    have eq := (increments_inducedMetric_hasDerivAt G V y u u dg
      (B.spatialSite.local_smooth.1.differentiable (by simp) y)).deriv
    change incrementsCoordinateMetricVariation G V y u u = _ at eq
    change site.σ⁻¹ * incrementsCoordinateMetricVariation G V y u u = _
    rw [eq]
    simp only [pair,smul_eq_mul]
    rw [real_inner_comm (fderiv ℝ V y u) (fderiv ℝ G y u)]
    ring
  have read : fderiv ℝ pair x v =
      inner ℝ hess (fderiv ℝ V x u) + inner ℝ (fderiv ℝ G x u) second := by
    unfold pair
    rw [fderiv_inner_apply ℝ left right,fderiv_clm_apply dr (differentiableAt_const u),
      fderiv_clm_apply dv (differentiableAt_const u)]
    simp [hess,second,add_comm]
  let f := B.spatialSite.sourceProjection site.reference site.σ u u
  have obs : (δ:ℝ)*‖fderiv ℝ f x‖ ≤ K := by
    simpa only [pow_one,norm_iteratedFDeriv_one] using paid.budget.2.2 1 grade x (mem_singleton _)
  have bound := (mul_le_mul_of_nonneg_left ((fderiv ℝ f x).le_opNorm v) δ.property.le).trans
    ((mul_assoc (δ:ℝ) _ _).symm.le.trans (mul_le_mul_of_nonneg_right obs (norm_nonneg v)))
  dsimp only [f] at bound
  rw [eqn.fderiv_eq,(smooth.hasFDerivAt.const_smul (site.σ⁻¹*2)).fderiv,
    ContinuousLinearMap.smul_apply,smul_eq_mul,read,Real.norm_eq_abs,mul_assoc site.σ⁻¹] at bound
  exact bound

#print axioms registered_radial_frozen_test

section JointMaskedCheck
open GlobalEmbedding.Upgrade

/-- Pick a differentiation direction separately from the metric test.
The symmetric product with the frequency kills exactly the first
polarization and gives unit pairing with the second. -/
theorem registered_joint_directions (ξ : StrongDual ℝ X) (b : Fin 2 → StrongDual ℝ X)
    (nz : ξ ≠ 0) (ind : ∀ r s : ℝ, r • b 0 + s • b 1 = 0 → r = 0 ∧ s = 0) :
    ∃ u v : X, ξ u = 1 ∧
      (1/2:ℝ)*(ξ v * b 0 u + ξ u * b 0 v) = 0 ∧
      (1/2:ℝ)*(ξ v * b 1 u + ξ u * b 1 v) = 1 := by
  have unit (f : StrongDual ℝ X) (hf : f ≠ 0) : ∃ u, f u = 1 := by
    have ex : ∃ u, f u ≠ 0 := by
      by_contra! h
      exact hf (ContinuousLinearMap.ext fun u => h u)
    obtain ⟨u,hu⟩ := ex
    exact ⟨(f u)⁻¹ • u,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hu]⟩
  obtain ⟨u,hu⟩ := unit ξ nz
  obtain ⟨a,ha⟩ := unit (b 0) (by
    intro h
    exact one_ne_zero (ind 1 0 (by rw [one_smul,zero_smul,add_zero,h])).1)
  obtain ⟨c,hc⟩ := unit ((-(b 1 a)) • b 0 + (1:ℝ) • b 1)
    (fun h => one_ne_zero (ind _ _ h).2)
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at hc
  let w := c - b 0 c • a
  have wa : b 0 w = 0 := by simp [w,ha]
  have wb : b 1 w = 1 := by
    simp only [w,map_sub,map_smul,smul_eq_mul]
    linear_combination hc
  refine ⟨u,(2:ℝ) • w - ξ w • u,hu,?_,?_⟩ <;>
    simp only [map_sub,map_smul,smul_eq_mul,hu,wa,wb] <;> ring

#print axioms registered_joint_directions

/-- Differentiating any frozen two-column field twice stays in its
fixed span, even after the physical mask has been applied. -/
private theorem registered_joint_frozen_pair (A B J K : Y) (a c s : X → ℝ)
    (z u v : X) (sa : ContDiff ℝ ∞ a) (sc : ContDiff ℝ ∞ c) (ss : ContDiff ℝ ∞ s)
    (sz : s z = 0) (su : fderiv ℝ s z u = 1)
    (ja : inner ℝ J A = 0) (jb : inner ℝ J B = 0)
    (σ : ℝ) (ka : σ⁻¹ * inner ℝ K A = 0) (kb : σ⁻¹ * inner ℝ K B = 1) :
    let V := fun y => a y • (c y • A + (-s y) • B)
    σ⁻¹ * (2*(inner ℝ K (fderiv ℝ V z u) +
      inner ℝ J (fderiv ℝ (fderiv ℝ V) z v u))) = -(2*a z) := by
  intro V
  let p := fun y => a y * c y
  let q := fun y => -(a y * s y)
  have sp : ContDiff ℝ ∞ p := sa.mul sc
  have sq : ContDiff ℝ ∞ q := (sa.mul ss).neg
  have repr : V = registeredMovingPosition p q z A B 0 := by
    funext y
    simp only [V,p,q,registeredMovingPosition,ContinuousLinearMap.zero_apply,smul_zero,
      add_zero,smul_add,smul_smul,mul_neg]
  have sv : ContDiff ℝ ∞ V := sa.smul ((sc.smul contDiff_const).add (ss.neg.smul contDiff_const))
  have dv (y : X) : fderiv ℝ V y u = fderiv ℝ p y u • A + fderiv ℝ q y u • B := by
    rw [repr,(registered_moving_velocity p q z A B 0 sp sq).2]
    simp
  have dq : fderiv ℝ q z u = -a z := by
    have d := (((sa.differentiable (by simp) z).hasFDerivAt.mul
      (ss.differentiable (by simp) z).hasFDerivAt).neg).fderiv
    rw [show fderiv ℝ q z = _ from d]
    simp [sz,su]
  have off : (fun y => inner ℝ J (fderiv ℝ V y u)) = (fun _ => (0:ℝ)) := by
    funext y
    rw [dv,inner_add_right,real_inner_smul_right,real_inner_smul_right,ja,jb]
    ring
  have dr := (sv.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
  have h : fderiv ℝ (fun y => inner ℝ J (fderiv ℝ V y u)) z v = 0 := by rw [off]; simp
  rw [fderiv_inner_apply ℝ (differentiableAt_const J) (dr.clm_apply (differentiableAt_const u)),
    fderiv_clm_apply dr (differentiableAt_const u)] at h
  have second : inner ℝ J (fderiv ℝ (fderiv ℝ V) z v u) = 0 := by simpa using h
  rw [second,dv,dq,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linear_combination 2 * fderiv ℝ p z u * ka - 2 * a z * kb

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

set_option maxHeartbeats 12000000 in
/-- Direct test of the actual projection required by radial_room_secondary
at the selected node of registered_source_cell. The mask may vary arbitrarily.
No Taylor approximation or separate bound on the lowered field occurs. -/
theorem ReachedGaussianPartition.registered_joint_mask_limit
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count) :
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let θ := atoms.point j
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let B := plan.selected (d:ℝ) good z active θ
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    let T := B.masked mask sm
    mask z ≠ 0 →
    z ∈ T.body ∧ T.cutoff 0 ≠ 0 ∧
    (∀ l k, inner ℝ (fderiv ℝ (site.reference ∘ (T.chart.symm : X → M)) z l)
      (fderiv ℝ T.nativeReal z k) = 0) ∧
    ∃ u v : X, T.frequency u = 1 ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (δ : Pos) (err : ℝ≥0),
      (∀ y ∈ T.body, ∀ l k : X, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
        ForcingJet m δ O {y} (T.spatialSite.sourceProjection site.reference site.σ l k)
          ((site.amplitude^(2:ℝ))*((err:ℝ)*‖l‖*‖k‖))) →
      (δ:ℝ)*|2*mask z| ≤ ((site.amplitude^(2:ℝ))*((err:ℝ)*‖u‖*‖u‖))*‖v‖ := by
  intro G d Q plan θ good active B mask sm T nonzero
  let A := R i.val
  let field := A.packet.original a
  let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
  let ξ := field.frequency pt
  let N := fun k => field.angular.realGround k pt
  let mark := (G.menu a).mark θ ((d:ℝ),z)
  let χ := A.ground.cut
  let ρ := Q.radius a d
  have cut : B.cutoff = (fun y => χ (ρ • y)) := rfl
  have liveCut : T.cutoff 0 ≠ 0 := by
    change mask (z+(d:ℝ) • (0:X)) * B.cutoff 0 ≠ 0
    simp only [cut,smul_zero,add_zero,show χ 0 = 1 from A.ground.unitCut _ (by simp),
      mul_one]
    exact nonzero
  have inside : z ∈ T.body := by
    refine ⟨0,subset_tsupport _ liveCut,?_⟩
    change z + (d:ℝ) • (0:X) = z
    simp
  have live : pt ∈ field.angular.guard := A.packet.phasePoint_mem a θ z (A.subset hz)
  obtain ⟨nz,ind⟩ := registered_native_polarizations (field.angular.physical pt live)
  obtain ⟨u,v,hu,ka,kb⟩ := registered_joint_directions ξ (field.angular.right pt) nz ind
  have gate : A.ground.gate z = 1 := (A.ground.plateau z (subset_closure hz)).eq_of_nhds
  have freq : mark.frequency = ξ := by
    change A.ground.gate z • ξ = ξ
    rw [gate,one_smul]
  have rc : mark.realCoeff 0 = N 0 := by
    change A.ground.gate z • N 0 = N 0
    rw [gate,one_smul]
  have ic : mark.imagCoeff 0 = N 1 := by
    change A.ground.gate z • N 1 = N 1
    rw [gate,one_smul]
  let F := site.reference ∘ (T.chart.symm : X → M)
  let J := fderiv ℝ F z u
  let K := fderiv ℝ (fderiv ℝ F) z v u
  have normal (k : Fin 2) : inner ℝ J (N k) = 0 :=
    (Submodule.mem_orthogonal _ _).mp (field.angular.realGround_shape k live).2 _ ⟨u,rfl⟩
  have zero : site.σ⁻¹ * inner ℝ K (N 0) = 0 :=
    (field.angular.realGround_hessian_pairing 0 live v u).trans ka
  have one : site.σ⁻¹ * inner ℝ K (N 1) = 1 :=
    (field.angular.realGround_hessian_pairing 1 live v u).trans kb
  let c := registeredGroundCarrier mark χ ρ d z false
  let s := registeredGroundCarrier mark χ ρ d z true
  have real : B.nativeReal = registeredMovingPosition c (-s) z (mark.realCoeff 0) (mark.imagCoeff 0) 0 := by
    unfold FixedGaussianMaterial.nativeReal FixedGaussianMaterial.realShape FixedGaussianMaterial.imagShape
    rw [cut]
    exact (registered_moving_frozen mark χ (G.menu a).coordinate ρ d z).1
  have pos : T.spatialSite.localReal = (fun y => mask y • (c y • N 0 + (-s y) • N 1)) := by
    funext y
    change T.nativeReal y = _
    rw [show T.nativeReal y = _ from (B.masked_positions mask sm y).1,real,rc,ic]
    simp [registeredMovingPosition]
  obtain ⟨sc,ss,_,sz,_,ds⟩ := registered_ground_carrier mark χ A.ground.smoothCut A.ground.unitCut ρ d z
  refine ⟨inside,liveCut,?_,u,v,show mark.frequency u = 1 by rw [freq,hu],?_⟩
  · intro l k
    let L := fderiv ℝ F z l
    have orth (m : Fin 2) : inner ℝ L (N m) = 0 :=
      (Submodule.mem_orthogonal _ _).mp (field.angular.realGround_shape m live).2 _ ⟨l,rfl⟩
    have off : (fun y => inner ℝ L (T.nativeReal y)) = (fun _ => (0:ℝ)) := by
      funext y
      change inner ℝ L (T.spatialSite.localReal y) = 0
      rw [pos]
      simp [real_inner_smul_right,inner_add_right,orth]
    have diff : DifferentiableAt ℝ T.nativeReal z :=
      T.spatialSite.local_smooth.1.differentiable (by simp) z
    have null : fderiv ℝ (fun y => inner ℝ L (T.nativeReal y)) z k = 0 := by rw [off]; simp
    rw [fderiv_inner_apply ℝ (differentiableAt_const L) diff] at null
    simpa using null
  intro m grade δ err paid
  obtain ⟨O,_,_,jet⟩ := paid z inside u u
  have test := registered_radial_frozen_test T u v z (T.target inside) m grade δ O _ jet
  have su : fderiv ℝ s z u = 1 := by rw [show fderiv ℝ s z = _ from ds,freq,hu]
  have eq := registered_joint_frozen_pair (N 0) (N 1) J K mask c s z u v sm sc ss sz su
    (normal 0) (normal 1) site.σ zero one
  change (δ:ℝ)*|site.σ⁻¹ * (2*(inner ℝ K (fderiv ℝ T.spatialSite.localReal z u) +
    inner ℝ J (fderiv ℝ (fderiv ℝ T.spatialSite.localReal) z v u)))| ≤ _ at test
  try dsimp only at eq
  rw [pos,eq,abs_neg] at test
  exact test

#print axioms ReachedGaussianPartition.registered_joint_mask_limit
end JointMaskedCheck

/-- The skew extension costs at most twice the one-sided lift.
Its contraction against the reference tangent has exactly the original norm. -/
theorem registered_joint_rotation_with_prices (J «D» : X →L[ℝ] Y) (inj : Function.Injective J)
    (normal : ∀ u v, inner ℝ (J u) («D» v) = 0) :
    ∃ K : Y →L[ℝ] Y, (∀ u, K (J u) = «D» u) ∧
      (∀ a b, inner ℝ a (K b) + inner ℝ (K a) b = 0) ∧
      ‖K‖ ≤ 2*‖«D»‖*‖freeGramRightInverse J‖ ∧ ‖J.adjoint.comp K‖ = ‖«D»‖ := by
  let R := freeGramRightInverse J
  have right : J.adjoint.comp R = ContinuousLinearMap.id ℝ X :=
    freeGramRightInverse_spec J inj
  have left : R.adjoint.comp J = ContinuousLinearMap.id ℝ X := by
    have h := congrArg (fun f : X →L[ℝ] X => f.adjoint) right
    simpa only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_id] using h
  let A := «D».comp R.adjoint
  let K := A - A.adjoint
  have recover (u : X) : K (J u) = «D» u := by
    have null : A.adjoint (J u) = 0 := by
      apply (inner_self_eq_zero (𝕜:=ℝ)).mp
      rw [A.adjoint_inner_left]
      exact normal u _
    have inv : R.adjoint (J u) = u := DFunLike.congr_fun left u
    unfold K
    rw [ContinuousLinearMap.sub_apply,null,sub_zero]
    change «D» (R.adjoint (J u)) = «D» u
    rw [inv]
  have anti : K.adjoint = -K := by
    unfold K
    rw [map_sub,ContinuousLinearMap.adjoint_adjoint,neg_sub]
  refine ⟨K,recover,?_,?_,?_⟩
  · intro a b
    rw [← K.adjoint_inner_left,anti,ContinuousLinearMap.neg_apply,inner_neg_left,neg_add_cancel]
  · have cap := «D».opNorm_comp_le R.adjoint
    rw [ContinuousLinearMap.adjoint.norm_map] at cap
    refine (norm_sub_le A A.adjoint).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map,mul_assoc,two_mul]
    exact add_le_add cap cap
  · have key : K.adjoint.comp J = -«D» := by
      rw [anti]
      exact ContinuousLinearMap.ext (fun u => congrArg Neg.neg (recover u))
    rw [← ContinuousLinearMap.adjoint.norm_map (J.adjoint.comp K),
      ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,key,norm_neg]

#print axioms registered_joint_rotation_with_prices

/-- Extend any normal velocity by a skew map in the ambient space.
Its affine restriction to the reference chart has zero linear strain. -/
theorem registered_joint_rotation (J «D» : X →L[ℝ] Y) (inj : Function.Injective J)
    (normal : ∀ u v, inner ℝ (J u) («D» v) = 0) :
    ∃ K : Y →L[ℝ] Y, (∀ u, K (J u) = «D» u) ∧
      ∀ a b, inner ℝ a (K b) + inner ℝ (K a) b = 0 := by
  obtain ⟨K,recover,skew,_,_⟩ := registered_joint_rotation_with_prices J «D» inj normal
  exact ⟨K,recover,skew⟩

#print axioms registered_joint_rotation

set_option maxHeartbeats 7400000 in
/-- Keep the old carrier, cutoff and both central jets. Localize a rigid
motion inside the live part of the mask. On the collar the complete
projection equals the two cutoff terms, at every derivative order. -/
theorem registered_joint_rigid_cell_priced {site : Site} (B : FixedGaussianMaterial site)
    (live : B.cutoff 0 ≠ 0) :
    let z := B.center
    let F := site.reference ∘ (B.chart.symm : X → M)
    let «D» := fderiv ℝ B.nativeReal z
    Function.Injective (fderiv ℝ F z) →
    (∀ u v, inner ℝ (fderiv ℝ F z u) («D» v) = 0) →
    ∃ (T : FixedGaussianMaterial site) (K : Y →L[ℝ] Y) (χ : X → ℝ) (r : ℝ),
      ‖K‖ ≤ 2*‖«D»‖*‖freeGramRightInverse (fderiv ℝ F z)‖ ∧
      ‖(fderiv ℝ F z).adjoint.comp K‖ = ‖«D»‖ ∧
      T.source = B.source ∧ T.center = z ∧ T.width = B.width ∧
      T.frequency = B.frequency ∧ T.cutoff = B.cutoff ∧ T.body = B.body ∧
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ B.body ∧ 0 < r ∧
      (∀ y ∈ Metric.closedBall z r, χ =ᶠ[𝓝 y] fun _ => 1) ∧
      let U := fun x => B.nativeReal z + K (F x - F z)
      T.nativeReal = (fun x => χ x • U x) ∧
      T.nativeImag = (fun x => χ x • B.nativeImag x) ∧
      T.nativeReal z = B.nativeReal z ∧ fderiv ℝ T.nativeReal z = «D» ∧
      T.nativeImag =ᶠ[𝓝 z] B.nativeImag ∧
      ∀ (u v : X) (m : ℕ) (δ : Pos),
        (∀ x ∈ Metric.closedBall z r, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet m δ O {x} (T.spatialSite.sourceProjection site.reference site.σ u v) 0) ∧
        ∀ (O : Set X) (x : X), IsOpen O → x ∈ O → O ⊆ B.chart.target → ∀ price : ℝ,
          ForcingJet m δ O {x} (fun y => site.σ⁻¹ * (
            fderiv ℝ χ y u * inner ℝ (primaryLowered F U y) v +
            fderiv ℝ χ y v * inner ℝ (primaryLowered F U y) u)) price →
          ForcingJet m δ O {x} (T.spatialSite.sourceProjection site.reference site.σ u v) price := by
  intro z F «D» inj normal
  obtain ⟨K,recover,skew,cap,bill⟩ := registered_joint_rotation_with_prices
    (fderiv ℝ F z) «D» inj normal
  let U := fun x => B.nativeReal z + K (F x - F z)
  let d := (B.width:ℝ)
  let c := fun x => B.cutoff (GaussianPrimary.offset z d x)
  have sc : ContDiff ℝ ∞ c := B.regular.comp ((contDiff_id.sub contDiff_const).const_smul d⁻¹)
  let Ω := {y | c y ≠ 0}
  have op : IsOpen Ω := isOpen_ne_fun sc.continuous continuous_const
  have hit : z ∈ Ω := by simpa [Ω,c,GaussianPrimary.offset] using live
  have body : Ω ⊆ B.body := by
    intro y hy
    refine ⟨GaussianPrimary.offset z d y,subset_tsupport _ hy,?_⟩
    change z + d • (d⁻¹ • (y-z)) = y
    rw [smul_smul,mul_inv_cancel₀ (show d ≠ 0 from B.width.property.ne'),one_smul]
    abel
  have sub : Ω ⊆ B.chart.target := body.trans B.target
  obtain ⟨r,rp,χ,sχ,supp,flat⟩ := Endpoint.exists_ground_cut op hit
  have reg : ContDiffOn ℝ ∞ F B.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas B.spatialSite.maximal)).contDiffOn
  have su : ContDiffOn ℝ ∞ U B.chart.target :=
    contDiffOn_const.add (K.contDiff.comp_contDiffOn (reg.sub contDiffOn_const))
  have inv : ContDiffOn ℝ ∞ (fun y => (c y)⁻¹) Ω :=
    sc.contDiffOn.inv (fun _ hy => hy)
  let patch := fun (f : X → Y) (x : X) => χ x • ((c x)⁻¹ • f x)
  have extend (f : X → Y) (sf : ContDiffOn ℝ ∞ f B.chart.target) :
      ContDiff ℝ ∞ (patch f) :=
    Endpoint.ground_cut_extension Ω op _ (inv.smul (sf.mono sub)) χ sχ supp
  have undo (f : X → Y) : (fun x => c x • patch f x) = (fun x => χ x • f x) := by
    funext x
    by_cases h : χ x = 0
    · simp [patch,h]
    have hx : c x ≠ 0 := supp (subset_tsupport _ h)
    unfold patch
    rw [smul_comm (c x) (χ x),smul_inv_smul₀ hx]
  obtain ⟨T,home,center,width,freq,cut,_,re,im⟩ :=
    registered_inverse_material B (patch U) (patch B.nativeImag) (extend _ su)
      (extend _ B.spatialSite.local_smooth.2.contDiffOn)
  have re' := re.trans (undo U)
  have im' := im.trans (undo B.nativeImag)
  have germ := flat z (Metric.mem_closedBall_self rp.le)
  have du (x : X) (hx : x ∈ B.chart.target) :
      fderiv ℝ U x = K.comp (fderiv ℝ F x) := by
    have df := (reg.contDiffAt (B.chart.open_target.mem_nhds hx)).differentiableAt (by simp)
    exact ((K.hasFDerivAt.comp x (df.hasFDerivAt.sub_const (F z))).const_add _).fderiv
  have same : T.nativeReal =ᶠ[𝓝 z] U := by
    rw [re']
    filter_upwards [germ] with y hy
    exact (congrArg (fun t : ℝ => t • U y) hy).trans (one_smul _ _)
  refine ⟨T,K,χ,r,cap,bill,home,center,width,freq,cut,?_,sχ,supp.trans body,rp,flat,re',im',?_,?_,?_,?_⟩
  · unfold FixedGaussianMaterial.body
    rw [cut,width,center]
  · rw [same.eq_of_nhds]
    simp [U]
  · rw [same.fderiv_eq,du z (sub hit)]
    exact ContinuousLinearMap.ext recover
  · rw [im']
    filter_upwards [germ] with y hy
    exact (congrArg (fun t : ℝ => t • B.nativeImag y) hy).trans (one_smul _ _)
  intro u v m δ
  let f := T.spatialSite.sourceProjection site.reference site.σ u v
  let g := fun y => site.σ⁻¹ * (fderiv ℝ χ y u * inner ℝ (primaryLowered F U y) v +
    fderiv ℝ χ y v * inner ℝ (primaryLowered F U y) u)
  have eq : EqOn f g B.chart.target := by
    intro y hy
    have target : y ∈ T.chart.target := by rw [FixedGaussianMaterial.chart,home]; exact hy
    have chart : T.chart = B.chart := by rw [FixedGaussianMaterial.chart,home]; rfl
    have df := (reg.contDiffAt (B.chart.open_target.mem_nhds hy)).differentiableAt (by simp)
    have dw := (su.contDiffAt (B.chart.open_target.mem_nhds hy)).differentiableAt (by simp)
    have zero : incrementsCoordinateMetricVariation F U y u v = 0 := by
      have h := (increments_inducedMetric_hasDerivAt F U y u v df dw).deriv
      change incrementsCoordinateMetricVariation F U y u v = _ at h
      rw [h,du y hy]
      exact skew _ _
    unfold f g
    rw [primaryGaussianProjection_metric T.spatialSite site.reference site.smooth site.σ y u v target]
    change site.σ⁻¹ * incrementsCoordinateMetricVariation (site.reference ∘
      (T.chart.symm : X → M)) T.nativeReal y u v = _
    rw [chart,re',Endpoint.charged_mask_metric_variation F U χ y u v df dw
      (sχ.differentiable (by simp) y),zero,mul_zero,zero_add]
  constructor
  · intro x hx
    have neighborhood := flat x hx
    have cx : χ x ≠ 0 := by rw [neighborhood.eq_of_nhds]; exact one_ne_zero
    have atX : x ∈ B.chart.target := sub (supp (subset_tsupport _ cx))
    have null : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [B.chart.open_target.mem_nhds atX,neighborhood.fderiv (𝕜:=ℝ)] with y hy dy
      rw [eq hy]
      simp [g,dy]
    have nh : {y | f y = 0} ∈ 𝓝 x := null
    obtain ⟨O,subO,openO,inO⟩ := mem_nhds_iff.mp nh
    exact ⟨O,openO,inO,ForcingJet.congr openO (singleton_subset_iff.mpr inO) ForcingJet.zero
      (fun _ hy => subO hy)⟩
  intro O x openO inO subO price paid
  exact ForcingJet.congr openO (singleton_subset_iff.mpr inO) paid (eq.mono subO)

#print axioms registered_joint_rigid_cell_priced

set_option maxHeartbeats 7400000 in
/-- Keep the old carrier, cutoff and both central jets. Localize a rigid
motion inside the live part of the mask. On the collar the complete
projection equals the two cutoff terms, at every derivative order. -/
theorem registered_joint_rigid_cell {site : Site} (B : FixedGaussianMaterial site)
    (live : B.cutoff 0 ≠ 0) :
    let z := B.center
    let F := site.reference ∘ (B.chart.symm : X → M)
    let «D» := fderiv ℝ B.nativeReal z
    Function.Injective (fderiv ℝ F z) →
    (∀ u v, inner ℝ (fderiv ℝ F z u) («D» v) = 0) →
    ∃ (T : FixedGaussianMaterial site) (K : Y →L[ℝ] Y) (χ : X → ℝ) (r : ℝ),
      T.source = B.source ∧ T.center = z ∧ T.width = B.width ∧
      T.frequency = B.frequency ∧ T.cutoff = B.cutoff ∧ T.body = B.body ∧
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ B.body ∧ 0 < r ∧
      (∀ y ∈ Metric.closedBall z r, χ =ᶠ[𝓝 y] fun _ => 1) ∧
      let U := fun x => B.nativeReal z + K (F x - F z)
      T.nativeReal = (fun x => χ x • U x) ∧
      T.nativeImag = (fun x => χ x • B.nativeImag x) ∧
      T.nativeReal z = B.nativeReal z ∧ fderiv ℝ T.nativeReal z = «D» ∧
      T.nativeImag =ᶠ[𝓝 z] B.nativeImag ∧
      ∀ (u v : X) (m : ℕ) (δ : Pos),
        (∀ x ∈ Metric.closedBall z r, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet m δ O {x} (T.spatialSite.sourceProjection site.reference site.σ u v) 0) ∧
        ∀ (O : Set X) (x : X), IsOpen O → x ∈ O → O ⊆ B.chart.target → ∀ price : ℝ,
          ForcingJet m δ O {x} (fun y => site.σ⁻¹ * (
            fderiv ℝ χ y u * inner ℝ (primaryLowered F U y) v +
            fderiv ℝ χ y v * inner ℝ (primaryLowered F U y) u)) price →
          ForcingJet m δ O {x} (T.spatialSite.sourceProjection site.reference site.σ u v) price := by
  intro z F «D» inj normal
  obtain ⟨T,K,χ,r,_,_,actual⟩ := registered_joint_rigid_cell_priced B live inj normal
  exact ⟨T,K,χ,r,actual⟩

#print axioms registered_joint_rigid_cell

end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
