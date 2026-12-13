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

set_option maxHeartbeats 59000000 in
/-- Assemble the same repaired fields in the actual fourth-exit grid.
The angular masses and all chart changes are paid by the actual profile
differences before any comparison with a quote. If the
secondary estimate fails, exhibit a strict jet excess at a specific
address, with the actual derivative, order, and both directions. -/
theorem RegisteredFailedStage.radial_joint_grid_weighted
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    {q : ℕ} {Idx V : Type*} [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ V)
    (C sheets slots : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (B K u : ℝ)
    {spatialLoss : ℕ}
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let count := registeredCoarseCount n C M L sheets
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
    let repair := registeredJointConstant (M:=M) (n:=n) (L:=L) H₀
    let tariff := fun N : ℕ => (2:ℝ)^(N+1)*materialNativeAmplitudePrice exit.atlas
      ⟨exit.window,exit.closed,exit.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let shape := tariff H₀ + repair*((1+value)*tariff (H₀+1)*weightL/α)
    let cap₀ := registeredKPrice (max m 2) shape value (max 1 weightL) μ
    ∃ prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      GlobalSamplingPrimary ((F i.val).packet.commonBody) n M,
    (let band : blockExponent stage = blockExponent stage ∨
         blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
     let frozen := fun i : ↥E₀.labels =>
       E₀.chargedGridPrimary F order (depth-520) scalar P.secondary band i s step
     let budget := (2:ℝ)^H₀ * (1+value^2) * (shape+tariff H₀)^2 / 2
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
    (let band : blockExponent stage = blockExponent stage ∨
         blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
     let frozen := fun i : ↥E₀.labels =>
       E₀.chargedGridPrimary F order (depth-520) scalar P.secondary band i s step
     let budget := (2:ℝ)^m * (1+value^2) * (shape+tariff H₀)^2 / 2
     let move := exit.atlas.integerPacketTransitionCost exit.window exit.closed exit.inside m
     ∀ (radius : ℝ) (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
     (∀ i : ↥E₀.labels, (E₀.gaussian F order i).law₀.real univ ≤ (mass:ℝ)) →
     (∀ (i : ↥E₀.labels) j, ((F i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
     (∀ (i : ↥E₀.labels) j k, k ≤ depth-520 →
       WeightedJetBound (J-k) w (E₀.equation F i).domain (fun z => (w:ℝ)^k •
         (E₀.sharedTargets F order scalar k).densityRead F E₀ order k scalar i j z) (fees k).2) →
     Real.sqrt mass * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees) ≤ (radius:ℝ) →
     ∀ o, registeredWindowCost m δ (exit.obs o)
       (fun y => (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (frozen i l) (exit.chart o) y) -
         (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) (exit.chart o) y)) ≤
       (physicalMaterialOverlap (n:=n) M L : ℝ) * (materialTensorPullbackPrice m move *
         ((sheets:ℝ) * 11^n * radius^2 * budget))) ∧
    (let sp : 0 < s := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (site.secondary stage).positive _)
     let band : blockExponent stage = blockExponent stage ∨
         blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
     let frozen := fun i : ↥E₀.labels =>
       E₀.chargedGridPrimary F order (depth-520) scalar P.secondary band i s step
     let jac := site.amplitude^((n:ℝ)*P.β)
     let loc := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) =>
       (Fintype.equivFin (E₀.chargedGridIndex F i step)).symm l
     let node := fun i l => physicalLatticeSite (step:ℝ) (loc i l).2.val
     let factor := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) =>
       jac * (((F i.val).packet.density (loc i l).1:ℝ) *
         max 0 (E₀.actualStrength F order (depth-520) scalar i (loc i l).1 s (node i l)))
     let budget := (2:ℝ)^m * (1+value^2) * (shape+tariff H₀)^2 / 2
     let move := exit.atlas.integerPacketTransitionCost exit.window exit.closed exit.inside m
     ∃ (gain : ∀ i l, Fin (atoms i l).count → X → ChartForm X)
       (fee : ∀ i l, Fin (atoms i l).count → ℝ),
     (∀ (i : ↥E₀.labels) l j,
       let e₀ := exit.chart (owner i.val)
       let Z := e₀ '' tsupport (E₀.amplitude F i)
       let q := (atoms i l).weight j * factor i l
       (∀ y ∈ e₀.target, ((atoms i l).positions (prim i l)).chartMean e₀ j y -
         ((atoms i l).positions (frozen i l)).chartMean e₀ j y = gain i l j y) ∧
       ForcingJet m δ univ Z (gain i l j) (fee i l j) ∧ (∀ x u, 0 ≤ gain i l j x u u) ∧
       fee i l j ≤ q * budget ∧
       ∃ (A : X → Y) (ξ : StrongDual ℝ X), ‖ξ‖ ≤ value ∧
         gain i l j = q • registeredJointSlowForm A ξ (node i l) ⟨s,sp⟩ ∧
         let w₀ := GaussianPrimary.offset (node i l) s
         let P₀ := registeredWindowCost m δ Z (A ∘ w₀)
         let P₁ := registeredWindowCost m δ Z (fderiv ℝ A ∘ w₀)
         fee i l j = q * ((2:ℝ)^m * (s^2 * P₁^2 + ‖ξ‖^2 * P₀^2) / 2)) ∧
     (∀ (i : ↥E₀.labels) l, ∑ j, fee i l j ≤
       (E₀.gaussian F order i).law₀.real univ * factor i l * budget) ∧
     ∀ o, registeredWindowCost m δ (exit.obs o)
       (fun y => (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (frozen i l) (exit.chart o) y) -
         (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) (exit.chart o) y)) ≤
       (physicalMaterialOverlap (n:=n) M L : ℝ) * (materialTensorPullbackPrice m move *
         sSup (insert 0 (Set.range (fun i => ∑ l, ∑ j, fee i l j))))) ∧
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
    ∀ (reply : RegisteredPhysicalQuote),
    let radius := reply.mass*reply.intensity
    (reply.withPrimaryCount count slots).PaidFailure (q:=q) tensor dual basis geometry stage m
      count slots det dv power P B K u chosen centers e small g Fout smooth μ hμ hμ₁ failed.state spatialLoss →
    ∀ (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
    (∀ i : ↥E₀.labels, (E₀.gaussian F order i).law₀.real univ ≤ (mass:ℝ)) →
    (∀ (i : ↥E₀.labels) j, ((F i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
    (∀ (i : ↥E₀.labels) j k, k ≤ depth-520 →
      WeightedJetBound (J-k) w (E₀.equation F i).domain (fun z => (w:ℝ)^k •
        (E₀.sharedTargets F order scalar k).densityRead F E₀ order k scalar i j z) (fees k).2) →
    Real.sqrt mass * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees) ≤ (radius:ℝ) →
    shape ≤ (reply.shape:ℝ) → value ≤ (reply.frequency:ℝ) →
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
      (site.amplitude^(2:ℝ)*(reply.error:ℝ)) := by
  intro stage m depth count site R counts observed collars rate value positive rooms T reg w fit F exit
    E₀ kept bumps s step order deg scalar arity layout packets atoms d H₀ δ repair tariff shape cap₀
  classical
  have one : (w:ℝ) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le)
  have smaller (x : M) : Metric.closedBall (F x).center (2*(F x).radius) ⊆
      CenteredGaussianMenu.sourceInterior exit (owner x) :=
    (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_left (fit x) (by norm_num : (0:ℝ) ≤ 2))).trans (collars x)
  have ample (x : M) : 8*(w:ℝ) ≤ (F x).radius := by
    change 8*(w:ℝ) ≤ 32*(w:ℝ)
    linarith only [w.property]
  obtain ⟨within,admitted⟩ := E₀.registered_band_from_flight F order P.secondary
    (site.secondary stage).positive (site.secondary stage).small one kept
    (fun i => smaller i.val) (fun i => ample i.val) (registered_fourth_flight P site.positive site.small)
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
    RegisteredFailedStage.radial_joint_packet_compact (h:=h) (owner:=owner) (tensor:=tensor)
      (metric:=metric) (H:=H) (r:=r)
      (laws:=fun _ => nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (body:=fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
      failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source T rate value positive
      F E₀ w bumps within order scalar i (loc i l).1 (seen i.val)
      (rooms i.val).1 (rooms i.val).2 (admitted i (loc i l).1) (node i l) (hz i l) (atoms i l)
  choose U prim same fullRead using fun i l => (cell i l).2
  have cross (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step)))
      (j : Fin (atoms i l).count) := (fullRead i l j).1.1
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
      let Z := e₀ '' tsupport (E₀.amplitude F i)
      let cap := fun A : X → Y =>
        let w₀ := GaussianPrimary.offset B₀.center B₀.width
        let P₀ := registeredWindowCost m δ Z (A ∘ w₀)
        let P₁ := registeredWindowCost m δ Z (fderiv ℝ A ∘ w₀)
        (2:ℝ)^m * ((B₀.width:ℝ)^2 * P₁^2 + ‖B₀.frequency‖^2 * P₀^2) / 2
      ∃ (V : X → ChartForm X) (bill : ℝ),
        (∀ x ∈ tsupport V, ∀ k : Fin n, |(x-z) k| ≤ s*4) ∧
        ForcingJet H₀ ⟨s,sp⟩ univ univ V
          (q * ((2:ℝ)^H₀ * (1+value^2) * (shape+tariff H₀)^2 / 2)) ∧
        (∀ y ∈ e₀.target, ((atoms i l).positions (prim i l)).chartMean e₀ j y -
          ((atoms i l).positions (frozen i l)).chartMean e₀ j y = V y) ∧
        ForcingJet m δ univ Z V bill ∧ (∀ x u, 0 ≤ V x u u) ∧
        bill ≤ q * ((2:ℝ)^m * (1+value^2) * (shape+tariff H₀)^2 / 2) ∧
        ∃ (A : X → Y) (ξ : StrongDual ℝ X), ‖ξ‖ ≤ value ∧
          V = q • registeredJointSlowForm A ξ z ⟨s,sp⟩ ∧
          let w₀ := GaussianPrimary.offset z s
          let P₀ := registeredWindowCost m δ Z (A ∘ w₀)
          let P₁ := registeredWindowCost m δ Z (fderiv ℝ A ∘ w₀)
          bill = q * ((2:ℝ)^m * (s^2 * P₁^2 + ‖ξ‖^2 * P₀^2) / 2) := by
    intro a z θ e₀ G Q plan good active B₀ mask sm T₀ U₀ strength q Z cap
    have held : tsupport (E₀.amplitude F i) ⊆ e₀.source := by
      rw [((E₀.amplitude_data F).1 i).2.2.1]
      exact (E₀.subordinate i).trans inter_subset_left
    have compact : IsCompact Z :=
      (isClosed_tsupport _).isCompact.image_of_continuousOn (e₀.continuousOn.mono held)
    let A := registeredCoreProfile U₀ false - registeredCoreProfile T₀ false
    let slow := registeredJointSlowForm A B₀.frequency B₀.center B₀.width
    have gainRadius (x : X) (hx : x ∈ tsupport (q • slow)) : ‖x-z‖ ≤ s*4 := by
      let y := GaussianPrimary.offset z s
      have region : tsupport A ⊆ Metric.closedBall (0:X) 4 := (fullRead i l j).1.2
      have mem : y x ∈ tsupport A := by
        by_contra out
        have gone : A =ᶠ[𝓝 (y x)] 0 := notMem_tsupport_iff_eventuallyEq.mp out
        have dead : ∀ᶠ p in 𝓝 (y x), A p = 0 ∧ fderiv ℝ A p = 0 := by
          filter_upwards [gone,gone.fderiv (𝕜:=ℝ)] with p hp hd
          exact ⟨hp,by simpa using hd⟩
        have sy : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
        have here : ContinuousAt y x := sy.continuous.continuousAt
        have van : slow =ᶠ[𝓝 x] 0 := by
          filter_upwards [here.eventually dead] with t ht
          ext u v : 2
          change registeredJointSlowForm A B₀.frequency z ⟨s,sp⟩ t u v = 0
          rw [registered_joint_slow_apply]
          dsimp only [y] at ht
          simp [ht.1,ht.2]
        exact (notMem_tsupport_iff_eventuallyEq.mpr van)
          (tsupport_smul_subset_right (fun _ : X => q) slow hx)
      have size : ‖y x‖ ≤ 4 := by
        simpa only [Metric.mem_closedBall,dist_zero_right] using region mem
      have back : s • y x = x-z := smul_inv_smul₀ sp.ne' _
      rw [← back,norm_smul,Real.norm_of_nonneg sp.le]
      exact mul_le_mul_of_nonneg_left size sp.le
    have liveGain (x : X) (hx : x ∈ tsupport (q • slow)) (k : Fin n) :
        |(x-z) k| ≤ s*4 :=
      (PiLp.norm_apply_le (x-z) k).trans (gainRadius x hx)
    obtain ⟨formula,nn,jet,_⟩ := registered_joint_diagonal_price B₀ U₀ mask sm
      (read i l j).1 (cross i l j) m δ Z compact
    have jp : 0 ≤ jac := Real.rpow_nonneg site.positive.le _
    have sn : 0 ≤ strength := mul_nonneg ((F i.val).packet.density a).property (le_max_left _ _)
    have hq : 0 ≤ q := mul_nonneg ((atoms i l).positive j).le (mul_nonneg jp sn)
    have seenZ : z ∈ site.obs (owner i.val) := seen i.val (hz i l)
    have floor := RegisteredFailedStage.radial_slow_floor failed smooth hμ hμ₁ P geometry
      phase₀ wave₀ source (owner i.val) z seenZ
    have hess := RegisteredFailedStage.radial_joint_hessian_at_order failed smooth hμ hμ₁ P
      geometry phase₀ wave₀ source (owner i.val) z seenZ
    have grade : m ≤ H₀ := by unfold H₀ quarticFeedbackOrder; omega
    have fitδ : s^2 = (δ:ℝ) := by
      rw [delta]
      exact Real.sq_sqrt δ.property.le
    obtain ⟨_,_,_,_,_,fast,_,exactBound,uniformBound⟩ :=
      E₀.registered_joint_actual_cap (K:=repair) (W:=weightL) (α:=α) F order i a (rooms i.val).1 rate value positive
        (rooms i.val).2 P.secondary band (site.secondary stage).positive (site.secondary stage).small
        (admitted i a) w within bumps z (hz i l) θ U₀ m H₀ grade (cell i l).1 ha δ Z compact
        floor hess (read i l j).1 fitδ
    obtain ⟨_,_,_,_,_,_,_,_,wideBound⟩ :=
      E₀.registered_joint_actual_cap (K:=repair) (W:=weightL) (α:=α) F order i a (rooms i.val).1 rate value positive
        (rooms i.val).2 P.secondary band (site.secondary stage).positive (site.secondary stage).small
        (admitted i a) w within bumps z (hz i l) θ U₀ H₀ H₀ (le_refl _) (cell i l).1 ha δ Z compact
        floor hess (read i l j).1 fitδ
    have wide := (registered_joint_column_width B₀ U₀ mask sm (read i l j).1 H₀ univ hq).increase
      (mul_le_mul_of_nonneg_left wideBound hq)
    have uniform : q * cap A ≤ q * ((2:ℝ)^m * (1+value^2) * (shape+tariff H₀)^2 / 2) :=
      mul_le_mul_of_nonneg_left (exactBound.trans uniformBound) hq
    have scaled := ForcingJet.scale isOpen_univ (subset_univ Z) q jet
    rw [abs_of_nonneg hq] at scaled
    refine ⟨q • slow,q * cap A,liveGain,wide,?_,scaled,fun x u => mul_nonneg hq (nn x u),uniform,
      A,B₀.frequency,fast,rfl,rfl⟩
    intro y hy
    have home : U₀.chart = e₀ := by
      obtain ⟨_,_,_,_,_,srcEq,_⟩ := read i l j
      exact congrArg exit.chart srcEq
    have atU : y ∈ U₀.chart.target := by rw [home]; exact hy
    ext u v : 2
    change ((atoms i l).positions (prim i l)).chartMean e₀ j y u v -
      ((atoms i l).positions (frozen i l)).chartMean e₀ j y u v = q * slow y u v
    have fresh : ((atoms i l).positions (prim i l)).chartMean e₀ j y u v = q *
        chargedMaskedGram U₀ (fun _ => 1) (primaryOffset U₀.center U₀.width y) u v := by
      rw [← home]
      exact (read i l j).2.2.2.2.1 y atU u v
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
    let w₀ := primaryOffset B₀.center B₀.width y
    have old : ((atoms i l).positions (frozen i l)).chartMean e₀ j y u v =
        q * chargedMaskedGram B₀ mask w₀ u v := by
      have back : B₀.center + (B₀.width:ℝ) • w₀ = y := by
        dsimp only [w₀,primaryOffset]
        rw [smul_inv_smul₀ B₀.width.property.ne',add_comm,sub_add_cancel]
      have gram : registeredJointPairGram T₀.nativeReal T₀.nativeImag
          (B₀.center + (B₀.width:ℝ) • w₀) u v = chargedMaskedGram B₀ mask w₀ u v :=
        (Endpoint.charged_masked_native_estimate B₀ mask sm w₀ u v).1
      rw [back] at gram
      rw [← gram,← square]
      exact registered_joint_chart_gram T₀ ((atoms i l).positions (frozen i l)) j amp fr fi y hy u v
    rw [fresh,old,← mul_sub]
    exact congrArg (q * ·) (formula y u v)
  choose gain angleFee reach broad terms using gridGain
  have unitδ : (δ:ℝ) ≤ 1 := Real.rpow_le_one exit.positive.le exit.small exit.exponent_nonneg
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
  have diagonalLive := E₀.registered_joint_diagonal_aggregate_live F order m step w δ unitδ bumps
    atoms frozen prim gain angleFee heldBoth
    (fun i l j => (terms i l j).1) (fun i l j => (terms i l j).2.1)
  let cost := fun i => ∑ l, ∑ j, angleFee i l j
  have top := ((Set.finite_range cost).insert 0).bddAbove
  have diagonalLocal := diagonalLive (sSup (insert 0 (range cost)))
    (le_csSup top (Set.mem_insert _ _)) (by
      intro i x _
      refine le_trans ?_ (le_csSup top (Or.inr ⟨i,rfl⟩) : cost i ≤ _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun l _ _ => Finset.sum_nonneg fun j _ => (terms i l j).2.1.budget.2.1))
  let factor := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) =>
    jac * (((F i.val).packet.density (loc i l).1:ℝ) *
      max 0 (E₀.actualStrength F order (depth-520) scalar i (loc i l).1 s (node i l)))
  let budget := (2:ℝ)^m * (1+value^2) * (shape+tariff H₀)^2 / 2
  have massCost (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) :
      ∑ j, angleFee i l j ≤ (E₀.gaussian F order i).law₀.real univ * factor i l * budget := by
    calc
      _ ≤ ∑ j, (atoms i l).weight j * factor i l * budget :=
        Finset.sum_le_sum fun j _ => (terms i l j).2.2.2.1
      _ = _ := by rw [← Finset.sum_mul,← Finset.sum_mul,(atoms i l).mass]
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
  refine ⟨prim,?_,?_,⟨gain,angleFee,terms,massCost,diagonalLocal⟩,src,t,widths,located,idents,nonneg,re,im,data,fee,?_⟩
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
    have budgetNN : 0 ≤ budget₀ := by
      dsimp only [budget₀]
      positivity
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
      (fun i l j => (terms i l j).1) paidWidth ?_
    intro i y live active
    refine E₀.registered_joint_live_flat F i step ⟨site.amplitude,site.positive⟩ P.β
      (s:=s) (radius:=radius) (sheets:=sheets) (angles:=fun l => (atoms i l).count)
      (counts i.val) budgetNN y live (bill i) smallρ rfl ?_ (fun l _ => cellPrice i l)
    intro l hl k
    obtain ⟨j,hj⟩ := active l hl
    exact (reach i l j y hj k).trans_eq (mul_comm s 4)
  · intro band₀ frozen₀ budget₀ move₀ radius J fees mass sheet lawBound sheetsBound prices bound
    have jacNN : 0 ≤ jac := Real.rpow_nonneg site.positive.le _
    have budgetNN : 0 ≤ budget := by
      dsimp only [budget]
      positivity
    have cellPrice (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) :
        ∑ j, angleFee i l j ≤ jac * (radius:ℝ)^2 * budget := by
      let a := (loc i l).1
      have hs := registered_placed_strength F E₀ i order (depth-520) J scalar a
        ⟨s,sp⟩ w within (node i l) (hz i l) fees (prices i a)
      have area := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) bound 2
      rw [mul_pow,Real.sq_sqrt mass.property,
        Real.sq_sqrt (mul_nonneg sheet.property ((le_max_left _ _).trans hs))] at area
      refine (massCost i l).trans (mul_le_mul_of_nonneg_right ?_ budgetNN)
      dsimp only [factor]
      rw [mul_left_comm _ jac]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ area) jacNN
      exact mul_le_mul (lawBound i)
        (mul_le_mul (sheetsBound i a) hs (le_max_left _ _) sheet.property)
        (mul_nonneg ((F i.val).packet.density a).property (le_max_left _ _)) mass.property
    have smallρ : site.amplitude^P.β ≤ 1 :=
      Real.rpow_le_one site.positive.le site.small P.beta_pos.le
    refine diagonalLive ((sheets:ℝ) * 11^n * radius^2 * budget) (by positivity) ?_
    intro i y _
    let live := Finset.univ.filter (fun l => ∃ j, y ∈ tsupport (gain i l j))
    refine E₀.registered_joint_live_flat F i step ⟨site.amplitude,site.positive⟩ P.β
      (s:=s) (radius:=radius) (sheets:=sheets) (angles:=fun l => (atoms i l).count)
      (counts i.val) budgetNN y live (angleFee i) smallρ rfl ?_ (fun l _ => cellPrice i l)
    intro l hl k
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hl).2
    exact (reach i l j y hj k).trans_eq (mul_comm s 4)
  intro reply radius paid J fees mass sheet lawBound sheetsBound prices bound profile frequency
  have intensity (a : Fin W.weight.count) : t a ≤ (radius:ℝ)^2 := by
    have cap := E₀.charged_grid_atomic_intensity_le F order (depth-520) J scalar (roomAt a)
      (pick a).1 ⟨s,sp⟩ w within (center a) (hc a) fees (prices _ _) mass sheet
      (lawBound _) (sheetsBound _ _) (atom a) (angle a)
    exact cap.trans (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) bound 2)
  let ε := site.amplitude^(2:ℝ)*(reply.error:ℝ)
  by_cases failure : ∃ a, RegisteredJointExcess (src a) m δ cap₀ ε
  · exact Or.inr failure
  left
  have both := RegisteredFailedStage.radial_room_secondary_reweight (q:=q) (h:=h) (owner:=owner)
    (spatialLoss:=spatialLoss) (metric:=metric) (H:=H) (r:=r) failed smooth hμ hμ₁ P geometry
    phase₀ wave₀ tensor dual basis C sheets slots det dv power reply B K u paid R counts T reg fit
    E₀ bumps order deg scalar arity layout packets prim src t widths located intensity data
    (fun a => by exact_mod_cast (show ((data a).profile:ℝ) ≤ (reply.shape:ℝ) from
      (fee a).1.trans profile)) (fun a => (fee a).2.trans frequency) (by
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
        have εp : 0 ≤ ε := mul_nonneg (Real.rpow_nonneg site.positive.le _) reply.error.property
        have localPrice := registered_joint_test (src a) m δ cap₀ ε εp central capAt
          (fun bad => failure ⟨a,bad⟩) x hx u₀ v₀
        refine ⟨(src a).chart.target,(src a).chart.open_target,(src a).target hx,?_⟩
        exact localPrice.increase (by unfold ε; exact le_of_eq (by ring))) re im
  refine ⟨both.1,?_⟩
  intro grid₁ index₁ key₁ mult nn fresh W₁ t₁ ρ₁
  obtain ⟨re₁,im₁,buy₁⟩ := both.2 mult nn
  refine ⟨re₁,im₁,?_⟩
  intro charge
  apply buy₁
  rcases charge with exactCaps | ⟨upper,paid₂⟩
  · exact exactCaps
  intro a
  have cap := E₀.charged_grid_atomic_intensity_le F order (depth-520) J scalar (roomAt a)
    (pick a).1 ⟨s,sp⟩ w within (center a) (hc a) fees (prices _ _) mass sheet
    (lawBound _) (sheetsBound _ _) (atom a) (angle a)
  exact registered_joint_weight_intensity (nn (key₁ a)) (upper (key₁ a))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) cap paid₂

#print axioms RegisteredFailedStage.radial_joint_grid_weighted

set_option maxHeartbeats 23000000 in
theorem RegisteredFailedStage.radial_joint_grid_live
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    {q : ℕ} {Idx V : Type*} [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ V)
    (C sheets slots : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (B K u : ℝ)
    {spatialLoss : ℕ}
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let count := registeredCoarseCount n C M L sheets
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
    let repair := registeredJointConstant (M:=M) (n:=n) (L:=L) H₀
    let tariff := fun N : ℕ => (2:ℝ)^(N+1)*materialNativeAmplitudePrice exit.atlas
      ⟨exit.window,exit.closed,exit.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let shape := tariff H₀ + repair*((1+value)*tariff (H₀+1)*weightL/α)
    let cap₀ := registeredKPrice (max m 2) shape value (max 1 weightL) μ
    ∃ prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      GlobalSamplingPrimary ((F i.val).packet.commonBody) n M,
    (let band : blockExponent stage = blockExponent stage ∨
         blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
     let frozen := fun i : ↥E₀.labels =>
       E₀.chargedGridPrimary F order (depth-520) scalar P.secondary band i s step
     let budget := (2:ℝ)^m * (1+value^2) * (shape+tariff H₀)^2 / 2
     let move := exit.atlas.integerPacketTransitionCost exit.window exit.closed exit.inside m
     ∀ (radius : ℝ) (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
     (∀ i : ↥E₀.labels, (E₀.gaussian F order i).law₀.real univ ≤ (mass:ℝ)) →
     (∀ (i : ↥E₀.labels) j, ((F i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
     (∀ (i : ↥E₀.labels) j k, k ≤ depth-520 →
       WeightedJetBound (J-k) w (E₀.equation F i).domain (fun z => (w:ℝ)^k •
         (E₀.sharedTargets F order scalar k).densityRead F E₀ order k scalar i j z) (fees k).2) →
     Real.sqrt mass * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees) ≤ (radius:ℝ) →
     ∀ o, registeredWindowCost m δ (exit.obs o)
       (fun y => (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (frozen i l) (exit.chart o) y) -
         (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) (exit.chart o) y)) ≤
       (physicalMaterialOverlap (n:=n) M L : ℝ) * (materialTensorPullbackPrice m move *
         ((sheets:ℝ) * 11^n * radius^2 * budget))) ∧
    (let sp : 0 < s := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (site.secondary stage).positive _)
     let band : blockExponent stage = blockExponent stage ∨
         blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
     let frozen := fun i : ↥E₀.labels =>
       E₀.chargedGridPrimary F order (depth-520) scalar P.secondary band i s step
     let jac := site.amplitude^((n:ℝ)*P.β)
     let loc := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) =>
       (Fintype.equivFin (E₀.chargedGridIndex F i step)).symm l
     let node := fun i l => physicalLatticeSite (step:ℝ) (loc i l).2.val
     let factor := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) =>
       jac * (((F i.val).packet.density (loc i l).1:ℝ) *
         max 0 (E₀.actualStrength F order (depth-520) scalar i (loc i l).1 s (node i l)))
     let budget := (2:ℝ)^m * (1+value^2) * (shape+tariff H₀)^2 / 2
     let move := exit.atlas.integerPacketTransitionCost exit.window exit.closed exit.inside m
     ∃ (gain : ∀ i l, Fin (atoms i l).count → X → ChartForm X)
       (fee : ∀ i l, Fin (atoms i l).count → ℝ),
     (∀ (i : ↥E₀.labels) l j,
       let e₀ := exit.chart (owner i.val)
       let Z := e₀ '' tsupport (E₀.amplitude F i)
       let q := (atoms i l).weight j * factor i l
       (∀ y ∈ e₀.target, ((atoms i l).positions (prim i l)).chartMean e₀ j y -
         ((atoms i l).positions (frozen i l)).chartMean e₀ j y = gain i l j y) ∧
       ForcingJet m δ univ Z (gain i l j) (fee i l j) ∧ (∀ x u, 0 ≤ gain i l j x u u) ∧
       fee i l j ≤ q * budget ∧
       ∃ (A : X → Y) (ξ : StrongDual ℝ X), ‖ξ‖ ≤ value ∧
         gain i l j = q • registeredJointSlowForm A ξ (node i l) ⟨s,sp⟩ ∧
         let w₀ := GaussianPrimary.offset (node i l) s
         let P₀ := registeredWindowCost m δ Z (A ∘ w₀)
         let P₁ := registeredWindowCost m δ Z (fderiv ℝ A ∘ w₀)
         fee i l j = q * ((2:ℝ)^m * (s^2 * P₁^2 + ‖ξ‖^2 * P₀^2) / 2)) ∧
     (∀ (i : ↥E₀.labels) l, ∑ j, fee i l j ≤
       (E₀.gaussian F order i).law₀.real univ * factor i l * budget) ∧
     ∀ o, registeredWindowCost m δ (exit.obs o)
       (fun y => (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (frozen i l) (exit.chart o) y) -
         (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) (exit.chart o) y)) ≤
       (physicalMaterialOverlap (n:=n) M L : ℝ) * (materialTensorPullbackPrice m move *
         sSup (insert 0 (Set.range (fun i => ∑ l, ∑ j, fee i l j))))) ∧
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
    ∀ (reply : RegisteredPhysicalQuote),
    let radius := reply.mass*reply.intensity
    (reply.withPrimaryCount count slots).PaidFailure (q:=q) tensor dual basis geometry stage m
      count slots det dv power P B K u chosen centers e small g Fout smooth μ hμ hμ₁ failed.state spatialLoss →
    ∀ (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
    (∀ i : ↥E₀.labels, (E₀.gaussian F order i).law₀.real univ ≤ (mass:ℝ)) →
    (∀ (i : ↥E₀.labels) j, ((F i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
    (∀ (i : ↥E₀.labels) j k, k ≤ depth-520 →
      WeightedJetBound (J-k) w (E₀.equation F i).domain (fun z => (w:ℝ)^k •
        (E₀.sharedTargets F order scalar k).densityRead F E₀ order k scalar i j z) (fees k).2) →
    Real.sqrt mass * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees) ≤ (radius:ℝ) →
    shape ≤ (reply.shape:ℝ) → value ≤ (reply.frequency:ℝ) →
    (W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
        site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
          (site.fourthExit stage).δ 11 11)) ∨
    ∃ a, RegisteredJointExcess (src a) m δ cap₀
      (site.amplitude^(2:ℝ)*(reply.error:ℝ)) := by
  intro stage m depth count site R counts observed collars rate value positive rooms T reg w fit F exit
    E₀ kept bumps s step order deg scalar arity layout packets atoms d H₀ δ repair tariff shape cap₀
  obtain ⟨prim,_,live,priced,src,t,widths,located,idents,nn,re,im,data,fee,buy⟩ := RegisteredFailedStage.radial_joint_grid_weighted
    (q:=q) (h:=h) (spatialLoss:=spatialLoss) (owner:=owner) (metric:=metric) (H:=H) (r:=r)
    failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source tensor dual basis C sheets slots
    det dv power B K u R counts observed collars rate value positive rooms T reg fit E₀ kept bumps
    order deg scalar arity layout packets
  refine ⟨prim,live,priced,src,t,widths,located,idents,nn,re,im,data,fee,?_⟩
  intro reply radius paid J fees mass sheet lawBound sheetsBound prices bound profile frequency
  exact (buy reply paid J fees mass sheet lawBound sheetsBound prices bound profile frequency).imp
    (fun good => good.1) id

#print axioms RegisteredFailedStage.radial_joint_grid_live

set_option maxHeartbeats 11500000 in
theorem RegisteredFailedStage.radial_joint_grid_priced
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    {q : ℕ} {Idx V : Type*} [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ V)
    (C sheets slots : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (B K u : ℝ)
    {spatialLoss : ℕ}
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let count := registeredCoarseCount n C M L sheets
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
    let repair := registeredJointConstant (M:=M) (n:=n) (L:=L) H₀
    let tariff := fun N : ℕ => (2:ℝ)^(N+1)*materialNativeAmplitudePrice exit.atlas
      ⟨exit.window,exit.closed,exit.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let shape := tariff H₀ + repair*((1+value)*tariff (H₀+1)*weightL/α)
    let cap₀ := registeredKPrice (max m 2) shape value (max 1 weightL) μ
    ∃ prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      GlobalSamplingPrimary ((F i.val).packet.commonBody) n M,
    (let sp : 0 < s := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (site.secondary stage).positive _)
     let band : blockExponent stage = blockExponent stage ∨
         blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
     let frozen := fun i : ↥E₀.labels =>
       E₀.chargedGridPrimary F order (depth-520) scalar P.secondary band i s step
     let jac := site.amplitude^((n:ℝ)*P.β)
     let loc := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) =>
       (Fintype.equivFin (E₀.chargedGridIndex F i step)).symm l
     let node := fun i l => physicalLatticeSite (step:ℝ) (loc i l).2.val
     let factor := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex F i step))) =>
       jac * (((F i.val).packet.density (loc i l).1:ℝ) *
         max 0 (E₀.actualStrength F order (depth-520) scalar i (loc i l).1 s (node i l)))
     let budget := (2:ℝ)^m * (1+value^2) * (shape+tariff H₀)^2 / 2
     let move := exit.atlas.integerPacketTransitionCost exit.window exit.closed exit.inside m
     ∃ (gain : ∀ i l, Fin (atoms i l).count → X → ChartForm X)
       (fee : ∀ i l, Fin (atoms i l).count → ℝ),
     (∀ (i : ↥E₀.labels) l j,
       let e₀ := exit.chart (owner i.val)
       let Z := e₀ '' tsupport (E₀.amplitude F i)
       let q := (atoms i l).weight j * factor i l
       (∀ y ∈ e₀.target, ((atoms i l).positions (prim i l)).chartMean e₀ j y -
         ((atoms i l).positions (frozen i l)).chartMean e₀ j y = gain i l j y) ∧
       ForcingJet m δ univ Z (gain i l j) (fee i l j) ∧ (∀ x u, 0 ≤ gain i l j x u u) ∧
       fee i l j ≤ q * budget ∧
       ∃ (A : X → Y) (ξ : StrongDual ℝ X), ‖ξ‖ ≤ value ∧
         gain i l j = q • registeredJointSlowForm A ξ (node i l) ⟨s,sp⟩ ∧
         let w₀ := GaussianPrimary.offset (node i l) s
         let P₀ := registeredWindowCost m δ Z (A ∘ w₀)
         let P₁ := registeredWindowCost m δ Z (fderiv ℝ A ∘ w₀)
         fee i l j = q * ((2:ℝ)^m * (s^2 * P₁^2 + ‖ξ‖^2 * P₀^2) / 2)) ∧
     (∀ (i : ↥E₀.labels) l, ∑ j, fee i l j ≤
       (E₀.gaussian F order i).law₀.real univ * factor i l * budget) ∧
     ∀ o, registeredWindowCost m δ (exit.obs o)
       (fun y => (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (frozen i l) (exit.chart o) y) -
         (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) (exit.chart o) y)) ≤
       (physicalMaterialOverlap (n:=n) M L : ℝ) * (materialTensorPullbackPrice m move *
         sSup (insert 0 (Set.range (fun i => ∑ l, ∑ j, fee i l j))))) ∧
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
    ∀ (reply : RegisteredPhysicalQuote),
    let radius := reply.mass*reply.intensity
    (reply.withPrimaryCount count slots).PaidFailure (q:=q) tensor dual basis geometry stage m
      count slots det dv power P B K u chosen centers e small g Fout smooth μ hμ hμ₁ failed.state spatialLoss →
    ∀ (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
    (∀ i : ↥E₀.labels, (E₀.gaussian F order i).law₀.real univ ≤ (mass:ℝ)) →
    (∀ (i : ↥E₀.labels) j, ((F i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
    (∀ (i : ↥E₀.labels) j k, k ≤ depth-520 →
      WeightedJetBound (J-k) w (E₀.equation F i).domain (fun z => (w:ℝ)^k •
        (E₀.sharedTargets F order scalar k).densityRead F E₀ order k scalar i j z) (fees k).2) →
    Real.sqrt mass * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees) ≤ (radius:ℝ) →
    shape ≤ (reply.shape:ℝ) → value ≤ (reply.frequency:ℝ) →
    (W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
        site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
          (site.fourthExit stage).δ 11 11)) ∨
    ∃ a, RegisteredJointExcess (src a) m δ cap₀
      (site.amplitude^(2:ℝ)*(reply.error:ℝ)) := by
  intro stage m depth count site R counts observed collars rate value positive rooms T reg w fit F exit
    E₀ kept bumps s step order deg scalar arity layout packets atoms d H₀ δ repair tariff shape cap₀
  obtain ⟨prim,_,rest⟩ := RegisteredFailedStage.radial_joint_grid_live
    (q:=q) (h:=h) (spatialLoss:=spatialLoss) (owner:=owner) (metric:=metric) (H:=H) (r:=r)
    failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source tensor dual basis C sheets slots
    det dv power B K u R counts observed collars rate value positive rooms T reg fit E₀ kept bumps
    order deg scalar arity layout packets
  exact ⟨prim,rest⟩

#print axioms RegisteredFailedStage.radial_joint_grid_priced

set_option maxHeartbeats 36000000 in
/-- Assemble the same repaired fields in the actual fourth-exit grid.
The choices precede the comparison with the quoted prices. If the
secondary estimate fails, exhibit a strict jet excess at a specific
address, with the actual derivative, order, and both directions. -/
theorem RegisteredFailedStage.radial_joint_grid
    {weightL α : ℝ} (ha : 0 < α)
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    {q : ℕ} {Idx V : Type*} [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ V)
    (C sheets slots : ℕ) (det : Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (B K u : ℝ)
    {spatialLoss : ℕ}
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let count := registeredCoarseCount n C M L sheets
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
    let repair := registeredJointConstant (M:=M) (n:=n) (L:=L) H₀
    let tariff := fun N : ℕ => (2:ℝ)^(N+1)*materialNativeAmplitudePrice exit.atlas
      ⟨exit.window,exit.closed,exit.inside⟩ (N+1)*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let shape := tariff H₀ + repair*((1+value)*tariff (H₀+1)*weightL/α)
    let cap₀ := registeredKPrice (max m 2) shape value (max 1 weightL) μ
    ∃ prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      GlobalSamplingPrimary ((F i.val).packet.commonBody) n M,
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
    ∀ (reply : RegisteredPhysicalQuote),
    let radius := reply.mass*reply.intensity
    (reply.withPrimaryCount count slots).PaidFailure (q:=q) tensor dual basis geometry stage m
      count slots det dv power P B K u chosen centers e small g Fout smooth μ hμ hμ₁ failed.state spatialLoss →
    ∀ (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
    (∀ i : ↥E₀.labels, (E₀.gaussian F order i).law₀.real univ ≤ (mass:ℝ)) →
    (∀ (i : ↥E₀.labels) j, ((F i.val).packet.density j:ℝ) ≤ (sheet:ℝ)) →
    (∀ (i : ↥E₀.labels) j k, k ≤ depth-520 →
      WeightedJetBound (J-k) w (E₀.equation F i).domain (fun z => (w:ℝ)^k •
        (E₀.sharedTargets F order scalar k).densityRead F E₀ order k scalar i j z) (fees k).2) →
    Real.sqrt mass * Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee (depth-520) 0 fees) ≤ (radius:ℝ) →
    shape ≤ (reply.shape:ℝ) → value ≤ (reply.frequency:ℝ) →
    (W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
        site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
          (site.fourthExit stage).δ 11 11)) ∨
    ∃ a, RegisteredJointExcess (src a) m δ cap₀
      (site.amplitude^(2:ℝ)*(reply.error:ℝ)) := by
  intro stage m depth count site R counts observed collars rate value positive rooms T reg w fit F exit
    E₀ kept bumps s step order deg scalar arity layout packets atoms d H₀ δ repair tariff shape cap₀
  obtain ⟨prim,_,rest⟩ := RegisteredFailedStage.radial_joint_grid_priced
    (q:=q) (h:=h) (spatialLoss:=spatialLoss) (owner:=owner) (metric:=metric) (H:=H) (r:=r)
    failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source tensor dual basis C sheets slots
    det dv power B K u R counts observed collars rate value positive rooms T reg fit E₀ kept bumps
    order deg scalar arity layout packets
  exact ⟨prim,rest⟩

#print axioms RegisteredFailedStage.radial_joint_grid

theorem registered_gauge_coordinate_cost (N : ℕ) (δ : Pos) (z : X) (r : ℝ)
    (wide : (δ:ℝ) ≤ r) (Z : Set X) (compact : IsCompact Z)
    (cover : Z ⊆ Metric.closedBall z r) :
    registeredWindowCost N δ Z (fun x => x-z) ≤ r := by
  let B := Metric.closedBall z r
  have h : ForcingJet N δ univ B (fun x => x-z) (r*1) := by
    apply registered_gauge_primitive N δ z r wide univ isOpen_univ (subset_univ B)
      _ (contDiff_id.sub contDiff_const).contDiffOn (sub_self _)
    apply ForcingJet.congr isOpen_univ (subset_univ B)
      ((ForcingJet.const (ContinuousLinearMap.id ℝ X)).increase ContinuousLinearMap.norm_id_le)
    exact fun x _ => ((hasFDerivAt_id x).sub_const z).fderiv
  rw [mul_one] at h
  exact (registered_window_jet N δ Z univ _ compact isOpen_univ (subset_univ _) h.smooth).2 _
    (registered_trim_jet h (Subset.refl univ) cover)

#print axioms registered_gauge_coordinate_cost

end SupportPrice

end QuarterGauge

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
