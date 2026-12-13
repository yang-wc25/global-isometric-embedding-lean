import CriticalEmbedding.Feedback.JointPacketSchedule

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

set_option maxHeartbeats 72000000 in
/-- Assemble the same repaired fields in the actual fourth-exit grid.
The angular masses and all chart changes are paid by the actual profile
differences before any comparison with a quote. If the
secondary estimate fails, exhibit a strict jet excess at a specific
address and a zero-order witness away from the center with a single unit direction. -/
theorem RegisteredFailedStage.radial_joint_grid_observed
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
      (site.amplitude^(2:ℝ)*(reply.error:ℝ)) ∧
      RegisteredProjectionWitness (src a) (registeredProjectionLevel m (m+(depth-520+1))
        (registeredKPrice (m+(depth-520+1)) shape value (max 1 weightL) μ)
        (site.amplitude^(2:ℝ)*(reply.error:ℝ))) := by
  intro stage m depth count site R counts observed collars rate value positive rooms T reg w fit F exit
    E₀ kept bumps s step order deg scalar arity layout packets atoms d H₀ δ repair tariff shape cap₀
  obtain ⟨prim,grid,live,priced,src,t,widths,located,idents,nn,re,im,data,fee,buy⟩ :=
    RegisteredFailedStage.radial_joint_grid_quote (h:=h) (owner:=owner) (metric:=metric)
      (H:=H) (r:=r) failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source tensor
      sheets slots R counts observed collars rate value positive rooms T reg fit E₀ kept bumps
      order deg scalar arity layout packets
  refine ⟨prim,grid,live,priced,src,t,widths,located,idents,nn,re,im,data,fee,?_⟩
  intro reply radius paid
  have sub : registeredReturnCount n M L sheets*slots ≤ count*slots :=
    Nat.mul_le_mul_right slots (Nat.le_add_right _ _)
  obtain ⟨_,move,last⟩ := RegisteredPhysicalQuote.PaidFailure.primary_prices (spatialLoss:=spatialLoss)
    (q:=q) tensor dual basis geometry stage m count slots det dv power P reply B K u chosen centers
    e small g Fout smooth μ hμ hμ₁ failed.state paid phase₀ wave₀
  exact buy radius reply.frequency reply.shape reply.error
    (registered_joint_subcount_price site.positive sub radius _ move)
    (registered_joint_subcount_price site.positive sub radius _ last)

#print axioms RegisteredFailedStage.radial_joint_grid_observed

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
  obtain ⟨prim,grid,live,priced,src,t,widths,located,idents,nn,re,im,data,fee,buy⟩ := RegisteredFailedStage.radial_joint_grid_observed
    (q:=q) (h:=h) (spatialLoss:=spatialLoss) (owner:=owner) (metric:=metric) (H:=H) (r:=r)
    failed smooth hμ hμ₁ P geometry phase₀ wave₀ ha exp source tensor dual basis C sheets slots
    det dv power B K u R counts observed collars rate value positive rooms T reg fit E₀ kept bumps
    order deg scalar arity layout packets
  refine ⟨prim,grid,live,priced,src,t,widths,located,idents,nn,re,im,data,fee,?_⟩
  intro reply radius paid J fees mass sheet lawBound sheetsBound prices bound profile frequency
  refine (buy reply paid J fees mass sheet lawBound sheetsBound prices bound profile frequency).imp id ?_
  rintro ⟨i,bad,_⟩
  exact ⟨i,bad⟩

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
