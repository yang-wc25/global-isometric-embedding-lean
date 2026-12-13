import CriticalEmbedding.Feedback.ActualGridMoments
import CriticalEmbedding.Feedback.CombinedReturn

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open Correction.Phase1
universe uraw
variable {n q : ℕ} {M : Type uraw} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
open Function Filter IsManifold GaussianPrimary Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))
variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}
section RegisteredActualAdmission
open Installation.PolarGap
open Installation.FirstJetClass
open GlobalEmbedding.Paper.SymmetricSquareNorms Installation.NativeAccelerationJets

set_option maxHeartbeats 90000000 in
/-- A single fine layer with the actual masks. The same masked grid can
be reused for every mass, and the admission cap does not depend on its
norm. No common rule is chosen for an empty room. -/
theorem OriginalTerminalTemplates.registered_mass_initial_jet [DecidableEq L]
    (shell : cbk.originalOuterShell)
    (degree J N count₀ : ℕ) (enough : J ≤ N) (weightL α fee rate value cost coord : ℝ)
    (ha : 0 < α) (rp : 0 < rate) (geometry : MixedPriceGeometry atlas) (M₀ : ℝ≥0) :
    let depth := J+(N+n+1)
    ∃ base limit : ℝ, ∃ nb : 0 ≤ base, ∃ nn : 0 ≤ limit,
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ}, depth+1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (order p budget : ℕ) (scalar : ℝ) (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 →
        depth ≤ budget → part.PhysicalBumps rooms v →
        part.width = (fun y => (rooms y).radius/2) → (∀ y, (rooms y).radius = 32*(v:ℝ)) →
        (∀ i : ↥part.labels, (rooms i.val).packet.count ≤ count₀) →
        (∀ i : ↥part.labels, (part.gaussian rooms order i).law₀.real univ ≤ M₀) →
        (∀ (i : ↥part.labels) a, ((rooms i.val).packet.density a:ℝ) ≤ M₀) →
        (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
        (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds rad rate value) →
        (∀ i : ↥part.labels, ∀ K ⊆ (rooms i.val).packet.window,
          (rooms i.val).packet.JointCoefficientPrice budget v K fee) →
        ∀ arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ,
        ∀ selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1,
        (∀ i : ↥part.labels, ∀ k ≤ J, (rooms i.val).packet.FrozenAngularJets (degree+1+k) cost) →
        1 ≤ coord →
        (∀ i, ‖(nativeMomentEuclidean (fun j=>arity i j+1)).toContinuousLinearMap‖ ≤ coord) →
        (∀ i, ‖(nativeMomentEuclidean (fun j=>arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord) →
        let x := blockExponent failed.stage+2*P.β
        let band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β := Or.inr rfl
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
        (∀ i a, part.admitsBand rooms order P x site.amplitude i a) →
        ∀ (slots : ℕ) (rules : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          RadialFixedMomentPacket (arity i) degree slots),
        let atoms := fun i l => part.radialSiteMomentAtoms rooms order i (arity i) (selected i) (rules i l)
        let Family := ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M
        let grid := fun (prim : Family) (F : ℕ → ℝ) =>
          part.RegisteredMaskedGrid rooms order p scalar step atoms P band prim F
        (∃ (prim : Family) (F : ℕ → ℝ), (∀ k, 0 ≤ F k) ∧ grid prim F) ∧
        ∀ (prim : Family) (F : ℕ → ℝ), grid prim F →
        let loss := (blockExponent failed.stage/2+2*P.β)*(n:ℝ)
        ∀ (target : ℝ) (high : (registered_fine_room_degree P J loss target).choose ≤ degree),
        let threshold := ((registered_fine_room_degree P J loss target).choose_spec
          degree high limit r nn (positive.le.trans small)).choose
        site.amplitude ≤ (threshold:ℝ) →
        let seed := fun j : part.registeredSheetIndex rooms step =>
          part.registeredNormalizedColumn rooms d₀ (atoms j.1 j.2)
            (part.chargedGridPrimary rooms order p scalar P band j.1 d₀ step j.2) (prim j.1 j.2)
        ∀ (B₁ : ℝ) (coeff : part.registeredSheetIndex rooms step → ℝ), 0 < B₁ →
        (∀ i : ↥part.labels, Nonempty (part.chargedGridIndex rooms i step) →
          let idx := Fintype.equivFin (part.chargedGridIndex rooms i step)
          let c := fun j : part.chargedGridIndex rooms i step => physicalLatticeSite (step:ℝ) j.2.val
          let strength := fun j : part.chargedGridIndex rooms i step =>
            part.actualStrength rooms order p scalar i j.1 d₀ (c j)
          let O := (part.equation rooms i).domain
          ∃ mass : Fin (rooms i.val).packet.count → X → ℝ,
            (∀ j, 0 < strength j) ∧ (∀ j, coeff ⟨i,idx j⟩ * strength j = mass j.1 (c j)) ∧
            ∀ a, ForcingJet depth w O O (mass a) B₁) →
        ∀ observer : ↥part.labels,
          WeightedJetBound J w (part.equation rooms observer).domain
            (fun y => ∑ j, coeff j • (seed j).chartRead observer y)
            (B₁ * (‖integerFeedbackStressRead j₀‖ * ((physicalMaterialOverlap (n:=n) M L:ℝ) *
              (materialTensorPullbackPrice J (registeredNodeTransition site J) *
                (registeredRoomAssemblyPrice n*(base+site.amplitude^target)))))) := by
  intro depth
  obtain ⟨base,limit,nb,nn,buy⟩ := OriginalTerminalTemplates.registered_mass_initial_jet_with_prices
    (cbk:=cbk) (parameter:=parameter) shell degree J N count₀ enough weightL α fee rate value cost coord
    ha rp geometry M₀
  refine ⟨base,limit,nb,nn,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P phase wave prices orderCap grade
  exact buy bank failed smooth hμ hμ₁ P phase wave prices (orderCap:=orderCap) (aux:=chosen.block) grade

#print axioms OriginalTerminalTemplates.registered_mass_initial_jet_with_prices
#print axioms OriginalTerminalTemplates.registered_mass_initial_jet



set_option maxHeartbeats 140000000 in
/-- The Neumann iteration uses one installed family, one angular rule at
each actual node and the original registered denominator. The order of
each owner sum pays the following mass. -/
theorem OriginalTerminalTemplates.registered_actual_iterates [DecidableEq L]
    (shell : cbk.originalOuterShell)
    (p q last trunc budget : ℕ)
    (fit : registeredIntegralDepth n q last trunc + p ≤ budget)
    (highBudget : registeredIntegralDepth n q last trunc + 1 ≤ budget)
    (degree count₀ : ℕ) (weightL α fee rate value cost coord : ℝ)
    (ha : 0 < α) (rp : 0 < rate) (geometry : MixedPriceGeometry atlas) (M₀ : ℝ≥0)
    (mpos : 1 ≤ (M₀:ℝ)) :
    let output := fun k : ℕ => if k = trunc then last else registeredIntegralDepth n q last (trunc-(k+1)) + q
    let need := fun k : ℕ => registeredIntegralDepth n q last (trunc-k)
    ∃ base limit : ℕ → ℝ, ∃ nn : ∀ J, 0 ≤ limit J,
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ} {aux : ℕ → TransferBlock}, budget ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (order : ℕ) (scalar : ℝ) (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 →
        part.PhysicalBumps rooms v →
        part.width = (fun y => (rooms y).radius/2) → (∀ y, (rooms y).radius = 32*(v:ℝ)) →
        (∀ i : ↥part.labels, (rooms i.val).packet.count ≤ count₀) →
        (∀ i : ↥part.labels, (part.gaussian rooms order i).law₀.real univ ≤ M₀) →
        (∀ (i : ↥part.labels) a, ((rooms i.val).packet.density a:ℝ) ≤ M₀) →
        (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
        (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds rad rate value) →
        (∀ i : ↥part.labels, ∀ K ⊆ (rooms i.val).packet.window,
          (rooms i.val).packet.JointCoefficientPrice budget v K fee) →
        ∀ arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ,
        ∀ selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1,
        (∀ i : ↥part.labels, ∀ k ≤ budget, (rooms i.val).packet.FrozenAngularJets (degree+1+k) cost) →
        1 ≤ coord →
        (∀ i, ‖(nativeMomentEuclidean (fun j=>arity i j+1)).toContinuousLinearMap‖ ≤ coord) →
        (∀ i, ‖(nativeMomentEuclidean (fun j=>arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord) →
        let x := blockExponent failed.stage+2*P.β
        let band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β := Or.inr rfl
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
        (∀ i a, part.admitsBand rooms order P x site.amplitude i a) →
        ∀ (slots : ℕ) (rules : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          RadialFixedMomentPacket (arity i) degree slots),
        let atoms := fun i l => part.radialSiteMomentAtoms rooms order i (arity i) (selected i) (rules i l)
        let Family := ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M
        let grid := fun (prim : Family) (F : ℕ → ℝ) =>
          part.RegisteredMaskedGrid rooms order p scalar step atoms P band prim F
        ∀ (bound γ slow demandFee : ℝ) (hγ : 0 < γ), 1 ≤ slow →
        ∀ (m₀ : ↥part.labels → ℕ) (name : ∀ i, Fin (m₀ i) ≃ Fin (rooms i.val).packet.count),
        (∀ i, m₀ i ≤ count₀) →
        let O := fun i : ↥part.labels => (part.equation rooms i).domain
        (∀ i z, z ∈ O i → ‖(rooms i.val).packet.templateRaw (name i) z‖ ≤ bound) →
        (∀ i z, z ∈ O i → ∀ a : Fin (m₀ i), ∀ u : X, ‖u‖=1 →
          let template := (rooms i.val).packet.templateRaw (name i) z a
          ∃ b, γ ≤ inner ℝ (template.2.1 (template.1 b)) u) →
        (∀ i, WeightedJetBound budget v (O i) ((rooms i.val).packet.templateRaw (name i)) slow) →
        (∀ o, ForcingJet budget w (site.chart o).target (site.obs o)
          (chartTensorField (site.chart o) site.demand.val) demandFee) →
        ∀ (nativeWidth : {s:ℝ // 0<s}) (unit : ℝ) (meanOrder : ℕ),
        (∀ i : ↥part.labels, (rooms i.val).packet.PhysicalMeanPrice (name i) site (owner i.val)
          meanOrder nativeWidth scalar unit (keepFloor:=true)) →
        let A := fun k => registeredNodeTransition site k
        let ampFee := fun k => materialNativeAmplitudePrice atlas geometry (k+1)
        let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*
          materialSheetPrice (StrongDual ℝ S) n count₀ bound γ hγ k*slow^k)
        let tensorFee := fun k b => materialTensorPullbackPrice k (A k)*
          nativeMaterialCoefficientPrice n count₀ k b (ampFee k) M₀ fee rate value rp
        let reader := ‖integerFeedbackStressRead j₀‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
        let depth := need 0+p
        let initial := ‖integerFeedbackStressRead j₀‖*demandFee
        let price := materialFeedbackPrice initial M₀ reader sheet tensorFee scalar depth
        let fees := fun j : ℕ => ((0:ℝ), sheet (depth-j)*max ‖scalar‖ (price j))
        let entry := ∑ j : Fin (p+1), (fees j.val).2
        let nextFee := fun k : ℕ =>
          let lev := need (k+1)+q
          let hist := materialFeedbackPrice 1 M₀ reader sheet tensorFee 0 lev
          ∑ m : Fin (q+1), sheet (lev-m.val)*max ‖(0:ℝ)‖ (hist m.val)
        ∀ (target : ℝ) (high : registeredIterateDegree P budget target ≤ degree),
        let ceiling := (registered_iterate_threshold P budget target degree high limit nn
          (positive.le.trans small)).choose
        let densityCap := (registered_iterate_density_threshold P.beta_pos p fees).choose
        site.amplitude ≤ min (ceiling:ℝ) (densityCap:ℝ) →
        (∃ (prim : Family) (F : ℕ → ℝ), (∀ k, 0 ≤ F k) ∧ grid prim F) ∧
        ∀ (prim : Family) (F : ℕ → ℝ), grid prim F →
        let seed := fun j : part.registeredSheetIndex rooms step =>
          part.registeredNormalizedColumn rooms d₀ (atoms j.1 j.2)
            (part.chargedGridPrimary rooms order p scalar P band j.1 d₀ step j.2) (prim j.1 j.2)
        let charge := fun k =>
          1+|‖integerFeedbackStressRead j₀‖ * ((physicalMaterialOverlap (n:=n) M L:ℝ) *
            (materialTensorPullbackPrice (output k) (registeredNodeTransition site (output k)) *
              (registeredRoomAssemblyPrice n*(base (output k)+site.amplitude^target))))|
        let ticket := registeredIteratePrice entry charge nextFee
        let I₀ := part.registeredSheetIndex rooms step
        let loc := fun j : I₀ => (Fintype.equivFin (part.chargedGridIndex rooms j.1 step)).symm j.2
        let c := fun j : I₀ => physicalLatticeSite (step:ℝ) (loc j).2.val
        let strength := fun j : I₀ => part.actualStrength rooms order p scalar j.1 (loc j).1 d₀ (c j)
        let row := fun j m (i : ↥part.labels) (a : Fin (rooms i.val).packet.count) =>
          ((seed j).registeredSignedStage rooms part order m).densityRead rooms part order 1 0 i a
        let den := fun j m (i : I₀) => row j m i.1 (loc i).1 (c i)
        let response := fun i j => (d₀:ℝ)^2 * registeredSignedResponse q d₀ den i j
        let term := fun k : ℕ => ((registeredNeumannRow strength response)^k) (fun _ => 1)
        (∀ j, 0 < strength j) ∧
          ∀ k ≤ trunc, ∀ i, WeightedJetBound (output k) w (O i)
            (fun z => ∑ j, term k j • (seed j).chartRead i z)
            ((((d₀:ℝ)^2)^k * ticket k) * charge k) := by

  classical
  intro output need
  choose base limit nb nn buy using fun J : ℕ =>
    OriginalTerminalTemplates.registered_mass_initial_jet_with_prices
      (cbk:=cbk) (parameter:=parameter) shell degree J J count₀ le_rfl weightL α fee rate value
      cost coord ha rp geometry M₀
  refine ⟨base,limit,nn,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P phase wave prices orderCap aux grade flight source site t rad owner rooms part trace seen
    order scalar v width bumps widthEq roomEq counted law masses cut early joint arity selected paid
    one forward backward x band w d₀ τ step admitted slots rules atoms Family grid
    bound γ slow demandFee hγ oneSlow m₀ name number O full «hull» ordinary demand nativeWidth unit
    meanOrder mtj A ampFee sheet tensorFee reader depth initial price fees entry nextFee target high
    ceiling densityCap under
  obtain ⟨depthEq,_,depthBound⟩ := registered_integral_depth_schedule n q last trunc
  have fits (k : ℕ) (hk : k ≤ trunc) : output k + (output k + n + 1) = need k :=
    (depthEq k hk).symm
  have low (k : ℕ) (hk : k ≤ trunc) : output k ≤ budget :=
    (Nat.le_add_right _ _).trans ((fits k hk).le.trans ((depthBound k hk).trans
      ((Nat.le_add_right _ 1).trans highBudget)))
  have install (k : ℕ) (hk : k ≤ trunc) :=
    buy (output k) bank failed smooth hμ hμ₁ P phase wave prices (orderCap:=orderCap) (aux:=aux)
      (show output k+(output k+n+1)+1 ≤ orderCap from by
        rw [fits k hk]
        exact (Nat.add_le_add_right (depthBound k hk) 1).trans (highBudget.trans grade))
      flight source rooms part trace seen order p budget scalar v width
      ((fits k hk).le.trans ((depthBound k hk).trans ((Nat.le_add_right _ 1).trans highBudget)))
      bumps widthEq roomEq counted law masses cut early joint arity selected
      (fun i j hj => paid i j (hj.trans (low k hk))) one forward backward admitted slots rules
  refine ⟨(install 0 (Nat.zero_le _)).1,?_⟩
  intro prim F masked seed charge ticket I₀ loc c strength row den response term
  have within : (w:ℝ) ≤ v := (registered_flight_grid_gain P site rfl v width flight).2.1
  have fine : (d₀:ℝ) = (w:ℝ)*τ := by
    dsimp only [d₀,w,x,τ]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul site.positive.le,
      ← Real.rpow_mul site.positive.le,← Real.rpow_add site.positive]
    congr 1
    ring
  have narrow : (d₀:ℝ) ≤ w := by
    rw [fine]
    exact mul_le_of_le_one_right w.property.le (Real.rpow_le_one site.positive.le site.small P.beta_pos.le)
  have cash : (d₀:ℝ)/(w:ℝ)*physicalSharedTailPrice p fees ≤ 1/2 := by
    rw [fine,mul_div_cancel_left₀ _ w.property.ne']
    exact (registered_iterate_density_threshold P.beta_pos p fees).choose_spec
      site.amplitude site.positive (under.trans (min_le_right _ _))
  have cp (k : ℕ) : 0 < charge k := by dsimp only [charge]; positivity
  refine part.registered_integral_iterate rooms order p q last trunc budget fit step d₀ scalar demandFee
    seed v w within (within.trans bumps.choose_spec.1) bumps count₀ rate value M₀ fee bound γ slow
    rp mpos hγ oneSlow m₀ name number cut early narrow law masses full «hull» ordinary joint
    (fun i => seen i.val) demand nativeWidth unit meanOrder mtj cash charge cp ?_
  intro k hk amount coeff ap data i
  obtain ⟨ready,capLe⟩ := (registered_iterate_threshold P budget target degree high limit nn
    (positive.le.trans small)).choose_spec (output k) (low k hk)
  have unitJet := (install k hk).2 prim F masked target ready
    ((under.trans (min_le_left _ _)).trans capLe) amount coeff ap (by
      rw [fits k hk]
      exact data) i
  let single := ‖integerFeedbackStressRead j₀‖ * ((physicalMaterialOverlap (n:=n) M L:ℝ) *
    (materialTensorPullbackPrice (output k) (registeredNodeTransition site (output k)) *
      (registeredRoomAssemblyPrice n*(base (output k)+site.amplitude^target))))
  have enlarge : amount * single ≤ amount * charge k :=
    mul_le_mul_of_nonneg_left ((le_abs_self single).trans
      (le_add_of_nonneg_left zero_le_one)) ap.le
  exact ⟨unitJet.1.trans enlarge,fun j hj y hy => (unitJet.2 j hj y hy).trans enlarge⟩

#print axioms OriginalTerminalTemplates.registered_actual_iterates

set_option maxHeartbeats 180000000 in
theorem OriginalTerminalTemplates.registered_actual_tail [DecidableEq L]
    (shell : cbk.originalOuterShell)
    (p q last trunc budget : ℕ) (tp : 0 < trunc)
    (fit : registeredIntegralDepth n q last trunc + p ≤ budget)
    (highBudget : registeredIntegralDepth n q last trunc + 1 ≤ budget)
    (degree count₀ : ℕ) (weightL α fee rate value cost coord : ℝ)
    (ha : 0 < α) (rp : 0 < rate) (geometry : MixedPriceGeometry atlas) (M₀ : ℝ≥0)
    (mpos : 1 ≤ (M₀:ℝ)) :
    let output := fun k : ℕ => if k = trunc then last else registeredIntegralDepth n q last (trunc-(k+1)) + q
    let need := fun k : ℕ => registeredIntegralDepth n q last (trunc-k)
    ∃ rightFee : ℝ, ∃ base limit : ℕ → ℝ, ∃ nn : ∀ J, 0 ≤ limit J,
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ} {aux : ℕ → TransferBlock}, budget ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (order : ℕ) (scalar : ℝ) (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 →
        part.PhysicalBumps rooms v →
        part.width = (fun y => (rooms y).radius/2) → (∀ y, (rooms y).radius = 32*(v:ℝ)) →
        (∀ i : ↥part.labels, (rooms i.val).packet.count ≤ count₀) →
        (∀ i : ↥part.labels, (part.gaussian rooms order i).law₀.real univ ≤ M₀) →
        (∀ (i : ↥part.labels) a, ((rooms i.val).packet.density a:ℝ) ≤ M₀) →
        (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
        (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds rad rate value) →
        (∀ i : ↥part.labels, ∀ K ⊆ (rooms i.val).packet.window,
          (rooms i.val).packet.JointCoefficientPrice budget v K fee) →
        ∀ arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ,
        ∀ selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1,
        (∀ i : ↥part.labels, ∀ k ≤ budget, (rooms i.val).packet.FrozenAngularJets (degree+1+k) cost) →
        1 ≤ coord →
        (∀ i, ‖(nativeMomentEuclidean (fun j=>arity i j+1)).toContinuousLinearMap‖ ≤ coord) →
        (∀ i, ‖(nativeMomentEuclidean (fun j=>arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord) →
        let x := blockExponent failed.stage+2*P.β
        let band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β := Or.inr rfl
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
        (∀ i a, part.admitsBand rooms order P x site.amplitude i a) →
        ∀ (slots : ℕ) (rules : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          RadialFixedMomentPacket (arity i) degree slots),
        let atoms := fun i l => part.radialSiteMomentAtoms rooms order i (arity i) (selected i) (rules i l)
        let Family := ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M
        let grid := fun (prim : Family) (F : ℕ → ℝ) =>
          part.RegisteredMaskedGrid rooms order p scalar step atoms P band prim F
        ∀ (bound γ slow demandFee : ℝ) (hγ : 0 < γ), 1 ≤ slow →
        ∀ (m₀ : ↥part.labels → ℕ) (name : ∀ i, Fin (m₀ i) ≃ Fin (rooms i.val).packet.count),
        (∀ i, m₀ i ≤ count₀) →
        let O := fun i : ↥part.labels => (part.equation rooms i).domain
        (∀ i z, z ∈ O i → ‖(rooms i.val).packet.templateRaw (name i) z‖ ≤ bound) →
        (∀ i z, z ∈ O i → ∀ a : Fin (m₀ i), ∀ u : X, ‖u‖=1 →
          let template := (rooms i.val).packet.templateRaw (name i) z a
          ∃ b, γ ≤ inner ℝ (template.2.1 (template.1 b)) u) →
        (∀ i, WeightedJetBound budget v (O i) ((rooms i.val).packet.templateRaw (name i)) slow) →
        (∀ o, ForcingJet budget w (site.chart o).target (site.obs o)
          (chartTensorField (site.chart o) site.demand.val) demandFee) →
        ∀ (nativeWidth : {s:ℝ // 0<s}) (unit : ℝ) (meanOrder : ℕ),
        (∀ i : ↥part.labels, (rooms i.val).packet.PhysicalMeanPrice (name i) site (owner i.val)
          meanOrder nativeWidth scalar unit (keepFloor:=true)) →
        let A := fun k => registeredNodeTransition site k
        let ampFee := fun k => materialNativeAmplitudePrice atlas geometry (k+1)
        let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*
          materialSheetPrice (StrongDual ℝ S) n count₀ bound γ hγ k*slow^k)
        let tensorFee := fun k b => materialTensorPullbackPrice k (A k)*
          nativeMaterialCoefficientPrice n count₀ k b (ampFee k) M₀ fee rate value rp
        let reader := ‖integerFeedbackStressRead j₀‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
        let depth := need 0+p
        let initial := ‖integerFeedbackStressRead j₀‖*demandFee
        let price := materialFeedbackPrice initial M₀ reader sheet tensorFee scalar depth
        let fees := fun j : ℕ => ((0:ℝ), sheet (depth-j)*max ‖scalar‖ (price j))
        let entry := ∑ j : Fin (p+1), (fees j.val).2
        let nextFee := fun k : ℕ =>
          let lev := need (k+1)+q
          let hist := materialFeedbackPrice 1 M₀ reader sheet tensorFee 0 lev
          ∑ m : Fin (q+1), sheet (lev-m.val)*max ‖(0:ℝ)‖ (hist m.val)
        ∀ (target : ℝ) (high : registeredIterateDegree P budget target ≤ degree),
        let ceiling := (registered_iterate_threshold P budget target degree high limit nn
          (positive.le.trans small)).choose
        let densityCap := (registered_iterate_density_threshold P.beta_pos p fees).choose

        let h := site.amplitude
        let η := h^(blockExponent failed.stage/2)
        let F := fun k => registeredGaugeNodePrice k τ
          (registeredNodeSignalPrice site rate value rp (k+1)) value (rightFee/α)
        let unitPrice := fun k => registeredGaugeNodePrice k 1
          (registeredNodeSignalPrice site rate value rp (k+1)) value (rightFee/α)
        let column := fun k => ‖integerFeedbackStressRead j₀‖ * ((M₀:ℝ) *
          ((M₀:ℝ) * |entry| * unitPrice k * registeredNodeObserverPrice site k))
        let hist := materialFeedbackPrice (column q) M₀ reader sheet tensorFee 0 q
        let K := ∑ m : Fin (q+1), |sheet (q-m.val)*max ‖(0:ℝ)‖ (hist m.val)|
        let C := (registeredReturnCount n M L count₀:ℝ)*9^n
        let cn : 0 ≤ C := by dsimp only [C]; positivity
        let kn : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
        let cp : 0 ≤ column last := mul_nonneg (norm_nonneg _) (mul_nonneg M₀.property
          (mul_nonneg (mul_nonneg (mul_nonneg M₀.property (abs_nonneg _))
            (registeredGaugeNodePrice_nonneg _ _ _ _ _)) (registered_node_observer_nonneg site last)))
        h ≤ min (ceiling:ℝ) (densityCap:ℝ) →
        h ≤ ((registered_tail_threshold failed.stage last P.β C K (column last) cn kn cp).choose:ℝ) →
        (∀ price : ℝ, price ≤ h^(-registeredTailLoss failed.stage last P.β) →
          (η^trunc*2)*price ≤ h^(9/8:ℝ)) →
        ∃ prim : Family, grid prim F ∧
        let seed := fun j : part.registeredSheetIndex rooms step =>
          part.registeredNormalizedColumn rooms d₀ (atoms j.1 j.2)
            (part.chargedGridPrimary rooms order p scalar P band j.1 d₀ step j.2) (prim j.1 j.2)
        let charge := fun k =>
          1+|‖integerFeedbackStressRead j₀‖ * ((physicalMaterialOverlap (n:=n) M L:ℝ) *
            (materialTensorPullbackPrice (output k) (registeredNodeTransition site (output k)) *
              (registeredRoomAssemblyPrice n*(base (output k)+site.amplitude^target))))|
        let ticket := registeredIteratePrice entry charge nextFee
        let I₀ := part.registeredSheetIndex rooms step
        let loc := fun j : I₀ => (Fintype.equivFin (part.chargedGridIndex rooms j.1 step)).symm j.2
        let c := fun j : I₀ => physicalLatticeSite (step:ℝ) (loc j).2.val
        let strength := fun j : I₀ => part.actualStrength rooms order p scalar j.1 (loc j).1 d₀ (c j)
        let row := fun j m (i : ↥part.labels) (a : Fin (rooms i.val).packet.count) =>
          ((seed j).registeredSignedStage rooms part order m).densityRead rooms part order 1 0 i a
        let den := fun j m (i : I₀) => row j m i.1 (loc i).1 (c i)
        let response := fun i j => (d₀:ℝ)^2 * registeredSignedResponse q d₀ den i j
        let term := fun k : ℕ => ((registeredNeumannRow strength response)^k) (fun _ => 1)

        let bill := fun k => (((d₀:ℝ)^2)^k * ticket k) * charge k
        (∀ j, 1/2 ≤ strength j ∧ |strength j| ≤ entry) ∧
        0 < η ∧ η < 1/2 ∧ (∀ i, ∑ j, |response i j| ≤ η * strength i) ∧
        (∀ k ≤ trunc, ∀ i, WeightedJetBound (output k) w (O i)
          (fun z => ∑ j, term k j • (seed j).chartRead i z) (bill k)) ∧
        ∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
          (∀ i, u i * strength i = strength i - ∑ j, u j * response i j) ∧
          ∀ i, WeightedJetBound last w (O i) (fun z => ∑ j, u j • (seed j).chartRead i z)
            ((∑ k ∈ Finset.range trunc, bill k) + h^(9/8:ℝ)) := by
  classical
  intro output need
  obtain ⟨rightFee,_,right⟩ := OriginalTerminalTemplates.originalOuterShell.pays_right (cbk:=cbk)
    (parameter:=parameter) shell
  obtain ⟨base,limit,nn,buy⟩ := OriginalTerminalTemplates.registered_actual_iterates
    (cbk:=cbk) (parameter:=parameter) shell p q last trunc budget fit highBudget degree count₀
    weightL α fee rate value cost coord ha rp geometry M₀ mpos
  refine ⟨rightFee,base,limit,nn,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P phase wave prices orderCap aux grade flight source site t rad owner rooms part trace seen
    order scalar v width bumps widthEq roomEq counted law masses cut early joint arity selected paid
    one forward backward x band w d₀ τ step admitted slots rules atoms Family grid
    bound γ slow demandFee hγ oneSlow m₀ name number O full «hull» ordinary demand nativeWidth unit
    meanOrder mtj A ampFee sheet tensorFee reader depth initial price fees entry nextFee target high

    ceiling densityCap h η F unitPrice column hist K C cn kn cp under entered spend
  have within : (w:ℝ) ≤ v := (registered_flight_grid_gain P site rfl v width flight).2.1
  have fine : (d₀:ℝ) = (w:ℝ)*τ := by
    dsimp only [d₀,w,x,τ]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul site.positive.le,
      ← Real.rpow_mul site.positive.le,← Real.rpow_add site.positive]
    congr 1
    ring
  have narrow : (d₀:ℝ) ≤ w := by
    rw [fine]
    exact mul_le_of_le_one_right w.property.le (Real.rpow_le_one site.positive.le site.small P.beta_pos.le)
  have cash : (d₀:ℝ)/(w:ℝ)*physicalSharedTailPrice p fees ≤ 1/2 := by
    rw [fine,mul_div_cancel_left₀ _ w.property.ne']
    exact (registered_iterate_density_threshold P.beta_pos p fees).choose_spec
      site.amplitude site.positive (under.trans (min_le_right _ _))

  have low : 1 ≤ orderCap := by omega
  have floor (i : ↥part.labels) :=
    RegisteredFailedStage.registered_center_jets_with_prices (aux:=aux) failed smooth hμ hμ₁ P geometry phase wave
      (prices.prices failed.stage).2.1 source 0 low (owner i.val) (part.equation rooms i).domain
      (part.equation rooms i).openDomain
      (fun z hz => (rooms i.val).normal.inside ((rooms i.val).packet.inDomain ((rooms i.val).subset hz)))
      (seen i.val)

  obtain ⟨np,prim,masked⟩ := part.registered_gauge_masked_grid rooms
    (fun i => right bank (rooms i.val) (trace i.val)) order p scalar step atoms P band v
    (narrow.trans within) bumps cut rate value rp early weightL α ha admitted (fun i => (floor i).1)
  refine ⟨prim,masked,?_⟩
  intro seed charge ticket I₀ loc c strength row den response term bill
  have iter := (buy bank failed smooth hμ hμ₁ P phase wave prices (orderCap:=orderCap) (aux:=aux)
    grade flight source rooms part trace seen order scalar v width bumps widthEq roomEq counted law
    masses cut early joint arity selected paid one forward backward admitted slots rules bound γ slow
    demandFee hγ oneSlow m₀ name number full «hull» ordinary demand nativeWidth unit meanOrder mtj
    target high under).2 prim F masked
  have oneW : (w:ℝ) ≤ 1 := within.trans bumps.choose_spec.1
  have bounds := part.registered_tail_strength rooms order p q last trunc budget fit step d₀ scalar
    demandFee v w within oneW bumps count₀ rate value M₀ fee bound γ slow rp mpos hγ oneSlow
    m₀ name number cut early narrow law masses full «hull» ordinary joint (fun i => seen i.val)
    demand nativeWidth unit meanOrder mtj cash
  have tauPos : 0 < τ := Real.rpow_pos_of_pos site.positive _
  have tauOne : τ ≤ 1 := Real.rpow_le_one site.positive.le site.small P.beta_pos.le
  have col (k : ℕ) (j : I₀) (i : ↥part.labels) :
      WeightedJetBound k d₀ (O i) (τ^2 • (seed j).chartRead i) (column k) := by
    have same : τ^2 * F k ≤ unitPrice k := by
      dsimp only [F,unitPrice,registeredGaugeNodePrice]
      rw [one_pow,div_one,mul_div_cancel₀ _ (pow_ne_zero _ tauPos.ne')] <;> exact le_rfl
    exact part.registered_tail_column rooms order p scalar step atoms P band prim F masked k (τ^2)
      (unitPrice k) M₀ entry (pow_pos tauPos _) (registeredGaugeNodePrice_nonneg _ _ _ _ _)
      M₀.property law masses (np k) same j (mul_le_of_le_one_right d₀.property.le tauOne)
      (narrow.trans oneW) (bounds j).2 i
  have off := fun j => part.registered_room_masked_off rooms order p scalar step atoms P band prim F masked j
  have enough : q ≤ budget :=
    (Nat.le_add_left _ _).trans (((registered_integral_budget n p q last trunc).2.2 0 tp).trans fit)
  have rowPaid := part.registered_tail_history rooms order q budget enough P step d₀ (column q)
    seed v w within oneW bumps count₀ rate value M₀ fee bound γ slow rp mpos hγ oneSlow m₀ name
    number cut early narrow law masses full «hull» ordinary joint rfl fine counted off (col q)
  obtain ⟨ep,smallη,rowCap,tailCap⟩ :=
    (registered_tail_threshold failed.stage last P.β C K (column last) cn kn cp).choose_spec
      h site.positive site.small entered
  have rows (i) : ∑ j, |response i j| ≤ η * strength i := by
    refine (rowPaid i).trans ?_
    simpa only [C,mul_assoc] using rowCap (strength i) (bounds i).1
  refine ⟨bounds,ep,smallη,rows,iter.2,?_⟩
  apply part.registered_tail_read rooms last trunc P step d₀ v w rfl narrow bumps count₀ counted
    seed off (column last) η cp ep.le smallη (col last) strength response iter.1 rows bill
  · intro k hk i
    have out : output k = need (k+1)+q :=
      (registered_integral_depth_schedule n q last trunc).2.1 k hk
    have le : last ≤ output k := by
      rw [out]
      exact (registered_tail_depth n q last _).trans (Nat.le_add_right _ _)
    have old := iter.2 k hk.le i
    exact ⟨old.1,fun j hj => old.2 j (hj.trans le)⟩
  · rw [show (w:ℝ)/(d₀:ℝ) = 1/τ by rw [fine]; field_simp [w.property.ne',tauPos.ne'],
      mul_left_comm _ (η^trunc*2)]
    apply spend
    simpa only [C,mul_assoc] using tailCap

#print axioms OriginalTerminalTemplates.registered_actual_tail

open Installation.NativeAccelerationJets
set_option maxHeartbeats 230000000 in
/-- The positive solution and the corrected mean use exactly the radial rules
and masks of the failed state. The local scalar budgets include the lattice,
Taylor, angular and omitted polynomial terms at every signed degree. -/
theorem OriginalTerminalTemplates.registered_actual_combined [DecidableEq L]
    (shell : cbk.originalOuterShell)
    (p q N Ngrid trunc budget : ℕ) (tp : 0 < trunc)
    (fit : registeredIntegralDepth n q (N+q+5) trunc + p ≤ budget)
    (highBudget : registeredIntegralDepth n q (N+q+5) trunc + 1 ≤ budget)
    (degree count₀ : ℕ) (weightL α fee rate value cost coord : ℝ)
    (ha : 0 < α) (rp : 0 < rate) (geometry : MixedPriceGeometry atlas) (M₀ : ℝ≥0)
    (mpos : 1 ≤ (M₀:ℝ)) :
    let output := fun k : ℕ => if k = trunc then (N+q+5) else registeredIntegralDepth n q (N+q+5) (trunc-(k+1)) + q
    let need := fun k : ℕ => registeredIntegralDepth n q (N+q+5) (trunc-k)
    ∃ rightFee : ℝ, ∃ base limit : ℕ → ℝ, ∃ nn : ∀ J, 0 ≤ limit J,
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ} {aux : ℕ → TransferBlock}, budget ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (order : ℕ) (scalar : ℝ) (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 →
        part.PhysicalBumps rooms v →
        part.width = (fun y => (rooms y).radius/2) → (∀ y, (rooms y).radius = 32*(v:ℝ)) →
        (∀ i : ↥part.labels, (rooms i.val).packet.count ≤ count₀) →
        (∀ i : ↥part.labels, (part.gaussian rooms order i).law₀.real univ ≤ M₀) →
        (∀ (i : ↥part.labels) a, ((rooms i.val).packet.density a:ℝ) ≤ M₀) →
        (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
        (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds rad rate value) →
        (∀ i : ↥part.labels, ∀ K ⊆ (rooms i.val).packet.window,
          (rooms i.val).packet.JointCoefficientPrice budget v K fee) →
        ∀ arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ,
        ∀ selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1,
        (∀ i : ↥part.labels, ∀ k ≤ budget, (rooms i.val).packet.FrozenAngularJets (degree+1+k) cost) →
        1 ≤ coord →
        (∀ i, ‖(nativeMomentEuclidean (fun j=>arity i j+1)).toContinuousLinearMap‖ ≤ coord) →
        (∀ i, ‖(nativeMomentEuclidean (fun j=>arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord) →
        let x := blockExponent failed.stage+2*P.β
        let band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β := Or.inr rfl
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
        (∀ i a, part.admitsBand rooms order P x site.amplitude i a) →
        ∀ (slots : ℕ) (rules : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          RadialFixedMomentPacket (arity i) degree slots),
        let atoms := fun i l => part.radialSiteMomentAtoms rooms order i (arity i) (selected i) (rules i l)
        let Family := ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M
        let grid := fun (prim : Family) (F : ℕ → ℝ) =>
          part.RegisteredMaskedGrid rooms order p scalar step atoms P band prim F
        ∀ (bound γ slow demandFee : ℝ) (hγ : 0 < γ), 1 ≤ slow →
        ∀ (m₀ : ↥part.labels → ℕ) (name : ∀ i, Fin (m₀ i) ≃ Fin (rooms i.val).packet.count),
        (∀ i, m₀ i ≤ count₀) →
        let O := fun i : ↥part.labels => (part.equation rooms i).domain
        (∀ i z, z ∈ O i → ‖(rooms i.val).packet.templateRaw (name i) z‖ ≤ bound) →
        (∀ i z, z ∈ O i → ∀ a : Fin (m₀ i), ∀ u : X, ‖u‖=1 →
          let template := (rooms i.val).packet.templateRaw (name i) z a
          ∃ b, γ ≤ inner ℝ (template.2.1 (template.1 b)) u) →
        (∀ i, WeightedJetBound budget v (O i) ((rooms i.val).packet.templateRaw (name i)) slow) →
        (∀ o, ForcingJet budget w (site.chart o).target (site.obs o)
          (chartTensorField (site.chart o) site.demand.val) demandFee) →
        ∀ (nativeWidth : {s:ℝ // 0<s}) (unit : ℝ) (meanOrder : ℕ),
        (∀ i : ↥part.labels, (rooms i.val).packet.PhysicalMeanPrice (name i) site (owner i.val)
          meanOrder nativeWidth scalar unit (keepFloor:=true)) →
        let A := fun k => registeredNodeTransition site k
        let ampFee := fun k => materialNativeAmplitudePrice atlas geometry (k+1)
        let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*
          materialSheetPrice (StrongDual ℝ S) n count₀ bound γ hγ k*slow^k)
        let tensorFee := fun k b => materialTensorPullbackPrice k (A k)*
          nativeMaterialCoefficientPrice n count₀ k b (ampFee k) M₀ fee rate value rp
        let reader := ‖integerFeedbackStressRead j₀‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
        let depth := need 0+p
        let initial := ‖integerFeedbackStressRead j₀‖*demandFee
        let price := materialFeedbackPrice initial M₀ reader sheet tensorFee scalar depth
        let fees := fun j : ℕ => ((0:ℝ), sheet (depth-j)*max ‖scalar‖ (price j))
        let entry := ∑ j : Fin (p+1), (fees j.val).2
        let nextFee := fun k : ℕ =>
          let lev := need (k+1)+q
          let hist := materialFeedbackPrice 1 M₀ reader sheet tensorFee 0 lev
          ∑ m : Fin (q+1), sheet (lev-m.val)*max ‖(0:ℝ)‖ (hist m.val)
        ∀ (target : ℝ) (high : registeredIterateDegree P budget target ≤ degree),
        let ceiling := (registered_iterate_threshold P budget target degree high limit nn
          (positive.le.trans small)).choose
        let densityCap := (registered_iterate_density_threshold P.beta_pos p fees).choose

        let h := site.amplitude
        let η := h^(blockExponent failed.stage/2)
        let F := fun k => registeredGaugeNodePrice k τ
          (registeredNodeSignalPrice site rate value rp (k+1)) value (rightFee/α)
        let unitPrice := fun k => registeredGaugeNodePrice k 1
          (registeredNodeSignalPrice site rate value rp (k+1)) value (rightFee/α)
        let column := fun k => ‖integerFeedbackStressRead j₀‖ * ((M₀:ℝ) *
          ((M₀:ℝ) * |entry| * unitPrice k * registeredNodeObserverPrice site k))
        let hist := materialFeedbackPrice (column q) M₀ reader sheet tensorFee 0 q
        let K := ∑ m : Fin (q+1), |sheet (q-m.val)*max ‖(0:ℝ)‖ (hist m.val)|
        let C := (registeredReturnCount n M L count₀:ℝ)*9^n
        let cn : 0 ≤ C := by dsimp only [C]; positivity
        let kn : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
        let cp : 0 ≤ column (N+q+5) := mul_nonneg (norm_nonneg _) (mul_nonneg M₀.property
          (mul_nonneg (mul_nonneg (mul_nonneg M₀.property (abs_nonneg _))
            (registeredGaugeNodePrice_nonneg _ _ _ _ _)) (registered_node_observer_nonneg site (N+q+5))))
        h ≤ min (ceiling:ℝ) (densityCap:ℝ) →
        h ≤ ((registered_tail_threshold failed.stage (N+q+5) P.β C K (column (N+q+5)) cn kn cp).choose:ℝ) →
        (∀ price : ℝ, price ≤ h^(-registeredTailLoss failed.stage (N+q+5) P.β) →
          (η^trunc*2)*price ≤ h^(9/8:ℝ)) →
        ∃ prim : Family, grid prim F ∧
        let seed := fun j : part.registeredSheetIndex rooms step =>
          part.registeredNormalizedColumn rooms d₀ (atoms j.1 j.2)
            (part.chargedGridPrimary rooms order p scalar P band j.1 d₀ step j.2) (prim j.1 j.2)
        let charge := fun k =>
          1+|‖integerFeedbackStressRead j₀‖ * ((physicalMaterialOverlap (n:=n) M L:ℝ) *
            (materialTensorPullbackPrice (output k) (registeredNodeTransition site (output k)) *
              (registeredRoomAssemblyPrice n*(base (output k)+site.amplitude^target))))|
        let ticket := registeredIteratePrice entry charge nextFee
        let I₀ := part.registeredSheetIndex rooms step
        let loc := fun j : I₀ => (Fintype.equivFin (part.chargedGridIndex rooms j.1 step)).symm j.2
        let c := fun j : I₀ => physicalLatticeSite (step:ℝ) (loc j).2.val
        let strength := fun j : I₀ => part.actualStrength rooms order p scalar j.1 (loc j).1 d₀ (c j)
        let row := fun j m (i : ↥part.labels) (a : Fin (rooms i.val).packet.count) =>
          ((seed j).registeredSignedStage rooms part order m).densityRead rooms part order 1 0 i a
        let den := fun j m (i : I₀) => row j m i.1 (loc i).1 (c i)
        let response := fun i j => (d₀:ℝ)^2 * registeredSignedResponse q d₀ den i j
        let term := fun k : ℕ => ((registeredNeumannRow strength response)^k) (fun _ => 1)

        let bill := fun k => (((d₀:ℝ)^2)^k * ticket k) * charge k
        (∀ j, 1/2 ≤ strength j ∧ |strength j| ≤ entry) ∧
        0 < η ∧ η < 1/2 ∧ (∀ i, ∑ j, |response i j| ≤ η * strength i) ∧
        (∀ k ≤ trunc, ∀ i, WeightedJetBound (output k) w (O i)
          (fun z => ∑ j, term k j • (seed j).chartRead i z) (bill k)) ∧
        ∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
          (∀ i, u i * strength i = strength i - ∑ j, u j * response i j) ∧

          let total := (∑ k ∈ Finset.range trunc, bill k) + h^(9/8:ℝ)
          let last := N+q+5
          let T := part.registeredAggregateTarget rooms seed u
          let W := fun m => T.registeredWeightedStage rooms part order d₀ m
          let tick := materialFeedbackPrice total M₀ reader sheet tensorFee 0 last
          let denFee := fun m => ((d₀:ℝ)/(w:ℝ))^m *
            (sheet (last-m)*max ‖(0:ℝ)‖ (tick m))
          let δ : {s : ℝ // 0<s} := ⟨(d₀:ℝ)^2,pow_pos d₀.property _⟩
          (∀ i, WeightedJetBound last w (O i) (T.chartRead i) total) ∧
          (∀ (m : Fin (q+1)) (i : ↥part.labels) (p₀ p₁ : Fin n),
            let Z := Metric.ball (rooms i.val).center (part.width i.val/2)
            let diff := (W m.val).registeredOwnerDifference rooms part order p (q-m.val) scalar
              P band step i (atoms i) (site.chart (owner i.val))
            JetBudget N δ Z Z (fun z => diff z (nativeSlotBasis n p₀) (nativeSlotBasis n p₁))
              (part.registeredOwnerFee rooms i N (q-m.val) Ngrid count₀ rate value rp (arity i)
                P band degree cost coord p₀ p₁ w v step M₀ (denFee m.val) fee)) ∧
          ∃ fields : Fin (q+1) → ↥part.labels → QuarticMeanField n M,
            (∀ j i, tsupport (fields j i).field ⊆ tsupport (part.amplitude rooms i)) ∧
            (∀ j, part.PlacedMaterialGerms rooms order 1 0
              (T.registeredSignedStage rooms part order j.val).tensorField (fields j)) ∧
            let normal := finiteNormalMean Finset.univ (fun j : Fin (q+1) =>
              registeredSignedMeanScale ((d₀:ℝ)^j.val) (finiteNormalMean Finset.univ (fields j)))
            let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
            let frozen := fun i => part.chargedGridPrimary rooms order p scalar P band i d₀ step
            ∀ o : L,
              let ob := site.chart o
              let changed := chartTensorField ob (part.registeredGridTensor rooms order step atoms fresh).val
              let original := chartTensorField ob (part.registeredGridTensor rooms order step atoms frozen).val
              let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
                (registeredSignedMeanScale ((d₀:ℝ)^2) normal).field)
              let residual := fun z => (d₀:ℝ)^2 • ∑ m : Fin (q+1), ∑ i : ↥part.labels,
                (W m.val).registeredOwnerDifference rooms part order p (q-m.val) scalar
                  P band step i (atoms i) ob z
              let localFee := fun (m : Fin (q+1)) (b : ↥part.labels × Fin n × Fin n) =>
                part.registeredOwnerFee rooms b.1 N (q-m.val) Ngrid count₀ rate value rp (arity b.1)
                  P band degree cost coord b.2.1 b.2.2 w v step M₀ (denFee m.val) fee
              let transFee := site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
              let chargeAt := fun m => (physicalMaterialOverlap (n:=n) M L:ℝ) *
                (materialTensorPullbackPrice N transFee *
                  (registeredRoomAssemblyPrice n * registeredOwnerCap (localFee m)))
              ForcingJet N δ ob.target (site.obs o) (changed - original + strain)
                ((d₀:ℝ)^2 * ∑ m, chargeAt m) ∧
              EqOn (changed - original + strain) residual ob.target ∧
              ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - original + strain) ob.target)
                (iteratedFDerivWithin ℝ k residual ob.target) ob.target := by
  classical
  intro output need
  obtain ⟨rightFee,base,limit,nn,buy⟩ := OriginalTerminalTemplates.registered_actual_tail
    (cbk:=cbk) (parameter:=parameter) shell p q (N+q+5) trunc budget tp fit highBudget degree count₀
    weightL α fee rate value cost coord ha rp geometry M₀ mpos
  refine ⟨rightFee,base,limit,nn,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P phase wave prices orderCap aux grade flight source site t rad owner rooms part trace seen
    order scalar v width bumps widthEq roomEq counted law masses cut early joint arity selected paid
    one forward backward x band w d₀ τ step admitted slots rules atoms Family grid
    bound γ slow demandFee hγ oneSlow m₀ name number O full «hull» ordinary demand nativeWidth unit
    meanOrder mtj A ampFee sheet tensorFee reader depth initial price fees entry nextFee target high

    ceiling densityCap h η F unitPrice column hist K C cn kn cp under entered spend
  have within : (w:ℝ) ≤ v := (registered_flight_grid_gain P site rfl v width flight).2.1
  have fine : (d₀:ℝ) = (w:ℝ)*τ := by
    dsimp only [d₀,w,x,τ]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul site.positive.le,
      ← Real.rpow_mul site.positive.le,← Real.rpow_add site.positive]
    congr 1
    ring
  have narrow : (d₀:ℝ) ≤ w := by
    rw [fine]
    exact mul_le_of_le_one_right w.property.le (Real.rpow_le_one site.positive.le site.small P.beta_pos.le)
  have cash : (d₀:ℝ)/(w:ℝ)*physicalSharedTailPrice p fees ≤ 1/2 := by
    rw [fine,mul_div_cancel_left₀ _ w.property.ne']
    exact (registered_iterate_density_threshold P.beta_pos p fees).choose_spec
      site.amplitude site.positive (under.trans (min_le_right _ _))

  obtain ⟨prim,masked,bounds,ep,smallη,rows,iters,u,pos,close,solve,initialJet⟩ :=
    buy bank failed smooth hμ hμ₁ P phase wave prices (orderCap:=orderCap) (aux:=aux) grade flight
      source rooms part trace seen order scalar v width bumps widthEq roomEq counted law masses cut
      early joint arity selected paid one forward backward admitted slots rules bound γ slow demandFee
      hγ oneSlow m₀ name number full «hull» ordinary demand nativeWidth unit meanOrder mtj target high
      under entered spend
  refine ⟨prim,masked,?_⟩
  intro seed charge ticket I₀ loc c strength row den response term bill
  refine ⟨bounds,ep,smallη,rows,iters,u,pos,close,solve,?_⟩
  intro total last T W tick denFee δ
  obtain ⟨fields,support,germ,identity⟩ := part.registered_aggregate_correction rooms order step atoms prim
    p q scalar P band u (fun j => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (bounds j).1) pos solve
  have enough : last ≤ budget :=
    (registered_tail_depth n q last trunc).trans ((Nat.le_add_right _ _).trans fit)
  have oneW : (w:ℝ) ≤ 1 := within.trans bumps.choose_spec.1
  have floor := part.registered_return_floor rooms order p q last trunc budget fit step d₀ scalar
    demandFee v w within oneW bumps count₀ rate value M₀ fee bound γ slow rp mpos hγ oneSlow
    m₀ name number cut early narrow law masses full «hull» ordinary joint (fun i => seen i.val)
    demand nativeWidth unit meanOrder mtj cash
  have narrowJoint (j : ℕ) (hj : j ≤ budget) (i : ↥part.labels) (Z)
      (hz : Z ⊆ (rooms i.val).packet.window) :
      (rooms i.val).packet.JointCoefficientPrice j w Z fee := by
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ B₀ k l coeff germ b
    exact registered_integral_reduce hj within (joint i Z hz k l coeff germ b)
  have jets := T.registered_signed_source_jets rooms part order last total v w within oneW bumps
    site.smallScale count₀ rate value M₀ fee bound γ slow rp mpos hγ oneSlow m₀ name number cut early
    law masses full «hull» (fun i => registered_integral_reduce enough within (ordinary i))
    (narrowJoint last enough) (by
      intro i
      rw [T.registered_signed_zero rooms part order]
      exact initialJet i)
  have localPaid : (∀ (m : Fin (q+1)) (i : ↥part.labels) (p₀ p₁ : Fin n),
            let Z := Metric.ball (rooms i.val).center (part.width i.val/2)
            let diff := (W m.val).registeredOwnerDifference rooms part order p (q-m.val) scalar
              P band step i (atoms i) (site.chart (owner i.val))
            JetBudget N δ Z Z (fun z => diff z (nativeSlotBasis n p₀) (nativeSlotBasis n p₁))
              (part.registeredOwnerFee rooms i N (q-m.val) Ngrid count₀ rate value rp (arity i)
                P band degree cost coord p₀ p₁ w v step M₀ (denFee m.val) fee)) := by
    intro m i p₀ p₁ Z diff
    have ord : N+(q-m.val)+5 = last-m.val := by dsimp only [last]; omega
    have capN : N ≤ budget := by dsimp only [last] at enough; omega
    have ratio : (step:ℝ) ≤ d₀ := mul_le_of_le_one_right d₀.property.le
      (Real.rpow_le_one site.positive.le site.small P.beta_pos.le)
    refine (W m.val).registered_owner_remainder rooms part order p (q-m.val) N Ngrid scalar i count₀
      (counted i) (cut i) rate value rp (early i) (arity i) (selected i) P band (admitted i)
      degree slots cost coord (fun j hj => paid i j (hj.trans capN)) one (forward i) (backward i)
      p₀ p₁ w v step oneW within bumps M₀ (denFee m.val) fee mpos (rules i) (law i) (masses i)
      ?_ (narrowJoint _ (ord.le.trans ((Nat.sub_le _ _).trans enough)) i) narrow ratio (floor i)
    intro a
    rw [ord]
    exact T.registered_weighted_stage_price rooms part order m.val (last-m.val) i a w d₀ narrow _
      ((jets m.val (by dsimp only [last]; omega) i).2 a)

  refine ⟨initialJet,localPaid,fields,support,germ,?_⟩
  intro normal fresh frozen o ob changed original strain residual localFee transFee chargeAt
  refine ⟨?_,identity o⟩
  have smallD := narrow.trans oneW
  have oneδ : (δ:ℝ) ≤ 1 := pow_le_one₀ d₀.property.le smallD
  have obs : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  let rowField := fun (m : Fin (q+1)) z => ∑ i : ↥part.labels,
    (W m.val).registeredOwnerDifference rooms part order p (q-m.val) scalar P band step i (atoms i) ob z
  have rowJet (m : Fin (q+1)) :
      ForcingJet N δ ob.target (site.obs o) (rowField m) (chargeAt m) :=
    (W m.val).registered_owner_transfer rooms part order p (q-m.val) N scalar P band step v δ bumps
      oneδ atoms (localFee m) (localPaid m) o
  have sum := ForcingJet.sum ob.open_target obs Finset.univ rowField chargeAt (fun m _ => rowJet m)
  have scaled := ForcingJet.scale ob.open_target obs ((d₀:ℝ)^2) sum
  rw [abs_of_nonneg (sq_nonneg _)] at scaled
  exact ForcingJet.congr ob.open_target obs scaled (identity o).1

#print axioms OriginalTerminalTemplates.registered_actual_combined

set_option maxHeartbeats 350000000 in
/-- On the same positive table the correction has a uniform jet error of order
9/8. The grid count is charged at the fine spacing; each signed stage
keeps its factor of τ outside the lattice and Taylor estimates. -/
theorem OriginalTerminalTemplates.registered_actual_small [DecidableEq L]
    (shell : cbk.originalOuterShell)
    (p q N Ngrid trunc budget : ℕ) (tp : 0 < trunc)
    (fit : registeredIntegralDepth n q (N+q+5) trunc + p ≤ budget)
    (highBudget : registeredIntegralDepth n q (N+q+5) trunc + 1 ≤ budget)
    (degree count₀ : ℕ) (weightL α fee rate value cost coord : ℝ)
    (ha : 0 < α) (rp : 0 < rate) (geometry : MixedPriceGeometry atlas) (M₀ : ℝ≥0)
    (mpos : 1 ≤ (M₀:ℝ)) :
    let output := fun k : ℕ => if k = trunc then (N+q+5) else registeredIntegralDepth n q (N+q+5) (trunc-(k+1)) + q
    let need := fun k : ℕ => registeredIntegralDepth n q (N+q+5) (trunc-k)
    ∃ rightFee : ℝ, ∃ base limit : ℕ → ℝ, ∃ nn : ∀ J, 0 ≤ limit J,
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ} {aux : ℕ → TransferBlock}, budget ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (order : ℕ) (scalar : ℝ) (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 →
        part.PhysicalBumps rooms v →
        part.width = (fun y => (rooms y).radius/2) → (∀ y, (rooms y).radius = 32*(v:ℝ)) →
        (∀ i : ↥part.labels, (rooms i.val).packet.count ≤ count₀) →
        (∀ i : ↥part.labels, (part.gaussian rooms order i).law₀.real univ ≤ M₀) →
        (∀ (i : ↥part.labels) a, ((rooms i.val).packet.density a:ℝ) ≤ M₀) →
        (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
        (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds rad rate value) →
        (∀ i : ↥part.labels, ∀ K ⊆ (rooms i.val).packet.window,
          (rooms i.val).packet.JointCoefficientPrice budget v K fee) →
        ∀ arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ,
        ∀ selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1,
        (∀ i : ↥part.labels, ∀ k ≤ budget, (rooms i.val).packet.FrozenAngularJets (degree+1+k) cost) →
        1 ≤ coord →
        (∀ i, ‖(nativeMomentEuclidean (fun j=>arity i j+1)).toContinuousLinearMap‖ ≤ coord) →
        (∀ i, ‖(nativeMomentEuclidean (fun j=>arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord) →
        let x := blockExponent failed.stage+2*P.β
        let band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β := Or.inr rfl
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
        (∀ i a, part.admitsBand rooms order P x site.amplitude i a) →
        ∀ (slots : ℕ) (rules : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          RadialFixedMomentPacket (arity i) degree slots),
        let atoms := fun i l => part.radialSiteMomentAtoms rooms order i (arity i) (selected i) (rules i l)
        let Family := ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M
        let grid := fun (prim : Family) (F : ℕ → ℝ) =>
          part.RegisteredMaskedGrid rooms order p scalar step atoms P band prim F
        ∀ (bound γ slow demandFee : ℝ) (hγ : 0 < γ), 1 ≤ slow →
        ∀ (m₀ : ↥part.labels → ℕ) (name : ∀ i, Fin (m₀ i) ≃ Fin (rooms i.val).packet.count),
        (∀ i, m₀ i ≤ count₀) →
        let O := fun i : ↥part.labels => (part.equation rooms i).domain
        (∀ i z, z ∈ O i → ‖(rooms i.val).packet.templateRaw (name i) z‖ ≤ bound) →
        (∀ i z, z ∈ O i → ∀ a : Fin (m₀ i), ∀ u : X, ‖u‖=1 →
          let template := (rooms i.val).packet.templateRaw (name i) z a
          ∃ b, γ ≤ inner ℝ (template.2.1 (template.1 b)) u) →
        (∀ i, WeightedJetBound budget v (O i) ((rooms i.val).packet.templateRaw (name i)) slow) →
        (∀ o, ForcingJet budget w (site.chart o).target (site.obs o)
          (chartTensorField (site.chart o) site.demand.val) demandFee) →
        ∀ (nativeWidth : {s:ℝ // 0<s}) (unit : ℝ) (meanOrder : ℕ),
        (∀ i : ↥part.labels, (rooms i.val).packet.PhysicalMeanPrice (name i) site (owner i.val)
          meanOrder nativeWidth scalar unit (keepFloor:=true)) →
        let A := fun k => registeredNodeTransition site k
        let ampFee := fun k => materialNativeAmplitudePrice atlas geometry (k+1)
        let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*
          materialSheetPrice (StrongDual ℝ S) n count₀ bound γ hγ k*slow^k)
        let tensorFee := fun k b => materialTensorPullbackPrice k (A k)*
          nativeMaterialCoefficientPrice n count₀ k b (ampFee k) M₀ fee rate value rp
        let reader := ‖integerFeedbackStressRead j₀‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
        let depth := need 0+p
        let initial := ‖integerFeedbackStressRead j₀‖*demandFee
        let price := materialFeedbackPrice initial M₀ reader sheet tensorFee scalar depth
        let fees := fun j : ℕ => ((0:ℝ), sheet (depth-j)*max ‖scalar‖ (price j))
        let entry := ∑ j : Fin (p+1), (fees j.val).2
        let nextFee := fun k : ℕ =>
          let lev := need (k+1)+q
          let hist := materialFeedbackPrice 1 M₀ reader sheet tensorFee 0 lev
          ∑ m : Fin (q+1), sheet (lev-m.val)*max ‖(0:ℝ)‖ (hist m.val)
        let target : ℝ := 0
        ∀ (high : registeredIterateDegree P budget target ≤ degree)
          (higher : 9/8 < P.β*((q:ℝ)+1)),
        q+1 ≤ Ngrid →
        ((blockExponent failed.stage/2+2*P.β)*(n:ℝ)) + P.β*((q:ℝ)+1) ≤ P.β*((degree:ℝ)+1) →
        let ceiling := (registered_iterate_threshold P budget target degree high limit nn
          (positive.le.trans small)).choose
        let densityCap := (registered_iterate_density_threshold P.beta_pos p fees).choose

        let h := site.amplitude
        let η := h^(blockExponent failed.stage/2)
        let F := fun k => registeredGaugeNodePrice k τ
          (registeredNodeSignalPrice site rate value rp (k+1)) value (rightFee/α)
        let unitPrice := fun k => registeredGaugeNodePrice k 1
          (registeredNodeSignalPrice site rate value rp (k+1)) value (rightFee/α)
        let column := fun k => ‖integerFeedbackStressRead j₀‖ * ((M₀:ℝ) *
          ((M₀:ℝ) * |entry| * unitPrice k * registeredNodeObserverPrice site k))
        let hist := materialFeedbackPrice (column q) M₀ reader sheet tensorFee 0 q
        let K := ∑ m : Fin (q+1), |sheet (q-m.val)*max ‖(0:ℝ)‖ (hist m.val)|
        let C := (registeredReturnCount n M L count₀:ℝ)*9^n
        let cn : 0 ≤ C := by dsimp only [C]; positivity
        let kn : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
        let cp : 0 ≤ column (N+q+5) := mul_nonneg (norm_nonneg _) (mul_nonneg M₀.property
          (mul_nonneg (mul_nonneg (mul_nonneg M₀.property (abs_nonneg _))
            (registeredGaugeNodePrice_nonneg _ _ _ _ _)) (registered_node_observer_nonneg site (N+q+5))))
        let charge := fun k =>
          1+|‖integerFeedbackStressRead j₀‖ * ((physicalMaterialOverlap (n:=n) M L:ℝ) *
            (materialTensorPullbackPrice (output k) (registeredNodeTransition site (output k)) *
              (registeredRoomAssemblyPrice n*(base (output k)+site.amplitude^target))))|
        let ticket := registeredIteratePrice entry charge nextFee
        let total := (∑ k ∈ Finset.range trunc, |ticket k * charge k|) + 1
        let last := N+q+5
        let tick := materialFeedbackPrice total M₀ reader sheet tensorFee 0 last
        let denFee := fun m => sheet (last-m)*max ‖(0:ℝ)‖ (tick m)
        let uniform := fun (m : Fin (q+1)) (b : Fin n × Fin n) =>
          registeredOwnerLimit N (q-m.val) Ngrid count₀ rate value rp P band degree cost coord
            b.1 b.2 M₀ (denFee m.val) fee (ampFee N) r
        let transFee := atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside N
        let chargeAt := fun m => (physicalMaterialOverlap (n:=n) M L:ℝ) *
          (materialTensorPullbackPrice N transFee *
            (registeredRoomAssemblyPrice n * registeredOwnerCap (uniform m)))
        h ≤ ((registered_return_threshold higher (∑ m, |chargeAt m|)).choose:ℝ) →
        h ≤ min (ceiling:ℝ) (densityCap:ℝ) →
        h ≤ ((registered_tail_threshold failed.stage (N+q+5) P.β C K (column (N+q+5)) cn kn cp).choose:ℝ) →
        (∀ price : ℝ, price ≤ h^(-registeredTailLoss failed.stage (N+q+5) P.β) →
          (η^trunc*2)*price ≤ h^(9/8:ℝ)) →
        ∃ prim : Family, grid prim F ∧
        let seed := fun j : part.registeredSheetIndex rooms step =>
          part.registeredNormalizedColumn rooms d₀ (atoms j.1 j.2)
            (part.chargedGridPrimary rooms order p scalar P band j.1 d₀ step j.2) (prim j.1 j.2)
        let I₀ := part.registeredSheetIndex rooms step
        let loc := fun j : I₀ => (Fintype.equivFin (part.chargedGridIndex rooms j.1 step)).symm j.2
        let c := fun j : I₀ => physicalLatticeSite (step:ℝ) (loc j).2.val
        let strength := fun j : I₀ => part.actualStrength rooms order p scalar j.1 (loc j).1 d₀ (c j)
        let row := fun j m (i : ↥part.labels) (a : Fin (rooms i.val).packet.count) =>
          ((seed j).registeredSignedStage rooms part order m).densityRead rooms part order 1 0 i a
        let den := fun j m (i : I₀) => row j m i.1 (loc i).1 (c i)
        let response := fun i j => (d₀:ℝ)^2 * registeredSignedResponse q d₀ den i j
        let term := fun k : ℕ => ((registeredNeumannRow strength response)^k) (fun _ => 1)

        let bill := fun k => (((d₀:ℝ)^2)^k * ticket k) * charge k
        (∀ j, 1/2 ≤ strength j ∧ |strength j| ≤ entry) ∧
        0 < η ∧ η < 1/2 ∧ (∀ i, ∑ j, |response i j| ≤ η * strength i) ∧
        (∀ k ≤ trunc, ∀ i, WeightedJetBound (output k) w (O i)
          (fun z => ∑ j, term k j • (seed j).chartRead i z) (bill k)) ∧
        ∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
          (∀ i, u i * strength i = strength i - ∑ j, u j * response i j) ∧

          let T := part.registeredAggregateTarget rooms seed u
          let W := fun m => T.registeredWeightedStage rooms part order d₀ m
          let δ : {s : ℝ // 0<s} := ⟨(d₀:ℝ)^2,pow_pos d₀.property _⟩
          (∀ i, WeightedJetBound last w (O i) (T.chartRead i) total) ∧
          ∃ fields : Fin (q+1) → ↥part.labels → QuarticMeanField n M,
            (∀ j i, tsupport (fields j i).field ⊆ tsupport (part.amplitude rooms i)) ∧
            (∀ j, part.PlacedMaterialGerms rooms order 1 0
              (T.registeredSignedStage rooms part order j.val).tensorField (fields j)) ∧
            let normal := finiteNormalMean Finset.univ (fun j : Fin (q+1) =>
              registeredSignedMeanScale ((d₀:ℝ)^j.val) (finiteNormalMean Finset.univ (fields j)))
            let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
            let frozen := fun i => part.chargedGridPrimary rooms order p scalar P band i d₀ step
            ∀ o : L,
              let ob := site.chart o
              let changed := chartTensorField ob (part.registeredGridTensor rooms order step atoms fresh).val
              let original := chartTensorField ob (part.registeredGridTensor rooms order step atoms frozen).val
              let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
                (registeredSignedMeanScale ((d₀:ℝ)^2) normal).field)
              let residual := fun z => (d₀:ℝ)^2 • ∑ m : Fin (q+1), ∑ i : ↥part.labels,
                (W m.val).registeredOwnerDifference rooms part order p (q-m.val) scalar
                  P band step i (atoms i) ob z
              ForcingJet N δ ob.target (site.obs o) (changed - original + strain)
                (h^(9/8:ℝ)) ∧
              EqOn (changed - original + strain) residual ob.target ∧
              ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - original + strain) ob.target)
                (iteratedFDerivWithin ℝ k residual ob.target) ob.target := by
  classical
  intro output need
  obtain ⟨rightFee,base,limit,nn,buy⟩ := OriginalTerminalTemplates.registered_actual_tail
    (cbk:=cbk) (parameter:=parameter) shell p q (N+q+5) trunc budget tp fit highBudget degree count₀
    weightL α fee rate value cost coord ha rp geometry M₀ mpos
  refine ⟨rightFee,base,limit,nn,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P phase wave prices orderCap aux grade flight source site t rad owner rooms part trace seen
    order scalar v width bumps widthEq roomEq counted law masses cut early joint arity selected paid
    one forward backward x band w d₀ τ step admitted slots rules atoms Family grid
    bound γ slow demandFee hγ oneSlow m₀ name number O full «hull» ordinary demand nativeWidth unit
    meanOrder mtj A ampFee sheet tensorFee reader depth initial price fees entry nextFee target high
    higher gridFits angleFits ceiling densityCap h η F unitPrice column hist K C cn kn cp
    charge ticket total last tick denFee uniform transFee chargeAt ready under entered spend
  have within : (w:ℝ) ≤ v := (registered_flight_grid_gain P site rfl v width flight).2.1
  have fine : (d₀:ℝ) = (w:ℝ)*τ := by
    dsimp only [d₀,w,x,τ]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul site.positive.le,
      ← Real.rpow_mul site.positive.le,← Real.rpow_add site.positive]
    congr 1
    ring
  have narrow : (d₀:ℝ) ≤ w := by
    rw [fine]
    exact mul_le_of_le_one_right w.property.le (Real.rpow_le_one site.positive.le site.small P.beta_pos.le)
  have cash : (d₀:ℝ)/(w:ℝ)*physicalSharedTailPrice p fees ≤ 1/2 := by
    rw [fine,mul_div_cancel_left₀ _ w.property.ne']
    exact (registered_iterate_density_threshold P.beta_pos p fees).choose_spec
      site.amplitude site.positive (under.trans (min_le_right _ _))

  obtain ⟨prim,masked,bounds,ep,smallη,rows,iters,u,pos,close,solve,actualJet⟩ :=
    buy bank failed smooth hμ hμ₁ P phase wave prices (orderCap:=orderCap) (aux:=aux) grade flight
      source rooms part trace seen order scalar v width bumps widthEq roomEq counted law masses cut
      early joint arity selected paid one forward backward admitted slots rules bound γ slow demandFee
      hγ oneSlow m₀ name number full «hull» ordinary demand nativeWidth unit meanOrder mtj target high
      under entered spend
  refine ⟨prim,masked,?_⟩
  intro seed I₀ loc c strength row den response term bill
  refine ⟨bounds,ep,smallη,rows,iters,u,pos,close,solve,?_⟩
  intro T W δ
  obtain ⟨fields,support,germ,identity⟩ := part.registered_aggregate_correction rooms order step atoms prim
    p q scalar P band u (fun j => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (bounds j).1) pos solve
  have enough : last ≤ budget :=
    (registered_tail_depth n q last trunc).trans ((Nat.le_add_right _ _).trans fit)
  have oneW : (w:ℝ) ≤ 1 := within.trans bumps.choose_spec.1
  have smallD := narrow.trans oneW
  have oneδ : (δ:ℝ) ≤ 1 := pow_le_one₀ d₀.property.le smallD
  have costBound : (∑ k ∈ Finset.range trunc, bill k) + h^(9/8:ℝ) ≤ total := by
    refine add_le_add (Finset.sum_le_sum ?_) (Real.rpow_le_one site.positive.le site.small (by norm_num))
    intro k _
    dsimp only [bill]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg (sq_nonneg _) k)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (sq_nonneg _) oneδ))
  have initialJet (i) : WeightedJetBound last w (O i) (T.chartRead i) total := by
    have paidAt := actualJet i
    exact ⟨paidAt.1.trans costBound,fun k hk z hz => (paidAt.2 k hk z hz).trans costBound⟩
  let U := fun m => T.registeredWeightedStage rooms part order w m
  have floor := part.registered_return_floor rooms order p q last trunc budget fit step d₀ scalar
    demandFee v w within oneW bumps count₀ rate value M₀ fee bound γ slow rp mpos hγ oneSlow
    m₀ name number cut early narrow law masses full «hull» ordinary joint (fun i => seen i.val)
    demand nativeWidth unit meanOrder mtj cash
  have narrowJoint (j : ℕ) (hj : j ≤ budget) (i : ↥part.labels) (Z)
      (hz : Z ⊆ (rooms i.val).packet.window) :
      (rooms i.val).packet.JointCoefficientPrice j w Z fee := by
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ B₀ k l coeff germ b
    exact registered_integral_reduce hj within (joint i Z hz k l coeff germ b)
  have jets := T.registered_signed_source_jets rooms part order last total v w within oneW bumps
    site.smallScale count₀ rate value M₀ fee bound γ slow rp mpos hγ oneSlow m₀ name number cut early
    law masses full «hull» (fun i => registered_integral_reduce enough within (ordinary i))
    (narrowJoint last enough) (by
      intro i
      rw [T.registered_signed_zero rooms part order]
      exact initialJet i)
  have localPaid : (∀ (m : Fin (q+1)) (i : ↥part.labels) (p₀ p₁ : Fin n),
            let Z := Metric.ball (rooms i.val).center (part.width i.val/2)
            let diff := (U m.val).registeredOwnerDifference rooms part order p (q-m.val) scalar
              P band step i (atoms i) (site.chart (owner i.val))
            JetBudget N δ Z Z (fun z => diff z (nativeSlotBasis n p₀) (nativeSlotBasis n p₁))
              (part.registeredOwnerFee rooms i N (q-m.val) Ngrid count₀ rate value rp (arity i)
                P band degree cost coord p₀ p₁ w v step M₀ (denFee m.val) fee)) := by
    intro m i p₀ p₁ Z diff
    have ord : N+(q-m.val)+5 = last-m.val := by dsimp only [last]; omega
    have capN : N ≤ budget := by dsimp only [last] at enough; omega
    have ratio : (step:ℝ) ≤ d₀ := mul_le_of_le_one_right d₀.property.le
      (Real.rpow_le_one site.positive.le site.small P.beta_pos.le)
    refine (U m.val).registered_owner_remainder rooms part order p (q-m.val) N Ngrid scalar i count₀
      (counted i) (cut i) rate value rp (early i) (arity i) (selected i) P band (admitted i)
      degree slots cost coord (fun j hj => paid i j (hj.trans capN)) one (forward i) (backward i)
      p₀ p₁ w v step oneW within bumps M₀ (denFee m.val) fee mpos (rules i) (law i) (masses i)
      ?_ (narrowJoint _ (ord.le.trans ((Nat.sub_le _ _).trans enough)) i) narrow ratio (floor i)
    intro a
    rw [ord]
    simpa only [div_self w.property.ne',one_pow,one_mul] using
      T.registered_weighted_stage_price rooms part order m.val (last-m.val) i a w w le_rfl _
        ((jets m.val (by dsimp only [last]; omega) i).2 a)
  refine ⟨initialJet,fields,support,germ,?_⟩
  intro normal fresh frozen o ob changed original strain residual
  refine ⟨?_,identity o⟩
  have obs : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  let rowField := fun (m : Fin (q+1)) z => ∑ i : ↥part.labels,
    (W m.val).registeredOwnerDifference rooms part order p (q-m.val) scalar P band step i (atoms i) ob z

  let localFee := fun (m : Fin (q+1)) (b : ↥part.labels × Fin n × Fin n) =>
    part.registeredOwnerFee rooms b.1 N (q-m.val) Ngrid count₀ rate value rp (arity b.1)
      P band degree cost coord b.2.1 b.2.2 w v step M₀ (denFee m.val) fee
  let pay := fun m => τ^(q+1)*|chargeAt m|
  have tn : 0 ≤ τ := (Real.rpow_pos_of_pos site.positive _).le
  have rowJet (m : Fin (q+1)) :
      ForcingJet N δ ob.target (site.obs o) (rowField m) (pay m) := by
    have fits : ((blockExponent failed.stage/2+2*P.β)*(n:ℝ)) + P.β*(((q-m.val:ℕ):ℝ)+1) ≤
        P.β*((degree:ℝ)+1) :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (Nat.cast_le.mpr (Nat.sub_le q m.val)) le_rfl) P.beta_pos.le)).trans angleFits
    have bound : registeredOwnerCap (localFee m) ≤ τ^(q-m.val+1)*registeredOwnerCap (uniform m) := by
      refine registered_owner_cap_compare _ _ Prod.snd (pow_nonneg tn _) ?_
      intro b
      exact part.registered_owner_small rooms b.1 N (q-m.val) Ngrid count₀ rate value rp (arity b.1)
        P band degree cost coord b.2.1 b.2.2 w v step M₀ (denFee m.val) fee order (selected b.1)
        (law b.1) (masses b.1) (counted b.1)
        (part.registered_angle_radius rooms (v:ℝ) widthEq roomEq bumps b.1)
        (by omega) r (positive.le.trans small) rfl fits smallD (narrow.trans within)
        (show (d₀:ℝ)/(w:ℝ) = τ by rw [fine,mul_div_cancel_left₀ _ w.property.ne']) rfl
    have incoming := (U m.val).registered_owner_transfer rooms part order p (q-m.val) N scalar P band
      step v δ bumps oneδ atoms (localFee m) (localPaid m) o
    have rowScaled := ForcingJet.scale ob.open_target obs (τ^m.val) incoming
    have rowPrice := registered_weighted_row_price (Nat.le_of_lt_succ m.isLt) tn
      (registered_owner_cap (localFee m)).1 bound (physicalMaterialOverlap (n:=n) M L:ℝ)
      (materialTensorPullbackPrice N transFee) (registeredRoomAssemblyPrice n)
    apply ForcingJet.congr ob.open_target obs (rowScaled.increase rowPrice)
    intro z hz
    dsimp only [rowField,Pi.smul_apply,W,U,ob]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [T.registered_weighted_difference rooms part order p (q-m.val) scalar P band step i (atoms i)
      o z hz m.val d₀,T.registered_weighted_difference rooms part order p (q-m.val) scalar P band step i
      (atoms i) o z hz m.val w,smul_smul,fine,mul_pow,mul_comm ((w:ℝ)^m.val)]
  have sum := ForcingJet.sum ob.open_target obs Finset.univ rowField pay (fun m _ => rowJet m)
  have scaled := ForcingJet.scale ob.open_target obs ((d₀:ℝ)^2) sum
  rw [abs_of_nonneg (sq_nonneg _)] at scaled
  have paidTotal : (d₀:ℝ)^2 * ∑ m, pay m ≤ h^(9/8:ℝ) := by
    refine (mul_le_of_le_one_left sum.budget.2.1 oneδ).trans ?_
    dsimp only [pay]
    rw [← Finset.mul_sum]
    exact (registered_return_threshold higher (∑ m, |chargeAt m|)).choose_spec h site.positive ready
  exact ForcingJet.congr ob.open_target obs (scaled.increase paidTotal) (identity o).1

#print axioms OriginalTerminalTemplates.registered_actual_small

end RegisteredActualAdmission

#print axioms OriginalTerminalTemplates.registeredRightBills.node_slope

#print axioms OriginalTerminalTemplates.originalOuterShell.pays_rows
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
