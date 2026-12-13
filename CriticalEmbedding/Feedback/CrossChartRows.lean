import CriticalEmbedding.Feedback.UniformFineGrid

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
section RegisteredJoinedSlot
open Metric GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference SignedPencils.P04 Endpoint.InvoicePrimitives GlobalEmbedding.Upgrade
open SliceCoordinates Incidence.ActualCopies DirectedMasterFunding Matrix
open scoped AtlasParameterInstances TensorProduct ComplexConjugate InnerProductSpace
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
variable [DecidableEq L]
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option maxHeartbeats 42000000
set_option maxRecDepth 18000

theorem exists_registered_cross_chart_slot (grade depth : ℕ)
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    let m := quarticFeedbackBase grade depth 0
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ), ∃ fee : ℕ → ℕ → ℝ,
    (∀ k l, 0 ≤ fee k l) ∧
    ∀ {site : Site} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) site (owner y) tensor met (law (owner y)) (body (owner y)) rad y)
    (part : ReachedGaussianPartition rooms),
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (preferred : L → M), (∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (preferred a)) →
    (∀ a, originalCutoffBody site.atlas preferred a ⊆ interior (site.window a)) →
    ∀ (order₀ p₀ : ℕ) (scalar : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (ex : Fin 2 → ℝ)
    (band : ∀ b, ex b = blockExponent stage ∨ ex b = blockExponent stage+2*par.β)
    (step : Fin 2 → Pos)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    {degree slots : ℕ}
    (packets : ∀ b : Fin 2, ∀ v : Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b),
      RadialFixedMomentPacket (arity v.1) degree slots)
    (other : Key → M → ℝ) (waves : Key → ℝ)
    {spectral detPrice : Pos},
    OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive →
    (∀ i : ↥part.labels, 16*(33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
      ≤ part.width i.val) →
    (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds rad floor cap) →
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let ds := fun b => (⟨Real.sqrt (site.amplitude^(ex b)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let Route := Σ b : Fin 2, Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b) × Fin slots
    let index := fun b i => (Fintype.equivFin (part.chargedGridIndex rooms i (step b))).symm
    let atoms := fun b i a => part.radialSiteMomentAtoms rooms order₀ i (arity i) (selected i)
      (packets b ⟨i,index b i a⟩)
    let prim := fun b i => part.chargedGridPrimary rooms order₀ p₀ scalar par (band b) i (ds b) (step b)
    let bands := fun b : Fin 2 => (⟨originalSiteLatticeWeight (atoms b) (prim b)
      (fun _ => (ds b:ℝ)^2),sampledPrimaryLabel⟩ : Weight)
    let lay := fun b : Fin 2 => Σ p : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i (step b)))),
      Fin 1 × Fin slots
    let ticket := fun k : Route => Fintype.equivFin (lay k.1)
      ⟨⟨k.2.1,Fintype.equivFin (part.chargedGridIndex rooms k.2.1 (step k.1)) k.2.2.1⟩,0,k.2.2.2⟩
    let geometry := fun b => part.chargedGridPhaseData rooms order₀ (step b) (ds b) (atoms b)
    let draw := fun k : Route => (packets k.1 ⟨k.2.1,k.2.2.1⟩).rule.node k.2.2.2
    let center := fun k : Route => physicalLatticeSite (step k.1:ℝ) k.2.2.1.2.val
    let ratio := fun k : Route => (rooms k.2.1.val).packet.fieldRatio k.2.2.1.1 (center k) ∘
      (rooms k.2.1.val).packet.key k.2.2.1.1 ∘ radialMomentCommonRead (rooms k.2.1.val).packet.sheet
        (rooms k.2.1.val).packet.arity (arity k.2.1) (selected k.2.1)
    let first := registered_band_weight bands
    let Keys := Σ b : Fin 2, Fin (bands b).weight.count
    let decode : Fin first.weight.count ≃ Keys := (Fintype.equivFin Keys).symm
    let picked := fun a : Fin first.weight.count => geometry (decode a).1 (decode a).2
    let room := fun a : Fin first.weight.count => ((Fintype.equivFin (lay (decode a).1)).symm (decode a).2).1.1
    (∀ a, first.weight.wavelength a = waves (Sum.inl a.val) ∧
      waves (Sum.inl a.val) = site.amplitude^(ex (decode a).1)) →
    ∀ (number : Route ≃ Fin first.weight.count), (∀ k, decode (number k) = ⟨k.1,ticket k⟩) →
    ∀ (letters : Fin first.weight.count → FixedGaussianMaterial site),
    let actual := site.withMaterialPhases (chargedPhaseRegister letters other) waves
    ∀ (cover : MixedPrimaryCover actual first), part.ChargedBufferedLayout rooms cover letters picked room →
    ∀ (rate : ForcingSeedRate),
    let τ := par.β+par.η
    (∀ jj : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage+2*par.β) →
      ∀ o : L, ∀ z ∈ site.obs o,
      let width : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      actual.observedVelocityWindow first o (quarticFeedbackSourceOrder grade depth jj) width rate τ 0 z) →
    ∀ (origins : L → X) (gridChart : L) (idx : Fin n → ℤ),
    let e := site.chart gridChart
    let base := nativeGridCenter (origins gridChart) mesh idx
    let size₀ := materialGridRadius n mesh
    let physicalMask := physicalGridMask site.atlas site.center site.scale origins mesh gridChart idx
    ∃ θ : M → ℝ, ContMDiff IM 𝓘(ℝ,ℝ) ∞ θ ∧
      (∀ p ∈ tsupport physicalMask, θ =ᶠ[𝓝 p] fun _ => 1) ∧
    ∀ route : Route,
    let slot := number route
    let i := route.2.1
    let j := route.2.2.1.1
    let o := owner i.val
    let d := ds route.1
    let c := center route
    let N₁ := (rooms i.val).normal
    let P := (rooms i.val).packet
    let t := P.key j (radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw route))
    let hc : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2
      ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step route.1) _).mp route.2.2.1.2.property)).1
    let ε := site.amplitude^par.η
    let F₁ := site.reference
    let σ₁ := site.σ
    let φ := actual.phase o
    let wave := actual.wavelength o
    let l : Key := .inl slot.val
    let ka := first.carriers φ wave
    let chart := site.chart o
    let source := chart.target.indicator (physicalMask ∘ (chart.symm : X → M))
    let χ := chart.target.indicator (θ ∘ (chart.symm : X → M))
    let cell := tsupport physicalMask ∩ tsupport (part.amplitude rooms i)
    let label := Finsupp.single l (2:ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
    ((¬ cell.Nonempty) ∧ rows = 0 ∧
      quarticFoldedSourceRows N₁.stress ka ka ka chart chart (-label) 0 source = 0) ∨
    (cell.Nonempty ∧
    ∀ anchor ∈ cell,
    ∀ word : Key →₀ ℤ, (word = label ∨ word = -label) →
    (∀ k : Route, Sum.inl (number k).val ∈ word.support → draw k ∉ spectralFailure (ratio k) ε) →
    ∀ {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ},
    P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis →
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let center₀ := chart anchor
    let radius := 2*(cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ)))
    let ball₀ := ball center₀ radius
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let physical := field.angular.physical addr (field.inside c hc t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
    Module.finrank ℝ sym.ker = 2 →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ball₀ ⊆ Z → m+4 ≤ ord → 0 < ℓ → 0 < cG →
    tsupport source ⊆ ball₀ ∧ tsupport χ ⊆ ball₀ ∧
    (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ => 1) ∧
    ForcingJet (m+4) mesh univ univ source K ∧ ForcingJet (m+4) mesh univ univ χ K ∧
    ∃ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (U V : M → Y) (input : Fin 2 → SchwartzMap X ℂ)
      (T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ X)
      (r s : SchwartzMap X (StrongDual ℝ (N₁.row c).ker)),
      ((∀ i y, let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) (field.angular.left addr i)
          input i y = ((rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ))/2) ∧
        ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
            ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
      ((∀ v : StrongDual ℝ (N₁.row c).ker, (∀ i, v (tests i) = 0) ↔ sym (T v) = v) ∧
        (∀ y (q : (N₁.row c).ker), let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
          r y q = (rows.1 x v)/2 ∧ s y q = (rows.2 x v)/2) ∧
        let H := P.ordinaryKernelAction j c t 2 A B
        let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
        let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
        a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T (s-SchwartzMap.postcompCLM im H) ∧
        b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T (r-SchwartzMap.postcompCLM re H) ∧
        T = mixedStressRangeSection N₁.stress (N₁.row c) ξ ∧
        let er := r-SchwartzMap.postcompCLM re H
        let ei := s-SchwartzMap.postcompCLM im H
        let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
          (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
        (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
        ∀ k l : ℕ,
          SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
          SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
      ∃ sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U, ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω χ
        (ordinaryReturnCovectors c d β carrier A B a b) carrier rows.1 rows.2 U V ∧
      let mode := registeredHarmonicMode U V sU
      let combine := fun (p q : StrongDual ℝ S) =>
        Complex.ofRealCLM.comp p + Complex.I • (Complex.ofRealCLM.comp q)
      let forcing := fun z => combine (rows.1 z) (rows.2 z)
      let cov := ordinaryReturnCovectors c d β carrier A B a b
      let hom := fun z => combine (homogeneousStress N₁.stress G (fun y => χ y • (cov y).1) z)
        (homogeneousStress N₁.stress G (fun y => χ y • (cov y).2) z)
      let src := fun u w z => forcing z (N₁.stress.symm (symmetricSquareProduct X u w))
      let principal := fun z u w => (carrier z * src u w z).re
      RegisteredCutoffMode e base size₀ mode ∧
      RegisteredCutoffMode e base size₀ mode.registered_neg_imag ∧
      ∀ {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker),
      let Bmax := ‖Coefficients.ReachedShape.assembleShapeRows h N₁.stress‖ *
        (|F₀| * |E₀| * (|σ₁⁻¹| * (|G₀| / ℓ)))
      let v : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
      let x := fun y : X => c+(d:ℝ) • y
      let O := x ⁻¹' ball₀
      let p := (max 1 ((v:ℝ)/ℓ))^(m+4)
      ∃ K₁ F α γ : ℝ, 0 ≤ K₁ ∧ 0 ≤ F ∧ 0 ≤ α ∧ 0 ≤ γ ∧
      RegisteredSlotTariff h N₁.stress (N₁.metric c) (m+3) cG (p*|G₀|) Bmax
        (p*|R₀*Δ| / ℓ) |R_B| (p*|F₀|) (p*|E₀|) α γ ∧
      ∀ z ∈ ball₀,
      let unitFee := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ (m+3):ℝ) *
        rate.value site.amplitude site.δ τ 0
      let Q := (2*(2:ℝ)^(m+3))*unitFee*unitFee
      let mask := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+3)*K
      let rowFee := (2:ℝ)^(m+3)*mask*(‖integerFeedbackStressRead N₁.stress‖*(Q+Q))
      let freq := (max 1 ‖(2:ℝ) • ξ‖)^(m+4)
      let W₀ := ‖Complex.ofRealCLM‖*freq + (2:ℝ)^(m+4)*freq*‖Complex.I‖
      let cutFee := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+4)*K
      let L₀ := registeredSlotProfileFee (m+4) d β A B a b cutFee W₀
      let H₀ := registeredSlotStressFee N₁.stress (m+3) v cG (p*|G₀|) L₀
      let rotated := (2:ℝ)^(m+3)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*W₀)*rowFee
      let speed := α*(|σ₁| * L₀) + γ*(H₀ + |(1/2:ℝ)| * rotated)
      let atProfile := (max 1 ((d:ℝ)/(v:ℝ)))^(m+3)*speed
      let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
      let clock := registeredProjectionScale m (R₀*Δ)*ℓ
      let w := max (d:ℝ) clock
      let C := (max 1 (w/clock))^(m+1)*F
      let shift := max ((radius+dist center₀ z)/w) ((d:ℝ)/w)*C + ‖proj z-proj c‖
      let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
      let gateFee := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(m+1)*K
      let H := P.ordinaryKernelAction j c t 2 A B
      let er := r-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM) H
      let ei := s-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM) H
      let invFee := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
      let u := 1+ordinaryPrimitiveGramPrice 2 W
      let v₁ := (1+ordinaryPhysicalRowPrice 2 W)^2
      let out := Finset.Iic (m+2,m+1)
      let req := out.biUnion fun i => ids i.1 i.2
      let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
      let price := (2:ℝ)^(m+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v₁
      let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i ei) +
        ∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i er)
      let row := (max 1 ((d:ℝ)/ℓ))^(m+1)*|G₀|
      let fixedFee := fun i : I =>
        let ev := ContinuousLinearMap.apply ℝ S (basis i).val
        registeredKernelFee N₁.stress ξ β m d ⟨1,zero_lt_one⟩ gate K₁ gateFee
          (‖ev‖*C) (‖ev‖*shift) cG row sectionFee price gap size
      let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
      let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
      let R := ‖re‖*rowFee+‖im‖*rowFee
      let stressFee := ‖re‖*H₀+‖im‖*H₀
      let p₀ := proj c
      let back := p₀.codRestrict (N₁.row c).ker
        (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain hc))
          (N₁.row c) (N₁.onto c (P.inDomain hc)))
      let read := fun i => Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
      let cost := ∑ i, (2:ℝ)^m * (‖read i‖ * (‖back‖ * C)) * fixedFee i
      let drift := ((2:ℝ)^m*shift)^2 * ((2:ℝ)^m*C)
      let total := ‖Complex.reCLM‖ * doubleReturnResidualFee m W₀ cost R stressFee drift *
        ‖normalMeanStressReader N₁.stress‖
      ForcingJet (m+3) v ball₀ ball₀ (U ∘ (chart.symm : X → M)) speed ∧
      ForcingJet (m+3) v ball₀ ball₀ (V ∘ (chart.symm : X → M)) speed ∧
      ForcingJet (m+3) d ball₀ ball₀ (U ∘ (chart.symm : X → M)) atProfile ∧
      ForcingJet (m+3) d ball₀ ball₀ (V ∘ (chart.symm : X → M)) atProfile ∧
      0 ≤ total ∧ ∃ err : X → ChartForm X, ContDiffOn ℝ ∞ err ball₀ ∧
        (∀ z ∈ ball₀, ∀ u w, quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ U) z -
          principal z u w = err z u w) ∧
        (∀ k ≤ m, ∀ u w : X, ForcingJet k v ball₀ ball₀ (fun z => err z u w) (total * ‖u‖ * ‖w‖)) ∧
        ∀ reverse : Bool,
        let tag := if reverse then -label else label
        let directed := if reverse then mode.registered_neg_imag else mode
        let signedRows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart tag 0 source
        ∀ (speedWidth : Pos), (speedWidth:ℝ) ≤ 1 → ∀ {N : ℕ} («D» : QuarticComponentData n L N) (s : Fin N),
        let room := tsupport physicalMask ∪ (tsupport U ∪ tsupport V)
        let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside m
        let price := fun p : ℝ => packetTransitionPrice T (m+2) *
          ((max 1 (site.δ/(speedWidth:ℝ)))^(m+2) * (p/(speedWidth:ℝ)))
        let observed := (max 1 ((speedWidth:ℝ)/(v:ℝ)))^(m+3)*speed
        «D».wavelength s ≠ 0 →
        (∀ i, «D».carrier i s = observedIntegerCarrier chart (site.chart i) ball₀ (materialIntegerPhase tag φ wave)) →
        (∀ i, «D».principal i s = observedIntegerPrincipal chart (site.chart i) ball₀
          (integerReturnPrincipal N₁.stress signedRows)) →
        (∀ i, ∀ z ∈ site.obs i, 0 ≤ «D».packetValue i z s ∧ ∀ k ≤ m, 0 ≤ «D».packetError i z k s) →
        (∀ i, ∀ z ∈ site.obs i, (site.chart i).symm z ∈ room →
          price observed ≤ «D».packetValue i z s ∧ ∀ k ≤ m, packetTransportPrice T k *
            (max 1 ((site.δ/(v:ℝ))^k) * total) ≤ «D».packetError i z k s) →
        «D».ModeReady site.chart site.obs F₁ σ₁ site.δ m s directed ∧
        ∀ i, ∀ z ∈ site.obs i, NativePacketBound (site.chart i) z (m+2) site.δ directed.imagField
          (if (site.chart i).symm z ∈ tsupport V then price observed else 0)) := by
  intro m
  obtain ⟨ids,fee,nn,plans⟩ := exists_registered_cross_chart_slot_all_orders
    (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) floor cap lower upper
  exact ⟨ids,fee,nn,plans grade depth (m+4) le_rfl⟩

#print axioms exists_registered_cross_chart_slot

/-- Read a signed folded row on its owner's ball. Only the nonzero
part of the partition has to reach this chart, even when the original
primary body is much larger than the ball. -/
theorem registered_pair_read (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (W : Weight) {Cut : Type*} [Fintype Cut]
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (a : Fin G.count) (j : S ≃ₗ[ℝ] SymmetricSquare X) (o : L) (O : Set X)
    (mask : M → ℝ) (same : (G.partition (mixedGridCell G.labels a) : M → ℝ) = mask)
    (inside : tsupport mask ⊆ (site.chart o).source) :
    let live := site.withMaterialPhases phase wave
    let e := site.chart o
    let source := e.target.indicator (mask ∘ (e.symm : X → M))
    let k := W.carriers (live.phase o) (live.wavelength o)
    let s := mixedGridLabel G.labels a
    let rows := quarticFoldedSourceRows j k k k e e s 0 source
    let carrier := materialIntegerPhase s (live.phase o) (live.wavelength o)
    tsupport source ⊆ O →
    ∀ b z, z ∈ (site.chart b).target → ∀ u v,
      (observedIntegerCarrier e (site.chart b) O carrier z *
        observedIntegerPrincipal e (site.chart b) O (integerReturnPrincipal j rows) u v z).re =
      (G.entry a b z u v + G.entry a b z v u)/2 := by
  classical
  intro live e source k s rows carrier held b z hz u v
  let ob := site.chart b
  let x := ob.symm z
  let y := e x
  let J := fderiv ℝ ((e : M → X) ∘ (ob.symm : X → M)) z
  let p := materialIntegerPhase s (live.phase b) (live.wavelength b) z
  let f := fun u v ↦ foldedIntegerSource (live.forcing W W W 0 b u v z) s
  have entry (u v : X) : G.entry a b z u v = mask x * (p * f u v).re := by
    rw [← same]
    exact RegisteredGridSpectrum.oriented_entry site phase wave G a s (Or.inl rfl) b z u v hz
  have price (hit : x ∈ e.source) : source y = mask x := by
    change e.target.indicator (mask ∘ (e.symm : X → M)) (e x) = mask x
    rw [Set.indicator_of_mem (e.map_source hit),Function.comp_apply,e.left_inv hit]
  rw [entry u v,entry v u]
  by_cases h : z ∈ integerModeSolveOverlap e (site.chart b) O
  · have hit : x ∈ e.source := h.1.2
    have target : y ∈ e.target := e.map_source hit
    have idNear : ((e : M → X) ∘ (e.symm : X → M)) =ᶠ[𝓝 y] id :=
      (show EqOn ((e : M → X) ∘ (e.symm : X → M)) id e.target from
        fun t ht ↦ e.right_inv ht).eventuallyEq_of_mem (e.open_target.mem_nhds target)
    have idJ (t : X) : fderiv ℝ ((e : M → X) ∘ (e.symm : X → M)) y t = t := by
      rw [idNear.fderiv_eq,fderiv_id] <;> rfl
    have compare (u v : X) : live.forcing W W W 0 b u v z =
        live.forcing W W W 0 o (J u) (J v) y :=
      live.forcing_chart_transition W W W 0 b o z u v hz hit
        (W.materialAgreement_of_pullback site phase wave hz hit)
        (fun _ ↦ W.materialAgreement_of_pullback site phase wave hz hit)
        (fun _ ↦ W.materialAgreement_of_pullback site phase wave hz hit)
    have principal : integerReturnPrincipal j rows (J u) (J v) y =
        (source y : ℂ) * (f u v + f v u) / 2 := by
      dsimp only [f]
      rw [compare u v,compare v u]
      have read := quarticFoldedSourceRows_principal j k k k e e s 0 source y (J u) (J v)
      change integerReturnPrincipal j rows (J u) (J v) y = _ at read
      simpa only [MixedPhysicalSite.forcing,idJ,Function.comp_apply,e.right_inv target,k] using read
    have eq : p = carrier y := by
      change (∏ l ∈ s.support, Complex.exp (Complex.I*((phase l x/wave l : ℝ):ℂ))^(s l)) =
        ∏ l ∈ s.support, Complex.exp (Complex.I*((phase l (e.symm (e x))/wave l : ℝ):ℂ))^(s l)
      rw [e.left_inv hit]
    simp only [observedIntegerCarrier,observedIntegerPrincipal,if_pos h]
    change (carrier y * integerReturnPrincipal j rows (J u) (J v) y).re = _
    rw [← eq,principal,price hit]
    have split : p*((mask x:ℂ)*(f u v+f v u)/2) =
        ((mask x/2:ℝ):ℂ)*(p*f u v+p*f v u) := by push_cast; ring
    rw [split]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,zero_mul,sub_zero]
    ring
  have gone : mask x = 0 := by
    by_contra active
    have hit : x ∈ e.source := inside (subset_tsupport _ active)
    have seen : source y ≠ 0 := (price hit).trans_ne active
    exact h ⟨⟨hz,hit⟩,held (subset_tsupport _ seen)⟩
  simp [observedIntegerCarrier,observedIntegerPrincipal,h,gone]

#print axioms registered_pair_read

set_option maxHeartbeats 42000000
set_option maxRecDepth 18000

/-- One solution for both registered signs at every matching row of a
nonempty grid cell. Both observations use the same plateaux, real fields,
clock and kernel prices. Only the selected packet's own node is tested. -/
abbrev RegisteredCrossChartPairAt
    (floor cap : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) : Prop :=
    ∃ fee : ℕ → ℕ → ℝ,
    (∀ k l, 0 ≤ fee k l) ∧
    ∀ grade depth : ℕ,
    let m := quarticFeedbackBase grade depth 0
    ∀ J₀ : ℕ, m+4 ≤ J₀ →
    ∀ {site : Site} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) site (owner y) tensor met (law (owner y)) (body (owner y)) rad y)
    (part : ReachedGaussianPartition rooms),
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (preferred : L → M), (∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (preferred a)) →
    (∀ a, originalCutoffBody site.atlas preferred a ⊆ interior (site.window a)) →
    ∀ (order₀ p₀ : ℕ) (scalar : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (ex : Fin 2 → ℝ)
    (band : ∀ b, ex b = blockExponent stage ∨ ex b = blockExponent stage+2*par.β)
    (step : Fin 2 → Pos)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    {degree slots : ℕ}
    (packets : ∀ b : Fin 2, ∀ v : Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b),
      RadialFixedMomentPacket (arity v.1) degree slots)
    (other : Key → M → ℝ) (waves : Key → ℝ)
    {spectral detPrice : Pos},
    OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive →
    (∀ i : ↥part.labels, 16*(33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
      ≤ part.width i.val) →
    (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds rad floor cap) →
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let ds := fun b => (⟨Real.sqrt (site.amplitude^(ex b)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let Route := Σ b : Fin 2, Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b) × Fin slots
    let index := fun b i => (Fintype.equivFin (part.chargedGridIndex rooms i (step b))).symm
    let atoms := fun b i a => part.radialSiteMomentAtoms rooms order₀ i (arity i) (selected i)
      (packets b ⟨i,index b i a⟩)
    let prim := fun b i => part.chargedGridPrimary rooms order₀ p₀ scalar par (band b) i (ds b) (step b)
    let bands := fun b : Fin 2 => (⟨originalSiteLatticeWeight (atoms b) (prim b)
      (fun _ => (ds b:ℝ)^2),sampledPrimaryLabel⟩ : Weight)
    let lay := fun b : Fin 2 => Σ p : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i (step b)))),
      Fin 1 × Fin slots
    let ticket := fun k : Route => Fintype.equivFin (lay k.1)
      ⟨⟨k.2.1,Fintype.equivFin (part.chargedGridIndex rooms k.2.1 (step k.1)) k.2.2.1⟩,0,k.2.2.2⟩
    let geometry := fun b => part.chargedGridPhaseData rooms order₀ (step b) (ds b) (atoms b)
    let draw := fun k : Route => (packets k.1 ⟨k.2.1,k.2.2.1⟩).rule.node k.2.2.2
    let center := fun k : Route => physicalLatticeSite (step k.1:ℝ) k.2.2.1.2.val
    let ratio := fun k : Route => (rooms k.2.1.val).packet.fieldRatio k.2.2.1.1 (center k) ∘
      (rooms k.2.1.val).packet.key k.2.2.1.1 ∘ radialMomentCommonRead (rooms k.2.1.val).packet.sheet
        (rooms k.2.1.val).packet.arity (arity k.2.1) (selected k.2.1)
    let first := registered_band_weight bands
    let Keys := Σ b : Fin 2, Fin (bands b).weight.count
    let decode : Fin first.weight.count ≃ Keys := (Fintype.equivFin Keys).symm
    let picked := fun a : Fin first.weight.count => geometry (decode a).1 (decode a).2
    let room := fun a : Fin first.weight.count => ((Fintype.equivFin (lay (decode a).1)).symm (decode a).2).1.1
    (∀ a, first.weight.wavelength a = waves (Sum.inl a.val) ∧
      waves (Sum.inl a.val) = site.amplitude^(ex (decode a).1)) →
    ∀ (number : Route ≃ Fin first.weight.count), (∀ k, decode (number k) = ⟨k.1,ticket k⟩) →
    ∀ (letters : Fin first.weight.count → FixedGaussianMaterial site),
    let actual := site.withMaterialPhases (chargedPhaseRegister letters other) waves
    ∀ (cover : MixedPrimaryCover actual first), part.ChargedBufferedLayout rooms cover letters picked room →
    ∀ (rate : ForcingSeedRate),
    let τ := par.β+par.η
    (∀ jj : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage+2*par.β) →
      ∀ o : L, ∀ z ∈ site.obs o,
      let width : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      actual.observedVelocityWindow first o (quarticFeedbackSourceOrder grade depth jj) width rate τ 0 z) →
    ∀ (origins : L → X) (gridChart : L) (idx : Fin n → ℤ),
    let e := site.chart gridChart
    let base := nativeGridCenter (origins gridChart) mesh idx
    let size₀ := materialGridRadius n mesh
    let physicalMask := physicalGridMask site.atlas site.center site.scale origins mesh gridChart idx
    ∃ θ : M → ℝ, ContMDiff IM 𝓘(ℝ,ℝ) ∞ θ ∧
      (∀ p ∈ tsupport physicalMask, θ =ᶠ[𝓝 p] fun _ => 1) ∧
    ∀ route : Route,
    let slot := number route
    let i := route.2.1
    let j := route.2.2.1.1
    let o := owner i.val
    let d := ds route.1
    let c := center route
    let N₁ := (rooms i.val).normal
    let P := (rooms i.val).packet
    let t := P.key j (radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw route))
    let hc : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2
      ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step route.1) _).mp route.2.2.1.2.property)).1
    let ε := site.amplitude^par.η
    let F₁ := site.reference
    let σ₁ := site.σ
    let φ := actual.phase o
    let wave := actual.wavelength o
    let l : Key := .inl slot.val
    let ka := first.carriers φ wave
    let chart := site.chart o
    let source := chart.target.indicator (physicalMask ∘ (chart.symm : X → M))
    let χ := chart.target.indicator (θ ∘ (chart.symm : X → M))
    let cell := tsupport physicalMask ∩ tsupport (part.amplitude rooms i)
    let label := Finsupp.single l (2:ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
    ∀ anchor ∈ cell,
    draw route ∉ spectralFailure (ratio route) ε →
    ∀ {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ},
    P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis →
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let center₀ := chart anchor
    let radius := 2*(cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ)))
    let ball₀ := ball center₀ radius
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let physical := field.angular.physical addr (field.inside c hc t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
    Module.finrank ℝ sym.ker = 2 →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ball₀ ⊆ Z → J₀ ≤ ord → 0 < ℓ → 0 < cG →
    tsupport source ⊆ ball₀ ∧ tsupport χ ⊆ ball₀ ∧
    (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ => 1) ∧
    ForcingJet J₀ mesh univ univ source K ∧ ForcingJet J₀ mesh univ univ χ K ∧
    ∃ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (U V : M → Y) (input : Fin 2 → SchwartzMap X ℂ)
      (T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ X)
      (r s : SchwartzMap X (StrongDual ℝ (N₁.row c).ker)),
      ((∀ i y, let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) (field.angular.left addr i)
          input i y = ((rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ))/2) ∧
        ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
            ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
      ((∀ v : StrongDual ℝ (N₁.row c).ker, (∀ i, v (tests i) = 0) ↔ sym (T v) = v) ∧
        (∀ y (q : (N₁.row c).ker), let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
          r y q = (rows.1 x v)/2 ∧ s y q = (rows.2 x v)/2) ∧
        let H := P.ordinaryKernelAction j c t 2 A B
        let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
        let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
        a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T (s-SchwartzMap.postcompCLM im H) ∧
        b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T (r-SchwartzMap.postcompCLM re H) ∧
        T = mixedStressRangeSection N₁.stress (N₁.row c) ξ ∧
        let er := r-SchwartzMap.postcompCLM re H
        let ei := s-SchwartzMap.postcompCLM im H
        let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
          (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
        (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
        ∀ k l : ℕ,
          SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
          SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
      ∃ sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U, ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω χ
        (ordinaryReturnCovectors c d β carrier A B a b) carrier rows.1 rows.2 U V ∧
      let mode := registeredHarmonicMode U V sU
      let combine := fun (p q : StrongDual ℝ S) =>
        Complex.ofRealCLM.comp p + Complex.I • (Complex.ofRealCLM.comp q)
      let forcing := fun z => combine (rows.1 z) (rows.2 z)
      let cov := ordinaryReturnCovectors c d β carrier A B a b
      let hom := fun z => combine (homogeneousStress N₁.stress G (fun y => χ y • (cov y).1) z)
        (homogeneousStress N₁.stress G (fun y => χ y • (cov y).2) z)
      let src := fun u w z => forcing z (N₁.stress.symm (symmetricSquareProduct X u w))
      let principal := fun z u w => (carrier z * src u w z).re
      RegisteredCutoffMode e base size₀ mode ∧
      RegisteredCutoffMode e base size₀ mode.registered_neg_imag ∧
      ∀ {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker),
      let Bmax := ‖Coefficients.ReachedShape.assembleShapeRows h N₁.stress‖ *
        (|F₀| * |E₀| * (|σ₁⁻¹| * (|G₀| / ℓ)))
      let v : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
      let x := fun y : X => c+(d:ℝ) • y
      let O := x ⁻¹' ball₀
      let p := (max 1 ((v:ℝ)/ℓ))^(m+4)
      ∃ K₁ F α γ : ℝ, 0 ≤ K₁ ∧ 0 ≤ F ∧ 0 ≤ α ∧ 0 ≤ γ ∧
      RegisteredSlotTariff h N₁.stress (N₁.metric c) (m+3) cG (p*|G₀|) Bmax
        (p*|R₀*Δ| / ℓ) |R_B| (p*|F₀|) (p*|E₀|) α γ ∧
      ∀ z ∈ ball₀,
      let unitFee := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ (m+3):ℝ) *
        rate.value site.amplitude site.δ τ 0
      let Q := (2*(2:ℝ)^(m+3))*unitFee*unitFee
      let mask := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+3)*K
      let rowFee := (2:ℝ)^(m+3)*mask*(‖integerFeedbackStressRead N₁.stress‖*(Q+Q))
      let freq := (max 1 ‖(2:ℝ) • ξ‖)^(m+4)
      let W₀ := ‖Complex.ofRealCLM‖*freq + (2:ℝ)^(m+4)*freq*‖Complex.I‖
      let cutFee := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+4)*K
      let L₀ := registeredSlotProfileFee (m+4) d β A B a b cutFee W₀
      let H₀ := registeredSlotStressFee N₁.stress (m+3) v cG (p*|G₀|) L₀
      let rotated := (2:ℝ)^(m+3)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*W₀)*rowFee
      let speed := α*(|σ₁| * L₀) + γ*(H₀ + |(1/2:ℝ)| * rotated)
      let atProfile := (max 1 ((d:ℝ)/(v:ℝ)))^(m+3)*speed
      let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
      let clock := registeredProjectionScale m (R₀*Δ)*ℓ
      let w := max (d:ℝ) clock
      let C := (max 1 (w/clock))^(m+1)*F
      let shift := max ((radius+dist center₀ z)/w) ((d:ℝ)/w)*C + ‖proj z-proj c‖
      let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
      let gateFee := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(m+1)*K
      let H := P.ordinaryKernelAction j c t 2 A B
      let er := r-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM) H
      let ei := s-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM) H
      let invFee := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
      let u := 1+ordinaryPrimitiveGramPrice 2 W
      let v₁ := (1+ordinaryPhysicalRowPrice 2 W)^2
      let out := Finset.Iic (m+2,m+1)
      let req := out.biUnion fun i => ids i.1 i.2
      let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
      let price := (2:ℝ)^(m+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v₁
      let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i ei) +
        ∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i er)
      let row := (max 1 ((d:ℝ)/ℓ))^(m+1)*|G₀|
      let fixedFee := fun i : I =>
        let ev := ContinuousLinearMap.apply ℝ S (basis i).val
        registeredKernelFee N₁.stress ξ β m d ⟨1,zero_lt_one⟩ gate K₁ gateFee
          (‖ev‖*C) (‖ev‖*shift) cG row sectionFee price gap size
      let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
      let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
      let R := ‖re‖*rowFee+‖im‖*rowFee
      let stressFee := ‖re‖*H₀+‖im‖*H₀
      let p₀ := proj c
      let back := p₀.codRestrict (N₁.row c).ker
        (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain hc))
          (N₁.row c) (N₁.onto c (P.inDomain hc)))
      let read := fun i => Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
      let cost := ∑ i, (2:ℝ)^m * (‖read i‖ * (‖back‖ * C)) * fixedFee i
      let drift := ((2:ℝ)^m*shift)^2 * ((2:ℝ)^m*C)
      let total := ‖Complex.reCLM‖ * doubleReturnResidualFee m W₀ cost R stressFee drift *
        ‖normalMeanStressReader N₁.stress‖
      ForcingJet (m+3) v ball₀ ball₀ (U ∘ (chart.symm : X → M)) speed ∧
      ForcingJet (m+3) v ball₀ ball₀ (V ∘ (chart.symm : X → M)) speed ∧
      ForcingJet (m+3) d ball₀ ball₀ (U ∘ (chart.symm : X → M)) atProfile ∧
      ForcingJet (m+3) d ball₀ ball₀ (V ∘ (chart.symm : X → M)) atProfile ∧
      0 ≤ total ∧ ∃ err : X → ChartForm X, ContDiffOn ℝ ∞ err ball₀ ∧
        (∀ z ∈ ball₀, ∀ u w, quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ U) z -
          principal z u w = err z u w) ∧
        (∀ k ≤ m, ∀ u w : X, ForcingJet k v ball₀ ball₀ (fun z => err z u w) (total * ‖u‖ * ‖w‖)) ∧
        ∀ (speedWidth : Pos), (speedWidth:ℝ) ≤ 1 →
        ∀ {Cut : Type*} [Fintype Cut] (grid : RegisteredGridSpectrum actual first first first 0 Cut),
        let room := tsupport physicalMask ∪ (tsupport U ∪ tsupport V)
        let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside m
        let price := fun p : ℝ => packetTransitionPrice T (m+2) *
          ((max 1 (site.δ/(speedWidth:ℝ)))^(m+2) * (p/(speedWidth:ℝ)))
        let observed := (max 1 ((speedWidth:ℝ)/(v:ℝ)))^(m+3)*speed
        let feeAt := fun k => packetTransportPrice T k * (max 1 ((site.δ/(v:ℝ))^k) * total)
        let tag := fun a => mixedGridLabel grid.labels a
        let signedRows := fun a => quarticFoldedSourceRows N₁.stress ka ka ka chart chart (tag a) 0 source
        let same := fun a => (grid.partition (mixedGridCell grid.labels a) : M → ℝ) = physicalMask
        let active := fun a => same a ∧ (tag a = label ∨ tag a = -label)
        let data : QuarticComponentData n L grid.count :=
          { wavelength := fun _ => (d:ℝ)^2
            carrier := fun b a => observedIntegerCarrier chart (site.chart b) ball₀
              (materialIntegerPhase (tag a) φ wave)
            principal := fun b a => observedIntegerPrincipal chart (site.chart b) ball₀
              (integerReturnPrincipal N₁.stress (signedRows a))
            meanValue := 0
            packetValue := fun b y a => if active a ∧ (site.chart b).symm y ∈ room then price observed else 0
            meanError := 0
            packetError := fun b y k a => if active a ∧ (site.chart b).symm y ∈ room then feeAt k else 0 }
        let fields := fun a => if tag a = label then mode else mode.registered_neg_imag
        ∀ a, active a →
          grid.reads data a ∧
          data.ModeReady site.chart site.obs F₁ σ₁ site.δ m a (fields a) ∧
          RegisteredCutoffMode e base size₀ (fields a) ∧
          (∀ b, ∀ y ∈ site.obs b, NativePacketBound (site.chart b) y (m+2) site.δ
            (fields a).imagField (data.packetValue b y a)) ∧
          (∀ b, ∀ y ∈ site.obs b, 0 ≤ data.packetValue b y a ∧
            ∀ k ≤ m, 0 ≤ data.packetError b y k a)

theorem exists_registered_cross_chart_pair_all_orders_uniform
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    let ids := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h)).choose
    RegisteredCrossChartPairAt (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) floor cap ids := by
  classical
  intro ids
  unfold RegisteredCrossChartPairAt
  obtain ⟨fee,nn,plans⟩ := exists_registered_cross_chart_slot_all_orders_uniform
    (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) floor cap lower upper
  refine ⟨fee,nn,?_⟩
  intro grade depth m J₀ high site owner tensor met Host law body rad rooms part
  obtain ⟨K,nK,provide⟩ := plans grade depth J₀ high (site:=site) (owner:=owner) (tensor:=tensor) (met:=met)
    (Host:=Host) (law:=law) (body:=body) (rad:=rad) rooms part
  refine ⟨K,nK,?_⟩
  intro preferred charted covering order₀ p₀ scalar stage par ex band
    step arity selected degree slots packets other waves spectral detPrice funded widths early
    mesh ds Route index atoms prim bands lay ticket geometry draw center ratio first Keys decode picked room
    waveData number decodeNumber letters actual cover receipt rate τ velocities
    origins gridChart idx e base size₀ physicalMask
  obtain ⟨θ,sθ,flatθ,purchase⟩ := provide preferred charted covering order₀ p₀ scalar par ex band
    step arity selected packets other waves funded widths early waveData number decodeNumber letters
    cover receipt rate velocities origins gridChart idx
  refine ⟨θ,sθ,flatθ,?_⟩
  intro route slot i j o d c N₁ P t hc ε F₁ σ₁ φ wave l ka chart source χ cell label rows
    anchor atCell tested Z ℓ Δ cG G₀ R₀ R_B F₀ E₀ ord std
    cmp center₀ radius ball₀ Ω field addr ξ β sym carrier G str physical tests pair W gap
    rank geo sample order pell hcG
  rcases purchase route with missed | ⟨contact,buy⟩
  · exact False.elim (missed.1 ⟨anchor,atCell⟩)
  have singleTest : ∀ k : Route, Sum.inl (number k).val ∈ label.support →
      draw k ∉ spectralFailure (ratio k) ε := by
    intro k hk
    have eq : (Sum.inl (number k).val : Key) = l := by
      by_contra ne
      exact (Finsupp.mem_support_iff.mp hk) (Finsupp.single_eq_of_ne ne)
    have same : k = route := number.injective (Fin.ext (Sum.inl.inj eq))
    rwa [same]
  obtain ⟨src,gateSupport,flat,srcJet,gateJet,A,B,a,b,U,V,input,T,r,s,pay,sectionPay,
    sU,sV,supU,supV,represent,cut,cutNeg,priced⟩ :=
    buy anchor atCell label (Or.inl rfl) singleTest std rank geo sample order pell hcG
  refine ⟨src,gateSupport,flat,srcJet,gateJet,A,B,a,b,U,V,input,T,r,s,pay,sectionPay,
    sU,sV,supU,supV,represent,?_⟩
  intro mode combine forcing cov hom src₀ principal
  refine ⟨cut,cutNeg,?_⟩
  intro I _ basis Bmax v x O p
  obtain ⟨K₁,F,α,γ,nk,nf,hα,hγ,tariff,unit⟩ := priced basis
  refine ⟨K₁,F,α,γ,nk,nf,hα,hγ,tariff,?_⟩
  intro z hz unitFee Q mask rowFee freq W₀ cutFee L₀ H₀ rotated speed atProfile
    proj clock w C shift gate gateFee H er ei invFee u v₁ out req size price sectionFee row fixedFee
    re im R stressFee p₀ back read cost drift total
  obtain ⟨real,imag,realD,imagD,nt,err,reg,defect,testsPaid,both⟩ := unit z hz
  refine ⟨real,imag,realD,imagD,nt,err,reg,defect,testsPaid,?_⟩
  intro speedWidth small Cut _ grid region transition move observed feeAt tag signedRows same active
    data fields a₀ selectedRow
  have carry (a : L) : tsupport (site.atlas.part a) ⊆ site.window a :=
    (registered_part_carried site.atlas preferred charted a).trans ((covering a).trans interior_subset)
  have held : tsupport physicalMask ⊆ chart.source := by
    have cellIn : tsupport physicalMask ⊆ e.symm '' ball base size₀ := by
      unfold physicalMask
      rw [← physicalGridSourceBody_inverse_image site origins mesh gridChart idx]
      exact image_mono (physicalGridSourceBody_ball site origins mesh gridChart idx)
    have ownerIn := (part.registered_owner_grid_window rooms par funded carry origins gridChart idx
      i (widths i) contact).2.1
    exact cellIn.trans ownerIn
  have reads : grid.reads data a₀ :=
    registered_pair_read site (chargedPhaseRegister letters other) waves first grid a₀
      N₁.stress o ball₀ physicalMask selectedRow.1 held src
  have positive : 0 ≤ transition := zero_le_one.trans
    (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside m).1
  have pricePos : 0 ≤ move observed := by
    have np : 0 ≤ speed := real.budget.2.1
    have hd := speedWidth.2
    have hT : 0 ≤ packetTransitionPrice transition (m+2) := by
      unfold packetTransitionPrice
      exact add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => by positivity))
    exact mul_nonneg hT (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
      (div_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) np) hd.le))
  have errPos (k : ℕ) : 0 ≤ feeAt k := by
    have posT : 0 ≤ packetTransportPrice transition k := by
      unfold packetTransportPrice
      refine Finset.sum_nonneg (fun i _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun q _ => ?_))) (pow_nonneg positive _))
      positivity
    exact mul_nonneg posT (mul_nonneg (zero_le_one.trans (le_max_left _ _)) nt)
  have sign : ∀ b, ∀ y ∈ site.obs b, 0 ≤ data.packetValue b y a₀ ∧
      ∀ k ≤ m, 0 ≤ data.packetError b y k a₀ := by
    intro b y _
    by_cases mem : (site.chart b).symm y ∈ region
    · simp only [data,if_pos (And.intro selectedRow mem)]
      exact ⟨pricePos,fun k _ => errPos k⟩
    · simp [data,mem]
  have paid : ∀ b, ∀ y ∈ site.obs b, (site.chart b).symm y ∈ region →
      move observed ≤ data.packetValue b y a₀ ∧ ∀ k ≤ m, feeAt k ≤ data.packetError b y k a₀ := by
    intro b y _ mem
    simp only [data,if_pos (And.intro selectedRow mem)]
    exact ⟨le_rfl,fun _ _ => le_rfl⟩
  obtain ⟨reverse,tagEq,fieldEq⟩ : ∃ reverse : Bool,
      tag a₀ = (if reverse then -label else label) ∧
      fields a₀ = (if reverse then mode.registered_neg_imag else mode) := by
    by_cases plus : tag a₀ = label
    · exact ⟨false,plus,if_pos plus⟩
    exact ⟨true,selectedRow.2.resolve_left plus,if_neg plus⟩
  have hw : data.wavelength a₀ ≠ 0 := (pow_pos d.2 2).ne'
  obtain ⟨ready,imPaid⟩ := both reverse speedWidth small data a₀ hw
    (fun b => congrArg (fun s => observedIntegerCarrier chart (site.chart b) ball₀
      (materialIntegerPhase s φ wave)) tagEq)
    (fun b => congrArg (fun s => observedIntegerPrincipal chart (site.chart b) ball₀
      (integerReturnPrincipal N₁.stress (quarticFoldedSourceRows N₁.stress ka ka ka chart chart s 0 source))) tagEq)
    sign paid
  refine ⟨reads,?_,?_,?_,sign⟩
  · rw [fieldEq]
    exact ready
  · rw [fieldEq]
    cases reverse
    · exact cut
    · exact cutNeg
  · intro b y hy
    rw [fieldEq]
    have bound := imPaid b y hy
    have le : (if (site.chart b).symm y ∈ tsupport V then move observed else 0) ≤
        data.packetValue b y a₀ := by
      split
      · rename_i mem
        exact (paid b y hy (Or.inr (Or.inr mem))).1
      · exact (sign b y hy).1
    exact ⟨bound.1.trans le,fun k hk => (bound.2 k hk).trans le⟩

#print axioms exists_registered_cross_chart_pair_all_orders_uniform

theorem exists_registered_cross_chart_pair_all_orders
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ),
      RegisteredCrossChartPairAt (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) floor cap ids := by
  exact ⟨(exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h)).choose,
    exists_registered_cross_chart_pair_all_orders_uniform (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) floor cap lower upper⟩

#print axioms exists_registered_cross_chart_pair_all_orders

theorem exists_registered_cross_chart_pair (grade depth : ℕ)
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    let m := quarticFeedbackBase grade depth 0
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ), ∃ fee : ℕ → ℕ → ℝ,
    (∀ k l, 0 ≤ fee k l) ∧
    ∀ {site : Site} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) site (owner y) tensor met (law (owner y)) (body (owner y)) rad y)
    (part : ReachedGaussianPartition rooms),
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (preferred : L → M), (∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (preferred a)) →
    (∀ a, originalCutoffBody site.atlas preferred a ⊆ interior (site.window a)) →
    ∀ (order₀ p₀ : ℕ) (scalar : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (ex : Fin 2 → ℝ)
    (band : ∀ b, ex b = blockExponent stage ∨ ex b = blockExponent stage+2*par.β)
    (step : Fin 2 → Pos)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    {degree slots : ℕ}
    (packets : ∀ b : Fin 2, ∀ v : Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b),
      RadialFixedMomentPacket (arity v.1) degree slots)
    (other : Key → M → ℝ) (waves : Key → ℝ)
    {spectral detPrice : Pos},
    OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive →
    (∀ i : ↥part.labels, 16*(33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
      ≤ part.width i.val) →
    (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds rad floor cap) →
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let ds := fun b => (⟨Real.sqrt (site.amplitude^(ex b)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let Route := Σ b : Fin 2, Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b) × Fin slots
    let index := fun b i => (Fintype.equivFin (part.chargedGridIndex rooms i (step b))).symm
    let atoms := fun b i a => part.radialSiteMomentAtoms rooms order₀ i (arity i) (selected i)
      (packets b ⟨i,index b i a⟩)
    let prim := fun b i => part.chargedGridPrimary rooms order₀ p₀ scalar par (band b) i (ds b) (step b)
    let bands := fun b : Fin 2 => (⟨originalSiteLatticeWeight (atoms b) (prim b)
      (fun _ => (ds b:ℝ)^2),sampledPrimaryLabel⟩ : Weight)
    let lay := fun b : Fin 2 => Σ p : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i (step b)))),
      Fin 1 × Fin slots
    let ticket := fun k : Route => Fintype.equivFin (lay k.1)
      ⟨⟨k.2.1,Fintype.equivFin (part.chargedGridIndex rooms k.2.1 (step k.1)) k.2.2.1⟩,0,k.2.2.2⟩
    let geometry := fun b => part.chargedGridPhaseData rooms order₀ (step b) (ds b) (atoms b)
    let draw := fun k : Route => (packets k.1 ⟨k.2.1,k.2.2.1⟩).rule.node k.2.2.2
    let center := fun k : Route => physicalLatticeSite (step k.1:ℝ) k.2.2.1.2.val
    let ratio := fun k : Route => (rooms k.2.1.val).packet.fieldRatio k.2.2.1.1 (center k) ∘
      (rooms k.2.1.val).packet.key k.2.2.1.1 ∘ radialMomentCommonRead (rooms k.2.1.val).packet.sheet
        (rooms k.2.1.val).packet.arity (arity k.2.1) (selected k.2.1)
    let first := registered_band_weight bands
    let Keys := Σ b : Fin 2, Fin (bands b).weight.count
    let decode : Fin first.weight.count ≃ Keys := (Fintype.equivFin Keys).symm
    let picked := fun a : Fin first.weight.count => geometry (decode a).1 (decode a).2
    let room := fun a : Fin first.weight.count => ((Fintype.equivFin (lay (decode a).1)).symm (decode a).2).1.1
    (∀ a, first.weight.wavelength a = waves (Sum.inl a.val) ∧
      waves (Sum.inl a.val) = site.amplitude^(ex (decode a).1)) →
    ∀ (number : Route ≃ Fin first.weight.count), (∀ k, decode (number k) = ⟨k.1,ticket k⟩) →
    ∀ (letters : Fin first.weight.count → FixedGaussianMaterial site),
    let actual := site.withMaterialPhases (chargedPhaseRegister letters other) waves
    ∀ (cover : MixedPrimaryCover actual first), part.ChargedBufferedLayout rooms cover letters picked room →
    ∀ (rate : ForcingSeedRate),
    let τ := par.β+par.η
    (∀ jj : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage+2*par.β) →
      ∀ o : L, ∀ z ∈ site.obs o,
      let width : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      actual.observedVelocityWindow first o (quarticFeedbackSourceOrder grade depth jj) width rate τ 0 z) →
    ∀ (origins : L → X) (gridChart : L) (idx : Fin n → ℤ),
    let e := site.chart gridChart
    let base := nativeGridCenter (origins gridChart) mesh idx
    let size₀ := materialGridRadius n mesh
    let physicalMask := physicalGridMask site.atlas site.center site.scale origins mesh gridChart idx
    ∃ θ : M → ℝ, ContMDiff IM 𝓘(ℝ,ℝ) ∞ θ ∧
      (∀ p ∈ tsupport physicalMask, θ =ᶠ[𝓝 p] fun _ => 1) ∧
    ∀ route : Route,
    let slot := number route
    let i := route.2.1
    let j := route.2.2.1.1
    let o := owner i.val
    let d := ds route.1
    let c := center route
    let N₁ := (rooms i.val).normal
    let P := (rooms i.val).packet
    let t := P.key j (radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw route))
    let hc : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2
      ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step route.1) _).mp route.2.2.1.2.property)).1
    let ε := site.amplitude^par.η
    let F₁ := site.reference
    let σ₁ := site.σ
    let φ := actual.phase o
    let wave := actual.wavelength o
    let l : Key := .inl slot.val
    let ka := first.carriers φ wave
    let chart := site.chart o
    let source := chart.target.indicator (physicalMask ∘ (chart.symm : X → M))
    let χ := chart.target.indicator (θ ∘ (chart.symm : X → M))
    let cell := tsupport physicalMask ∩ tsupport (part.amplitude rooms i)
    let label := Finsupp.single l (2:ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
    ∀ anchor ∈ cell,
    draw route ∉ spectralFailure (ratio route) ε →
    ∀ {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ},
    P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis →
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let center₀ := chart anchor
    let radius := 2*(cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ)))
    let ball₀ := ball center₀ radius
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let physical := field.angular.physical addr (field.inside c hc t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
    Module.finrank ℝ sym.ker = 2 →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ball₀ ⊆ Z → m+4 ≤ ord → 0 < ℓ → 0 < cG →
    tsupport source ⊆ ball₀ ∧ tsupport χ ⊆ ball₀ ∧
    (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ => 1) ∧
    ForcingJet (m+4) mesh univ univ source K ∧ ForcingJet (m+4) mesh univ univ χ K ∧
    ∃ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (U V : M → Y) (input : Fin 2 → SchwartzMap X ℂ)
      (T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ X)
      (r s : SchwartzMap X (StrongDual ℝ (N₁.row c).ker)),
      ((∀ i y, let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) (field.angular.left addr i)
          input i y = ((rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ))/2) ∧
        ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
            ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
      ((∀ v : StrongDual ℝ (N₁.row c).ker, (∀ i, v (tests i) = 0) ↔ sym (T v) = v) ∧
        (∀ y (q : (N₁.row c).ker), let x := c+(d:ℝ) • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
          r y q = (rows.1 x v)/2 ∧ s y q = (rows.2 x v)/2) ∧
        let H := P.ordinaryKernelAction j c t 2 A B
        let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
        let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
        a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T (s-SchwartzMap.postcompCLM im H) ∧
        b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T (r-SchwartzMap.postcompCLM re H) ∧
        T = mixedStressRangeSection N₁.stress (N₁.row c) ξ ∧
        let er := r-SchwartzMap.postcompCLM re H
        let ei := s-SchwartzMap.postcompCLM im H
        let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
          (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
        (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
        ∀ k l : ℕ,
          SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
          SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
      ∃ sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U, ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω χ
        (ordinaryReturnCovectors c d β carrier A B a b) carrier rows.1 rows.2 U V ∧
      let mode := registeredHarmonicMode U V sU
      let combine := fun (p q : StrongDual ℝ S) =>
        Complex.ofRealCLM.comp p + Complex.I • (Complex.ofRealCLM.comp q)
      let forcing := fun z => combine (rows.1 z) (rows.2 z)
      let cov := ordinaryReturnCovectors c d β carrier A B a b
      let hom := fun z => combine (homogeneousStress N₁.stress G (fun y => χ y • (cov y).1) z)
        (homogeneousStress N₁.stress G (fun y => χ y • (cov y).2) z)
      let src := fun u w z => forcing z (N₁.stress.symm (symmetricSquareProduct X u w))
      let principal := fun z u w => (carrier z * src u w z).re
      RegisteredCutoffMode e base size₀ mode ∧
      RegisteredCutoffMode e base size₀ mode.registered_neg_imag ∧
      ∀ {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker),
      let Bmax := ‖Coefficients.ReachedShape.assembleShapeRows h N₁.stress‖ *
        (|F₀| * |E₀| * (|σ₁⁻¹| * (|G₀| / ℓ)))
      let v : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
      let x := fun y : X => c+(d:ℝ) • y
      let O := x ⁻¹' ball₀
      let p := (max 1 ((v:ℝ)/ℓ))^(m+4)
      ∃ K₁ F α γ : ℝ, 0 ≤ K₁ ∧ 0 ≤ F ∧ 0 ≤ α ∧ 0 ≤ γ ∧
      RegisteredSlotTariff h N₁.stress (N₁.metric c) (m+3) cG (p*|G₀|) Bmax
        (p*|R₀*Δ| / ℓ) |R_B| (p*|F₀|) (p*|E₀|) α γ ∧
      ∀ z ∈ ball₀,
      let unitFee := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ (m+3):ℝ) *
        rate.value site.amplitude site.δ τ 0
      let Q := (2*(2:ℝ)^(m+3))*unitFee*unitFee
      let mask := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+3)*K
      let rowFee := (2:ℝ)^(m+3)*mask*(‖integerFeedbackStressRead N₁.stress‖*(Q+Q))
      let freq := (max 1 ‖(2:ℝ) • ξ‖)^(m+4)
      let W₀ := ‖Complex.ofRealCLM‖*freq + (2:ℝ)^(m+4)*freq*‖Complex.I‖
      let cutFee := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+4)*K
      let L₀ := registeredSlotProfileFee (m+4) d β A B a b cutFee W₀
      let H₀ := registeredSlotStressFee N₁.stress (m+3) v cG (p*|G₀|) L₀
      let rotated := (2:ℝ)^(m+3)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*W₀)*rowFee
      let speed := α*(|σ₁| * L₀) + γ*(H₀ + |(1/2:ℝ)| * rotated)
      let atProfile := (max 1 ((d:ℝ)/(v:ℝ)))^(m+3)*speed
      let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
      let clock := registeredProjectionScale m (R₀*Δ)*ℓ
      let w := max (d:ℝ) clock
      let C := (max 1 (w/clock))^(m+1)*F
      let shift := max ((radius+dist center₀ z)/w) ((d:ℝ)/w)*C + ‖proj z-proj c‖
      let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
      let gateFee := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(m+1)*K
      let H := P.ordinaryKernelAction j c t 2 A B
      let er := r-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM) H
      let ei := s-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM) H
      let invFee := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
      let u := 1+ordinaryPrimitiveGramPrice 2 W
      let v₁ := (1+ordinaryPhysicalRowPrice 2 W)^2
      let out := Finset.Iic (m+2,m+1)
      let req := out.biUnion fun i => ids i.1 i.2
      let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
      let price := (2:ℝ)^(m+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v₁
      let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i ei) +
        ∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i er)
      let row := (max 1 ((d:ℝ)/ℓ))^(m+1)*|G₀|
      let fixedFee := fun i : I =>
        let ev := ContinuousLinearMap.apply ℝ S (basis i).val
        registeredKernelFee N₁.stress ξ β m d ⟨1,zero_lt_one⟩ gate K₁ gateFee
          (‖ev‖*C) (‖ev‖*shift) cG row sectionFee price gap size
      let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
      let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
      let R := ‖re‖*rowFee+‖im‖*rowFee
      let stressFee := ‖re‖*H₀+‖im‖*H₀
      let p₀ := proj c
      let back := p₀.codRestrict (N₁.row c).ker
        (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain hc))
          (N₁.row c) (N₁.onto c (P.inDomain hc)))
      let read := fun i => Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
      let cost := ∑ i, (2:ℝ)^m * (‖read i‖ * (‖back‖ * C)) * fixedFee i
      let drift := ((2:ℝ)^m*shift)^2 * ((2:ℝ)^m*C)
      let total := ‖Complex.reCLM‖ * doubleReturnResidualFee m W₀ cost R stressFee drift *
        ‖normalMeanStressReader N₁.stress‖
      ForcingJet (m+3) v ball₀ ball₀ (U ∘ (chart.symm : X → M)) speed ∧
      ForcingJet (m+3) v ball₀ ball₀ (V ∘ (chart.symm : X → M)) speed ∧
      ForcingJet (m+3) d ball₀ ball₀ (U ∘ (chart.symm : X → M)) atProfile ∧
      ForcingJet (m+3) d ball₀ ball₀ (V ∘ (chart.symm : X → M)) atProfile ∧
      0 ≤ total ∧ ∃ err : X → ChartForm X, ContDiffOn ℝ ∞ err ball₀ ∧
        (∀ z ∈ ball₀, ∀ u w, quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ U) z -
          principal z u w = err z u w) ∧
        (∀ k ≤ m, ∀ u w : X, ForcingJet k v ball₀ ball₀ (fun z => err z u w) (total * ‖u‖ * ‖w‖)) ∧
        ∀ (speedWidth : Pos), (speedWidth:ℝ) ≤ 1 →
        ∀ {Cut : Type*} [Fintype Cut] (grid : RegisteredGridSpectrum actual first first first 0 Cut),
        let room := tsupport physicalMask ∪ (tsupport U ∪ tsupport V)
        let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside m
        let price := fun p : ℝ => packetTransitionPrice T (m+2) *
          ((max 1 (site.δ/(speedWidth:ℝ)))^(m+2) * (p/(speedWidth:ℝ)))
        let observed := (max 1 ((speedWidth:ℝ)/(v:ℝ)))^(m+3)*speed
        let feeAt := fun k => packetTransportPrice T k * (max 1 ((site.δ/(v:ℝ))^k) * total)
        let tag := fun a => mixedGridLabel grid.labels a
        let signedRows := fun a => quarticFoldedSourceRows N₁.stress ka ka ka chart chart (tag a) 0 source
        let same := fun a => (grid.partition (mixedGridCell grid.labels a) : M → ℝ) = physicalMask
        let active := fun a => same a ∧ (tag a = label ∨ tag a = -label)
        let data : QuarticComponentData n L grid.count :=
          { wavelength := fun _ => (d:ℝ)^2
            carrier := fun b a => observedIntegerCarrier chart (site.chart b) ball₀
              (materialIntegerPhase (tag a) φ wave)
            principal := fun b a => observedIntegerPrincipal chart (site.chart b) ball₀
              (integerReturnPrincipal N₁.stress (signedRows a))
            meanValue := 0
            packetValue := fun b y a => if active a ∧ (site.chart b).symm y ∈ room then price observed else 0
            meanError := 0
            packetError := fun b y k a => if active a ∧ (site.chart b).symm y ∈ room then feeAt k else 0 }
        let fields := fun a => if tag a = label then mode else mode.registered_neg_imag
        ∀ a, active a →
          grid.reads data a ∧
          data.ModeReady site.chart site.obs F₁ σ₁ site.δ m a (fields a) ∧
          RegisteredCutoffMode e base size₀ (fields a) ∧
          (∀ b, ∀ y ∈ site.obs b, NativePacketBound (site.chart b) y (m+2) site.δ
            (fields a).imagField (data.packetValue b y a)) ∧
          (∀ b, ∀ y ∈ site.obs b, 0 ≤ data.packetValue b y a ∧
            ∀ k ≤ m, 0 ≤ data.packetError b y k a) := by
  intro m
  obtain ⟨ids,fee,nn,plans⟩ := exists_registered_cross_chart_pair_all_orders
    (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) floor cap lower upper
  exact ⟨ids,fee,nn,plans grade depth (m+4) le_rfl⟩

#print axioms exists_registered_cross_chart_pair

end RegisteredJoinedSlot
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
