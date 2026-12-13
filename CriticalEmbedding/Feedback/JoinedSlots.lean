import CriticalEmbedding.Feedback.CompletePrice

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
@[reducible] private local instance (priority := 2500) registeredJoinRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n

local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M

/-- Stack the actual fields, keeping their original wavelengths. Only
the integer names are changed to make the two alphabets disjoint. -/
def registered_band_weight (U : Fin 2 → Weight) : Weight :=
  let I := Σ t : Fin 2, Fin (U t).weight.count
  let read := (Fintype.equivFin I).symm
  let W : QuarticWeight n M :=
    ⟨Fintype.card I, (U 0).weight.mean + (U 1).weight.mean,
      fun a => (U (read a).1).weight.realField (read a).2,
      fun a => (U (read a).1).weight.imagField (read a).2,
      (U 0).weight.meanSmooth.add (U 1).weight.meanSmooth,
      fun a => (U (read a).1).weight.realSmooth (read a).2,
      fun a => (U (read a).1).weight.wavelength (read a).2⟩
  ⟨W,sampledPrimaryLabel⟩

theorem registered_band_weight_field (U : Fin 2 → Weight) :
    (registered_band_weight U).weight.field = (U 0).weight.field + (U 1).weight.field := by
  let I := Σ t : Fin 2, Fin (U t).weight.count
  let read := (Fintype.equivFin I).symm
  let field := fun p : I => (U p.1).weight.realField p.2
  unfold QuarticWeight.field
  change (U 0).weight.mean + (U 1).weight.mean + (∑ a, field (read a)) = _
  rw [read.sum_comp field]
  dsimp only [I,field]
  rw [Fintype.sum_sigma,Fin.sum_univ_two]
  abel

#print axioms registered_band_weight_field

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

@[reducible] private local instance registeredJoinedFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredJoinedFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- Decode either band at the actual global letter. The rows use the
entire joined weight. The selected word supplies the spectral test at
the packet's own angular node, and the charged mesh and velocity tables
supply the bounds in its source chart. -/
theorem exists_registered_joined_slot_or_zero (grade depth : ℕ)
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    let m := quarticFeedbackBase grade depth 0
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ), ∃ fee : ℕ → ℕ → ℝ, ∃ K : ℝ,
    (∀ k l, 0 ≤ fee k l) ∧ 0 ≤ K ∧
    ∀ {site : Site} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) site (owner y) tensor met (law (owner y)) (body (owner y)) rad y)
    (part : ReachedGaussianPartition rooms) (order₀ p₀ : ℕ) (scalar : ℝ) {stage : ℕ}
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
    ∀ (route : Route) (origins : L → X) (idx : Fin n → ℤ),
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
    let cell := physicalGridSourceBody site.atlas site.center site.scale origins mesh o idx
    let source := nativeGridMaskExtension site.atlas site.center site.scale origins mesh o idx
    let label := Finsupp.single l (2:ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
    ((¬ (cell ∩ cover.body slot).Nonempty) ∧ rows = 0 ∧
      quarticFoldedSourceRows N₁.stress ka ka ka chart chart (-label) 0 source = 0) ∨
    ((cell ∩ cover.body slot).Nonempty ∧
    ∀ word : Key →₀ ℤ, (word = label ∨ word = -label) →
    (∀ k : Route, Sum.inl (number k).val ∈ word.support → draw k ∉ spectralFailure (ratio k) ε) →
    ∀ {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ},
    P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis →
    let center₀ := nativeGridCenter (origins o) mesh idx
    let radius := materialGridRadius n mesh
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
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ ball₀ ∧
      (∀ z ∈ cell, χ =ᶠ[𝓝 z] fun _ => 1) ∧ ForcingJet (m+4) mesh univ univ χ K ∧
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
      RegisteredCutoffMode chart center₀ radius mode ∧
      ∀ {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker),
      let Bmax := ‖Coefficients.ReachedShape.assembleShapeRows h N₁.stress‖ *
        (|F₀| * |E₀| * (|σ₁⁻¹| * (|G₀| / ℓ)))
      let v : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
      let x := fun y : X => c+(d:ℝ) • y
      let O := x ⁻¹' ball₀
      let p := (max 1 ((v:ℝ)/ℓ))^(m+4)
      ∃ grid K₁ F α γ : ℝ, 0 ≤ grid ∧ 0 ≤ K₁ ∧ 0 ≤ F ∧ 0 ≤ α ∧ 0 ≤ γ ∧
      RegisteredSlotTariff h N₁.stress (N₁.metric c) (m+3) cG (p*|G₀|) Bmax
        (p*|R₀*Δ| / ℓ) |R_B| (p*|F₀|) (p*|E₀|) α γ ∧
      ∀ z ∈ ball₀,
      let a₁ := fun _ : Option (Fin first.weight.count) => rate.value actual.amplitude actual.δ τ 0
      let Q := quarticSourcePrice ka ka ka (m+3) a₁ a₁ a₁
      let mask := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+3)*grid
      let rowFee := (2:ℝ)^(m+3)*mask*(‖integerFeedbackStressRead N₁.stress‖*(Q label 0+Q (-label) 0))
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
        ∀ (speedWidth : Pos), (speedWidth:ℝ) ≤ 1 → ∀ {N : ℕ} («D» : QuarticComponentData n L N) (s : Fin N),
        let room := tsupport (physicalGridMask site.atlas site.center site.scale origins mesh o idx) ∪
          (tsupport U ∪ tsupport V)
        let T := site.atlas.integerPacketTransitionCost site.atlas.observationBody
          (fun i => (site.atlas.compact_observationBody i).isClosed) site.atlas.observationBody_subset_source m
        let price := fun p : ℝ => packetTransitionPrice T (m+2) *
          ((max 1 (site.δ/(speedWidth:ℝ)))^(m+2) * (p/(speedWidth:ℝ)))
        let observed := (max 1 ((speedWidth:ℝ)/(v:ℝ)))^(m+3)*speed
        «D».wavelength s ≠ 0 →
        (∀ i, «D».carrier i s = observedIntegerCarrier chart (site.chart i) ball₀ carrier) →
        (∀ i, «D».principal i s = observedIntegerPrincipal chart (site.chart i) ball₀ src) →
        (∀ i, ∀ z ∈ site.obs i, 0 ≤ «D».packetValue i z s ∧ ∀ k ≤ m, 0 ≤ «D».packetError i z k s) →
        (∀ i, ∀ z ∈ site.obs i, (site.chart i).symm z ∈ room →
          price observed ≤ «D».packetValue i z s ∧ ∀ k ≤ m, packetTransportPrice T k *
            (max 1 ((site.δ/(v:ℝ))^k) * total) ≤ «D».packetError i z k s) →
        «D».ModeReady site.chart site.obs F₁ σ₁ site.δ m s mode ∧
        ∀ i, ∀ z ∈ site.obs i, NativePacketBound (site.chart i) z (m+2) site.δ V
          (if (site.chart i).symm z ∈ tsupport V then price observed else 0)) := by
  classical
  intro m
  obtain ⟨ids,fee,nn,solve⟩ := exists_registered_physical_slot_solve_complete
    (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) floor cap lower upper
  obtain ⟨K,plateau⟩ := exists_registered_native_plateau_prices n (m+4)
  refine ⟨ids,fee,K,nn,K.2,?_⟩
  intro site owner tensor met Host law body rad rooms part order₀ p₀ scalar stage par ex band
    step arity selected degree slots packets other waves spectral detPrice funded widths early
    mesh ds Route index atoms prim bands lay ticket geometry draw center ratio first Keys decode picked room
    waveData number decodeNumber letters actual cover receipt rate τ velocities route origins idx
    slot i j o d c N₁ P t hc ε F₁ σ₁ φ wave l ka chart cell source label rows
  have encoded : decode slot = ⟨route.1,ticket route⟩ := decodeNumber route
  have roomEq : room slot = i := by
    change ((Fintype.equivFin (lay (decode slot).1)).symm (decode slot).2).1.1 = i
    rw [encoded]
    simp only [ticket,Equiv.symm_apply_apply,i]
  let mat := letters slot
  have own : cover.source slot = o := by
    rw [← (receipt.1 slot).2.1,(receipt.2 slot).1,roomEq]
  have ownerEq : mat.source = o := (receipt.1 slot).2.1.trans own
  have chartEq : mat.chart = chart := congrArg site.chart ownerEq
  have data := receipt.2 slot
  rw [roomEq] at data
  have bodyEq : mat.body = closedBall (rooms i.val).center (part.width i.val) := data.2.1
  by_cases contact : (cell ∩ cover.body slot).Nonempty
  swap
  · have inside : cover.body slot ⊆ chart.target := by
      rw [← chartEq]
      exact (receipt.1 slot).2.2.2.2.trans mat.target
    exact Or.inl ⟨contact,registered_double_contact actual first cover (fun _ => rfl)
      slot N₁.stress origins mesh o idx own inside contact⟩
  refine Or.inr ⟨contact,?_⟩
  intro word orientation tested Z ℓ Δ cG G₀ R₀ R_B F₀ E₀ ord std
    center₀ radius ball₀ Ω field addr ξ β sym carrier G str physical tests pair W gap
    rank geo sample order pell hcG
  have letter : Sum.inl (number route).val ∈ word.support := by
    apply Finsupp.mem_support_iff.mpr
    rcases orientation with sign|sign <;> simp [sign,label,l,slot]
  have pos : 0 < ε := Real.rpow_pos_of_pos site.positive _
  have sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε :=
    Endpoint.spectralSeparated_of_not_failure (tested route letter)
  have paid : P.PolynomialGaussianBounds P.samplingRadius floor cap := by
    change (rooms i.val).packet.PolynomialGaussianBounds (rooms i.val).packet.samplingRadius floor cap
    rw [(rooms i.val).sample_eq]
    exact early i
  obtain ⟨tiny,fits,collar⟩ := registered_charged_mesh_collar site par funded (part.width i.val) (widths i)
  let read := fun k : Route =>
    let P₀ := (rooms k.2.1.val).packet
    let field₀ := P₀.original k.2.2.1.1
    let t₀ := P₀.key k.2.2.1.1 (radialMomentCommonRead P₀.sheet P₀.arity
      (arity k.2.1) (selected k.2.1) (draw k))
    (owner k.2.1.val,center k,
      field₀.frequency (center k,field₀.offset (center k)+P₀.samplingRadius • t₀.val))
  let recover := fun e : lay route.1 => (⟨route.1,e.1.1,index route.1 e.1.1 e.1.2,e.2.2⟩ : Route)
  have back : recover ((Fintype.equivFin (lay route.1)).symm (ticket route)) = route := by
    simp only [recover,ticket,index,Equiv.symm_apply_apply]
  have address : geometry route.1 (ticket route) =
      read (recover ((Fintype.equivFin (lay route.1)).symm (ticket route))) :=
    (Endpoint.charged_grid_ordinary_address rooms part order₀ (step route.1) d
      (atoms route.1) (ticket route)).1
  rw [back] at address
  have pick : picked slot = (o,c,ξ) :=
    (congrArg (fun p : Keys => geometry p.1 p.2) encoded).trans address
  have freqEq : mat.frequency = ξ := (receipt.1 slot).2.2.2.1.trans
    (congrArg (fun p => p.2.2) pick)
  obtain ⟨y,hy,live⟩ := contact
  have hit : cell.Nonempty := ⟨y,hy⟩
  have witness : y ∈ ball₀ := physicalGridSourceBody_ball site origins mesh o idx hy
  have partHit : chart.symm y ∈ tsupport (part.part i : M → ℝ) := by
    rw [← ((part.amplitude_data rooms).1 i).2.2.1]
    have mapped : mat.chart.symm y ∈ tsupport (part.amplitude rooms i) :=
      data.2.2 ⟨y,live,rfl⟩
    rwa [chartEq] at mapped
  have half : y ∈ ball (rooms i.val).center (part.width i.val/2) := by
    have here : y ∈ chart.target := by
      rw [← chartEq]
      exact mat.target ((receipt.1 slot).2.2.2.2 live)
    have «near» : chart (chart.symm y) ∈ ball (rooms i.val).center (part.width i.val/2) :=
      (part.subordinate i partHit).2
    rwa [chart.right_inv here] at «near»
  have wide : ball₀ ⊆ mat.body := by
    rw [bodyEq]
    intro z hz
    apply mem_closedBall.mpr
    have step₁ : dist z center₀ < radius := mem_ball.mp hz
    have step₂ : dist center₀ y < radius := (dist_comm _ _).trans_lt (mem_ball.mp witness)
    have step₃ := mem_ball.mp half
    exact (dist_triangle z y (rooms i.val).center).trans
      ((add_le_add (dist_triangle z center₀ y) le_rfl).trans (by
        linarith only [step₁,step₂,step₃,collar]))
  have roomIn : ball₀ ⊆ P.window := by
    intro z hz
    have here := wide hz
    rw [bodyEq] at here
    exact (rooms i.val).subset ((part.buffer i.val).2 here).1
  have contained : ball₀ ⊆ Ω := fun _ hz => ⟨roomIn hz,N₁.inside (P.inDomain (roomIn hz))⟩
  have seen : ball₀ ⊆ site.obs o := ball_subset_closedBall.trans
    (physicalGrid_closedBall_observed site origins mesh o idx hit fits)
  have atlas : chart ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center _) site.scale
  have phaseSmooth (a : Fin first.weight.count) :
      ContDiffOn ℝ ∞ (φ (.inl a.val)) Ω := by
    intro z hz
    change ContDiffWithinAt ℝ ∞ (chargedPhaseRegister letters other (.inl a.val) ∘
      (chart.symm : X → M)) Ω z
    simp only [chargedPhaseRegister,dif_pos a.isLt]
    exact ((((letters a).extension.smooth _).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas atlas hz.2)).contDiffAt).contDiffWithinAt
  let tab := WeightCarrierTable.integer first.weight first.label φ wave
  have regular (a : Fin first.weight.count) : ContDiffOn ℝ ∞ (tab.phase a) Ω := by
    have one : tab.phase a = fun z => Complex.exp (Complex.I*((φ (.inl a.val) z/wave (.inl a.val):ℝ):ℂ)) := by
      funext z
      change materialIntegerPhase (Finsupp.single (.inl a.val : Key) 1) _ _ z = _
      simp [materialIntegerPhase]
    rw [one]
    exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((phaseSmooth a).div_const _))).cexp
  have imag (a : Fin first.weight.count) : ContMDiff IM 𝓘(ℝ,Y) ∞ (first.weight.imagField a) := by
    let b := (decode a).1
    let k := (Fintype.equivFin (lay b)).symm (decode a).2
    exact ((atoms b k.1.1 k.1.2).positions (prim b k.1.1 k.1.2)).imagSmooth k.2.2
  have small : (d:ℝ) ≤ 1 := (funded.2.2.2.2.1 (ex route.1) (band route.1)).trans tiny
  have waveEq : wave l = (d:ℝ)^2 := by
    have eq := (waveData slot).2
    rw [encoded] at eq
    exact eq.trans (Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)).symm
  have positive : 0 < wave l := by rw [waveEq]; exact pow_pos d.2 2
  have scale : (d:ℝ) = registeredHarmonicScale (wave l) 2 := by
    rw [registeredHarmonicScale,waveEq]
    have eq : 2*(d:ℝ)^2/((2:ℤ):ℝ) = (d:ℝ)^2 := by push_cast; ring
    rw [eq,Real.sqrt_sq d.2.le]
  have metric : ∀ z ∈ Ω, N₁.metric z = N₁.metric c := by
    intro z _
    have eq : N₁.metric = fun _ => met := (rooms i.val).metric_eq
    rw [eq]
  have nz : σ₁ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  obtain ⟨χ,hχ,cχ,held,flat,gate⟩ := plateau site origins mesh o idx
  obtain ⟨A,B,a,b,U,V,input,T,r,s,profiles,complement,sU,sV,ku,kv,reps,result⟩ :=
    solve site origins mesh o idx P j std c hc t pos sel paid site.smooth nz ka ka ka
      imag imag imag regular regular regular χ hχ cχ l 2 (by decide) 0 d φ wave (phaseSmooth slot)
      rank metric geo hit fits roomIn held flat positive scale small
  refine ⟨χ,hχ,cχ,held,flat,gate,A,B,a,b,U,V,input,T,r,s,profiles,complement,sU,sV,ku,kv,reps,?_⟩
  intro mode combine forcing cov hom src principal
  refine ⟨result.1,?_⟩
  intro I _ basis Bmax v x O p
  have bound : ∀ z ∈ ball₀, ‖N₁.row z‖ ≤ Bmax := registered_slot_row_value N₁ geo
    (P.openWindow.inter chart.open_target) contained (fun _ hz => P.inDomain (roomIn hz))
    sample (by omega) pell
  have affine : ∀ z ∈ O, φ l =ᶠ[𝓝 (x z)] fun u => ξ (u-mat.center) := by
    intro z hz
    have owned := mat.registered_double_affine (wide (show x z ∈ ball₀ from hz))
    rw [chartEq,freqEq] at owned
    change chargedPhaseRegister letters other (.inl slot.val) ∘ (chart.symm : X → M) =ᶠ[𝓝 (x z)] _
    simpa only [chargedPhaseRegister,dif_pos slot.isLt] using owned
  obtain ⟨grid,K₁,F,α,γ,ng,nk,nf,hα,hγ,tariff,ready⟩ :=
    result.2 m mat.center basis Bmax K sample order pell hcG tiny bound affine gate
  refine ⟨grid,K₁,F,α,γ,ng,nk,nf,hα,hγ,tariff,?_⟩
  intro z hz
  have narrow : (v:ℝ) ≤ d := by
    change (d:ℝ)^2 ≤ d
    rw [pow_two]
    exact mul_le_of_le_one_right d.2.le small
  have observed (u : X) (hu : u ∈ site.obs o) :
      actual.observedVelocityWindow first o (m+3) d rate τ 0 u := by
    obtain ⟨O₁,cost,opened,member,sub,table,paid₁⟩ :=
      velocities 0 (ex route.1) (band route.1) o u hu
    refine ⟨O₁,cost,opened,member,sub,?_,paid₁⟩
    have short {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
        {f : X → V₁} {C : ℝ} (jet : ForcingJet (m+3+depth) d O₁ {u} f C) :
        ForcingJet (m+3) d O₁ {u} f C :=
      ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
        fun k hk => jet.budget.2.2 k (hk.trans (Nat.le_add_right _ _))⟩
    exact fun a => ⟨short (table a).1,short (table a).2⟩
  have speed := registered_slot_velocity_table actual first o (U:=ball₀) seen narrow observed
  let price := fun _ : Option (Fin first.weight.count) => rate.value actual.amplitude actual.δ τ 0
  exact ready z hz price price price speed (fun _ => speed) (fun _ => speed)

#print axioms exists_registered_joined_slot_or_zero
/-- On the owner's actual solve region the constant entry price is
available for the full table. For each folded row we sum the original
fees at one point before taking the uniform bound. -/
theorem registered_owner_folded_velocity
    (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ) (W : Weight)
    (carry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (a : L) {U : Set X} (inside : U ⊆ CenteredGaussianMenu.sourceInterior site a)
    {N J : ℕ} (lower : N ≤ J) {v b : Pos} (fit : (v:ℝ) ≤ b) (small : (v:ℝ) ≤ 1)
    {rate : ForcingSeedRate} {τ : ℝ}
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (source : X → ℝ)
    {«D» : ℝ} {mesh : Pos} {G : ℕ} (enough : N ≤ G)
    (cut : ForcingJet G mesh univ univ source «D») :
    let actual := site.withMaterialPhases phase wave
    let chart := site.chart a
    let tab := WeightCarrierTable.integer W.weight W.label (actual.phase a) (actual.wavelength a)
    let ka := W.carriers (actual.phase a) (actual.wavelength a)
    let fee := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N:ℝ) *
      rate.value site.amplitude site.δ τ 0
    let Q := (2*(2:ℝ)^N)*fee*fee
    let maskFee := (max 1 ((v:ℝ)/(mesh:ℝ)))^N*«D»
    let rowFee := (2:ℝ)^N*maskFee*(‖integerFeedbackStressRead j‖*(Q+Q))
    (∀ o, ∀ y ∈ site.obs o, actual.observedVelocityWindow W o J b rate τ 0 y) →
    FullVelocityJetTable tab chart N v U U (fun _ => fee) ∧
    ∀ label : Key →₀ ℤ,
      let rows := quarticFoldedSourceRows j ka ka ka chart chart label 0 source
      ForcingJet N v U U rows.1 rowFee ∧ ForcingJet N v U U rows.2 rowFee := by
  classical
  intro actual chart tab ka fee Q maskFee rowFee observed
  have nn : 0 ≤ fee := mul_nonneg (NNReal.coe_nonneg _)
    (rate.value_nonneg site.positive.le (Real.rpow_pos_of_pos site.positive _).le τ 0)
  have windows (z : X) (hz : z ∈ U) :=
    registered_owner_velocity_window (rate:=rate) (τ:=τ) (prior:=0) site phase wave W carry a z
      (interior_subset (inside hz)).1 (interior_subset (inside hz)).2 lower fit small observed
  constructor
  · intro i
    have each (z : X) (hz : z ∈ U) : ∃ P : Set X, IsOpen P ∧ z ∈ P ∧
        ForcingJet N v P {z} (fun y => (fullIntegerVelocityOperators tab chart y i).1) fee ∧
        ForcingJet N v P {z} (fun y => (fullIntegerVelocityOperators tab chart y i).2) fee := by
      obtain ⟨P,cost,op,mem,_,table,sum⟩ := windows z hz
      have bound : cost i ≤ fee :=
        (Finset.single_le_sum (f:=cost) (fun l _ => (table l).1.budget.2.1) (Finset.mem_univ i)).trans sum
      exact ⟨P,op,mem,(table i).1.increase bound,(table i).2.increase bound⟩
    exact ⟨registered_owner_glue nn (fun z hz => by
        obtain ⟨P,op,mem,left,_⟩ := each z hz
        exact ⟨P,op,mem,left⟩),
      registered_owner_glue nn (fun z hz => by
        obtain ⟨P,op,mem,_,right⟩ := each z hz
        exact ⟨P,op,mem,right⟩)⟩
  intro label rows
  have dm := cut.budget.2.1
  have mn : 0 ≤ maskFee := mul_nonneg (pow_nonneg (le_max_of_le_left zero_le_one) _) dm
  have qn : 0 ≤ Q := by unfold Q; positivity
  have price : 0 ≤ rowFee := by unfold rowFee; positivity
  let H := fun t z => quarticIntegerBinary ka ka ka chart z t 0
  let path := (chart : M → X) ∘ (chart.symm : X → M)
  have same (z : X) (hz : z ∈ chart.target) :
      rows.1 z = source z • integerFeedbackStressRead j ((H label z).1 + (H (-label) z).1) ∧
      rows.2 z = source z • integerFeedbackStressRead j ((H (-label) z).2 - (H label z).2) := by
    have eq : path =ᶠ[𝓝 z] id := (chart.open_target.mem_nhds hz).mono fun y hy => chart.right_inv hy
    have df : fderiv ℝ path z = ContinuousLinearMap.id ℝ X := eq.fderiv_eq.trans fderiv_id
    change source z • integerFeedbackStressRead j (((H label (path z)).1 + (H (-label) (path z)).1).bilinearComp
      (fderiv ℝ path z) (fderiv ℝ path z)) = _ ∧
      source z • integerFeedbackStressRead j (((H (-label) (path z)).2 - (H label (path z)).2).bilinearComp
      (fderiv ℝ path z) (fderiv ℝ path z)) = _
    rw [df,eq.eq_of_nhds]
    exact ⟨rfl,rfl⟩
  have each (z : X) (hz : z ∈ U) : ∃ P : Set X, IsOpen P ∧ z ∈ P ∧
      ForcingJet N v P {z} rows.1 rowFee ∧ ForcingJet N v P {z} rows.2 rowFee := by
    obtain ⟨P,cost,op,mem,target,table,sum⟩ := windows z hz
    have sub : ({z} : Set X) ⊆ P := singleton_subset_iff.mpr mem
    have costNN (l) : 0 ≤ cost l := (table l).1.budget.2.1
    have total : 0 ≤ ∑ l, cost l := Finset.sum_nonneg fun l _ => costNN l
    have scaleNN : 0 ≤ 2*(2:ℝ)^N := by positivity
    have cap (t : Key →₀ ℤ) : quarticSourcePrice ka ka ka N cost cost cost t 0 ≤ Q :=
      (integerGramSourcePrice_le_slot_mass ka ka N cost cost costNN costNN t).2.trans
        (mul_le_mul (mul_le_mul_of_nonneg_left sum scaleNN) sum total (mul_nonneg scaleNN nn))
    have mask : ForcingJet N v P {z} source maskFee :=
      cut.change_width enough (subset_univ P) (subset_univ {z})
    have binary (t : Key →₀ ℤ) := quarticIntegerBinary_jet ka ka ka chart N v P {z} op sub
      cost cost cost t 0 table (fun _ => table) (fun _ => table)
    have left := ForcingJet.product op sub mask (ForcingJet.linear op sub (integerFeedbackStressRead j)
      (ForcingJet.add op sub ((binary label).1.increase (cap label)) ((binary (-label)).1.increase (cap (-label)))))
    have right := ForcingJet.product op sub mask (ForcingJet.linear op sub (integerFeedbackStressRead j)
      (ForcingJet.sub op sub ((binary (-label)).2.increase (cap (-label))) ((binary label).2.increase (cap label))))
    exact ⟨P,op,mem,ForcingJet.congr op sub left (fun y hy => (same y (target hy)).1),
      ForcingJet.congr op sub right (fun y hy => (same y (target hy)).2)⟩
  exact ⟨registered_owner_glue price (fun z hz => by
      obtain ⟨P,op,mem,left,_⟩ := each z hz
      exact ⟨P,op,mem,left⟩),
    registered_owner_glue price (fun z hz => by
      obtain ⟨P,op,mem,_,right⟩ := each z hz
      exact ⟨P,op,mem,right⟩)⟩

/-- The joined election pays the transported velocity and both actual
folded rows on the open image of a contacting grid ball. Its containment
in the closed room is provided by the owner grid price theorem. -/
theorem registered_joined_owner_velocity
    {site : Site} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) site (owner y) tensor met (law (owner y)) (body (owner y)) rad y)
    (part : ReachedGaussianPartition rooms) (i : ↥part.labels)
    (chart : L → M) (charted : ∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (chart a))
    (covering : ∀ a, originalCutoffBody site.atlas chart a ⊆ interior (site.window a))
    (phase : Key → M → ℝ) (wave : Key → ℝ) (W : Weight)
    (grade depth : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {exponent : ℝ} (band : exponent = blockExponent stage ∨ exponent = blockExponent stage + 2*par.β)
    (rate : ForcingSeedRate) :
    let m := quarticFeedbackBase grade depth 0
    let actual := site.withMaterialPhases phase wave
    let τ := par.β+par.η
    (∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage+2*par.β) →
      ∀ o : L, ∀ z ∈ site.obs o,
      let width : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      actual.observedVelocityWindow W o (quarticFeedbackSourceOrder grade depth j) width rate τ 0 z) →
    ∀ (O : Set X), O ⊆ closedBall (rooms i.val).center (part.width i.val) →
    ∀ (source : X → ℝ) {C : ℝ} {mesh : Pos}, ForcingJet (m+4) mesh univ univ source C →
    let a := owner i.val
    let j := (rooms i.val).normal.stress
    let e := site.chart a
    let d : Pos := ⟨Real.sqrt (site.amplitude^exponent),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let v : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
    let tab := WeightCarrierTable.integer W.weight W.label (actual.phase a) (actual.wavelength a)
    let ka := W.carriers (actual.phase a) (actual.wavelength a)
    let fee := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ (m+3):ℝ) *
      rate.value site.amplitude site.δ τ 0
    let Q := (2*(2:ℝ)^(m+3))*fee*fee
    let maskFee := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+3)*C
    let rowFee := (2:ℝ)^(m+3)*maskFee*(‖integerFeedbackStressRead j‖*(Q+Q))
    FullVelocityJetTable tab e (m+3) v O O (fun _ => fee) ∧
    ∀ label : Key →₀ ℤ,
      let rows := quarticFoldedSourceRows j ka ka ka e e label 0 source
      ForcingJet (m+3) v O O rows.1 rowFee ∧ ForcingJet (m+3) v O O rows.2 rowFee := by
  intro m actual τ velocity O held source C mesh cut a j e d v tab ka fee Q maskFee rowFee
  have carry (o : L) : tsupport (site.atlas.part o) ⊆ site.window o :=
    (registered_part_carried site.atlas chart charted o).trans ((covering o).trans interior_subset)
  have inside : O ⊆ CenteredGaussianMenu.sourceInterior site a :=
    fun _ hz => (rooms i.val).source (subset_closure ((part.buffer i.val).2 (held hz)).1)
  have he : 0 ≤ exponent := by
    rcases band with eq|eq <;> rw [eq] <;> linarith only [blockExponent_pos stage,par.beta_pos]
  have small : (d:ℝ) ≤ 1 := by
    simpa only [d,Real.sqrt_one] using Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small he)
  have narrow : (v:ℝ) ≤ d := by
    change (d:ℝ)^2 ≤ d
    rw [pow_two]
    exact mul_le_of_le_one_right d.2.le small
  have order : m+3 ≤ quarticFeedbackSourceOrder grade depth 0 := Nat.le_add_right _ _
  exact registered_owner_folded_velocity (rate:=rate) (τ:=τ) site phase wave W carry a inside order
    narrow (narrow.trans small) j source (Nat.le_succ _) cut (velocity 0 exponent band)

#print axioms registered_owner_velocity_at_sample
#print axioms registered_owner_velocity_window
#print axioms registered_owner_folded_velocity
#print axioms registered_joined_owner_velocity

private theorem registeredHalfProfile (K : Submodule ℝ S) (c : X) (d : Pos)
    (p : X → StrongDual ℝ S) (proj : X → S →L[ℝ] S) (f : SchwartzMap X (StrongDual ℝ K))
    {N : ℕ} {z : X} {r C T : ℝ} (source : X → ℝ) (held : tsupport source ⊆ ball z r)
    (off : ∀ w ∉ tsupport source, p w = 0)
    (row : ForcingJet N d (ball z r) (ball z r) p C)
    (moving : ForcingJet N d (ball z r) (ball z r) proj T)
    (read : ∀ y (q : K), let w := c+(d:ℝ) • y
      f y q = p w (proj w q.val) / 2) :
    let R := max 1 ((r+dist z c)/(d:ℝ))
    ∀ k l : ℕ, l ≤ N → SchwartzMap.seminorm ℝ k l f ≤ R^k * ((2:ℝ)^N*C*T/2) := by
  intro R k l hl
  let compose := ContinuousLinearMap.compL ℝ S S ℝ
  have one : ‖compose‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    exact fun b => a.opNorm_comp_le b
  let half : StrongDual ℝ S →L[ℝ] StrongDual ℝ K :=
    (1/2:ℝ) • ((ContinuousLinearMap.compL ℝ K S ℝ).flip K.subtypeL)
  have small : ‖half‖ ≤ 1/2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro a
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro q
    change ‖(1/2:ℝ)*a q.val‖ ≤ 1/2*‖a‖*‖q‖
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (a.le_opNorm q.val) (by norm_num)
  let x := fun y : X => c+(d:ℝ) • y
  let g := fun w => half (compose (p w) (proj w))
  have eq : (f : X → StrongDual ℝ K) = g ∘ x := by
    funext y
    apply ContinuousLinearMap.ext
    intro q
    change f y q = (1/2:ℝ)*p (x y) (proj (x y) q.val)
    exact (read y q).trans (by dsimp only [x]; ring)
  have jet := ForcingJet.bilinear isOpen_ball Subset.rfl compose one row moving
  have pulled : ForcingJet N ⟨1,zero_lt_one⟩ (x ⁻¹' ball z r) (x ⁻¹' ball z r)
      (g ∘ x) ((2:ℝ)^N*C*T/2) := by
    apply (registeredKernelUnit c (ForcingJet.linear isOpen_ball Subset.rfl half jet)).increase
    exact (mul_le_mul_of_nonneg_right small jet.budget.2.1).trans (le_of_eq (by ring))
  have nr : 0 ≤ R := le_max_of_le_left zero_le_one
  have nn := mul_nonneg (pow_nonneg nr k) pulled.budget.2.1
  apply SchwartzMap.seminorm_le_bound ℝ k l f nn
  intro y
  change ‖y‖^k * ‖iteratedFDeriv ℝ l (f : X → StrongDual ℝ K) y‖ ≤ _
  rw [eq]
  by_cases hit : x y ∈ ball z r
  · have bound := pulled.budget.2.2 l hl y hit
    change (1:ℝ)^l * _ ≤ _ at bound
    rw [one_pow,one_mul] at bound
    exact mul_le_mul (registeredAffineWeight (d:=d) (c:=c) (y:=y) hit le_rfl) bound
      (norm_nonneg _) (pow_nonneg nr _)
  · have sx : Continuous x := continuous_const.add (continuous_id.const_smul (d:ℝ))
    have away : x y ∉ tsupport source := fun h => hit (held h)
    have germ : g ∘ x =ᶠ[𝓝 y] (fun _ : X => (0 : StrongDual ℝ K)) := by
      filter_upwards [(sx.continuousAt (x := y)).preimage_mem_nhds
        ((isClosed_tsupport source).isOpen_compl.mem_nhds
          (show x y ∈ (tsupport source)ᶜ from away))] with w hw
      simp only [Function.comp_apply,g,off (x w) hw,map_zero,ContinuousLinearMap.zero_apply]
    rw [(germ.iteratedFDeriv ℝ l).eq_of_nhds]
    cases l with
    | zero => simpa only [norm_iteratedFDeriv_zero,norm_zero,mul_zero] using nn
    | succ l =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0 : StrongDual ℝ K),Pi.zero_apply,
        norm_zero,mul_zero]
      exact nn

/-- The very two real profiles read by the first physical solve pay
their direct section derivatives and every finite oscillator rectangle.
The two tests refer to that same pair, including its factor one half. -/
theorem MaterialHaarRoom.registered_folded_source_rectangle
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc) (c : X) (center : c ∈ P.window)
    {N ord : ℕ} {Z : Set X} {z : X} {radius ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    (room : ball z radius ⊆ P.window) (sample : ball z radius ⊆ Z)
    (metric : ∀ w ∈ P.window ∩ chart.target, N₁.metric w = N₁.metric c)
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) (P.window ∩ chart.target)
      Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (order : N+1 ≤ ord) (ell : 0 < ℓ) :
    ∃ T : ℝ, 0 ≤ T ∧
    ∀ (d : Pos) (W : Weight) (φ : Key → M → ℝ) (wave : Key → ℝ) (label : Key →₀ ℤ)
      (source : X → ℝ), tsupport source ⊆ ball z radius →
    let K := (N₁.row c).ker
    let ka := W.carriers φ wave
    let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
    let proj := fun w => metricKernelProjection (N₁.metric w) (N₁.row w)
    let U := ball z radius
    let R := max 1 ((radius+dist z c)/(d:ℝ))
    ∀ {C : ℝ}, ForcingJet N d U U rows.1 C ∧ ForcingJet N d U U rows.2 C →
    ∀ (tests : Fin 2 → K) (input : Fin 2 → SchwartzMap X ℂ)
      (u v : SchwartzMap X (StrongDual ℝ K)),
    (∀ i y, let w := c+(d:ℝ) • y
      let q := proj w (tests i).val
      input i y = ((rows.1 w q : ℂ)+Complex.I*(rows.2 w q : ℂ))/2) →
    (∀ y (q : K), let w := c+(d:ℝ) • y
      let p := proj w q.val
      u y q = rows.1 w p/2 ∧ v y q = rows.2 w p/2) →
    let price := (2:ℝ)^N*C*((max 1 ((d:ℝ)/ℓ))^N*T)/2
    let ev := fun i => ContinuousLinearMap.apply ℝ ℝ (tests i)
    let realPart := fun i => Complex.ofRealCLM.comp (ev i)
    let imagPart := fun i => (Complex.I • Complex.ofRealCLM).comp (ev i)
    (∀ k l : ℕ, l ≤ N → SchwartzMap.seminorm ℝ k l u ≤ R^k*price ∧
      SchwartzMap.seminorm ℝ k l v ≤ R^k*price) ∧
    ∀ ids : Finset (ℕ × ℕ), ids.sup Prod.snd ≤ N → ∀ i,
      (ids.sup (schwartzSeminormFamily ℂ X ℂ)) (input i) ≤
        (‖realPart i‖+‖imagPart i‖)*(R^(ids.sup Prod.fst)*price) := by
  obtain ⟨T,hT,projection⟩ := P.registered_projection_price c center metric geo order ell
  refine ⟨T,hT,?_⟩
  intro d W φ wave label source held K ka rows proj U R C jets tests input u v
    read link price ev realPart imagPart
  have move : ForcingJet N d U U proj ((max 1 ((d:ℝ)/ℓ))^N*T) :=
    (projection U isOpen_ball room sample).change_width (Nat.le_succ _) Subset.rfl Subset.rfl
  have away (w : X) (hw : w ∉ tsupport source) : rows.1 w = 0 ∧ rows.2 w = 0 := by
    simp [rows,quarticFoldedSourceRows,image_eq_zero_of_notMem_tsupport hw]
  have first := registeredHalfProfile K c d rows.1 proj u source held
    (fun w hw => (away w hw).1) jets.1 move (fun y q => (link y q).1)
  have second := registeredHalfProfile K c d rows.2 proj v source held
    (fun w hw => (away w hw).2) jets.2 move (fun y q => (link y q).2)
  refine ⟨fun k l hl => ⟨first k l hl,second k l hl⟩,?_⟩
  intro ids order' i
  have same : input i = SchwartzMap.postcompCLM (realPart i) u +
      SchwartzMap.postcompCLM (imagPart i) v := by
    apply DFunLike.ext
    intro y
    change input i y = (u y (tests i) : ℂ) + Complex.I * (v y (tests i) : ℂ)
    rw [read i y,(link y (tests i)).1,(link y (tests i)).2]
    push_cast
    ring
  have nr : 1 ≤ R := le_max_left _ _
  have nc := jets.1.budget.2.1
  have np : 0 ≤ price := by unfold price; positivity
  have nn := mul_nonneg (pow_nonneg (zero_le_one.trans nr) (ids.sup Prod.fst)) np
  have bound (k l : ℕ) (h : (k,l) ∈ ids) :
      SchwartzMap.seminorm ℝ k l u ≤ R^(ids.sup Prod.fst)*price ∧
      SchwartzMap.seminorm ℝ k l v ≤ R^(ids.sup Prod.fst)*price := by
    have hl : l ≤ N := (Finset.le_sup (f:=Prod.snd) h).trans order'
    have hk : k ≤ ids.sup Prod.fst := Finset.le_sup (f:=Prod.fst) h
    have bigger := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ nr hk) np
    exact ⟨(first k l hl).trans bigger,(second k l hl).trans bigger⟩
  have scalar : (ids.sup (schwartzSeminormFamily ℝ X ℂ)) (input i) =
      (ids.sup (schwartzSeminormFamily ℂ X ℂ)) (input i) := by
    rw [Seminorm.finset_sup_apply,Seminorm.finset_sup_apply]
    rfl
  rw [← scalar,same,add_mul]
  exact (map_add_le_add _ _ _).trans (add_le_add
    (registered_postcomp_rectangle (realPart i) u ids nn (fun k l h => (bound k l h).1))
    (registered_postcomp_rectangle (imagPart i) v ids nn (fun k l h => (bound k l h).2)))

#print axioms MaterialHaarRoom.registered_folded_source_rectangle

theorem registered_mapped_cutoff (e : OpenPartialHomeomorph M X)
    (c : X) (r : ℝ) (V : QuarticModeField n M) (target : ball c r ⊆ e.target)
    (held : tsupport V.realField ∪ tsupport V.imagField ⊆ e.symm '' ball c r) :
    RegisteredCutoffMode e c r V := by
  let «D» := tsupport V.realField ∪ tsupport V.imagField
  have inside : «D» ⊆ e.source := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := held hx
    exact e.map_target (target hy)
  have compact : IsCompact (e '' «D») :=
    ((isClosed_tsupport _).union (isClosed_tsupport _)).isCompact.image_of_continuousOn
      (e.continuousOn.mono inside)
  have sub : e '' «D» ⊆ ball c r := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := held hx
    rwa [e.right_inv (target hy)]
  obtain ⟨θ,Z,_,cc,supp,_,_,core,one⟩ := Smoothing.exists_buffer_cutoff compact isOpen_ball sub
  have carry : «D» ⊆ e.symm '' tsupport θ := by
    intro x hx
    have nz : θ (e x) ≠ 0 := ne_of_eq_of_ne (one (core ⟨x,hx,rfl⟩)) one_ne_zero
    exact ⟨e x,subset_tsupport _ nz,e.left_inv (inside hx)⟩
  have fin : HasCompactSupport θ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (supp.trans ball_subset_closedBall)
  exact registered_solved_slot_cutoff e c r θ fin supp (supp.trans target) V
    (subset_union_left.trans carry) (subset_union_right.trans carry)

set_option maxHeartbeats 42000000
set_option maxRecDepth 18000

end RegisteredJoinedSlot
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
