import CriticalEmbedding.Feedback.FineFlight

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualKeptPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}
section RegisteredFineShell
local notation "Y" => CriticalEmbedding.E (criticalDim n)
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
variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}
section RegisteredReadPaid
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 180000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

private abbrev OriginalTerminalTemplates.registeredActualFineGridFieldsWithCut [DecidableEq L]
    (_book : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r)
    {stage J L₀ dim degree : ℕ} {pow₀ : Pos} (par : PhysicalFeedbackParameters n stage)
    (floor freq : ℝ) (err : Pos) (fee solution : Fin (L₀+1) → ℝ)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms)
      (positionPrice : ℝ) (purchase : Prop → Prop) : Prop :=
    let ids₀ := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=qFrame)).choose
    let slots := registeredFineSlots ids₀
    let N := registeredFineMoments par
    let grade := fun p => registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (L₀+1-p)
    let need := registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (L₀+1+1)
    let rect := registeredPrimaryRectangles slots N J (L₀+1)
    let gain := 7*(blockExponent stage/5120)
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => pow₀)) : ℝ)
    let initial := ∑ q ∈ rect 0, registeredVacuumPrice n floor freq q.1 q.2
    ∀ (origins : L → X) (gridChart : L) (idx : Fin n → ℤ),
    let h₀ := site.amplitude
    let e := blockExponent stage
    let mesh : Pos := ⟨Real.sqrt (h₀^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let fineWidth : Pos := ⟨Real.sqrt (h₀^(e+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d₀ := registeredPrimaryWidth fineWidth
    let mask := physicalGridMask site.atlas site.center site.scale origins mesh gridChart idx
    ∃ ψ : M → ℝ, ContMDiff IM 𝓘(ℝ,ℝ) ∞ ψ ∧
    (∀ x ∈ tsupport mask, ψ =ᶠ[𝓝 x] fun _ => 1) ∧
    ∀ (step : Fin 2 → Pos)
      (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
      (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
      {count : ℕ}
      (packets : ∀ b : Fin 2, ∀ v : Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b),
        RadialFixedMomentPacket (arity v.1) degree count)
      {halo : ℝ}, 0 ≤ halo →
    let Node := Σ b : Fin 2, Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b) × Fin count
    let center := fun a : Node => physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone := chargedVisibleClusterZone site.chart (fun a : Node => owner a.2.1.val)
      center (fun a => (rooms a.2.1.val).packet.window) halo
    let ratio := fun a : Node => (rooms a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
      (rooms a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (rooms a.2.1.val).packet.sheet
        (rooms a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
    let draw := fun a : Node => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
    (∀ a, a ∈ zone a → draw a ∉ Endpoint.spectralFailure (ratio a) (site.amplitude^par.η)) →
    ∀ key : Node,
      let i := key.2.1
      let j := key.2.2.1.1
      let c := center key
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      let t := P.key j (radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw key))
      let field := P.original j
      let addr := (c,field.offset c+P.samplingRadius • t.val)
      let ξ := field.frequency addr
    ∀ anchor ∈ tsupport mask ∩ tsupport (part.amplitude rooms i),
    let ob := site.chart (owner i.val)
    let source := ob.target.indicator (mask ∘ (ob.symm : X → M))
    let guard := ob.target.indicator (ψ ∘ (ob.symm : X → M))
    let vals := registeredFineValues fee h₀ par.η gain initial
    let Ω := P.window ∩ ob.target
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
    ∃ hc : c ∈ closedBall (rooms i.val).center (part.width i.val),
    let room : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2 hc).1
    let physical := field.angular.physical addr (field.inside c room t)
    let β := field.angular.right addr
    let V₀ := (N₁.row c).ker
    let tests := fun i : Fin 2 => (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : V₀)
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    ∃ χ : ℕ → X → ℝ, (∀ p, tsupport (χ p) ⊆ tsupport guard) ∧
    (∀ p, ∀ y ∈ tsupport source, χ p =ᶠ[𝓝 y] fun _ => 1) ∧
    (∀ p, (fun y => χ p y * source y) = source) ∧
    (∀ p, ContDiff ℝ ∞ (χ p)) ∧
    (∀ p < L₀, ∀ y ∈ tsupport (χ p), χ (p+1) y = 1) ∧
    tsupport guard ⊆ Ω ∧ tsupport guard ⊆ CenteredGaussianMenu.sourceInterior site (owner i.val) ∧
    (closedBall (nativeGridCenter (origins gridChart) mesh idx) (materialGridRadius n mesh)
        ⊆ (site.chart gridChart).target ∧
      ∀ x ∈ ob.symm '' tsupport guard, x ∈ (site.chart gridChart).source ∧
        site.chart gridChart x ∈ closedBall (nativeGridCenter (origins gridChart) mesh idx)
          (materialGridRadius n mesh)) ∧
    ∃ (src : ℕ → SchwartzMap X (V₀ →L[ℝ] ℂ))
      (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X)),
    src 0 = 0 ∧ B 0 = 0 ∧
    let raw := field.angular.hessian addr
    let Q := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    let chirp := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    (∀ y, A 0 y = registeredPrimaryScale d₀ * (physicalSchwartzChirp 2 0 chirp y *
      (Real.exp (-Q y y) : ℂ))) ∧
    (∀ p y q, P.ordinaryKernelAction j c t 2 (A p) (B p) y q +
      Complex.I*2*((sym (a p y) q : ℂ)+Complex.I*(sym (b p y) q : ℂ)) = src p y q) ∧
    (∀ p y q, src (p+1) y q =
      -P.ordinaryDoubleKernelRemainder j c y t q d₀ (A p) (B p) (a p) (b p) (χ p)) ∧
    (∀ p : Fin (L₀+1+1),
      RegisteredFineReading (rect p) tests (src p.val) ((d₀:ℝ)^3*vals p.val) ∧
      RegisteredFineRaw (rect p) tests (src p.val) ((d₀:ℝ)^3*vals p.val)) ∧
    (∀ p : Fin (L₀+1), ∀ k ≤ grade p.val, RegisteredProfileCosts (grade p.val) k
      (A p.val) (B p.val) (a p.val) (b p.val) (solution p*h₀^(-par.η)*((d₀:ℝ)^3*vals p.val))) ∧
    let φ := fun _ : Unit => fun w => ξ (w-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let cov := fun i => ordinaryReturnCovectors c d₀ β carrier (A i) (B i) (a i) (b i)
    ∃ U V : ℕ → M → Y,
      (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U i)) ∧ (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (V i)) ∧
      (∀ i, tsupport (U i) ⊆ ob.symm '' tsupport (χ i)) ∧
      (∀ i, tsupport (V i) ⊆ ob.symm '' tsupport (χ i)) ∧
      (∀ i, RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω (χ i)
        (cov i) carrier 0 0 (U i) (V i)) ∧
      let I := Finset.range (L₀+1)
      tsupport (∑ i ∈ I, U i) ⊆ ob.symm '' tsupport (χ L₀) ∧
      tsupport (∑ i ∈ I, V i) ⊆ ob.symm '' tsupport (χ L₀) ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ I, U i) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ I, V i) ∧
      let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
      let realStrain := linearStrain (I:=IM) site.σ site.reference (∑ i ∈ I, U i)
      let imagStrain := linearStrain (I:=IM) site.σ site.reference (∑ i ∈ I, V i)
      let stressPaid : Prop :=
        ∃ bill : ℝ, 0 ≤ bill ∧
          bill*h₀^(-(4*C₀*(par.β+par.η))) ≤ h₀^(2:ℝ)*(err:ℝ)*(d₀:ℝ)^2 ∧
          ForcingJet J δₚ ob.target ob.target (chartTensorField ob realStrain) bill ∧
          ForcingJet J δₚ ob.target ob.target (chartTensorField ob imagStrain) bill
      stressPaid ∧
      (let room₀ := rooms i.val
       let sample := radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw key)
       let menu := P.groundPacket j room₀.ground.gate room₀.ground.smoothGate room₀.ground.gateSupport
         room₀.ground.cut room₀.ground.smoothCut room₀.ground.compactCut room₀.ground.unitCut
       let mark := menu.mark sample ((fineWidth:ℝ),c)
       RegisteredFineDraw mark ξ c fineWidth room₀.ground.cut β (A 0) (a 0) (b 0)) ∧
      RegisteredFineCellPair (site.chart gridChart)
        (nativeGridCenter (origins gridChart) mesh idx) (materialGridRadius n mesh)
        (∑ p ∈ I, U p) (∑ p ∈ I, V p) ∧
      (∀ p : Fin (L₀+1),
        let amount := positionPrice*(d₀:ℝ)^2*(solution p*h₀^(-par.η)*vals p.val)
        ForcingJet J δₚ ob.target ob.target (U p.val ∘ (ob.symm : X → M)) amount ∧
        ForcingJet J δₚ ob.target ob.target (V p.val ∘ (ob.symm : X → M)) amount ∧
        purchase (ForcingJet (grade p.val+1) mesh univ univ (χ p.val) positionPrice ∧
          (d₀:ℝ) ≤ mesh ∧ (d₀:ℝ) ≤ 33*h₀^(e/2-e/640)/128 ∧
          33*h₀^(e/2-e/640)/128 ≤ 1)) ∧
      tsupport guard ⊆ closedBall (rooms i.val).center (part.width i.val) ∧
      RegisteredFineSlowMotion ob J d₀ carrier (∑ p ∈ I, U p) (∑ p ∈ I, V p)
        (tsupport guard) h₀ (h₀^(-(4*C₀*(par.β+par.η)))) ∧
      RegisteredFineSharpClock ob (J+N) d₀ carrier (∑ p ∈ I, U p) (∑ p ∈ I, V p)
        (tsupport guard) (positionPrice*h₀^(-par.η)) ∧
      ∃ speed : ℝ, RegisteredFineGridMotion site (owner i.val) J d₀ fineWidth
        (∑ p ∈ I, U p) (∑ p ∈ I, V p) (h₀^(-(4*C₀*(par.β+par.η)))) speed

/-- The detailed fields and the mesh-scale jets of the very cutoffs used in
their kernel recurrence, all paid for by the same prior position quote. -/
abbrev OriginalTerminalTemplates.registeredActualFineGridFields [DecidableEq L]
    (_book : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r)
    {stage J L₀ dim degree : ℕ} {pow₀ : Pos} (par : PhysicalFeedbackParameters n stage)
    (floor freq : ℝ) (err : Pos) (fee solution : Fin (L₀+1) → ℝ)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms)
      (positionPrice : ℝ) : Prop :=
    OriginalTerminalTemplates.registeredActualFineGridFieldsWithCut (parameter:=parameter) _book
      (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree) (pow₀:=pow₀) par floor freq err
      fee solution (site:=site) (owner:=owner) rooms part positionPrice (fun P => P)

#print axioms OriginalTerminalTemplates.registeredActualFineGridFields

/-- Retain the prior estimate on every chosen cutoff when its budget is available. -/
abbrev OriginalTerminalTemplates.registeredActualFineGridFieldsWhen [DecidableEq L]
    (_book : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r)
    {stage J L₀ dim degree : ℕ} {pow₀ : Pos} (par : PhysicalFeedbackParameters n stage)
    (floor freq : ℝ) (err : Pos) (fee solution : Fin (L₀+1) → ℝ)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms)
      (positionPrice : ℝ) (Gate : Prop) : Prop :=
    OriginalTerminalTemplates.registeredActualFineGridFieldsWithCut (parameter:=parameter) _book
      (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree) (pow₀:=pow₀) par floor freq err
      fee solution (site:=site) (owner:=owner) rooms part positionPrice (fun P => Gate → P)

#print axioms OriginalTerminalTemplates.registeredActualFineGridFieldsWhen

private theorem OriginalTerminalTemplates.registeredActualFineGridFieldsWithCut.forget [DecidableEq L]
    {stage J L₀ dim degree : ℕ} {pow₀ : Pos} {par : PhysicalFeedbackParameters n stage}
    {floor freq : ℝ} {err : Pos} {fee solution : Fin (L₀+1) → ℝ}
    {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p}
    {part : ReachedGaussianPartition rooms} {positionPrice : ℝ}
    {purchase : Prop → Prop}
    (flight : OriginalTerminalTemplates.registeredActualFineGridFieldsWithCut (parameter:=parameter) cbk
      (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree) (pow₀:=pow₀) par floor freq err
      fee solution (site:=site) (owner:=owner) rooms part positionPrice purchase) :
    OriginalTerminalTemplates.registeredFineGridFieldsWith (parameter:=parameter) cbk
      (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree) (pow₀:=pow₀) par floor freq err
      fee solution (site:=site) (owner:=owner) rooms part positionPrice true := by
  classical
  unfold OriginalTerminalTemplates.registeredFineGridFieldsWith
  intro idsG slotsG momentsG gradeG needG rectG gainG coeffG initialG
    origins gridChart idx h₀ e mesh fineWidth d₀ mask
  obtain ⟨ψ,smooth,flat,offer⟩ := flight origins gridChart idx
  refine ⟨ψ,smooth,flat,?_⟩
  intro step arity selected count packets halo haloNN Node center zone ratio draw tested
    key i j c P N₁ t field addr ξ anchor atCell ob source guard vals Ω G str
  obtain ⟨hc,χ,below,flatSource,identity,reg,nested,inWindow,interior,placed,
    src,A,B,a,b,init,zero,seed,solve,nextRead,path,profiles,U,V,sU,sV,kU,kV,reps,
    lastU,lastV,smoothU,smoothV,strained,first,cell,positions,rest⟩ :=
    offer step arity selected packets haloNN tested key anchor atCell
  refine ⟨hc,χ,below,flatSource,identity,reg,nested,inWindow,interior,placed,
    src,A,B,a,b,init,zero,seed,solve,nextRead,path,profiles,U,V,sU,sV,kU,kV,reps,
    lastU,lastV,smoothU,smoothV,strained,first,cell,?_,rest⟩
  intro p
  exact ⟨(positions p).1,(positions p).2.1⟩

/-- Forget only the cutoff jet estimate, retaining the original detailed fields. -/
theorem OriginalTerminalTemplates.registeredActualFineGridFields.forget [DecidableEq L]
    {stage J L₀ dim degree : ℕ} {pow₀ : Pos} {par : PhysicalFeedbackParameters n stage}
    {floor freq : ℝ} {err : Pos} {fee solution : Fin (L₀+1) → ℝ}
    {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p}
    {part : ReachedGaussianPartition rooms} {positionPrice : ℝ}
    (flight : OriginalTerminalTemplates.registeredActualFineGridFields (parameter:=parameter) cbk
      (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree) (pow₀:=pow₀) par floor freq err
      fee solution (site:=site) (owner:=owner) rooms part positionPrice) :
    OriginalTerminalTemplates.registeredFineGridFieldsWith (parameter:=parameter) cbk
      (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree) (pow₀:=pow₀) par floor freq err
      fee solution (site:=site) (owner:=owner) rooms part positionPrice true := by
  exact OriginalTerminalTemplates.registeredActualFineGridFieldsWithCut.forget (parameter:=parameter) (cbk:=cbk)
    (purchase:=fun P => P) flight

#print axioms OriginalTerminalTemplates.registeredActualFineGridFields.forget

theorem OriginalTerminalTemplates.registeredActualFineGridFieldsWhen.forget [DecidableEq L]
    {stage J L₀ dim degree : ℕ} {pow₀ : Pos} {par : PhysicalFeedbackParameters n stage}
    {floor freq : ℝ} {err : Pos} {fee solution : Fin (L₀+1) → ℝ}
    {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p}
    {part : ReachedGaussianPartition rooms} {positionPrice : ℝ} {Gate : Prop}
    (flight : OriginalTerminalTemplates.registeredActualFineGridFieldsWhen (parameter:=parameter) cbk
      (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree) (pow₀:=pow₀) par floor freq err
      fee solution (site:=site) (owner:=owner) rooms part positionPrice Gate) :
    OriginalTerminalTemplates.registeredFineGridFieldsWith (parameter:=parameter) cbk
      (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree) (pow₀:=pow₀) par floor freq err
      fee solution (site:=site) (owner:=owner) rooms part positionPrice true := by
  exact OriginalTerminalTemplates.registeredActualFineGridFieldsWithCut.forget (parameter:=parameter) (cbk:=cbk)
    (purchase:=fun P => Gate → P) flight

#print axioms OriginalTerminalTemplates.registeredActualFineGridFieldsWhen.forget

/-- Determine the applicable purchase before unpacking the grid offer. All
fields, profiles and cutoff bounds in either case belong to that one offer. -/
theorem OriginalTerminalTemplates.registeredActualFineGridFieldsWhen.of_weak_strong [DecidableEq L]
    {stage J L₀ dim degree : ℕ} {pow₀ : Pos} {par : PhysicalFeedbackParameters n stage}
    {floor freq : ℝ} {err : Pos} {fee solution : Fin (L₀+1) → ℝ}
    {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p}
    {part : ReachedGaussianPartition rooms} {positionPrice : ℝ} {Gate : Prop}
    (weak : OriginalTerminalTemplates.registeredFineGridFieldsWith (parameter:=parameter) cbk
      (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree) (pow₀:=pow₀) par floor freq err
      fee solution (site:=site) (owner:=owner) rooms part positionPrice true)
    (strong : Gate → OriginalTerminalTemplates.registeredActualFineGridFields (parameter:=parameter) cbk
      (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree) (pow₀:=pow₀) par floor freq err
      fee solution (site:=site) (owner:=owner) rooms part positionPrice) :
    OriginalTerminalTemplates.registeredActualFineGridFieldsWhen (parameter:=parameter) cbk
      (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree) (pow₀:=pow₀) par floor freq err
      fee solution (site:=site) (owner:=owner) rooms part positionPrice Gate := by
  classical
  unfold OriginalTerminalTemplates.registeredActualFineGridFieldsWhen OriginalTerminalTemplates.registeredActualFineGridFieldsWithCut
  by_cases active : Gate
  · intro idsG slotsG momentsG gradeG needG rectG gainG coeffG initialG
      origins gridChart idx h₀ e mesh fineWidth d₀ mask
    obtain ⟨ψ,smooth,flat,offer⟩ := strong active origins gridChart idx
    refine ⟨ψ,smooth,flat,?_⟩
    intro step arity selected count packets halo haloNN Node center zone ratio draw tested
      key i j c P N₁ t field addr ξ anchor atCell ob source guard vals Ω G str
    obtain ⟨hc,χ,below,flatSource,identity,reg,nested,inWindow,interior,placed,
      src,A,B,a,b,init,zero,seed,solve,nextRead,path,profiles,U,V,sU,sV,kU,kV,reps,
      lastU,lastV,smoothU,smoothV,strained,first,cell,positions,rest⟩ :=
      offer step arity selected packets haloNN tested key anchor atCell
    refine ⟨hc,χ,below,flatSource,identity,reg,nested,inWindow,interior,placed,
      src,A,B,a,b,init,zero,seed,solve,nextRead,path,profiles,U,V,sU,sV,kU,kV,reps,
      lastU,lastV,smoothU,smoothV,strained,first,cell,?_,rest⟩
    intro p
    exact ⟨(positions p).1,(positions p).2.1,fun _ => (positions p).2.2⟩
  · intro idsG slotsG momentsG gradeG needG rectG gainG coeffG initialG
      origins gridChart idx h₀ e mesh fineWidth d₀ mask
    obtain ⟨ψ,smooth,flat,offer⟩ := weak origins gridChart idx
    refine ⟨ψ,smooth,flat,?_⟩
    intro step arity selected count packets halo haloNN Node center zone ratio draw tested
      key i j c P N₁ t field addr ξ anchor atCell ob source guard vals Ω G str
    obtain ⟨hc,χ,below,flatSource,identity,reg,nested,inWindow,interior,placed,
      src,A,B,a,b,init,zero,seed,solve,nextRead,path,profiles,U,V,sU,sV,kU,kV,reps,
      lastU,lastV,smoothU,smoothV,strained,first,cell,positions,rest⟩ :=
      offer step arity selected packets haloNN tested key anchor atCell
    refine ⟨hc,χ,below,flatSource,identity,reg,nested,inWindow,interior,placed,
      src,A,B,a,b,init,zero,seed,solve,nextRead,path,profiles,U,V,sU,sV,kU,kV,reps,
      lastU,lastV,smoothU,smoothV,strained,first,cell,?_,rest⟩
    intro p
    exact ⟨(positions p).1,(positions p).2,fun h => (active h).elim⟩

#print axioms OriginalTerminalTemplates.registeredActualFineGridFieldsWhen.of_weak_strong

/-- Purchase the cutoff derivatives before choosing a bank, then keep them
with the fields obtained from that cutoff and the selected sample. -/
theorem OriginalTerminalTemplates.originalOuterShell.registered_actual_fine_grid_positions [DecidableEq L]
    (geometry : MixedPriceGeometry atlas)
    (shell : cbk.originalOuterShell) (std : eb = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    {stage J L₀ dim a₀ material degree : ℕ} {pow₀ : Pos}
    (par : PhysicalFeedbackParameters n stage)
    (schedule : L₀ = 2*nativeGridFeedbackDepth n stage+1)
    (floor freq cG G₀ B₁ invoice : ℝ)
    (lower : 0 < floor) (high : 0 ≤ freq) (cg : 0 < cG) (hg : 0 ≤ G₀)
    (old err : Pos) :
    let ids₀ := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=qFrame)).choose
    let slots := registeredFineSlots ids₀
    let N := registeredFineMoments par
    let grade := fun p => registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (L₀+1-p)
    let need := registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (L₀+1+1)
    let rect := registeredPrimaryRectangles slots N J (L₀+1)
    let gain := 7*(blockExponent stage/5120)
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => pow₀)) : ℝ)
    let initial := ∑ q ∈ rect 0, registeredVacuumPrice n floor freq q.1 q.2
    RegisteredHermiteBudget ids₀ 7 J L₀ par dim pow₀ a₀ material degree →
    need+1 ≤ material →
    ∃ (limit : Pos) (fee solution : Fin (L₀+1) → ℝ) (positionPrice : ℝ),
    (∀ p, 0 ≤ fee p) ∧ (∀ p, 0 ≤ solution p) ∧ 0 ≤ positionPrice ∧ (limit:ℝ) ≤ old ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ r} (bank : cbk.Anchors δ₀ positive tiny)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms),
      (∀ p, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms p) true) →
      (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds radius floor freq) →
      site.amplitude ≤ limit →
      ∀ {spectral detPrice : Pos},
      site.atlas = atlas → site.window = geometry.window →
      OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
        par spectral detPrice site.amplitude site.positive →
      (∀ o, tsupport (site.atlas.part o) ⊆ site.window o) →
      ∀ {τ : ℝ} (w : Pos), (w:ℝ) = τ/128 →
      (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
      (∀ i : ↥part.labels, (rooms i.val).radius = τ/4 ∧
        part.width i.val = (rooms i.val).radius/2 ∧
        (∀ l ≤ material, PurchasedNormalRowBounds (rooms i.val).normal met l
          (rooms i.val).packet.window τ B₁ invoice) ∧
        RegisteredOffsetMap (site.G ∘ ((site.chart (owner i.val)).symm : X → M))
          need w (rooms i.val).active cG G₀ ∧
        (∀ x ∈ (site.chart (owner i.val)).target, Injective
          (fderiv ℝ (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) x))) →
      OriginalTerminalTemplates.registeredActualFineGridFields (parameter:=parameter) cbk
        (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree) (pow₀:=pow₀) par floor freq err
        fee solution (site:=site) (owner:=owner) rooms part
        positionPrice := by
  classical
  intro ids₀ slots N grade need rect gain C₀ initial budget bought
  have grades : ∀ p, grade p+1 ≤ need :=
    fun p => ((registered_primary_profile_orders slots N J (L₀+1)).2.1 p).2
  have one : 1 ≤ need := (Nat.succ_le_succ (Nat.zero_le (grade 0))).trans (grades 0)
  obtain ⟨ρ₀,Cχ,B₀,entry,np,_,_,_,price,_,grid⟩ :=
    registered_fine_grid_prepaid_open (h:=qFrame) (S:=S) atlas geometry par need L₀ N one
      (registered_fine_moments par).le
  let prior : Pos := ⟨min (old:ℝ) (entry:ℝ),lt_min old.property entry.property⟩
  obtain ⟨stressLimit,fee,solution,nf,ns,under,stress⟩ :=
    OriginalTerminalTemplates.originalOuterShell.registered_fine_stress
      (parameter:=parameter) (cbk:=cbk) (J:=J) (dim:=dim) (a₀:=a₀) (material:=material)
      (degree:=degree) (pow₀:=pow₀) shell std par schedule floor freq Cχ cG G₀ B₀ ρ₀ B₁ invoice
      lower high cg hg np price prior (registeredFineAssemblyTolerance j₀ err) budget bought
  obtain ⟨Bβ,_,phasePay⟩ :=
    OriginalTerminalTemplates.originalOuterShell.registered_fine_phase
      (parameter:=parameter) (cbk:=cbk) shell
  let D₀ := registeredFinePhasePrice J freq
  let positionPrice := registeredFinePositionPrice j₀ qFrame J cG G₀ Cχ D₀ Bβ B₁ invoice
  have npos : 0 ≤ positionPrice :=
    registered_fine_position_nonneg j₀ qFrame J cG G₀ Cχ D₀ Bβ B₁ invoice
  have start : 0 ≤ initial :=
    Finset.sum_nonneg fun q _ => registeredVacuumPrice_nonneg n floor freq q.1 q.2
  let transport := registeredFineGridTransport geometry J
  have nt : 0 ≤ transport := zero_le_one.trans (registered_fine_grid_transport_one geometry J)
  obtain ⟨capSpeed,speedPaid⟩ := budget.fine_velocity_pair (M:=M)
    fee solution nf ns initial start positionPrice npos transport nt
  let full := J+N
  let slowPrice := registeredFineSlowLiftPrice j₀ qFrame full cG G₀ Cχ freq Bβ B₁ invoice
  have slowNN : 0 ≤ slowPrice := abs_nonneg _
  let unit₁ := registeredFineValues fee 1 par.η gain initial
  let base₁ := ∑ p : Fin (L₀+1), solution p*unit₁ p.val
  let K₁ := (1+(2:ℝ)^full*(2*freq))*(slowPrice*base₁)
  have sharpGate := budget.fine_sharp_count K₁
  let capSlow : Pos := ⟨fixedSourceThreshold |K₁| ((3:ℝ)/160) 1,sharpGate.1⟩
  let limit : Pos := ⟨min (stressLimit:ℝ) (min (capSpeed:ℝ) (capSlow:ℝ)),
    lt_min stressLimit.property (lt_min capSpeed.property capSlow.property)⟩
  have belowStress : (limit:ℝ) ≤ stressLimit := min_le_left _ _
  let quoted := max positionPrice (max K₁ Cχ)
  have slowLe : K₁ ≤ quoted := (le_max_left K₁ Cχ).trans (le_max_right _ _)
  have cutLe : Cχ ≤ quoted := (le_max_right K₁ Cχ).trans (le_max_right _ _)
  have quotedNN : 0 ≤ quoted := npos.trans (le_max_left _ _)
  refine ⟨limit,fee,solution,quoted,nf,ns,quotedNN,
    belowStress.trans (under.trans (min_le_left _ _)),?_⟩
  intro δ₀ positive tiny bank radius site owner rooms part trace early entered
    spectral detPrice same windows funded carry τ w width size receipt
  unfold OriginalTerminalTemplates.registeredActualFineGridFields OriginalTerminalTemplates.registeredActualFineGridFieldsWithCut
  intro idsG slotsG momentsG gradeG needG rectG gainG coeffG initialG
    origins gridChart idx h₀ e mesh fineWidth d₀ mask
  have enteredStress : site.amplitude ≤ stressLimit := entered.trans belowStress
  have atGrid : site.amplitude ≤ entry := enteredStress.trans (under.trans (min_le_right _ _))
  obtain ⟨ψ,smooth,flat,offer⟩ := grid (site:=site) (owner:=owner) (tensor:=j₀) (met:=met)
    (Host:=fun i => momentCore i) (law:=fun i => nativeRadialLaws (ordinaryLaw i))
    (body:=fun i => nativeRadialBodies (ordinaryBody i)) (rad:=radius)
    rooms part same windows atGrid funded carry origins gridChart idx
  refine ⟨ψ,smooth,flat,?_⟩
  intro step arity selected count packets halo haloNN Node center zone ratio draw tested
    key i j c P N₁ t field addr ξ anchor atCell ob source guard vals Ω G str
  obtain ⟨hc,room,sep,_⟩ :=
    OriginalTerminalTemplates.Anchors.registered_fine_sample (parameter:=parameter) (cbk:=cbk)
      bank rooms part trace par step arity selected packets haloNN tested key
  obtain ⟨rad,kept,purchased,position,immersion⟩ := receipt i
  have wide : 16*(33*h₀^(e/2-e/640)/128) ≤ part.width i.val := by
    rw [← size,kept,rad,width]
    exact le_of_eq (by ring)
  obtain ⟨_,unit,_,fits,narrow,within,_,short,fine,home,inside,interior,_,heldGuard,placed,inOpen,_,_,
      χ,compact,below,held,reg,cut,flatSource,identity,nested,plateau,far,_⟩ :=
    offer i wide anchor atCell c
  let cmp := original_charged_chart_displacement_near site.atlas
    ⟨site.window,site.closed,site.inside⟩
  let r₁ := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
  let z := ob anchor
  let U₀ := ball z (2*r₁)
  have sized : (w:ℝ) ≤ 1 := size.trans_le unit
  have close : (d₀:ℝ) ≤ w := narrow.trans_eq size.symm
  have radius₀ : r₁ ≤ 4*(w:ℝ) := by rw [size]; exact short
  have paid : r₁ ≤ B₀*(w:ℝ)*h₀^gain := by rw [size]; exact fine
  obtain ⟨src,A,B,a,b,init,zero,seed,solve,nextRead,path,profiles,U,V,sU,sV,kU,kV,reps,
      lastU,lastV,smoothU,smoothV,amount,nn,bill,pair⟩ :=
    stress bank rooms part trace early enteredStress i j c hc t sep
      w width sized rad kept purchased position immersion
      (d₀:=d₀) (mesh:=mesh) (r₁:=r₁) (z:=z) fits within close home radius₀ paid
      χ compact held reg (fun p => cut p (grade p) (grades p)) nested far plateau
  refine ⟨hc,χ,below,flatSource,identity,reg,nested,heldGuard.trans inside,heldGuard.trans interior,placed,
    src,A,B,a,b,init,zero,seed,solve,nextRead,path,profiles,U,V,sU,sV,kU,kV,reps,
    lastU,lastV,smoothU,smoothV,?_⟩
  have strained := registered_fine_counted_tensors j₀ N₁.stress (rooms i.val).tensor_eq ob site.σ site.reference
    U V χ L₀ site.smooth smoothU smoothV lastU lastV (U₀:=U₀) isOpen_ball
    (inside.trans inter_subset_right) (held L₀) d₀ err (J:=J) (C₀:=C₀) (β:=par.β) (η:=par.η)
    site.positive nn bill pair
  let room₀ := rooms i.val
  let sample₀ := radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw key)
  let menu := P.groundPacket j room₀.ground.gate room₀.ground.smoothGate room₀.ground.gateSupport
    room₀.ground.cut room₀.ground.smoothCut room₀.ground.compactCut room₀.ground.unitCut
  let mark := menu.mark sample₀ ((fineWidth:ℝ),c)
  have active : c ∈ room₀.active := ((part.buffer i.val).2 hc).1
  have raw := P.ground_packet_at j room₀.ground.smoothGate room₀.ground.gateSupport
    room₀.ground.smoothCut room₀.ground.compactCut room₀.ground.unitCut c room
    (room₀.ground.plateau c (subset_closure active)).eq_of_nhds sample₀
  have damp : mark.damping = markHessianForm (field.angular.hessian addr)
      (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM := raw.2.2.1
  have spin : mark.chirp = markHessianForm (field.angular.hessian addr)
      (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM := raw.2.2.2.1
  have first := registered_fine_draw mark ξ c fineWidth room₀.ground.cut
    room₀.ground.smoothCut room₀.ground.unitCut (field.angular.right addr) (A 0) (a 0) (b 0)
    raw.1 (by intro y; rw [damp,spin]; exact seed y)
  have cell := registered_fine_cell_pair (site.chart gridChart)
    (nativeGridCenter (origins gridChart) mesh idx) (materialGridRadius n mesh)
    _ _ smoothU placed.1
    ((union_subset lastU lastV).trans ((image_mono (below L₀)).trans inOpen))
  refine ⟨strained,first,cell,?_⟩
  have fit : (w:ℝ) ≤ 2*τ := by linarith only [width,w.2]
  have rows := purchased (need+1) bought
  obtain ⟨domain,geo⟩ := registered_offset_owner_geometry (J:=need) (w:=w) (rooms i.val) fit
    (fun y hy => immersion y (N₁.inside hy)) rows position
  have sample : U₀ ⊆ (rooms i.val).active := fun _ hx => ((part.buffer i.val).2 (home hx)).1
  have dom : U₀ ⊆ N₁.domain := fun _ hx => P.inDomain (inside hx).1
  have profileOrder := registered_primary_profile_orders slots N J (L₀+1)
  have order : J+1 ≤ need+1 :=
    (Nat.succ_le_succ (profileOrder.2.1 0).1).trans ((grades 0).trans (Nat.le_succ need))
  obtain ⟨frequency,rightPaid,phase⟩ := phasePay bank rooms part trace floor freq early i j c hc t
  let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
  let φ := fun _ : Unit => fun x => ξ (x-c)
  let wave := fun _ : Unit => (d₀:ℝ)^2
  let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
  have osc : ForcingJet (J+1) δₚ U₀ U₀ carrier D₀ := phase J d₀ U₀ U₀
  have jets (p : Fin (L₀+1)) :=
    registered_fine_positions (site:=site) (o:=owner i.val)
      (J:=J) (d₀:=d₀) (δₚ:=δₚ) (h₀:=h₀) (η:=par.η)
      N₁ j₀ met c (P.inDomain room) (rooms i.val).tensor_eq (congrFun (rooms i.val).metric_eq c)
      geo (U₀:=U₀) isOpen_ball inside sample dom (inside.trans inter_subset_left) order
      fits close (close.trans sized) fit rfl cg hg rows (field.angular.right addr) carrier rightPaid osc
      A B a b χ grade solution vals p (profileOrder.2.1 p.val).1
      (cut p.val (grade p.val) (grades p.val)).2 (held p.val)
      (profiles p) (U p.val) (V p.val) (kU p.val) (kV p.val) (reps p.val)
  have speedEntry : h₀ ≤ capSpeed :=
    entered.trans ((min_le_right _ _).trans (min_le_left _ _))
  have slowEntry : h₀ ≤ capSlow :=
    entered.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ownerAtlas : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val))
      (site.center (owner i.val)) site.scale
  have visits (p : Fin (L₀+1)) : full ≤ grade p.val :=
    (registered_fine_visit_order slots N J L₀ p).1
  have fullOrder : full+1 ≤ need+1 :=
    (Nat.succ_le_succ (visits 0)).trans ((grades 0).trans (Nat.le_succ need))
  have envelopes (p : Fin (L₀+1)) :=
    registered_fine_slow_fields (site:=site) (o:=owner i.val)
      (J:=full) (d₀:=d₀) (h₀:=h₀) (η:=par.η)
      N₁ j₀ met c (P.inDomain room) (rooms i.val).tensor_eq (congrFun (rooms i.val).metric_eq c)
      geo (U₀:=U₀) isOpen_ball inside sample dom (inside.trans inter_subset_left) fullOrder
      fits close (close.trans sized) fit cg hg rows (field.angular.right addr) ξ rightPaid frequency
      A B a b χ grade solution vals p (visits p)
      (cut p.val (grade p.val) (grades p.val)).2
      (profiles p) (U p.val) (V p.val) (reps p.val)
  obtain ⟨speed,speedNN,speedCount,uJet,vJet⟩ :=
    speedPaid h₀ site.positive site.small speedEntry ob U V d₀ (fun p => (jets p).2.2)
  have heldOwner : ob.symm '' tsupport (χ L₀) ⊆ site.window (owner i.val) := by
    rintro _ ⟨y,hy,rfl⟩
    exact (interior_subset (interior (held L₀ hy))).2
  have sharp := registered_fine_slow_velocity_sharp (M:=M) (J:=full) (ℓ:=L₀) par
    fee solution nf ns initial start slowPrice freq slowNN h₀ site.positive site.small
    ob ownerAtlas U V d₀ (close.trans sized) c ξ frequency (O:=U₀)
    isOpen_ball (inside.trans inter_subset_right) envelopes
  have sharpPaid := sharpGate.2 h₀ site.positive slowEntry
  have slowMotion : RegisteredFineSlowMotion ob J d₀ carrier
      (∑ p ∈ Finset.range (L₀+1), U p) (∑ p ∈ Finset.range (L₀+1), V p)
      (tsupport guard) h₀ (h₀^(-(4*C₀*(par.β+par.η)))) := by
    refine ⟨U₀,K₁*h₀^(-par.η),isOpen_ball,heldGuard,inside.trans inter_subset_right,
      sharp.2.1,sharpPaid,?_⟩
    intro W tab l u₁ v₁ B₂ opened sub eq k hk
    exact sharp.2.2 tab l u₁ v₁ opened sub eq k (hk.trans (Nat.le_add_right J N))
  have sharpLe : K₁*h₀^(-par.η) ≤ quoted*h₀^(-par.η) :=
    mul_le_mul_of_nonneg_right slowLe (Real.rpow_nonneg site.positive.le _)
  refine ⟨?_,heldGuard.trans home,slowMotion,?_,speed,?_⟩
  · intro p amount₁
    obtain ⟨re,im⟩ := (jets p).2.2
    have positive := (registered_fine_values_sharp par fee solution nf ns h₀ initial
      site.positive site.small start).1 p.val
    have cost : positionPrice*(d₀:ℝ)^2*(solution p*h₀^(-par.η)*vals p.val) ≤ amount₁ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left positionPrice (max K₁ Cχ)) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (ns p) (Real.rpow_nonneg site.positive.le _)) positive.1)
    exact ⟨re.increase cost,im.increase cost,
      (cut p.val (grade p.val) (grades p.val)).1.increase cutLe,fits,narrow,unit⟩
  · refine ⟨U₀,isOpen_ball,heldGuard,inside.trans inter_subset_right,sharp.2.1.trans sharpLe,?_⟩
    intro W tab l eqU eqV B₀ opened sub eq k hk
    have pair := sharp.2.2 tab l eqU eqV opened sub eq k hk
    exact ⟨pair.1.increase sharpLe,pair.2.increase sharpLe⟩
  exact registered_fine_grid_motion geometry site (owner i.val) same windows J fineWidth
    _ _ smoothU smoothV (lastU.trans heldOwner) (lastV.trans heldOwner)
    (count:=h₀^(-(4*C₀*(par.β+par.η)))) (Real.rpow_nonneg site.positive.le _)
    speedNN speedCount (close.trans sized) uJet vJet

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_actual_fine_grid_positions

end RegisteredReadPaid
end RegisteredFineShell
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
