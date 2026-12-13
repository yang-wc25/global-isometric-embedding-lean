import CriticalEmbedding.Feedback.FineWeightedJoint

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

section RegisteredFineRealizedTable
open Metric MeasureTheory Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical MeasureTheory NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- Read the entire velocity table on the physical lattice with the new
sampling positions. The active slots and all charges are indexed on the
old register, which has the same atoms and the same integer clock. -/
theorem registered_fine_realized_table
    {L : Type*} [Fintype L] [DecidableEq L]
    {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {points : I → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
    (old fresh : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (J : ℕ) (v : Pos) (bill : ℝ) :
    let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms old (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let R : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms fresh (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let F : Fin W.weight.count → M → Y := R.weight.realField
    let H : Fin W.weight.count → M → Y := R.weight.imagField
    let actual := site.withMaterialPhases phase wave
    ∀ source : Fin W.weight.count → L,
    RegisteredFineReplacementRows site phase wave W source F H R.weight.realSmooth J v bill →
    ∀ k : ℕ, k+1 ≤ J → ∀ w : Pos, (w:ℝ) ≤ 1 →
    ∀ o : L, ∀ z ∈ site.obs o,
    let ob := site.chart o
    let x := ob.symm z
    let tab := WeightCarrierTable.integer R.weight R.label (actual.phase o) (actual.wavelength o)
    let active := registeredFineReplaceActive Finset.univ F H x
    let price := registeredFineObserverFee site k v w bill
    let updated := registeredFineReplaceFees Finset.univ F H x 0 price
    (∑ t, updated t) = (active.card:ℝ)*price ∧
    (∃ P : Set X, IsOpen P ∧ z ∈ P ∧ P ⊆ ob.target ∧
      FullVelocityJetTable tab ob k w P {z} updated) ∧
    ∀ (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ),
      rate.Pays site.amplitude site.δ τ prior ((active.card:ℝ)*price) →
      actual.observedVelocityWindow R o k w rate τ prior z := by
  intro W R F H actual source rows k order w small o z hz ob x tab active price updated
  let R₁ := registeredFineReplace W Finset.univ F H R.weight.realSmooth
  let tab₁ := WeightCarrierTable.integer R₁.weight R₁.label (actual.phase o) (actual.wavelength o)
  have same (t : Option (Fin W.weight.count)) (y : X) :
      fullIntegerVelocityOperators tab ob y t = fullIntegerVelocityOperators tab₁ ob y t := by
    cases t with
    | none => rfl
    | some i =>
      obtain ⟨re,im,_⟩ := ((registered_fine_replace_read W Finset.univ F H R.weight.realSmooth
        (actual.phase o) (actual.wavelength o)).2.2.2.2.2 i).1 (Finset.mem_univ i)
      change R₁.weight.realField i = R.weight.realField i at re
      change R₁.weight.imagField i = R.weight.imagField i at im
      have clock : tab₁.phase i y = tab.phase i y := rfl
      simp only [fullIntegerVelocityOperators,weightRealSlot,weightImagSlot,weightPhaseSlot,
        clock,re,im] <;> rfl
  obtain ⟨total,P,op,here,inside,table⟩ := registered_fine_replace_all
    (site:=site) (phase:=phase) (wave:=wave) W rfl source F H R.weight.realSmooth rows
    k order w small o z hz
  have sub : ({z} : Set X) ⊆ P := singleton_subset_iff.mpr here
  have realized : FullVelocityJetTable tab ob k w P {z} updated := by
    intro t
    exact ⟨ForcingJet.congr op sub (table t).1 (fun y _ => congrArg Prod.fst (same t y)),
      ForcingJet.congr op sub (table t).2 (fun y _ => congrArg Prod.snd (same t y))⟩
  have exactFee : (∑ t, updated t) = (active.card:ℝ)*price := total
  refine ⟨exactFee,⟨P,op,here,inside,realized⟩,?_⟩
  intro rate τ prior paid
  have approved : rate.Pays site.amplitude site.δ τ prior (∑ t, updated t) := by
    rw [exactFee]
    exact paid
  exact ⟨P,updated,op,here,inside,realized,approved⟩

#print axioms registered_fine_realized_table

end RegisteredFineRealizedTable

section RegisteredFineAssemblyFields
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
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))
variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}


section RegisteredFineZeroMass
open Metric MeasureTheory Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical MeasureTheory
set_option maxHeartbeats 80000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- Zero fields remove every slot from the actual support count, at
all observation points and regardless of the order or width. -/
theorem registered_fine_zero_active {d : ℕ} (F H : Fin d → M → Y)
    (fields : ∀ i, F i = 0 ∧ H i = 0) (A : Finset (Fin d)) (x : M) :
    let active := registeredFineReplaceActive A F H x
    active = ∅ ∧ active.card = 0 ∧ ∀ price : ℝ, (active.card:ℝ)*price = 0 := by
  intro active
  have empty : active = ∅ := by
    ext i
    simp [active,registeredFineReplaceActive,(fields i).1,(fields i).2,tsupport,Function.support]
  simp [empty]

#print axioms registered_fine_zero_active

/-- Apply the physical mass and density estimate before choosing the
unweighted positions. Both reweightings and all repeated angular samples
are retained in the resulting zero table. -/
theorem registered_fine_primary_zero_mass
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {radius : ℝ}
    {Host : L → Type*} {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=h) (Hh:=Host (owner p)) site (owner p)
      tensor metric (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) radius p)
    (part : ReachedGaussianPartition rooms) (order p J : ℕ) (scalar : ℝ)
    (step v w : Pos) (within : (v:ℝ) ≤ w)
    {β : ℝ} (bp : 0 ≤ β) (spacing : (step:ℝ) = (v:ℝ)*site.amplitude^β)
    (atoms : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
      OriginalAngularAtoms (part.gaussian rooms order i).law₀)
    (gain : part.registeredSheetIndex rooms step → ℝ) (upper : ∀ i, gain i ≤ 2)
    (fees : ℕ → ℝ × ℝ) (μcap sheetCap : ℝ≥0)
    (lawBound : ∀ i : ↥part.labels, (part.gaussian rooms order i).law₀.real univ ≤ μcap)
    (sheetMass : ∀ (i : ↥part.labels) a, ((rooms i.val).packet.density a:ℝ) ≤ sheetCap)
    (source : ∀ (i : ↥part.labels) a j, j ≤ p →
      WeightedJetBound (J-j) w (part.equation rooms i).domain
        (fun z => (w:ℝ)^j • (part.sharedTargets rooms order scalar j).densityRead
          rooms part order j scalar i a z) (fees j).2) :
    let mass : ℝ≥0 := ⟨2*Real.sqrt μcap,by positivity⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),
      Real.sqrt_nonneg _⟩
    let index := fun i : ↥part.labels => (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm
    let center := fun i l => physicalLatticeSite (step:ℝ) (index i l).2.val
    let strength := fun (i : ↥part.labels) l => ((rooms i.val).packet.density (index i l).1:ℝ) *
      max 0 (part.actualStrength rooms order p scalar i (index i l).1 v (center i l))
    let jac := ((step:ℝ)/(v:ℝ))^n
    let magnitude := fun i l j =>
      Real.sqrt (gain ⟨i,l⟩)*(Real.sqrt jac*Real.sqrt ((atoms i l).weight j * strength i l))
    mass*intensity = 0 →
    (∀ i l j, magnitude i l j = 0) ∧
    ∀ seed : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M,
      let base := fun i l => (seed i l).reweight (fun _ => jac*strength i l)
      let fresh := fun i l => (base i l).reweight (fun _ => gain ⟨i,l⟩)
      let R : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
        ⟨originalSiteLatticeWeight atoms fresh (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
      R.weight.mean = 0 ∧
      (∀ slot, R.weight.realField slot = 0 ∧ R.weight.imagField slot = 0) ∧
      ∀ (A : Finset (Fin R.weight.count)) (x : M),
        let active := registeredFineReplaceActive A R.weight.realField R.weight.imagField x
        active = ∅ ∧ active.card = 0 ∧ ∀ price : ℝ, (active.card:ℝ)*price = 0 := by
  intro mass intensity index center strength jac magnitude zero
  have paid := (registered_fine_primary_gain (n:=n) (M:=M) (L:=L) (h:=h) (site:=site) (owner:=owner)
    (radius:=radius) (Host:=Host) (tensor:=tensor) (metric:=metric) (β:=β)
    rooms part order p J scalar step v w within bp spacing atoms gain upper
    fees μcap sheetCap lawBound sheetMass source).2.1
  have vanish (i l j) : magnitude i l j = 0 := by
    have bound : magnitude i l j ≤ ((mass*intensity:ℝ≥0):ℝ) := (paid i l j).2.2
    rw [zero,NNReal.coe_zero] at bound
    exact le_antisymm bound (paid i l j).1
  refine ⟨vanish,?_⟩
  intro seed base fresh R
  let layout := Σ a : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step))),
    Fin 1 × Fin (atoms a.1 a.2).count
  let enum : Fin R.weight.count ≃ layout := (Fintype.equivFin layout).symm
  have jp : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le v.property.le) _
  have fields (slot : Fin R.weight.count) :
      R.weight.realField slot = 0 ∧ R.weight.imagField slot = 0 := by
    let i := (enum slot).1.1
    let l := (enum slot).1.2
    let j := (enum slot).2.2
    let Q := atoms i l
    have scaled :
        R.weight.realField slot = magnitude i l j • (seed i l).realPosition (Q.point j) ∧
        R.weight.imagField slot = magnitude i l j • (seed i l).imagPosition (Q.point j) :=
      (registered_fine_primary_positions Q (seed i l) jac (strength i l) (gain ⟨i,l⟩) jp j).2.2
    simpa only [vanish i l j,zero_smul] using scaled
  exact ⟨rfl,fields,registered_fine_zero_active (n:=n) (M:=M)
    R.weight.realField R.weight.imagField fields⟩

#print axioms registered_fine_primary_zero_mass

end RegisteredFineZeroMass

section RegisteredFineContributions
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Filter
set_option maxHeartbeats 96000000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false

@[reducible] private local instance registeredFineWeightedFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredFineWeightedFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- The positions, mass factors and all observation windows here
refer to one lattice table. The angular choice precedes the new gains. -/
theorem OriginalTerminalTemplates.registered_fine_angular_table [DecidableEq L]
    (geometry : MixedPriceGeometry atlas)
    {stage J L₀ dim degree : ℕ} {pow₀ : Pos} (par : PhysicalFeedbackParameters n stage)
    (floor freq : ℝ) (err : Pos) (fee solution : Fin (L₀+1) → ℝ)
    {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
    (part : ReachedGaussianPartition rooms) (positionPrice : ℝ)
    (same : site.atlas = atlas) (windows : site.window = geometry.window)
    (width : site.exponent = blockExponent stage+2*par.β)
    (bought : OriginalTerminalTemplates.registeredFineGridFieldsWith
      (parameter:=parameter) cbk (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree)
      (pow₀:=pow₀) par floor freq (registeredFineTransitionTolerance atlas geometry J err)
      fee solution (site:=site) (owner:=owner) rooms part positionPrice true)
    (order : ℕ) (step : Pos)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    {slots : ℕ}
    (packets : ∀ _b : Fin 2, ∀ z : Σ i : ↥part.labels, part.chargedGridIndex rooms i step,
      RadialFixedMomentPacket (arity z.1) degree slots)
    {halo : ℝ} (haloNN : 0 ≤ halo) :
    let Node := Σ i : ↥part.labels, part.chargedGridIndex rooms i step × Fin slots
    let Key := Σ _b : Fin 2, Node
    let center := fun a : Key => physicalLatticeSite (step:ℝ) a.2.2.1.2.val
    let zone := chargedVisibleClusterZone site.chart (fun a : Key => owner a.2.1.val)
      center (fun a => (rooms a.2.1.val).packet.window) halo
    let ratio := fun a : Key => (rooms a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
      (rooms a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (rooms a.2.1.val).packet.sheet
        (rooms a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
    let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
    (∀ a, a ∈ zone a → draw a ∉ Endpoint.spectralFailure (ratio a) (site.amplitude^par.η)) →
    ∀ (fresh : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M)
      (other : (ℕ⊕ℕ) → M → ℝ) (later : (ℕ⊕ℕ) → ℝ),
    let h₀ := site.amplitude
    let mesh : Pos := ⟨Real.sqrt (h₀^blockExponent stage),Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos site.positive _)⟩
    let v : Pos := ⟨Real.sqrt (h₀^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => pow₀)) : ℝ)
    let count := h₀^(-(4*C₀*(par.β+par.η)))
    let index := fun i : ↥part.labels => (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm
    let atoms := fun i l => part.radialSiteMomentAtoms rooms order i (arity i) (selected i)
      (packets 0 ⟨i,index i l⟩)
    let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms fresh (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let wave := chargedWaveRegister W.weight.count v later
    ∀ src : Fin W.weight.count → FixedGaussianMaterial site,
    let phase := chargedPhaseRegister src other
    let actual := site.withMaterialPhases phase wave
    let groups := part.chargedGridRoom rooms order step atoms
    let number : Node ≃ Fin W.weight.count :=
      registered_actual_ticket (fun i => part.chargedGridIndex rooms i step) slots
    ∀ cover : MixedPrimaryCover actual W,
    part.ChargedBufferedLayout rooms cover src (part.chargedGridPhaseData rooms order step v atoms) groups →
    (∀ a, groups (number a) = a.1) →
    ∀ {Cut : Type*} [Fintype Cut] [DecidableEq Cut] (G : RegisteredGridSpectrum actual W W W 0 Cut)
      (origins : L → X) (idx : Cut → Fin n → ℤ),
    (∀ q, G.body q = physicalGridSourceBody site.atlas site.center site.scale origins
      mesh (G.origin q) (idx q)) →
    (∀ q, (G.partition q : M → ℝ) = physicalGridMask site.atlas site.center site.scale
      origins mesh (G.origin q) (idx q)) →
    RegisteredGridSpectrum.roomPaletteBound site phase wave G cover →
    Function.Injective (fun q => (G.origin q,idx q)) →
    ∀ rate : ℝ≥0, cover.countRate = rate →
    (cover.loss:ℝ) = C₀*(par.β+par.η) →
    (∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*h₀^(-(C₀*(par.β+par.η))) → (q:ℝ) ≤ count) →
    let Used := registeredFineSlotsUsed (site:=site) (phase:=phase) (wave:=wave) G
    let live := fun (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step)))
        (θ : (rooms i.val).packet.commonBody) (q : Cut) =>
      ∃ j : Fin slots, (atoms i l).point j = θ ∧
        ∃ p : Used, p.val.1 = q ∧ p.val.2 = number ⟨i,index i l,j⟩
    let receipt := fun (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step)))
        (θ : (rooms i.val).packet.commonBody) (F H : M → Y) =>
      let D := {q : Cut // live i l θ q}
      let loc := index i l
      let a := loc.1
      let c := physicalLatticeSite (step:ℝ) loc.2.val
      let P := (rooms i.val).packet
      let field := P.original a
      let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key a θ).val)
      let o := owner i.val
      let ob := site.chart o
      let d₀ := registeredPrimaryWidth v
      let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
        (fun _ : Unit => fun x => ξ (x-c)) (fun _ : Unit => (d₀:ℝ)^2)
      ∃ (guard : D → Set X) (U V : D → M → Y),
        F = ∑ q, U q ∧ H = ∑ q, V q ∧
        ∀ q : D,
          let b := G.origin q.val
          let mask := physicalGridMask site.atlas site.center site.scale origins mesh b (idx q.val)
          let source := ob.target.indicator (mask ∘ (ob.symm : X → M))
          (tsupport (G.partition q.val)).Nonempty ∧
          RegisteredFineContribution site o b
            (nativeGridCenter (origins b) mesh (idx q.val)) (materialGridRadius n mesh)
            J err count v c ξ (guard q) (U q) (V q) ∧
          (rooms i.val).RegisteredFineVisits a θ c v L₀ source (guard q) (U q) (V q) ∧
          guard q ⊆ closedBall (rooms i.val).center (part.width i.val) ∧
          RegisteredFineSharpClock ob (J+registeredFineMoments par) d₀ carrier (U q) (V q) (guard q) (positionPrice*h₀^(-par.η))
    ∀ (degree₀ : ℕ) (scalar : ℝ),
    let centre := fun i l => physicalLatticeSite (step:ℝ) (index i l).2.val
    let jac := ((step:ℝ)/(v:ℝ))^n
    let strength := fun (i : ↥part.labels) l => ((rooms i.val).packet.density (index i l).1:ℝ) *
      max 0 (part.actualStrength rooms order degree₀ scalar i (index i l).1 v (centre i l))
    ∃ raw : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M,
      (∀ i l, ∀ θ ∈ range (atoms i l).point,
        receipt i l θ ((raw i l).realPosition θ) ((raw i l).imagPosition θ)) ∧
      ∀ gain : part.registeredSheetIndex rooms step → ℝ,
      let base := fun i l => (raw i l).reweight (fun _ => jac*strength i l)
      let revised := fun i l => (base i l).reweight (fun _ => gain ⟨i,l⟩)
      let R : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
        ⟨originalSiteLatticeWeight atoms revised (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
      let F : Fin W.weight.count → M → Y := R.weight.realField
      let H : Fin W.weight.count → M → Y := R.weight.imagField
      let layout₁ := Σ a : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step))),
        Fin 1 × Fin (atoms a.1 a.2).count
      let enum : Fin W.weight.count ≃ layout₁ := (Fintype.equivFin layout₁).symm
      let source := fun s => owner (enum s).1.1.val
      let mag := fun s =>
        let i := (enum s).1.1
        let l := (enum s).1.2
        let j := (enum s).2.2
        Real.sqrt (gain ⟨i,l⟩)*(Real.sqrt jac*Real.sqrt ((atoms i l).weight j * strength i l))
      let full := J+registeredFineMoments par
      let price := |positionPrice|*h₀^(-par.η)
      let B := registeredClosedMultiplicity n (Fintype.card L)
      (∀ s,
        let i := (enum s).1.1
        let l := (enum s).1.2
        let θ := (atoms i l).point (enum s).2.2
        F s = mag s • (raw i l).realPosition θ ∧ H s = mag s • (raw i l).imagPosition θ) ∧
      (∀ s, ContMDiff IM 𝓘(ℝ,Y) ∞ (H s) ∧
        RegisteredFineWeightedSlot site (F s) (H s) J err count (mag s)) ∧
      (∀ s, ∀ x ∈ tsupport (F s) ∪ tsupport (H s), Nonempty Used) ∧
      (∀ x : M,
        let active := registeredFineReplaceActive Finset.univ F H x
        (active.card:ℝ) ≤ (slots:ℝ)*B*8*(rate:ℝ)*h₀^(-(C₀*(par.β+par.η)))) ∧
      ∀ cap : ℝ≥0, (∀ s, |mag s| ≤ (cap:ℝ)) →
      let bill := (cap:ℝ)*(B*price)
      RegisteredFineReplacementRows site phase wave W source F H R.weight.realSmooth full v bill ∧
      ∀ k : ℕ, k+1 ≤ full → ∀ w : Pos, (w:ℝ) ≤ 1 →
      ∀ o : L, ∀ z ∈ site.obs o,
      let ob := site.chart o
      let x := ob.symm z
      let tab := WeightCarrierTable.integer R.weight R.label (actual.phase o) (actual.wavelength o)
      let active := registeredFineReplaceActive Finset.univ F H x
      let price := registeredFineObserverFee site k v w bill
      let updated := registeredFineReplaceFees Finset.univ F H x 0 price
      (∑ t, updated t) = (active.card:ℝ)*price ∧
      (∃ P : Set X, IsOpen P ∧ z ∈ P ∧ P ⊆ ob.target ∧
        FullVelocityJetTable tab ob k w P {z} updated) ∧
      ∀ (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ),
        rate.Pays site.amplitude site.δ τ prior ((active.card:ℝ)*price) →
        actual.observedVelocityWindow R o k w rate τ prior z := by
  classical
  intro Node Key center zone ratio draw tested fresh other later h₀ mesh v C₀ count index atoms
    W wave src phase actual groups number cover layout read Cut finiteCut decCut G origins idx body masks
    palette distinct rate amount loss ticket Used live receipt degree₀ scalar centre jac strength
  have buy := OriginalTerminalTemplates.registered_fine_angular_cells
    (parameter:=parameter) (cbk:=cbk) (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree)
    (pow₀:=pow₀) (site:=site) (owner:=owner) (radius:=radius)
    geometry par floor freq err fee solution rooms part positionPrice same windows width bought
    order step arity selected packets haloNN tested fresh other later src cover layout read G
    origins idx body masks
  obtain ⟨raw,paid,_,calcFields⟩ := registered_fine_primary_grid
    (site:=site) (owner:=owner) (Host:=fun j => momentCore j) (h:=qFrame)
    (tensor:=j₀) (metric:=met) (radius:=radius)
    rooms part order degree₀ scalar step v arity selected (packets 0) receipt buy
  refine ⟨raw,paid,?_⟩
  intro gain base revised R F H layout₁ enum source mag full price B
  have nonneg : 0 ≤ price := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg site.positive.le _)
  have mult : 0 ≤ B := by unfold B registeredClosedMultiplicity; positivity
  have covered : positionPrice*h₀^(-par.η) ≤ price :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg site.positive.le _)
  have one (s : Fin W.weight.count) :
      let i := (enum s).1.1
      let l := (enum s).1.2
      let j := (enum s).2.2
      let θ := (atoms i l).point j
      let o := owner i.val
      let ob := site.chart o
      let g := registeredFineSlotVelocity W s (actual.phase o) (actual.wavelength o)
        ob (F s) (H s) (R.weight.realSmooth s)
      F s = mag s • (raw i l).realPosition θ ∧ H s = mag s • (raw i l).imagPosition θ ∧
      (ContMDiff IM 𝓘(ℝ,Y) ∞ (H s) ∧
        RegisteredFineWeightedSlot site (F s) (H s) J err count (mag s)) ∧
      tsupport (F s) ∪ tsupport (H s) ⊆ ob.symm '' CenteredGaussianMenu.sourceInterior site o ∧
      (∀ x ∈ tsupport (F s) ∪ tsupport (H s), ∃ p : Used,
        ((tsupport (G.partition p.val.1)).Nonempty ∧
          site.chart (G.origin p.val.1) x ∈ closedBall
            (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1))
            (materialGridRadius n mesh)) ∧
        ∃ t : Fin slots,
          number ⟨(number.symm p.val.2).1,(number.symm p.val.2).2.1,t⟩ = s) ∧
      ∀ k : ℕ, k+1 ≤ full →
        ForcingJet k v ob.target ob.target (fun z => (g z).1) (|mag s|*(B*price)) ∧
        ForcingJet k v ob.target ob.target (fun z => (g z).2) (|mag s|*(B*price)) := by
    intro i l j θ o ob g
    let loc := index i l
    let P := (rooms i.val).packet
    let c := centre i l
    let field := P.original loc.1
    let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key loc.1 θ).val)
    let D := {q : Cut // live i l θ q}
    obtain ⟨node,_,_,_,_,cell,_,_,_,_,re,im,_,_,clock⟩ := calcFields gain fresh s
    obtain ⟨_,_,_,⟨O,op,bodyO,phaseO⟩,_⟩ := clock src other later cover layout.1
    have material : (src s).body = closedBall (rooms i.val).center (part.width i.val) :=
      (layout.2 s).2.1
    obtain ⟨T,U,V,real,imag,bundle⟩ := cell
    have rep (q : D) : ∃ p : Used, p.val.1 = q.val := by
      obtain ⟨t,_,p,hq,_⟩ := q.property
      exact ⟨p,hq⟩
    have row := registered_fine_fiber_row_at (site:=site) (phase:=phase) (wave:=wave)
      G cover palette (C₀:=C₀) (β:=par.β) (η:=par.η) amount loss ticket
      origins mesh idx distinct (live i l θ) s o c ξ J full err v count price nonneg T U V
      (fun q => ⟨(bundle q).1,(bundle q).2.1,rep q⟩)
    have installed :
        F s = mag s • ∑ q, U q ∧ H s = mag s • ∑ q, V q :=
      ⟨re.trans (congrArg (fun f : M → Y => mag s • f) real),
        im.trans (congrArg (fun f : M → Y => mag s • f) imag)⟩
    have assembled := row (by
      intro q f k hk
      obtain ⟨_,piece,_,home,sharp⟩ := bundle q
      obtain ⟨su,_,ku,kv,_⟩ := piece
      have roomO : closedBall (rooms i.val).center (part.width i.val) ⊆ O := by
        rw [← material]
        exact bodyO
      have domain : T q ⊆ O := home.trans roomO
      have jets := RegisteredFineSharpClock.slot W s (actual.phase o) (actual.wavelength o)
        ob (U q) (V q) su c ξ v full (T q) O op domain phaseO (union_subset ku kv) sharp k hk
      exact ⟨jets.1.increase covered,jets.2.increase covered⟩)
      (mag s) (F s) (H s) (R.weight.realSmooth s) installed.1 installed.2
    have position := registered_fine_fiber_position (site:=site) (phase:=phase) (wave:=wave)
      G cover palette (C₀:=C₀) (β:=par.β) (η:=par.η) amount loss ticket
      origins mesh idx distinct (live i l θ) o c ξ J err v T U V
      (fun q => ⟨(bundle q).1,(bundle q).2.1,rep q⟩)
      (mag s) (F s) (H s) installed.1 installed.2
    have strain := registered_fine_fiber_strain (site:=site) (phase:=phase) (wave:=wave)
      G cover palette (C₀:=C₀) (β:=par.β) (η:=par.η) amount loss ticket
      origins mesh idx distinct (live i l θ) o c ξ J err v T U V
      (fun q => ⟨(bundle q).1,(bundle q).2.1,rep q⟩)
      (mag s) (F s) (H s) installed.1 installed.2
    have sh : ContMDiff IM 𝓘(ℝ,Y) ∞ (H s) := by
      rw [installed.2]
      exact (show ContDiff ℝ ∞ (fun y : Y => mag s • y) from contDiff_id.const_smul _).contMDiff.comp
        (contMDiff_finsetSum' (t:=Finset.univ) (f:=V) (fun q _ => (bundle q).2.1.2.1))
    refine ⟨re,im,⟨sh,position,strain⟩,assembled.1,?_,assembled.2.2⟩
    intro x hx
    obtain ⟨q,_,occupied,placed⟩ := assembled.2.1 x hx
    obtain ⟨t,_,p,atCell,atSlot⟩ := q.property
    refine ⟨p,?_,j,?_⟩
    · rw [atCell]
      exact ⟨occupied,placed⟩
    · rw [atSlot,number.symm_apply_apply]
      exact (congrArg number node.symm).trans (number.apply_symm_apply s)
  refine ⟨fun s => ⟨(one s).1,(one s).2.1⟩,fun s => (one s).2.2.1,?_,?_,?_⟩
  · intro s x live
    obtain ⟨p,_⟩ := (one s).2.2.2.2.1 x live
    exact ⟨p⟩
  · intro x active
    have bound := registered_fine_fiber_active_count (site:=site) (phase:=phase) (wave:=wave)
      G cover palette origins mesh idx distinct number F H x
      (fun s hs => (one s).2.2.2.2.1 x hs)
    rw [amount,loss] at bound
    exact bound
  intro cap fit bill
  have rows : RegisteredFineReplacementRows site phase wave W source F H
      R.weight.realSmooth full v bill := by
    unfold RegisteredFineReplacementRows
    intro observed s e f
    refine ⟨(one s).2.2.2.1,?_⟩
    intro k hk
    have jets := (one s).2.2.2.2.2 k hk
    have increase : |mag s|*(B*price) ≤ bill :=
      mul_le_mul_of_nonneg_right (fit s) (mul_nonneg mult nonneg)
    exact ⟨jets.1.increase increase,jets.2.increase increase⟩
  exact ⟨rows,registered_fine_realized_table atoms fresh revised site phase wave full v bill source rows⟩

#print axioms OriginalTerminalTemplates.registered_fine_angular_table

end RegisteredFineContributions
end RegisteredFineAssemblyFields
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
