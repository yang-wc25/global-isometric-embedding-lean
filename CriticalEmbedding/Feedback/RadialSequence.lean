import CriticalEmbedding.Feedback.MixedHarmonicBook
import CriticalEmbedding.Feedback.PricedObstruction
import CriticalEmbedding.Feedback.RegisteredTickets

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

variable {q : ℕ} {Idx F : Type*} [Fintype Idx] [DecidableEq Idx]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {atlas : BufferedScalarAtlas L n M}
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
  (geometry : MixedPriceGeometry atlas)

local notation "Pos" => {s : ℝ // 0 < s}

variable [DecidableEq L]

/-- The two rates supplied to the radial cap. The sheet count, slot count,
grade, physical atoms and inverse schedules coincide with those used by
the failed stage. Only the uniform native harmonic constants remain as
numerical input. -/
def registeredCoarseSplitFeeAt
    (chosen : PhysicalTransferBlocks atlas) (sheets : ℕ) (slots sector : ℕ → ℕ)
    (det : ℕ → Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (replyAt : ℕ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)
    (fixedAt : ℕ → ℝ → ℝ → ℝ → ℝ → Fin 2 → ℝ≥0)
    (stage : ℕ) (rowCost invCost slow jointCost : ℝ)
    (i : Fin 2) (spatialLoss : ℕ → ℕ := fun _ => 0) : ForcingSeedRate :=
  let reply := replyAt stage rowCost invCost slow jointCost
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let N := (chosen.block (stage+1)).grade
  let initialCost := registeredPhysicalAtomsFrom geometry stage N total slotCount
    (registeredReservedSeed (det stage) (spatialLoss stage)) dv power
    reply.pre reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement initialCost
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  registeredCoarseSplitPrice (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis stage N rates cost Q (fixedAt stage rowCost invCost slow jointCost) i

#print axioms registeredCoarseSplitFeeAt

def registeredSplitExitFeeAt
    (chosen : PhysicalTransferBlocks atlas) (sheets : ℕ) (slots sector : ℕ → ℕ)
    (det : ℕ → Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (replyAt : ℕ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)
    (fixedAt : ℕ → ℝ → ℝ → ℝ → ℝ → Fin 2 → ℝ≥0)
    (stage : ℕ) (rowCost invCost slow jointCost : ℝ)
    (i : Fin 2) (spatialLoss : ℕ → ℕ := fun _ => 0) : ForcingSeedRate :=
  let reply := replyAt stage rowCost invCost slow jointCost
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let N := (chosen.block (stage+1)).grade
  let initialCost := registeredPhysicalAtomsFrom geometry stage N total slotCount
    (registeredReservedSeed (det stage) (spatialLoss stage)) dv power
    reply.pre reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement initialCost
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  registeredSplitExitPrices (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis stage N rates cost Q (fixedAt stage rowCost invCost slow jointCost) i

#print axioms registeredSplitExitFeeAt
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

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

section SequentialRadialRejection
universe uReturnAtlas
open Correction.IntegerCarriers
local notation "RKey" => (ℕ ⊕ ℕ)
local notation "RWeight" => MixedPhysicalWeight RKey n M
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 16000

/-- Use the actual cubic solve at the updated first-mean price. Only the
three already solved weights are moved to the narrower width. In particular
a mode containing a new secondary letter never has to oscillate at a
wavelength greater than that of its fastest letter. -/
theorem RegisteredFailedStage.reject_sequential_radial_modes
    {L : Type uReturnAtlas} [Fintype L] [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → CriticalEmbedding.E n}
    {e : {v : ℝ // 0 < v}} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (prices : ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → RKey → CriticalEmbedding.E n → ℝ) (wave₀ : L → RKey → ℝ)
    (phase : RKey → M → ℝ) (wave : RKey → ℝ)
    {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) (extra : ℝ≥0)
    {C₂ C₃ : Type*} [Fintype C₂] [Fintype C₃] :
    let r := failed.stage
    let m := (chosen.block (r+1)).grade
    let site := physicalMixedSite atlas geometry centers e small (chosen.block r) g Fout smooth
      μ hμ hμ₁ r P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    let installed := site.withMaterialPhases phase wave
    ∀ U : RWeight, (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) →
    ∀ (second : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost
        U U U 0 C₂)
      (third : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw
        (cost.registeredSplitReserve 0 extra) U second.output U 1 C₃)
      (W C : RWeight),
    let base := site.fourthExit r
    let live := base.withMaterialPhases phase wave
    let V := second.output
    let Z := third.output
    RadialTerminal.{uReturnAtlas,_,_} base phase wave r m U V Z W C →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude base.δ 11 11)) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2 (quarticThirdForcing U.weight W.weight)
      C.weight site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude base.δ 11 11)) →
    ∀ (old : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
      (quadratic : ∀ i, ∃ (b : L) (palette : Finset RKey) (O : Set (CriticalEmbedding.E n)),
        V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b))
      (cubic : Z.hasLetterOrder 3)
      (mixed : ∀ i, ∃ (b : L) (palette : Finset RKey) (O : Set (CriticalEmbedding.E n)),
        C.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)),
    let G := radialFourthGrid live U V Z W C old fresh quadratic cubic mixed
    let single := fun a : Fin G.count ↦ (mixedGridLabel G.labels a).support.card ≤ 1
    let many := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    ∀ harm mix : QuarticComponentData n L G.count,
    (∀ a, single a → G.reads harm a ∧ ∃ out : QuarticModeField n M,
      harm.ModeReady site.chart site.obs site.reference site.σ base.δ m a out) →
    (∀ a, many a → G.reads mix a ∧ ∃ out : QuarticModeField n M,
      mix.ModeReady site.chart site.obs site.reference site.σ base.δ m a out) →
    quarticModeBill live 3 m harm single → quarticModeBill live 3 m mix many → False := by
  intro r m site installed U charged
  obtain ⟨primary,rfl⟩ := charged
  intro second third W C base live V Z terminal secondary cross old fresh quadratic cubic mixed
    G single many harm mix oneMode manyMode oneBill manyBill
  obtain ⟨grid,data,read,modes,ready,one,manyPaid⟩ :=
    radialFourthGrid_of_earlier_modes live r m primary.selected V Z W C old fresh quadratic cubic
      mixed harm mix oneMode manyMode oneBill manyBill le_rfl
  obtain ⟨P₄,solve⟩ := terminal
  have final := solve grid data read modes ready one manyPaid
  have budget := registered_room_budgets prices.prices r
  obtain ⟨u,hu,p₁⟩ := QuarticComponentSolve.exists_weight primary.componentSolve
  obtain ⟨v,hv,p₂⟩ := QuarticComponentSolve.exists_weight second.solve
  obtain ⟨z,hz,p₃⟩ := QuarticComponentSolve.exists_weight third.solve
  have eu : u = primary.selected.weight := hu
  have ev : v = V.weight := hv
  have ez : z = Z.weight := hz
  subst u v z
  have hw : 0 < base.δ := Real.rpow_pos_of_pos site.positive _
  have fit : base.δ ≤ site.δ := (site.fourthExit_width P rfl).2
  have pay := final.2 (chosen.block r) 16 (by norm_num) budget
    (fun b x hx ↦ ⟨(p₁ b x hx).some.atNarrowerWidth site.positive hw fit (by norm_num)⟩)
    (fun b x hx ↦ ⟨(p₂ b x hx).some.atNarrowerWidth site.positive hw fit (by norm_num)⟩)
    (fun b x hx ↦ ⟨(p₃ b x hx).some.atNarrowerWidth site.positive hw fit (by norm_num)⟩)
    (by rw [show (16:ℝ)-5=11 by norm_num]; exact secondary)
    (by rw [show (16:ℝ)-5=11 by norm_num]; exact cross)
  let Y₄ := QuarticWeight.fromComponents data.wavelength P₄ modes
  let ws : Fin 4 → QuarticWeight n M :=
    ![primary.selected.weight,(V.appendModes W).weight,(Z.appendModes C).weight,Y₄]
  exact failed.failure ⟨QuarticPacketFamily.ofWeights ws,pay⟩

#print axioms RegisteredFailedStage.reject_sequential_radial_modes
end SequentialRadialRejection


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
@[reducible] private local instance (priority := 2500) registeredSequentialRiemannianENorm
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

section OriginalRegisterReading
open SignedPencils SignedPencils.P03 SignedPencils.P04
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
variable (fullBank : cbk.Anchors δ₁ δpos δsmall)

section RegisteredFourthMaterial
open Installation.PolarGap
local notation "MaterialWeight" => MixedPhysicalWeight (ℕ⊕ℕ) n M

section RegisteredFourthReturn
variable [DecidableEq L] {tol physicalFee γ floorFee : ℝ} {firstGrade : ℕ}
  (quote : fullBank.WeakMaterialQuote tol physicalFee γ floorFee firstGrade)
  (geometry : MixedPriceGeometry atlas) (chosen : PhysicalTransferBlocks atlas)
  (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
  (parAt : ∀ k, PhysicalFeedbackParameters n k)
  (degrees slots sector : ℕ → ℕ) (coord : ℝ) (angular : ℕ → ℝ)
  (det : ℕ → Fin 3 → Pos) (dv : ℕ) (power : Pos)
  (replyAt : ℕ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)


variable (fixedAt : ℕ → ℝ → ℝ → ℝ → ℝ → Fin 2 → ℝ≥0)

set_option maxHeartbeats 28000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

local notation:max "exitFees" loss:arg => registeredSplitExitFeeAt (q:=qFrame) (spatialLoss:=loss) j₀ dual basis geometry chosen
  (∑ o : L, Fintype.card (fullBank.Label o true)) slots sector det dv power replyAt fixedAt
local notation:max "exitLimit" loss:arg => registeredRadialRepricedCap (fullBank:=fullBank) (spatialLoss:=loss) quote geometry chosen
  dual basis parAt degrees slots sector coord angular det dv power replyAt (exitFees loss)


/-- Buy the cubic grid after the first increase, including its full
schedule discount. No choice of state, width, or actual grid is needed. -/
def registeredSequentialGate (stage : ℕ) (rowCost invCost slow jointCost : ℝ)
    (spatialLoss : ℕ → ℕ := fun _ => 0) : Pos :=
  let reply := replyAt stage rowCost invCost slow jointCost
  let sheets := ∑ o : L, Fintype.card (fullBank.Label o true)
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let N := (chosen.block (stage+1)).grade
  let depth := nativeGridFeedbackDepth n stage
  let initialCost := registeredPhysicalAtomsFrom geometry stage N total slotCount
    (registeredReservedSeed (det stage) (spatialLoss stage)) dv power
    reply.pre reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement initialCost
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  let buffered := fun i : Fin 3 => (rates i).buffered
  let start := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis N depth buffered Q (nativeGridCountRate L n)
  let fixed := fixedAt stage rowCost invCost slow jointCost
  let fee := registeredCoarseSplitPrice (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis stage N rates cost Q fixed 0
  let extra := ((fee.coefficient:ℝ)-((start.2 1).coefficient:ℝ)).toNNReal
  let updated := cost.registeredSplitReserve 0 extra
  let bought := updated.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  let fraction := commonMaterialSpectralFraction
    (fun i => (reply.kernel i).spectralFraction j₀ dual basis (reply.inverse i))
  let grid := pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry
    stage N rates updated fraction
  let P := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry stage N rates updated
  let table := prepaidGridRates (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis stage N depth buffered bought (nativeGridCountRate L n) P
  let early := earlyMixedWeightPrices (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry N depth
    buffered table updated.primaryCount.coefficient
  let debit := ∑ a, ((early a).1^2 + (early a).2^2)
  let old := exitLimit spatialLoss stage rowCost invCost slow jointCost
  let discount := fixedSourceThreshold |debit| (1/40) 1
  have hg := (pricedGridAmplitudeCap_spec (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry
    stage N rates updated fraction).1
  have hd := (fixedSourceThreshold_spec (abs_nonneg debit) (by norm_num : (0:ℝ)<1/40) zero_lt_one).1
  ⟨min (old:ℝ) (min grid discount),lt_min old.property (lt_min hg hd)⟩

local notation:max "splitGate" loss:arg => registeredSequentialGate (fullBank:=fullBank) (spatialLoss:=loss) quote geometry chosen
  dual basis parAt degrees slots sector coord angular det dv power replyAt fixedAt

theorem registered_sequential_gate_paid (stage : ℕ) (rowCost invCost slow jointCost : ℝ)
    {spatialLoss : ℕ → ℕ}
    {a : ℝ} (hp : 0 < a) (below : a ≤ (splitGate spatialLoss stage rowCost invCost slow jointCost:ℝ)) :
  let reply := replyAt stage rowCost invCost slow jointCost
  let sheets := ∑ o : L, Fintype.card (fullBank.Label o true)
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let N := (chosen.block (stage+1)).grade
  let depth := nativeGridFeedbackDepth n stage
  let initialCost := registeredPhysicalAtomsFrom geometry stage N total slotCount
    (registeredReservedSeed (det stage) (spatialLoss stage)) dv power
    reply.pre reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement initialCost
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  let buffered := fun i : Fin 3 => (rates i).buffered
  let start := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis N depth buffered Q (nativeGridCountRate L n)
  let fixed := fixedAt stage rowCost invCost slow jointCost
  let fee := registeredCoarseSplitPrice (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis stage N rates cost Q fixed 0
  let extra := ((fee.coefficient:ℝ)-((start.2 1).coefficient:ℝ)).toNNReal
  let updated := cost.registeredSplitReserve 0 extra
  let bought := updated.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  let fraction := commonMaterialSpectralFraction
    (fun i => (reply.kernel i).spectralFraction j₀ dual basis (reply.inverse i))
  let grid := pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry
    stage N rates updated fraction
  let P := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry stage N rates updated
  let table := prepaidGridRates (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis stage N depth buffered bought (nativeGridCountRate L n) P
  let early := earlyMixedWeightPrices (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry N depth
    buffered table updated.primaryCount.coefficient
  let debit := ∑ a, ((early a).1^2 + (early a).2^2)
  let prior := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry stage N rates cost
  let original := prepaidGridRates (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis stage N depth buffered Q (nativeGridCountRate L n) prior
  let short := { (original 0) with gap := 2*physicalFeedbackGain stage }
  let first := earlyMixedPrice (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry (buffered 0) short
    (quarticFeedbackBase N depth 0) (depth-520) 2 cost.primaryCount.coefficient
  let fourth := registeredRepricedFourth (q:=qFrame) j₀ dual basis geometry stage N total slotCount
    (det stage) dv power reply (exitFees spatialLoss stage rowCost invCost slow jointCost) (spatialLoss stage)
  P = prior ∧ a ≤ grid ∧
  (∀ coeff gain : ℝ, coeff ≤ debit → 1/40 ≤ gain → coeff*a^gain ≤ 1) ∧
  (first.1*a^(3/160:ℝ) ≤ 1 ∧ first.2*a^(3/160:ℝ) ≤ 1) ∧
  (fourth.coefficient:ℝ)*a^(blockExponent stage/64) ≤ 1 := by
  intro reply sheets slotCount total N depth initialCost cost rates Q buffered start
    fixed fee extra updated bought fraction grid P table early debit prior original short first fourth
  let old := registeredRadialFourthCap (fullBank:=fullBank) quote geometry chosen dual basis parAt
    degrees slots sector coord angular det dv power replyAt stage rowCost invCost slow jointCost spatialLoss
  have paid : a ≤ (registeredRepricedCap stage fourth old:ℝ) :=
    below.trans (min_le_left _ _)
  have reached := registered_repriced_cap_paid stage fourth old hp paid
  have fine : a ≤ min grid (fixedSourceThreshold |debit| (1/40) 1) :=
    below.trans (min_le_right _ _)
  have sm := fine.trans (min_le_left _ _)
  refine ⟨?_,sm,?_,?_,reached.2⟩
  · apply original_native_grid_parameters_of_losses
      (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=qFrame) (Manifold₁:=M) j₀ dual basis stage N
    · intro i
      rfl
    · rfl
    · rfl
    · intro i
      fin_cases i <;> rfl
  · intro coeff gain hc hg
    have small := sm.trans (pricedGridAmplitudeCap_spec (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis
      atlas geometry stage N rates updated fraction).2.1.le
    have buy := (fixedSourceThreshold_spec (abs_nonneg debit) (by norm_num : (0:ℝ)<1/40)
      zero_lt_one).2.2 a 1 hp (fine.trans (min_le_right _ _)) zero_lt_one le_rfl 1 le_rfl
      |debit| (abs_nonneg _) le_rfl
    rw [one_mul,pow_one,mul_comm] at buy
    exact (mul_le_mul (hc.trans (le_abs_self _)) (Real.rpow_le_rpow_of_exponent_ge hp small hg)
      (Real.rpow_nonneg hp.le _) (abs_nonneg _)).trans buy
  · let initial := registeredQuadraticVelocity (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis stage N buffered Q
    let K := (cost.registeredQuadraticReserve initial.coefficient).physicalAtlasPrices
      atlas geometry.window geometry.closed geometry.inside stage N
    let pars := nativeGridFeedbackParameters (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis stage N buffered K (nativeGridCountRate L n)
    let later := prepaidGridRates (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis stage N depth buffered K (nativeGridCountRate L n) pars
    let last := earlyMixedWeightPrices (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry N depth
      buffered later cost.primaryCount.coefficient 1
    have pair : a ≤ (radialPairLimit first last:ℝ) := reached.1.trans (min_le_left _ _)
    exact (radial_pair_discounts first last hp pair).1

#print axioms registered_sequential_gate_paid

/-- Read both stages in the sequence in which their coefficients were
bought. Only the cubic stage's unchanged mean account is transported
back. The output field and the velocity read on it are left intact. -/
theorem RegisteredFailedStage.radial_sequential_return
    {centers : L → Model} {eScale : Pos} {small : (eScale:ℝ) ≤ 1}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {exitCap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers eScale small g Fout
      ((eScale:ℝ)*μ) fourthExitSlope h₀ room exitCap)
    (smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (rowAt invAt slowAt jointAt ceiling : ℕ → ℝ)
    {spatialLoss : ℕ → ℕ}
    (below : ∀ k, ceiling k ≤ (splitGate spatialLoss k (rowAt k) (invAt k) (slowAt k) (jointAt k):ℝ))
    (entered : failed.state.amplitude ≤ ceiling failed.stage)
    (charted : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (covering : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i))
    (inventory : fullBank.RadialAngularInventory degrees
      (fun k => quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc)
      coord angular)
    (reserve speed : ℝ) (positive : 0 < reserve)
    (layouts : ∀ c ≤ ∑ o : L, Fintype.card (fullBank.Label o true), ∀ ar : Fin c → ℕ,
      (∀ j, ar j ≤ fullBank.momentArityBound) →
        RadialMomentStrata ar (degrees failed.stage) (slots failed.stage) reserve ∧
        Real.sqrt ((radialMomentHaar ar).real univ)*Real.sqrt (slots failed.stage) ≤ speed)
    (phase₀ : L → (ℕ⊕ℕ) → Model → ℝ) (wave₀ : L → (ℕ⊕ℕ) → ℝ)
    (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (U : MaterialWeight) (uLabel : U.label = sampledPrimaryLabel)
    {Cut₂ Cut₃ : Type*} [Fintype Cut₂] [Fintype Cut₃]
    {owner : M → L} :
  let stage := failed.stage
  let rowCost := rowAt stage
  let invCost := invAt stage
  let slow := slowAt stage
  let jointCost := jointAt stage
  let reply := replyAt stage rowCost invCost slow jointCost
  let sheets := ∑ o : L, Fintype.card (fullBank.Label o true)
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let par := parAt stage
  let N := (chosen.block (stage+1)).grade
  let deg := degrees stage
  let mass := fullBank.productMassFee
  let depth := nativeGridFeedbackDepth n stage
  let J₀ := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage N)
    depth (0:Fin 2).castSucc+3
  let joint := radialMaterialJointFee n J₀ r quote.gaussianValue jointCost
  let rate := quote.«λ»
  let value := radialMaterialValueFee n r quote.gaussianValue
  let cap := max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  let hr : 0 < rate := quote.numbers.2.2.2.2.2.2.2.2.1
  let hγ : 0 < γ := quote.margin_pos
  let initialCost := registeredPhysicalAtomsFrom geometry stage N total slotCount
    (registeredReservedSeed (det stage) (spatialLoss stage)) dv power
    reply.pre reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement initialCost
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let materials := registeredRadialMaterialCap qFrame j₀ atlas geometry N deg sheets par mass joint
    rate value cap γ slow r (angular stage) coord hr hγ rowCost invCost
  let returns := registeredRadialReturnCap (κ:=ℕ⊕ℕ) (q:=qFrame) atlas geometry stage N rates cost j₀ dual basis
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  let buffered := fun i : Fin 3 => (rates i).buffered
  let start := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis N depth buffered Q (nativeGridCountRate L n)
  let site := physicalMixedSite atlas geometry centers eScale small (chosen.block stage) g Fout smooth
    μ hμ hμ₁ stage par.β par.beta_pos.le par.fine_width failed.state phase₀ wave₀
  let installed := site.withMaterialPhases phase wave
  let a := site.amplitude
  let e := blockExponent stage
  let p := depth-520
  (reply.withPrimaryCount total slotCount).PaidFailure (q:=qFrame) j₀ dual basis geometry stage N
    total slotCount (det stage) dv power par rowCost invCost (ceiling stage) chosen centers eScale small
    g Fout smooth μ hμ hμ₁ failed.state (spatialLoss stage) →
  RegisteredFlightGain par a → 1 ≤ slow →
  ∀ degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*par.β,
  ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner x))) (nativeRadialBodies (ordinaryBody (owner x)))
      (r*a^par.β) x,
    let t := (1+32:ℝ)*a^(e/2-par.β-(e/640-par.β))
    ∀ ht : 0 < t/128,
    (∀ x : M, (R x).packet.count ≤ sheets) →
    (∀ x : M, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (R x) true ∧
      PurchasedNormalRowBounds (R x).normal met J₀ (R x).packet.window t rowCost invCost) →
    (∀ x : M, (R x).FourthReceipt J₀ sheets ⟨t/128,ht⟩ t cap γ slow) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds (r*a^par.β) rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ «D» ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ ⟨t/128,ht⟩ «D» joint) →
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let d₀ := Real.sqrt (secondaryAmplitude a^e)
    let prices := registeredFourthPrices j₀ site.atlas geometry J sheets mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d₀*a^par.β,(registered_fourth_charges par site.positive site.small degree).2.2.1⟩
    let fixed := fixedAt stage rowCost invCost slow jointCost
    let fee := registeredCoarseSplitPrice (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis stage N rates cost Q fixed 0
    let extra := ((fee.coefficient:ℝ)-((start.2 1).coefficient:ℝ)).toNNReal
    let updated := cost.registeredSplitReserve 0 extra
    let bought := updated.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
    let secondBook := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis N depth buffered bought (nativeGridCountRate L n)
    let fee₃ := registeredCoarseSplitPrice (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis stage N rates updated bought fixed 1
    let increment := ((fee₃.coefficient:ℝ)-((secondBook.2 2).coefficient:ℝ)).toNNReal
    let finalCost := updated.registeredSplitReserve 1 increment
    let last := finalCost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
    let thirdBook := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis N depth buffered last (nativeGridCountRate L n)
    ∀ (second : RegisteredSplitStage (q:=qFrame) j₀ dual basis site phase wave stage N rates cost U U U 0 Cut₂)
      (third : RegisteredSplitStage (q:=qFrame) j₀ dual basis site phase wave stage N rates updated U second.output U 1 Cut₃),
    let V := second.output
    let Z := third.output
    let base := site.fourthExit stage
    let live := base.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor live U V Z
    let H := quarticFeedbackSourceOrder N depth 2
    (∀ o z, z ∈ site.obs o → installed.observedVelocityWindow U o H w (start.2 0) (par.β+par.η) 0 z) →
    (∀ o z, z ∈ site.obs o → installed.observedVelocityWindow V o H w (secondBook.2 1) (par.β+par.η) 1 z) →
    (∀ o z, z ∈ site.obs o → installed.observedVelocityWindow Z o H w (thirdBook.2 2) (par.β+par.η) 2 z) →
    Z.hasLetterOrder 3 ∧
      (∀ i, ∃ (o : L) (palette : Finset (ℕ⊕ℕ)) (O : Set Model),
        V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 o)) ∧
      (∀ i, ∃ (o : L) (palette : Finset (ℕ⊕ℕ)) (O : Set Model),
        Z.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U V U 1 o)) ∧
    ∃ reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target,
    ∃ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    ∃ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) ∧
      E₀.PhysicalBumps F w ∧
    (∀ i : ↥E₀.labels, ∀ j : ℕ, ∀ ell : Pos, (ell:ℝ) ≤ base.δ → ∀ O Z₀ : Set X,
      ForcingJet j ell O Z₀ (materialChartPart (site.chart (owner i.val)) (E₀.amplitude F i))
        (materialNativeAmplitudePrice site.atlas geometry j)) ∧
    ∃ arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ,
    ∃ layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1,
    (∀ i, RadialMomentStrata (arity i) deg slotCount reserve ∧
      Real.sqrt ((radialMomentHaar (arity i)).real univ)*Real.sqrt slotCount ≤ speed) ∧
    Nonempty (∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slotCount) ∧
    ∀ (order : ℕ) (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slotCount),
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order p scalar par.secondary
      (x:=e) (Or.inl rfl) i d₀ step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    let W := secondarySiteLatticeWeight atoms prim (fun _ => base.δ)
    W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
    (let exit := {(site.fourthExit stage) with demand := T}
     let d : Pos := ⟨Real.sqrt exit.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos exit.positive _)⟩
     let roomAt := E₀.chargedGridRoom F order step atoms
     let address := E₀.chargedGridPhaseData F order step d atoms
     let H₀ := quarticFeedbackOrder N depth
     let radius := reply.mass*reply.intensity
     ∀ (src : Fin W.weight.count → FixedGaussianMaterial exit) (t : Fin W.weight.count → ℝ),
      (∀ a, (src a).width = d) →
      (∀ a, (src a).source = (address a).1 ∧
        (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
        ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^par.β)) →
      (∀ a, t a ≤ (radius:ℝ)^2) →
      ∀ raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
      (∀ a, (raw a).profile ≤ reply.shape) → (∀ a, ‖(raw a).frequency‖ ≤ reply.frequency) →
      (∀ a, ∀ x ∈ (src a).body, ∀ u v : X,
        ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet N ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩ O {x}
            ((src a).spatialSite.sourceProjection site.reference site.σ u v)
            ((site.amplitude^(2:ℝ))*((reply.error:ℝ)*‖u‖*‖v‖))) →
      let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*par.β))*Real.sqrt (t a)
      (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) →
      (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) →
      W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
        site.reference (site.chart b) z N (Real.sqrt site.amplitude) site.σ site.amplitude
          (site.fourthExit stage).δ 11 11)) ∧
    ∀ C₀ : MaterialWeight, C₀.weight.mean = 0 →
    (∀ i, ∃ (b : L) (palette : Finset (ℕ⊕ℕ)) (O : Set X),
      C₀.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
    RadialTerminal site phase wave stage N U V Z W C₀ := by
  intro stage rowCost invCost slow jointCost reply sheets slotCount total par N deg mass depth J₀
    joint rate value cap hr hγ initialCost cost rates materials returns Q buffered start site installed
    a e p paid flight oneSlow degree R t ht counts traced receipts rooms J w gain d₀ prices scalar step
    fixed fee extra updated bought secondBook fee₃ increment finalCost last thirdBook second third
    V Z base live T H primary readV readZ
  have retained := registered_split_exit_prices (q:=qFrame) j₀ dual basis site stage N rates cost fixed
  obtain ⟨original,same,_⟩ := RegisteredSplitStage.restore_cubic (q:=qFrame)
    j₀ dual basis site phase wave stage N rates cost extra third
  have limit : ∀ k b i s j, (splitGate spatialLoss k b i s j:ℝ) ≤ (exitLimit spatialLoss k b i s j:ℝ) :=
    fun _ _ _ _ _ => min_le_left _ _
  have returned := RegisteredFailedStage.radial_repriced_return (fullBank:=fullBank) (spatialLoss:=spatialLoss)
    (Cut₂:=Cut₂) (Cut₃:=Cut₃) (owner:=owner)
    quote geometry chosen dual basis parAt degrees slots sector coord angular det dv power replyAt
    failed smooth hμ hμ₁ rowAt invAt slowAt jointAt ceiling (exitFees spatialLoss) (splitGate spatialLoss) limit below
    entered charted covering inventory reserve speed positive layouts phase₀ wave₀ phase wave U uLabel
    paid flight oneSlow degree R ht counts traced receipts rooms retained.2.2 second original
  rw [same] at returned
  exact returned primary readV readZ

#print axioms RegisteredFailedStage.radial_sequential_return

section SequentialSecondary

/-- Charge the actual secondary intensity at the fourth scale. The threshold
is chosen before the amplitude, while the physical radius is evaluated at
that amplitude. Both tariffs use this same radius. -/
theorem exists_registered_secondary_exit_gate (stage dim tags p : ℕ)
    (mass sheet : ℝ≥0) (fee : ℕ → ℝ × ℝ) (native projection : ℝ) :
    ∃ gate : Pos, ∀ a : ℝ, 0 < a → a ≤ (gate:ℝ) →
      let e := blockExponent stage
      let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
      let fees := fun k ↦ (gain*(fee k).1,gain*(fee k).2)
      ∃ radius : ℝ≥0,
        Real.sqrt (mass:ℝ)*Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee p 0 fees) ≤ (radius:ℝ) ∧
        let A := spatialPrimaryTotalPrice dim tags 1 2 radius
        A*native*a^(3/160:ℝ) ≤ 11 ∧ A*projection*a^(3/160:ℝ) ≤ 11 := by
  let base : ℝ≥0 := ⟨Real.sqrt (mass:ℝ)*Real.sqrt ((sheet:ℝ)*physicalDensityPolynomialFee p 0 fee),
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
  let Z := spatialPrimaryTotalPrice dim tags 1 2 base
  let K := max |Z*native| |Z*projection|
  have kn : 0 ≤ K := (abs_nonneg _).trans (le_max_left _ _)
  have buy := fixedSourceThreshold_spec kn (by norm_num : (0:ℝ) < 1/80)
    (by norm_num : (0:ℝ) < 11)
  refine ⟨⟨fixedSourceThreshold K (1/80) 11,buy.1⟩,?_⟩
  intro a hp entered e gain fees
  have small : a ≤ 1 := entered.trans buy.2.1.le
  have gn : 0 ≤ gain := mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _)
    (Real.rpow_nonneg hp.le _)
  have density : physicalDensityPolynomialFee p 0 fees = gain * physicalDensityPolynomialFee p 0 fee := by
    unfold physicalDensityPolynomialFee
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [fees]
    rw [abs_mul,abs_of_nonneg gn]
    ring
  let radius : ℝ≥0 := ⟨Real.sqrt gain * (base:ℝ),mul_nonneg (Real.sqrt_nonneg _) base.2⟩
  refine ⟨radius,?_,?_⟩
  · rw [density,mul_left_comm (sheet:ℝ) gain,Real.sqrt_mul gn,mul_left_comm] <;> exact le_rfl
  intro A
  have scale : A = Real.sqrt gain * Z := by
    dsimp only [A,Z,spatialPrimaryTotalPrice]
    rw [show (radius:ℝ) = Real.sqrt gain * (base:ℝ) by rfl]
    ring
  have discount : Real.sqrt gain * a^(3/160:ℝ) ≤ a^(1/80:ℝ) := by
    dsimp only [gain]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_add hp,← Real.rpow_mul hp.le,
      ← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    have bound : e ≤ 1/32768 := blockExponent_le stage
    linarith only [bound]
  have pre : a^(1/80:ℝ)*K ≤ 11 := by
    simpa only [one_mul,pow_one] using buy.2.2 a 1 hp entered one_pos le_rfl 1 le_rfl K kn le_rfl
  have pay (c : ℝ) (cost : |Z*c| ≤ K) : A*c*a^(3/160:ℝ) ≤ 11 := by
    rw [scale,show Real.sqrt gain * Z * c * a^(3/160:ℝ) =
      Real.sqrt gain * a^(3/160:ℝ) * (Z*c) by ring]
    have nn := mul_nonneg (Real.sqrt_nonneg gain) (Real.rpow_nonneg hp.le (3/160:ℝ))
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans cost) nn).trans
      ((mul_le_mul_of_nonneg_right discount kn).trans pre)
  exact ⟨pay native (le_max_left _ _),pay projection (le_max_right _ _)⟩

#print axioms exists_registered_secondary_exit_gate

/-- Reserve both costs for the supplementary field using the installed
atlas and the table for one unit of fourth forcing. -/
def registeredSequentialSecondaryGate (stage : ℕ) (rowCost invCost slow jointCost : ℝ) : Pos :=
  let reply := replyAt stage rowCost invCost slow jointCost
  let sheets := ∑ o : L, Fintype.card (fullBank.Label o true)
  let slotCount := slots stage
  let N := (chosen.block (stage+1)).grade
  let mass := fullBank.productMassFee
  let depth := nativeGridFeedbackDepth n stage
  let J₀ := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage N)
    depth (0:Fin 2).castSucc+3
  let joint := radialMaterialJointFee n J₀ r quote.gaussianValue jointCost
  let rate := quote.«λ»
  let value := radialMaterialValueFee n r quote.gaussianValue
  let cap := max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  let hr : 0 < rate := quote.numbers.2.2.2.2.2.2.2.2.1
  let hγ : 0 < γ := quote.margin_pos

  let p := depth-520
  let H := quarticFeedbackOrder N depth
  let prices := registeredFourthPrices j₀ atlas geometry (N+p+5) sheets mass joint rate value
    cap (γ/2) slow hr (half_pos hγ)
  let tariff := (2:ℝ)^(H+1)*materialNativeAmplitudePrice atlas geometry (H+1)*
    ((groundParameterMenu n rate value hr).positionPrice (H+1):ℝ)
  let transition := atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside H
  let move := packetTransitionPrice transition H * spatialPrimaryNativePrice H value.toNNReal tariff.toNNReal
  let comparison := gaussianProjectionFactor atlas geometry.window geometry.closed geometry.inside N * reply.error
  (exists_registered_secondary_exit_gate stage n (registeredReturnCount n M L sheets*slotCount) p
    mass.toNNReal mass.toNNReal (fun k ↦ (prices.2.1 k,prices.2.2 k)) move comparison).choose

universe uSequentialSecondaryCut

set_option maxHeartbeats 60000000 in
/-- Realize the same radial packets as masked material fields at their true
density. The terminal return is available for every admissible packet
table, including the one supplied by the strata. The only outstanding
source estimate is the local projection on those very fields. -/
theorem RegisteredFailedStage.radial_sequential_secondary
    {centers : L → Model} {eScale : Pos} {small : (eScale:ℝ) ≤ 1}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {exitCap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers eScale small g Fout
      ((eScale:ℝ)*μ) fourthExitSlope h₀ room exitCap)
    (smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (rowAt invAt slowAt jointAt ceiling : ℕ → ℝ)
    {spatialLoss : ℕ → ℕ}
    (below : ∀ k, ceiling k ≤ min (splitGate spatialLoss k (rowAt k) (invAt k) (slowAt k) (jointAt k):ℝ)
      (registeredSequentialSecondaryGate (fullBank:=fullBank) quote geometry chosen slots replyAt
        k (rowAt k) (invAt k) (slowAt k) (jointAt k):ℝ))
    (entered : failed.state.amplitude ≤ ceiling failed.stage)
    (charted : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (covering : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i))
    (inventory : fullBank.RadialAngularInventory degrees
      (fun k => quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc)
      coord angular)
    (reserve speed : ℝ) (positive : 0 < reserve)
    (layouts : ∀ c ≤ ∑ o : L, Fintype.card (fullBank.Label o true), ∀ ar : Fin c → ℕ,
      (∀ j, ar j ≤ fullBank.momentArityBound) →
        RadialMomentStrata ar (degrees failed.stage) (slots failed.stage) reserve ∧
        Real.sqrt ((radialMomentHaar ar).real univ)*Real.sqrt (slots failed.stage) ≤ speed)
    (phase₀ : L → (ℕ⊕ℕ) → Model → ℝ) (wave₀ : L → (ℕ⊕ℕ) → ℝ)
    (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (U : MaterialWeight) (uLabel : U.label = sampledPrimaryLabel)
    {Cut₂ Cut₃ : Type*} [Fintype Cut₂] [Fintype Cut₃]
    {owner : M → L} :
  let stage := failed.stage
  let rowCost := rowAt stage
  let invCost := invAt stage
  let slow := slowAt stage
  let jointCost := jointAt stage
  let reply := replyAt stage rowCost invCost slow jointCost
  let sheets := ∑ o : L, Fintype.card (fullBank.Label o true)
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let par := parAt stage
  let N := (chosen.block (stage+1)).grade
  let deg := degrees stage
  let mass := fullBank.productMassFee
  let depth := nativeGridFeedbackDepth n stage
  let J₀ := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage N)
    depth (0:Fin 2).castSucc+3
  let joint := radialMaterialJointFee n J₀ r quote.gaussianValue jointCost
  let rate := quote.«λ»
  let value := radialMaterialValueFee n r quote.gaussianValue
  let cap := max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  let hr : 0 < rate := quote.numbers.2.2.2.2.2.2.2.2.1
  let hγ : 0 < γ := quote.margin_pos
  let initialCost := registeredPhysicalAtomsFrom geometry stage N total slotCount
    (registeredReservedSeed (det stage) (spatialLoss stage)) dv power
    reply.pre reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement initialCost
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let materials := registeredRadialMaterialCap qFrame j₀ atlas geometry N deg sheets par mass joint
    rate value cap γ slow r (angular stage) coord hr hγ rowCost invCost
  let returns := registeredRadialReturnCap (κ:=ℕ⊕ℕ) (q:=qFrame) atlas geometry stage N rates cost j₀ dual basis
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  let buffered := fun i : Fin 3 => (rates i).buffered
  let start := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis N depth buffered Q (nativeGridCountRate L n)
  let site := physicalMixedSite atlas geometry centers eScale small (chosen.block stage) g Fout smooth
    μ hμ hμ₁ stage par.β par.beta_pos.le par.fine_width failed.state phase₀ wave₀
  let installed := site.withMaterialPhases phase wave
  let a := site.amplitude
  let e := blockExponent stage
  let p := depth-520
  (reply.withPrimaryCount total slotCount).PaidFailure (q:=qFrame) j₀ dual basis geometry stage N
    total slotCount (det stage) dv power par rowCost invCost (ceiling stage) chosen centers eScale small
    g Fout smooth μ hμ hμ₁ failed.state (spatialLoss stage) →
  RegisteredFlightGain par a → 1 ≤ slow →
  ∀ degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*par.β,
  ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner x))) (nativeRadialBodies (ordinaryBody (owner x)))
      (r*a^par.β) x,
    let t := (1+32:ℝ)*a^(e/2-par.β-(e/640-par.β))
    ∀ ht : 0 < t/128,
    (∀ x : M, (R x).packet.count ≤ sheets) →
    (∀ x : M, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (R x) true ∧
      PurchasedNormalRowBounds (R x).normal met J₀ (R x).packet.window t rowCost invCost) →
    (∀ x : M, (R x).FourthReceipt J₀ sheets ⟨t/128,ht⟩ t cap γ slow) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds (r*a^par.β) rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ «D» ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ ⟨t/128,ht⟩ «D» joint) →
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let d₀ := Real.sqrt (secondaryAmplitude a^e)
    let prices := registeredFourthPrices j₀ site.atlas geometry J sheets mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d₀*a^par.β,(registered_fourth_charges par site.positive site.small degree).2.2.1⟩
    let fixed := fixedAt stage rowCost invCost slow jointCost
    let fee := registeredCoarseSplitPrice (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis stage N rates cost Q fixed 0
    let extra := ((fee.coefficient:ℝ)-((start.2 1).coefficient:ℝ)).toNNReal
    let updated := cost.registeredSplitReserve 0 extra
    let bought := updated.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
    let secondBook := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis N depth buffered bought (nativeGridCountRate L n)
    let fee₃ := registeredCoarseSplitPrice (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis stage N rates updated bought fixed 1
    let increment := ((fee₃.coefficient:ℝ)-((secondBook.2 2).coefficient:ℝ)).toNNReal
    let finalCost := updated.registeredSplitReserve 1 increment
    let last := finalCost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
    let thirdBook := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis N depth buffered last (nativeGridCountRate L n)
    ∀ (second : RegisteredSplitStage (q:=qFrame) j₀ dual basis site phase wave stage N rates cost U U U 0 Cut₂)
      (third : RegisteredSplitStage (q:=qFrame) j₀ dual basis site phase wave stage N rates updated U second.output U 1 Cut₃),
    let V := second.output
    let Z := third.output
    let base := site.fourthExit stage
    let live := base.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor live U V Z
    let H := quarticFeedbackSourceOrder N depth 2
    (∀ o z, z ∈ site.obs o → installed.observedVelocityWindow U o H w (start.2 0) (par.β+par.η) 0 z) →
    (∀ o z, z ∈ site.obs o → installed.observedVelocityWindow V o H w (secondBook.2 1) (par.β+par.η) 1 z) →
    (∀ o z, z ∈ site.obs o → installed.observedVelocityWindow Z o H w (thirdBook.2 2) (par.β+par.η) 2 z) →
    Z.hasLetterOrder 3 ∧
      (∀ i, ∃ (o : L) (palette : Finset (ℕ⊕ℕ)) (O : Set Model),
        V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 o)) ∧
      (∀ i, ∃ (o : L) (palette : Finset (ℕ⊕ℕ)) (O : Set Model),
        Z.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U V U 1 o)) ∧
    ∃ reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target,
    ∃ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    ∃ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) ∧
      E₀.PhysicalBumps F w ∧
    (∀ i : ↥E₀.labels, ∀ j : ℕ, ∀ ell : Pos, (ell:ℝ) ≤ base.δ → ∀ O Z₀ : Set X,
      ForcingJet j ell O Z₀ (materialChartPart (site.chart (owner i.val)) (E₀.amplitude F i))
        (materialNativeAmplitudePrice site.atlas geometry j)) ∧
    ∃ arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ,
    ∃ layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1,
    (∀ i, RadialMomentStrata (arity i) deg slotCount reserve ∧
      Real.sqrt ((radialMomentHaar (arity i)).real univ)*Real.sqrt slotCount ≤ speed) ∧

    let exit := {(site.fourthExit stage) with demand := T}
    let d₁ : Pos := ⟨Real.sqrt exit.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos exit.positive _)⟩
    let mask := fun i : ↥E₀.labels => materialChartPart (exit.chart (owner i.val)) (E₀.amplitude F i)
    let sm := fun i : ↥E₀.labels => ((E₀.amplitude_data F).2.2.1 i).1
    let Tables := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slotCount
    let ready := fun (order : ℕ) (packets : Tables) =>
      let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order p scalar par.secondary
        (x:=e) (Or.inl rfl) i d₀ step
      let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
      let W := secondarySiteLatticeWeight atoms prim (fun _ => base.δ)
      W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧

      (∀ C₀ : MaterialWeight, C₀.weight.mean = 0 →
        (∀ i, ∃ (b : L) (palette : Finset (ℕ⊕ℕ)) (O : Set X),
          C₀.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
        RadialTerminal.{uSequentialSecondaryCut,_,_} site phase wave stage N U V Z W C₀ ∧
        RadialTerminal.{uSequentialSecondaryCut,_,_} base phase wave stage N U V Z W C₀) ∧
      let roomAt := E₀.chargedGridRoom F order step atoms
      let address := E₀.chargedGridPhaseData F order step d₁ atoms
      ∃ originals : Fin W.weight.count → FixedGaussianMaterial exit,
      let src := fun a => (originals a).masked (mask (roomAt a)) (sm (roomAt a))
      (∀ a, (src a).width = d₁) ∧
      (∀ a, (src a).source = (address a).1 ∧
        (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
        ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d₁:ℝ)*(3/site.amplitude^par.β)) ∧
      (∀ a, (src a).center = (address a).2.1 ∧ (src a).frequency = (address a).2.2) ∧
      ∃ t₁ : Fin W.weight.count → ℝ, (∀ a, 0 ≤ t₁ a) ∧
      let ρ₁ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*par.β))*Real.sqrt (t₁ a)
      (∀ a, W.weight.realField a = ρ₁ a • (src a).onManifold (src a).nativeReal) ∧
      (∀ a, W.weight.imagField a = ρ₁ a • (src a).onManifold (src a).nativeImag) ∧
      ((∀ a, ∀ x ∈ (src a).body, ∀ u v : X,
        ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet N ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩ O {x}
            ((src a).spatialSite.sourceProjection site.reference site.σ u v)
            ((site.amplitude^(2:ℝ))*((reply.error:ℝ)*‖u‖*‖v‖))) →
        ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
          site.reference (site.chart b) z N (Real.sqrt site.amplitude) site.σ site.amplitude base.δ 11 11))
    ∃ packets : Tables, (∀ order, ready order packets) ∧ ∀ order qs, ready order qs := by
  intro stage rowCost invCost slow jointCost reply sheets slotCount total par N deg mass depth J₀
    joint rate value cap hr hγ initialCost cost rates materials returns Q buffered start site installed
    a e p paid flight oneSlow degree R t ht counts traced receipts rooms J w gain d₀ prices scalar step
    fixed fee extra updated bought secondBook fee₃ increment finalCost last thirdBook second third
    V Z base live T H primary readV readZ
  have retained := registered_split_exit_prices (q:=qFrame) j₀ dual basis site stage N rates cost fixed

  have prior (k : ℕ) : ceiling k ≤
      (splitGate spatialLoss k (rowAt k) (invAt k) (slowAt k) (jointAt k):ℝ) :=
    (below k).trans (min_le_left _ _)
  let old := registeredRadialFourthCap (fullBank:=fullBank) quote geometry chosen dual basis parAt
    degrees slots sector coord angular det dv power replyAt stage rowCost invCost slow jointCost spatialLoss
  let paidFee := exitFees spatialLoss stage rowCost invCost slow jointCost
  have paidNew : a ≤ (exitLimit spatialLoss stage rowCost invCost slow jointCost:ℝ) :=
    entered.trans ((prior stage).trans (min_le_left _ _))
  have normalized := RegisteredPhysicalQuote.PaidFailure.radial_repriced_jet
    (q:=qFrame) (spatialLoss:=spatialLoss stage) j₀ dual basis geometry
    stage N total slotCount (det stage) dv power par (reply.withPrimaryCount total slotCount)
    rowCost invCost (ceiling stage) chosen centers eScale small g Fout smooth μ hμ hμ₁
    failed.state paid phase₀ wave₀ phase wave U V Z paidFee old paidNew retained.2.2 primary readV readZ
  have smoothT (ob : OpenPartialHomeomorph M X) (ho : ob ∈ maximalAtlas IM ∞ M) :
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob T.val) ob.target := by
    refine mixed_fourth_zero_tensor_regular live U V Z gain⁻¹ ?_ ob ho
    intro o z hz
    obtain ⟨O,opened,hit,_,jet⟩ := normalized o z hz
    exact ⟨O,opened,hit,jet.smooth⟩
  have enough : J ≤ J₀ := by
    change N+p+5 ≤ N+p+3+2*(depth+1)+3
    omega
  let v : Pos := ⟨t/128,ht⟩
  have thin : (w:ℝ) ≤ v := (registered_flight_grid_gain par site rfl v rfl flight).2.1
  have le : 128*(w:ℝ) ≤ t := by
    have h : (w:ℝ) ≤ t/128 := thin
    linarith only [h]
  have quadratic (i : Fin V.weight.count) : ∃ (o : L) (palette : Finset (ℕ⊕ℕ)) (O : Set Model),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 o) := by
    let c := mixedGridCell second.spectrum.labels i
    exact ⟨second.spectrum.origin c,second.spectrum.palette c,second.spectrum.body c,
      (mixedGridIndex second.spectrum.labels i).2.property⟩
  refine ⟨third.spectrum.hasLetterOrder third.data.wavelength
    (finiteNormalMean Finset.univ third.mean.summands) third.modes,quadratic,?_,?_⟩
  · intro i
    let c := mixedGridCell third.spectrum.labels i
    exact ⟨third.spectrum.origin c,third.spectrum.palette c,third.spectrum.body c,
      (mixedGridIndex third.spectrum.labels i).2.property⟩
  have material (x : M) := registered_room_angular_material (fullBank:=fullBank)
    (traced x).1 inventory stage slotCount reserve speed positive (counts x) layouts
  have frozen (x : M) (k : ℕ) (hk : k ≤ N) :=
    (material x).1 k (hk.trans (quarticFeedbackBase_ge N depth (0:Fin 2).castSucc))
  have nn : 0 ≤ r*a^par.β :=
    mul_nonneg (δpos.le.trans δsmall) (Real.rpow_nonneg site.positive.le _)
  have inside (o : L) : site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o :=
    observed_inside_physical_source site chart charted covering o
  let fourth := registeredRepricedFourth (q:=qFrame) j₀ dual basis geometry stage N total slotCount
    (det stage) dv power reply paidFee (spatialLoss stage)
  have reached : a ≤ min (returns:ℝ) (materials:ℝ) :=
    (registered_repriced_cap_paid stage fourth old site.positive paidNew).1
  let xPrice := exists_registered_fourth_threshold qFrame j₀ site.atlas geometry p N (deg+1) sheets
    par mass joint rate value cap γ slow hr hγ rowCost invCost
  let yPrice := exists_registered_fourth_angular_threshold j₀ site.atlas geometry p N deg sheets
    par mass joint rate value cap γ slow r (angular stage) coord hr hγ
  have arrive : a ≤ min xPrice.choose yPrice.choose := reached.trans (min_le_right _ _)
  let seed := registeredPhysicalSeed (det stage)
  have err : (seed.meanError 2:ℝ) = 3 := by norm_num [seed,registeredPhysicalSeed]
  have mov : (seed.meanMovement 2:ℝ) = 3 := by norm_num [seed,registeredPhysicalSeed]
  -- Keep the mean receipt until both observation widths have been fixed.
  obtain ⟨reg,fit,E₀,kept,bumps,normal⟩ := registered_fourth_from_radial_cells R par N deg sheets J₀
    degree enough mass joint rate value cap γ slow hr hγ rowCost invCost fullBank.productMassFee_one
    oneSlow r (angular stage) coord nn rfl inventory.1 inside t ht thin counts (fun x => (traced x).2)
    receipts rooms frozen seed err mov phase wave U V Z uLabel (arrive.trans (min_le_left _ _))
    (arrive.trans (min_le_right _ _)) 1 le_rfl normalized smoothT quadratic
  let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
  refine ⟨reg,fit,E₀,kept,bumps,?_,?_⟩
  · intro i j ell bound O Z₀
    have width : site.δ ≤ a^e :=
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) par.beta_pos.le))
    have smallWidth : (w:ℝ) ≤ 1 :=
      (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le)).trans_eq Real.sqrt_one
    have lastWidth : a^e ≤ (w:ℝ) := (Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)).symm.le.trans
      (by rw [pow_two]; exact mul_le_of_le_one_right w.property.le smallWidth)
    exact E₀.charged_source_mask_jet F i j w ell
      (bound.trans ((site.fourthExit_width par rfl).2.trans (width.trans lastWidth))) bumps site.smallScale O Z₀
  let arity := fun i : ↥E₀.labels => (material i.val).2.choose
  have selected (i : ↥E₀.labels) := (material i.val).2.choose_spec
  let layout := fun i : ↥E₀.labels => (selected i).1
  refine ⟨arity,layout,fun i => ⟨(selected i).2.2.1,(selected i).2.2.2.1⟩,?_⟩
  intro exit d₁ mask sm Tables ready
  let first : Tables := fun i _ => Classical.choice (selected i).2.2.2.2
  have pricesAt (x : M) := (R x).fourth_cell_restrict T reg stage enough
    (w:=w) (v:=v) thin (fit x) le (traced x).2 (rooms x)
  have template (x : M) := (R x).fourth_cell_template T reg stage enough
    (w:=w) (v:=v) thin (receipts x) (fit x)
  choose num keys specs using fun i : ↥E₀.labels ↦ (template i.val).2
  have plen : p ≤ J := by dsimp only [J]; omega
  let H₀ := quarticFeedbackOrder N depth
  let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice atlas geometry (H₀+1)*
    ((groundParameterMenu n rate value hr).positionPrice (H₀+1):ℝ)
  let move := packetTransitionPrice (site.transition H₀) H₀ * spatialPrimaryNativePrice H₀ value.toNNReal tariff.toNNReal
  let comparison := gaussianProjectionFactor atlas geometry.window geometry.closed geometry.inside N * reply.error
  let gate := exists_registered_secondary_exit_gate stage n (registeredReturnCount n M L sheets*slotCount) p
    mass.toNNReal mass.toNNReal (fun k ↦ (prices.2.1 k,prices.2.2 k)) move comparison
  have gateEntry : a ≤ (gate.choose:ℝ) := entered.trans ((below stage).trans (min_le_right _ _))
  obtain ⟨radius,bound,movement,compare⟩ := gate.choose_spec a site.positive gateEntry
  let fees := fun k ↦ (gain*prices.2.1 k,gain*prices.2.2 k)
  suffices all : ∀ order qs, ready order qs from ⟨first,fun order => all order first,all⟩
  intro order packets
  let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order p scalar par.secondary
    (x:=e) (Or.inl rfl) i d₀ step
  let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
  let W := secondarySiteLatticeWeight atoms prim (fun _ => base.δ)
  refine ⟨rfl,rfl,?_,?_⟩
  · intro C₀ zero mixed
    obtain ⟨receipt⟩ := normal order arity layout (fun i => (selected i).2.1) slotCount packets
      (fun _ => base.δ) C₀ zero mixed
    exact ⟨radialTerminal_of_exit_mean site phase wave stage N U V Z W C₀ rfl zero
      (site.fourthExit_width par rfl).2 seed err.le mov.le receipt,
      radialTerminal_of_exit_mean base phase wave stage N U V Z W C₀ rfl zero
        le_rfl seed err.le mov.le receipt⟩
  let roomAt := E₀.chargedGridRoom F order step atoms
  let address := E₀.chargedGridPhaseData F order step d₁ atoms
  have jets := E₀.registered_fourth_shared_jets F order p J _ sheets plen
    (fourthExitSlope_order n stage N).1 w bumps rate value mass joint cap (γ/2) slow gain 1 hr
    fullBank.productMassFee_one (half_pos hγ) oneSlow
    (registered_fourth_charges par site.positive site.small degree).1 zero_le_one
    num keys (fun i ↦ (specs i).1) (fun i ↦ (template i.val).1)
    normalized smoothT (fun x => (pricesAt x).2) (fun i ↦ (specs i).2.1)
    (fun i ↦ (specs i).2.2.1) (fun i ↦ (specs i).2.2.2)
  have one : (w:ℝ) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le)
  have smaller (z : M) : Metric.closedBall (F z).center (2*(F z).radius) ⊆
      CenteredGaussianMenu.sourceInterior exit (owner z) :=
    (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (fit z) (by norm_num : (0:ℝ) ≤ 2))).trans
      (receipts z).2.1
  have ample (z : M) : 8*(w:ℝ) ≤ (F z).radius := by
    change 8*(w:ℝ) ≤ 32*(w:ℝ)
    linarith only [w.property]
  obtain ⟨within,admitted⟩ := E₀.registered_band_from_flight F order par.secondary
    (site.secondary stage).positive (site.secondary stage).small one kept
    (fun i ↦ smaller i.val) (fun i ↦ ample i.val) (registered_fourth_flight par site.positive site.small)
  have delta : d₀ = (d₁:ℝ) := congrArg Real.sqrt (site.fourthExit_width par rfl).1
  have rad := (secondaryAmplitude_angular site.positive par).1
  let jac := site.amplitude^((n:ℝ)*par.β)
  have jp : 0 < jac := Real.rpow_pos_of_pos site.positive _
  have sp : 0 < d₀ := lt_of_lt_of_eq d₁.property delta.symm
  have measure : ((step:ℝ)/d₀)^n = jac := by
    have den : (step:ℝ)/d₀ = site.amplitude^par.β := by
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
  let t₁ := fun a : Fin W.weight.count => (atom a).weight (angle a)*
    (((F (roomAt a).val).packet.density (pick a).1:ℝ)*max 0
      (E₀.actualStrength F order (depth-520) scalar (roomAt a) (pick a).1 d₀ (center a)))
  choose originals info using fun a : Fin W.weight.count =>
    E₀.registered_source_cell F order (depth-520) H₀ scalar (roomAt a) (pick a).1
      (rooms (roomAt a).val).1 rate value hr (rooms (roomAt a).val).2.1 par.secondary
      (x:=blockExponent stage) (Or.inl rfl) (site.secondary stage).positive (site.secondary stage).small
      (admitted _ _) w within bumps (center a) (hc a) (((step:ℝ)/d₀)^n) (le_trans jp.le measure.ge)
      (atom a) (angle a)
  let src := fun a => (originals a).masked (mask (roomAt a)) (sm (roomAt a))
  have widths (a) : (src a).width = d₁ :=
    Subtype.ext ((congrArg Subtype.val (info a).2.2.1).trans delta)
  have located (a) : (src a).source = (address a).1 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
      ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d₁:ℝ)*(3/site.amplitude^par.β) := by
    refine ⟨(info a).1,(info a).2.2.2.2.1,?_⟩
    intro y hy j
    have bound : |(y-center a) j| ≤ d₀*(3/secondaryAmplitude site.amplitude^par.secondary.β) :=
      (info a).2.2.2.2.2.1 y hy j
    rw [delta,rad] at bound
    exact bound
  have idents (a) : (src a).center = (address a).2.1 ∧ (src a).frequency = (address a).2.2 := by
    refine ⟨(info a).2.1,?_⟩
    have freq : (src a).frequency = (((E₀.gaussian F order (roomAt a)).menu (pick a).1).mark
        ((atom a).point (angle a)) (d₀,center a)).frequency := (info a).2.2.2.1
    rw [delta] at freq
    exact freq
  have re (a) : W.weight.realField a = (Real.sqrt jac*Real.sqrt (t₁ a)) • (src a).onManifold (src a).nativeReal := by
    rw [← measure]
    exact (info a).2.2.2.2.2.2.1
  have im (a) : W.weight.imagField a = (Real.sqrt jac*Real.sqrt (t₁ a)) • (src a).onManifold (src a).nativeImag := by
    rw [← measure]
    exact (info a).2.2.2.2.2.2.2.1
  choose data paidAt using fun a => (info a).2.2.2.2.2.2.2.2

  refine ⟨originals,widths,located,idents,t₁,?_,re,im,?_⟩
  · intro j
    exact mul_nonneg ((atom j).positive (angle j)).le (mul_nonneg
      ((F (roomAt j).val).packet.density (pick j).1).property (le_max_left _ _))
  intro projection
  have intensity (j) : t₁ j ≤ (radius:ℝ)^2 := by
    let i := roomAt j
    have paidMass := (rooms i.val).2.2.1
    have upper := E₀.charged_grid_atomic_intensity_le F order p J scalar i
      (pick j).1 ⟨d₀,sp⟩ w within (center j) (hc j) fees
      (fun k hk => (jets.1 k (hk.trans plen) i).2 (pick j).1)
      mass.toNNReal mass.toNNReal (paidMass.1.trans (Real.le_coe_toNNReal _))
      ((paidMass.2 _).trans (Real.le_coe_toNNReal _)) (atom j) (angle j)
    exact upper.trans (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) bound 2)
  have spacing : (step:ℝ) = Real.sqrt exit.δ*exit.amplitude^par.β :=
    congrArg (fun d : ℝ => d*site.amplitude^par.β) delta
  have profile (j) : (data j).profile ≤ tariff.toNNReal := by
    have h : ((data j).profile:ℝ) ≤ (tariff.toNNReal:ℝ) := (paidAt j).1.le.trans (Real.le_coe_toNNReal _)
    exact_mod_cast h
  have result := E₀.registered_secondary_exit_at_square F par sheets slotCount order w bumps
    (fun i => counts i.val) step spacing atoms (fun _ _ => le_rfl) prim N depth radius
    value.toNNReal tariff.toNNReal reply.error src t₁ widths located intensity data profile
    (fun j => (paidAt j).2.trans (Real.le_coe_toNNReal _)) projection re im movement compare
  exact result.2.2

#print axioms registeredSequentialSecondaryGate
#print axioms RegisteredFailedStage.radial_sequential_secondary
end SequentialSecondary


/-- The final price coordinate is supplied by the integral observer. It
can be abstracted at purchase time, then specialized simultaneously in
the physical reply and in the two native harmonic tariffs. -/
def registeredIntegralSplitGate
    (reply : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)
    (fixed : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Fin 2 → ℝ≥0)
    (k : ℕ) (b i s j z : ℝ)
    (spatialLoss : ℕ → ℕ := fun _ => 0) : Pos :=
  registeredSequentialGate (fullBank:=fullBank) quote geometry chosen dual basis parAt
    degrees slots sector coord angular det dv power (fun t B I S J => reply t B I S J z)
    (fun t B I S J => fixed t B I S J z) k b i s j spatialLoss

theorem registered_integral_split_entered
    (reply : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)
    (fixed : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Fin 2 → ℝ≥0)
    (limit : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Pos)
    {spatialLoss : ℕ → ℕ}
    (paid : ∀ k b i s j z, (limit k b i s j z:ℝ) ≤
      (registeredIntegralSplitGate (fullBank:=fullBank) quote geometry chosen dual basis parAt
        degrees slots sector coord angular det dv power reply fixed k b i s j z spatialLoss:ℝ))
    (row invAt slow joint integral ceiling : ℕ → ℝ)
    (small : ∀ k, ceiling k ≤ (limit k (row k) (invAt k) (slow k) (joint k) (integral k):ℝ)) :
    ∀ k, ceiling k ≤ (registeredSequentialGate (fullBank:=fullBank) quote geometry chosen
      dual basis parAt degrees slots sector coord angular det dv power
      (fun t B I S J => reply t B I S J (integral t))
      (fun t B I S J => fixed t B I S J (integral t)) k (row k) (invAt k) (slow k) (joint k) spatialLoss:ℝ) :=
  fun k => (small k).trans (paid k (row k) (invAt k) (slow k) (joint k) (integral k))

#print axioms registered_integral_split_entered
end RegisteredFourthReturn
end RegisteredFourthMaterial

end OriginalRegisterReading
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
