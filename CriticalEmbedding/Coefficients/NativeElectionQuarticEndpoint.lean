import CriticalEmbedding.Coefficients.NativeEmbeddedInitialMetric
import CriticalEmbedding.Coefficients.NativePolarAxisInstallation
import CriticalEmbedding.Endpoint.InstalledQuarticEndpoint
import CriticalEmbedding.Endpoint.FiniteExitAssembly
import CriticalEmbedding.Endpoint.ReferencePriceEndpoint

/-! Modular slice `NativeElectionQuarticEndpoint` extracted from `NativeElectionSignedHistory.lean`. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

/-- Use the fiber norm of the prescribed Riemannian metric, matching `NativeEmbeddedInitialMetric` and `LocalConstruction`. -/
private local instance (priority := 2100) embeddedRiemannianTangentNorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [h : Bundle.RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

variable {g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)}
variable {h₇ : 7 ≤ n}
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

/-- The endpoint reserve is chosen before the physical blocks. The caller
then supplies the exact observed family already used by the installation;
the endpoint does not elect a second family with merely equal prices. -/
def ObservedFixedQuarticEndpoint (metric auxiliary : Reference.Draft.Metric n M)
    (A₀ : BufferedScalarAtlas «ι» n M) (price₀ : ℝ) : Prop :=
  ∀ {a : ℕ} (P : Target→L[ℝ] CriticalEmbedding.E a) {cb₀ db₀ : ℝ},0<cb₀ → 0<db₀ →
    ∃ reserve : ℝ,0<reserve ∧ (‖P‖*price₀)*reserve<cb₀ ∧
      2*((‖P‖*price₀)*reserve)<db₀ ∧
      ∀ comparison velocity : ℕ→ℝ≥0,∀ chosen : PhysicalTransferBlocks A₀,
        ObservedQuarticBlockPrices chosen comparison velocity →
        ∀ (room : ℝ) (roomPos : 0<room),room≤reserve →
        ∀ (budget β : ℕ→ℝ),(∀ j,0<budget j) → (∀ j,0≤β j) →
          (∀ j,2*β j≤blockExponent j/4096) →
        ∀ (F : M→Target),ContMDiff IM 𝓘(ℝ,Target) ∞ F →
        ∀ (centers : «ι»→Model) (scale : Installation.FiniteInstallationFamily.Scale) (small : (scale:ℝ)≤1)
          (amplitude : ℝ),0<amplitude → amplitude≤1 →
        ∀ (initial : ℝ) (positive : 0< initial) (unit : initial<1),
          let σ := (scale:ℝ)*amplitude
          let cap := finiteExitCap A₀ chosen budget room roomPos
          let first := PhysicalIterationState.first (n:=n) (M:=M) initial positive unit
          PhysicalIterationStandard A₀ centers scale small chosen.block metric F σ 0 first →
          initial≤cap 0 →
          QuarticReturnAvailable A₀ centers scale small chosen.block metric F σ β cap room →
          letI : RiemannianBundle (TangentSpace IM : M→Type _) := ⟨auxiliary.toRiemannianMetric⟩
          Reference.Draft.heightMargins (P ∘ F)
            (fun x y : M => (riemannianEDist IM x y).toReal) cb₀ db₀ →
          FixedScaleQuarticResult A₀ chosen.block metric F centers scale small amplitude
            β cap room initial positive unit

/-- The local physical series theorem applies to the observed family that
was retained by the width purchase. Its finite producer and displayed
limit use exactly that family and the installed starting map. -/
theorem exists_observed_fixed_quartic_endpoint
    (metric auxiliary : Reference.Draft.Metric n M) (A₀ : BufferedScalarAtlas «ι» n M)
    (cutoff : ∀ i y,|A₀.cutoff i y|≤1) :
    ∃ price₀ : ℝ,0<price₀ ∧ ObservedFixedQuarticEndpoint metric auxiliary A₀ price₀ := by
  obtain ⟨price₀,positive₀,uniform⟩ :=
    exists_uniform_local_physical_pair_series metric auxiliary A₀
  refine ⟨price₀,positive₀,?_⟩
  intro a P cb₀ db₀ positiveCb positiveDb
  obtain ⟨reserve,reservePos,chord,value,use⟩ := uniform P positiveCb positiveDb
  refine ⟨reserve,reservePos,chord,value,?_⟩
  intro comparison velocity chosen observed
  have grades := fun j => (observed.prices j).1
  have eps := fun j => (observed.prices j).2.1
  intro room roomPos inReserve budget β budgetPos betaPos betaSmall F smooth centers scale small
    amplitude amplitudePos amplitudeOne initial positive unit σ cap first standard entered producer
  letI : RiemannianBundle (TangentSpace IM : M→Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height
  let system := finiteExitSystem A₀ centers scale small chosen.block metric F σ β cap room
  let adjusted := physicalUniformThreshold A₀ chosen.block budget room roomPos
  have continuation := finiteExitContinuation_of_quartic A₀ cutoff chosen grades eps
    centers scale small (observed.observe centers scale small) metric F smooth σ
    (mul_pos scale.property amplitudePos).ne' budget β budgetPos betaPos betaSmall room roomPos producer
  have edges (j : ℕ) (p q : PhysicalIterationState (n:=n) (M:=M)) (op : system.raw j p q) :
      Nonempty (LocalPhysicalPairEdge A₀ (chosen.block j) metric F ((scale:ℝ) • p.position)
        ((scale:ℝ) • q.position) ((scale:ℝ) • p.move q) j centers scale small amplitude
        p.amplitude (chosen.block j).velocityPrice (β j)) := by
    have increasing : (chosen.block j).grade≤(chosen.block (j+1)).grade := by
      rw [grades j,grades (j+1)]
      exact physicalOutputGrade_mono j
    have paid := physicalPairBounds_of_finite_step A₀ metric centers scale small chosen.block F smooth
      amplitude amplitudePos β cap room j p q increasing op
    exact ⟨physicalPairEdge_of_finite_return op grades (eps j) (betaPos j) (betaSmall j) paid.1 paid.2⟩
  have zero : system.position first=system.reference :=
    PhysicalIterationState.first_low A₀ centers scale initial positive unit
  have smoothZero : ContMDiff IM 𝓘(ℝ,Target) ∞ ((scale:ℝ) • first.position) := by
    change ContMDiff IM 𝓘(ℝ,Target) ∞ ((scale:ℝ) • (0:M→Target))
    rw [smul_zero]
    exact contMDiff_const
  have height₀ : Reference.Draft.heightMargins
      (fun x => P (installedPosition F ((scale:ℝ) • first.position) amplitude x))
      (fun x y : M => (riemannianEDist IM x y).toReal) cb₀ db₀ := by
    have projected : (fun x : M => P (installedPosition F ((scale:ℝ) • first.position) amplitude x)) =
        (P:Target→CriticalEmbedding.E a) ∘ F := by
      funext x
      simp only [first,PhysicalIterationState.first,
        smul_zero,installedPosition,add_zero,Function.comp_apply]
    rw [projected]
    exact height
  obtain ⟨run,limit⟩ := use chosen (PhysicalIterationState (n:=n) (M:=M))
    (A₀.JetSpace centers scale 0 3 Target) room roomPos inReserve system adjusted β
    (fun j => (physicalUniformThreshold_spec A₀ chosen.block budget room roomPos budgetPos j).1)
    betaPos betaSmall centers scale small amplitude amplitudePos amplitudeOne first standard positive unit
    entered zero continuation F (fun p => (scale:ℝ) • p.position) (fun _ p q => (scale:ℝ) • p.move q)
    smooth smoothZero edges height₀
  refine ⟨run,?_⟩
  rwa [physicalSeries_first_eq_installedQuarticSeries run F scale amplitude] at limit

/-- The installed metric entrance may be reused after the analytic tail
has been reduced. Equality at grade zero preserves the original initial
amplitude, while the endpoint receives the exact observed block family. -/
theorem ObservedFixedQuarticEndpoint.embedded_starts
    {price₀ : ℝ} (endpoint : ObservedFixedQuarticEndpoint g g atlas price₀)
    (height₀ : M→CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) (cb₀ db₀ : ℝ) (positiveCb : 0<cb₀) (positiveDb : 0<db₀) :
    ∃ reserve : ℝ,0<reserve ∧ (‖criticalHeightReadout n h₇‖*price₀)*reserve<cb₀/2 ∧
      2*((‖criticalHeightReadout n h₇‖*price₀)*reserve)<db₀/2 ∧
      ∀ comparison velocity : ℕ→ℝ≥0,∀ chosen : PhysicalTransferBlocks atlas,
        ObservedQuarticBlockPrices chosen comparison velocity →
        ∀ (room : ℝ) (roomPos : 0<room),room≤reserve →
        ∀ (initial : ℕ→ℝ) (initialPos : ∀ j,0< initial j) (β : ℕ→ℝ),
          (∀ j,0≤β j) → (∀ j,2*β j≤blockExponent j/4096) →
        ∀ (F : M→Target) (scale : Installation.FiniteInstallationFamily.Scale) (amplitude : ℝ),0<amplitude → amplitude≤1 →
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial) (hα:=initialPos)
            (guard:=room) (hg:=roomPos) height₀ cb₀ db₀ F scale amplitude →
        ∀ (centers : «ι»→Model) (small : (scale:ℝ)≤1) (budget : ℕ→ℝ),
          (∀ j,0<budget j) → budget 0=initial 0 →
          let h := installedQuarticAmplitude atlas chosen initial room roomPos
          let seed₀ := installedQuarticAmplitude_spec atlas chosen initial initialPos room roomPos
          let cap₀ := finiteExitCap atlas chosen budget room roomPos
          QuarticReturnAvailable atlas centers scale small chosen.block g F
            ((scale:ℝ)*amplitude) β cap₀ room →
          FixedScaleQuarticResult atlas chosen.block g F centers scale small amplitude β cap₀
            room h seed₀.1 seed₀.2.1 := by
  obtain ⟨reserve,positive,chord,value,use⟩ :=
    endpoint (criticalHeightReadout n h₇) (half_pos positiveCb) (half_pos positiveDb)
  refine ⟨reserve,positive,chord,value,?_⟩
  intro comparison velocity chosen observed room roomPos fits initial initialPos β betaPos betaSmall
    F scale amplitude amplitudePos amplitudeOne installed centers small budget budgetPos sameZero h seed₀ cap₀ producer
  obtain ⟨smooth,closed,height,finite,entrances⟩ := installed
  obtain ⟨oldSmall,table,entered,elliptic,zero,low⟩ := entrances centers
  have standard : PhysicalIterationStandard atlas centers scale small chosen.block g F
      ((scale:ℝ)*amplitude) 0 (PhysicalIterationState.first h seed₀.1 seed₀.2.1) := entered.1
  have paid : h≤cap₀ 0 := by
    change h≤finiteExitCap atlas chosen budget room roomPos 0
    rw [finiteExitCap_congr_at atlas chosen budget initial room roomPos 0 sameZero]
    exact entered.2.2.2.1
  exact use comparison velocity chosen observed room roomPos fits budget β budgetPos betaPos betaSmall
    F smooth centers scale small amplitude amplitudePos amplitudeOne h seed₀.1 seed₀.2.1
    standard paid producer height

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
