import CriticalEmbedding.Endpoint.ReferenceWeightEndpoint
import CriticalEmbedding.Convergence.PhysicalAnalyticClass

/-!
# Ellipticity and comparison first arrays for the installed weight sequence

The prescribed metric and the buffered atlas choose the maximum admissible
amplitude. An absolute second/third native derivative budget then determines
the first-array bounds and the low radius, before the installation chooses
its terminal map or observation scale. Its actual slow remainder and stage
errors give the first standard class. Every later standard state and its
smoothed pair use that same terminal map, scale and prescribed metric.
-/

noncomputable section

open Set Manifold Bundle Filter Topology GlobalEmbedding.Offline
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1

universe u v

variable {n a : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {«ι» : Type v} [Fintype «ι»]

local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "MetricData" => Reference.Draft.Metric n M
local notation "State" => PhysicalIterationState (n := n) (M := M)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) immersedWeightFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

/-- The unsmoothed current physical map is elliptic below one common
threshold in its true state amplitude. The multiplier in the standard
class is exactly the multiplier in the asserted physical position. -/
def WeightMetricAllowance (g : MetricData) (A : BufferedScalarAtlas «ι» n M) (metricCap : ℝ) : Prop :=
  ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (Fstar : M → V) (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ r (p : State),
      PhysicalIterationStandard A c s hs b g Fstar ((s : ℝ)*μ) r p →
      p.amplitude ≤ metricCap → CurrentPhysicalEllipticity g (installedPosition Fstar p.position ((s : ℝ)*μ))

/-- The metric threshold precedes even the absolute derivative budget R.
The three comparison constants precede the installation, the block family
and the reference-weight prices. -/
theorem exists_prepaid_weight_geometry (g : MetricData) (A : BufferedScalarAtlas «ι» n M) :
    ∃ metricCap : ℝ, 0 < metricCap ∧ metricCap ≤ 1/2 ∧ WeightMetricAllowance g A metricCap ∧
      ∀ R : ℝ, ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
        UniformPhysicalComparisonLowJets g A R L α radius := by
  obtain ⟨_,cap,_,hcap,half,use⟩ := exists_standard_physical_ellipticity A g
  refine ⟨cap,hcap,half,?_,exists_prepaid_physicalComparison_low_jets g A⟩
  intro c s hs b Fstar μ hμ hμ1 r p standard small
  exact (use c s hs (b r) Fstar p.position μ p.amplitude p.width hμ p.positive standard.1).2 hμ1 small

/-- This minimum is taken for the entire original allowance sequence,
before the first amplitude and the installation path are formed. -/
def weightInitialAllowance (request : ℕ → ℝ) (metricCap : ℝ) (r : ℕ) : ℝ := min (request r) metricCap

theorem weightInitialAllowance_pos {request : ℕ → ℝ} {metricCap : ℝ}
    (requestPos : ∀ r, 0 < request r) (metricPos : 0 < metricCap) :
    ∀ r, 0 < weightInitialAllowance request metricCap r :=
  fun r ↦ lt_min (requestPos r) metricPos

private theorem finiteExitCap_le_weight_allowance (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) :
    finiteExitCap A B analytic ρ hρ r ≤ analytic r :=
  (finiteExitCap_le_uniform A B analytic ρ hρ r).trans (min_le_left _ _)

section Installation

variable [CompactSpace M] [T2Space M]
private theorem installed_prefix_smooth {A : BufferedScalarAtlas «ι» n M}
    {g : Reference.Draft.Metric n M} {raw : M → V} {grade : ℕ} {h allowance : ℝ}
    (T : QuarticInstallationPath A g raw grade h allowance) (hraw : ContMDiff IM IV ∞ raw) :
    ∀ j ≤ T.m, ContMDiff IM IV ∞ (T.F j) :=
  FiniteInstallationNativeSteps.smooth_prefix T.steps
    ((congrArg (fun f : M → V ↦ ContMDiff IM IV ∞ f) T.first).mpr hraw)

theorem QuarticInstallationPath.smooth_terminal {A : BufferedScalarAtlas «ι» n M}
    {g : Reference.Draft.Metric n M} {raw : M → V} {grade : ℕ} {h allowance : ℝ}
    (T : QuarticInstallationPath A g raw grade h allowance) (hraw : ContMDiff IM IV ∞ raw) :
    ContMDiff IM IV ∞ (T.F T.m) :=
  installed_prefix_smooth T hraw T.m le_rfl

/-- Reconstruct the first class directly from the paid path and the true
initial amplitude. The finite balance uses only the original metric and
the attained installation jets at the installation's own centers/scale.
No projection, height, or subsequent solver is an input to this entrance. -/
theorem QuarticInstallationPath.standard_entrance_of_jets
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {g : Reference.Draft.Metric n M}
    {raw : M → V} {initial : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ} {allowance : ℝ}
    (positive : ∀ r, 0 < initial r)
    (T : QuarticInstallationPath A g raw (B.block 0).grade (installedQuarticAmplitude A B initial ρ hρ) allowance)
    (hraw : ContMDiff IM IV ∞ raw) :
    let h := installedQuarticAmplitude A B initial ρ hρ
    let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
    BlockEntrance (PhysicalIterationStandard A T.c T.s T.scale_le_one B.block g (T.F T.m) ((T.s : ℝ)*T.μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A T.c T.s) 0 (finiteExitCap A B initial ρ hρ)
      ρ 0 (PhysicalIterationState.first h seed.1 seed.2.1) := by
  intro h seed
  let cap := finiteExitCap A B initial ρ hρ
  have capPos (r : ℕ) : 0 < cap r :=
    (finiteExitCap_spec A B T.c T.s T.scale_le_one initial positive ρ hρ r).1
  have measured := uniform_physicalBlockEntrance_of_installed_jets A B.block g cap ρ hρ capPos
    T.F T.debit T.slope T.m T.μ T.μ_pos T.slope_pos (installed_prefix_smooth T hraw) T.debit_smooth
    T.c T.s T.scale_le_one T.remainder T.stage
  exact ⟨measured.1,seed.1,seed.2.1,seed.2.2,measured.2.2.2.2⟩

/-- Refining future allowances leaves the first physical state and its
complete measured entrance valid at the already installed amplitude. -/
theorem QuarticInstallationPath.refined_standard_entrance
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {g : Reference.Draft.Metric n M}
    {raw : M → V} {initial : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ} {allowance : ℝ}
    (positive : ∀ r, 0 < initial r)
    (T : QuarticInstallationPath A g raw (B.block 0).grade (installedQuarticAmplitude A B initial ρ hρ) allowance)
    (hraw : ContMDiff IM IV ∞ raw) (analytic : ℕ → ℝ) (atZero : analytic 0 = initial 0) :
    let h := installedQuarticAmplitude A B initial ρ hρ
    let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
    installedQuarticAmplitude A B analytic ρ hρ = h ∧
      BlockEntrance (PhysicalIterationStandard A T.c T.s T.scale_le_one B.block g (T.F T.m) ((T.s : ℝ)*T.μ))
        PhysicalIterationState.amplitude (PhysicalIterationState.low A T.c T.s) 0 (finiteExitCap A B analytic ρ hρ)
        ρ 0 (PhysicalIterationState.first h seed.1 seed.2.1) := by
  intro h seed
  have old := T.standard_entrance_of_jets positive hraw
  refine ⟨installedQuarticAmplitude_initial_congr A B analytic initial ρ hρ atZero,
    old.1,old.2.1,old.2.2.1,?_,old.2.2.2.2⟩
  rw [finiteExitCap_congr_at A B analytic initial ρ hρ 0 atZero]
  exact old.2.2.2.1

/-- The installed reference itself inherits the unsmoothed half-relative
metric and injective manifold differential. At grade zero the physical
displacement is literally zero and the standard tensor belongs to F m. -/
theorem QuarticInstallationPath.elliptic_terminal_of_jets
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {g : Reference.Draft.Metric n M}
    {raw : M → V} {initial : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ} {allowance metricCap : ℝ}
    (metric : WeightMetricAllowance g A metricCap) (positive : ∀ r, 0 < initial r)
    (capped : initial 0 ≤ metricCap)
    (T : QuarticInstallationPath A g raw (B.block 0).grade (installedQuarticAmplitude A B initial ρ hρ) allowance)
    (hraw : ContMDiff IM IV ∞ raw) : CurrentPhysicalEllipticity g (T.F T.m) := by
  let h := installedQuarticAmplitude A B initial ρ hρ
  have seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  let p : State := PhysicalIterationState.first h seed.1 seed.2.1
  have start := T.standard_entrance_of_jets positive hraw
  have small : p.amplitude ≤ metricCap :=
    seed.2.2.trans ((finiteExitCap_le_weight_allowance A B initial ρ hρ 0).trans capped)
  have initialMetric := metric T.c T.s T.scale_le_one B.block (T.F T.m) T.μ T.μ_pos T.μ_le_one
    0 p start.1 small
  have same : installedPosition (T.F T.m) p.position ((T.s : ℝ)*T.μ) = T.F T.m := by
    funext x
    simp [p,PhysicalIterationState.first,installedPosition]
  rwa [same] at initialMetric

end Installation

/-- The actual unsmoothed current map and the smoothed comparison have
different displacements. Both below are calculated from this single
state and the original transfer demand at multiplier s μ. -/
structure IncomingImmersedWeightJets (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (c : «ι» → X) (s : {r : ℝ // 0 < r}) (Fstar : M → V) (g : MetricData)
    (μ L α : ℝ) (r : ℕ) (p : State) : Prop where
  current : CurrentPhysicalEllipticity g (installedPosition Fstar p.position ((s : ℝ)*μ))
  comparison :
    let width := p.width*p.amplitude^(B.block r).ε
    let σ := (s : ℝ)*μ
    let demand := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    PhysicalComparisonLowJets A c s (B.block r).grade width μ L α Fstar p.position demand

/-- The same source and state can be tested after any permitted shrink of
the analytic allowance. A bound on the endpoint cap suffices separately
for its unsmoothed ellipticity and its physical smoothing buffer. -/
theorem incoming_immersed_weight_jets_of_state {g : MetricData} {A : BufferedScalarAtlas «ι» n M}
    {metricCap R L α radius : ℝ} (metric : WeightMetricAllowance g A metricCap)
    (guard : UniformPhysicalComparisonLowJets g A R L α radius) (B : PhysicalTransferBlocks A)
    (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (Fstar : M → V) (smooth : ContMDiff IM IV ∞ Fstar) (ref : CurrentPhysicalEllipticity g Fstar)
    (source : NativeReferenceSecondThird A c s R Fstar) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (within : ρ ≤ radius) (r : ℕ) (p : State)
    (standard : PhysicalIterationStandard A c s hs B.block g Fstar ((s : ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap A B analytic ρ hρ r)
    (small : finiteExitCap A B analytic ρ hρ r ≤ metricCap) (low : ‖p.low A c s‖ ≤ ρ) :
    IncomingImmersedWeightJets A B c s Fstar g μ L α r p :=
  ⟨metric c s hs B.block Fstar μ hμ hμ1 r p standard (entry.trans small),
   guard.at_state Fstar smooth ref.relative c s hs source B.block analytic ρ hρ within r p μ hμ hμ1
     (entry.trans (finiteExitCap_le_uniform A B analytic ρ hρ r)) low⟩

/-- Expose the same comparison in physical base coordinates, making the
manifold map, normalized original demand and occupied native width explicit.
The norm is on the genuine derivative array at orders zero through two. -/
theorem IncomingImmersedWeightJets.physical_arrays {A : BufferedScalarAtlas «ι» n M}
    {B : PhysicalTransferBlocks A} {c : «ι» → X} {s : {r : ℝ // 0 < r}} {g : MetricData} {Fstar : M → V}
    {μ L α : ℝ} {r : ℕ} {p : State} (jets : IncomingImmersedWeightJets A B c s Fstar g μ L α r p) :
    let width := p.width*p.amplitude^(B.block r).ε
    let σ := (s : ℝ)*μ
    let demand := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    let pair := smoothedCorrectionPair (B.block r).grade ((s : ℝ)*width) A.part A.chart A.cutoff p.position demand
    let Fbar := installedPosition Fstar pair.1 σ
    (∀ x, Function.Injective (mfderiv IM IV (installedPosition Fstar p.position σ) x)) ∧
      ContMDiff IM IV ∞ Fbar ∧ (∀ x, Function.Injective (mfderiv IM IV Fbar x)) ∧
      ∀ i, ∀ z ∈ A.observationSet c s i,
        let f := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
        fderiv ℝ f z ∈ Installation.FirstJetClass.firstJets L α ∧
          ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fderiv ℝ f) z‖ ≤ L := by
  intro width σ demand pair Fbar
  exact ⟨jets.current.immersion,jets.comparison.comparisonSmooth,jets.comparison.comparisonImmersion,
    fun i z hz ↦ ⟨jets.comparison.comparisonFirst i z hz,jets.comparison.array i z hz⟩⟩

section Preparation

variable [CompactSpace M] [T2Space M]

/-- A reader for every admissible incoming state of one particular refined
schedule. Both recorded and still unfinished prefixes can use the reader:
no successor is required to construct either current or comparison jets. -/
def InstalledWeightJetReader (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (g : MetricData)
    (Fstar : M → V) (μ L α : ℝ) (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) : Prop :=
  ∀ r (p : State), PhysicalIterationStandard A c s hs B.block g Fstar ((s : ℝ)*μ) r p →
    p.amplitude ≤ finiteExitCap A B analytic ρ hρ r → ‖p.low A c s‖ ≤ ρ →
    IncomingImmersedWeightJets A B c s Fstar g μ L α r p

theorem QuarticInstallationPath.weight_jet_reader
    {g : Reference.Draft.Metric n M} {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {raw : M → V} {initial : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ} {allowance metricCap R L α guardRadius : ℝ}
    (metric : WeightMetricAllowance g A metricCap) (guard : UniformPhysicalComparisonLowJets g A R L α guardRadius)
    (within : ρ ≤ guardRadius) (capped : ∀ r, initial r ≤ metricCap)
    (T : QuarticInstallationPath A g raw (B.block 0).grade (installedQuarticAmplitude A B initial ρ hρ) allowance)
    (positive : ∀ r, 0 < initial r) (hraw : ContMDiff IM IV ∞ raw)
    (source : NativeReferenceSecondThird A T.c T.s R (T.F T.m))
    (analytic : ℕ → ℝ) (smaller : ∀ r, analytic r ≤ initial r) :
    InstalledWeightJetReader A B T.c T.s T.scale_le_one g (T.F T.m) T.μ L α analytic ρ hρ := by
  have ref := T.elliptic_terminal_of_jets metric positive (capped 0) hraw
  intro r p standard entry low
  exact incoming_immersed_weight_jets_of_state metric guard B T.c T.s T.scale_le_one (T.F T.m)
    (T.smooth_terminal hraw) ref source T.μ T.μ_pos T.μ_le_one analytic ρ hρ within r p standard entry
    ((finiteExitCap_le_weight_allowance A B analytic ρ hρ r).trans ((smaller r).trans (capped r))) low

/-- Access the very states on which the recorded displacements are charged.
The raw finite edge already includes its entry amplitude and low norm. -/
theorem InstalledWeightJetReader.on_run
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {g : Reference.Draft.Metric n M}
    {β : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ} {c : «ι» → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {Fstar : M → V} {μ L α : ℝ} {analytic : ℕ → ℝ} {start : State}
    (reader : InstalledWeightJetReader A B c s hs g Fstar μ L α analytic ρ hρ)
    (H : AttainedLocalRun (finiteExitSystem A c s hs B.block g Fstar ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ) (finiteExitCap A B analytic ρ hρ) ρ start) :
    ∀ j, IncomingImmersedWeightJets A B c s Fstar g μ L α (stageIndex H.entry j) (H.state j) := by
  intro j
  have op : PhysicalFiniteStep A c s hs B.block g Fstar ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ (stageIndex H.entry j) (H.state j) (H.state (j+1)) :=
    H.edge j
  exact reader _ _ op.input op.entry op.low.le

/-- The finite mode solver gets the immersed current and comparison maps
together with the measured reference coefficients. Its domain is the same
reachable physical prefix as the four successive component solves. -/
def ImmersedWeightComponentSupply (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (g : MetricData) (Fstar : M → V)
    (μ L α : ℝ) (K Vfee : ℕ → Fin 4 → ℝ≥0) (β analytic : ℕ → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) (start : State) (low first : «ι» → ℕ → ℝ) : Prop :=
  let σ := (s : ℝ)*μ
  let cap := finiteExitCap A B analytic ρ hρ
  let «D» := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
  let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K Vfee β
  ∀ r p, «D».Reached record start r p → «D».standard r p → p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
    IncomingReferenceRows A B.block c s Fstar low first r p →
    IncomingImmersedWeightJets A B c s Fstar g μ L α r p →
    ∃ selected, PhysicalQuarticComponentSolves A c s hs B.block g Fstar σ r (β r) p (K r) (Vfee r) selected

private theorem immersed_supply_of_reader
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {g : Reference.Draft.Metric n M}
    {K Vfee : ℕ → Fin 4 → ℝ≥0} {β : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ}
    {c : «ι» → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {Fstar : M → V} {μ L α : ℝ} {analytic : ℕ → ℝ} {start : State} {low first : «ι» → ℕ → ℝ}
    (reader : InstalledWeightJetReader A B c s hs g Fstar μ L α analytic ρ hρ)
    (solve : ImmersedWeightComponentSupply A B c s hs g Fstar μ L α K Vfee β analytic ρ hρ
      start low first) :
    ReferenceWeightComponentSupply A B c s hs g Fstar ((s : ℝ)*μ) K Vfee β analytic ρ hρ
      start low first :=
  fun r p chain standard entry lowNorm incoming ↦
    solve r p chain standard entry lowNorm incoming (reader r p standard entry lowNorm.le)

/-- Use the reference preparation's own analytical tail and executed
install, passing the geometric guard to the finite solver before it
produces its four weights. The returned series, per-edge prices and
comparison jets refer to one and the same attained state sequence. -/
theorem _root_.CriticalEmbedding.Endpoint.ReferenceWeightPreparation.immersed_run
    {g auxiliary : Reference.Draft.Metric n M} {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {P : V →L[ℝ] E a} {raw : M → V} {cb db : ℝ} {K Vfee : ℕ → Fin 4 → ℝ≥0}
    {initial β : ℕ → ℝ} {positive : ∀ r, 0 < initial r} {ρ : ℝ} {hρ : 0 < ρ} {allowance : ℝ}
    {T : QuarticInstallationPath A g raw (B.block 0).grade (installedQuarticAmplitude A B initial ρ hρ) allowance}
    {metricCap R L α guardRadius : ℝ}
    (prepared : ReferenceWeightPreparation g auxiliary A B P raw cb db K Vfee initial β positive ρ hρ allowance T)
    (metric : WeightMetricAllowance g A metricCap) (guard : UniformPhysicalComparisonLowJets g A R L α guardRadius)
    (within : ρ ≤ guardRadius) (capped : ∀ r, initial r ≤ metricCap) (hraw : ContMDiff IM IV ∞ raw)
    (source : NativeReferenceSecondThird A T.c T.s R (T.F T.m))
    (produce : let h := installedQuarticAmplitude A B initial ρ hρ
      let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
      ∀ analytic : ℕ → ℝ, (∀ r, 0 < analytic r) → analytic 0 = initial 0 → (∀ r, analytic r ≤ initial r) →
        EndpointReferenceTable A B T.c T.s (T.F T.m) analytic ρ hρ →
        ∀ C : ℝ, 0 ≤ C → InstalledReferenceRows A B.block T.c T.s (T.F T.m) h (fun _ _ ↦ C) (fun _ _ ↦ C) →
        ∃ low first : «ι» → ℕ → ℝ, InstalledReferenceRows A B.block T.c T.s (T.F T.m) h low first ∧
          ImmersedWeightComponentSupply A B T.c T.s T.scale_le_one g (T.F T.m) T.μ L α K Vfee β analytic ρ hρ
            (PhysicalIterationState.first h seed.1 seed.2.1) low first) :
    let h := installedQuarticAmplitude A B initial ρ hρ
    let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
    let σ := (T.s : ℝ)*T.μ
    CurrentPhysicalEllipticity g (T.F T.m) ∧
    ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r) ∧ analytic 0 = initial 0 ∧ (∀ r, analytic r ≤ initial r) ∧
      installedQuarticAmplitude A B analytic ρ hρ = h ∧
      ∃ I : FiniteInstallationTo auxiliary (P ∘ T.F 0) P (T.F T.m) (cb/2) (db/4),
        I.K = T.m ∧ I.F = T.F ∧ I.U = (fun j ↦ T.F (j+1) - T.F j) ∧
        let cap := finiteExitCap A B analytic ρ hρ
        let «D» := finiteExitSystem A T.c T.s T.scale_le_one B.block g (T.F T.m) σ β cap ρ
        ∃ (low first : «ι» → ℕ → ℝ) (H : AttainedLocalRun «D» cap ρ (PhysicalIterationState.first h seed.1 seed.2.1))
          (W : ℕ → Fin 4 → QuarticWeight n M),
          (∀ j, let r := stageIndex H.entry j
            IncomingImmersedWeightJets A B T.c T.s (T.F T.m) g T.μ L α r (H.state j) ∧
            IncomingReferenceRows A B.block T.c T.s (T.F T.m) low first r (H.state j) ∧
            PricedQuarticWeights A T.c T.s T.scale_le_one B.block g (T.F T.m) σ r (β r)
              (H.state j) (K r) (Vfee r) (W j)) ∧
          (∀ j, (H.state j).move (H.state (j+1)) =
            (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (H.state j).amplitude)) ∧
          PrescribedMetricWitness g (fun x ↦ T.F T.m x + ∑' j, σ •
            (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (H.state j).amplitude) x) := by
  intro h seed σ
  obtain ⟨analytic,pos,atZero,small,same,table,⟨C,hC,measured⟩,I,stages,maps,moves,use⟩ := prepared
  have reader : InstalledWeightJetReader A B T.c T.s T.scale_le_one g (T.F T.m)
      T.μ L α analytic ρ hρ :=
    QuarticInstallationPath.weight_jet_reader metric guard within capped T positive hraw source analytic small
  obtain ⟨low,first,rows,solve⟩ := produce analytic pos atZero small table C hC measured
  have result : RecordedWeightResult A T.c T.s T.scale_le_one B.block g (T.F T.m)
      K Vfee β (finiteExitCap A B analytic ρ hρ) ρ T.μ h seed.1 seed.2.1 :=
    use low first rows (immersed_supply_of_reader reader solve)
  obtain ⟨H,W,fees,move,witness⟩ := RecordedWeightResult.packetSeries A T.c T.s T.scale_le_one B.block g
    (T.F T.m) result
  exact ⟨T.elliptic_terminal_of_jets metric positive (capped 0) hraw,analytic,pos,atZero,small,same,
    I,stages,maps,moves,low,first,H,W,fun j ↦ ⟨reader.on_run H j,table.full_on_weight_run rows H j,fees j⟩,
    move,witness⟩

end Preparation

section Endpoint

variable [CompactSpace M] [T2Space M]

/-- Reserve the true low radius together with the projected height budget.
Choose the full sequence of metric-capped initial allowances before the
initial amplitude, terminal scale, observed jets or installed map. -/
def ImmersedWeightEndpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (metricCap R L α guardRadius price : ℝ) (metricPos : 0 < metricCap) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  ∀ {a : ℕ} (P : V →L[ℝ] E a) (raw : M → V), ContMDiff IM IV ∞ raw →
    ∀ cb db : ℝ, Reference.Draft.heightMargins (P ∘ raw) (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
    ∃ reserve : ℝ, 0 < reserve ∧ reserve ≤ guardRadius ∧ (‖P‖*price)*reserve < cb/2 ∧
      2*((‖P‖*price)*reserve) < db/2 ∧ ∀ K Vfee : ℕ → Fin 4 → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
      QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade
        (blockExponent (r+1))) (K r) (Vfee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve → ∀ (request β : ℕ → ℝ) (requestPos : ∀ r, 0 < request r),
        (∀ r, 0 ≤ β r) → (∀ r, 2*β r ≤ blockExponent r/4096) →
        let initial := weightInitialAllowance request metricCap
        let positive := weightInitialAllowance_pos requestPos metricPos
        let h := installedQuarticAmplitude A B initial ρ hρ
        ∃ allowance : ℝ, 0 < allowance ∧ ∀ T : QuarticInstallationPath A g raw (B.block 0).grade h allowance,
          ReferenceWeightPreparation g auxiliary A B P raw cb db K Vfee initial β positive ρ hρ allowance T ∧
          CurrentPhysicalEllipticity g (T.F T.m) ∧
          (NativeReferenceSecondThird A T.c T.s R (T.F T.m) → ∀ analytic : ℕ → ℝ,
            (∀ r, analytic r ≤ initial r) →
            InstalledWeightJetReader A B T.c T.s T.scale_le_one g (T.F T.m) T.μ L α analytic ρ hρ)

private theorem immersed_weight_at_path
    {g auxiliary : Reference.Draft.Metric n M} {A : BufferedScalarAtlas «ι» n M}
    {B : PhysicalTransferBlocks A} {P : V →L[ℝ] E a} {raw : M → V} {cb db : ℝ}
    {K Vfee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {positive : ∀ r, 0 < initial r}
    {ρ : ℝ} {hρ : 0 < ρ} {allowance cap R L α radius : ℝ}
    (T : QuarticInstallationPath A g raw (B.block 0).grade (installedQuarticAmplitude A B initial ρ hρ) allowance)
    (prepared : ReferenceWeightPreparation g auxiliary A B P raw cb db K Vfee initial β positive ρ hρ allowance T)
    (smooth : ContMDiff IM IV ∞ raw) (metric : WeightMetricAllowance g A cap)
    (guard : UniformPhysicalComparisonLowJets g A R L α radius)
    (within : ρ ≤ radius) (capped : ∀ r, initial r ≤ cap) :
    ReferenceWeightPreparation g auxiliary A B P raw cb db K Vfee initial β positive ρ hρ allowance T ∧
    CurrentPhysicalEllipticity g (T.F T.m) ∧
    (NativeReferenceSecondThird A T.c T.s R (T.F T.m) → ∀ analytic : ℕ → ℝ,
      (∀ r, analytic r ≤ initial r) →
      InstalledWeightJetReader A B T.c T.s T.scale_le_one g (T.F T.m) T.μ L α analytic ρ hρ) :=
  ⟨prepared, QuarticInstallationPath.elliptic_terminal_of_jets metric positive (capped 0) T smooth,
    QuarticInstallationPath.weight_jet_reader metric guard within capped T positive smooth⟩

private theorem immersed_weight_at_block
    {g auxiliary : Reference.Draft.Metric n M} {A : BufferedScalarAtlas «ι» n M}
    {B : PhysicalTransferBlocks A} {P : V →L[ℝ] E a} {raw : M → V} {cb db : ℝ}
    {K Vfee : ℕ → Fin 4 → ℝ≥0} {reserve cap R L α radius : ℝ} (hcap : 0 < cap)
    (smooth : ContMDiff IM IV ∞ raw) (metric : WeightMetricAllowance g A cap)
    (guard : UniformPhysicalComparisonLowJets g A R L α radius)
    (buy : ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve → ∀ (initial β : ℕ → ℝ)
      (positive : ∀ r, 0 < initial r), (∀ r, 0 ≤ β r) → (∀ r, 2*β r ≤ blockExponent r/4096) →
      ∃ allowance : ℝ, 0 < allowance ∧ ∀ T : QuarticInstallationPath A g raw (B.block 0).grade
        (installedQuarticAmplitude A B initial ρ hρ) allowance,
        ReferenceWeightPreparation g auxiliary A B P raw cb db K Vfee initial β positive ρ hρ allowance T) :
    ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ min reserve radius → ∀ (request β : ℕ → ℝ)
      (requestPos : ∀ r, 0 < request r), (∀ r, 0 ≤ β r) → (∀ r, 2*β r ≤ blockExponent r/4096) →
      let initial := weightInitialAllowance request cap
      let positive := weightInitialAllowance_pos requestPos hcap
      let h := installedQuarticAmplitude A B initial ρ hρ
      ∃ allowance : ℝ, 0 < allowance ∧ ∀ T : QuarticInstallationPath A g raw (B.block 0).grade h allowance,
        ReferenceWeightPreparation g auxiliary A B P raw cb db K Vfee initial β positive ρ hρ allowance T ∧
        CurrentPhysicalEllipticity g (T.F T.m) ∧
        (NativeReferenceSecondThird A T.c T.s R (T.F T.m) → ∀ analytic : ℕ → ℝ,
          (∀ r, analytic r ≤ initial r) →
          InstalledWeightJetReader A B T.c T.s T.scale_le_one g (T.F T.m) T.μ L α analytic ρ hρ) := by
  intro ρ hρ hreserve request β requestPos hβ₀ hβ initial positive h
  obtain ⟨allowance,ha,path⟩ :=
    buy ρ hρ (hreserve.trans (min_le_left _ _)) initial β positive hβ₀ hβ
  exact ⟨allowance,ha,fun T ↦ immersed_weight_at_path T (path T) smooth metric guard
    (hreserve.trans (min_le_right _ _)) (fun r ↦ min_le_right (request r) cap)⟩

private theorem enorm_eq_of_enorm_eq {α : Type*} {e₁ e₂ : ENorm α}
    (h : ∀ v, e₁.enorm v = e₂.enorm v) : e₁ = e₂ := by
  cases e₁
  cases e₂
  congr
  exact funext h

private theorem immersed_weight_from_paid_geometry (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (cap R L α radius price : ℝ) (hcap : 0 < cap) (hrad : 0 < radius) (hprice : 0 < price)
    (metric : WeightMetricAllowance g A cap) (guard : UniformPhysicalComparisonLowJets g A R L α radius)
    (endpoint : ReferenceWeightEndpoint g auxiliary A price) :
    ImmersedWeightEndpoint g auxiliary A cap R L α radius price hcap := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro a P raw hs cb db height
  obtain ⟨reserve,hr,chord,value,family⟩ := endpoint P raw hs cb db (by
    convert height using 1
    funext x y
    apply congrArg ENNReal.toReal
    apply congr_fun
    apply congr_fun
    refine congrArg _ (funext fun z => ?_)
    refine enorm_eq_of_enorm_eq fun v => ?_
    set_option pp.explicit true in
    have hnn : (‖v‖₊ : ENNReal) = (‖v‖₊ : ENNReal) := by
      congr 1
      ext
      simp only [coe_nnnorm]
    exact hnn)
  have cost : 0 ≤ ‖P‖*price := mul_nonneg (norm_nonneg _) hprice.le
  have shrink : (‖P‖*price)*min reserve radius ≤ (‖P‖*price)*reserve :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) cost
  refine ⟨min reserve radius,lt_min hr hrad,min_le_right _ _,shrink.trans_lt chord,
    (mul_le_mul_of_nonneg_left shrink (by norm_num : (0 : ℝ) ≤ 2)).trans_lt value,?_⟩
  intro K Vfee
  obtain ⟨B,prices,use⟩ := family K Vfee
  exact ⟨B,prices,immersed_weight_at_block (B := B) (P := P) (K := K) (Vfee := Vfee)
    hcap hs metric guard use⟩

theorem exists_immersed_weight_endpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ metricCap : ℝ, ∃ metricPos : 0 < metricCap, metricCap ≤ 1/2 ∧ WeightMetricAllowance g A metricCap ∧
      ∀ R : ℝ, ∃ L α guardRadius price : ℝ, 0 < L ∧ 0 < α ∧ 0 < guardRadius ∧ guardRadius ≤ 1 ∧
        0 < price ∧ UniformPhysicalComparisonLowJets g A R L α guardRadius ∧
        ImmersedWeightEndpoint g auxiliary A metricCap R L α guardRadius price metricPos := by
  obtain ⟨cap,hcap,half,metric,quote⟩ := exists_prepaid_weight_geometry g A
  refine ⟨cap,hcap,half,metric,?_⟩
  intro R
  obtain ⟨L,α,radius,hL,hα,hrad,h1,guard⟩ := quote R
  obtain ⟨price,hprice,endpoint⟩ := exists_reference_weight_endpoint g auxiliary A hA
  exact ⟨L,α,radius,price,hL,hα,hrad,h1,hprice,guard,
    immersed_weight_from_paid_geometry g auxiliary A cap R L α radius price hcap hrad hprice metric guard endpoint⟩

end Endpoint

section AnalyticTail

variable [CompactSpace M] [T2Space M]

/-- For an admitted state the original power recurrence bounds its
amplitude by the installed seed, including later repetitions of grade zero.
This bound reconciles the coefficient producer's block-zero threshold h₀
with the endpoint's unchanged block-zero allowance. -/
theorem attained_weight_amplitude_le_initial {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1} {B : PhysicalTransferBlocks A}
    {g : MetricData} {Fstar : M → V} {σ ρ h : ℝ} {hp : 0 < h} {hsmall : h < 1}
    {β cap : ℕ → ℝ} (H : AttainedLocalRun (finiteExitSystem A c s hs B.block g Fstar σ β cap ρ)
      cap ρ (PhysicalIterationState.first h hp hsmall)) (j : ℕ) :
    (H.state j).amplitude ≤ h := by
  have amp := amplitude_closed_form (fun i ↦ (H.state i).amplitude) (H.state 0).positive H.next j
  rw [H.initial] at amp
  change (H.state j).amplitude = h ^ ((65/32 : ℝ)^j) at amp
  rw [amp]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hsmall.le
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 65/32) : 1 ≤ (65/32 : ℝ)^j)

/-- The original entrance requirements, the subsequent reference row caps
and the full physical low/high coefficient class at any admissible state.
The high source table is the actual half-sized grade-zero table of the
installation at h₀; R controls its two *unweighted* positive rows. -/
theorem exists_analytic_tail_for_installed_weights (g : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) (R : ℝ) :
    ∃ L α guardRadius : ℝ, 0 < L ∧ 0 < α ∧ 0 < guardRadius ∧ guardRadius ≤ 1 ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ guardRadius → ∀ B : PhysicalTransferBlocks A,
      ∃ firstCap : ℝ, 0 < firstCap ∧ ∀ (request : ℕ → ℝ) (requestPos : ∀ r, 0 < request r),
      let initial := weightInitialAllowance request firstCap
      let h := installedQuarticAmplitude A B initial ρ hρ
      (∀ r, (B.block r).grade ≤ (B.block (r+1)).grade) →
      ∀ (raw : M → V) (hraw : ContMDiff IM IV ∞ raw) (allowance : ℝ)
        (T : QuarticInstallationPath A g raw (B.block 0).grade h allowance),
      (∀ r i z, z ∈ A.observationSet T.c T.s i → ExitObservation
        (TransferAtlas.ofBufferedScalarAtlas A T.c T.s T.scale_le_one) (B.block r)
        (B.block (r+1)).grade (A.nativeCharts T.c T.s i) z) →
      NativeReferenceSecondThird A T.c T.s R (T.F T.m) →
      (∀ i j, 2 ≤ j → j ≤ (B.block 1).grade → ∀ z ∈ A.observationSet T.c T.s i,
        (h^(B.block 0).ε)^(j-1) *
          ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A T.c T.s (T.F T.m) i)) z‖ ≤ 1/2) →
      CurrentPhysicalEllipticity g (T.F T.m) ∧ ∃ analytic : ℕ → ℝ,
        (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧ analytic 0 = initial 0 ∧
        installedQuarticAmplitude A B analytic ρ hρ = h ∧
        EndpointReferenceTable A B T.c T.s (T.F T.m) analytic ρ hρ ∧
        ∀ r (p : State), PhysicalIterationStandard A T.c T.s T.scale_le_one B.block g
          (T.F T.m) ((T.s : ℝ)*T.μ) r p →
          p.amplitude ≤ h → p.amplitude ≤ finiteExitCap A B analytic ρ hρ r → ‖p.low A T.c T.s‖ ≤ ρ →
          PhysicalAnalyticState A T.c T.s B.block g (T.F T.m) T.μ L α ρ r p := by
  obtain ⟨L,α,radius,hL,hα,hr,h1,quote⟩ := exists_prepaid_physicalAnalyticClass A hA g R
  refine ⟨L,α,radius,hL,hα,hr,h1,?_⟩
  intro ρ hρ within B
  obtain ⟨firstCap,hf,applyClass⟩ := quote ρ hρ within (B.block 0) (B.block 1).grade
  refine ⟨firstCap,hf,?_⟩
  intro request requestPos initial h grade raw hraw allowance T observe source half
  let original := finiteExitCap A B initial ρ hρ
  have hi : ∀ r, 0 < initial r := weightInitialAllowance_pos requestPos hf
  have originalPos (r) : 0 < original r := (finiteExitCap_spec A B T.c T.s T.scale_le_one initial hi ρ hρ r).1
  have originalZero : original 0 ≤ firstCap :=
    (finiteExitCap_le_weight_allowance A B initial ρ hρ 0).trans (min_le_right _ _)
  have start := T.standard_entrance_of_jets hi hraw
  have smooth := T.smooth_terminal hraw
  have chosen := applyClass original originalPos originalZero B.block rfl rfl grade T.c T.s T.scale_le_one
    observe (T.F T.m) smooth source T.μ T.μ_pos T.μ_le_one
  have policy := physicalInitialAmplitude_spec A B.block original ρ hρ originalPos
  obtain ⟨metric,sourceCap,sourcePay,_,sourceZero,_,_,sourceClass⟩ := chosen
    ⟨⟨start.1,start.2.1,start.2.2.1,policy.2.2,start.2.2.2.2⟩,by
      intro amp u ha small hu hu1 i j hj hj' z hz
      have width : u*amp^(B.block 0).ε ≤ h^(B.block 0).ε :=
        (mul_le_of_le_one_left (Real.rpow_nonneg ha.le _) hu1).trans
          (Real.rpow_le_rpow ha.le small (B.block 0).ε_pos.le)
      have power := pow_le_pow_left₀ (mul_nonneg hu.le (Real.rpow_nonneg ha.le _)) width (j-1)
      exact (mul_le_mul_of_nonneg_right power (norm_nonneg _)).trans (half i j hj hj' z hz)⟩
  obtain ⟨refCap,refPos,refZero,refPay,_,refTable⟩ :=
    exists_refined_endpoint_reference_tail A B T.c T.s (T.F T.m) smooth initial hi ρ hρ
  let joint := fun r : ℕ ↦ if r = 0 then refCap r else min (refCap r) (sourceCap r)
  have atZero : joint 0 = initial 0 := by simpa [joint] using refZero
  have toRef (r) : joint r ≤ refCap r := by
    by_cases hr : r = 0 <;> simp [joint,hr]
  have sourcePos (r : ℕ) : 0 < sourceCap r := (sourcePay r).1
  refine ⟨metric,joint,fun r ↦ ⟨?_,(toRef r).trans (refPay r)⟩,atZero,
    installedQuarticAmplitude_initial_congr A B joint initial ρ hρ atZero,?_,?_⟩
  · by_cases hz : r = 0
    · simpa [joint,hz] using refPos 0
    · simpa [joint,hz] using lt_min (refPos r) (sourcePos r)
  · intro r amp width ha entry hw hw1 i j hj grade z hz
    exact refTable r amp width ha (entry.trans (finiteExitCap_mono A B joint refCap ρ hρ toRef (r+1)))
      hw hw1 i j hj grade z hz
  · intro r p std small paid low
    apply sourceClass r p std _ low
    by_cases hz : r = 0
    · subst r
      rw [sourceZero]
      exact small
    · have lower : joint r ≤ sourceCap r := by simpa [joint,hz] using min_le_right (refCap r) (sourceCap r)
      exact paid.trans ((finiteExitCap_le_uniform A B joint ρ hρ r).trans (min_le_min lower le_rfl))

/-- Read B's native high and low tables on the same H.state j at its
actual stage, even when a block repeats. The coefficient cap has already
been intersected with the reference cap by the previous theorem. -/
theorem attained_weight_physical_analytic_state {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {c : «ι» → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1} {g : MetricData} {Fstar : M → V}
    {μ L α ρ h : ℝ} {hp : 0 < h} {hsmall : h < 1} {hρ : 0 < ρ} {analytic β : ℕ → ℝ}
    (classAt : ∀ r (p : State), PhysicalIterationStandard A c s hs B.block g Fstar ((s : ℝ)*μ) r p →
      p.amplitude ≤ h → p.amplitude ≤ finiteExitCap A B analytic ρ hρ r → ‖p.low A c s‖ ≤ ρ →
      PhysicalAnalyticState A c s B.block g Fstar μ L α ρ r p)
    (H : AttainedLocalRun (finiteExitSystem A c s hs B.block g Fstar ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ) (finiteExitCap A B analytic ρ hρ) ρ
      (PhysicalIterationState.first h hp hsmall)) (j : ℕ) :
    PhysicalAnalyticState A c s B.block g Fstar μ L α ρ (stageIndex H.entry j) (H.state j) := by
  have op : PhysicalFiniteStep A c s hs B.block g Fstar ((s : ℝ)*μ) β (finiteExitCap A B analytic ρ hρ)
      ρ (stageIndex H.entry j) (H.state j) (H.state (j+1)) := H.edge j
  exact classAt _ _ op.input (attained_weight_amplitude_le_initial H j) op.entry op.low.le

/-- Before the next weight has been selected, the already attained
prefix fixes its true amplitude. Thus the common cap also supplies the
low and high coefficient estimates at the solve's input. Both the
array and the normalized original tensor below use one native pair. -/
theorem reachable_weight_native_tables {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {c : «ι» → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1} {g : MetricData} {Fstar : M → V}
    {μ L α ρ h : ℝ} {hp : 0 < h} {hsmall : h < 1} {hρ : 0 < ρ} {analytic β : ℕ → ℝ}
    {record : ℕ → State → State → Prop} {r : ℕ} {p : State}
    (classAt : ∀ r (p : State), PhysicalIterationStandard A c s hs B.block g Fstar ((s : ℝ)*μ) r p →
      p.amplitude ≤ h → p.amplitude ≤ finiteExitCap A B analytic ρ hρ r → ‖p.low A c s‖ ≤ ρ →
      PhysicalAnalyticState A c s B.block g Fstar μ L α ρ r p)
    (chain : (finiteExitSystem A c s hs B.block g Fstar ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ).Reached record (PhysicalIterationState.first h hp hsmall) r p)
    (std : PhysicalIterationStandard A c s hs B.block g Fstar ((s : ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap A B analytic ρ hρ r) (low : ‖p.low A c s‖ ≤ ρ) :
    let width := p.width*p.amplitude^(B.block r).ε
    let σ := (s : ℝ)*μ
    let «D» := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let pair := smoothedCorrectionPair (B.block r).grade width G.part G.chart G.cutoff p.position «D»
    let Fbar := installedPosition Fstar pair.1 σ
    CurrentPhysicalEllipticity g (installedPosition Fstar p.position σ) ∧
      ContMDiff IM IV ∞ Fbar ∧ (∀ x, Function.Injective (mfderiv IM IV Fbar x)) ∧
      ∀ i z, z ∈ A.observationSet c s i →
        let J := fderiv ℝ (nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s)
        J z ∈ Installation.FirstJetClass.firstJets L α ∧
        (∀ j ≤ 2, ‖iteratedFDeriv ℝ j J z‖ ≤ L) ∧
        (∀ j : ℕ, 2 ≤ j → j ≤ (B.block (r+1)).grade → width^(j-1)*‖iteratedFDeriv ℝ j J z‖ ≤ 1) ∧
        ∀ k ≤ (B.block (r+1)).grade, width^k*‖iteratedFDeriv ℝ k
          (fun y ↦ chartComparisonDemand p.amplitude (G.chart i) pair.2 y) z‖ ≤
          p.amplitude*exitGainPrice (n := n) (B.block r) (B.block (r+1)).grade ρ := by
  let «D» := finiteExitSystem A c s hs B.block g Fstar ((s : ℝ)*μ) β (finiteExitCap A B analytic ρ hρ) ρ
  obtain ⟨j,_,power⟩ := LocalCorrectionSystem.Reached.amplitude_power
    (start := PhysicalIterationState.first h hp hsmall) hp.le
    (fun r p q op ↦ (show PhysicalFiniteStep A c s hs B.block g Fstar ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ r p q from op).amplitude) chain
  change p.amplitude = h^((65/32 : ℝ)^j) at power
  have amp : p.amplitude ≤ h := by
    rw [power]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hsmall.le
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 65/32) : 1 ≤ (65/32 : ℝ)^j)
  have data := classAt r p std amp entry low
  exact ⟨data.1,PhysicalAnalyticState.native_tables hs data⟩

end AnalyticTail

#print axioms installed_prefix_smooth
#print axioms QuarticInstallationPath.smooth_terminal
#print axioms QuarticInstallationPath.standard_entrance_of_jets
#print axioms exists_immersed_weight_endpoint
#print axioms CriticalEmbedding.Endpoint.ReferenceWeightPreparation.immersed_run
#print axioms exists_analytic_tail_for_installed_weights
#print axioms attained_weight_physical_analytic_state
#print axioms reachable_weight_native_tables

end CriticalEmbedding.Endpoint

