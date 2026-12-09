import CriticalEmbedding.Convergence.PhysicalComparisonLowJets
import CriticalEmbedding.Convergence.PhysicalStandardEllipticity
import CriticalEmbedding.Convergence.PhysicalCoefficientClass

/-!
# The analytic data of one physical comparison

The metric and atlas price the original zeroth-order residual before the
first amplitude is chosen. At the installed first state the displacement
vanishes, so this estimate proves the half-relative Gram bound for that
very reference. The two absolute native source derivatives and the paid
first-block reference rows are taken at its attained material scale.

At each incoming state the position and demand assertions concern one
coupled smoothing at physical width s*b. In the operation's rescaled
charts this is the pair at width b, with the original residual normalized
by (s*μ)². All later coefficient allowances preserve the first entrance.
-/

noncomputable section
open Function Set Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Installation Installation.FirstJetClass Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local instance (priority := 2100) analyticClassFormNorm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] : SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- The raw metric, smoothed comparison geometry, full demand table and
weighted first-array table at a single admissible state. -/
def PhysicalAnalyticState (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F : M → Y) (μ L α ρ : ℝ) (r : ℕ) (p : State) : Prop :=
  let width := p.width*p.amplitude^(B r).ε
  let σ := (s : ℝ)*μ
  let current := installedPosition F p.position σ
  let «D» := originalTransferDemand g current σ p.amplitude
  let pair := smoothedCorrectionPair (B r).grade ((s : ℝ)*width) A.part A.chart A.cutoff p.position «D»
  CurrentPhysicalEllipticity g current ∧
    PhysicalComparisonLowJets A c s (B r).grade width μ L α F p.position «D» ∧
    ∀ i z, z ∈ A.observationSet c s i →
      (∀ k ≤ (B (r+1)).grade, width^k * ‖iteratedFDeriv ℝ k
        (fun y ↦ chartComparisonDemand p.amplitude (A.nativeCharts c s i) pair.2 y) z‖ ≤
        p.amplitude * exitGainPrice (n := n) (B r) (B (r+1)).grade ρ) ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ (B (r+1)).grade → width^(j-1) * ‖iteratedFDeriv ℝ j
        (physicalComparisonFirstArray A c s (B r).grade width μ F p.position «D» i) z‖ ≤ 1

/-- The same booked constants apply at every admissible repetition of
each block, including repetitions before its first exit. -/
def PhysicalAnalyticClass (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (B : ℕ → TransferBlock)
    (g : Reference.Draft.Metric n M) (F : M → Y) (μ L α : ℝ) (analytic : ℕ → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) : Prop :=
  ∀ r (p : State), PhysicalIterationStandard A c s hs B g F ((s : ℝ)*μ) r p →
    p.amplitude ≤ physicalUniformThreshold A B analytic ρ hρ r → ‖p.low A c s‖ ≤ ρ →
    PhysicalAnalyticState A c s B g F μ L α ρ r p

/-- Book the first perturbation allowance and the original metric cap before
the installation. The smaller common low radius may already include height
or normal guards. The installed terminal reference pays only its two
absolute low rows and the previously priced high half-table at the same s.
Its actual first entrance supplies the metric comparison.

The entrance and half-table are the paired output of
`RealizedSprayNativeClass.blockEntrance_and_referenceJets_half`. Clamping
the new block-zero threshold to the original first amplitude preserves the
first state and its entrance after the later caps have been selected. -/
theorem exists_prepaid_physicalAnalyticClass (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i w, |A.cutoff i w| ≤ 1) (g : Reference.Draft.Metric n M) (R : ℝ) :
    ∃ L α lowCap : ℝ, 0 < L ∧ 0 < α ∧ 0 < lowCap ∧ lowCap ≤ 1 ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ lowCap → ∀ (first : TransferBlock) (nextGrade : ℕ),
        ∃ firstCap : ℝ, 0 < firstCap ∧ ∀ initial : ℕ → ℝ,
          ∀ (hi : ∀ r, 0 < initial r), initial 0 ≤ firstCap →
          ∀ B : ℕ → TransferBlock, B 0 = first → (B 1).grade = nextGrade →
          (∀ r, (B r).grade ≤ (B (r+1)).grade) →
          ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1),
          (∀ r i z, z ∈ A.observationSet c s i → ExitObservation
            (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B r) (B (r+1)).grade (A.nativeCharts c s i) z) →
          ∀ (F : M → Y), ContMDiff IM IY ∞ F → NativeReferenceSecondThird A c s R F →
          ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
          let h₀ := physicalInitialAmplitude A B initial ρ hρ
          let hp := (physicalInitialAmplitude_spec A B initial ρ hρ hi).1
          let hs₀ : h₀ < 1 := (physicalInitialAmplitude_spec A B initial ρ hρ hi).2.1.trans_lt (by norm_num)
          let start := PhysicalIterationState.first (n := n) (M := M) h₀ hp hs₀
          (BlockEntrance (PhysicalIterationStandard A c s hs B g F ((s : ℝ)*μ))
            PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
            (physicalUniformThreshold A B initial ρ hρ) ρ 0 start ∧
            ∀ h u : ℝ, 0 < h → h ≤ h₀ → 0 < u → u ≤ 1 → ∀ i j, 2 ≤ j → j ≤ (B 1).grade →
              ∀ z ∈ A.observationSet c s i, (u*h^(B 0).ε)^(j-1) *
                ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s F i)) z‖ ≤ 1/2) →
          CurrentPhysicalEllipticity g F ∧
          ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
            analytic 0 = h₀ ∧ physicalUniformThreshold A B analytic ρ hρ 0 = h₀ ∧
            physicalInitialAmplitude A B analytic ρ hρ = h₀ ∧
            BlockEntrance (PhysicalIterationStandard A c s hs B g F ((s : ℝ)*μ))
              PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
              (physicalUniformThreshold A B analytic ρ hρ) ρ 0 start ∧
            PhysicalAnalyticClass A c s hs B g F μ L α analytic ρ hρ := by
  obtain ⟨L,α,lowCap,hL,hα,hLow,hLow1,lowJets⟩ := exists_prepaid_physicalComparison_low_jets g A R
  obtain ⟨C,ellipticCap,_,hElliptic,_,elliptic⟩ := exists_standard_physical_ellipticity A g
  refine ⟨L,α,lowCap,hL,hα,hLow,hLow1,?_⟩
  intro ρ hρ lowPaid first nextGrade
  obtain ⟨moveCap,hMove,makeCoefficients⟩ := exists_prepaid_physical_coefficient_class A first nextGrade ρ hρ
  refine ⟨min moveCap ellipticCap,lt_min hMove hElliptic,?_⟩
  intro initial hi hFirst B firstEq nextEq grade c s hs observe F hF source μ hμ hμ1 h₀ hp hs₀ start installed
  obtain ⟨entrance,refRows⟩ := installed
  let booked := fun r : ℕ ↦ min (initial r) ellipticCap
  have hbook (r : ℕ) : 0 < booked r := lt_min (hi r) hElliptic
  have firstBooked : booked 0 = initial 0 := min_eq_left (hFirst.trans (min_le_right _ _))
  have sameInitial : physicalInitialAmplitude A B booked ρ hρ = h₀ :=
    physicalInitialAmplitude_initial_congr A B B booked initial ρ hρ rfl firstBooked
  have h₀bound : h₀ ≤ initial 0 := (physicalInitialAmplitude_spec A B initial ρ hρ hi).2.2.trans
    (physicalUniformThreshold_spec A B initial ρ hρ hi 0).2.2.1
  have h₀ell : h₀ ≤ ellipticCap := (h₀bound.trans hFirst).trans (min_le_right _ _)
  have firstStandard : StandardPhysicalClass (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B 0)
      g F (0 : M → Y) ((s : ℝ)*μ) h₀ start.width := entrance.1.1
  have metric0 := (elliptic c s hs (B 0) F 0 μ h₀ start.width hμ hp firstStandard).2 hμ1 h₀ell
  have referenceMetric : CurrentPhysicalEllipticity g F := by
    simpa only [installedPosition,smul_zero,add_zero] using metric0
  have firstMove : booked 0 ≤ moveCap := (min_le_left _ _).trans (hFirst.trans (min_le_left _ _))
  obtain ⟨analytic,payment,atZero,threshold,height,coeff⟩ :=
    makeCoefficients booked hbook firstMove B firstEq nextEq c s hs g F hF
      (by simpa only [sameInitial] using refRows)
  have same : analytic 0 = h₀ := atZero.trans sameInitial
  refine ⟨referenceMetric,analytic,fun r ↦ ⟨(payment r).1,(payment r).2.trans (min_le_left _ _)⟩,
    same,threshold.trans sameInitial,height.trans sameInitial,?_,?_⟩
  · exact physical_first_entrance_at_coefficient_cap A B initial analytic ρ hρ hi same c s hs g F μ entrance
  · intro r p standard entry low
    have ha (k : ℕ) : 0 < analytic k := (payment k).1
    have capped : p.amplitude ≤ ellipticCap :=
      ((entry.trans (physicalUniformThreshold_spec A B analytic ρ hρ ha r).2.2.1).trans (payment r).2).trans
        (min_le_right _ _)
    have raw := (elliptic c s hs (B r) F p.position μ p.amplitude p.width hμ p.positive standard.1).2 hμ1 capped
    refine ⟨raw,lowJets.at_state F hF referenceMetric.relative c s hs source B analytic ρ hρ lowPaid
      r p μ hμ hμ1 entry low,?_⟩
    intro i z hz
    exact coeff.actual_tables hA hs hF hρ ha r p μ hμ hμ1 (grade r) standard entry low i z hz (observe r i z hz)

/-- Read the actual arrays on the native pair supplied to the finite
correction. Its tensor and its installed position are identified together
by the physical-to-native smoothing equality. -/
theorem PhysicalAnalyticState.native_tables {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : {r : ℝ // 0 < r}} (hs : (s : ℝ) ≤ 1) {B : ℕ → TransferBlock}
    {g : Reference.Draft.Metric n M} {F : M → Y} {μ L α ρ : ℝ} {r : ℕ} {p : State}
    (data : PhysicalAnalyticState A c s B g F μ L α ρ r p) :
    let width := p.width*p.amplitude^(B r).ε
    let σ := (s : ℝ)*μ
    let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let Q := smoothedCorrectionPair (B r).grade width G.part G.chart G.cutoff p.position «D»
    let Fbar := installedPosition F Q.1 σ
    ContMDiff IM IY ∞ Fbar ∧ (∀ x, Function.Injective (mfderiv IM IY Fbar x)) ∧
      ∀ i z, z ∈ A.observationSet c s i →
        let T := fderiv ℝ (nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s)
        T z ∈ firstJets L α ∧ (∀ j ≤ 2, ‖iteratedFDeriv ℝ j T z‖ ≤ L) ∧
          (∀ j : ℕ, 2 ≤ j → j ≤ (B (r+1)).grade → width^(j-1)*‖iteratedFDeriv ℝ j T z‖ ≤ 1) ∧
          ∀ k ≤ (B (r+1)).grade, width^k * ‖iteratedFDeriv ℝ k
            (fun y ↦ chartComparisonDemand p.amplitude (G.chart i) Q.2 y) z‖ ≤
            p.amplitude * exitGainPrice (n := n) (B r) (B (r+1)).grade ρ := by
  intro width σ «D» G Q Fbar
  let physical := smoothedCorrectionPair (B r).grade ((s : ℝ)*width) A.part A.chart A.cutoff p.position «D»
  have hw : 0 < width := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have pair : Q = physical := smoothedCorrectionPair_eq_physical A c s (B r).grade hw p.position «D»
  have placement : Fbar = installedPosition F physical.1 σ := by
    change installedPosition F Q.1 σ = _
    rw [pair]
  rw [placement,pair]
  refine ⟨data.2.1.comparisonSmooth,data.2.1.comparisonImmersion,?_⟩
  intro i z hz T
  have tables := data.2.2 i z hz
  exact ⟨data.2.1.comparisonFirst i z hz,data.2.1.array i z hz,tables.2,tables.1⟩

end CriticalEmbedding.Convergence
end
