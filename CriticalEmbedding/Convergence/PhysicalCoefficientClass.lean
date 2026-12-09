import CriticalEmbedding.Convergence.PhysicalComparisonFirstArray
import CriticalEmbedding.Convergence.PhysicalReferenceJetBudget
import CriticalEmbedding.Convergence.PhysicalNativeDemand

/-!
# The first block and all later comparison coefficient tables

The initial installed reference leaves half of the high first-array
budget for its future smoothed perturbations. Their price is fixed before
the reference is constructed. Later reference coefficients are priced
only after that same reference and spatial scale have been attained.

Replacing the analytic allowance of block zero by the already selected
initial amplitude does not change that amplitude or its first state.
It makes every admissible repetition of block zero fall within the
coefficient table actually paid by the initial installation.
-/

noncomputable section

open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) coefficientClassFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- Later source allowances can change after the reference is attained.
At block zero, using exactly the attained initial amplitude preserves the
initial amplitude and pays all of its original non-analytic guards. -/
theorem physicalInitialAmplitude_at_initial_height (A : BufferedScalarAtlas «ι» n M)
    (B : ℕ → TransferBlock) (initial analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (same : analytic 0 = physicalInitialAmplitude A B initial ρ hρ) :
    physicalUniformThreshold A B analytic ρ hρ 0 = physicalInitialAmplitude A B initial ρ hρ ∧
      physicalInitialAmplitude A B analytic ρ hρ = physicalInitialAmplitude A B initial ρ hρ := by
  let h := physicalInitialAmplitude A B initial ρ hρ
  have original : h ≤ physicalUniformThreshold A B initial ρ hρ 0 := min_le_right _ _
  have threshold : physicalUniformThreshold A B analytic ρ hρ 0 = h := by
    unfold physicalUniformThreshold
    rw [same]
    exact min_eq_left (original.trans (min_le_right _ _))
  refine ⟨threshold, ?_⟩
  change min (1/2 : ℝ) (physicalUniformThreshold A B analytic ρ hρ 0) = h
  rw [threshold]
  exact min_eq_right (min_le_left _ _)

/-- The finite solver consumes these actual first arrays at the incoming
state, with the original demand and the original physical comparison.
No positive-order norm of that incoming state is an extra input. -/
def PhysicalComparisonCoefficientClass (A : BufferedScalarAtlas «ι» n M)
    (c : «ι» → X) (s : {r : ℝ // 0 < r}) (B : ℕ → TransferBlock)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y)
    (analytic : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∀ r (p : State), p.amplitude ≤ analytic r → ‖p.low A c s‖ ≤ ρ →
    ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
    let width := p.width*p.amplitude^(B r).ε
    let σ := (s : ℝ)*μ
    let «D» := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    ∀ j : ℕ, 2 ≤ j → j ≤ (B (r+1)).grade → ∀ a z, z ∈ A.observationSet c s a →
      width^(j-1) * ‖iteratedFDeriv ℝ j
        (physicalComparisonFirstArray A c s (B r).grade width μ Fstar p.position «D» a) z‖ ≤ 1

/-- Prepay the first perturbation allowance using only the elected first
block, next grade and low radius. The remaining block family, physical
reference and material scale may be selected afterwards. The given first
reference half-table is exactly the output of the finite installation's
quarter allocations in `installed_reference_firstBlock_half`.

The first analytic cap is clamped to the already installed h₀. All later
caps are chosen from the actual fixed reference. This supplies the full
comparison coefficient class on every admissible repetition of every
block, and leaves the initial amplitude unchanged. -/
theorem exists_prepaid_physical_coefficient_class (A : BufferedScalarAtlas «ι» n M)
    (first : TransferBlock) (nextGrade : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ firstCap : ℝ, 0 < firstCap ∧ ∀ initial : ℕ → ℝ,
      (∀ r, 0 < initial r) → initial 0 ≤ firstCap →
      ∀ B : ℕ → TransferBlock, B 0 = first → (B 1).grade = nextGrade →
      ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
        (g : Reference.Draft.Metric n M) (Fstar : M → Y), ContMDiff IM IY ∞ Fstar →
      (∀ h u : ℝ, 0 < h → h ≤ physicalInitialAmplitude A B initial ρ hρ → 0 < u → u ≤ 1 →
        ∀ a j, 2 ≤ j → j ≤ (B 1).grade → ∀ z ∈ A.observationSet c s a,
          (u*h^(B 0).ε)^(j-1) *
            ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s Fstar a)) z‖ ≤ 1/2) →
      ∃ analytic : ℕ → ℝ,
        (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
        analytic 0 = physicalInitialAmplitude A B initial ρ hρ ∧
        physicalUniformThreshold A B analytic ρ hρ 0 = physicalInitialAmplitude A B initial ρ hρ ∧
        physicalInitialAmplitude A B analytic ρ hρ = physicalInitialAmplitude A B initial ρ hρ ∧
        PhysicalComparisonCoefficientClass A c s B g Fstar analytic ρ := by
  classical
  obtain ⟨C,firstCap,hC,hcap,_,firstRows⟩ :=
    exists_physicalComparisonFirstArray_perturbation_cap A first.grade nextGrade first.ε_pos hρ.le
  refine ⟨firstCap,hcap,?_⟩
  intro initial hi hfirst B same next c s hs g Fstar hstar reference
  let h₀ := physicalInitialAmplitude A B initial ρ hρ
  have initialSpec := physicalInitialAmplitude_spec A B initial ρ hρ hi
  have initialPaid : h₀ ≤ initial 0 := initialSpec.2.2.trans
    (physicalUniformThreshold_spec A B initial ρ hρ hi 0).2.2.1
  choose tail positive small laterRows using fun r : ℕ ↦
    exists_physicalComparisonFirstArray_cap A c s hs Fstar hstar
      (B (r+1)).grade (B (r+2)).grade (B (r+1)).ε_pos hρ.le
  let analytic : ℕ → ℝ
    | 0 => h₀
    | r+1 => min (initial (r+1)) (tail r)
  have booked (r : ℕ) : 0 < analytic r ∧ analytic r ≤ initial r := by
    cases r with
    | zero => exact ⟨initialSpec.1,initialPaid⟩
    | succ r => exact ⟨lt_min (hi _) (positive r),min_le_left _ _⟩
  have unchanged := physicalInitialAmplitude_at_initial_height A B initial analytic ρ hρ rfl
  refine ⟨analytic,booked,rfl,unchanged.1,unchanged.2,?_⟩
  intro r p entry low μ hμ hμ1 width σ «D» j hj hJ a z hz
  cases r with
  | zero =>
    have hp : p.amplitude ≤ h₀ := entry
    have cap : p.amplitude ≤ firstCap := (hp.trans initialPaid).trans hfirst
    obtain ⟨_,_,_,rows⟩ := firstRows p.amplitude p.width p.positive cap p.width_pos p.width_le_one
    have ref := reference p.amplitude p.width p.positive hp p.width_pos p.width_le_one a j hj hJ z hz
    have bound := (rows c s hs μ hμ.le hμ1 p.position p.smooth low).2 Fstar hstar «D» a j hj
      (by simpa only [next] using hJ) z hz (by simpa only [same] using ref)
    simpa only [width,same] using bound
  | succ r =>
    have cap : p.amplitude ≤ tail r := entry.trans (min_le_right _ _)
    exact laterRows r p.amplitude p.width p.positive cap p.width_pos p.width_le_one μ hμ.le hμ1
      p.position p.smooth low «D» j hj hJ a z hz

/-- The original first state still enters the scheduler after clamping
its analytic allowance to its attained amplitude. No installation datum,
scale, reference position or positive-order table changes here. -/
theorem physical_first_entrance_at_coefficient_cap (A : BufferedScalarAtlas «ι» n M)
    (B : ℕ → TransferBlock) (initial analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hi : ∀ r, 0 < initial r)
    (same : analytic 0 = physicalInitialAmplitude A B initial ρ hρ)
    (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (μ : ℝ) :
    let h := physicalInitialAmplitude A B initial ρ hρ
    let hp := (physicalInitialAmplitude_spec A B initial ρ hρ hi).1
    let hsmall : h < 1 := (physicalInitialAmplitude_spec A B initial ρ hρ hi).2.1.trans_lt (by norm_num)
    let start := PhysicalIterationState.first (n := n) (M := M) h hp hsmall
    BlockEntrance (PhysicalIterationStandard A c s hs B g Fstar ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
      (physicalUniformThreshold A B initial ρ hρ) ρ 0 start →
    BlockEntrance (PhysicalIterationStandard A c s hs B g Fstar ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
      (physicalUniformThreshold A B analytic ρ hρ) ρ 0 start := by
  intro h hp hsmall start entrance
  refine ⟨entrance.1,entrance.2.1,entrance.2.2.1,?_,entrance.2.2.2.2⟩
  rw [(physicalInitialAmplitude_at_initial_height A B initial analytic ρ hρ same).1]
  exact le_rfl

/-- At an actual admissible state the complete smoothed demand and the
comparison's first-array high table are supplied together. They refer to
the same pair normalized by the physical multiplier sμ. -/
theorem PhysicalComparisonCoefficientClass.actual_tables
    {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X} {s : {r : ℝ // 0 < r}}
    {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M} {Fstar : M → Y}
    {analytic : ℕ → ℝ} {ρ : ℝ}
    (coefficients : PhysicalComparisonCoefficientClass A c s B g Fstar analytic ρ)
    (hA : ∀ i w, |A.cutoff i w| ≤ 1) (hs : (s : ℝ) ≤ 1)
    (hstar : ContMDiff IM IY ∞ Fstar) (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r)
    (r : ℕ) (p : State) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (grade : (B r).grade ≤ (B (r+1)).grade)
    (standard : PhysicalIterationStandard A c s hs B g Fstar ((s : ℝ)*μ) r p)
    (entry : p.amplitude ≤ physicalUniformThreshold A B analytic ρ hρ r)
    (low : ‖p.low A c s‖ ≤ ρ)
    (i : «ι») (z : X) (hz : z ∈ A.observationSet c s i)
    (observe : ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B r)
      (B (r+1)).grade (A.nativeCharts c s i) z) :
    let width := p.width*p.amplitude^(B r).ε
    let σ := (s : ℝ)*μ
    let «D» := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    let pair := smoothedCorrectionPair (B r).grade ((s : ℝ)*width) A.part A.chart A.cutoff p.position «D»
    (∀ k ≤ (B (r+1)).grade, width^k * ‖iteratedFDeriv ℝ k
      (fun y ↦ chartComparisonDemand p.amplitude (A.nativeCharts c s i) pair.2 y) z‖ ≤
        p.amplitude * exitGainPrice (n := n) (B r) (B (r+1)).grade ρ) ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ (B (r+1)).grade → width^(j-1) * ‖iteratedFDeriv ℝ j
        (physicalComparisonFirstArray A c s (B r).grade width μ Fstar p.position «D» i) z‖ ≤ 1 := by
  intro width σ «D» pair
  have analyticPaid := entry.trans (physicalUniformThreshold_spec A B analytic ρ hρ ha r).2.2.1
  have exitPaid := entry.trans (physicalUniformThreshold_native A B analytic ρ hρ c s hs r).2
  refine ⟨?_,fun j hj hJ ↦ coefficients r p analyticPaid low μ hμ hμ1 j hj hJ i z hz⟩
  exact nativeComparisonDemand_high_jets A hA c s hs (B r) (B (r+1)).grade grade g Fstar p.position
    hstar p.smooth μ p.amplitude p.width ρ p.positive p.width_pos p.width_le_one hρ.le
    exitPaid standard.1 low i z hz observe

#print axioms physicalInitialAmplitude_at_initial_height
#print axioms exists_prepaid_physical_coefficient_class
#print axioms physical_first_entrance_at_coefficient_cap
#print axioms PhysicalComparisonCoefficientClass.actual_tables

end CriticalEmbedding.Convergence
end
