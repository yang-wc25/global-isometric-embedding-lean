import CriticalEmbedding.Coefficients.NativeUniformFrozenRows
import CriticalEmbedding.Coefficients.NativeLateFrozenRows
import CriticalEmbedding.Convergence.PhysicalCorrectionOrderBudget
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows
import CriticalEmbedding.Convergence.UniformPhysicalThresholds

/-!
# Registered comparison rows at the two physical radii

Fix the first derivative price for every smoothing moment and buy the
first positive block at the order installed on the original graph.
Later prices precede the Hessian and the slope. Their spatial allowances
are bought only after that slope is known. Both radii see the same
smoothed correction, reference, projected column and center.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Installation CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open scoped Classical ContDiff BigOperators InnerProductSpace Manifold

variable {n : ℕ} {M Idx : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype Idx]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Scale" => TerminalMetricBudget.Scale
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

/-- Simultaneous room for both radial grids in the actual smoothed pair. -/
theorem registered_radial_comparison_widths {atlas : BufferedScalarAtlas Idx n M}
    {c : Idx → X} {s : Scale} {hs : (s:ℝ) ≤ 1} {B : ℕ → TransferBlock}
    {g : Reference.Draft.Metric n M} {F : M → Y} {σ : ℝ} {r : ℕ} {p : State}
    (std : PhysicalIterationStandard atlas c s hs B g F σ r p)
    (exp : (B r).ε = blockExponent r/2048) (P : PhysicalFeedbackParameters n r) :
    ∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r + 2*P.β →
      0 < Real.sqrt (p.amplitude^x) ∧
      Real.sqrt (p.amplitude^x) ≤ p.width * p.amplitude^(B r).ε := by
  intro x label
  have expo : p.incomingExponent + (B r).ε ≤ blockExponent r * (1/2 : ℝ) := by
    linarith only [std.feedback_margin exp,physicalFeedbackMargin_pos r]
  have bound : blockExponent r ≤ x := by
    rcases label with rfl | rfl
    · exact le_rfl
    · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) P.beta_pos.le)
  refine ⟨Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _),?_⟩
  change Real.sqrt (p.amplitude^x) ≤ p.amplitude^p.incomingExponent * p.amplitude^(B r).ε
  rw [Real.sqrt_eq_rpow, ←Real.rpow_mul p.positive.le, ←Real.rpow_add p.positive]
  exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
    (expo.trans (mul_le_mul_of_nonneg_right bound (by norm_num)))

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (atlas : BufferedScalarAtlas Idx n M)

/-- Actual projected material rows for every column of the announced
size. The first derivative has unit spatial weight, even on late blocks. -/
def RegisteredComparisonRows (qFrame : ℕ) (columns lowPrice highPrice : ℝ)
    (c : Idx → X) (s : Scale) (hs : (s:ℝ) ≤ 1) (g : Reference.Draft.Metric n M)
    (F : M → Y) (μ : ℝ) (b : TransferBlock) (r J : ℕ) (p : State)
    (P : PhysicalFeedbackParameters n r) : Prop :=
  let w := p.width * p.amplitude^b.ε
  let σ := (s:ℝ)*μ
  let demand := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  let native := TransferAtlas.ofBufferedScalarAtlas atlas c s hs
  let pair := smoothedCorrectionPair b.grade w native.part native.chart native.cutoff p.position demand
  let Fbar := installedPosition F pair.1 σ
  ∀ i, ∀ U : E qFrame →L[ℝ] Y, ‖U‖ ≤ columns →
    let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : X → M)) (c i) s
    let ref := fun z ↦ (firstJetNormal (fderiv ℝ fn z)).starProjection.comp U
    let row := physicalMaterialShapeRow tensor μ fn ref (fun _ ↦ ContinuousLinearMap.id ℝ (E qFrame))
    ∀ z ∈ atlas.observationSet c s i,
      ‖iteratedFDeriv ℝ 1 row z‖ ≤ lowPrice ∧
      ∀ k, 0 < k → k ≤ J →
        w^k * ‖iteratedFDeriv ℝ k row z‖ ≤ highPrice ∧
        ∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r + 2*P.β →
          let ell := Real.sqrt (p.amplitude^x)
          0 < ell ∧ ell ≤ w ∧ ell^k * ‖iteratedFDeriv ℝ k row z‖ ≤ highPrice

/-- One finite amplitude cap handles the first positive block and every
unweighted first derivative. The remaining orders are admitted one
width at a time without any change to the installed amplitude. -/
theorem exists_registered_comparison_rows
    (qFrame shapeOrder : ℕ) (firstOrder : 1 ≤ shapeOrder)
    (a L bill low columns : ℝ) (positive : 0 < a)
    (billNN : 0 ≤ bill) (lowPos : 0 < low) (columnsNN : 0 ≤ columns) :
    ∃ lowPrice > 0, ∃ highPrice : ℕ → ℕ → ℝ, (∀ r j, 0 < highPrice r j) ∧
    ∀ H : ℝ, 0 ≤ H → ∃ slopeCap > 0,
    ∀ μ : ℝ, 0 < μ → μ ≤ slopeCap →
    ∃ widthCap : ℕ → ℕ → ℝ, (∀ r j, 0 < widthCap r j) ∧
    ∀ (c : Idx → X) (s : Scale) (hs : (s:ℝ) ≤ 1)
      (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M) (F : M → Y),
      ContMDiff IM 𝓘(ℝ,Y) ∞ F →
      (∀ i z, z ∈ atlas.observationSet c s i → ∀ k ≤ shapeOrder,
        ‖μ⁻¹ • iteratedFDeriv ℝ (k+2)
          (nativePosition (F ∘ ((atlas.chart i).symm : X → M)) (c i) s) z‖ ≤
          bill+1+(if k=0 then H else 1)) →
    ∀ (r j : ℕ) (p : State) (P : PhysicalFeedbackParameters n r) (order : ℕ)
      (tail : ℕ → ℝ), 0 < r →
      (B r).grade = Checks.outputGrade (blockExponent r) →
      (B r).ε = blockExponent r/2048 →
      PhysicalIterationStandard atlas c s hs B g F ((s:ℝ)*μ) r p →
      p.amplitude ≤ physicalUniformThreshold atlas B tail low lowPos r →
      ‖p.low atlas c s‖ < low →
      PhysicalCorrectionOrderAt atlas c s B g F μ L a low r order p →
      let w := p.width*p.amplitude^(B r).ε
      (2 ≤ r → w ≤ widthCap r j) →
      (2 ≤ r → ∀ i k, 0 < k → k ≤ j → ∀ z ∈ atlas.observationSet c s i,
        w^k * ‖μ⁻¹ • iteratedFDeriv ℝ (k+2)
          (nativePosition (F ∘ ((atlas.chart i).symm : X → M)) (c i) s) z‖ ≤ bill+2) →
      RegisteredComparisonRows tensor atlas qFrame columns lowPrice (highPrice r j)
        c s hs g F μ (B r) r (if r=1 then shapeOrder else j) p P := by
  obtain ⟨lowPrice,lp,lowBuy⟩ := elected_uniform_frozen_first_jet_prices (q₀:=qFrame)
    tensor atlas a L bill low columns positive billNN lowPos.le columnsNN
  obtain ⟨first,hfirst,firstBuy⟩ := elected_original_frozen_positive_jet_prices_of_first_jets
    (q₀:=qFrame) tensor atlas (Checks.outputGrade (blockExponent 1)) shapeOrder
    a L bill low columns positive billNN lowPos.le columnsNN
  choose later hp lateBuy using fun r j : ℕ ↦ elected_late_frozen_positive_jet_prices
    (q₀:=qFrame) tensor atlas (Checks.outputGrade (blockExponent r)) j
    a L bill low columns positive billNN lowPos.le columnsNN
  let prices := fun r j : ℕ ↦ if r=1 then first else later r j
  refine ⟨lowPrice,lp,prices,?_,?_⟩
  · intro r j
    dsimp only [prices]
    split
    · exact hfirst
    · exact hp r j
  intro H Hnn
  obtain ⟨lowCap,lpos,atLow⟩ := lowBuy H Hnn
  obtain ⟨firstCap,fpos,atFirst⟩ := firstBuy H Hnn
  refine ⟨min lowCap firstCap,lt_min lpos fpos,?_⟩
  intro μ hμ hcap
  choose width ok atWidth using fun r j : ℕ ↦ lateBuy r j H Hnn μ hμ
  refine ⟨width,ok,?_⟩
  intro c s hs B g F hF original r j p P order tail strict grade exp std allowed reached
    source w narrow lateRows
  obtain ⟨wp,w1,buffer⟩ := physicalUniformThreshold_buffer atlas B tail low lowPos r
    p.positive allowed p.width_pos p.width_le_one
  have nativeSource := source.native_source hs
  have radii := registered_radial_comparison_widths std exp P
  intro i U bound fn ref row z seen
  let σ := (s:ℝ)*μ
  let demand := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  let K := atlas.observationSet c s i
  have jets : ∀ x ∈ K, fderiv ℝ fn x ∈ FirstJetClass.firstJets L a :=
    fun x hx ↦ (nativeSource.2.2 i x hx).1
  have smallBase (x : X) (hx : x ∈ K) (k : ℕ) (hk : k ≤ 1) :=
    original i x hx k (hk.trans firstOrder)
  constructor
  · have unit := atLow (B r).grade c s hs w μ wp w1 buffer hμ (le_min_iff.mp hcap).1
      F p.position hF p.smooth reached.le demand i K ⟨1,zero_lt_one⟩ Set.Subset.rfl le_rfl
      jets smallBase U bound 1 zero_lt_one le_rfl z seen
    change (1:ℝ)^1 * ‖iteratedFDeriv ℝ 1 row z‖ ≤ lowPrice at unit
    rwa [one_pow,one_mul] at unit
  intro k hk ord
  have atSmoothing : w^k * ‖iteratedFDeriv ℝ k row z‖ ≤ prices r j := by
    by_cases one : r=1
    · have selected := atFirst
      have same : (B r).grade = Checks.outputGrade (blockExponent 1) := by
        simpa only [one] using grade
      rw [←same] at selected
      rw [if_pos one] at ord
      change _ ≤ (if r=1 then first else later r j)
      rw [if_pos one]
      exact selected c s hs w μ wp w1 buffer hμ (le_min_iff.mp hcap).2
        F p.position hF p.smooth reached.le demand i K ⟨w,wp⟩ Set.Subset.rfl w1
        (Or.inr le_rfl) jets (fun x hx ↦ original i x hx) U bound k hk ord z seen
    · have late : 2 ≤ r := by omega
      have selected := (atWidth r j).2
      rw [←grade] at selected
      rw [if_neg one] at ord
      change _ ≤ (if r=1 then first else later r j)
      rw [if_neg one]
      have value (x : X) (hx : x ∈ K) := original i x hx 0 (Nat.zero_le _)
      simp only [Nat.zero_add,if_pos (rfl : (0 : ℕ) = 0)] at value
      exact selected c s hs w wp w1 buffer F p.position hF p.smooth reached.le demand i K ⟨w,wp⟩
        Set.Subset.rfl (narrow late) le_rfl jets value (lateRows late i) U bound k hk ord z seen
  refine ⟨atSmoothing,?_⟩
  intro x label ell
  obtain ⟨pos,fit⟩ := radii x label
  exact ⟨pos,fit,(mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ pos.le fit k) (norm_nonneg _)).trans atSmoothing⟩

#print axioms registered_radial_comparison_widths
#print axioms RegisteredComparisonRows
#print axioms exists_registered_comparison_rows

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
