import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds
import CriticalEmbedding.Coefficients.Continuation.CommonElection
import CriticalEmbedding.Stress.Phase1.TopologyChecks
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Finite-order availability on one parameter neighborhood

For manuscript lines 1232–1248 and 1465–1476, finite derivative grades and strict
compact-mark tests must hold for the same parameter choice. The numerical tuple
has already been elected before applying these results. The coefficients here
are actual jointly differentiable functions on open charts.
-/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Metric MeasureTheory
open scoped ContDiff

/-- Finitely many strict compact-mark tests persist on one closed parameter ball.
The tests may be empty, and the mark space need not be nonempty. -/
theorem finiteWindowNeighborhood {P J W T : Type*} [PseudoMetricSpace P]
    [Finite J] [TopologicalSpace W] [CompactSpace W] [TopologicalSpace T]
    (evaluation : J → P × W → T) (window : J → Set T)
    (heval : ∀ j, Continuous (evaluation j)) (hwindow : ∀ j, IsOpen (window j))
    (p₀ : P) (h₀ : ∀ j w, evaluation j (p₀, w) ∈ window j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ closedBall p₀ δ,
      ∀ j w, evaluation j (p, w) ∈ window j := by
  have hopen : IsOpen {p : P | ∀ j w, evaluation j (p, w) ∈ window j} := by
    simpa only [ofPred_forall] using isOpen_iInter_of_finite
      (fun j => CriticalEmbedding.Stress.Phase1.compactMarkedEvaluationOpen
        (heval j) (hwindow j))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds h₀)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro p hp
  exact hball (closedBall_subset_ball (half_lt_self hε) hp)

/-- Strict tests need only be continuous on their own open marked domains.
The common ball remains in those domains as well as in the strict windows. -/
theorem finiteWindowNeighborhoodOn {P J W T : Type*} [PseudoMetricSpace P]
    [Finite J] [TopologicalSpace W] [CompactSpace W] [TopologicalSpace T]
    (evaluation : J → P × W → T) (domain : J → Set (P × W)) (window : J → Set T)
    (hdomain : ∀ j, IsOpen (domain j)) (heval : ∀ j, ContinuousOn (evaluation j) (domain j))
    (hwindow : ∀ j, IsOpen (window j)) (p₀ : P)
    (h₀ : ∀ j w, (p₀, w) ∈ domain j ∧ evaluation j (p₀, w) ∈ window j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ closedBall p₀ δ,
      ∀ j w, (p, w) ∈ domain j ∧ evaluation j (p, w) ∈ window j := by
  exact finiteWindowNeighborhood (fun _ : J => id)
    (fun j => domain j ∩ evaluation j ⁻¹' window j) (fun _ => continuous_id)
    (fun j => (heval j).isOpen_inter_preimage (hdomain j) (hwindow j)) p₀ h₀

/-- Compact material buffers in finitely many open joint charts admit one
parameter ball whose entire product with the buffer remains in every chart. -/
theorem compactChartParameterNeighborhood {P E I : Type*} [PseudoMetricSpace P]
    [TopologicalSpace E] [Finite I] (K : Set E) (hK : IsCompact K)
    (U : I → Set (P × E)) (hU : ∀ i, IsOpen (U i)) (p₀ : P)
    (h₀ : ∀ i x, x ∈ K → (p₀, x) ∈ U i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, closedBall p₀ δ ×ˢ K ⊆ U i := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have heval : Continuous (fun z : P × K => (z.1, (z.2 : E))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  obtain ⟨δ, hδ, hball⟩ := finiteWindowNeighborhood
    (fun _ : I => fun z : P × K => (z.1, (z.2 : E))) U
    (fun _ => heval) hU p₀ (fun i x => h₀ i x x.property)
  refine ⟨δ, hδ, ?_⟩
  intro i z hz
  exact hball z.1 hz.1 i ⟨z.2, hz.2⟩

variable {P E F I J W T : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Finite I] [Finite J] [TopologicalSpace W] [CompactSpace W] [TopologicalSpace T]

/-- One closed ball preserves all strict windows and bounds the actual spatial
derivatives of all coefficients through the prescribed finite order. -/
theorem finiteOrderAvailability (r : ℕ) (f : I → P × E → F)
    (U : I → Set (P × E)) (hU : ∀ i, IsOpen (U i))
    (hf : ∀ i, ContDiffOn ℝ r (f i) (U i)) (K : Set E) (hK : IsCompact K)
    (evaluation : J → P × W → T) (window : J → Set T)
    (heval : ∀ j, Continuous (evaluation j)) (hwindow : ∀ j, IsOpen (window j))
    (p₀ : P) (hchart : ∀ i x, x ∈ K → (p₀, x) ∈ U i)
    (hstrict : ∀ j w, evaluation j (p₀, w) ∈ window j) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      (∀ p ∈ closedBall p₀ δ, ∀ j w, evaluation j (p, w) ∈ window j) ∧
      (∀ i, closedBall p₀ δ ×ˢ K ⊆ U i) ∧
      ∀ i k, k ≤ r → ∀ p ∈ closedBall p₀ δ, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (fun y => f i (p, y)) x‖ ≤ C := by
  obtain ⟨a, ha, hA⟩ := compactChartParameterNeighborhood K hK U hU p₀ hchart
  obtain ⟨b, hb, hB⟩ := finiteWindowNeighborhood evaluation window heval hwindow p₀ hstrict
  let δ := min a b
  have hδ : 0 < δ := lt_min ha hb
  have hcharts : ∀ i, closedBall p₀ δ ×ˢ K ⊆ U i := by
    intro i z hz
    exact hA i ⟨closedBall_subset_closedBall (min_le_left a b) hz.1, hz.2⟩
  obtain ⟨C, hC, hbound⟩ := compactSmoothParameterFiniteOrdersOn r f U hU hf
    (closedBall p₀ δ) K (isCompact_closedBall p₀ δ) hK hcharts
  refine ⟨δ, C, hδ, hC, ?_, hcharts, hbound⟩
  intro p hp
  exact hB p (closedBall_subset_closedBall (min_le_right a b) hp)

/-- The finite-order estimate also works with tests continuous only on their
actual open domains, such as inverse-matrix and constant-rank charts. -/
theorem finiteOrderAvailabilityOn (r : ℕ) (f : I → P × E → F)
    (U : I → Set (P × E)) (hU : ∀ i, IsOpen (U i))
    (hf : ∀ i, ContDiffOn ℝ r (f i) (U i)) (K : Set E) (hK : IsCompact K)
    (evaluation : J → P × W → T) (domain : J → Set (P × W)) (window : J → Set T)
    (hdomain : ∀ j, IsOpen (domain j)) (heval : ∀ j, ContinuousOn (evaluation j) (domain j))
    (hwindow : ∀ j, IsOpen (window j)) (p₀ : P)
    (hchart : ∀ i x, x ∈ K → (p₀, x) ∈ U i)
    (hstrict : ∀ j w, (p₀, w) ∈ domain j ∧ evaluation j (p₀, w) ∈ window j) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      (∀ p ∈ closedBall p₀ δ, ∀ j w, (p, w) ∈ domain j ∧ evaluation j (p, w) ∈ window j) ∧
      (∀ i, closedBall p₀ δ ×ˢ K ⊆ U i) ∧
      ∀ i k, k ≤ r → ∀ p ∈ closedBall p₀ δ, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (fun y => f i (p, y)) x‖ ≤ C :=
  finiteOrderAvailability r f U hU hf K hK (fun _ : J => id)
    (fun j => domain j ∩ evaluation j ⁻¹' window j) (fun _ => continuous_id)
    (fun j => (heval j).isOpen_inter_preimage (hdomain j) (hwindow j)) p₀ hchart hstrict

/-- A common conull election can be made in the very ball where every strict
test and finite derivative bound holds. Positivity comes from its being a
nonempty open ball; it is not an inference about integer parameters. -/
theorem electWithFiniteOrderAvailability [MeasurableSpace P]
    (μ : Measure P) [Measure.IsOpenPosMeasure μ] {A : Type*} [Countable A]
    (good : A → P → Prop) (hgood : ∀ a, ∀ᵐ p ∂μ, good a p)
    (r : ℕ) (f : I → P × E → F) (U : I → Set (P × E))
    (hU : ∀ i, IsOpen (U i)) (hf : ∀ i, ContDiffOn ℝ r (f i) (U i))
    (K : Set E) (hK : IsCompact K)
    (evaluation : J → P × W → T) (window : J → Set T)
    (heval : ∀ j, Continuous (evaluation j)) (hwindow : ∀ j, IsOpen (window j))
    (p₀ : P) (hchart : ∀ i x, x ∈ K → (p₀, x) ∈ U i)
    (hstrict : ∀ j w, evaluation j (p₀, w) ∈ window j) :
    ∃ (δ C : ℝ) (p : P), 0 < δ ∧ 0 < C ∧ p ∈ ball p₀ δ ∧
      (∀ a, good a p) ∧
      (∀ q ∈ closedBall p₀ δ, ∀ j w, evaluation j (q, w) ∈ window j) ∧
      (∀ i, closedBall p₀ δ ×ˢ K ⊆ U i) ∧
      ∀ i k, k ≤ r → ∀ q ∈ closedBall p₀ δ, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (fun y => f i (q, y)) x‖ ≤ C := by
  obtain ⟨δ, C, hδ, hC, hwin, hcharts, hbound⟩ := finiteOrderAvailability r f U hU hf K hK
    evaluation window heval hwindow p₀ hchart hstrict
  have hpos : 0 < μ (ball p₀ δ) := isOpen_ball.measure_pos μ ⟨p₀, mem_ball_self hδ⟩
  obtain ⟨p, hp, hg⟩ := existsCommonInPositive (ball p₀ δ) hpos good hgood
  exact ⟨δ, C, p, hδ, hC, hp, hg, hwin, hcharts, hbound⟩

#print axioms finiteWindowNeighborhood
#print axioms finiteWindowNeighborhoodOn
#print axioms compactChartParameterNeighborhood
#print axioms finiteOrderAvailability
#print axioms finiteOrderAvailabilityOn
#print axioms electWithFiniteOrderAvailability

end CriticalEmbedding.Coefficients.Continuation
