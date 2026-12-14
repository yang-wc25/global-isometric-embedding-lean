import CriticalEmbedding.Feedback.PhysicalStencil

/-! A common positive moment rule size and failure budget are fixed
before the window and the finite lattice. The chosen nodes can avoid
a different exceptional set at each contributing centre. -/

noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped BigOperators ContDiff Topology Classical NNReal
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing CriticalEmbedding.Feedback Installation
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000
local notation "Pos" => {s : ℝ // 0 < s}


namespace PhysicalStencil
variable {n L : ℕ} {Θ σ : Type*} [Fintype σ] [MetricSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] {μ : Measure Θ}
local notation "X" => E n

def fromPolynomialRule (P : ℕ) (coords : Θ → σ → ℝ)
    (r : Pos) (χ : X → ℝ) (compact : HasCompactSupport χ)
    (R : ∀ j : ↥(physicalLatticeSites (tsupport χ) compact r),
      PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coords) L) :
    PhysicalStencil μ n r where
  cut := χ
  compact := compact
  V := EuclideanSpace ℝ (PolynomialMomentIndex σ P)
  test := polynomialMoments (polynomialMomentExponent P) coords
  count := L
  rule := R

theorem positive_stencils [Nonempty Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (coords : Θ → σ → ℝ) (cc : Continuous coords)
    (lo hi : σ → ℝ) (wide : ∀ j, lo j < hi j)
    (box : Set.pi univ (fun j => Ioo (lo j) (hi j)) ⊆ Set.range coords) (P : ℕ) :
    let φ := polynomialMoments (polynomialMomentExponent (σ:=σ) P) coords
    ∃ L : ℕ, 0 < L ∧ ∃ budget > (0:ℝ), ∃ cells : Fin L → Set Θ,
      (∀ l, IsOpen (cells l) ∧ (cells l).Nonempty) ∧
      ∀ n : ℕ, ∀ (r : Pos) (χ : E n → ℝ) (compact : HasCompactSupport χ),
      let sites := physicalLatticeSites (tsupport χ) compact r
      ∀ bad : ↥sites → Set Θ, (∀ i, μ (bad i) ≤ ENNReal.ofReal budget) →
      ∃ R : ∀ i : ↥sites, PositiveMomentRule μ φ L,
        (∀ i l, (R i).node l ∈ cells l ∧ (R i).node l ∉ bad i) ∧
        (∀ i, Surjective (fun b : Fin L → ℝ =>
           (∑ l, b l, ∑ l, b l • φ ((R i).node l)))) ∧
        let A := fromPolynomialRule P coords r χ compact R
        (∀ p : A.Points, A.centre p ∈ tsupport χ ∧ A.angle p ∉ bad p.1 ∧
          A.weight p ∈ Ioc (0:ℝ) 1) := by
  intro φ
  obtain ⟨L,pos,anchor,cells,opened,realize⟩ :=
    exists_fixed_polynomial_strata μ coords cc lo hi wide box P
  have ok (l) : IsOpen (cells l) ∧ (cells l).Nonempty := ⟨(opened l).1,anchor l,(opened l).2⟩
  obtain ⟨budget,positive,avoid⟩ :=
    fixed_strata_good_nodes μ cells (fun l => (ok l).1) (fun l => (ok l).2)
  refine ⟨L,pos,budget,positive,cells,ok,?_⟩
  intro n r χ compact sites bad small
  choose node active using fun i => avoid (bad i) (small i)
  choose R rule full using fun i => realize (node i) (fun l => (active i l).1)
  have held (i) (l) : (R i).node l ∈ cells l ∧ (R i).node l ∉ bad i := by
    rw [rule i]
    exact active i l
  refine ⟨R,held,?_,?_⟩
  · intro i
    rw [rule i]
    exact full i
  · intro A p
    exact ⟨A.centre_mem p,(held p.1 p.2).2,A.weight_mem p⟩

#print axioms positive_stencils
end PhysicalStencil
end CriticalEmbedding.Endpoint
