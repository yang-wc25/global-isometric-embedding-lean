import CriticalEmbedding.Installation.ShapeArray
import CriticalEmbedding.Installation.SmoothedShape

/-! # One smoothing radius for the complete finite array of shape rows

The low bound for the actual signed-kernel convolution is used before
introducing its moment order, width, or the finite type of output rows.
The differential in the conclusion maps the entire native chart space
into the finite Pi of continuous bilinear forms.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace CriticalEmbedding.Installation.SmoothedArray

open Convergence.Smoothing ShapeResponse ShapeArray FirstJetClass PolarGap

universe k
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
local notation "Xn" => EuclideanSpace ℝ (Fin n)

private local instance rowNormed : NormedAddCommGroup (ShapeOperator.RowForm Xn) := inferInstance
private local instance rowSpace : NormedSpace ℝ (ShapeOperator.RowForm Xn) := inferInstance
private local instance finiteRowsNormed {κ : Type k} [Fintype κ] :
    NormedAddCommGroup (κ → ShapeOperator.RowForm Xn) := inferInstance
private local instance finiteRowsSpace {κ : Type k} [Fintype κ] :
    NormedSpace ℝ (κ → ShapeOperator.RowForm Xn) := inferInstance
private local instance derivativeNormed {κ : Type k} [Fintype κ] :
    NormedAddCommGroup (Xn →L[ℝ] (κ → ShapeOperator.RowForm Xn)) := ContinuousLinearMap.toNormedAddCommGroup

/-- K uses the fixed old-jet and multiplier budgets and the fixed input
columns. At each requested tolerance, a single positive radius applies to
every finite output type, including the empty type, and to every admissible
kernel width in the displayed open buffer. -/
theorem exists_uniform_smoothed_array_radius {ι : Type*} (s : Finset ι)
    (B a R : ℝ) (ha : 0 < a) (hR : 0 ≤ R) :
    ∃ K > 0, ∀ ε > 0,
      let r := min (1/2 : ℝ) (min (a/12) (ε/(8*K)))
      0 < r ∧ 4*K*r < ε ∧
      ∀ (κ : Type k) [Fintype κ] (moment : ℕ) (b : ℝ), 0 < b →
      ∀ (f u : Xn → F) (U V : Set Xn), IsOpen U → IsOpen V →
      ContDiffOn ℝ 3 f U → ContDiffOn ℝ ∞ u V →
      (∀ x ∈ U, ∀ y ∈ tsupport (smoothingKernel n moment), x - b • y ∈ V) →
      (∀ j ≤ 3, ∀ z ∈ V, ‖iteratedFDeriv ℝ j u z‖ ≤ r) →
      ∀ x ∈ U, fderiv ℝ f x ∈ firstJets B a →
        ‖iteratedFDeriv ℝ 2 f x‖ ≤ R → ‖iteratedFDeriv ℝ 3 f x‖ ≤ R →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
      ∀ (ν : ι → Xn → F) (A : κ → ι → Xn → ℝ),
      (∀ i ∈ s, DifferentiableAt ℝ (ν i) x ∧
        (∀ᶠ y in 𝓝 x, ν i y ∈ firstJetNormal (fderiv ℝ f y)) ∧
        ‖ν i x‖ ≤ R ∧ ‖fderiv ℝ (ν i) x‖ ≤ R) →
      (∀ j i, i ∈ s → DifferentiableAt ℝ (A j i) x ∧
        ‖A j i x‖ ≤ R ∧ ‖fderiv ℝ (A j i) x‖ ≤ R) →
      let W := nativeConvolution volume (smoothingKernel n moment) b u
      let T := actualArray s f W μ ν A
      DifferentiableAt ℝ T x ∧ ‖T x‖ ≤ 2*K*r ∧ ‖fderiv ℝ T x‖ ≤ 2*K*r ∧
        firstNorm T x ≤ 4*K*r ∧ firstNorm T x < ε := by
  obtain ⟨K,hK,harray⟩ := exists_uniform_actualArray_operator_bound (E := Xn) (F := F)
    s B a R ha hR
  refine ⟨K, hK, ?_⟩
  intro ε hε r
  have hr : 0 < r := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hr1 : 2*r ≤ 1 := by
    have h : r ≤ 1/2 := min_le_left _ _
    linarith
  have hra : 2*r ≤ a/6 := by
    have h : r ≤ a/12 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hrε : 4*K*r < ε := by
    have h : r ≤ ε/(8*K) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      _ ≤ 4*K*(ε/(8*K)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = ε/2 := by field_simp; ring
      _ < ε := by linarith
  refine ⟨hr, hrε, ?_⟩
  intro κ _ moment b hb f u U V hU hV hf hu hbuf hsource x hx hfx hF₂ hF₃ μ hμ hμ1 ν A
    hcols hmult W T
  obtain ⟨hW,hj⟩ := SmoothedShape.actual_smoothing_raw_bounds moment hb hU hV hu hbuf hr.le hsource
  obtain ⟨hW₁,hW₂,hW₃⟩ := hj x hx
  obtain ⟨hd,h₀,h₁,h₀₁⟩ := harray κ f W U hU hf hW x hx hfx μ (2*r) hμ hμ1
    (by positivity) hr1 hra ((raw_jet_norms f x).1.trans_le hF₂)
    ((raw_jet_norms f x).2.trans_le hF₃) hW₁ ((raw_jet_norms W x).1.trans_le hW₂)
    ((raw_jet_norms W x).2.trans_le hW₃) ν A hcols hmult
  have h₀₁' : firstNorm T x ≤ 4*K*r := h₀₁.trans_eq (by ring)
  exact ⟨hd, h₀.trans_eq (by ring), h₁.trans_eq (by ring), h₀₁', h₀₁'.trans_lt hrε⟩

end CriticalEmbedding.Installation.SmoothedArray
