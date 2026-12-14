import CriticalEmbedding.Feedback.MovingProjectionJets
import CriticalEmbedding.Endpoint.MeanModeAssembly
import CriticalEmbedding.Convergence.Smoothing.FrozenProjectionPrice
import CriticalEmbedding.SignedPencils.P04.PhysicalShapePhaseWindow

/-!
# The two moving sections of a purchased material chart

The owner's row derivative and the derivatives of its weighted right
inverse are the two existing room charges. They give an extra width
on every positive coefficient derivative, simultaneously for the
projection and the section supplying the normal lift.
-/

noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation CriticalEmbedding.Phase1
private abbrev materialSectionMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev materialSectionMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev materialSectionMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] materialSectionMapNorm materialSectionMapSeminorm materialSectionMapSpace

private abbrev materialSectionMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev materialSectionMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := materialSectionMapNorm A B
  infer_instance

attribute [local instance 2300] materialSectionMapOpNorm materialSectionMapTopology


variable {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Column" => CriticalEmbedding.E q
local notation "Pos" => {t : ℝ // 0 < t}

open Endpoint CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]

/-- A derivative jet plus a value bound pays the section itself through
the next order. Every test remains on the same sampled set. -/
private theorem section_from_derivative
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O Z : Set Model} {f : Model → V} {J : ℕ} {t : Pos} {fee : ℝ}
    (smooth : ContDiffOn ℝ ∞ f O) (unit : (t:ℝ) ≤ 1)
    (jet : ForcingJet J t O Z (fderiv ℝ f) fee)
    (values : ∀ x ∈ Z, ‖f x‖ ≤ fee) :
    ForcingJet (J+1) t O Z f fee ∧
    (∀ k, 1 ≤ k → k ≤ J+1 → ∀ y ∈ Z, (t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k f y‖ ≤ fee) := by
  have positive (k : ℕ) (pos : 1 ≤ k) (order : k ≤ J+1) (y : Model) (hy : y ∈ Z) :
      (t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k f y‖ ≤ fee := by
    cases k with
    | zero => omega
    | succ j =>
      have paid := jet.budget.2.2 j (Nat.le_of_succ_le_succ order) y hy
      rw [norm_iteratedFDeriv_fderiv] at paid
      exact paid
  refine ⟨⟨smooth,smooth.of_le (by simp),jet.budget.2.1,?_⟩,positive⟩
  intro k bound y hy
  by_cases zero : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul]
    exact values y hy
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one t.property.le unit (Nat.sub_le k 1)) (norm_nonneg _)).trans
      (positive k (by omega) bound y hy)

/-- The two numerical assumptions on the room are precisely the
operator charge and the row derivative component of the owner's
purchase. The chart metric is held fixed throughout the window. -/
theorem exists_purchased_moving_sections
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (J : ℕ) (rowCost inverseCost : ℝ) :
    ∃ fee : ℝ, 0 ≤ fee ∧
    ∀ {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
      (chart : NormalMeanChart S q F e σ), chart.metric = (fun _ ↦ met) →
    ∀ (Z : Set Model), Z ⊆ chart.domain →
    ∀ (t : Pos), (t:ℝ) ≤ 1 →
    (∀ x ∈ Z, FullMetricRowJetPrice met (J+513) inverseCost (chart.row x)) →
    WeightedJetBound J t Z (fderiv ℝ chart.row) rowCost →
      let proj := fun y ↦ metricKernelProjection (chart.metric y) (chart.row y)
      let lift := fun y ↦ metricRowRightInverse (chart.metric y) (chart.row y)
      ForcingJet J t chart.domain Z (fderiv ℝ proj) fee ∧
      ForcingJet J t chart.domain Z (fderiv ℝ lift) fee ∧
      ForcingJet (J+1) t chart.domain Z lift fee ∧
      (∀ k, 1 ≤ k → k ≤ J+1 → ∀ y ∈ Z, (t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k proj y‖ ≤ fee) ∧
      (∀ k, 1 ≤ k → k ≤ J+1 → ∀ y ∈ Z, (t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k lift y‖ ≤ fee) := by
  let inv := (metricRowRightInverse met : (S →L[ℝ] Column) → Column →L[ℝ] S)
  obtain ⟨A,nonneg,buy⟩ := exists_metricKernelProjection_slope_jet_price
    (n:=n) (W:=Column) met positive inverseCost rowCost J
  obtain ⟨B,_,compose⟩ := ForcingJet.exists_composed_derivative_price
    n inv J (max 0 inverseCost) rowCost (le_max_left _ _)
  let fee := max (max A B) inverseCost
  have left : A ≤ fee := (le_max_left A B).trans (le_max_left _ _)
  have mid : B ≤ fee := (le_max_right A B).trans (le_max_left _ _)
  have right : inverseCost ≤ fee := le_max_right _ _
  refine ⟨fee,nonneg.trans left,?_⟩
  intro F e σ chart fixed Z inside t unit bounds weighted
  rw [fixed]
  let row := chart.row
  have derivative : ContDiffOn ℝ ∞ (fderiv ℝ row) chart.domain :=
    chart.rowSmooth.fderiv_of_isOpen chart.openDomain (by simp)
  have jet : ForcingJet J t chart.domain Z (fderiv ℝ row) rowCost :=
    ⟨derivative,derivative.of_le (by simp),weighted⟩
  have kernel := buy t unit chart.domain Z row chart.openDomain inside chart.onto chart.rowSmooth jet
    (fun x hx ↦ ⟨metricRowRightInverse met (row x),by
      apply ContinuousLinearMap.ext
      intro value
      exact (bounds x hx).2.1 value, (bounds x hx).2.2.1⟩)
  have regular (x : Model) (hx : x ∈ chart.domain) : ContDiffAt ℝ ∞ inv (row x) :=
    CriticalEmbedding.SignedPencils.P04.metricRowRightInverse_smooth met positive (row x) (chart.onto x hx)
  have smooth : ContDiffOn ℝ ∞ (inv ∘ row) chart.domain := fun x hx ↦
    ((regular x hx).comp x (chart.rowSmooth.contDiffAt (chart.openDomain.mem_nhds hx))).contDiffWithinAt
  have sectionJet := compose t unit chart.domain Z row chart.openDomain inside chart.rowSmooth jet
    regular (fun x hx k hk ↦ ((bounds x hx).2.2.2 (k+1) (by omega)).trans (le_max_right _ _))
  have slope := sectionJet.increase mid
  have both := section_from_derivative smooth unit slope
    (fun x hx ↦ (bounds x hx).2.2.1.trans right)
  exact ⟨kernel.1.increase left,slope,both.1,
    fun k hk hi y hy ↦ (kernel.2.1 k hk hi y hy).trans left,both.2⟩

#print axioms exists_purchased_moving_sections
end CriticalEmbedding.Convergence
end
