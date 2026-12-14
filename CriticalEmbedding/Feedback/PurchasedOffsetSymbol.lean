import CriticalEmbedding.Feedback.PurchasedMovingSections
import CriticalEmbedding.Feedback.MovingOffsetSymbol

/-!
# Offset prices of an actual normal room

The same two charged fields give both the signed kernel symbol
after cancellation of its first variation and the Taylor error of
the live normal right inverse. The frame and row are those of a
single chart throughout. A larger paid order can be used unchanged.
-/

noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation CriticalEmbedding.Phase1
private abbrev purchasedOffsetMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev purchasedOffsetMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev purchasedOffsetMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] purchasedOffsetMapNorm purchasedOffsetMapSeminorm purchasedOffsetMapSpace

private abbrev purchasedOffsetMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev purchasedOffsetMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := purchasedOffsetMapNorm A B
  infer_instance

attribute [local instance 2300] purchasedOffsetMapOpNorm purchasedOffsetMapTopology


variable {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Column" => CriticalEmbedding.E q
local notation "Pos" => {t : ℝ // 0 < t}

open Endpoint CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]

/-- No bound on an extension off the material chart is needed.
Its original kernel stress, weighted right inverse and covector
all refer to the same center. -/
theorem exists_purchased_offset_symbol
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ u : S, u ≠ 0 → 0 < met u u)
    (J : ℕ) (rowCost inverseCost : ℝ) :
    ∃ fee : ℝ, 0 ≤ fee ∧
    ∀ {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
      (chart : NormalMeanChart S q F e σ), chart.metric = (fun _ ↦ met) →
    ∀ (Z : Set Model), Z ⊆ chart.domain →
    ∀ (t : Pos), (t:ℝ) ≤ 1 →
    (∀ x ∈ Z, FullMetricRowJetPrice met (J+513) inverseCost (chart.row x)) →
    WeightedJetBound J t Z (fderiv ℝ chart.row) rowCost →
    ∀ (z v : Model) (d : Pos), (d:ℝ) ≤ t → segment ℝ z (z+(d:ℝ) • v) ⊆ Z →
      let proj := fun y ↦ metricKernelProjection (chart.metric y) (chart.row y)
      let lift := fun y ↦ metricRowRightInverse (chart.metric y) (chart.row y)
      (1 ≤ J → ∀ (ξ β : StrongDual ℝ Model) (Q : S), Q ∈ (chart.row z).ker →
        let read := mixedStressCovector chart.stress ξ β
        read Q = 0 →
        ∀ k ≤ J, ‖iteratedFDeriv ℝ k (fun w ↦
          (d:ℝ)⁻¹*read (proj (z+(d:ℝ) • w) Q) +
          metricRowCoefficient (chart.metric z) (chart.row z) read (fderiv ℝ chart.row z w Q)) v‖ ≤
          ‖read‖*‖Q‖*fee*((d:ℝ)/t)*(max 1 ‖v‖)^2) ∧
      (∀ p ≤ J, ∀ k ≤ J, ‖iteratedFDeriv ℝ k (fun w ↦
          (d:ℝ)⁻¹ • (lift (z+(d:ℝ) • w) - frechetTaylor lift p z ((d:ℝ) • w))) v‖ ≤
          fee*((d:ℝ)/t)^p*(max 1 ‖v‖)^(p+1)) := by
  obtain ⟨fee,nonnegative,purchase⟩ :=
    exists_purchased_moving_sections (n:=n) (M:=M) (q:=q) met positive J rowCost inverseCost
  refine ⟨fee,nonnegative,?_⟩
  intro F e σ chart fixed Z inside t unit bounds weighted z v d fit path proj lift
  obtain ⟨_,_,regular,projection,sectionRows⟩ :=
    purchase chart fixed Z inside t unit bounds weighted
  constructor
  · intro order ξ β Q null read annihilates k hk
    let P := fun y ↦ metricKernelProjection met (chart.row y)
    have same : proj = P := by
      funext y
      exact congrArg (fun a ↦ metricKernelProjection a (chart.row y)) (congrFun fixed y)
    have prices (l : ℕ) (pos : 1 ≤ l) (limit : l ≤ max J 2) (y : Model)
        (hy : y ∈ segment ℝ z (z+(d:ℝ) • v)) :
        (t:ℝ)^(l-1)*‖iteratedFDeriv ℝ l P y‖ ≤ fee := by
      rw [← same]
      exact projection l pos (by omega) y (path hy)
    have result := moving_offset_symbol_jet met positive chart.row chart.openDomain
      chart.rowSmooth chart.onto J z v t d fit fee nonnegative (path.trans inside)
      prices read Q null k hk
    rw [same,show chart.metric z = met from congrFun fixed z]
    simpa only [annihilates,sub_zero] using result
  · intro p hp k hk
    exact moving_offset_remainder_jet chart.openDomain regular.smooth J p z v t d fit
      fee nonnegative (path.trans inside)
      (fun l pos limit y hy ↦ sectionRows l pos (by omega) y (path hy)) k hk

#print axioms exists_purchased_offset_symbol
end CriticalEmbedding.Convergence
end
