import CriticalEmbedding.SignedPencils.P04.PhysicalShapePhaseWindow
import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds
import Mathlib.Analysis.Normed.Module.DoubleDual

/-! Finite-order estimates for the weighted right inverse and both linear
readers on a fixed compact family of surjective rows. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function CriticalEmbedding.Phase1 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Coefficients.Continuation
open scoped Classical ContDiff Topology

/-- Reading an operator against every continuous linear demand preserves
its operator norm, also when either of its spaces is zero. -/
private def fullDemandPullbackIsometry (X S : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] :
    (X →L[ℝ] S) →ₗᵢ[ℝ] (StrongDual ℝ S →L[ℝ] StrongDual ℝ X) := by
  let e := NormedSpace.inclusionInDoubleDualLi (E := S) ℝ
  refine { (ContinuousLinearMap.compL ℝ X S ℝ).flip.toLinearMap with norm_map' := ?_ }
  intro T
  change ‖(ContinuousLinearMap.compL ℝ X S ℝ).flip T‖ = ‖T‖
  have same : (ContinuousLinearMap.compL ℝ X S ℝ).flip T =
      (e.toContinuousLinearMap.comp T).flip := by
    ext demand x
    rfl
  rw [same, ContinuousLinearMap.opNorm_flip, e.norm_toContinuousLinearMap_comp]

variable {S₁ N₁ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁]
  [FiniteDimensional ℝ S₁] [NormedAddCommGroup N₁] [InnerProductSpace ℝ N₁] [FiniteDimensional ℝ N₁]

/-- The two linear operators that act on an arbitrary full stress demand.
The first gives the actual row coefficient. The second restricts the same
demand to the weighted kernel projection. -/
def completeMeanReaders (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (F : S₁→L[ℝ] N₁) :
    (StrongDual ℝ S₁→L[ℝ] StrongDual ℝ N₁) × (StrongDual ℝ S₁→L[ℝ] StrongDual ℝ S₁) :=
  ((ContinuousLinearMap.compL ℝ N₁ S₁ ℝ).flip (metricRowRightInverse metric F),
   (ContinuousLinearMap.compL ℝ S₁ S₁ ℝ).flip (metricKernelProjection metric F))

theorem completeMeanReaders_apply (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (F : S₁→L[ℝ] N₁) (demand : StrongDual ℝ S₁) :
    (completeMeanReaders metric F).1 demand=metricRowCoefficient metric F demand ∧
    (completeMeanReaders metric F).2 demand=demand.comp (metricKernelProjection metric F) :=
  ⟨rfl,rfl⟩

private theorem completeMeanReaders_smooth (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) :
    ContDiffOn ℝ ∞ (completeMeanReaders metric) {F : S₁→L[ℝ] N₁ | Surjective F} := by
  let U : Set (S₁→L[ℝ] N₁) := {F | Surjective F}
  have first : ContDiffOn ℝ ∞ (metricRowRightInverse metric : (S₁→L[ℝ] N₁)→N₁→L[ℝ] S₁) U :=
    fun F h => (metricRowRightInverse_smooth metric positive F h).contDiffWithinAt
  have second : ContDiffOn ℝ ∞ (metricKernelProjection metric : (S₁→L[ℝ] N₁)→S₁→L[ℝ] S₁) U :=
    contDiffOn_metricKernelProjection (fun _ : S₁→L[ℝ] N₁ => metric) id
      contDiffOn_const contDiff_id.contDiffOn (fun _ _ => positive) (fun _ h => h)
  let pullRow := fullDemandPullbackIsometry N₁ S₁
  let pullKernel := fullDemandPullbackIsometry S₁ S₁
  change ContDiffOn ℝ ∞ (fun F : S₁ →L[ℝ] N₁ =>
    (pullRow (metricRowRightInverse metric F), pullKernel (metricKernelProjection metric F))) U
  exact (pullRow.contDiff.comp_contDiffOn first).prodMk
    (pullKernel.contDiff.comp_contDiffOn second)

/-- In every order the complete readers retain the larger of the two
operator jet norms, since each dual pullback is an isometry. -/
theorem norm_iteratedFDeriv_completeMeanReaders
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q : S₁, Q ≠ 0 → 0 < metric Q Q)
    (F : S₁ →L[ℝ] N₁) (onto : Surjective F) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (completeMeanReaders metric) F‖ =
      max ‖iteratedFDeriv ℝ k (metricRowRightInverse metric) F‖
        ‖iteratedFDeriv ℝ k (metricKernelProjection metric) F‖ := by
  let A := S₁ →L[ℝ] N₁
  let U : Set A := {T | Surjective T}
  have opened : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  let R : A → N₁ →L[ℝ] S₁ := metricRowRightInverse metric
  let proj : A → S₁ →L[ℝ] S₁ := metricKernelProjection metric
  have dr : ContDiffAt ℝ ∞ R F := metricRowRightInverse_smooth metric positive F onto
  have sp : ContDiffOn ℝ ∞ proj U :=
    contDiffOn_metricKernelProjection (fun _ : A => metric) id contDiffOn_const contDiff_id.contDiffOn
      (fun _ _ => positive) (fun _ h => h)
  have dp : ContDiffAt ℝ ∞ proj F := sp.contDiffAt (opened.mem_nhds onto)
  let pullRow := fullDemandPullbackIsometry N₁ S₁
  let pullKernel := fullDemandPullbackIsometry S₁ S₁
  have drow : ContDiffAt ℝ ∞ (pullRow ∘ R) F := pullRow.contDiff.contDiffAt.comp F dr
  have dkernel : ContDiffAt ℝ ∞ (pullKernel ∘ proj) F := pullKernel.contDiff.contDiffAt.comp F dp
  have hk : (k : ℕ∞ω) ≤ ∞ := by simp
  change ‖iteratedFDeriv ℝ k (fun T : A => ((pullRow ∘ R) T, (pullKernel ∘ proj) T)) F‖ =
    max ‖iteratedFDeriv ℝ k R F‖ ‖iteratedFDeriv ℝ k proj F‖
  exact (congrArg norm (iteratedFDeriv_prodMk drow dkernel hk)).trans
    ((ContinuousMultilinearMap.opNorm_prod _ _).trans
      (congrArg₂ max (pullRow.norm_iteratedFDeriv_comp_left dr hk)
        (pullKernel.norm_iteratedFDeriv_comp_left dp hk)))

/-- A uniform operator price for the two readers automatically applies to
every later demand by multiplication by its norm. -/
def FullMeanReaderJetPrice (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (order : ℕ) (price : ℝ)
    (F : S₁→L[ℝ] N₁) : Prop :=
  ‖metricKernelProjection metric F‖≤price ∧
  (∀ k≤order,‖iteratedFDeriv ℝ k (metricKernelProjection metric : (S₁→L[ℝ] N₁)→S₁→L[ℝ] S₁) F‖≤price) ∧
  (∀ demand : StrongDual ℝ S₁,‖metricRowCoefficient metric F demand‖≤price*‖demand‖ ∧
    ‖demand.comp (metricKernelProjection metric F)‖≤price*‖demand‖) ∧
  ∀ k≤order,‖iteratedFDeriv ℝ k (completeMeanReaders metric : (S₁→L[ℝ] N₁)→_) F‖≤price

/-- Price the complete readers on the fixed compact set at the requested
order. Their dual pullbacks recover the inverse and projection jets at the
same price. The open surjective locus supplies the boundary derivatives. -/
theorem compact_full_row_reader_bounds
    (tube : Set (S₁ →L[ℝ] N₁)) (kt : IsCompact tube)
    (ontoTube : ∀ F ∈ tube, Surjective F)
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q : S₁, Q ≠ 0 → 0 < metric Q Q) (order : ℕ) :
    ∃ price > (0 : ℝ), ∀ F ∈ tube,
      (∀ k ≤ order, ‖iteratedFDeriv ℝ k
        (metricRowRightInverse metric : (S₁ →L[ℝ] N₁) → N₁ →L[ℝ] S₁) F‖ ≤ price) ∧
      FullMeanReaderJetPrice metric order price F := by
  classical
  let A := S₁ →L[ℝ] N₁
  let U : Set A := {F | Surjective F}
  have opened : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have sub : tube ⊆ U := fun F hF => ontoTube F hF
  let readers := completeMeanReaders (N₁:=N₁) metric
  have sm : ContDiffOn ℝ ∞ readers U := completeMeanReaders_smooth (N₁:=N₁) metric positive
  obtain ⟨price,hprice,jets⟩ := compactChartFiniteOrders (I := Unit) (E := A) order (fun _ => readers)
    (fun _ => tube) (fun _ => U) (fun _ => kt) (fun _ => opened) (fun _ => sub)
    (fun _ => sm.of_le (by simp))
  refine ⟨price,hprice,?_⟩
  intro F member
  have priced (k : ℕ) (hk : k ≤ order) :
      ‖iteratedFDeriv ℝ k (completeMeanReaders metric) F‖ ≤ price := jets () k hk F member
  have parts (k : ℕ) (hk : k ≤ order) :
      ‖iteratedFDeriv ℝ k (metricRowRightInverse metric) F‖ ≤ price ∧
      ‖iteratedFDeriv ℝ k (metricKernelProjection metric) F‖ ≤ price := by
    have bound := priced k hk
    rwa [norm_iteratedFDeriv_completeMeanReaders metric positive F (ontoTube F member) k,
      max_le_iff] at bound
  refine ⟨fun k hk => (parts k hk).1, ?_⟩
  refine ⟨?_, fun k hk => (parts k hk).2, ?_, priced⟩
  · simpa only [norm_iteratedFDeriv_zero] using (parts 0 (Nat.zero_le _)).2
  · have b₀ : ‖completeMeanReaders metric F‖≤price := by
      simpa only [norm_iteratedFDeriv_zero] using priced 0 (Nat.zero_le _)
    intro demand
    obtain ⟨coef,res⟩ := completeMeanReaders_apply metric F demand
    rw [←coef,←res]
    change max ‖(completeMeanReaders metric F).1‖ ‖(completeMeanReaders metric F).2‖≤price at b₀
    have first : ‖(completeMeanReaders metric F).1‖≤price := (le_max_left _ _).trans b₀
    have second : ‖(completeMeanReaders metric F).2‖≤price := (le_max_right _ _).trans b₀
    exact ⟨((completeMeanReaders metric F).1.le_opNorm demand).trans
      (mul_le_mul_of_nonneg_right first (norm_nonneg _)),
      ((completeMeanReaders metric F).2.le_opNorm demand).trans
      (mul_le_mul_of_nonneg_right second (norm_nonneg _))⟩

#print axioms completeMeanReaders
#print axioms completeMeanReaders_apply
#print axioms norm_iteratedFDeriv_completeMeanReaders
#print axioms FullMeanReaderJetPrice
#print axioms compact_full_row_reader_bounds

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
