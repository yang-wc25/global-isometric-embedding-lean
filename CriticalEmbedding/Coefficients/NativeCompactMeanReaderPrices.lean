import CriticalEmbedding.SignedPencils.P04.PhysicalShapePhaseWindow
import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds

/-! Finite-order estimates for the weighted right inverse and both linear
readers on a fixed compact family of surjective rows. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function CriticalEmbedding.Phase1 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Coefficients.Continuation
open scoped Classical ContDiff Topology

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
  exact (((ContinuousLinearMap.compL ℝ N₁ S₁ ℝ).flip.contDiff.comp_contDiffOn first).prodMk
    ((ContinuousLinearMap.compL ℝ S₁ S₁ ℝ).flip.contDiff.comp_contDiffOn second))

/-- A uniform operator price for the two readers automatically applies to
every later demand by multiplication by its norm. -/
def FullMeanReaderJetPrice (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (order : ℕ) (price : ℝ)
    (F : S₁→L[ℝ] N₁) : Prop :=
  ‖metricKernelProjection metric F‖≤price ∧
  (∀ k≤order,‖iteratedFDeriv ℝ k (metricKernelProjection metric : (S₁→L[ℝ] N₁)→S₁→L[ℝ] S₁) F‖≤price) ∧
  (∀ demand : StrongDual ℝ S₁,‖metricRowCoefficient metric F demand‖≤price*‖demand‖ ∧
    ‖demand.comp (metricKernelProjection metric F)‖≤price*‖demand‖) ∧
  ∀ k≤order,‖iteratedFDeriv ℝ k (completeMeanReaders metric : (S₁→L[ℝ] N₁)→_) F‖≤price

/-- Price the entire compact set of rows at the requested order. The open
surjective locus supplies the derivatives even at the boundary of the set. -/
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
  let R : A→N₁→L[ℝ] S₁ := metricRowRightInverse metric
  have smooth : ContDiffOn ℝ ∞ R U := fun F hF =>
    (metricRowRightInverse_smooth metric positive F hF).contDiffWithinAt
  let proj : A→S₁→L[ℝ] S₁ := metricKernelProjection metric
  have sp : ContDiffOn ℝ ∞ proj U :=
    contDiffOn_metricKernelProjection (fun _ : A => metric) id contDiffOn_const contDiff_id.contDiffOn
      (fun _ _ => positive) (fun _ h => h)
  let readers := completeMeanReaders (N₁:=N₁) metric
  have sm : ContDiffOn ℝ ∞ readers U := completeMeanReaders_smooth (N₁:=N₁) metric positive
  let joint := fun F : A => (R F,(proj F,readers F))
  have sj : ContDiffOn ℝ ∞ joint U := smooth.prodMk (sp.prodMk sm)
  obtain ⟨price,hprice,jets⟩ := compactChartFiniteOrders (I := Unit) (E := A) order (fun _ => joint)
    (fun _ => tube) (fun _ => U) (fun _ => kt) (fun _ => opened) (fun _ => sub)
    (fun _ => sj.of_le (by simp))
  refine ⟨price,hprice,?_⟩
  intro F member
  have nh := opened.mem_nhds (sub member)
  have dr := smooth.contDiffAt nh
  have dp := sp.contDiffAt nh
  have dm := sm.contDiffAt nh
  have parts (k : ℕ) (hk : k ≤ order) :
      ‖iteratedFDeriv ℝ k R F‖ ≤ price ∧
        ‖iteratedFDeriv ℝ k proj F‖ ≤ price ∧
        ‖iteratedFDeriv ℝ k readers F‖ ≤ price := by
    have bound : ‖iteratedFDeriv ℝ k (fun T : A => (R T,(proj T,readers T))) F‖ ≤ price :=
      jets () k hk F member
    rw [iteratedFDeriv_prodMk dr (dp.prodMk dm) (by simp : (k:ℕ∞ω)≤∞),
      iteratedFDeriv_prodMk dp dm (by simp : (k:ℕ∞ω)≤∞)] at bound
    simpa only [ContinuousMultilinearMap.opNorm_prod,max_le_iff] using bound
  constructor
  · exact fun k hk => (parts k hk).1
  · have pn : ‖proj F‖≤price := by
      simpa only [norm_iteratedFDeriv_zero] using (parts 0 (Nat.zero_le _)).2.1
    refine ⟨pn,fun k hk => (parts k hk).2.1,?_,?_⟩
    · have b₀ : ‖completeMeanReaders metric F‖≤price := by
        simpa only [norm_iteratedFDeriv_zero] using (parts 0 (Nat.zero_le _)).2.2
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
    · intro k hk
      exact (parts k hk).2.2

#print axioms completeMeanReaders
#print axioms completeMeanReaders_apply
#print axioms FullMeanReaderJetPrice
#print axioms compact_full_row_reader_bounds

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
