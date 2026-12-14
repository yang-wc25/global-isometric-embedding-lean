import CriticalEmbedding.Convergence.PhysicalGridCutoffJets
import CriticalEmbedding.Feedback.ActiveTaylorValue

/-!
# A weighted Taylor value on the physical grid

Use the prescribed finite stencil and the actual cardinal masks. At
each point the active overlap pays for the maximal weight. Both
covariant slots are read at that point in the selected cell's chart.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Smoothing Installation Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance gridValueFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance gridValueFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Pos" => {x : ℝ // 0 < x}

variable (ag : BufferedScalarAtlas idx n M) (c : idx → CriticalEmbedding.E n) (s : Pos)
  (o : idx → CriticalEmbedding.E n) (mesh : Pos) (box : Finset (Fin n → ℤ))
  (stencil : ∀ j x, x ∈ tsupport (ag.part j) →
    gridCardinalStencil (nativeChart (ag.nativeCharts c s j) (o j) mesh x) ⊆ box)

local notation "Cells" => (Finset.univ ×ˢ box : Finset (idx × (Fin n → ℤ)))
local notation "gridCount" => (Fintype.card idx * 2^n : ℕ)

/-- A positive maximum among all cells, with a bound using only the
active overlap. Existence of a cell follows from the observed point. -/
theorem physical_grid_maximal_cell (x : M) :
    let P := physicalGridPartition ag c s o mesh box stencil
    ∃ a : Cells, 0 < P a x ∧ (∀ d, P d x ≤ P a x) ∧
      1 ≤ (gridCount:ℝ) * P a x ∧
      x ∈ tsupport (ag.part a.val.1) ∧
      x ∈ nativeGridWindow (ag.nativeCharts c s a.val.1)
        (ag.nativeCharts c s a.val.1).source (o a.val.1) mesh a.val.2 ∧
      ag.nativeCharts c s a.val.1 x ∈
        physicalGridSourceBody ag c s o mesh a.val.1 a.val.2 := by
  classical
  intro P
  have spec := physicalGridPartition_spec ag c s o mesh box stencil
  obtain ⟨d,positive⟩ := P.exists_pos_of_mem (mem_univ x)
  obtain ⟨a,_,top⟩ := Finset.exists_max_image (Finset.univ : Finset ↥Cells)
    (fun t ↦ P t x) ⟨d,Finset.mem_univ d⟩
  have maximal (t : Cells) : P t x ≤ P a x := top t (Finset.mem_univ t)
  have pos : 0 < P a x := positive.trans_le (maximal d)
  have mass : ∑ t ∈ P.fintsupport x, P t x = 1 := by
    have full : ∑ t, P t x = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using P.sum_eq_one (mem_univ x)
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) ?_) full
    intro t _ absent
    by_contra nz
    exact absent ((P.mem_fintsupport_iff x t).mpr (subset_tsupport (P t) nz))
  have paid : 1 ≤ (gridCount:ℝ) * P a x := by
    calc
      1 = ∑ t ∈ P.fintsupport x, P t x := mass.symm
      _ ≤ ∑ _t ∈ P.fintsupport x, P a x := Finset.sum_le_sum (fun t _ ↦ maximal t)
      _ = ((P.fintsupport x).card:ℝ) * P a x := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (spec.2.2.1 x)) pos.le
  have support : x ∈ tsupport (P a) := subset_tsupport (P a) pos.ne'
  have mask : x ∈ tsupport (physicalGridMask ag c s o mesh a.val.1 a.val.2) := by
    rw [← spec.1 a]
    exact support
  exact ⟨a,pos,maximal,paid,spec.2.2.2 a support,spec.2.1 a support,⟨x,mask,rfl⟩⟩

private theorem weighted_grid_value {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T L w B : ℝ} (one : 1 ≤ T) (pos : 0 < w) (paid : 1 ≤ L*w)
    (q r : V) (transport : ‖q‖ ≤ ‖r‖ * T^2) (heavy : B < ‖q‖) :
    B / (T^2 * L) < ‖w • r‖ := by
  have live : 0 < L := by
    apply lt_of_not_ge
    intro h
    exact (not_le_of_gt zero_lt_one) (paid.trans (mul_nonpos_of_nonpos_of_nonneg h pos.le))
  apply (div_lt_iff₀ (mul_pos (pow_pos (zero_lt_one.trans_le one) 2) live)).mpr
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos]
  calc
    _ < ‖r‖ * T^2 := heavy.trans_le transport
    _ ≤ (‖r‖ * T^2) * (L*w) :=
      le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (sq_nonneg _)) paid
    _ = _ := by ring

/-- The maximal cell depends on the given partition and the point. The
same cell reads every history of the original map, including its actual
partition factor. Its whole native ball lies in the observation set. -/
theorem exists_grid_taylor_value (hs : (s:ℝ) ≤ 1) (i : idx) (z : X)
    (inside : z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius) :
    let x := (ag.nativeCharts c s i).symm z
    let P := physicalGridPartition ag c s o mesh box stencil
    ∃ a : Cells, 0 < P a x ∧ (∀ d, P d x ≤ P a x) ∧
      1 ≤ (gridCount:ℝ) * P a x ∧
      let j := a.val.1
      let e := ag.nativeCharts c s j
      x ∈ tsupport (ag.part j) ∧
      x ∈ nativeGridWindow e e.source (o j) mesh a.val.2 ∧ e.symm (e x) = x ∧
      e x ∈ physicalGridSourceBody ag c s o mesh j a.val.2 ∧
      Metric.ball (e x) ag.radius ⊆ ag.observationSet c s j ∧
      (∀ (S : TensorSection (I := IM) (M := M)) (B : ℝ),
        B < ‖chartTensorField (ag.nativeCharts c s i) S z‖ →
        B / (ag.activeTaylorPrice^2 * (gridCount:ℝ)) <
          ‖P a x • chartTensorField e S (e x)‖) ∧
      ∀ (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
        (σ : ℝ) (F : M → CriticalEmbedding.E (criticalDim n)) (B : ℝ),
        B < ‖chartHistoryTensor g σ F (ag.nativeCharts c s i) z‖ →
        B / (ag.activeTaylorPrice^2 * (gridCount:ℝ)) <
          ‖P a x • chartHistoryTensor g σ F e (e x)‖ := by
  intro x P
  obtain ⟨a,pos,maximal,paid,active,room,body⟩ :=
    physical_grid_maximal_cell ag c s o mesh box stencil x
  refine ⟨a,pos,maximal,paid,?_⟩
  intro j e
  have ball : Metric.ball (e x) ag.radius ⊆ ag.observationSet c s j := by
    have radius : 2 * (ag.radius/2) = ag.radius := by ring
    have window := ag.ball_subset_native_window c s j active (b := ag.radius/2) radius.le
    rw [radius] at window
    exact fun _ h ↦ ag.native_window_subset_cutoff c s hs j (subset_closure (window h))
  have hit := ag.native_window_subset_cutoff c s hs i (subset_closure inside)
  refine ⟨active,room,e.left_inv room.1,body,ball,?_,?_⟩
  · intro S B heavy
    exact weighted_grid_value ag.one_le_activeTaylorPrice pos paid
      (chartTensorField (ag.nativeCharts c s i) S z) (chartTensorField e S (e x))
      (ag.active_tensor_value_le c s hs i z hit j active S) heavy
  intro g σ F B heavy
  have bound := ag.active_tensor_value_le c s hs i z hit j active (originalResidual g F)
  refine weighted_grid_value ag.one_le_activeTaylorPrice pos paid
    (chartHistoryTensor g σ F (ag.nativeCharts c s i) z) (chartHistoryTensor g σ F e (e x)) ?_ heavy
  simp only [chartHistoryTensor,Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left bound (norm_nonneg _)

#print axioms physical_grid_maximal_cell
#print axioms exists_grid_taylor_value

end CriticalEmbedding.Convergence
end
