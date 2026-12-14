import CriticalEmbedding.Feedback.DrawScale

/-! The original receipt caps its observation radius at one half.
Pay this restriction before choosing the failure state. The radius,
buffer and visible set then belong to the very same material chart. -/
noncomputable section
open Set Metric Filter Function Manifold MeasureTheory GlobalEmbedding.Paper
open scoped Topology ContDiff Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.MaterialHaarRoom
open CriticalEmbedding.Phase1 Convergence Installation Endpoint

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Pos" => {s : ℝ // 0 < s}

theorem material_radius_entry (stage : ℕ) :
    ∃ threshold : Pos, ∀ h : ℝ, 0 < h → h ≤ (threshold:ℝ) →
      let e := blockExponent stage
      let t := 33*h^(e/2-e/640)
      h ≤ 1 ∧ t ≤ 1/2 ∧ min t (1/2) = t ∧ t = 128*(t/128) ∧
      t/4 = 32*(t/128) ∧ 2*(t/4) = 64*(t/128) := by
  let e := blockExponent stage
  have ep : 0 < e := blockExponent_pos _
  have pp : 0 < e/2-e/640 := by linarith
  have tiny : Tendsto (fun h : ℝ => h^(e/2-e/640)) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt,Real.zero_rpow pp.ne'] using
      (Real.continuous_rpow_const pp.le).continuousAt.continuousWithinAt
        (x:=(0:ℝ)) (s:=Ioi 0)
  have small := tiny.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/66))
  obtain ⟨c,hc,ready⟩ := Metric.mem_nhdsWithin_iff.mp small
  refine ⟨⟨min 1 (c/2),lt_min one_pos (half_pos hc)⟩,?_⟩
  intro h hp bound _ t
  have hit : h ∈ Metric.ball (0:ℝ) c ∩ Ioi 0 := by
    refine ⟨?_,hp⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact (bound.trans (min_le_right ..)).trans_lt (half_lt_self hc)
  have narrow : h^(e/2-e/640) ≤ 1/66 := ready hit
  have cap : t ≤ 1/2 := by
    change 33*h^(e/2-e/640) ≤ 1/2
    linarith only [narrow]
  exact ⟨bound.trans (min_le_left ..),cap,min_eq_left cap,by ring,by ring,by ring⟩

variable {n k : ℕ} {M : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}

theorem registered_material_rows
    (N : NormalMeanChart S k F e σ) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (material : ℕ) (y : CriticalEmbedding.E n) (t r rowFee inverseFee : ℝ)
    (W active source obs : Set (CriticalEmbedding.E n))
    (u : Pos) (width : (u:ℝ) = t/128) (small : t ≤ 1/2)
    (window : W = ball y t) (radius : r = t/4) (room : active = ball y r)
    (collar : closedBall y (2*r) ⊆ source) (seen : active ⊆ obs)
    (rows : ∀ j ≤ material, PurchasedNormalRowBounds N metric j W
      (min t (1/2)) rowFee inverseFee) :
    W = ball y (128*(u:ℝ)) ∧ active = ball y (32*(u:ℝ)) ∧
    closedBall y (64*(u:ℝ)) ⊆ source ∧ ball y (32*(u:ℝ)) ⊆ obs ∧
    ∀ j ≤ material, PurchasedNormalRowBounds N metric j W
      (128*(u:ℝ)) rowFee inverseFee := by
  have outer : 128*(u:ℝ) = t := by rw [width]; ring
  have inner : 32*(u:ℝ) = r := by rw [width,radius]; ring
  have rim : 64*(u:ℝ) = 2*r := by rw [width,radius]; ring
  rw [outer,inner,rim,← room]
  rw [min_eq_left small] at rows
  exact ⟨window,rfl,collar,seen,rows⟩

#print axioms material_radius_entry
#print axioms registered_material_rows
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.MaterialHaarRoom
