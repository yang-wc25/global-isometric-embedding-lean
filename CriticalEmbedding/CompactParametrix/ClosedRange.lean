module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-! The left compact-parametrix error bounds the operator below on the orthogonal
complement of its kernel. The restricted and unrestricted maps have the same range. -/

@[expose] public section

namespace CriticalEmbedding.CompactParametrix

open Filter Submodule Topology

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A compact left error precludes unit vectors in the orthogonal complement of the
kernel whose images tend to zero. -/
theorem exists_antilipschitz_kerOrthogonal_of_compact_leftError
    (T : E →L[𝕜] F) (S : F →L[𝕜] E)
    (hL : IsCompactOperator (ContinuousLinearMap.id 𝕜 E - S.comp T)) :
    ∃ K, AntilipschitzWith K (T.domRestrict T.kerᗮ) := by
  by_contra h
  obtain ⟨ε, -, hε, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hsmall (n : ℕ) : ∃ x : T.kerᗮ, ‖x‖ = 1 ∧ ‖T (x : E)‖ < ε n := by
    by_contra! hbound
    refine h ⟨⟨(ε n)⁻¹, (inv_pos.mpr (hε n)).le⟩, ?_⟩
    apply antilipschitz_of_bound_of_norm_one (𝕜 := 𝕜)
    intro x hx
    change 1 ≤ (ε n)⁻¹ * ‖T (x : E)‖
    calc
      1 = (ε n)⁻¹ * ε n := (inv_mul_cancel₀ (hε n).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbound x hx) (inv_pos.mpr (hε n)).le
  choose x hx hTx using hsmall
  have hTlim : Tendsto (fun n ↦ T (x n : E)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (hTx n).le) hlim
  let L := ContinuousLinearMap.id 𝕜 E - S.comp T
  obtain ⟨C, hC, himg⟩ := hL.image_closedBall_subset_compact 1
  have hmem (n : ℕ) : L (x n : E) ∈ C :=
    himg ⟨(x n : E), by simpa [Metric.mem_closedBall, dist_zero_right] using (hx n).le, rfl⟩
  obtain ⟨y, -, ψ, hψ, hLy⟩ := hC.tendsto_subseq hmem
  have hTψ : Tendsto (fun n ↦ T (x (ψ n) : E)) atTop (𝓝 0) :=
    hTlim.comp hψ.tendsto_atTop
  have hSTψ := (S.continuous.tendsto 0).comp hTψ
  have hxy : Tendsto (fun n ↦ (x (ψ n) : E)) atTop (𝓝 y) := by
    simpa [L, Function.comp_def] using hLy.add hSTψ
  have hyT : T y = 0 := tendsto_nhds_unique ((T.continuous.tendsto y).comp hxy) hTψ
  have hyOrth : y ∈ T.kerᗮ :=
    T.ker.isClosed_orthogonal.mem_of_tendsto hxy (Eventually.of_forall fun n ↦ (x (ψ n)).2)
  have hy0 : y = 0 := Submodule.disjoint_def.mp T.ker.orthogonal_disjoint y hyT hyOrth
  have hynorm : ‖y‖ = 1 := by
    apply tendsto_nhds_unique hxy.norm
    exact tendsto_const_nhds.congr fun n ↦ (hx (ψ n)).symm
  simp [hy0] at hynorm

/-- The range of a map with compact left parametrix error on a Hilbert source is
closed, including when the kernel or its orthogonal complement is zero. -/
theorem isClosed_range_of_compact_leftError [CompleteSpace E]
    (T : E →L[𝕜] F) (S : F →L[𝕜] E)
    (hL : IsCompactOperator (ContinuousLinearMap.id 𝕜 E - S.comp T)) :
    IsClosed (T.range : Set F) := by
  obtain ⟨K, hK⟩ := exists_antilipschitz_kerOrthogonal_of_compact_leftError T S hL
  have hrange : (T.domRestrict T.kerᗮ).range = T.range := by
    rw [ContinuousLinearMap.toLinearMap_domRestrict, LinearMap.range_domRestrict,
      Submodule.map_eq_range_iff]
    exact T.ker.isCompl_orthogonal.symm.codisjoint
  rw [← hrange]
  exact hK.isClosed_range (T.domRestrict T.kerᗮ).uniformContinuous

end CriticalEmbedding.CompactParametrix
