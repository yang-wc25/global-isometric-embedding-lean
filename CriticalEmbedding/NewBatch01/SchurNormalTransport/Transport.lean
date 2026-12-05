import Upgrade.RankQLegalSchurDerivative

noncomputable section

open GlobalEmbedding.Upgrade Filter Topology

namespace CriticalEmbedding.NewBatch01

/-- Surjectivity of the fixed-reference Schur differential along a legal packet
gives surjectivity of the actual normal block at any operator in that pivot. -/
theorem surjective_normalBlock_comp_of_surjective_schur_fderiv_comp
    {S W X : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B C : S →L[ℝ] W) (D : X →L[ℝ] (S →L[ℝ] W))
    (hA : (rankQBlockA B C).IsInvertible)
    (hD : Function.Surjective ((fderiv ℝ (rankQSchur B) C).comp D)) :
    Function.Surjective ((rankQNormalBlock C).comp D) := by
  have hnear : ∀ᶠ C' in 𝓝 C, (rankQBlockA B C').IsInvertible :=
    (rankQBlockA_contDiff B).continuous.continuousAt.preimage_mem_nhds hA.eventually_nhds
  have hSchur := ((rankQSchur_contDiffAt B C hA).differentiableAt (by simp)).hasFDerivAt
  have hpoint (x : C.ker) (N : S →L[ℝ] W) :
      rankQNormalBlock C N x = C.rangeᗮ.orthogonalProjectionOnto
        (B.rangeᗮ.subtypeL (((fderiv ℝ (rankQSchur B) C) N) (rankQKernelProjection B x))) := by
    let k := rankQKernelProjection B (x : S)
    let u := fun C' : S →L[ℝ] W => rankQKernelGraph B C' k
    have hu : u C = (x : S) := rankQKernelGraph_projection_of_mem_ker B C hA x x.property
    let ev : (B.ker →L[ℝ] B.rangeᗮ) →L[ℝ] W :=
      B.rangeᗮ.subtypeL.comp (ContinuousLinearMap.apply ℝ B.rangeᗮ k)
    have heq : (fun C' : S →L[ℝ] W => C' (u C')) =ᶠ[𝓝 C]
        fun C' => ev (rankQSchur B C') := by
      filter_upwards [hnear] with C' hA'
      have hr : B.range.starProjection (C' (u C')) = 0 :=
        congrArg Subtype.val (rankQKernelGraph_range_block B C' hA' k)
      have hn : B.rangeᗮ.starProjection (C' (u C')) = ev (rankQSchur B C') :=
        congrArg Subtype.val (rankQKernelGraph_normal_block B C' k)
      have hsplit := B.range.starProjection_add_starProjection_orthogonal (C' (u C'))
      rw [hr, hn, zero_add] at hsplit
      exact hsplit.symm
    have hgraph : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rankQKernelGraph B) C := by
      unfold rankQKernelGraph
      have hi := hA.contDiffAt_map_inverse.comp C (rankQBlockA_contDiff B).contDiffAt
      exact contDiffAt_const.sub (contDiffAt_const.clm_comp
        (hi.clm_comp (rankQBlockN_contDiff B).contDiffAt))
    have hd : DifferentiableAt ℝ u C :=
      (hgraph.clm_apply (g := fun _ => k) contDiffAt_const).differentiableAt (by simp)
    have hl := (hasFDerivAt_id C).clm_apply hd.hasFDerivAt
    have hr := ev.hasFDerivAt.comp C hSchur
    have hval := DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq heq)) N
    change C ((fderiv ℝ u C) N) + N (u C) = ev (((fderiv ℝ (rankQSchur B) C) N)) at hval
    have hzero : C.rangeᗮ.orthogonalProjectionOnto (C ((fderiv ℝ u C) N)) = 0 :=
      C.range.orthogonalProjectionOnto_orthogonal_apply_eq_zero ⟨_, rfl⟩
    have hproj := congrArg C.rangeᗮ.orthogonalProjectionOnto hval
    rw [map_add, hzero, zero_add, hu] at hproj
    exact hproj
  intro Y
  obtain ⟨N, hN⟩ := rankQNormalBlock_surjective C Y
  obtain ⟨a, ha⟩ := hD ((fderiv ℝ (rankQSchur B) C) N)
  change (fderiv ℝ (rankQSchur B) C) (D a) = _ at ha
  refine ⟨a, ?_⟩
  rw [← hN]
  apply ContinuousLinearMap.ext
  intro x
  change rankQNormalBlock C (D a) x = rankQNormalBlock C N x
  rw [hpoint x (D a), hpoint x N, ha]

end CriticalEmbedding.NewBatch01
