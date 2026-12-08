import CriticalEmbedding.SignedPencils.P04.JointShapeSchurOpening

/-! # Move a whole ordinary angular chart with its physical shape

A single correction in four angular pivot coordinates equates the Schur
value of the perturbed pencil to that of the reference pencil. The change
of angular variables is the identity on the entire reference slice and
preserves the true kernel dimension throughout a neighborhood.
-/

noncomputable section
open Filter Topology Module Set GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1
open scoped InnerProductSpace ContDiff

namespace CriticalEmbedding.SignedPencils.P04

/-- Identify the actual level sets of two nearby submersions by changing
only a fixed complement of the angular kernel. -/
theorem exists_smooth_schur_level_identification {Y P A : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (S : Y × P → A) (y₀ : Y) (p₀ : P) (D : P →L[ℝ] A) (hd : Function.Surjective D)
    (hs : ∀ᶠ z in 𝓝 (y₀,p₀), ContDiffAt ℝ ∞ S z)
    (hD : HasFDerivAt (fun w => S (y₀,p₀+w)) D 0) :
    ∃ θ : Y × P → P, (fun p => θ (y₀,p)) =ᶠ[𝓝 p₀] id ∧
      ∀ᶠ z in 𝓝 (y₀,p₀), ContDiffAt ℝ ∞ θ z ∧ S (z.1,θ z) = S (y₀,z.2) ∧
        (fderiv ℝ (fun p => θ (z.1,p)) z.2).IsInvertible := by
  obtain ⟨R,hR⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)
  let o := (y₀,p₀)
  let src := fun z : (Y × P) × A => (z.1.1,z.1.2+R z.2)
  let ref := fun z : (Y × P) × A => (y₀,z.1.2)
  let F := fun z : (Y × P) × A => S (src z) - S (ref z)
  have hsrc : ContDiff ℝ ∞ src := (contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).add (R.contDiff.comp contDiff_snd))
  have href : ContDiff ℝ ∞ ref := contDiff_const.prodMk (contDiff_snd.comp contDiff_fst)
  have hsrc₀ : src (o,0) = o := by simp [src,o]
  have href₀ : ref (o,0) = o := rfl
  have hs' : ∀ᶠ z in 𝓝 (o,(0:A)), ContDiffAt ℝ ∞ F z := by
    have h1 := hsrc.continuous.continuousAt (x := (o,(0:A)))
    have h2 := href.continuous.continuousAt (x := (o,(0:A)))
    have sourceNear : ∀ᶠ z in 𝓝 (src (o,(0:A))), ContDiffAt ℝ ∞ S z := by
      rw [hsrc₀]
      exact hs
    have referenceNear : ∀ᶠ z in 𝓝 (ref (o,(0:A))), ContDiffAt ℝ ∞ S z := by
      rw [href₀]
      exact hs
    filter_upwards [h1.tendsto.eventually sourceNear,h2.tendsto.eventually referenceNear] with z hz₁ hz₂
    exact (hz₁.comp z hsrc.contDiffAt).sub (hz₂.comp z href.contDiffAt)
  have hder : HasFDerivAt (fun v => F (o,v)) (ContinuousLinearMap.id ℝ A) 0 := by
    have hd' : HasFDerivAt (fun w => S (y₀,p₀+w)) D (R 0) := by simpa only [map_zero] using hD
    simpa only [F,src,ref,o,Function.comp_def,hR] using ((hd'.comp 0 R.hasFDerivAt).sub_const (S (y₀,p₀)))
  have hi : HasFDerivAt (fun v : A => (o,v)) (ContinuousLinearMap.inr ℝ (Y × P) A) 0 :=
    (hasFDerivAt_const o (0:A)).prodMk (hasFDerivAt_id 0)
  have hiv : (fderiv ℝ F (o,0) ∘L ContinuousLinearMap.inr ℝ (Y × P) A).IsInvertible := by
    rw [((hs'.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp 0 hi).unique hder]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  let g := hs'.self_of_nhds.implicitFunction (by simp) hiv
  have hg₀ : g o = 0 := hs'.self_of_nhds.implicitFunction_apply_self (by simp) hiv
  have hg := hs'.self_of_nhds.contDiffAt_implicitFunction (by simp) hiv
  have hF₀ : F (o,0) = 0 := by simp [F,hsrc₀,href₀]
  have he : ∀ᶠ z in 𝓝 o, F (z,g z) = 0 := by
    simpa only [hF₀] using hs'.self_of_nhds.eventually_apply_implicitFunction (by simp) hiv
  have hg' := smoothNear_implicit_branch F g o (by simpa only [hg₀] using hs') hg
    (by simpa only [hg₀] using hiv) he
  let θ := fun z : Y × P => z.2 + R (g z)
  have hθ := hg'.mono fun z hz => (show ContDiffAt ℝ ∞ θ z from contDiffAt_snd.add (R.contDiff.contDiffAt.comp z hz))
  have huniq := hs'.self_of_nhds.eventually_apply_eq_iff_implicitFunction (by simp) hiv
  have hconst : Tendsto (fun p : P => ((y₀,p),(0:A))) (𝓝 p₀) (𝓝 (o,0)) :=
    (continuous_const.prodMk continuous_id |>.prodMk continuous_const).continuousAt
  have hrefθ : (fun p => θ (y₀,p)) =ᶠ[𝓝 p₀] id := by
    filter_upwards [hconst.eventually huniq] with p hp
    have hp₀ : F ((y₀,p),0) = F (o,0) := by simp [hF₀,F,src,ref]
    have hgp : g (y₀,p) = 0 := hp.mp hp₀
    simp [θ,hgp]
  let Dθ := fun z : Y × P => fderiv ℝ θ z ∘L ContinuousLinearMap.inr ℝ Y P
  have hDθ : ContinuousAt Dθ o := (hθ.self_of_nhds.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have hpart (z : Y × P) (h : ContDiffAt ℝ ∞ θ z) :
      HasFDerivAt (fun p => θ (z.1,p)) (Dθ z) z.2 :=
    (h.differentiableAt (by simp)).hasFDerivAt.comp
      (f:=fun p : P => (z.1,p)) (g:=θ) z.2 (hasFDerivAt_prodMk_right (𝕜:=ℝ) z.1 z.2)
  have hid : Dθ o = ContinuousLinearMap.id ℝ P :=
    (hpart o hθ.self_of_nhds).unique ((hasFDerivAt_id p₀).congr_of_eventuallyEq hrefθ)
  have hi₀ : (Dθ o).IsInvertible := by rw [hid]; exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  refine ⟨θ,hrefθ,?_⟩
  filter_upwards [hθ,he,hDθ.eventually hi₀.eventually_nhds] with z hz he hi
  exact ⟨hz,sub_eq_zero.mp he,(hpart z hz).fderiv.symm ▸ hi⟩

variable {V S N P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Near any marked transverse point, the change of angular coordinate in
the original projective chart preserves the true corank for every nearby
physical shape. Both sides of the identity use their own stress kernels. -/
theorem exists_moving_angular_host (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ : S →L[ℝ] N)
    (hC : Function.Surjective C₀) (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (p₀ : P)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ (chart (1,p₀)))).comp
      ((mixedStressRieszPencil j C₀).comp (chart.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ P))))) :
    ∃ θ : (S →L[ℝ] N) × P → P, (fun p => θ (C₀,p)) =ᶠ[𝓝 p₀] id ∧
      ∀ᶠ z in 𝓝 (C₀,p₀), Function.Surjective z.1 ∧ ContDiffAt ℝ ∞ θ z ∧
        (fderiv ℝ (fun p => θ (z.1,p)) z.2).IsInvertible ∧
        finrank ℝ (mixedStressPencil j z.1 (chart (1,θ z))).ker =
          finrank ℝ (mixedStressPencil j C₀ (chart (1,z.2))).ker := by
  let u := fun p : P => chart (1,p)
  let D := chart.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ P)
  let B := mixedStressRieszPencil j C₀ (u p₀)
  let F := fun z : (S →L[ℝ] N) × P => shapeTrivializedPencil j C₀ z.1 (u z.2)
  let W := fun z => rankQSchur B (F z)
  have hu : ContDiff ℝ ∞ u := chart.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hF₀ (p : P) : F (C₀,p) = mixedStressRieszPencil j C₀ (u p) := shapeTrivializedPencil_self _ _ _
  have hinc (v : P) : F (C₀,p₀+v) = B + ((mixedStressRieszPencil j C₀).comp D) v := by
    rw [hF₀]
    have h : u (p₀+v) = u p₀+D v := by
      change chart (1,p₀+v) = chart (1,p₀) + chart (0,v)
      rw [← map_add]; simp
    rw [h,map_add]
    rfl
  have hi₀ : (rankQBlockA C₀ C₀).IsInvertible := by rw [rankQBlockA_self]; exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hshape : ∀ᶠ z in 𝓝 (C₀,p₀), (rankQBlockA C₀ z.1).IsInvertible :=
    ((rankQBlockA_contDiff C₀).continuous.comp continuous_fst).continuousAt.eventually hi₀.eventually_nhds
  have hF := hshape.mono fun z hz => (show ContDiffAt ℝ ∞ F z from
    (shapeTrivializedPencil_smooth j C₀ z.1 hz (u z.2)).comp
      (f:=fun w : (S →L[ℝ] N) × P => (w.1,u w.2))
      (g:=fun w : (S →L[ℝ] N) × StrongDual ℝ V => shapeTrivializedPencil j C₀ w.1 w.2)
      z (contDiffAt_fst.prodMk (hu.contDiffAt.comp z contDiffAt_snd)))
  have hB : F (C₀,p₀) = B := hF₀ p₀
  have hiB : (rankQBlockA B B).IsInvertible := by rw [rankQBlockA_self]; exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hpi : ∀ᶠ z in 𝓝 (C₀,p₀), (rankQBlockA B (F z)).IsInvertible := by
    have h := ((rankQBlockA_contDiff B).continuous.continuousAt (x := F (C₀,p₀))).comp hF.self_of_nhds.continuousAt
    exact h.eventually ((by simpa only [hB] using hiB : (rankQBlockA B (F (C₀,p₀))).IsInvertible).eventually_nhds)
  have hW := (hF.and hpi).mono fun z hz => (rankQSchur_contDiffAt B _ hz.2).comp z hz.1
  have hd : HasFDerivAt (fun v => W (C₀,p₀+v))
      ((rankQNormalBlock B).comp ((mixedStressRieszPencil j C₀).comp D)) 0 := by
    simpa only [W,hinc] using rankQSchur_hasFDerivAt_add_packet B ((mixedStressRieszPencil j C₀).comp D)
  obtain ⟨θ,hθ₀,hθ⟩ := exists_smooth_schur_level_identification W C₀ p₀ _ hn hW hd
  have hcenter : θ (C₀,p₀) = p₀ := hθ₀.self_of_nhds
  have hmap : Tendsto (fun z : (S →L[ℝ] N) × P => (z.1,θ z)) (𝓝 (C₀,p₀)) (𝓝 (C₀,p₀)) := by
    simpa only [hcenter] using (continuous_fst.continuousAt.prodMk hθ.self_of_nhds.1.continuousAt).tendsto
  have href : Tendsto (fun z : (S →L[ℝ] N) × P => (C₀,z.2)) (𝓝 (C₀,p₀)) (𝓝 (C₀,p₀)) :=
    (continuous_const.prodMk continuous_snd).continuousAt
  have hsurj := continuous_fst.continuousAt (x := (C₀,p₀)) |>.eventually
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds hC)
  refine ⟨θ,hθ₀,?_⟩
  filter_upwards [hθ,hshape,hmap.eventually hpi,href.eventually hpi,hsurj] with z hz hA hnew hold hon
  have h1 := (rankQSchurKernelEquiv B (F (z.1,θ z)) hnew).finrank_eq
  have h2 := (rankQSchurKernelEquiv B (F (C₀,z.2)) hold).finrank_eq
  have hzSchur : rankQSchur B (F (z.1,θ z)) = rankQSchur B (F (C₀,z.2)) := hz.2.1
  exact ⟨hon,hz.1,hz.2.2,by
    rw [← shapeTrivializedPencil_ker j C₀ z.1 hC hA,← shapeTrivializedPencil_ker j C₀ C₀ hC hi₀]
    change finrank ℝ (F (z.1,θ z)).ker = finrank ℝ (F (C₀,z.2)).ker
    rw [← h1,← h2,hzSchur]⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_moving_angular_host

