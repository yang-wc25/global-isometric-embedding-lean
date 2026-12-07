module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-! # Trivialization independence of the derivative at a zero of a section -/

public section

namespace CriticalEmbedding.NewBatch10

open scoped Topology

open Bundle Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*}
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle 1 F E I]

/-- At a zero, the local derivative of a section returns the same map to its fiber
in either bundle trivialization. -/
theorem sectionVerticalDerivativeAtZero_eq
    (e e' : Trivialization F (TotalSpace.proj : TotalSpace F E → B))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    (s : (b : B) → E b) {x : B}
    (he : x ∈ e.baseSet) (he' : x ∈ e'.baseSet)
    (h0 : s x = 0)
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun b ↦ TotalSpace.mk' F b (s b)) x) :
    (e.symmL 𝕜 x).comp
        (mvfderiv I (fun b ↦ (e (TotalSpace.mk' F b (s b))).2) x) =
      (e'.symmL 𝕜 x).comp
        (mvfderiv I (fun b ↦ (e' (TotalSpace.mk' F b (s b))).2) x) := by
  let p : B → F := fun b ↦ (e (TotalSpace.mk' F b (s b))).2
  let p' : B → F := fun b ↦ (e' (TotalSpace.mk' F b (s b))).2
  let A : B → F →L[𝕜] F := fun b ↦ (e.coordChangeL 𝕜 e' b : F →L[𝕜] F)
  have hp : MDifferentiableAt I 𝓘(𝕜, F) p x := (e.mdifferentiableAt_section_iff I s he).mp hs
  have hp' : MDifferentiableAt I 𝓘(𝕜, F) p' x := (e'.mdifferentiableAt_section_iff I s he').mp hs
  have hA : MDifferentiableAt I 𝓘(𝕜, F →L[𝕜] F) A x := mdifferentiableAt_coordChangeL he he'
  have hp0 : p x = 0 := by
    change (e (TotalSpace.mk' F x (s x))).2 = 0
    rw [h0]
    exact congrArg Prod.snd (e.zeroSection 𝕜 he)
  have hchange : p' =ᶠ[𝓝 x] fun b ↦ A b (p b) := by
    filter_upwards [e.open_baseSet.mem_nhds he, e'.open_baseSet.mem_nhds he'] with b hb hb'
    change (e' ⟨b, s b⟩).2 = e.coordChangeL 𝕜 e' b ((e ⟨b, s b⟩).2)
    rw [e.coordChangeL_apply e' ⟨hb, hb'⟩, e.symm_apply_apply_mk hb]
  -- All three derivatives use the same source chart, including at its boundary.
  let φ := extChartAt I x
  have hφx : φ.symm (φ x) = x := φ.left_inv (mem_extChartAt_source x)
  have hx : φ x ∈ Set.range I := ⟨chartAt HB x x, rfl⟩
  have hlim : Filter.Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
    have hc : ContinuousAt φ.symm (φ x) := continuousAt_extChartAt_symm x
    simpa only [hφx] using hc.tendsto
  have hchart : p' ∘ φ.symm =ᶠ[𝓝[Set.range I] (φ x)] fun z ↦ A (φ.symm z) (p (φ.symm z)) :=
    hchange.comp_tendsto (hlim.mono_left nhdsWithin_le_nhds)
  have hAp : mvfderiv I p' x = (A x).comp (mvfderiv I p x) := by
    rw [hp'.mvfderiv, hp.mvfderiv]
    change fderivWithin 𝕜 (p' ∘ φ.symm) (Set.range I) (φ x) =
      (A x).comp (fderivWithin 𝕜 (p ∘ φ.symm) (Set.range I) (φ x))
    have dA : DifferentiableWithinAt 𝕜 (A ∘ φ.symm) (Set.range I) (φ x) :=
      hA.differentiableWithinAt_writtenInExtChartAt
    have dp : DifferentiableWithinAt 𝕜 (p ∘ φ.symm) (Set.range I) (φ x) :=
      hp.differentiableWithinAt_writtenInExtChartAt
    rw [hchart.fderivWithin_eq_of_mem hx]
    simpa only [Function.comp_apply, hφx, hp0, map_zero, add_zero] using
      (fderivWithin_clm_apply (I.uniqueDiffOn _ hx) dA dp)
  have hreturn (v : F) : e'.symmL 𝕜 x (A x v) = e.symmL 𝕜 x v := by
    change e'.symmL 𝕜 x (e.coordChangeL 𝕜 e' x v) = e.symmL 𝕜 x v
    rw [e.coordChangeL_apply e' ⟨he, he'⟩, e'.symmL_apply he', e'.symm_apply_apply_mk he',
      e.symmL_apply he]
  change (e.symmL 𝕜 x).comp (mvfderiv I p x) = (e'.symmL 𝕜 x).comp (mvfderiv I p' x)
  rw [hAp]
  ext w
  exact (hreturn (mvfderiv I p x w)).symm

#print axioms sectionVerticalDerivativeAtZero_eq

end CriticalEmbedding.NewBatch10

namespace CriticalEmbedding.NewBatch10

open Manifold

/-- If a varying linear map fixes a field, its value at a zero also fixes the derivative
of the field there. -/
theorem mvfderiv_projected_map_at_zero
    {E H M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : M → Y →L[ℝ] Y) (G : M → Y) {x : M}
    (hP : MDifferentiableAt I 𝓘(ℝ, Y →L[ℝ] Y) P x)
    (hG : MDifferentiableAt I 𝓘(ℝ, Y) G x)
    (hPG : ∀ y, P y (G y) = G y) (hzero : G x = 0) :
    mvfderiv I G x = (P x).comp (mvfderiv I G x) := by
  let φ := extChartAt I x
  have hφ : φ.symm (φ x) = x := φ.left_inv (mem_extChartAt_source x)
  have hx : φ x ∈ Set.range I := ⟨chartAt H x x, rfl⟩
  have dP : DifferentiableWithinAt ℝ (P ∘ φ.symm) (Set.range I) (φ x) :=
    hP.differentiableWithinAt_writtenInExtChartAt
  have dG : DifferentiableWithinAt ℝ (G ∘ φ.symm) (Set.range I) (φ x) :=
    hG.differentiableWithinAt_writtenInExtChartAt
  have hchart : (fun v ↦ (P ∘ φ.symm) v ((G ∘ φ.symm) v)) = G ∘ φ.symm :=
    funext fun v ↦ hPG (φ.symm v)
  have hderiv := fderivWithin_clm_apply (I.uniqueDiffOn _ hx) dP dG
  rw [hchart] at hderiv
  rw [hG.mvfderiv]
  change fderivWithin ℝ (G ∘ φ.symm) (Set.range I) (φ x) =
    (P x).comp (fderivWithin ℝ (G ∘ φ.symm) (Set.range I) (φ x))
  simpa only [Function.comp_apply, hφ, hzero, map_zero, add_zero] using hderiv

end CriticalEmbedding.NewBatch10
