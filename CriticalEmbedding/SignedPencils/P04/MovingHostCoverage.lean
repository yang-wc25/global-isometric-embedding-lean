import CriticalEmbedding.SignedPencils.P04.MovingOrdinaryHost

/-! # Nearby ordinary points lie in the moving physical host

The angular transport agrees with the identity on the reference fiber.
Its parametric inverse therefore pulls every nearby ordinary point back
into the original ordinary chart, including the point selected by a
moving spectral hitting time.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace CriticalEmbedding.SignedPencils.P04

variable {Y P Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [TopologicalSpace Z]

/-- Local inversion with the target angle as an extra parameter retains
the full shape parameter. -/
theorem exists_parametric_angular_inverse (θ : Y × P → P) (y₀ : Y) (p₀ : P)
    (href : (fun p => θ (y₀,p)) =ᶠ[𝓝 p₀] id) (hs : ContDiffAt ℝ ∞ θ (y₀,p₀)) :
    ∃ inv : Y × P → P, inv (y₀,p₀) = p₀ ∧ ContDiffAt ℝ ∞ inv (y₀,p₀) ∧
      ∀ᶠ z in 𝓝 (y₀,p₀), θ (z.1,inv z) = z.2 := by
  let o := (y₀,p₀)
  let F := fun z : (Y × P) × P => θ (z.1.1,z.2) - z.1.2
  have hF : ContDiffAt ℝ ∞ F (o,p₀) := (hs.comp (o,p₀)
    ((contDiff_fst.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)).sub (contDiff_snd.comp contDiff_fst).contDiffAt
  have hi : HasFDerivAt (fun p : P => (o,p)) (ContinuousLinearMap.inr ℝ (Y × P) P) p₀ :=
    (hasFDerivAt_const o p₀).prodMk (hasFDerivAt_id p₀)
  have hv : HasFDerivAt (fun p => F (o,p)) (ContinuousLinearMap.id ℝ P) p₀ :=
    ((hasFDerivAt_id p₀).congr_of_eventuallyEq href).sub_const p₀
  have hinv : (fderiv ℝ F (o,p₀) ∘L ContinuousLinearMap.inr ℝ (Y × P) P).IsInvertible := by
    rw [((hF.differentiableAt (by simp)).hasFDerivAt.comp p₀ hi).unique hv]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  let inv := hF.implicitFunction (by simp) hinv
  have hzero : F (o,p₀) = 0 := sub_eq_zero.mpr href.self_of_nhds
  have hg := hF.eventually_apply_implicitFunction (by simp) hinv
  exact ⟨inv,hF.implicitFunction_apply_self (by simp) hinv,hF.contDiffAt_implicitFunction (by simp) hinv,
    hg.mono fun z hz => sub_eq_zero.mp (hz.trans hzero)⟩

/-- The image of any chosen open angular ball around the reference mark
contains every sufficiently close ordinary node of the varying shape.
In particular the ball can be fixed before any target node is nominated. -/
theorem moving_host_continuous_coordinates (θ : Y × P → P) (O : Y → Set P) (y₀ : Y)
    (H : OpenPartialHomeomorph Z (O y₀)) (z : Z) (hz : z ∈ H.source)
    (href : (fun p => θ (y₀,p)) =ᶠ[𝓝 (H z).val] id)
    (hs : ContDiffAt ℝ ∞ θ (y₀,(H z).val))
    (hrank : ∀ᶠ v in 𝓝 (y₀,(H z).val), θ v ∈ O v.1 ↔ v.2 ∈ O y₀) :
    ∃ coord : Y × P → Z, coord (y₀,(H z).val) = z ∧ ContinuousAt coord (y₀,(H z).val) ∧
      ∀ᶠ v in 𝓝 (y₀,(H z).val), v.2 ∈ O v.1 → θ (v.1,(H (coord v)).val) = v.2 := by
  classical
  let p₀ := (H z).val
  obtain ⟨inv,h₀,hreg,hθ⟩ := exists_parametric_angular_inverse θ y₀ p₀ href hs
  have hp : Tendsto inv (𝓝 (y₀,p₀)) (𝓝 p₀) := by simpa only [h₀] using hreg.continuousAt.tendsto
  have hmap : Tendsto (fun a : Y × P => (a.1,inv a)) (𝓝 (y₀,p₀)) (𝓝 (y₀,p₀)) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds hp
  let src : Y × P → O y₀ := fun a => if h : inv a ∈ O y₀ then ⟨inv a,h⟩ else H z
  have hsrc : Tendsto src (𝓝 (y₀,p₀)) (𝓝 (H z)) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_def.mpr
    intro A hA
    filter_upwards [hp.eventually hA] with a ha
    change (src a : P) ∈ A
    by_cases h : inv a ∈ O y₀
    · change A (src a : P)
      simpa only [src,dif_pos h] using ha
    · simpa only [src,dif_neg h] using (mem_of_mem_nhds hA)
  have hs₀ : src (y₀,p₀) = H z := by
    apply Subtype.ext
    have hmem : p₀ ∈ O y₀ := (H z).property
    change (src (y₀,p₀) : P) = (H z).val
    simp only [src,h₀,dif_pos hmem]
    rfl
  let coord := H.symm ∘ src
  have hcoord : coord (y₀,p₀) = z := by rw [show coord (y₀,p₀) = H.symm (src (y₀,p₀)) from rfl,hs₀,H.left_inv hz]
  have hc : Tendsto coord (𝓝 (y₀,p₀)) (𝓝 z) := by
    simpa only [H.left_inv hz] using (H.symm.continuousAt (H.map_source hz)).tendsto.comp hsrc
  have regular : ContinuousAt coord (y₀,p₀) := by
    change Tendsto coord (𝓝 (y₀,p₀)) (𝓝 (coord (y₀,p₀)))
    rw [hcoord]
    exact hc
  refine ⟨coord,hcoord,regular,?_⟩
  filter_upwards [hsrc.eventually (H.open_target.mem_nhds (H.map_source hz)),hmap.eventually hrank,hθ] with v ht he hright
  intro ho
  have hm : inv v ∈ O y₀ := he.mp (hright.symm ▸ ho)
  have hval : (H (coord v)).val = inv v := by
    rw [show coord v = H.symm (src v) from rfl,H.right_inv ht]
    simp only [src,dif_pos hm]
  rw [hval,hright]

theorem moving_host_contains_nearby_ordinary (θ : Y × P → P) (O : Y → Set P) (y₀ : Y)
    (H : OpenPartialHomeomorph Z (O y₀)) (z : Z) (hz : z ∈ H.source) (B : Set Z) (hB : B ∈ 𝓝 z)
    (href : (fun p => θ (y₀,p)) =ᶠ[𝓝 (H z).val] id)
    (hs : ContDiffAt ℝ ∞ θ (y₀,(H z).val))
    (hrank : ∀ᶠ v in 𝓝 (y₀,(H z).val), θ v ∈ O v.1 ↔ v.2 ∈ O y₀) :
    ∀ᶠ v in 𝓝 (y₀,(H z).val), v.2 ∈ O v.1 →
      ∃ w ∈ B, θ (v.1,(H w).val) = v.2 := by
  obtain ⟨coord,h₀,hc,hg⟩ := moving_host_continuous_coordinates θ O y₀ H z hz href hs hrank
  have hb := hc.eventually (h₀.symm ▸ hB)
  exact (hb.and hg).mono fun v hv ho => ⟨coord v,hv.1,hv.2 ho⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.moving_host_contains_nearby_ordinary
