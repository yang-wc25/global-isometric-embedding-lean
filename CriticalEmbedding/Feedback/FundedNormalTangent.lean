import CriticalEmbedding.Feedback.FundedNormalHistory
import CriticalEmbedding.Installation.NormalStrain

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing Installation.PolarGap
open scoped BigOperators ContDiff Topology InnerProductSpace
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 190000

variable {n d : ℕ}
local notation "X" => CriticalEmbedding.E n

/-- The tangential part of a moving normal vector is determined by
its value and the Hessian of the immersion. -/
theorem funded_normal_tangent (F Z : X → E d) (z : X)
    {α L : ℝ} (ha : 0 < α) (lower : ∀ v, α * ‖v‖ ≤ ‖fderiv ℝ F z v‖)
    (upper : ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ L)
    (df : DifferentiableAt ℝ (fderiv ℝ F) z) (dz : DifferentiableAt ℝ Z z)
    (normal : ∀ᶠ y in 𝓝 z, Z y ∈ firstJetNormal (fderiv ℝ F y)) :
    ‖(fderiv ℝ F z).range.starProjection.comp (fderiv ℝ Z z)‖ ≤ L / α * ‖Z z‖ := by
  let T := fderiv ℝ F z
  let H := fderiv ℝ (fderiv ℝ F) z
  have hl : 0 ≤ L := (norm_nonneg _).trans upper
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  let w := fderiv ℝ Z z h
  let p := T.range.starProjection w
  change ‖p‖ ≤ L / α * ‖Z z‖ * ‖h‖
  by_cases zero : ‖p‖ = 0
  · rw [zero]
    positivity
  have hp : p ∈ T.range := Submodule.starProjection_apply_mem _ _
  obtain ⟨v,hv⟩ := hp
  change T v = p at hv
  have dv : DifferentiableAt ℝ (fun y ↦ fderiv ℝ F y v) z :=
    df.clm_apply (differentiableAt_const v)
  have pair : inner ℝ (T v) w + inner ℝ (H h v) (Z z) = 0 := by
    have e : fderiv ℝ (fun y ↦ inner ℝ (fderiv ℝ F y v) (Z y)) z h = 0 := by
      rw [Installation.NormalStrain.normal_pairing_fderiv_zero F Z z v normal,
        ContinuousLinearMap.zero_apply]
    rw [fderiv_inner_apply ℝ dv dz, fderiv_clm_apply df (differentiableAt_const v)] at e
    simpa [T,H,w,add_comm] using e
  have orth : inner ℝ (w-p) p = 0 := Submodule.starProjection_inner_eq_zero w p hp
  rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at orth
  have swap : inner ℝ p w = inner ℝ w p := real_inner_comm _ _
  rw [hv, swap, orth] at pair
  have exactPair : inner ℝ (H h v) (Z z) = -(‖p‖^2) := by linarith only [pair]
  have price : ‖v‖ ≤ ‖p‖ / α := (le_div_iff₀' ha).mpr ((lower v).trans_eq (congrArg norm hv))
  have hh : ‖H h v‖ ≤ L * ‖h‖ * (‖p‖ / α) :=
    (H.le_opNorm₂ h v).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right upper (norm_nonneg h)) price (norm_nonneg v) (by positivity))
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne' (norm_nonneg p) zero)
  calc
    ‖p‖ * ‖p‖ = |inner ℝ (H h v) (Z z)| := by
      rw [exactPair, abs_neg, abs_of_nonneg (sq_nonneg _), sq]
    _ ≤ ‖H h v‖ * ‖Z z‖ := abs_real_inner_le_norm _ _
    _ ≤ L * ‖h‖ * (‖p‖ / α) * ‖Z z‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ = _ := by ring

/-- A large total derivative leaves a quantitative excess in the
normal component. This retains the Pythagorean square of the price. -/
theorem funded_normal_speed_sq (T J : X →L[ℝ] E d) {C : ℝ}
    (tangent : ‖T.range.starProjection.comp J‖ ≤ C) :
    ‖J‖^2 ≤ C^2 + ‖(firstJetNormal T).starProjection.comp J‖^2 := by
  let B := ‖(firstJetNormal T).starProjection.comp J‖
  have nn : 0 ≤ C := (norm_nonneg _).trans tangent
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mp
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro h
  have ht : ‖T.range.starProjection (J h)‖ ≤ C * ‖h‖ :=
    ((T.range.starProjection.comp J).le_opNorm h).trans (mul_le_mul_of_nonneg_right tangent (norm_nonneg _))
  have hn : ‖T.rangeᗮ.starProjection (J h)‖ ≤ B * ‖h‖ :=
    ((firstJetNormal T).starProjection.comp J).le_opNorm h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [T.range.norm_sq_eq_add_norm_sq_starProjection (J h), mul_pow,
    Real.sq_sqrt (by positivity), add_mul]
  exact add_le_add ((pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (mul_pow _ _ _))
    ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (mul_pow _ _ _))

/-- Freeze only the tensor argument. No derivative of that tensor is
needed to bound the tangential part of the operator derivative. -/
theorem funded_frozen_tangent {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : X → E d) (A : X → V →L[ℝ] E d) (z : X)
    {α L : ℝ} (ha : 0 < α) (lower : ∀ v, α * ‖v‖ ≤ ‖fderiv ℝ F z v‖)
    (upper : ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ L)
    (df : DifferentiableAt ℝ (fderiv ℝ F) z) (da : DifferentiableAt ℝ A z)
    (normal : ∀ᶠ y in 𝓝 z, ∀ b, A y b ∈ firstJetNormal (fderiv ℝ F y)) (b : V) :
    let T := fderiv ℝ F z
    let J := (fderiv ℝ A z).flip b
    ‖T.range.starProjection.comp J‖ ≤ L / α * ‖A z b‖ ∧
    ‖J‖^2 ≤ (L / α * ‖A z b‖)^2 + ‖(firstJetNormal T).starProjection.comp J‖^2 := by
  intro T J
  let Z := fun y ↦ A y b
  have dz : HasFDerivAt Z J z :=
    (ContinuousLinearMap.apply ℝ (E d) b).hasFDerivAt.comp z da.hasFDerivAt
  have fee := funded_normal_tangent F Z z ha lower upper df dz.differentiableAt
    (normal.mono (fun y hy ↦ hy b))
  rw [dz.fderiv] at fee
  exact ⟨fee,funded_normal_speed_sq T J fee⟩

#print axioms funded_normal_tangent
#print axioms funded_normal_speed_sq
#print axioms funded_frozen_tangent

variable {κ idx M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx] [DecidableEq κ] [T2Space M] [CompactSpace M]
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- The first-array floor and Hessian price are exactly the original
ones. Passing from the centered chart to the actual divided map only
adds a constant. -/
theorem PhysicalCorrectionOrderAt.funded_native_tangent_data
    {ag : BufferedScalarAtlas idx n M} (blocks : PhysicalTransferBlocks ag)
    {g : Reference.Draft.Metric n M} {F : M → Y} (smooth : ContMDiff IM IY ∞ F)
    {μ L α guard : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    {c : idx → X} {s : {v : ℝ // 0 < v}} (hs : (s:ℝ) ≤ 1)
    {r order : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (source : PhysicalCorrectionOrderAt ag c s blocks.block g F μ L α guard r order p) :
    let site := reachedMixedPhysicalSite ag blocks c s hs g F smooth μ hμ hμ₁ r sampling p windows
    ∀ a z, z ∈ site.obs a →
      let G := site.G ∘ ((site.chart a).symm : X → M)
      (∀ v, α * ‖v‖ ≤ ‖fderiv ℝ G z v‖) ∧ ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ L ∧
        DifferentiableAt ℝ (fderiv ℝ G) z := by
  intro site a z hz G
  let f := nativePosition (site.reference ∘ ((ag.chart a).symm : X → M)) (c a) s
  let shift := (s:ℝ)⁻¹ • site.reference ((ag.chart a).symm (c a))
  have centered : f = fun y ↦ G y - shift := by
    funext y
    exact smul_sub _ _ _
  have eq : fderiv ℝ f = fderiv ℝ G := by
    funext y
    rw [centered,fderiv_sub_const]
  have raw := (source.native_source hs).2.2 a z hz
  have lower : ∀ v, α * ‖v‖ ≤ ‖fderiv ℝ f z v‖ := raw.1.2
  have upper : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L := by
    rw [← norm_iteratedFDeriv_one]
    exact raw.2.1 1 (by norm_num)
  rw [eq] at lower upper
  refine ⟨lower,upper,?_⟩
  have smoothG : ContMDiff IM IY ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have chart := nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have atChart : z ∈ (site.chart a).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
  have reg : ContDiffOn ℝ ∞ G (site.chart a).target :=
    (smoothG.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas chart)).contDiffOn
  exact ((reg.fderiv_of_isOpen (site.chart a).open_target (m:=∞) (by simp)).contDiffAt
    ((site.chart a).open_target.mem_nhds atChart)).differentiableAt (by simp)

#print axioms PhysicalCorrectionOrderAt.funded_native_tangent_data
end CriticalEmbedding.Convergence
end
