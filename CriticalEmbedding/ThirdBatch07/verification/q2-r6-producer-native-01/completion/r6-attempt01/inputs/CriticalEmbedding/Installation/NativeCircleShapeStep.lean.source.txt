import CriticalEmbedding.Installation.NativeCircleLeakage
import CriticalEmbedding.Installation.NativeCircleAccelerationCost

/-! # Pointwise radial row of the new graph in the true polar normal frame -/

noncomputable section

open Filter Manifold GlobalEmbedding.NormalPolar
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Installation.NativeCircleStage CriticalEmbedding.Installation.NativeCircleLeakage
open CriticalEmbedding.Installation.NativeCircleAcceleration CriticalEmbedding.Installation.NativeCircleAccelerationCost
open CriticalEmbedding.Convergence.Smoothing

namespace CriticalEmbedding.Installation.NativeCircleShapeStep

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- Both the physical coordinate Hessian and its tangential projection acquire
one width when the old graph is expressed in the actual native coordinates. -/
theorem nativePosition_tangential (F : D → V) (c : D) (s : {b : ℝ // 0 < b})
    (Ω : Set D) (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 2 F Ω) (x v w : D) (hx : c+(s:ℝ) • x ∈ Ω) :
    let z := c+(s:ℝ) • x
    let P := nativePosition F c s
    hessian P x v w = (s:ℝ) • hessian F z v w ∧
      oldTangential P x v w = (s:ℝ) • oldTangential F z v w := by
  intro z P
  let point := fun y : D => c+(s:ℝ) • y
  have hpt : HasFDerivAt point ((s:ℝ) • ContinuousLinearMap.id ℝ D) x :=
    ((hasFDerivAt_id x).const_smul (s:ℝ)).const_add c
  have hm : ∀ᶠ y in 𝓝 x, point y ∈ Ω := hpt.continuousAt (hΩ.mem_nhds hx)
  have hd y (hy : y ∈ Ω) := (hF.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
  have hn : fderiv ℝ P =ᶠ[𝓝 x] (fderiv ℝ F) ∘ point := by
    filter_upwards [hm] with y hy
    exact nativePosition_fderiv F c s y (hd _ hy)
  have hder : DifferentiableAt ℝ (fderiv ℝ F) z :=
    ((hF.fderiv_of_isOpen hΩ (m:=1) (by norm_num)).contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have he : hessian P x v w = (s:ℝ) • hessian F z v w := by
    rw [hessian, hn.fderiv_eq, (hder.hasFDerivAt.comp x hpt).fderiv]
    simp [hessian,z]
  refine ⟨he,?_⟩
  simp only [oldTangential,he,show fderiv ℝ P x = fderiv ℝ F z from nativePosition_fderiv F c s x (hd _ hx),
    map_smul]

private theorem projection_step (K N : Submodule ℝ V)
    (hg : ‖N.starProjection - K.starProjection‖ ≤ (1/2:ℝ))
    (H Z M B : V) (hm : M+B ∈ K) :
    let U := actualNormalPolarEquiv N K (hg.trans_lt (by norm_num))
    ‖N.starProjection (H+Z) - (U ⟨M+B,hm⟩ : V)‖ ≤
      ‖N.starProjection (H-K.starProjection H)‖ + ‖K.starProjection H-M‖ +
      ‖Z-B‖ + (4/3:ℝ)*‖N.starProjection-K.starProjection‖*‖M+B‖ := by
  intro U
  let W := actualPolarOperator N.starProjection K.starProjection
  have wh : W (M+B) = (U ⟨M+B,hm⟩ : V) := by
    rw [show W = _ from (actualNormalPolarEquiv_operator N K (hg.trans_lt (by norm_num))).symm]
    change ((actualNormalPolarEquiv N K (hg.trans_lt (by norm_num))) (K.orthogonalProjectionOnto (M+B)) : V) = _
    congr 2
    apply Subtype.ext
    exact Submodule.starProjection_eq_self_iff.mpr hm
  have op := norm_actualPolarOperator_sub_projection_le_explicit N K (1/2) (by norm_num) hg
  norm_num at op
  have g0 := norm_nonneg (N.starProjection-K.starProjection)
  have small := mul_le_mul_of_nonneg_right hg g0
  have uB : ‖(N.starProjection-W) (M+B)‖ ≤ (4/3:ℝ)*‖N.starProjection-K.starProjection‖*‖M+B‖ := by
    apply ((N.starProjection-W).le_opNorm (M+B)).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [norm_sub_rev]
    change ‖actualPolarOperator N.starProjection K.starProjection-N.starProjection‖ ≤ _
    nlinarith
  have eq : N.starProjection (H+Z) - (U ⟨M+B,hm⟩ : V) =
      ((N.starProjection (H-K.starProjection H) + N.starProjection (K.starProjection H-M)) +
       N.starProjection (Z-B)) + (N.starProjection-W) (M+B) := by
    rw [← wh]
    simp only [map_add,map_sub,sub_apply]
    abel
  rw [eq]
  have addnorm {a b : V} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a+b‖ ≤ A+B :=
    (norm_add_le _ _).trans (add_le_add ha hb)
  exact addnorm (addnorm (addnorm le_rfl (N.norm_starProjection_apply_le _)) (N.norm_starProjection_apply_le _)) uB

/-- The final normalized old-to-new row bound, on the actual normal polar
equivalence. The independently controlled inputs are the physical old
tangential Hessian, the old model discrepancy, the circle's raw Hessian
error and the size of its modeled normal row. -/
theorem physical_shape_step (F : D → V) (c : D) (s r : {b : ℝ // 0 < b})
    (Ω : Set D) (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 2 F Ω)
    (x v w : D) (hx : c+(s:ℝ) • x ∈ Ω) (a θ : D → ℝ) (e p : D → V)
    (O : Set D) (hO : IsOpen O) (hxO : x ∈ O) (hwin : ∀ y ∈ O, c+(s:ℝ) • y ∈ Ω)
    (ha : ContDiffOn ℝ 2 a O) (hθ : ContDiffOn ℝ 2 θ O) (he : ContDiffOn ℝ 2 e O) (hp : ContDiffOn ℝ 2 p O)
    (L b R H old C A : ℝ) (hL : 0 < L) (hb : 0 < b) (hR : 0 ≤ R) (M : V) :
    let z := c+(s:ℝ) • x
    let μ := L*(s:ℝ)
    let t := (s:ℝ)/(r:ℝ)
    let P := nativePosition F c s
    let Z := circlePosition a θ e p μ
    let G := P+Z
    let K := firstJetNormal (fderiv ℝ P x)
    let N := firstJetNormal (fderiv ℝ G x)
    let B := (μ*a x*fderiv ℝ θ x v*fderiv ℝ θ x w) • primitiveCircle (θ x) (e x) (p x)
    (∀ u, b*‖u‖ ≤ ‖fderiv ℝ F z u‖) →
    ‖fderiv ℝ (circlePosition a θ e p 1) x‖ ≤ R → μ*R ≤ b/6 →
    (r:ℝ)*‖oldTangential F z v w‖ ≤ H →
    (hm : M+B ∈ K) → ‖oldProjected P x v w-M‖ ≤ μ*old →
    ‖hessian Z x v w-B‖ ≤ μ*C*t → ‖M+B‖ ≤ μ*A →
    ∃ hclose : ‖N.starProjection-K.starProjection‖ < 1,
      ‖oldProjected G x v w - (actualNormalPolarEquiv N K hclose ⟨M+B,hm⟩ : V)‖ / μ ≤
        (3/b)*R*H*t + old + C*t + (4/b)*R*A*μ := by
  intro z μ t P Z G K N B floor vel hsmall hT hm hOld hSlow hModel
  have hμ : 0 < μ := mul_pos hL s.property
  have hFx := (hF.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  have hp2 : ContDiffOn ℝ 2 P O := by
    have pt : ContDiff ℝ 2 (fun y : D => c+(s:ℝ) • y) := contDiff_const.add (contDiff_id.const_smul (s:ℝ))
    exact ((hF.comp pt.contDiffOn hwin).sub contDiffOn_const).const_smul ((s:ℝ)⁻¹)
  have hz2 : ContDiffOn ℝ 2 Z O := (contDiffOn_const.mul ha).smul ((hθ.cos.smul he).add (hθ.sin.smul hp))
  have dh {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : D → Y} (h : ContDiffOn ℝ 2 f O)
      {y : D} (hy : y ∈ O) : DifferentiableAt ℝ f y := (h.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num)
  let D₁ := fderiv ℝ (circlePosition a θ e p 1) x
  have hP : fderiv ℝ P x = fderiv ℝ F z := nativePosition_fderiv F c s x hFx
  have hZ : Z = μ • circlePosition a θ e p 1 := by
    funext y
    simp only [Z,circlePosition,Pi.smul_apply,smul_smul]
    congr 1
    ring
  have hunit : DifferentiableAt ℝ (circlePosition a θ e p 1) x :=
    ((dh ha hxO).const_mul (-(1:ℝ))).smul (((dh hθ hxO).cos.smul (dh he hxO)).add ((dh hθ hxO).sin.smul (dh hp hxO)))
  have hG : fderiv ℝ G x = fderiv ℝ F z + μ • D₁ := by
    change fderiv ℝ (P+Z) x = _
    rw [hZ,fderiv_add (dh hp2 hxO) (hunit.const_smul _),fderiv_const_smul hunit,hP]
  have hsmall' : μ*‖D₁‖ ≤ b/6 := (mul_le_mul_of_nonneg_left vel hμ.le).trans hsmall
  have gap : ‖N.starProjection-K.starProjection‖ ≤ (μ*R)*(3/b) := by
    dsimp only [N,K]
    rw [hP,hG]
    exact (normal_projection_gap _ _ b μ hb hμ.le floor (by linarith)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vel hμ.le) (by positivity))
  have ghalf : ‖N.starProjection-K.starProjection‖ ≤ (1/2:ℝ) :=
    gap.trans ((mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ 3/b)).trans_eq (by field_simp; ring))
  have ht := circle_tangential_leakage F a θ e p c x v w s r L b R H hL hb hR hFx
    (dh ha hxO) (dh hθ hxO) (dh he hxO) (dh hp hxO) floor vel (by linarith) hT
  have tang := (nativePosition_tangential F c s Ω hΩ hF x v w hx).2
  have ht' : ‖N.starProjection (hessian P x v w-K.starProjection (hessian P x v w))‖ ≤ μ*((3/b)*R*H*t) := by
    have eq : hessian P x v w-K.starProjection (hessian P x v w) = oldTangential P x v w := by
      simp [K, firstJetNormal, oldTangential]
    rw [eq,tang,map_smul,norm_smul,Real.norm_of_nonneg s.property.le]
    have hh := (div_le_iff₀ hL).1 ht
    calc
      _ ≤ (s:ℝ)*(((3/b)*R*H*t)*L) := mul_le_mul_of_nonneg_left hh s.property.le
      _ = _ := by dsimp only [μ]; ring
  have hnear : fderiv ℝ G =ᶠ[𝓝 x] fderiv ℝ P + fderiv ℝ Z :=
    Filter.eventually_of_mem (hO.mem_nhds hxO) (fun y hy => fderiv_add (dh hp2 hy) (dh hz2 hy))
  have d2 (f : D → V) (h : ContDiffOn ℝ 2 f O) : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((h.fderiv_of_isOpen hO (m:=1) (by norm_num)).contDiffAt (hO.mem_nhds hxO)).differentiableAt one_ne_zero
  have hh : hessian G x v w = hessian P x v w + hessian Z x v w := by
    rw [hessian,hnear.fderiv_eq,fderiv_add (d2 P hp2) (d2 Z hz2)]
    rfl
  have fee : (4/3:ℝ)*‖N.starProjection-K.starProjection‖*‖M+B‖ ≤ (4/3:ℝ)*((μ*R)*(3/b))*(μ*A) :=
    mul_le_mul (mul_le_mul_of_nonneg_left gap (by norm_num)) hModel (norm_nonneg _) (by positivity)
  refine ⟨ghalf.trans_lt (by norm_num), (div_le_iff₀ hμ).2 ?_⟩
  have raw := projection_step K N ghalf (hessian P x v w) (hessian Z x v w) M B hm
  change ‖N.starProjection (hessian G x v w) - _‖ ≤ _
  rw [hh]
  apply raw.trans
  apply (add_le_add (add_le_add (add_le_add ht' hOld) hSlow) fee).trans_eq
  ring

/-- Pointwise ordinary-circle shape update from uncombined native jets. The
model lies in the old normal. Its transported sum with the radial acceleration
uses the actual polar of the new and old tangent-complement projections. -/
theorem physical_radial_shape_step (F : D → V) (c : D) (s r : {b : ℝ // 0 < b}) (hs : (s:ℝ) ≤ r)
    (Ω : Set D) (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 2 F Ω)
    (x v w : D) (hx : c+(s:ℝ) • x ∈ Ω) (a θ : D → ℝ) (e p : D → V)
    (O : Set D) (hO : IsOpen O) (hxO : x ∈ O) (hwin : ∀ y ∈ O, c+(s:ℝ) • y ∈ Ω)
    (ha : ContDiffOn ℝ 2 a O) (hθ : ContDiffOn ℝ 2 θ O) (he : ContDiffOn ℝ 2 e O) (hp : ContDiffOn ℝ 2 p O)
    (L b R H old U A : ℝ) (hL : 0 < L) (hb : 0 < b) (hR : 0 ≤ R) (M : V) :
    let z := c+(s:ℝ) • x
    let μ := L*(s:ℝ)
    let t := (s:ℝ)/(r:ℝ)
    let P := nativePosition F c s
    let Z := circlePosition a θ e p μ
    let K := firstJetNormal (fderiv ℝ P x)
    let N := firstJetNormal (fderiv ℝ (P+Z) x)
    let B := (μ*a x*fderiv ℝ θ x v*fderiv ℝ θ x w) • primitiveCircle (θ x) (e x) (p x)
    (∀ u, b*‖u‖ ≤ ‖fderiv ℝ F z u‖) →
    ‖fderiv ℝ (circlePosition a θ e p 1) x‖ ≤ R → μ*R ≤ b/6 →
    (r:ℝ)*‖oldTangential F z v w‖ ≤ H →
    M ∈ K → e x ∈ K → p x ∈ K → ‖oldProjected P x v w-M‖ ≤ μ*old → ‖M‖ ≤ μ*A →
    |a x| ≤ U → ‖e x‖ ≤ U → ‖p x‖ ≤ U →
    (∀ u ∈ ({v,w}:Set D), |fderiv ℝ a x u| ≤ t*U) →
    (∀ u ∈ ({v,w}:Set D), ‖fderiv ℝ e x u‖ ≤ t*U) →
    (∀ u ∈ ({v,w}:Set D), ‖fderiv ℝ p x u‖ ≤ t*U) →
    |hessian a x v w| ≤ t*U → ‖hessian e x v w‖ ≤ t*U → ‖hessian p x v w‖ ≤ t*U →
    (∀ u ∈ ({v,w}:Set D), |fderiv ℝ θ x u| ≤ U) → |hessian θ x v w| ≤ t*U →
    ∃ (hclose : ‖N.starProjection-K.starProjection‖ < 1) (hmem : M+B ∈ K),
      ‖oldProjected (P+Z) x v w - (actualNormalPolarEquiv N K hclose ⟨M+B,hmem⟩ : V)‖ / μ ≤
        (3/b)*R*H*t + old + (10*U^3+8*U^2)*t + (4/b)*R*(A+2*U^4)*μ := by
  intro z μ t P Z K N B floor vel small hT hM hE hQ hOld hSize ba be bp da de dp dda dde ddp dθ ddθ
  have hμ : 0 < μ := mul_pos hL s.property
  have ht : 0 ≤ t := div_nonneg s.property.le r.property.le
  have ht1 : t ≤ 1 := (div_le_one r.property).2 hs
  have hm : M+B ∈ K := K.add_mem hM (K.smul_mem _ (K.add_mem (K.smul_mem _ hE) (K.smul_mem _ hQ)))
  have hslow := radial_hessian_error a θ e p μ O hO ha hθ he hp x v w hxO U t ht ht1 ba be bp
    da de dp dda dde ddp dθ ddθ
  rw [abs_of_pos hμ] at hslow
  have U0 := (abs_nonneg (a x)).trans ba
  have ev : v ∈ ({v,w}:Set D) := by simp
  have ew : w ∈ ({v,w}:Set D) := by simp
  have am {u v A B : ℝ} (a' : |u| ≤ A) (b' : |v| ≤ B) : |u*v| ≤ A*B := by
    rw [abs_mul]
    exact mul_le_mul a' b' (abs_nonneg _) ((abs_nonneg _).trans a')
  have ax (q : ℝ) (hq : |q| ≤ 1) (E : V) (h : ‖E‖ ≤ U) : ‖q • E‖ ≤ U := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hq h (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have rad : ‖primitiveCircle (θ x) (e x) (p x)‖ ≤ 2*U :=
    ((norm_add_le _ _).trans (add_le_add (ax _ (Real.abs_cos_le_one _) _ be)
      (ax _ (Real.abs_sin_le_one _) _ bp))).trans_eq (by ring)
  have bsize : ‖B‖ ≤ μ*(2*U^4) := by
    change ‖(_ : ℝ) • primitiveCircle (θ x) (e x) (p x)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    have fee := am (am (am (abs_of_pos hμ).le ba) (dθ v ev)) (dθ w ew)
    exact (mul_le_mul fee rad (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have msize : ‖M+B‖ ≤ μ*(A+2*U^4) := ((norm_add_le _ _).trans (add_le_add hSize bsize)).trans_eq (by ring)
  obtain ⟨hc,h⟩ := physical_shape_step F c s r Ω hΩ hF x v w hx a θ e p O hO hxO hwin ha hθ he hp
    L b R H old (10*U^3+8*U^2) (A+2*U^4) hL hb hR M floor vel small hT hm hOld hslow msize
  exact ⟨hc,hm,h⟩

end CriticalEmbedding.Installation.NativeCircleShapeStep
