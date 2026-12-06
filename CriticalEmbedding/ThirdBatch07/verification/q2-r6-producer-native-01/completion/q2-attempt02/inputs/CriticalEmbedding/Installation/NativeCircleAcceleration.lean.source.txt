import CriticalEmbedding.Installation.NativePhysicalCircleJets
import CriticalEmbedding.Installation.PolarGap

/-! # Actual radial acceleration of an ordinary native circle

The position is differentiated twice on the old native chart. The vectors
multiplying the sine and cosine are the two products of the actual amplitude
and normal columns. Their Hessians include both orders of mixed terms.
-/

noncomputable section
open Filter Manifold
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation.NativeCircleStage

namespace CriticalEmbedding.Installation.NativeCircleAcceleration

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev hessian (f : D → G) (x v w : D) : G := fderiv ℝ (fderiv ℝ f) x v w

private theorem eval_velocity (f : D → G) (x v w : D) (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = hessian f x v w := by
  rw [fderiv_clm_apply hf (differentiableAt_const w)]
  simp

private theorem smooth_velocity {O : Set D} (hO : IsOpen O) {x : D} (hx : x ∈ O)
    {f : D → G} (hf : ContDiffOn ℝ 2 f O) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  ((hf.fderiv_of_isOpen hO (m:=1) (by norm_num)).contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero

private theorem diff_at {O : Set D} (hO : IsOpen O) {f : D → G} (hf : ContDiffOn ℝ 2 f O) {x : D} (hx : x ∈ O) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)

/-- Both derivatives of a scalar amplitude times a vector column, with all
four uncontracted vector terms. This also applies to a scalar second factor. -/
theorem hessian_smul (a : D → ℝ) (E : D → G) (O : Set D) (hO : IsOpen O)
    (ha : ContDiffOn ℝ 2 a O) (hE : ContDiffOn ℝ 2 E O) (x v w : D) (hx : x ∈ O) :
    hessian (fun y => a y • E y) x v w =
      (hessian a x v w) • E x + (fderiv ℝ a x w) • (fderiv ℝ E x v) +
      (fderiv ℝ a x v) • (fderiv ℝ E x w) + a x • hessian E x v w := by
  have hsa := smooth_velocity hO hx ha
  have hsE := smooth_velocity hO hx hE
  have hnear : (fun y => fderiv ℝ (fun z => a z • E z) y w) =ᶠ[𝓝 x]
      fun y => a y • fderiv ℝ E y w + (fderiv ℝ a y w) • E y := by
    filter_upwards [hO.mem_nhds hx] with y hy
    rw [fderiv_fun_smul (diff_at hO ha hy) (diff_at hO hE hy)]
    rfl
  have hz : ContDiffOn ℝ 2 (fun z => a z • E z) O := ha.smul hE
  rw [← eval_velocity (fun z => a z • E z) x v w (smooth_velocity hO hx hz), hnear.fderiv_eq]
  change fderiv ℝ ((a • (fun y => fderiv ℝ E y w)) + ((fun y => fderiv ℝ a y w) • E)) x v = _
  rw [fderiv_add ((diff_at hO ha hx).smul (hsE.clm_apply (differentiableAt_const w)))
    ((hsa.clm_apply (differentiableAt_const w)).smul (diff_at hO hE hx)),
    fderiv_smul (diff_at hO ha hx) (hsE.clm_apply (differentiableAt_const w)),
    fderiv_smul (hsa.clm_apply (differentiableAt_const w)) (diff_at hO hE hx)]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, eval_velocity E x v w hsE, eval_velocity a x v w hsa]
  abel

private theorem oscillatory_hessian (θ : D → ℝ) (q dq : ℝ → ℝ) (O : Set D) (hO : IsOpen O)
    (hθ : ContDiffOn ℝ 2 θ O) (hq : ContDiff ℝ 2 q) (h1 : ∀ z, HasDerivAt q (dq z) z)
    (h2 : ∀ z, HasDerivAt dq (-q z) z) (x v w : D) (hx : x ∈ O) :
    hessian (q ∘ θ) x v w =
      -(q (θ x)*fderiv ℝ θ x v*fderiv ℝ θ x w) + dq (θ x)*hessian θ x v w := by
  have g y (hy : y ∈ O) := (hθ.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num)
  have hd := smooth_velocity hO hx hθ
  have hnear : (fun y => fderiv ℝ (q ∘ θ) y w) =ᶠ[𝓝 x]
      fun y => dq (θ y) * fderiv ℝ θ y w := by
    filter_upwards [hO.mem_nhds hx] with y hy
    have h := (h1 (θ y)).comp_hasFDerivAt y (g y hy).hasFDerivAt
    exact congrArg (fun L : D →L[ℝ] ℝ => L w) h.fderiv
  have hdd : HasFDerivAt (fun y => dq (θ y)) (-q (θ x) • fderiv ℝ θ x) x :=
    (h2 (θ x)).comp_hasFDerivAt x (g x hx).hasFDerivAt
  rw [← eval_velocity _ x v w (smooth_velocity hO hx (hq.comp_contDiffOn hθ)), hnear.fderiv_eq,
    fderiv_fun_mul hdd.differentiableAt (hd.clm_apply (differentiableAt_const w))]
  simp only [add_apply, smul_apply, smul_eq_mul,
    eval_velocity θ x v w hd]
  have hdq : fderiv ℝ (fun y => dq (θ y)) x v = -q (θ x)*fderiv ℝ θ x v :=
    congrArg (fun L : D →L[ℝ] ℝ => L v) hdd.fderiv
  rw [hdq]
  ring

/-- The remaining terms of a single angular profile after the principal
radial acceleration has been taken out. -/
def angularSlow (q dq : ℝ → ℝ) (θ : D → ℝ) (E : D → V) (x v w : D) : V :=
  (dq (θ x)*hessian θ x v w) • E x +
  (dq (θ x)*fderiv ℝ θ x w) • fderiv ℝ E x v +
  (dq (θ x)*fderiv ℝ θ x v) • fderiv ℝ E x w +
  q (θ x) • hessian E x v w

private theorem angular_hessian (θ : D → ℝ) (E : D → V) (q dq : ℝ → ℝ)
    (O : Set D) (hO : IsOpen O) (hθ : ContDiffOn ℝ 2 θ O) (hE : ContDiffOn ℝ 2 E O)
    (hq : ContDiff ℝ 2 q) (h1 : ∀ z, HasDerivAt q (dq z) z) (h2 : ∀ z, HasDerivAt dq (-q z) z)
    (x v w : D) (hx : x ∈ O) :
    hessian (fun y => q (θ y) • E y) x v w =
    (-(q (θ x)*fderiv ℝ θ x v*fderiv ℝ θ x w)) • E x + angularSlow q dq θ E x v w := by
  have h := hessian_smul (q ∘ θ) E O hO (hq.comp_contDiffOn hθ) hE x v w hx
  have hc := (h1 (θ x)).comp_hasFDerivAt x ((hθ.contDiffAt (hO.mem_nhds hx)).differentiableAt
    (by norm_num)).hasFDerivAt
  rw [oscillatory_hessian θ q dq O hO hθ hq h1 h2 x v w hx,hc.fderiv] at h
  simp only [smul_apply, smul_eq_mul, Function.comp_apply, add_smul] at h
  rw [show hessian (fun y => q (θ y) • E y) x v w = _ from h]
  unfold angularSlow
  abel

/-- The native position of the original circle has one principal radial unit
and both exact slow Hessians. The phase covector can vanish. -/
theorem circle_hessian (a θ : D → ℝ) (e p : D → V) (μ : ℝ) (O : Set D) (hO : IsOpen O)
    (ha : ContDiffOn ℝ 2 a O) (hθ : ContDiffOn ℝ 2 θ O) (he : ContDiffOn ℝ 2 e O)
    (hp : ContDiffOn ℝ 2 p O) (x v w : D) (hx : x ∈ O) :
    let E := fun y => a y • e y
    let Q := fun y => a y • p y
    hessian (circlePosition a θ e p μ) x v w =
      (μ*a x*fderiv ℝ θ x v*fderiv ℝ θ x w) • primitiveCircle (θ x) (e x) (p x) -
      μ • (angularSlow Real.cos (fun z => -Real.sin z) θ E x v w +
           angularSlow Real.sin Real.cos θ Q x v w) := by
  intro E Q
  let f := fun y => Real.cos (θ y) • E y
  let g := fun y => Real.sin (θ y) • Q y
  have hf : ContDiffOn ℝ 2 f O := hθ.cos.smul (ha.smul he)
  have hg : ContDiffOn ℝ 2 g O := hθ.sin.smul (ha.smul hp)
  have heq : circlePosition a θ e p μ = (-μ) • (f+g) := by
    funext y
    simp only [circlePosition, primitiveCircle, f,g,E,Q, Pi.add_apply,Pi.smul_apply,smul_add,smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hn : fderiv ℝ (circlePosition a θ e p μ) =ᶠ[𝓝 x]
      fun y => (-μ) • (fderiv ℝ f y + fderiv ℝ g y) := by
    filter_upwards [hO.mem_nhds hx] with y hy
    have hd := (hf.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num)
    have hd' := (hg.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num)
    rw [heq,fderiv_const_smul (hd.add hd'),fderiv_add hd hd']
  have hH : hessian (circlePosition a θ e p μ) x v w =
      (-μ) • (hessian f x v w + hessian g x v w) := by
    rw [hessian,hn.fderiv_eq]
    change ((fderiv ℝ ((-μ) • (fderiv ℝ f + fderiv ℝ g)) x) v) w = _
    rw [fderiv_const_smul ((smooth_velocity hO hx hf).add (smooth_velocity hO hx hg)),
      fderiv_add (smooth_velocity hO hx hf) (smooth_velocity hO hx hg)]
    rfl
  have hc := angular_hessian θ E Real.cos (fun z => -Real.sin z) O hO hθ (ha.smul he)
    Real.contDiff_cos (fun z => Real.hasDerivAt_cos z) (fun z => (Real.hasDerivAt_sin z).neg) x v w hx
  have hs := angular_hessian θ Q Real.sin Real.cos O hO hθ (ha.smul hp)
    Real.contDiff_sin (fun z => Real.hasDerivAt_sin z) (fun z => Real.hasDerivAt_cos z) x v w hx
  rw [hH, show hessian f x v w = _ from hc,show hessian g x v w = _ from hs]
  simp only [primitiveCircle, E, Q, smul_add, smul_smul, sub_eq_add_neg, neg_add_rev, ← neg_smul]
  module

/-- The native phase Hessian carries exactly one positive physical width.
The first differential has no width factor. -/
theorem nativePhase_hessian (φ : D → ℝ) (c : D) (s : {b : ℝ // 0 < b}) (Ω : Set D)
    (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 2 φ Ω) (x v w : D) (hx : c+(s:ℝ) • x ∈ Ω) :
    hessian (nativePhase φ c s) x v w = (s:ℝ)*hessian φ (c+(s:ℝ) • x) v w := by
  let point := fun y : D => c+(s:ℝ) • y
  have hpt : HasFDerivAt point ((s:ℝ) • ContinuousLinearMap.id ℝ D) x :=
    ((hasFDerivAt_id x).const_smul (s:ℝ)).const_add c
  have hm : ∀ᶠ y in 𝓝 x, point y ∈ Ω := hpt.continuousAt (hΩ.mem_nhds hx)
  have hn : fderiv ℝ (nativePhase φ c s) =ᶠ[𝓝 x] (fderiv ℝ φ) ∘ point := by
    filter_upwards [hm] with y hy
    exact fderiv_nativePhase φ c s y (diff_at hΩ hφ hy)
  have hc := (smooth_velocity hΩ hx hφ).hasFDerivAt.comp x hpt
  rw [hessian,hn.fderiv_eq,hc.fderiv]
  simp [hessian]

/-- The phase's contribution to every slow angular Hessian uses these exact
physical first and second derivatives. -/
theorem native_angularSlow (q dq : ℝ → ℝ) (φ : D → ℝ) (c : D) (s : {b : ℝ // 0<b})
    (Ω : Set D) (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 2 φ Ω) (E : D → V)
    (x v w : D) (hx : c+(s:ℝ) • x ∈ Ω) :
    let z := c+(s:ℝ) • x
    let θ := nativePhase φ c s
    angularSlow q dq θ E x v w =
      (dq (θ x)*((s:ℝ)*hessian φ z v w)) • E x +
      (dq (θ x)*fderiv ℝ φ z w) • fderiv ℝ E x v +
      (dq (θ x)*fderiv ℝ φ z v) • fderiv ℝ E x w + q (θ x) • hessian E x v w := by
  intro z θ
  rw [angularSlow, nativePhase_hessian φ c s Ω hΩ hφ x v w hx,
    fderiv_nativePhase φ c s x (diff_at hΩ hφ hx)]

end CriticalEmbedding.Installation.NativeCircleAcceleration
