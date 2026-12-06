import CriticalEmbedding.Reference.PrimitiveMetricIdentity
import CriticalEmbedding.Installation.DonorGramJets
import CriticalEmbedding.Installation.NativePhaseJets

/-! # One ordinary circle on the actual old native graph

The radius of the physical position has been removed along with the
rescaling of the old chart. The position in native coordinates is minus
mu times the weighted normal circle. Its angular derivative gives the
purchased square. The exact normal strain pairs the old projected Hessian
with the position; its bound uses the two old unused rows separately.
-/

noncomputable section

open Filter Manifold
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation.NormalStrain
open CriticalEmbedding.Installation.DonorGramJets

namespace CriticalEmbedding.Installation.NativeCircleStage

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- The simultaneous position is built with the sign of TeX 2036. -/
def circlePosition (a θ : D → ℝ) (e p : D → V) (μ : ℝ) (x : D) : V :=
  (-μ*a x) • primitiveCircle (θ x) (e x) (p x)

/-- Angular velocity without the common prefactor -mu. -/
def principal (a θ : D → ℝ) (e p : D → V) (x v : D) : V :=
  (a x * fderiv ℝ θ x v) • primitiveTangent (θ x) (e x) (p x)

/-- The genuine derivatives of both frame vectors and the amplitude, before
multiplication by -mu. -/
def remainder (a θ : D → ℝ) (e p : D → V) (x v : D) : V :=
  primitiveRemainder 1 a θ e p x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)

private theorem model_derivative {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : D → G) (x v : D) :
    mvfderiv 𝓘(ℝ, D) f x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) = fderiv ℝ f x v := by
  rw [mvfderiv_eq_fderiv]
  change fderiv ℝ f x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

private theorem circle_diff (a θ : D → ℝ) (e p : D → V) (μ : ℝ) (x : D)
    (ha : DifferentiableAt ℝ a x) (hθ : DifferentiableAt ℝ θ x)
    (he : DifferentiableAt ℝ e x) (hp : DifferentiableAt ℝ p x) :
    DifferentiableAt ℝ (circlePosition a θ e p μ) x :=
  (ha.const_mul (-μ)).smul ((hθ.cos.smul he).add (hθ.sin.smul hp))

/-- The chart velocity reuses the full physical H1 differentiation at
frequency one, with its argument already the actual native phase. -/
theorem circle_velocity (a θ : D → ℝ) (e p : D → V) (μ : ℝ) (x v : D)
    (ha : DifferentiableAt ℝ a x) (hθ : DifferentiableAt ℝ θ x) (he : DifferentiableAt ℝ e x)
    (hp : DifferentiableAt ℝ p x) :
    fderiv ℝ (circlePosition a θ e p μ) x v =
      (-μ) • (principal a θ e p x v + remainder a θ e p x v) := by
  let q := primitiveCorrection 1 a θ e p
  have hq : DifferentiableAt ℝ q x := by
    have h : q = fun y => a y • primitiveCircle (θ y) (e y) (p y) := by
      funext y
      simp [q, primitiveCorrection]
    rw [h]
    exact ha.smul ((hθ.cos.smul he).add (hθ.sin.smul hp))
  have hz : circlePosition a θ e p μ = (-μ) • q := by
    funext y
    simp [circlePosition, q, primitiveCorrection, smul_smul]
  have hd := mvfderiv_primitiveCorrection (freq := 1) one_ne_zero a θ e p x
    ha.mdifferentiableAt hθ.mdifferentiableAt he.mdifferentiableAt hp.mdifferentiableAt ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  rw [hz, fderiv_const_smul hq, smul_apply]
  apply congrArg (fun z : V => (-μ) • z)
  simpa only [model_derivative, one_mul, inv_one, one_smul, principal, remainder, q] using hd

/-- The fast derivative of the physical phase has no inverse material
covector, and the remaining slot still contains all three slow derivatives. -/
theorem velocity_at_native_phase (φ w : D → ℝ) (e p : D → V) (c : D)
    (s : {r : ℝ // 0 < r}) (μ : ℝ) (x v : D)
    (hw : DifferentiableAt ℝ w (c + (s : ℝ) • x)) (hφ : DifferentiableAt ℝ φ (c + (s : ℝ) • x))
    (he : DifferentiableAt ℝ e x) (hp : DifferentiableAt ℝ p x) :
    let a := fun y => w (c + (s : ℝ) • y)
    let θ := nativePhase φ c s
    fderiv ℝ (circlePosition a θ e p μ) x v =
      (-μ) • ((a x * fderiv ℝ φ (c + (s : ℝ) • x) v) • primitiveTangent (θ x) (e x) (p x) +
        remainder a θ e p x v) := by
  intro a θ
  have hd : DifferentiableAt ℝ (fun y : D => c + (s : ℝ) • y) x :=
    (differentiableAt_id.const_smul (s : ℝ)).const_add c
  have ha : DifferentiableAt ℝ a x := hw.comp x hd
  have ht : DifferentiableAt ℝ θ x := (hφ.comp x hd).const_smul ((s : ℝ)⁻¹)
  rw [circle_velocity a θ e p μ x v ha ht he hp]
  simp only [principal, θ, fderiv_nativePhase φ c s x hφ]

/-- The old projected Hessian is taken from the very same old native map. -/
def oldProjected (P : D → V) (x v w : D) : V :=
  (LinearMap.range (fderiv ℝ P x).toLinearMap)ᗮ.starProjection
    (fderiv ℝ (fderiv ℝ P) x v w)

/-- The error is exactly the true old normal response plus the residual
of the physical velocity Gram. -/
theorem purchased_square_identity (P : D → V) (a θ : D → ℝ) (e p : D → V)
    (μ : ℝ) (x v w : D) (hP : ContDiffAt ℝ 2 P x)
    (ha : DifferentiableAt ℝ a x) (hθ : DifferentiableAt ℝ θ x)
    (he : DifferentiableAt ℝ e x) (hp : DifferentiableAt ℝ p x)
    (hee : inner ℝ (e x) (e x) = 1) (hpp : inner ℝ (p x) (p x) = 1)
    (hep : inner ℝ (e x) (p x) = 0)
    (hn : ∀ᶠ y in 𝓝 x, e y ∈ (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ ∧
      p y ∈ (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ) :
    let Z := circlePosition a θ e p μ
    let A := principal a θ e p x
    let S := remainder a θ e p x
    let H := oldProjected P x v w
    coordinateGram (P+Z) x v w - coordinateGram P x v w -
      μ^2 * (a x)^2 * fderiv ℝ θ x v * fderiv ℝ θ x w =
      2*μ*a x*(Real.cos (θ x)*inner ℝ H (e x) + Real.sin (θ x)*inner ℝ H (p x)) +
      μ^2 * (inner ℝ (A v + S v) (A w + S w) - inner ℝ (A v) (A w)) := by
  intro Z A S H
  have hnZ : ∀ᶠ y in 𝓝 x, Z y ∈ (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ := by
    filter_upwards [hn] with y hy
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hy.1)
      (Submodule.smul_mem _ _ hy.2))
  have hG : coordinateGram Z x v w = inner ℝ (fderiv ℝ Z x v) (fderiv ℝ Z x w) :=
    (gramOperator_pair Z x v w).symm.trans ((fderiv ℝ Z x).adjoint_inner_right _ _)
  have hD (u : D) : fderiv ℝ Z x u = (-μ) • (A u + S u) :=
    circle_velocity a θ e p μ x u ha hθ he hp
  have hfast : inner ℝ (A v) (A w) = (a x)^2 * fderiv ℝ θ x v * fderiv ℝ θ x w := by
    simp only [A, principal, real_inner_smul_left, real_inner_smul_right,
      (primitive_circle_frame_unit (θ x) (e x) (p x) hee hpp hep).2]
    ring
  rw [metric_increment_projected P Z x v w hP (circle_diff a θ e p μ x ha hθ he hp) hnZ, hG, hD, hD,
    hfast]
  change -(2 * inner ℝ H ((-μ*a x) • primitiveCircle (θ x) (e x) (p x))) + _ - _ = _
  simp only [primitiveCircle, real_inner_smul_right, inner_add_right, real_inner_smul_left]
  ring

private theorem cross_bound {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (a b u v : X)
    {A S t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) (hu : ‖u‖ ≤ t*S) (hv : ‖v‖ ≤ t*S) :
    |inner ℝ (a+u) (b+v) - inner ℝ a b| ≤ (2*A*S+S^2)*t := by
  have cp (x y : X) {r q : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ q) :
      |inner ℝ x y| ≤ r*q :=
    (abs_real_inner_le_norm x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have h1 := cp a v ha hv
  have h2 := cp u b hu hb
  have h3 := cp u v hu hv
  have he : inner ℝ (a+u) (b+v) - inner ℝ a b = (inner ℝ a v + inner ℝ u b) + inner ℝ u v := by
    simp only [inner_add_left, inner_add_right]
    ring
  rw [he]
  calc
    _ ≤ (|inner ℝ a v| + |inner ℝ u b|) + |inner ℝ u v| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (A*(t*S)+(t*S)*A)+(t*S)*(t*S) := add_le_add (add_le_add h1 h2) h3
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg S) (mul_nonneg ht (sub_nonneg.mpr ht1))]

set_option maxHeartbeats 800000 in
/-- At grade zero the input old-row error and native coefficient derivatives
pay separately. R bounds the amplitude and phase differential, while t*R
bounds the genuine slow first derivatives before any Gram is computed. -/
theorem circle_metric_error_bound (P : D → V) (a θ : D → ℝ) (e p : D → V)
    (μ R t old : ℝ) (hR : 0 ≤ R) (ht : 0 ≤ t) (ht1 : t ≤ 1) (ho : 0 ≤ old)
    (x v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hP : ContDiffAt ℝ 2 P x)
    (ha : DifferentiableAt ℝ a x) (hθ : DifferentiableAt ℝ θ x)
    (he : DifferentiableAt ℝ e x) (hp : DifferentiableAt ℝ p x)
    (hee : inner ℝ (e x) (e x) = 1) (hpp : inner ℝ (p x) (p x) = 1)
    (hep : inner ℝ (e x) (p x) = 0)
    (hn : ∀ᶠ y in 𝓝 x, e y ∈ (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ ∧
      p y ∈ (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ)
    (hA : |a x| ≤ R) (hφ : ‖fderiv ℝ θ x‖ ≤ R)
    (hda : ‖fderiv ℝ a x‖ ≤ t*R) (hde : ‖fderiv ℝ e x‖ ≤ t*R) (hdp : ‖fderiv ℝ p x‖ ≤ t*R)
    (hrowE : |inner ℝ (oldProjected P x v w) (e x)| ≤ |μ| * old)
    (hrowP : |inner ℝ (oldProjected P x v w) (p x)| ≤ |μ| * old) :
    let Z := circlePosition a θ e p μ
    let S := R+2*R^2
    |coordinateGram (P+Z) x v w - coordinateGram P x v w -
      μ^2*(a x)^2*fderiv ℝ θ x v*fderiv ℝ θ x w| ≤
      μ^2*(4*R+2*R^2*S+S^2)*(old+t) := by
  intro Z S
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have op {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : D →L[ℝ] G)
      (u : D) (hu : ‖u‖ ≤ 1) : ‖L u‖ ≤ ‖L‖ := by
    simpa only [mul_one] using (L.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  have hT := (primitive_circle_frame_unit (θ x) _ _ hee hpp hep).2
  rw [real_inner_self_eq_norm_sq] at hT
  have hTn : ‖primitiveTangent (θ x) (e x) (p x)‖ = 1 := by nlinarith [norm_nonneg (primitiveTangent (θ x) (e x) (p x))]
  have hfast (u : D) (hu : ‖u‖ ≤ 1) : ‖principal a θ e p x u‖ ≤ R^2 := by
    rw [principal, norm_smul, Real.norm_eq_abs, abs_mul, hTn, mul_one, pow_two]
    have hdu : |fderiv ℝ θ x u| ≤ R := by
      simpa only [Real.norm_eq_abs] using ((op (fderiv ℝ θ x) u hu).trans hφ)
    exact mul_le_mul hA hdu (abs_nonneg _) hR
  have hslow (u : D) (hu : ‖u‖ ≤ 1) : ‖remainder a θ e p x u‖ ≤ t*S := by
    have hh := primitiveRemainder_norm_le 1 a θ e p x hee hpp hep
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    simp only [primitiveRemainderBound, model_derivative] at hh
    apply hh.trans
    have hdu : |fderiv ℝ a x u| ≤ t*R := by
      simpa only [Real.norm_eq_abs] using ((op (fderiv ℝ a x) u hu).trans hda)
    calc
      _ ≤ t*R + R*(t*R+t*R) := add_le_add hdu
        (mul_le_mul hA (add_le_add ((op (fderiv ℝ e x) u hu).trans hde) ((op (fderiv ℝ p x) u hu).trans hdp))
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) hR)
      _ = t*S := by dsimp only [S]; ring
  let H := oldProjected P x v w
  have hsquare := cross_bound _ _ _ _ ht ht1
    (hfast v hv) (hfast w hw) (hslow v hv) (hslow w hw)
  have hold : |Real.cos (θ x)*inner ℝ H (e x)+Real.sin (θ x)*inner ℝ H (p x)| ≤
      |μ| * old+|μ| * old := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    apply add_le_add
    · exact (mul_le_mul (Real.abs_cos_le_one _) hrowE (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · exact (mul_le_mul (Real.abs_sin_le_one _) hrowP (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [purchased_square_identity P a θ e p μ x v w hP ha hθ he hp hee hpp hep hn]
  apply (abs_add_le _ _).trans
  simp only [abs_mul, abs_of_nonneg (sq_nonneg μ), abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2* |μ| * R*(|μ| * old+|μ| * old) + μ^2*((2*R^2*S+S^2)*t) :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity)) hold (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hsquare (sq_nonneg μ))
    _ = μ^2*(4*R*old+(2*R^2*S+S^2)*t) := by
      calc
        _ = |μ|^2*(4*R*old)+μ^2*((2*R^2*S+S^2)*t) := by ring
        _ = _ := by rw [sq_abs]; ring
    _ ≤ _ := by
      rw [mul_assoc (μ^2) (4*R+2*R^2*S+S^2) (old+t)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg μ)
      nlinarith [mul_nonneg (by positivity : 0 ≤ 4*R) ht,
        mul_nonneg (by positivity : 0 ≤ 2*R^2*S+S^2) ho]

/-- The native slow derivative is paid by the ratio s/rPrev. The input is
an actual physical differential measured at the previous positive width. -/
theorem previous_scale_pullback_derivative {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : D → G) (c x : D) (s : {r : ℝ // 0 < r}) (rPrev R : ℝ) (hr : 0 < rPrev)
    (hf : DifferentiableAt ℝ f (c + (s : ℝ) • x)) (hb : rPrev*‖fderiv ℝ f (c + (s : ℝ) • x)‖ ≤ R) :
    ‖fderiv ℝ (fun y => f (c + (s : ℝ) • y)) x‖ ≤ ((s : ℝ)/rPrev)*R := by
  have h := hf.hasFDerivAt.comp x (((hasFDerivAt_id x).const_smul (s : ℝ)).const_add c)
  have hd : fderiv ℝ (fun y => f (c + (s : ℝ) • y)) x = (s : ℝ) • fderiv ℝ f (c + (s : ℝ) • x) := by
    rw [show fderiv ℝ (fun y => f (c + (s : ℝ) • y)) x = _ from h.fderiv]
    ext v
    simp
  rw [hd, norm_smul, Real.norm_of_nonneg s.property.le]
  calc
    _ = ((s : ℝ)/rPrev) * (rPrev * ‖fderiv ℝ f (c + (s : ℝ) • x)‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (div_nonneg s.property.le hr.le)

/-- H6 at one point of the ordinary circle, on the actual old native graph.
Old unused normal-row errors and unscaled physical derivatives at the
previous width are the inputs. Signed mu and a stationary phase are allowed. -/
theorem physical_circle_metric_bound (P : D → V) (w φ : D → ℝ) (e p : D → V)
    (μ R old rPrev : ℝ) (hR : 0 ≤ R) (ho : 0 ≤ old) (hr : 0 < rPrev)
    (c : D) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ rPrev) (x v u : D) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hP : ContDiffAt ℝ 2 P x) :
    let point := fun y : D => c + (s : ℝ) • y
    let z := point x
    let H := oldProjected P x v u
    let Z := circlePosition (w ∘ point) (nativePhase φ c s) (e ∘ point) (p ∘ point) μ
    let S := R+2*R^2
    DifferentiableAt ℝ w z → DifferentiableAt ℝ φ z → DifferentiableAt ℝ e z → DifferentiableAt ℝ p z →
    inner ℝ (e z) (e z) = 1 → inner ℝ (p z) (p z) = 1 → inner ℝ (e z) (p z) = 0 →
    (∀ᶠ y in 𝓝 x, e (point y) ∈ (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ ∧
      p (point y) ∈ (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ) →
    |w z| ≤ R → ‖fderiv ℝ φ z‖ ≤ R →
    rPrev*‖fderiv ℝ w z‖ ≤ R → rPrev*‖fderiv ℝ e z‖ ≤ R → rPrev*‖fderiv ℝ p z‖ ≤ R →
    |inner ℝ H (e z)| ≤ |μ| * old → |inner ℝ H (p z)| ≤ |μ| * old →
    |coordinateGram (P+Z) x v u - coordinateGram P x v u -
      μ^2*(w z)^2*fderiv ℝ φ z v*fderiv ℝ φ z u| ≤
      μ^2*(4*R+2*R^2*S+S^2)*(old+(s : ℝ)/rPrev) := by
  intro point z H Z S hw hφ he hp hee hpp hep hn hwR hφR hdw hde hdp hrowE hrowP
  have hpt : DifferentiableAt ℝ point x := (differentiableAt_id.const_smul (s : ℝ)).const_add c
  have ht : DifferentiableAt ℝ (nativePhase φ c s) x := (hφ.comp x hpt).const_smul ((s : ℝ)⁻¹)
  have hθ := fderiv_nativePhase φ c s x hφ
  have hb := circle_metric_error_bound P (w ∘ point) (nativePhase φ c s) (e ∘ point) (p ∘ point)
    μ R ((s : ℝ)/rPrev) old hR (div_nonneg s.property.le hr.le) ((div_le_one hr).2 hs) ho x v u hv hu hP
    (hw.comp x hpt) ht (he.comp x hpt) (hp.comp x hpt) hee hpp hep hn hwR (hθ ▸ hφR)
    (previous_scale_pullback_derivative w c x s rPrev R hr hw hdw)
    (previous_scale_pullback_derivative e c x s rPrev R hr he hde)
    (previous_scale_pullback_derivative p c x s rPrev R hr hp hdp) hrowE hrowP
  dsimp only at hb
  rw [hθ] at hb
  exact hb

end CriticalEmbedding.Installation.NativeCircleStage
