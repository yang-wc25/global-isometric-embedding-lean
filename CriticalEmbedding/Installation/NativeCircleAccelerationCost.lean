import CriticalEmbedding.Installation.NativeCircleAcceleration

/-! # The slow part of the actual radial Hessian on a native chart -/

noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NativeCircleAcceleration

namespace CriticalEmbedding.Installation.NativeCircleAccelerationCost

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

private theorem add_bound {G : Type*} [NormedAddCommGroup G] {v w : G} {A B : ℝ}
    (hv : ‖v‖ ≤ A) (hw : ‖w‖ ≤ B) : ‖v+w‖ ≤ A+B := (norm_add_le _ _).trans (add_le_add hv hw)

private theorem smul_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {v : G} {c A B : ℝ} (hc : |c| ≤ A) (hv : ‖v‖ ≤ B) : ‖c • v‖ ≤ A*B := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hc hv (norm_nonneg _) ((abs_nonneg _).trans hc)

private theorem product_bounds (a : D → ℝ) (E : D → V) (O : Set D) (hO : IsOpen O)
    (ha : ContDiffOn ℝ 2 a O) (he : ContDiffOn ℝ 2 E O) (x v w : D) (hx : x ∈ O)
    (R t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (ba : |a x| ≤ R) (bE : ‖E x‖ ≤ R)
    (da : ∀ u ∈ ({v,w}:Set D), |fderiv ℝ a x u| ≤ t*R)
    (de : ∀ u ∈ ({v,w}:Set D), ‖fderiv ℝ E x u‖ ≤ t*R)
    (dda : |hessian a x v w| ≤ t*R) (dde : ‖hessian E x v w‖ ≤ t*R) :
    let W := fun y => a y • E y
    ‖W x‖ ≤ R^2 ∧ (∀ u ∈ ({v,w}:Set D), ‖fderiv ℝ W x u‖ ≤ t*(2*R^2)) ∧
      ‖hessian W x v w‖ ≤ t*(4*R^2) := by
  intro W
  have hav := (ha.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)
  have hev := (he.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)
  have hv : v ∈ ({v,w}:Set D) := by simp
  have hw : w ∈ ({v,w}:Set D) := by simp
  refine ⟨(smul_bound ba bE).trans_eq (by ring),?_,?_⟩
  · intro u hu
    have eq : fderiv ℝ W x u = a x • fderiv ℝ E x u + (fderiv ℝ a x u) • E x := by
      change fderiv ℝ (fun y => a y • E y) x u = _
      rw [fderiv_fun_smul hav hev]
      rfl
    rw [eq]
    exact (add_bound (smul_bound ba (de u hu)) (smul_bound (da u hu) bE)).trans_eq (by ring)
  · rw [show hessian W x v w = _ from hessian_smul a E O hO ha he x v w hx]
    apply (add_bound (add_bound (add_bound (smul_bound dda bE) (smul_bound (da w hw) (de v hv)))
      (smul_bound (da v hv) (de w hw))) (smul_bound ba dde)).trans
    nlinarith [mul_nonneg (sq_nonneg R) (mul_nonneg ht (sub_nonneg.mpr ht1))]

private theorem slow_bound (q dq : ℝ → ℝ) (θ : D → ℝ) (E : D → V) (x v w : D) (R t : ℝ)
    (bq : |q (θ x)| ≤ 1) (bqp : |dq (θ x)| ≤ 1)
    (bk : ∀ u ∈ ({v,w}:Set D), |fderiv ℝ θ x u| ≤ R) (bh : |hessian θ x v w| ≤ t*R)
    (bE : ‖E x‖ ≤ R^2) (be : ∀ u ∈ ({v,w}:Set D), ‖fderiv ℝ E x u‖ ≤ t*(2*R^2))
    (bee : ‖hessian E x v w‖ ≤ t*(4*R^2)) :
    ‖angularSlow q dq θ E x v w‖ ≤ t*(5*R^3+4*R^2) := by
  have hv : v ∈ ({v,w}:Set D) := by simp
  have hw : w ∈ ({v,w}:Set D) := by simp
  have dt {z K : ℝ} (h : |z| ≤ K) : |dq (θ x)*z| ≤ K := by
    rw [abs_mul]
    exact (mul_le_mul bqp h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  unfold angularSlow
  exact (add_bound (add_bound (add_bound (smul_bound (dt bh) bE) (smul_bound (dt (bk w hw)) (be v hv)))
    (smul_bound (dt (bk v hv)) (be w hw))) (smul_bound bq bee)).trans_eq (by ring)

/-- The indicated radius pays every term left after taking out the actual
radial Hessian. The assumptions on the two columns and amplitude are uncombined
raw derivatives; the principal angular covector is unrestricted. -/
theorem radial_hessian_error (a θ : D → ℝ) (e p : D → V) (μ : ℝ) (O : Set D) (hO : IsOpen O)
    (ha : ContDiffOn ℝ 2 a O) (hθ : ContDiffOn ℝ 2 θ O) (he : ContDiffOn ℝ 2 e O)
    (hp : ContDiffOn ℝ 2 p O) (x v w : D) (hx : x ∈ O) (R t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ba : |a x| ≤ R) (be : ‖e x‖ ≤ R) (bp : ‖p x‖ ≤ R) (da : ∀ u ∈ ({v,w}:Set D), |fderiv ℝ a x u| ≤ t*R)
    (de : ∀ u ∈ ({v,w}:Set D), ‖fderiv ℝ e x u‖ ≤ t*R) (dp : ∀ u ∈ ({v,w}:Set D), ‖fderiv ℝ p x u‖ ≤ t*R)
    (dda : |hessian a x v w| ≤ t*R) (dde : ‖hessian e x v w‖ ≤ t*R) (ddp : ‖hessian p x v w‖ ≤ t*R)
    (dθ : ∀ u ∈ ({v,w}:Set D), |fderiv ℝ θ x u| ≤ R) (ddθ : |hessian θ x v w| ≤ t*R) :
    ‖hessian (circlePosition a θ e p μ) x v w -
      (μ*a x*fderiv ℝ θ x v*fderiv ℝ θ x w) • primitiveCircle (θ x) (e x) (p x)‖ ≤
      |μ| * (10*R^3+8*R^2)*t := by
  have eB := product_bounds a e O hO ha he x v w hx R t ht ht1 ba be da de dda dde
  have pB := product_bounds a p O hO ha hp x v w hx R t ht ht1 ba bp da dp dda ddp
  dsimp only at eB pB
  have ec := slow_bound Real.cos (fun z => -Real.sin z) θ (fun y => a y • e y) x v w R t
    (Real.abs_cos_le_one _) (by simpa only [abs_neg] using Real.abs_sin_le_one (θ x)) dθ ddθ eB.1 eB.2.1 eB.2.2
  have ps := slow_bound Real.sin Real.cos θ (fun y => a y • p y) x v w R t
    (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) dθ ddθ pB.1 pB.2.1 pB.2.2
  have hh := circle_hessian a θ e p μ O hO ha hθ he hp x v w hx
  dsimp only at hh
  rw [hh,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (add_bound ec ps) (abs_nonneg _)).trans_eq (by ring)

end CriticalEmbedding.Installation.NativeCircleAccelerationCost
