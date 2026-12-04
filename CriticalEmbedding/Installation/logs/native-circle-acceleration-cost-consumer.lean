import CriticalEmbedding.Installation.NativeCircleAccelerationCost

noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NativeCircleAcceleration CriticalEmbedding.Installation.NativeCircleAccelerationCost

local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 3)

-- Constant unit amplitude and fixed columns leave a true nonlinear phase.
-- The numerical radius 1/4 pays both angular Hessians for every signed mu.
example (θ : D → ℝ) (hθ : ContDiff ℝ 2 θ) (e p : V) (he : ‖e‖ ≤ 1) (hp : ‖p‖ ≤ 1)
    (x v w : D) (μ : ℝ) (hk : ∀ u ∈ ({v,w}:Set D), |fderiv ℝ θ x u| ≤ 1)
    (hh : |hessian θ x v w| ≤ 1/4) :
    ‖hessian (circlePosition (fun _ => 1) θ (fun _ => e) (fun _ => p) μ) x v w -
      (μ*fderiv ℝ θ x v*fderiv ℝ θ x w) • primitiveCircle (θ x) e p‖ ≤ |μ| * (9/2) := by
  have z := radial_hessian_error (fun _ => 1) θ (fun _ => e) (fun _ => p) μ Set.univ
    isOpen_univ contDiffOn_const hθ.contDiffOn contDiffOn_const contDiffOn_const x v w (Set.mem_univ _)
    1 (1/4) (by norm_num) (by norm_num) (by norm_num) he hp (by intros; simp)
    (by intros; simp) (by intros; simp) (by simp [hessian]) (by simp [hessian]) (by simp [hessian])
    hk (by simpa using hh)
  norm_num at z ⊢
  exact z.trans_eq (by ring)

#print axioms CriticalEmbedding.Installation.NativeCircleAccelerationCost.radial_hessian_error
