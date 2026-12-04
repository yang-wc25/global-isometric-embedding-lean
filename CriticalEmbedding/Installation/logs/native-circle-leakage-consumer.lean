import CriticalEmbedding.Installation.NativeCircleLeakage

noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeCircleStage CriticalEmbedding.Installation.NativeCircleAcceleration
open CriticalEmbedding.Installation.NativeCircleLeakage CriticalEmbedding.Installation.PolarGap

local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 3)

-- Native width 1/2 and previous width 2 test the two distinct scales on
-- the actual raw old tangential Hessian of the displayed physical map.
example (F : D → V) (a θ : D → ℝ) (e p : D → V) (v w : D) (L H : ℝ)
    (hL : 0 < L) (hl : L ≤ 1/2) (hF : DifferentiableAt ℝ F 0)
    (ha : DifferentiableAt ℝ a 0) (hθ : DifferentiableAt ℝ θ 0) (he : DifferentiableAt ℝ e 0)
    (hp : DifferentiableAt ℝ p 0) (hg : ∀ u, ‖u‖ ≤ ‖fderiv ℝ F 0 u‖)
    (hV : ‖fderiv ℝ (circlePosition a θ e p 1) 0‖ ≤ 2)
    (hT : 2*‖oldTangential F 0 v w‖ ≤ H) :
    let s : {b : ℝ // 0<b} := ⟨1/2,by norm_num⟩
    let G := nativePosition F 0 s + circlePosition a θ e p (L*(1/2))
    ‖(firstJetNormal (fderiv ℝ G 0)).starProjection (oldTangential F 0 v w)‖ / L ≤ (3/2)*H := by
  intro s G
  have z := circle_tangential_leakage F a θ e p 0 0 v w s ⟨2,by norm_num⟩ L 1 2 H hL
    (by norm_num) (by norm_num)
  dsimp only at z
  simp only [smul_zero,zero_add,one_mul] at z
  have result := z hF ha hθ he hp hg hV (by dsimp [s]; linarith) hT
  apply result.trans_eq
  dsimp only [s]
  ring

#print axioms CriticalEmbedding.Installation.NativeCircleLeakage.oldTangential
#print axioms CriticalEmbedding.Installation.NativeCircleLeakage.circle_tangential_leakage
