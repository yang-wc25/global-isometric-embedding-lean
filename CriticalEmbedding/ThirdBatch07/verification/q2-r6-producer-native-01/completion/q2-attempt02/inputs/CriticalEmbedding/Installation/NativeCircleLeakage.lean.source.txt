import CriticalEmbedding.Installation.NativeCircleAcceleration
import CriticalEmbedding.Convergence.Smoothing.PhysicalTransport

/-! # Leakage of the old physical tangential Hessian on one true circle

The physical tangential Hessian may have size 1/rPrev. The new and old
normal projections are compared on that tangential vector before dividing
by the physical slope. This leaves s/rPrev, uniformly in the slope.
-/

noncomputable section
open Filter Manifold
open scoped Topology ContDiff
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NativeCircleAcceleration CriticalEmbedding.Convergence.Smoothing

namespace CriticalEmbedding.Installation.NativeCircleLeakage

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- The old coordinate Hessian is split using its actual differential at
the physical point. This part lies in its old tangent range. -/
def oldTangential (F : D → V) (z v w : D) : V :=
  (LinearMap.range (fderiv ℝ F z).toLinearMap).starProjection (hessian F z v w)

theorem circle_tangential_leakage (F : D → V) (a θ : D → ℝ) (e p : D → V)
    (c x v w : D) (s r : {b : ℝ // 0 < b}) (L b R H : ℝ)
    (hL : 0 < L) (hb : 0 < b) (hR : 0 ≤ R) :
    let z := c+(s:ℝ) • x
    let μ := L*(s:ℝ)
    let P := nativePosition F c s
    let Z₁ := circlePosition a θ e p 1
    let Z := circlePosition a θ e p μ
    let T := oldTangential F z v w
    DifferentiableAt ℝ F z → DifferentiableAt ℝ a x → DifferentiableAt ℝ θ x →
    DifferentiableAt ℝ e x → DifferentiableAt ℝ p x →
    (∀ u, b*‖u‖ ≤ ‖fderiv ℝ F z u‖) →
    ‖fderiv ℝ Z₁ x‖ ≤ R → μ*R ≤ b/2 → (r:ℝ)*‖T‖ ≤ H →
    ‖(firstJetNormal (fderiv ℝ (P+Z) x)).starProjection T‖ / L ≤ (3/b)*R*H*((s:ℝ)/r) := by
  intro z μ P Z₁ Z T hF ha hθ he hp hf hv hsmall hT
  have hμ : 0 ≤ μ := mul_nonneg hL.le s.property.le
  have hpd : DifferentiableAt ℝ P x := by
    have hd : DifferentiableAt ℝ (fun y : D => c+(s:ℝ) • y) x :=
      (differentiableAt_id.const_smul (s:ℝ)).const_add c
    exact ((hF.comp x hd).sub_const (F c)).const_smul ((s:ℝ)⁻¹)
  have hzd : DifferentiableAt ℝ Z₁ x :=
    (ha.const_mul (-(1:ℝ))).smul ((hθ.cos.smul he).add (hθ.sin.smul hp))
  have hZ : Z = μ • Z₁ := by
    funext y
    simp only [Z, Z₁, circlePosition,Pi.smul_apply,smul_smul]
    congr 1
    ring
  have hA : fderiv ℝ P x = fderiv ℝ F z := nativePosition_fderiv F c s x hF
  have hB : fderiv ℝ (P+Z) x = fderiv ℝ F z + μ • fderiv ℝ Z₁ x := by
    rw [hZ,fderiv_add hpd (hzd.const_smul μ),fderiv_const_smul hzd,hA]
  let K := LinearMap.range (fderiv ℝ F z).toLinearMap
  have hmem : T ∈ K := K.starProjection_apply_mem _
  have ht0 : (firstJetNormal (fderiv ℝ F z)).starProjection T = 0 := by
    change Kᗮ.starProjection T = 0
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]
  have hg := normal_projection_gap (fderiv ℝ F z) (fderiv ℝ Z₁ x) b μ hb hμ hf
    ((mul_le_mul_of_nonneg_left hv hμ).trans hsmall)
  have hv' : ‖T‖ ≤ H/(r:ℝ) := (le_div_iff₀ r.property).2 (by simpa only [mul_comm] using hT)
  have bound : ‖(firstJetNormal (fderiv ℝ (P+Z) x)).starProjection T‖ ≤ (μ*R)*(3/b)*(H/(r:ℝ)) := by
    let A := (firstJetNormal (fderiv ℝ F z + μ • fderiv ℝ Z₁ x)).starProjection
    let B := (firstJetNormal (fderiv ℝ F z)).starProjection
    have ht : A T = (A-B) T := by rw [sub_apply,show B T = 0 from ht0,sub_zero]
    rw [hB]
    change ‖A T‖ ≤ _
    rw [ht]
    apply ((A-B).le_opNorm T).trans
    exact mul_le_mul (hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hμ)
      (by positivity))) hv' (norm_nonneg _) (by positivity)
  apply (div_le_iff₀ hL).2
  calc
    _ ≤ _ := bound
    _ = _ := by dsimp only [μ]; ring

end CriticalEmbedding.Installation.NativeCircleLeakage
